//! A page tree as the kernel term the deciders read, made without set.mm.
//!
//! A notation's `target` is reverse Polish over set.mm's labels, and reading
//! reverse Polish needs each label's arity, which set.mm declares. The
//! deciders only look inside numbers and the operations on them, so a fixed
//! table gives the arity of those labels (`VOCABULARY`), and a target using
//! any other label is one atom: the decider treats it as it treats a letter.
//! `tests/vocabulary.rs` holds the table to set.mm.

use std::sync::Arc;

use indexmap::IndexMap;
use num_bigint::BigUint;

use crate::formula::notation_id::{NotationId, Spelling};
use crate::formula::symbol::Symbol;
use crate::formula::{Grammar, Node};
use crate::matching::{FxIndexMap, FxIndexSet};
use crate::targets;
use crate::term::Term;

use super::numerals::numeral_term;
use crate::corpus::Record;
use crate::formula::notation::{Binds, Repeat};
use crate::matching;
use crate::matching::Binding;
use crate::notations::{APPLICATION, APPLICATION_TO_SEVERAL, NUMERAL};

/// The labels a decider reads, with how many terms each takes.
pub const VOCABULARY: &[(&str, usize)] = &[
    ("co", 3),
    ("caddc", 0),
    ("cmin", 0),
    ("cmul", 0),
    ("cdiv", 0),
    ("cexp", 0),
    ("cneg", 1),
    ("cdc", 2),
    ("wceq", 2),
    ("wne", 2),
    ("wn", 1),
    ("wa", 2),
    ("wo", 2),
    ("w3a", 3),
    ("wbr", 3),
    ("clt", 0),
    ("cle", 0),
    ("cdvds", 0),
    ("wcel", 2),
    ("cn", 0),
    ("cn0", 0),
    ("cz", 0),
    ("cq", 0),
    ("cr", 0),
    ("cc", 0),
    ("cmo", 0),
    ("csu", 3),
    ("cfz", 0),
    ("cpr", 2),
    ("ctp", 3),
    ("csn", 1),
    ("cun", 2),
    ("cop", 2),
    ("c0", 0),
    ("crab", 3),
    ("wral", 3),
    ("cfv", 2),
    ("cfa", 0),
    ("csqrt", 0),
    ("cpi", 0),
    ("ceu", 0),
    ("ce", 0),
    ("clog", 0),
    ("csin", 0),
    ("ccos", 0),
    ("chash", 0),
    ("cprime", 0),
    ("cc0", 0),
    ("c1", 0),
    ("c2", 0),
    ("c3", 0),
    ("c4", 0),
    ("c5", 0),
    ("c6", 0),
    ("c7", 0),
    ("c8", 0),
    ("c9", 0),
];

/// What marks an atom's label, so that no atom reads as a label the
/// deciders know.
const ATOM: &str = "§";

/// The notations' targets, by notation and literal, as the build reads them
/// (`targets::terms`).
#[derive(Clone, Default)]
pub struct Targets {
    terms: FxIndexMap<NotationId, Vec<Option<String>>>,
    /// Each record's spellings, in the order its `metamath-builds` entries take.
    literals: FxIndexMap<NotationId, Vec<Spelling>>,
    /// What each library function builds, by its name (`builds`).
    builds: IndexMap<String, String>,
    /// For a pattern a hole of which repeats, by its notation and literal:
    /// how many holes the pattern writes, and what each further one adds,
    /// `_ csn cun` for a list of four elements or more (`Repeat`).
    repeats: FxIndexMap<Spelling, Repeats>,
    /// The notations whose holes stand in no order, so that an atom built of
    /// one is the same atom in any order of them: |AB| is |BA|.
    unordered: FxIndexSet<NotationId>,
    /// What each binder holds and over what, so that a sum or an integral
    /// is one term whatever letter it binds (`letters_blind`).
    binders: Arc<FxIndexMap<NotationId, Binds>>,
    /// What each phrase a define gives means, by the phrase's notation: a
    /// phrase has no target of its own, and is the term its meaning is, as
    /// the build writes it (`Elaborator::phrase_targets`).
    phrases: FxIndexMap<NotationId, PhraseMeaning>,
}

/// What a phrase a define gives means: the letters in its slots, in the
/// order the phrase writes them, and the meaning (`corpus::phrases`).
#[derive(Clone)]
pub struct PhraseMeaning {
    pub slots: Vec<Symbol>,
    pub meaning: Node,
    /// The slots its `where` part says take a group.
    pub groups: Vec<GroupSlot>,
}

/// A slot of a phrase that takes a group: P of `P is torsion-free …, where P
/// is a group with operation · and identity e`.
#[derive(Clone, Debug)]
pub struct GroupSlot {
    /// Its place among the phrase's slots.
    pub at: usize,
    /// The letter the meaning writes the group's identity by.
    pub identity: String,
}

/// How many phrases deep a meaning is written out, a phrase whose meaning
/// writes another phrase written out in turn.
const PHRASES_DEEP: usize = 8;

/// How a node holds more children than its pattern's holes: the holes the
/// pattern writes, and how each further run of children builds onto the
/// term (`targets::repeated`).
#[derive(Clone)]
struct Repeats {
    holes: usize,
    repeat: Repeat,
}

/// An operation a term applies, read off its target: the label, `cmo`, and
/// the parts in the order its holes take them.
pub struct Operation<'n> {
    pub label: String,
    pub parts: Vec<&'n Node>,
}

impl Targets {
    pub fn of(g: &Grammar, records: &[Record]) -> Targets {
        let mut literals: FxIndexMap<NotationId, Vec<Spelling>> = FxIndexMap::default();
        for n in &g.notations {
            literals.entry(n.record_id).or_default().push(n.spelling());
        }
        let builds = g
            .functions
            .iter()
            .map(|(name, f)| (name.clone(), f.builds.clone()))
            .collect();
        let repeats = g
            .notations
            .iter()
            .filter_map(|n| {
                let r = n.repeat.as_ref()?;
                Some((
                    n.spelling(),
                    Repeats {
                        holes: n.holes.len(),
                        repeat: r.clone(),
                    },
                ))
            })
            .collect();
        Targets {
            terms: targets::terms(records)
                .into_iter()
                .map(|(name, entries)| (NotationId::of(&name), entries))
                .collect(),
            literals,
            builds,
            repeats,
            unordered: matching::unordered_notations(records),
            binders: g.binders(),
            phrases: FxIndexMap::default(),
        }
    }

    /// The targets with `phrases`, what each phrase a define gives means,
    /// written out wherever a phrase is read as a term.
    pub fn with_phrases(
        self,
        phrases: FxIndexMap<NotationId, PhraseMeaning>,
    ) -> Targets {
        Targets { phrases, ..self }
    }

    /// What the phrase at `node`'s head means; None where a define gives no
    /// such phrase.
    pub fn phrase(&self, node: &Node) -> Option<&PhraseMeaning> {
        self.phrases.get(&node.notation())
    }

    /// `node` with each phrase in it written out as its meaning at what
    /// fills its slots, the meaning's bound letters kept apart from what is
    /// put in.
    fn phrases_written(&self, node: &Node, depth: usize) -> Node {
        if depth == 0 || node.children().is_empty() {
            return node.clone();
        }
        if let Some(p) = self.phrases.get(&node.notation()) {
            if p.slots.len() == node.children().len() {
                let put: Binding = p
                    .slots
                    .iter()
                    .copied()
                    .zip(node.children().iter().cloned())
                    .collect();
                let at = matching::substitute_apart_by(&p.meaning, &put, &self.binders);
                return self.phrases_written(&at, depth - 1);
            }
        }
        node.with_children(
            node.children()
                .iter()
                .map(|c| self.phrases_written(c, depth))
                .collect(),
        )
    }

    /// The operation `node` applies where its target, a notation's or a
    /// library function's, is set.mm's form of one, `_1 _2 OP co`: a mod b
    /// is `cmo` of a and b. None for any other term.
    /// The name a function application applies, and its arguments, where
    /// the head is a name, as a library function's value is written: f(x).
    fn library_head<'n>(&self, node: &'n Node) -> Option<(&'n str, &'n [Node])> {
        let applied = matches!(node.notation(), APPLICATION | APPLICATION_TO_SEVERAL);
        match node.children() {
            [head, args @ ..] if applied && head.is_name() => {
                Some((head.text().as_str(), args))
            }
            _ => None,
        }
    }

    pub fn operation<'n>(&self, node: &'n Node) -> Option<Operation<'n>> {
        // A library function's value is what its `builds` line makes; any
        // other term is what its notation's target makes.
        let library = self
            .library_head(node)
            .and_then(|(head, args)| self.builds.get(head).map(|b| (b.as_str(), args)));
        let (pattern, holes): (&str, &'n [Node]) = match library {
            Some(found) => found,
            None => (self.pattern(node)?, node.children()),
        };
        let [first, second, label, "co"] =
            pattern.split_whitespace().collect::<Vec<_>>().as_slice()[..]
        else {
            return None;
        };
        let hole = |t: &str| -> Option<&'n Node> {
            let at: usize = t.strip_prefix('_')?.parse().ok()?;
            holes.get(at.checked_sub(1)?)
        };
        Some(Operation {
            label: label.to_string(),
            parts: vec![hole(first)?, hole(second)?],
        })
    }

    /// The parts of a structure a `let` line introduced that `node`'s own
    /// target takes, `@deg` of a graph's degree (`targets::contexts`).
    pub fn contexts(&self, node: &Node) -> Vec<String> {
        self.pattern(node)
            .map(|p| {
                targets::contexts(p)
                    .into_iter()
                    .map(str::to_string)
                    .collect()
            })
            .unwrap_or_default()
    }

    /// The target of the pattern `node` was built from; None for a
    /// notation with none.
    fn pattern(&self, node: &Node) -> Option<&str> {
        let entries = self.terms.get(&node.notation())?;
        let at = self
            .literals
            .get(&node.notation())
            .and_then(|o| o.iter().position(|s| *s == node.spelling()))
            .unwrap_or(0);
        entries.get(at)?.as_deref()
    }
}

/// `node` as a kernel term: numerals and the operations `VOCABULARY` holds
/// built out, and every other part, a letter included, one atom named by
/// how the page writes it. A phrase is its meaning (`Targets::phrases`).
pub fn term_of_node(node: &Node, targets: &Targets) -> Term {
    let node = targets.phrases_written(node, PHRASES_DEEP);
    let node = letters_blind(&node, &targets.binders, 0);
    term_under(&node, targets, &[], &|_| false)
}

/// `node` with each letter a binder in it holds spelt by how many binders
/// stand around that one, `·0` outermost: Σ(k = 1 to n) t(k) and
/// Σ(m = 1 to n) t(m) are one term, as a reader takes them (`METHODS.md`,
/// two sums that differ only in their letter are one atom). A letter no
/// binder in `node` holds keeps its spelling.
fn letters_blind(
    node: &Node,
    binders: &FxIndexMap<NotationId, Binds>,
    depth: usize,
) -> Node {
    if node.children().is_empty() {
        return node.clone();
    }
    let Some(binds) = binders.get(&node.notation()) else {
        let children = node
            .children()
            .iter()
            .map(|c| letters_blind(c, binders, depth))
            .collect();
        return node.with_children(children);
    };
    let mut put = Binding::new();
    let mut children = node.children().to_vec();
    let (held, body) = (binds.held_of(node), binds.body_of(node));
    for (n, &at) in held.iter().enumerate() {
        let Some(letter) = node.children().get(at).filter(|c| c.is_name()) else {
            continue;
        };
        let blind = Node::name(letter.sort().clone(), &format!("·{}", depth + n));
        put.insert(letter.text(), blind.clone());
        children[at] = blind;
    }
    let inner = depth + held.len();
    let children = children
        .iter()
        .enumerate()
        .map(|(at, c)| {
            if held.contains(&at) {
                return c.clone();
            }
            let c = if body.contains(&at) && !put.is_empty() {
                matching::substitute_apart_by(c, &put, binders)
            } else {
                c.clone()
            };
            letters_blind(&c, binders, inner)
        })
        .collect();
    node.with_children(children)
}

/// `term_of_node`, with an application of a library function built out of
/// what the function's record `builds`, as the build reads it
/// (`metamath::reading`), where `library` says the name is the library's in the
/// theorem: imported, and not a name the theorem gives a meaning of its own.
/// ln(8) is then `( 8 clog cfv )`, which `real arithmetic` works out.
pub fn term_of_node_reading(
    node: &Node,
    targets: &Targets,
    library: &dyn Fn(&str) -> bool,
) -> Term {
    let node = targets.phrases_written(node, PHRASES_DEEP);
    let node = letters_blind(&node, &targets.binders, 0);
    term_under(&node, targets, &[], library)
}

/// `term_of_node` inside the finite sums that bind `indices`: an atom
/// holding one of them says so, its name followed by the index's own atom,
/// as set.mm's term holds the index's variable. So the summand a(k)·t of
/// Σ(k = 1 to n) is read as a part that holds k times one that does not,
/// which reading a sum as linear asks (`field::linear_sum`).
fn term_under(
    node: &Node,
    targets: &Targets,
    indices: &[&Node],
    library: &dyn Fn(&str) -> bool,
) -> Term {
    if node.notation() == NUMERAL {
        if let Ok(value) = node.text().parse::<BigUint>() {
            return numeral_term(&value);
        }
    }
    if node.is_name() || node.rpn().is_some() {
        return atom(node, indices, targets);
    }
    if let Some(builds) = library_builds(node, targets, library) {
        let args: Vec<Term> = node.children()[1..]
            .iter()
            .map(|c| term_under(c, targets, indices, library))
            .collect();
        return built(builds, &args).unwrap_or_else(|| atom(node, indices, targets));
    }
    let Some(pattern) = targets.pattern(node) else {
        return atom(node, indices, targets);
    };
    // A sum's first hole is its index, which the rest are read inside.
    let mut inside: Vec<&Node> = indices.to_vec();
    if pattern.split_whitespace().any(|t| t == "csu") {
        if let Some(index) = node.children().first().filter(|i| i.is_name()) {
            inside.push(index);
        }
    }
    let holes: Vec<Term> = node
        .children()
        .iter()
        .map(|c| term_under(c, targets, &inside, library))
        .collect();
    // A list longer than its pattern: the pattern's holes built, and each
    // further child added as the record's `repeats` says.
    let repeats = targets
        .repeats
        .get(&node.spelling())
        .filter(|r| holes.len() > r.holes);
    let made = match repeats {
        Some(r) => built(&targets::repeated(pattern, &r.repeat, holes.len()), &holes),
        None => built(pattern, &holes),
    };
    made.unwrap_or_else(|| atom(node, indices, targets))
}

/// What a library function's application builds, where `library` says its
/// name is the library's: its record's `builds`, `_1` for the first
/// argument.
fn library_builds<'t>(
    node: &Node,
    targets: &'t Targets,
    library: &dyn Fn(&str) -> bool,
) -> Option<&'t str> {
    let (head, _) = targets.library_head(node)?;
    if !library(head) {
        return None;
    }
    targets.builds.get(head).map(String::as_str)
}

/// The atom a part of the page the deciders do not look inside stands as,
/// followed by the atom of each index in `indices` it holds and is not.
fn atom(node: &Node, indices: &[&Node], targets: &Targets) -> Term {
    let mut name = format!("{ATOM}{}", in_no_order(node, &targets.unordered).shape());
    let names = node.names();
    for index in indices {
        let itself = node.is_name() && node.text() == index.text();
        if !itself && names.contains(index.text().as_str()) {
            name.push(' ');
            name.push_str(&format!("{ATOM}{}", index.shape()));
        }
    }
    Term::apply(&name, Vec::new())
}

impl Targets {
    /// The notations that `nodes` and what is inside them write whose holes
    /// stand in no order, each once, where one term is written in more than
    /// one way among them: |AB| and |BA| are one term written two ways.
    pub fn written_in_other_orders(&self, nodes: &[Node]) -> Vec<String> {
        let mut forms: IndexMap<String, (String, FxIndexSet<String>)> = IndexMap::new();
        for node in nodes.iter().flat_map(|n| n.walk()) {
            if !self.unordered.contains(&node.notation()) {
                continue;
            }
            let one = in_no_order(&node, &self.unordered).shape().to_string();
            let entry = forms.entry(one).or_insert_with(|| {
                (node.notation_name().to_string(), FxIndexSet::default())
            });
            entry.1.insert(node.shape().to_string());
        }
        let mut out: Vec<String> = Vec::new();
        for (name, written) in forms.into_values() {
            if written.len() > 1 && !out.contains(&name) {
                out.push(name);
            }
        }
        out
    }
}

/// `node` with the holes of each notation `unordered` names put in one
/// order, by their shapes, at every depth: |BA| is written |AB|, so the two
/// are one atom.
fn in_no_order(node: &Node, unordered: &FxIndexSet<NotationId>) -> Node {
    let mut children: Vec<Node> = node
        .children()
        .iter()
        .map(|c| in_no_order(c, unordered))
        .collect();
    if unordered.contains(&node.notation()) {
        children.sort_by_cached_key(|c| c.shape().to_string());
    }
    node.with_children(children)
}

/// The term `pattern` builds with `holes` in it, where every label it uses
/// is one `VOCABULARY` holds; None where one is not.
fn built(pattern: &str, holes: &[Term]) -> Option<Term> {
    let mut stack: Vec<Term> = Vec::new();
    for token in pattern.split_whitespace() {
        if let Some(n) = token.strip_prefix('_') {
            let at: usize = n.parse().ok()?;
            stack.push(holes.get(at.checked_sub(1)?)?.clone());
            continue;
        }
        // A part of the structure a theorem is about, `@ends` the ends of its
        // graph's edges, is one term throughout the theorem, and an atom.
        if token.starts_with('@') {
            stack.push(Term::apply(token, Vec::new()));
            continue;
        }
        let (_, arity) = VOCABULARY.iter().find(|(label, _)| *label == token)?;
        if stack.len() < *arity {
            return None;
        }
        let args = stack.split_off(stack.len() - arity);
        stack.push(Term::apply(token, args));
    }
    match stack.as_slice() {
        [one] => Some(one.clone()),
        _ => None,
    }
}
