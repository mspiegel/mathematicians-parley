//! Reading: a line of the page, as kernel terms.
//!
//! This is the first of the elaborator's six parts (`METAMATH.md`, "How
//! the elaborator is built"). Given a line of the page and the notation
//! records, it produces kernel terms, with each name the page uses standing
//! for a kernel variable.
//!
//! What a name stands for is `names`, which the scopes change as blocks open
//! and close; which kernel variable a binder or a fixed name takes is decided
//! here, once, and kept in `bound_as`.

use fancy_regex::{NoExpand, Regex};
use indexmap::IndexMap;
use regex::escape;

use std::collections::{BTreeMap, BTreeSet};
use std::iter;
use std::ptr;
use std::rc::Rc;
use std::sync::Arc;

use super::matcher::binds_somewhere;
use super::state::{Elaborator, PhraseMeaning, SPARE_VARS};
use crate::checker::record::Cited;
use crate::checker::shapes::{ShapeReading, Shapes, WrittenAt};
use crate::checker::written;
use crate::corpus::proof::{visible, Visible};
use crate::corpus::{DefineLine, Intro, Item, ScopeId, Step, Theorem};
use crate::formula::notation_id::NotationId;
use crate::formula::page::{
    conjoined, filled, made, made_as, template, Sentence, Written,
};
use crate::formula::symbol::Symbol;
use crate::formula::{fits, Binds, Node, Sort, Whole};
use crate::matching::{
    self, substitute_apart_by, Binding, Defined, Definitions, FxIndexMap,
};
use crate::metamath::state;
use crate::metamath::Kind;
use crate::notations::{
    AND, APPLICATION, APPLICATION_TO_SEVERAL, FOR_ALL_GROUPS, IS_A_GROUP, MEMBERSHIP,
    NUMERAL, SUBGROUP, THERE_IS_GROUP,
};
use crate::outcome::Checked;
use crate::rules::NUMERALS;
use crate::sorts::introduction::{Form, Introduction};
use crate::sorts::GraphLine;
use crate::targets::ShapeWord;
use crate::term::Rpn;
use crate::text::repr;
use crate::{checker, t, targets};

/// The class variables a theorem's `let` lines are given, in order: the
/// letters, and then set.mm's variables for operations and relations.
pub const CLASS_NAMES: [&str; 48] = [
    "cA", "cB", "cC", "cD", "cE", "cF", "cG", "cH", "cI", "cJ", "cK", "cL", "cM", "cN",
    "cO", "cP", "cQ", "cR", "cS", "cT", "cU", "cV", "cW", "cX", "cY", "cZ", "c.pl",
    "c.mi", "c.x", "c.xp", "c.xb", "c.xo", "c.dv", "c.ex", "c.xi", "c.as", "c.or",
    "c.an", "c.pe", "c.pa", "c.sm", "c.lt", "c.le", "c.1", "c.0", "c.0b", "c.op",
    "c.po",
];

/// What follows a binder's letter in the name its letter takes in a hole
/// outside the binder's body (`Elaborator::bound_apart`): no page name ends
/// so, as `·` is multiplication.
const APART: &str = "·apart";

/// The letter the page writes for `name`: the letter itself where `name` is
/// the one a binder's letter is moved apart to (`APART`).
pub(super) fn page_letter(name: &str) -> &str {
    name.strip_suffix(APART).unwrap_or(name)
}

/// The structure W a group's set is the base of, `( Base ` W )`; None for a
/// term that is no structure's base.
pub fn structure_of(base: &Rpn) -> Option<Rpn> {
    (base.len() > 2 && base.ends_with(&["cbs", "cfv"]))
        .then(|| Rpn::from(&base.tokens()[..base.len() - 2]))
}

/// Whether a hypothesis says a group has a subgroup: `H is a subgroup of G`.
pub fn is_subgroup(said: &Node) -> bool {
    said.notation() == SUBGROUP
}

/// A term already in kernel form, standing in a tree.
pub fn literal(rpn: &Rpn) -> Node {
    Node::literal(rpn)
}

/// A phrase a define gives, as the checker read its definition record
/// (`Elaborator::phrases_read`).
struct PhraseRead {
    /// The letters in its slots, in the order the phrase writes them.
    slots: Vec<Symbol>,
    /// The meaning, its letters the record's.
    meaning: Node,
    /// Whether it is said of a group, as its record's `let` line says.
    of_a_group: bool,
}

/// The kernel variables a phrase's meaning binds
/// (`Elaborator::phrase_letters`).
#[derive(Clone, Default)]
struct PhraseLetters {
    /// Each letter the meaning binds, with its variable.
    own: BTreeMap<Symbol, String>,
    /// Those variables, and every variable a phrase the meaning writes
    /// binds, at any depth.
    within: BTreeSet<String>,
}

/// `node` with each letter of `own` the kernel variable it gives it: at a
/// binder's hole the setvar itself, elsewhere the set it stands for.
fn with_own_letters(
    node: &Node,
    own: &BTreeMap<Symbol, String>,
    binders: &FxIndexMap<NotationId, Binds>,
) -> Node {
    let mine = |c: &Node| c.is_name().then(|| own.get(&c.text())).flatten();
    if let Some(label) = mine(node) {
        return Node::literal_of(node.sort().clone(), &t!(label.as_str(), "cv"));
    }
    if node.children().is_empty() {
        return node.clone();
    }
    if let (THERE_IS_GROUP | FOR_ALL_GROUPS, [group, identity, body]) =
        (node.notation(), node.children())
    {
        if let Some(label) = mine(group) {
            return with_own_group(
                node,
                BoundGroup {
                    group,
                    identity,
                    body,
                },
                label,
                own,
                binders,
            );
        }
    }
    let holes = binders
        .get(&node.notation())
        .map(|b| b.held_of(node))
        .unwrap_or_default();
    let kids = node
        .children()
        .iter()
        .enumerate()
        .map(|(i, c)| match mine(c) {
            Some(label) if holes.contains(&i) => literal(&t!(label.as_str())),
            _ => with_own_letters(c, own, binders),
        })
        .collect();
    node.with_children(kids)
}

/// The parts of "for all groups K with operation · and identity i, B".
struct BoundGroup<'n> {
    group: &'n Node,
    identity: &'n Node,
    body: &'n Node,
}

/// `node`, a quantifier over groups in a phrase's meaning, with the group it
/// binds the structure variable `label`: in its body the group's name is
/// that structure's base and the identity's its zero. The elements' sorts
/// name the group apart from every group of a page (`APART`), whose own K
/// may be what fills a slot of the phrase.
fn with_own_group(
    node: &Node,
    bound: BoundGroup<'_>,
    label: &str,
    own: &BTreeMap<Symbol, String>,
    binders: &FxIndexMap<NotationId, Binds>,
) -> Node {
    let BoundGroup {
        group,
        identity,
        body,
    } = bound;
    let apart = Symbol::of(&format!("{}{APART}", group.text()));
    let renamed = FxIndexMap::from_iter([(group.text(), apart)]);
    let structure = t!(label, "cv");
    let part = |leaf: &Node, of: &str| {
        let sort = leaf.with_groups(&renamed).sort().clone();
        Node::literal_of(sort, &t!(&structure, of, "cfv"))
    };
    let put = Binding::from_iter([
        (group.text(), part(group, "cbs")),
        (identity.text(), part(identity, "c0g")),
    ]);
    let body = substitute_apart_by(&body.with_groups(&renamed), &put, binders);
    let elements = Whole::Set(Arc::new(Whole::GroupElement(Some(apart))));
    let sort = Sort::of_whole(Arc::new(elements)).unwrap_or_default();
    node.with_children(vec![
        Node::literal_of(sort, &t!(label)),
        part(identity, "c0g"),
        with_own_letters(&body, own, binders),
    ])
}

/// The name of the group whose elements `sort`, a group's own, says it is
/// the set of.
fn group_of_sort(sort: &Sort) -> Option<Symbol> {
    match sort.full()? {
        Whole::Set(member) => match &**member {
            Whole::GroupElement(group) => *group,
            _ => None,
        },
        _ => None,
    }
}

/// The map sending each letter of `vars` in the set `overs` holds at its
/// place to `body`: one argument is a map, `cmpt`; two are a map of two,
/// `cmpo`; and each further argument a map of one inside it, ( x ∈ A, y ∈ B
/// ↦ ( z ∈ C ↦ body ) ), which `application-to-several` applies to two and
/// then to each further argument in turn.
pub fn map_over(vars: &[String], overs: &[Rpn], body: Rpn) -> Rpn {
    let mut inner = body;
    for (x, a) in vars.iter().zip(overs).skip(2).rev() {
        inner = t!(x, a, inner, "cmpt");
    }
    match (vars, overs) {
        ([x], [a]) => t!(x, a, inner, "cmpt"),
        ([x, y, ..], [a, b, ..]) => t!(x, y, a, b, inner, "cmpo"),
        _ => unreachable!("a define gives each argument its domain"),
    }
}

impl<'a> Elaborator<'a> {
    /// Formula text of one or more sentences, read as their conjunction
    /// joined from the left: "A. B" and "A and B" are one claim (`SYNTAX.md`).
    fn conjunction_of(&self, written: &Written) -> Checked<Node> {
        let mut said = Vec::new();
        for s in written.sentences() {
            said.push(self.read(&s)?);
        }
        match conjoined(self.g, said) {
            Some(whole) => Ok(whole),
            // No sentence at all: `read_one` says so.
            None => self.read_one(written),
        }
    }

    /// What a hypothesis line claims, its introduction read as one, as a
    /// tree read where the elaborator has got to.
    ///
    /// `let A be a set` and `let P be a point` introduce a name and state what
    /// the sort means, and the notation that states it is what the database
    /// declares. `let a ∉ X` and `let x be an element` claim no sort on the
    /// page, and the kernel still wants the thing to be a set, not a proper
    /// class; that sethood is apparatus (`READERS.md`, hidden entirely), so it
    /// is added here and never written. A name the text uses as a number, a
    /// point or a group element is not something `_ exists` takes, and
    /// `let x be an element` then says nothing of it: `x = x`, which
    /// introduces x as a hypothesis line does and claims nothing. A function
    /// with a property has both its type and the property: an image under f
    /// asks the type (`fex`), a one-to-one lemma the property. A part, a function on a
    /// set, a matrix and a vector say what they assert
    /// (`Introduction::asserted`).
    pub fn hypothesis_node(&self, kind: Intro, body: &Written) -> Checked<Node> {
        if kind != Intro::Let {
            return self.conjunction_of(body);
        }
        let (g, sorts) = (self.g, &self.sorts_now);
        let introduced = Introduction::read(body.clone());
        let named = |name: &str| self.read_one(&introduced.part(name));
        let is_a = |form: &'static str, x: &Node| filled(form, g, sorts, &[("x", x)]);
        let both = |a: Node, b: Node| made(g, AND, vec![a, b]);
        let asserted = || introduced.asserted_by(&|part| self.read_one(part), g, sorts);
        match &introduced.form {
            Form::Element(name) => {
                let x = named(name)?;
                if sorts.get(name.as_str()).is_some_and(|s| !fits("set", s)) {
                    is_a("x = x", &x)
                } else {
                    is_a("x exists", &x)
                }
            }
            Form::NotIn(name) => {
                let x = named(name)?;
                Ok(both(is_a("x exists", &x)?, self.read_one(body)?))
            }
            Form::FunctionBeing { typed, .. } => {
                let typed = named(typed)?;
                // The property, after the type where the two are apart.
                let being = asserted()?.pop().expect("what `be` says");
                Ok(both(typed, being))
            }
            Form::Part { .. }
            | Form::FunctionOn { .. }
            | Form::Matrix { .. }
            | Form::Vector { .. } => Ok(asserted()?.remove(0)),
            Form::Set(name) => is_a("x exists", &named(name)?),
            // Of a block's group, `K is a group with operation · and identity
            // i`; a theorem's own is read by `group_said`.
            Form::Group { .. } => Ok(asserted()?.remove(0)),
            Form::Point(name) => is_a("x is a point", &named(name)?),
            _ => self.read_one(body),
        }
    }

    /// Run `f` with what each name stands for given back afterwards.
    ///
    /// Reading a binder's body, a definition's right side, or an item cited
    /// at its instantiation binds names for as long as that reading lasts,
    /// and the proof's own meaning of each word comes back when it ends.
    pub fn names_kept<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.names.clone();
        let out = f(self);
        self.names = saved;
        out
    }

    /// `names_kept`, giving back what each name was let into, and the sorts
    /// of the names, as well.
    pub fn names_and_sets_kept<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.names.clone();
        let kept = self.sets.clone();
        let introduced = self.introduced.clone();
        let sorts = self.sorts_now.clone();
        let out = f(self);
        self.names = saved;
        self.sets = kept;
        self.introduced = introduced;
        self.sorts_now = sorts;
        out
    }

    /// Run `f` with the sorts an item's own lines state, and a theorem of the
    /// corpus read in its own file's definitions, written out.
    ///
    /// A name is what says which of two notations sharing a pattern is meant,
    /// and `|_|` is cardinality or absolute value according to what stands
    /// inside it. An item's hypotheses are written in its own names.
    /// The shapes the letters being read have: a cited item's own, while
    /// its statement is read (`in_its_names`), and the theorem's otherwise.
    pub(in crate::metamath) fn shapes_now(&self) -> &Shapes {
        self.cited_shapes.unwrap_or(&self.checked.shapes)
    }

    pub fn in_its_names<T>(
        &mut self,
        item: Item<'a>,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let kept = self.sorts_now.clone();
        let kept_written = self.from_outside.clone();
        let kept_shapes = self.cited_shapes;
        let name = match item {
            Item::Theorem(t) => t.qualified(),
            Item::Record(r) => r.qualified(),
        };
        let shapes = self.library_read.statement_shapes.get(&name);
        let (written, sorts) = match item {
            Item::Theorem(t) => {
                let Some(cited) = self.library_read.cited.get(&t.qualified()) else {
                    unreachable!("the checker reads every theorem's statement");
                };
                let mut written = cited.definitions.clone();
                // A sequence the statement defines by recursion is the
                // proof's sequence of that name, as the proof writes it out.
                // That the two are one recursion is the checker's to say, and
                // the kernel holds it: the cited statement, which writes out
                // its own recursion, is fitted to what this reads
                // (`cited_pushes`).
                for (_, r) in t.stated_recursions() {
                    for name in &r.names {
                        if let Some((_, made)) = self.recursion_named(name) {
                            written.insert(
                                name.clone(),
                                Defined::Term(Node::literal(&made)),
                            );
                        }
                    }
                }
                (written, cited.sorts.clone())
            }
            Item::Record(r) => {
                let at = self.records.iter().position(|x| ptr::eq(x, r));
                let Some(sorts) =
                    at.and_then(|i| self.library_read.record_sorts.get(&i))
                else {
                    unreachable!("the checker reads every item record's sorts");
                };
                (Definitions::new(), sorts.clone())
            }
        };
        // Only what the item says: a letter it leaves open is not the proof's
        // letter of that name, as the k a definition binds is not the
        // proof's k.
        self.sorts_now = sorts;
        self.from_outside = written;
        self.cited_shapes = Some(shapes.unwrap_or(Shapes::none()));
        let out = f(self);
        self.sorts_now = kept;
        self.from_outside = kept_written;
        self.cited_shapes = kept_shapes;
        out
    }

    /// `f` with the shapes of a cited item's letters and nothing else of
    /// its names: a sentence read in the item's names and made a term in the
    /// step's, where the B of `t^k·B(k)` has the item's shape whatever the
    /// page calls it, and a define the page writes stays the page's.
    pub fn in_its_shapes<T>(
        &mut self,
        item: Item<'a>,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let kept = self.cited_shapes;
        let name = match item {
            Item::Theorem(t) => t.qualified(),
            Item::Record(r) => r.qualified(),
        };
        let shapes = self.library_read.statement_shapes.get(&name);
        self.cited_shapes = Some(shapes.unwrap_or(Shapes::none()));
        let out = f(self);
        self.cited_shapes = kept;
        out
    }

    /// One sentence as a tree, as the checker read it, never read again, so
    /// the two read one proof one way: a sentence of this theorem's own page
    /// (`CheckedTheorem::page`), or of an item it cites
    /// (`CheckedTheorem::items`). One the checker did not read is a fault of
    /// the build, which parses nothing.
    pub fn read(&self, sentence: &Sentence) -> Checked<Node> {
        if sentence.path() == self.thm.path && self.thm.owns_line(sentence.line()) {
            return match self.checked.page.get(sentence) {
                Some(node) => Ok(node.clone()),
                None => Err(self.unreached(
                    sentence.line(),
                    format!(
                        "{}, which the checker did not read",
                        repr(sentence.text())
                    ),
                )),
            };
        }
        match self.checked.items.get(sentence) {
            Some(read) => read.clone(),
            None => Err(self.unreached(
                sentence.line(),
                format!(
                    "{} of {}, which the checker did not read",
                    repr(sentence.text()),
                    sentence.path()
                ),
            )),
        }
    }

    /// The set of the functions from one set to another, as the page writes
    /// it, `the functions from X to Y`, at the two sets.
    pub fn functions_from(&self, from: &Node, to: &Node) -> Checked<Node> {
        let mut sorts = self.sorts_now.clone();
        sorts.insert("X".into(), from.sort().clone());
        sorts.insert("Y".into(), to.sort().clone());
        let made = template("the functions from X to Y", self.g, &sorts)?;
        let put = Binding::from([
            (Symbol::of("X"), from.clone()),
            (Symbol::of("Y"), to.clone()),
        ]);
        Ok(substitute_apart_by(&made, &put, &self.g.binders()))
    }

    /// A phrase a define gives, written out as its meaning at what fills its
    /// slots. set.mm has no word for the phrase, so what it says there is
    /// its meaning, as a notation record's `target` is the formula its
    /// phrase stands for. The letters the meaning binds are kernel variables
    /// already, the same in every theorem (`phrase_meanings`), so the phrase
    /// is one formula wherever it is written or cited; no page letter takes
    /// one of them (`phrase_bound`), so nothing put in is caught. None for
    /// any other node.
    pub fn phrase_written_out(&self, node: &Node) -> Option<Node> {
        let table = self.phrases.get_or_init(|| Rc::new(self.phrase_meanings()));
        let said = table.get(&node.notation())?;
        if said.slots.len() != node.children().len() {
            return None;
        }
        let put: Binding = said
            .slots
            .iter()
            .copied()
            .zip(node.children().iter().map(|c| self.function_as_map(c)))
            .collect();
        Some(substitute_apart_by(&said.meaning, &put, &self.g.binders()))
    }

    /// The map a definition from outside the theorem says a function is,
    /// each argument over its domain.
    fn defined_as_map(&self, rule: &matching::Rule) -> Node {
        let pattern = match rule.params.len() {
            1 => "the map sending _ ∈ _ to _",
            _ => "the map sending _ ∈ _, _ ∈ _ to _",
        };
        let mut held = Vec::new();
        for p in &rule.read {
            held.push(p.name.clone());
            held.push(p.domain.clone());
        }
        held.push(rule.body.clone());
        made_as(self.g, pattern, held).expect("the map notations")
    }

    /// What fills a phrase's slot, a function a definition from outside the
    /// theorem gives written as its map. A phrase about q, "lim(x → c) q(x)
    /// = L", applies q where nothing yet says the argument is in q's
    /// domain, so its meaning holds the map applied, and not q's rule at the
    /// argument.
    fn function_as_map(&self, slot: &Node) -> Node {
        if !slot.is_name() {
            return slot.clone();
        }
        match self.from_outside.get(slot.text().as_str()) {
            Some(Defined::Rule(rule)) => self.defined_as_map(rule),
            _ => slot.clone(),
        }
    }

    /// The kernel variables the meanings of the phrases the theorem meets
    /// bind: those its page writes, and those the definitions it reads from
    /// outside write, as "c is a counting ahead through n" in the set G(m,
    /// n) a define of its file names. A page letter whose own variable is
    /// one of them takes a spare instead (`binder_var`, `fixed_var`,
    /// `spare_var`): in the kernel the two would be one variable, and a
    /// lemma that keeps the meaning's letter apart from another refuses
    /// both being it.
    pub(super) fn phrase_bound(&self) -> &BTreeSet<String> {
        self.phrase_bound.get_or_init(|| {
            let table = self.phrases.get_or_init(|| Rc::new(self.phrase_meanings()));
            let defined = self
                .checked
                .outside
                .values()
                .chain(self.checked.statement_definitions.values())
                .map(|d| match d {
                    Defined::Term(node) => node,
                    Defined::Rule(rule) => &rule.body,
                });
            let nodes: Vec<Node> = self
                .checked
                .page
                .entries()
                .map(|(_, node)| node)
                .chain(defined)
                .flat_map(|node| node.walk())
                .collect();
            // A symbol given by recursion is written as its function, whose
            // rules' values write their phrases with it (`symbol_function`).
            let symbols = &self.library_read.symbol_recursions;
            let in_rules: Vec<Node> = nodes
                .iter()
                .filter_map(|n| symbols.get(n.notation_name().as_ref()))
                .flat_map(|s| s.values.iter().flat_map(|v| v.walk()))
                .collect();
            let written: BTreeSet<NotationId> = nodes
                .iter()
                .chain(&in_rules)
                .map(|n| n.notation())
                .collect();
            table
                .iter()
                .filter(|(id, _)| written.contains(id))
                .flat_map(|(_, p)| p.own.iter().cloned())
                .collect()
        })
    }

    /// Each phrase's meaning as a notation record's `target` writes it, in
    /// set.mm's words with each slot the hole `_1`, `_2`, … in the order the
    /// phrase writes them, and its negation folded: so a term the meaning
    /// makes is said back as the phrase (`reading_table`), as a database
    /// notation's is. The build itself writes a phrase out where it stands
    /// (`phrase_written_out`), with the same bound letters. A meaning that
    /// writes a symbol given by recursion has no target: the symbol's
    /// function is built from the term in its slot (`symbol_function`),
    /// which a hole is not, and such a term is said back in the kernel's
    /// spelling. Nor has a phrase about a group: its operation and identity
    /// are those of the group a `let` line gives, and none is let where this
    /// is read. Such a term is said back as what the phrase means.
    pub fn phrase_targets(&mut self) -> Checked<()> {
        let table =
            Rc::clone(self.phrases.get_or_init(|| Rc::new(self.phrase_meanings())));
        for (id, said) in table.iter() {
            let symbols = &self.library_read.symbol_recursions;
            let without_target = said.of_a_group
                || said.meaning.walk().iter().any(|n| {
                    symbols.contains_key(n.notation_name().as_ref())
                        || self.takes_a_group(n)
                });
            if without_target {
                continue;
            }
            let made = self.aside(|me| {
                for (at, slot) in said.slots.iter().enumerate() {
                    me.names
                        .insert(slot.to_string(), Rpn::read(&format!("_{}", at + 1)));
                }
                me.term(&said.meaning)
            })?;
            self.terms.insert(*id, vec![Some(made.to_string()), None]);
        }
        Ok(())
    }

    /// Whether the notation at `node`'s head takes a part of the group a
    /// `let` line gives (`targets::GROUP_PARTS`), as `gⁿ` takes its powers.
    fn takes_a_group(&self, node: &Node) -> bool {
        self.terms
            .get(&node.notation())
            .into_iter()
            .flatten()
            .flatten()
            .flat_map(|target| targets::contexts(target))
            .any(|part| {
                part == targets::GROUP
                    || targets::GROUP_PARTS.iter().any(|(name, _)| *name == part)
            })
    }

    /// What each phrase a define gives means, read off the definition record
    /// the define stands for, whose one statement is the phrase, `↔` or `=`
    /// and the meaning: the phrase's notation, the letters in its slots, and
    /// the meaning (`corpus::phrases`). A phrase naming a value is written
    /// out as a statement's is, so `the average of x and y` is
    /// `( ( x + y ) / 2 )` in set.mm. A symbol given by recursion states one
    /// equation for each rule, and is no phrase written out.
    fn phrase_meanings(&self) -> FxIndexMap<NotationId, PhraseMeaning> {
        let read = self.phrases_read();
        let mut letters = FxIndexMap::default();
        let mut out = FxIndexMap::default();
        for (id, phrase) in &read {
            let PhraseLetters { own, within } =
                self.phrase_letters(*id, &read, &mut letters);
            out.insert(
                *id,
                PhraseMeaning {
                    meaning: with_own_letters(&phrase.meaning, &own, &self.binders),
                    own: within,
                    slots: phrase.slots.clone(),
                    of_a_group: phrase.of_a_group,
                },
            );
        }
        out
    }

    /// The kernel variables a phrase's meaning binds (`phrase_own_letters`),
    /// kept apart from those of every phrase its meaning writes, at any
    /// depth: a letter the meaning binds may fill a slot of a phrase inside
    /// it, as the L of `the L ∈ ℝ such that f has derivative L at c` fills
    /// one of `has derivative`, and one variable for both would put it under
    /// that phrase's own binder and catch it there. Made once for each
    /// phrase, in `done`.
    fn phrase_letters(
        &self,
        id: NotationId,
        read: &FxIndexMap<NotationId, PhraseRead>,
        done: &mut FxIndexMap<NotationId, PhraseLetters>,
    ) -> PhraseLetters {
        if let Some(letters) = done.get(&id) {
            return letters.clone();
        }
        let Some(phrase) = read.get(&id) else {
            return PhraseLetters::default();
        };
        // Marked before the phrases inside are asked, so that a meaning
        // writing its own phrase asks nothing further.
        done.insert(id, PhraseLetters::default());
        // A symbol given by recursion the meaning writes is its function,
        // whose rules' values write their phrases with it.
        let nodes = phrase.meaning.walk();
        let symbols = &self.library_read.symbol_recursions;
        let in_rules: Vec<Node> = nodes
            .iter()
            .filter_map(|n| symbols.get(n.notation_name().as_ref()))
            .flat_map(|s| s.values.iter().flat_map(|v| v.walk()))
            .collect();
        let inside: BTreeSet<NotationId> = nodes
            .iter()
            .chain(&in_rules)
            .map(|n| n.notation())
            .filter(|n| *n != id && read.contains_key(n))
            .collect();
        let mut taken = BTreeSet::new();
        for n in inside {
            taken.extend(self.phrase_letters(n, read, done).within);
        }
        let own = self.phrase_own_letters(&phrase.meaning, &phrase.slots, &taken);
        let mut within = taken;
        within.extend(own.values().cloned());
        let letters = PhraseLetters { own, within };
        done.insert(id, letters.clone());
        letters
    }

    /// Each phrase a define gives, by its notation, with the letters in its
    /// slots and its meaning as the checker read it, the phrases a theorem's
    /// page is written out with (`written::define_phrase`).
    fn phrases_read(&self) -> FxIndexMap<NotationId, PhraseRead> {
        let mut out = FxIndexMap::default();
        for r in self.records {
            for written in r.stated() {
                let Ok(sentence) = written.formula() else {
                    continue;
                };
                let Some(Ok(read)) = self.checked.items.get(&sentence) else {
                    continue;
                };
                if let Some((notation, phrase)) = written::define_phrase(r, read) {
                    out.insert(
                        notation,
                        PhraseRead {
                            meaning: phrase.meaning,
                            slots: phrase.slots,
                            of_a_group: r.hypotheses.iter().any(|h| {
                                let form = Introduction::read(h.body(&r.path)).form;
                                h.kind == Intro::Let
                                    && matches!(form, Form::Group { .. })
                            }),
                        },
                    );
                }
            }
        }
        out
    }

    /// The kernel variable each letter a phrase's meaning binds is, by the
    /// letter: its own setvar, as `vi` for i, and for a letter with none, or
    /// whose own another letter of the meaning has, the first spare the
    /// meaning has not given; none of them one of `taken`. It depends on
    /// the meaning and the phrases it writes alone, so a phrase is one
    /// formula in every theorem.
    fn phrase_own_letters(
        &self,
        meaning: &Node,
        slots: &[Symbol],
        taken: &BTreeSet<String>,
    ) -> BTreeMap<Symbol, String> {
        let mut own = BTreeMap::new();
        let mut given: BTreeSet<String> = taken.clone();
        let bound: BTreeSet<String> = meaning
            .walk()
            .iter()
            .flat_map(|n| {
                self.bound_holes(n)
                    .into_iter()
                    .filter_map(|i| n.children().get(i))
                    .filter(|c| c.is_name() && !slots.contains(&c.text()))
                    .map(|c| c.text().to_string())
                    .collect::<Vec<_>>()
            })
            .collect();
        for letter in bound {
            let label = match self.b.flabel.get(&letter) {
                Some(l) if self.is_setvar(&l) && !given.contains(l.as_str()) => {
                    l.to_string()
                }
                _ => SPARE_VARS
                    .iter()
                    .find(|v| !given.contains(**v))
                    .map(|v| v.to_string())
                    .expect("a phrase binds fewer letters than there are spares"),
            };
            given.insert(label.clone());
            own.insert(Symbol::of(&letter), label);
        }
        own
    }

    /// A part of a line that is one formula, a requires line's fact or a
    /// value, read (`read`); a defect where it is several sentences.
    pub fn read_one(&self, written: &Written) -> Checked<Node> {
        self.read(&written.formula()?)
    }

    /// A library function applied to its arguments, where the proof gives the
    /// name no meaning of its own: what its definition builds, `_1` for the
    /// first argument, and the arguments (`formula::library`). The name itself
    /// stands for no term; only the application does.
    pub fn library_application<'n>(
        &self,
        node: &'n Node,
    ) -> Option<(String, &'n [Node])> {
        let applied = matches!(node.notation(), APPLICATION | APPLICATION_TO_SEVERAL)
            && node.children().first().is_some_and(Node::is_name);
        if !applied {
            return None;
        }
        let head = node.children()[0].text().as_str();
        let f = self.g.functions.get(head)?;
        let own = self.names.contains_key(head) || self.from_outside.contains_key(head);
        let in_scope =
            self.sorts_now.imported.contains(head) || self.phrase_applies(head);
        if own || !in_scope || f.arity + 1 != node.children().len() {
            return None;
        }
        Some((f.builds.clone(), &node.children()[1..]))
    }

    /// Whether a phrase's meaning applies the library function `head`, as
    /// "n is perfect" applies σ: the define's own file imports it, where
    /// the checker read the meaning, and the meaning written out carries
    /// it to every theorem that writes the phrase.
    fn phrase_applies(&self, head: &str) -> bool {
        let table = self.phrases.get_or_init(|| Rc::new(self.phrase_meanings()));
        table.values().any(|p| {
            p.meaning.walk().iter().any(|n| {
                matches!(n.notation(), APPLICATION | APPLICATION_TO_SEVERAL)
                    && n.children()
                        .first()
                        .is_some_and(|f| f.is_name() && f.text() == head)
            })
        })
    }

    /// Whether every name `node` writes is one `term` has a kernel term for
    /// here: a letter in scope, or a define's.
    pub fn names_in_scope(&self, node: &Node) -> bool {
        node.names().iter().all(|name| {
            self.names.contains_key(name.as_str())
                || self.from_outside.contains_key(name.as_str())
        })
    }

    /// A tree as the kernel term it stands for.
    pub fn term(&mut self, node: &Node) -> Checked<Rpn> {
        if let Some(rpn) = node.rpn() {
            return Ok(rpn.clone());
        }
        // A symbol a define gives by recursion, `f♯⁽ᵏ⁾`, is its function's
        // value at the index (`symbol_function`); within its own rules, a
        // call of the recursion being built.
        let notation = node.notation_name();
        if let Some(symbol) = self.library_read.symbol_recursions.get(notation.as_ref())
        {
            let [slot, index] = node.children() else {
                return Err(self.unreached(self.at, "a symbol of other than two parts"));
            };
            let at = self.term(index)?;
            let calling = self
                .recurring
                .clone()
                .filter(|calls| calls.symbol.as_deref() == Some(notation.as_ref()));
            if let Some(calls) = calling {
                if let Some(call) = calls.call(&symbol.recursion.names[0], &[at]) {
                    return Ok(call);
                }
                return Err(self.unreached(self.at, "a symbol's call of no name"));
            }
            let function = self.symbol_function(notation.as_ref(), symbol, slot)?;
            return Ok(t!(at, function, "cfv"));
        }
        if let Some(meaning) = self.phrase_written_out(node) {
            let said = self.term(&meaning)?;
            // A phrase read at the holes of its own pattern
            // (`phrase_targets`) is no term of the page.
            let holed = said.tokens().iter().any(|t| t.starts_with('_'));
            if said.ends_with(&["cmpt"]) && !holed {
                let map = self.side_key(&self.to_term(&said));
                self.phrase_maps.insert(map);
            }
            return Ok(said);
        }
        let applies_name =
            matches!(node.notation(), APPLICATION | APPLICATION_TO_SEVERAL)
                && node.children().len() >= 2
                && node.children()[0].is_name();
        // A rule of a define by recursion calls the define's names, each
        // call its part of the recursion's function at the point its
        // arguments make (`recursion_terms`).
        if let (Some(calls), true) = (self.recurring.clone(), applies_name) {
            let name = node.children()[0].text();
            if calls.names.iter().any(|n| n == name.as_str()) {
                let mut args = Vec::new();
                for a in &node.children()[1..] {
                    args.push(self.term(a)?);
                }
                if let Some(call) = calls.call(name.as_str(), &args) {
                    return Ok(call);
                }
            }
        }
        // A statement is read with the definitions from outside its theorem
        // written out, so what it says in set.mm never names them.
        if !self.from_outside.is_empty() && applies_name {
            if let Some(Defined::Rule(rule)) =
                self.from_outside.get(node.children()[0].text().as_str())
            {
                if let Some(body) = rule.at(&node.children()[1..]) {
                    return self.term(&body);
                }
            }
        }
        if let Some((builds, arguments)) = self.library_application(node) {
            let mut terms = Vec::new();
            for a in arguments {
                terms.push(self.term(a)?);
            }
            return Ok(targets::fill(&builds, &terms));
        }
        if node.is_name() {
            if let Some(Defined::Term(t)) = self.from_outside.get(node.text().as_str())
            {
                let t = t.clone();
                return self.term(&t);
            }
            // A function written alone, "f is continuous on [0, 1]", is the
            // map its define says, each argument over its domain.
            if let Some(Defined::Rule(rule)) =
                self.from_outside.get(node.text().as_str())
            {
                let map = self.defined_as_map(rule);
                return self.term(&map);
            }
            return match self.names.get(node.text().as_str()) {
                Some(t) => Ok(t.clone()),
                // A name the proof never introduced, which is the text's to
                // fix wherever the reading of it came from.
                None => Err(self.defect(
                    self.at,
                    format!("no kernel name for {}", repr(&node.text())),
                )),
            };
        }
        // A group bound is a structure bound in `Grp`, named as a `let`
        // line's is. One a phrase's meaning binds holds its variable already
        // (`with_own_group`), and the elements' sorts alone name it.
        if let (THERE_IS_GROUP | FOR_ALL_GROUPS, [group, identity, body]) =
            (node.notation(), node.children())
        {
            let (name, var) = match group.rpn() {
                Some(own) => (group_of_sort(group.sort()), own.to_string()),
                None => {
                    let var = self.binder_var(&group.text())?;
                    self.identity_as
                        .insert(var.clone(), identity.text().to_string());
                    (Some(group.text()), var)
                }
            };
            let Some(name) = name else {
                return Err(self.unreached(self.at, "a group bound by no name"));
            };
            let label = if node.notation() == THERE_IS_GROUP {
                "wrex"
            } else {
                "wral"
            };
            let body = self.names_kept(|me| -> Checked<Rpn> {
                me.name_group(name.as_str(), identity.text().as_str(), &t!(var, "cv"));
                me.term(body)
            })?;
            return Ok(t!(body, var, "cgrp", label));
        }
        if let (IS_A_GROUP, [group, _]) = (node.notation(), node.children()) {
            return Ok(t!(self.structure_named(group)?, "cgrp", "wcel"));
        }
        if node.notation() == NUMERAL {
            // set.mm writes a numeral of several digits as decimals,
            // `; A B` with A the digits before the last: 10 is `; 1 0`.
            let mut digits: Vec<&'static str> = Vec::new();
            for c in node.text().chars() {
                let Some((_, label)) = NUMERALS.iter().find(|(d, _)| d.starts_with(c))
                else {
                    return Err(self.defect(
                        self.at,
                        format!("{} is no numeral set.mm spells", repr(&node.text())),
                    ));
                };
                digits.push(label);
            }
            let Some((first, rest)) = digits.split_first() else {
                return Err(self.defect(self.at, "a numeral with no digits"));
            };
            let mut said = t!(*first);
            for label in rest {
                said = t!(said, *label, "cdc");
            }
            return Ok(said);
        }
        // A binder's first hole is the variable it introduces, which stands
        // for itself rather than for whatever a name is bound to. A hole
        // that holds its variable already, as a phrase's meaning's does
        // (`with_own_letters`), is that variable.
        // Its letter is another than one a define written out under it names:
        // "there is k with k = M", of M = k + 1 for the header's k, is
        // "there is a with a = k + 1" (`matching::binder_apart`).
        let bound = self.bound_holes(node);
        let apart = (!bound.is_empty() && !self.from_outside.is_empty()).then(|| {
            matching::binder_apart(node, &self.from_outside, &self.g.binders())
        });
        let node = apart.as_ref().unwrap_or(node);
        let holes = self.names_kept(|me| -> Checked<Vec<Rpn>> {
            for &i in &bound {
                let c = &node.children()[i];
                if c.rpn().is_none() {
                    let var = me.binder_var(&c.text())?;
                    me.names.insert(c.text().to_string(), t!(var, "cv"));
                }
            }
            let mut holes = Vec::new();
            for (i, c) in node.children().iter().enumerate() {
                holes.push(if bound.contains(&i) && c.rpn().is_none() {
                    t!(me.binder_var(&c.text())?)
                } else {
                    me.term(c)?
                });
            }
            Ok(holes)
        })?;
        let holes = self.bound_apart(node, &bound, holes)?;
        let mut pattern = self.shaped(node, &self.pattern(node)?)?;
        // A list longer than the pattern writes builds each further element
        // on what the ones before it built (`repeats`).
        let repeat = self
            .g
            .notations
            .iter()
            .find(|n| n.writes(node))
            .and_then(|n| n.repeat.as_ref());
        if let Some(r) = repeat {
            pattern = targets::repeated(&pattern, r, holes.len());
        }
        Ok(targets::fill(&pattern, &holes))
    }

    /// A binder's `holes` with its own letter, where a hole outside its body
    /// binds that letter again, moved to a letter of its own, in the body
    /// with it: the function g on {c ∈ ℝ : P(c)} with g(c) = e is the map
    /// of t over {c ∈ ℝ : P(c)} with rule e at t. set.mm keeps a map's
    /// letter apart from its domain (`fvmptd3`, `mptex`); the domain is
    /// spelt as it is wherever the page writes it alone, the set a cited
    /// item's A is given as, and the map's letter is bound in the map
    /// alone. The letter moved to is the theorem's for that letter
    /// (`binder_var`), so the binder is written alike wherever it stands.
    fn bound_apart(
        &mut self,
        node: &Node,
        bound: &[usize],
        mut holes: Vec<Rpn>,
    ) -> Checked<Vec<Rpn>> {
        let body = self
            .binders
            .get(&node.notation())
            .map(|b| b.body_of(node))
            .unwrap_or_default();
        // A target's hole is no kernel term, and binds nothing.
        let readable =
            |rpn: &Rpn| !rpn.tokens().iter().any(|t| targets::is_hole(t.as_str()));
        if !holes.iter().all(readable) {
            return Ok(holes);
        }
        for &i in bound {
            let Some(letter) = self.to_term(&holes[i]).variable().map(str::to_string)
            else {
                continue;
            };
            let rebound = (0..holes.len()).any(|j| {
                !bound.contains(&j)
                    && !body.contains(&j)
                    && binds_somewhere(&self.to_term(&holes[j]), &letter)
            });
            if !rebound {
                continue;
            }
            let name = format!("{}{APART}", node.children()[i].text());
            let fresh = self.binder_var(&name)?;
            let mut put = state::Binding::new();
            put.insert(Symbol::of(&letter), self.var_of(&fresh));
            for j in iter::once(i).chain(body.iter().copied()) {
                let moved = self.to_term(&holes[j]).substitute(&put);
                holes[j] = self.rpn(&moved);
            }
        }
        Ok(holes)
    }

    /// `pattern` with each shape part it takes written in: `@rows1` as the
    /// set of row numbers of the matrix in hole 1, ( 1 ... n ), and `@ring1`
    /// as the field of the term's entries, or of hole 1's where the term is
    /// a number, by the shapes the checker records
    /// (`checker::shapes`).
    fn shaped(&mut self, node: &Node, pattern: &str) -> Checked<String> {
        let tokens: Vec<String> = targets::shape_parts(pattern)
            .into_iter()
            .map(str::to_string)
            .collect();
        let mut out = pattern.to_string();
        for token in tokens {
            let Some(part) = targets::shape_part(&token) else {
                continue;
            };
            let at = WrittenAt {
                path: &self.thm.path,
                line: self.at,
            };
            let child = part
                .hole
                .checked_sub(1)
                .and_then(|i| node.children().get(i));
            let shape = match child {
                Some(child) => {
                    let r = ShapeReading {
                        g: self.g,
                        targets: &self.library_read.targets,
                        met: None,
                    };
                    self.shapes_now().of(child, r, at)?
                }
                None => None,
            };
            let Some(shape) = shape else {
                return Err(self.unreached(
                    self.at,
                    format!(
                        "{} in {} takes the shape of hole {}, which the checker records none of",
                        node.notation_name(),
                        self.g.print(node),
                        part.hole
                    ),
                ));
            };
            let numbers = |me: &mut Self, size: &Node| -> Checked<String> {
                Ok(format!("c1 {} cfz co", me.term(size)?))
            };
            let stands = match part.word {
                ShapeWord::Rows => numbers(self, shape.rows())?,
                ShapeWord::Columns => numbers(self, shape.columns())?,
                // The term's own entries where it is a matrix or a vector,
                // the wider of its parts', as R·A is complex though R is
                // real; the hole's where it is a number, det(A).
                ShapeWord::Ring => "ccnfld".to_string(),
                ShapeWord::Set => {
                    return Err(self.unreached(
                        self.at,
                        format!(
                            "{} builds the set hole {} permutes, which no shape holds",
                            node.notation_name(),
                            part.hole
                        ),
                    ))
                }
            };
            let alone = Regex::new(&format!(r"(?<!\S){}(?!\S)", escape(&token)))
                .expect("a token as a pattern");
            out = alone.replace_all(&out, NoExpand(&stands)).into_owned();
        }
        Ok(out)
    }

    /// The `target` entry of the pattern this node was built from.
    ///
    /// A notation with no target is a gap in `corpus/db/notation.records` and so a
    /// person's to fix, at the line that wrote the notation.
    pub fn pattern(&self, node: &Node) -> Checked<String> {
        let Some(entries) = self.terms.get(&node.notation()) else {
            return Err(self.defect(
                self.at,
                format!(
                    "notation {} has no metamath-builds field",
                    repr(&node.notation_name())
                ),
            ));
        };
        let order = self.literals.get(&node.notation());
        let at = order
            .and_then(|o| o.iter().position(|s| *s == node.spelling()))
            .unwrap_or(0);
        let Some(found) = entries.get(at).cloned().flatten() else {
            return Err(self.defect(
                self.at,
                format!(
                    "notation {} builds no term here",
                    repr(&node.notation_name())
                ),
            ));
        };
        // A part of the group the theorem lets, which nothing on the page
        // names (`targets::contexts`).
        let mut found = found;
        let mut tokens: Vec<String> = Vec::new();
        for token in targets::contexts(&found) {
            if !tokens.iter().any(|t| t == token) {
                tokens.push(token.to_string());
            }
        }
        for token in tokens {
            let stands = match targets::GROUP_PARTS.iter().find(|(n, _)| *n == token) {
                Some((_, label)) => self.group_part(node, label),
                None if token == targets::GROUP => self.group_written(node),
                None => self.names.get(&token).cloned(),
            };
            let Some(stands) = stands else {
                return Err(self.unreached(
                    self.at,
                    format!(
                        "{} needs a graph or a group, and nothing says which",
                        node.notation_name()
                    ),
                ));
            };
            let alone = Regex::new(&format!(r"(?<!\S){}(?!\S)", escape(&token)))
                .expect("a token as a pattern");
            found = alone
                .replace_all(&found, NoExpand(&stands.to_string()))
                .into_owned();
        }
        Ok(found)
    }

    /// The structure whose set the group `group` names, which a `let` line, an
    /// obtain or a quantifier named (`name_group`).
    pub(super) fn structure_named(&self, group: &Node) -> Checked<Rpn> {
        self.names
            .get(group.text().as_str())
            .and_then(structure_of)
            .ok_or_else(|| {
                self.unreached(
                    self.at,
                    format!("{} is no group the build has named", group.text()),
                )
            })
    }

    /// The part `label`, `+g`, of the group whose elements `node` is written
    /// of (`group_written`).
    fn group_part(&self, node: &Node, label: &str) -> Option<Rpn> {
        let structure = self.group_written(node)?;
        Some(t!(structure, label, "cfv"))
    }

    /// The group whose elements `node` is written of, or sums of them, which
    /// their sorts name (`Whole::GroupElement`): the structure whose `Base`
    /// the group's own name stands for.
    fn group_written(&self, node: &Node) -> Option<Rpn> {
        let group = node.walk().iter().find_map(|n| match n.sort().full()? {
            Whole::GroupElement(g) | Whole::RingElement(g) => *g,
            Whole::Set(m) => match &**m {
                Whole::GroupElement(g) | Whole::RingElement(g) => *g,
                _ => None,
            },
            _ => None,
        })?;
        structure_of(self.names.get(group.as_str())?)
    }

    /// The item a citation in this theorem's file names, `thm:x`: one the
    /// file imports under that name, or a theorem of this file. A citation
    /// naming neither is a defect of the page, reported at the step being
    /// built, since the build reads a file the checker may have refused.
    pub fn item_cited(&self, cited: &str) -> Checked<Item<'a>> {
        let name = self.thm.names.full(cited);
        match self.items.get(&name) {
            Some(item) => Ok(*item),
            None => Err(self.unreached(self.at, checker::unresolved(cited))),
        }
    }

    /// What the step gives the letter a definition is about, found by that
    /// letter's name among its values as `instantiated` reads them
    /// (`SYNTAX.md`: a substitution names its variable). With no pair for
    /// it, the subject is the proof's letter of the same name, which the
    /// checker has found in scope at the step (`check_subjects`).
    pub fn subject_given(
        &mut self,
        name: &str,
        values: &[(String, Rpn)],
        line: usize,
    ) -> Checked<Rpn> {
        let Item::Record(item) = self.item_cited(name)? else {
            panic!("{name} is a definition of the database");
        };
        let left = self
            .in_its_names(Item::Record(item), |me| me.read_one(&item.stated()[0]))?
            .children()[0]
            .clone();
        let letter = left.leftmost().text();
        let given: IndexMap<&str, &Rpn> =
            values.iter().map(|(a, b)| (a.as_str(), b)).collect();
        if let Some(v) = given.get(letter.as_str()) {
            return Ok((*v).clone());
        }
        match self.names.get(letter.as_str()) {
            Some(own) => Ok(own.clone()),
            None => Err(self.defect(
                line,
                format!(
                    "{name} is about {letter}, which the checker finds in scope here, and the build has no name for {letter}"
                ),
            )),
        }
    }

    /// A claim of several sentences is their conjunction, in the order the
    /// text writes them: the kernel has one conclusion.
    pub fn claim_of(&mut self, written: &Written) -> Checked<Rpn> {
        let mut said = Vec::new();
        for s in written.sentences() {
            let node = self.read(&s)?;
            said.push(self.term(&node)?);
        }
        let mut whole = said[0].clone();
        for extra in &said[1..] {
            whole = t!(whole, extra, "wa");
        }
        Ok(whole)
    }

    /// Name every `let` variable, and read the hypotheses.
    ///
    /// A `let` introduces a name and says what it ranges over, and all three
    /// forms name the thing they introduce first, so all three are read the
    /// same way: name the leftmost leaf, then read the line as a claim about
    /// it.
    pub fn hypotheses(&mut self) -> Checked<Vec<Node>> {
        let mut nodes = Vec::new();
        let mut spare: Vec<&'static str> = CLASS_NAMES.to_vec();
        for h in &self.thm.hypotheses {
            let body = h.body(&self.thm.path);
            if h.kind == Intro::Let {
                let introduced = Introduction::read(body.clone());
                match &introduced.form {
                    Form::Group {
                        group, identity, ..
                    } => {
                        let structure = t!(self.class_for(&mut spare)?);
                        self.name_group(group, identity, &structure);
                        let said = self.group_said(&structure, &introduced)?;
                        nodes.push(literal(&said));
                        continue;
                    }
                    Form::Graph(line) | Form::GraphListed(line) => {
                        let structure = self.class_for(&mut spare)?;
                        let node =
                            self.graph(line, structure, &introduced, &mut spare)?;
                        nodes.push(node);
                        continue;
                    }
                    _ => {}
                }
            }
            let node = self.hypothesis_node(h.kind, &body)?;
            // `assume H is a subgroup of G` introduces H as a `let` would.
            let subgroup = h.kind == Intro::Assume && is_subgroup(&node);
            if h.kind == Intro::Let || subgroup {
                let introduced = node.leftmost().clone();
                if !introduced.text().is_empty()
                    && !self.names.contains_key(introduced.text().as_str())
                {
                    let class = t!(self.class_for(&mut spare)?);
                    self.names.insert(introduced.text().to_string(), class);
                }
                if node.notation() == MEMBERSHIP {
                    let set = self.term(&node.children()[1])?;
                    self.let_into(introduced.text().to_string(), set)?;
                }
            }
            nodes.push(node);
        }
        Ok(nodes)
    }

    /// The next class variable a `let` line's name is given. Running out is
    /// a defect, as it is in `spare_var`.
    fn class_for(&self, spare: &mut Vec<&'static str>) -> Checked<&'static str> {
        if spare.is_empty() {
            return Err(self.defect(
                self.at,
                "the let lines name more things than there are classes to name them",
            ));
        }
        Ok(spare.remove(0))
    }

    /// A group's set and its identity, named as those of `structure`. The
    /// parts its notations reach are read off the set's name
    /// (`group_part`).
    ///
    /// set.mm's group is a structure: a class W whose `Base` is the set,
    /// whose `+g` is the operation and whose `0g` is the identity. The page
    /// never writes W.
    pub fn name_group(&mut self, group: &str, identity: &str, structure: &Rpn) {
        let part = |label: &str| t!(structure, label, "cfv");
        self.names.insert(group.to_string(), part("cbs"));
        self.names.insert(identity.to_string(), part("c0g"));
    }

    /// What a group's `let` line says, in the names it is read in now: the
    /// structure is a group, and its set finite where the line says so.
    pub fn group_said(
        &mut self,
        structure: &Rpn,
        introduced: &Introduction,
    ) -> Checked<Rpn> {
        let claim = t!(structure, "cgrp", "wcel");
        let Form::Group { group, finite, .. } = &introduced.form else {
            return Err(self.defect(introduced.body.line(), "no group's `let` line"));
        };
        if *finite {
            let base = self.names[group].clone();
            return Ok(t!(claim, t!(base, "cfn", "wcel"), "wa"));
        }
        Ok(claim)
    }

    /// A graph's `let` line: the graph is the structure, its vertices are
    /// set.mm's `Vtx`, its edges the names `iEdg` sends to their ends, and
    /// `@ends` and `@deg` are the parts the notations reach (`joins`,
    /// `incident`, `degree`). The line says the structure is an undirected
    /// multigraph.
    ///
    /// A graph given in full says more: each listed vertex and edge is a
    /// class of its own, and what the line says of them
    /// (`Introduction::asserted`) is joined to the graph's being a
    /// multigraph, as one hypothesis.
    fn graph(
        &mut self,
        said: &GraphLine,
        structure: &str,
        introduced: &Introduction,
        spare: &mut Vec<&str>,
    ) -> Checked<Node> {
        let part = |label: &str| t!(structure, label, "cfv");
        self.names.insert(said.graph.clone(), t!(structure));
        self.names.insert(said.vertices.clone(), part("cvtx"));
        self.names
            .insert(said.edges.clone(), t!(part("ciedg"), "cdm"));
        for (name, label) in targets::GRAPH_PARTS {
            self.names.insert(name.to_string(), part(label));
        }
        if let Some(listing) = &said.listed {
            for name in listing.vertices.iter().chain(&listing.edges) {
                if spare.is_empty() {
                    return Err(self.defect(
                        self.at,
                        "a graph given in full names more things than there are classes to name them",
                    ));
                }
                self.names.insert(name.clone(), t!(spare.remove(0)));
            }
        }
        Ok(literal(&self.graph_said(
            said,
            &t!(structure),
            introduced,
        )?))
    }

    /// What a graph's `let` line says, in the names it is read in now: the
    /// structure is an undirected multigraph, and where the graph is given
    /// in full, what the line says of its vertices and edges as well. A
    /// theorem's own line says it of its own names (`graph`); a citation
    /// of a theorem asks it of the citing proof's.
    pub fn graph_said(
        &mut self,
        said: &GraphLine,
        structure: &Rpn,
        introduced: &Introduction,
    ) -> Checked<Rpn> {
        let graph = t!(structure, "cumgr", "wcel");
        let mut hypothesis = graph.clone();
        if let Some(listing) = &said.listed {
            let mut listed: Option<Rpn> = None;
            let mut join = |part: Rpn| {
                listed = Some(match listed.take() {
                    Some(so_far) => t!(so_far, part, "wa"),
                    None => part,
                });
            };
            let mut parts = Vec::new();
            let reader = |part: &Written| self.read_one(part);
            for node in introduced.asserted_by(&reader, self.g, &self.sorts_now)? {
                parts.push(self.term(&node)?);
            }
            // Each listed thing is a set, in the kernel's sense, which the
            // page never says: set.mm's {A, B} holds A only where A is one.
            for name in listing.vertices.iter().chain(&listing.edges) {
                parts.push(t!(self.names[name], "cvv", "wcel"));
            }
            for part in parts {
                join(part);
            }
            // The graph's being a multigraph is joined last, at the top of
            // the conjunction, where a step taking the line apart reaches
            // it first; the listing below it is what `inspection` reads.
            if let Some(listed) = listed {
                hypothesis = t!(listed, graph, "wa");
            }
        }
        Ok(hypothesis)
    }

    /// Each definition the theorem sees from outside it: those its file
    /// writes above it and those it imports.
    pub fn visible_outside(&self) -> Vec<&'a Visible> {
        visible(self.scopes, self.thm.scope, self.thm.line)
    }

    /// The label a definition from outside the theorem is held under: its own
    /// where its file is this theorem's, and the label on the import where it
    /// is imported, so a step cites it as the page does. An import that gives
    /// no label is one no line writes out (`check_definitions`), and the
    /// define is held under a key no line can cite, so a step resting on it
    /// names something it does not cite and is refused as any such step is.
    pub fn outside_label(&self, name: &str, d: &DefineLine, src: ScopeId) -> String {
        if src == self.thm.scope {
            return d.label.clone();
        }
        match self.scopes[self.thm.scope].import_label(name) {
            Some(label) => label.to_string(),
            None => format!("the define of {name}"),
        }
    }

    /// The labels of the defines whose names a hypothesis of the theorem
    /// writes, which the statement writes out by their rules
    /// (`sorts::statement_definitions`): each such name its sentence holds,
    /// by its define's label. A sequence by recursion is written out another
    /// way (`recursion_terms`), and is not among them.
    pub fn hypothesis_defines(&self, label: &str) -> Vec<String> {
        let sentences = self.line_sentences(label, &self.lines);
        let stated = &self.checked.statement_definitions;
        sentences
            .iter()
            .flat_map(Node::names)
            .filter(|name| stated.contains_key(name))
            .filter_map(|name| {
                let term = self.names.get(&name)?;
                let [var, cv] = term.tokens() else {
                    return None;
                };
                if *cv != "cv" {
                    return None;
                }
                self.defined_by.get(var.as_str()).cloned()
            })
            .collect()
    }

    /// Whether `label` is one of the theorem's own hypotheses, which the
    /// statement says, and the kernel holds, with its defines written out.
    pub fn is_hypothesis(&self, label: &str) -> bool {
        self.thm
            .hypotheses
            .iter()
            .any(|h| h.label.as_deref() == Some(label))
    }

    /// A definition from outside the theorem, written out, as a term: its
    /// rule, or for a function the map from its domain to its rule.
    pub fn outside_term(&mut self, made: &Defined) -> Checked<Rpn> {
        let rule = match made {
            Defined::Term(t) => {
                let said = self.term(t)?;
                return self.apart(&said);
            }
            Defined::Rule(rule) => rule.clone(),
        };
        let mut vars = Vec::new();
        for p in &rule.params {
            vars.push(self.binder_var(&p.name)?);
        }
        let (body, overs) = self.names_kept(|me| -> Checked<(Rpn, Vec<Rpn>)> {
            for (p, var) in rule.params.iter().zip(&vars) {
                me.names.insert(p.name.clone(), t!(var, "cv"));
            }
            let body = me.term(&rule.body)?;
            let mut overs = Vec::new();
            for p in &rule.read {
                overs.push(me.term(&p.domain)?);
            }
            Ok((body, overs))
        })?;
        let made = map_over(&vars, &overs, body);
        self.apart(&made)
    }

    /// The labels of this proof's defines by recursion that a citation of
    /// `other` reads, one for each sequence its statement defines so
    /// (`in_its_names`).
    pub fn recursions_read(&self, other: &Theorem) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        for (_, r) in other.stated_recursions() {
            for name in &r.names {
                if let Some((label, _)) = self.recursion_named(name) {
                    if !out.contains(&label) {
                        out.push(label);
                    }
                }
            }
        }
        out
    }

    /// The label of the define by recursion of this proof that names `name`,
    /// and the set.mm term of that sequence (`recursion_terms`), where one
    /// does.
    pub fn recursion_named(&self, name: &str) -> Option<(String, Rpn)> {
        self.recursion_maps
            .iter()
            .find_map(|(label, maps)| Some((label.clone(), maps.get(name)?.clone())))
    }

    /// A term whose bound names are ones nothing else is using.
    ///
    /// A `define` names a thing by a body that binds a name of its own, and
    /// the proof may go on to fix a name spelt the same way. Only the names
    /// the body binds are moved: a name the proof already holds keeps its
    /// meaning. A recursion's function in the body keeps its letters, spares
    /// no name takes (`recurrence`), so that it is the one term it is
    /// wherever else it stands and a step taken at it finds how it is built.
    pub fn apart(&mut self, rpn: &Rpn) -> Checked<Rpn> {
        let whole = self.to_term(rpn);
        let mut binding = state::Binding::new();
        // The letters a phrase's meaning binds are no page letter's
        // (`phrase_bound`), and stay, so that f′ in a define is the f′ a line
        // writes.
        let mut holds = self.names_held();
        holds.extend(self.phrase_bound().iter().cloned());
        let mut built = BTreeSet::new();
        let mut rest = vec![whole.clone()];
        while let Some(part) = rest.pop() {
            if self.recursions.contains_key(&self.rpn(&part)) {
                built.extend(part.names().iter().copied());
                continue;
            }
            rest.extend(part.children().iter().cloned());
        }
        for said in whole.names().iter().filter(|n| !built.contains(*n)) {
            let Some(label) = self.b.flabel.get(said) else {
                continue;
            };
            if !holds.contains(label.as_str()) && self.is_setvar(&label) {
                let fresh = self.spare_var()?;
                binding.insert(*said, self.var_of(&fresh));
            }
        }
        Ok(self.rpn(&whole.substitute(&binding)))
    }

    /// Every sentence of a step's claim, as trees.
    pub fn said(&self, step: &Step) -> Checked<Vec<Node>> {
        step.claim
            .sentences()
            .iter()
            .map(|s| self.read(s))
            .collect()
    }

    /// The sentence of an item an obtain at `line` takes its "there is"
    /// from: the one the checker found it in (`Cited::obtained`), of the
    /// group its citation takes, from wherever the item's statement lives.
    pub fn obtained_from(
        &self,
        item: Item,
        cited: &Cited,
        line: usize,
    ) -> Checked<Written> {
        // The record counts the sentence across all the item's groups.
        let sentences = match item {
            Item::Theorem(t) => t.stated().sentences(),
            Item::Record(r) => r.stated().iter().flat_map(|s| s.sentences()).collect(),
        };
        match cited.obtained.and_then(|i| sentences.get(i)) {
            Some(s) => Ok(Written::new(s.text(), s.path(), s.line())),
            None => Err(self.unreached(
                line,
                format!(
                    "the checker found no \"there is\" in {} to obtain from",
                    cited.item
                ),
            )),
        }
    }

    /// The setvar a binder's name stands for: the letter's own label where
    /// it names a setvar no phrase the theorem meets binds (`phrase_bound`),
    /// no symbol's function does (`symbol_letters`) and no other name
    /// stands for (`written_as`), and a spare otherwise —
    /// the same one every time, since the name is one name wherever the
    /// proof writes it.
    pub fn binder_var(&mut self, name: &str) -> Checked<String> {
        if let Some(v) = self.bound_as.get(name) {
            return Ok(v.clone());
        }
        // A letter's own variable, unless another name already stands for
        // it: a block's `let X` may have been given `t`'s variable.
        let label = match self.b.flabel.get(name) {
            Some(l)
                if self.is_setvar(&l)
                    && !self.phrase_bound().contains(l.as_str())
                    && !self.symbol_letters.iter().any(|drawn| *drawn == *l)
                    && self
                        .written_as
                        .get(l.as_str())
                        .is_none_or(|other| other == name) =>
            {
                l.to_string()
            }
            _ => self.spare_var()?,
        };
        self.bound_as.insert(name.to_string(), label.clone());
        self.written_as.insert(label.clone(), name.to_string());
        Ok(label)
    }

    /// The variable a fixed name takes: its own letter where nothing else is
    /// holding it, because the claim the block states binds that letter and
    /// the two have to agree, and where no phrase the theorem meets binds
    /// it (`phrase_bound`), nor a symbol's function (`symbol_letters`); a
    /// spare otherwise.
    pub fn fixed_var(&mut self, name: &str, scope: &Rpn) -> Checked<String> {
        let mut held = self.names_held();
        held.extend(self.phrase_bound().iter().cloned());
        held.extend(self.symbol_letters.iter().cloned());
        for t in scope.tokens() {
            if self
                .b
                .sigs
                .get(t.as_str())
                .is_some_and(|s| s.kind == Kind::Float)
            {
                held.insert(t.to_string());
            }
        }
        let own = self.b.flabel.get(name);
        let own = match own {
            Some(o)
                if self.is_setvar(&o)
                    && !held.contains(o.as_str())
                    && !self.taken.contains(o.as_str()) =>
            {
                o.to_string()
            }
            _ => self.spare_var()?,
        };
        self.bound_as.insert(name.to_string(), own.clone());
        self.written_as.insert(own.clone(), name.to_string());
        Ok(own)
    }

    /// The variable of the name a block's `let` line fixes, `node` what the
    /// line says: the name's own (`fixed_var`), and where the set it is in
    /// binds the name again, `t ∈ {t ∈ ℝ : P(t)}`, one apart from the
    /// set's, as the claim the block proves reads its letter
    /// (`bound_apart`).
    pub fn let_var(&mut self, node: &Node, scope: &Rpn) -> Checked<String> {
        let name = node.leftmost().text();
        let rebound = node.children().iter().skip(1).any(|part| {
            part.walk().iter().any(|n| {
                self.bound_holes(n)
                    .iter()
                    .any(|&at| n.children()[at].text() == name)
            })
        });
        match rebound {
            true => self.fixed_var(&format!("{name}{APART}"), scope),
            false => self.fixed_var(&name, scope),
        }
    }

    /// A kernel variable no name in this proof is already standing for.
    ///
    /// Running out is raised, not declined: it is the tool at its limit, a
    /// proof introducing more names than the kernel has letters.
    pub fn spare_var(&mut self) -> Checked<String> {
        let mut held = self.names_held();
        held.extend(self.reserved.iter().cloned());
        held.extend(self.bound_as.values().cloned());
        held.extend(self.phrase_bound().iter().cloned());
        held.extend(self.symbol_letters.iter().cloned());
        while !self.spare.is_empty() && held.contains(&self.spare[0]) {
            self.spare.remove(0);
        }
        if self.spare.is_empty() {
            return Err(
                self.defect(self.at, "no variable left to introduce a name with")
            );
        }
        Ok(self.spare.remove(0))
    }

    /// The tree with its leaves turned into the terms they stand for, so a
    /// definition's body means what it meant before the names change back.
    /// A binder's own variable is left alone: it stands for itself. So is a
    /// matrix or vector letter, which the theorem's own `let` fixes and no
    /// later name changes, and whose shape a term built on it is written
    /// by (`shaped`).
    pub fn freeze(&mut self, node: &Node) -> Checked<Node> {
        if node.is_name()
            && self
                .checked
                .shapes
                .letters
                .contains_key(node.text().as_str())
        {
            return Ok(node.clone());
        }
        if node.children().is_empty() {
            let said = self.term(node)?;
            // The group an element is of names the operation of a product or
            // a power of it (`group_part`).
            if let Some(Whole::GroupElement(Some(_)) | Whole::RingElement(Some(_))) =
                node.sort().full()
            {
                return Ok(Node::literal_of(node.sort().clone(), &said));
            }
            return Ok(literal(&said));
        }
        // A library function's name stands for no term, and stays as written.
        if self.library_application(node).is_some() {
            let mut kids = vec![node.children()[0].clone()];
            for c in &node.children()[1..] {
                kids.push(self.freeze(c)?);
            }
            return Ok(node.with_children(kids));
        }
        let bound = self.bound_holes(node);
        self.names_kept(|me| -> Checked<Node> {
            for &i in &bound {
                let said = node.children()[i].text().to_string();
                let var = me.binder_var(&said)?;
                me.names.insert(said, t!(var, "cv"));
            }
            let mut kids = Vec::new();
            for (i, c) in node.children().iter().enumerate() {
                kids.push(if bound.contains(&i) {
                    c.clone()
                } else {
                    me.freeze(c)?
                });
            }
            Ok(node.with_children(kids))
        })
    }
}
