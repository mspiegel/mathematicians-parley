//! What each item asks a citation to supply, read once into patterns.

use std::borrow::Cow;
use std::cell::OnceCell;
use std::collections::BTreeSet;
use std::ops::Deref;
use std::slice;
use std::sync::Arc;

use indexmap::IndexMap;

use crate::corpus::define::KindSaid;
use crate::corpus::{Intro, Record, RecordKind, Theorem};
use crate::formula::notation_id::NotationId;
use crate::formula::page::{self, chain_links, chain_pairs, Written};
use crate::formula::{Binds, Grammar, Node, Sorts};
use crate::matching::{
    expand, free_names, Binding, Context, Defined, Definitions, FxIndexMap, FxIndexSet,
    Unfolds,
};
use crate::memo::Memo;
use crate::methods::terms::{GroupSlot, PhraseMeaning, Targets};
use crate::notations::{
    APPLICATION, APPLICATION_TO_SEVERAL, EQUALITY, EQUAL_CHAIN, FUNCTION_TYPE, IN, MAP,
    MEMBERSHIP, NUMBER_SYSTEMS,
};
use crate::regex;
use crate::sorts::introduction::{Form, Introduction};
use crate::sorts::{sorts_of_statement, statement_definitions, Env};

use super::supply::names_of;
use crate::checker::record::ItemReading;
use crate::checker::shapes::Shapes;
use crate::checker::written;
use crate::corpus::Item;
use crate::rules::System;
use crate::{matching, targets};

/// Where an item writes a fact it asks: its hypothesis line, counted from 0
/// among the item's, and the sentence of that line, or the part a `let`
/// line asserts (`Introduction::asserted`), counted from 0. A backend
/// that states the item names its hypotheses by the same place, and finds
/// where a citation supplies each by it (`Supplied::at`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HypothesisAt {
    pub line: usize,
    pub sentence: usize,
}

/// A fact a group asks.
#[derive(Clone, Debug)]
pub struct Want {
    /// The text it was read from.
    pub text: String,
    pub tree: Node,
    pub at: HypothesisAt,
}

/// A `let` line of an item that names a thing of a kind
/// (`Library::kind_lines`): where the item writes it, and the item's letter
/// for the thing.
#[derive(Clone, Debug)]
pub struct KindLine {
    pub at: HypothesisAt,
    pub letter: String,
}

/// A `let` line of an item that lets a group (`Library::group_lines`), by
/// the item's letters for it.
#[derive(Clone, Debug)]
pub struct GroupLine {
    /// The letter for the group's set of elements, G of `G be a group …`.
    pub group: String,
    /// The letter for its identity, e of `… and identity e`.
    pub identity: String,
}

impl GroupLine {
    /// The group a `let` line lets; None for a line of another form.
    pub fn of(introduced: &Introduction) -> Option<Self> {
        let Form::Group {
            group, identity, ..
        } = &introduced.form
        else {
            return None;
        };
        Some(GroupLine {
            group: group.clone(),
            identity: identity.clone(),
        })
    }
}

/// An item's hypotheses, each with its kind, and the sorts they are read
/// with (`Library::hypotheses_of`).
struct ItemHypotheses<'s> {
    said: Vec<(Intro, Written)>,
    sorts: &'s Sorts,
}

/// One `then` group of an item.
pub struct Group {
    /// What it asks for, in the order the item writes it.
    pub wants: Vec<Want>,
    /// The sentences it concludes.
    pub gives: Vec<Node>,
    /// The library's functions it applies, which are no letters of its: a
    /// citation of `lowest-terms-parts` cannot make denom stand for numer.
    pub functions: BTreeSet<String>,
    /// Whether the item is the definition a define stands for, whose
    /// sentence giving its name a map is read at a point of the map's
    /// domain as well (`Way::AtAPoint`).
    pub defines: bool,
}

impl Group {
    /// The facts it asks, read, in order.
    pub fn asked(&self) -> impl Iterator<Item = &Node> {
        self.wants.iter().map(|w| &w.tree)
    }

    /// The letters a citation of the group gives values: those free in
    /// what it asks for and concludes (`free_names`), and the point each
    /// of its readings at a point is taken at (`Reading::point`).
    pub fn given_letters(&self, library: &Library) -> BTreeSet<String> {
        let mut out = self.free_names(&library.ctx.binders);
        out.extend(self.points(library));
        out
    }

    /// The point each of the group's readings at a point is taken at, a
    /// letter none of its sentences writes (`Way::AtAPoint`).
    pub fn points(&self, library: &Library) -> BTreeSet<String> {
        self.gives
            .iter()
            .flat_map(|said| readings(said, self, library))
            .filter_map(|r| r.point)
            .collect()
    }

    /// The letters free in what the group asks for and concludes: the
    /// item's own, which a citation gives values for, and not those a
    /// binder in it holds.
    pub fn free_names(
        &self,
        binders: &FxIndexMap<NotationId, Binds>,
    ) -> BTreeSet<String> {
        self.asked()
            .chain(&self.gives)
            .flat_map(|t| free_names(t, binders))
            .collect()
    }

    /// The group with each letter a binder in it holds, where the letter is
    /// free elsewhere in the group, spelt apart (`matching::bound_apart`):
    /// the item's free n and the n of its own "for all n ∈ ℕ, f(n) > 0" are
    /// two letters, and a citation puts its value for the free one only.
    fn bound_apart(self, binders: &FxIndexMap<NotationId, Binds>) -> Group {
        let free = self.free_names(binders);
        let used: BTreeSet<String> = self
            .asked()
            .chain(&self.gives)
            .flat_map(|t| t.names())
            .collect();
        let apart = |t: &Node| matching::bound_apart(t, &free, &used, binders);
        let wants = self
            .wants
            .iter()
            .map(|w| Want {
                tree: apart(&w.tree),
                ..w.clone()
            })
            .collect();
        let gives = self.gives.iter().map(apart).collect();
        Group {
            wants,
            gives,
            ..self
        }
    }

    /// The item's letters among the names in `trees`: each but the
    /// library's functions it applies.
    pub fn letters(&self, trees: &[Node]) -> BTreeSet<String> {
        let mut out = names_of(trees);
        out.retain(|n| !self.functions.contains(n));
        out
    }
}

/// Every fact the groups ask, in order.
fn wants_of(groups: &[Group]) -> Vec<Want> {
    groups
        .iter()
        .flat_map(|g| g.wants.iter().cloned())
        .collect()
}

/// Every sentence the groups conclude, in order.
fn gives_of(groups: &[Group]) -> Vec<Node> {
    groups
        .iter()
        .flat_map(|g| g.gives.iter().cloned())
        .collect()
}

/// Whether two lists of trees are written alike, tree for tree. A build
/// cites a record's proof in the record's place, so a citation matched to
/// how the record writes its statement is built from how the proof writes
/// it, and the two are compared as written.
fn written_alike(a: &[Node], b: &[Node]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.spelt_alike(y))
}

/// Each define's rule with every letter it binds that `names` uses spelt
/// with a letter neither uses (`matching::bound_apart`).
fn defines_apart(
    own: &Definitions,
    names: &BTreeSet<String>,
    binders: &FxIndexMap<NotationId, Binds>,
) -> Definitions {
    let apart = |t: &Node| {
        let used: BTreeSet<String> = names.union(&t.names()).cloned().collect();
        matching::bound_apart(t, names, &used, binders)
    };
    own.iter()
        .map(|(name, defined)| {
            let spelt = match defined {
                Defined::Term(t) => Defined::Term(apart(t)),
                Defined::Rule(rule) => {
                    let mut rule = rule.clone();
                    rule.body = apart(&rule.body);
                    Defined::Rule(rule)
                }
            };
            (name.clone(), spelt)
        })
        .collect()
}

/// The library's functions the trees apply: a name applied, `denom(x)`,
/// that the library defines and the item has in scope, and that no `let`
/// line of the item introduces as its own.
fn applied_functions<'t>(
    trees: impl IntoIterator<Item = &'t Node>,
    lines: &[(Intro, Written)],
    sorts: &Sorts,
    env: Env,
) -> BTreeSet<String> {
    let own: BTreeSet<String> = lines
        .iter()
        .filter(|(kind, _)| *kind == Intro::Let)
        .filter_map(|(_, body)| {
            Introduction::read(body.clone()).name().map(str::to_string)
        })
        .collect();
    trees
        .into_iter()
        .flat_map(|tree| library_functions(tree, env.g))
        .filter(|f| sorts.imported.contains(f.as_str()) && !own.contains(f))
        .collect()
}

/// Each name a tree applies that is one of the library's functions, `denom`
/// of `denom(x)`.
pub fn library_functions(tree: &Node, g: &Grammar) -> Vec<String> {
    tree.walk()
        .into_iter()
        .filter_map(|node| match (node.notation(), node.children().first()) {
            (APPLICATION | APPLICATION_TO_SEVERAL, Some(head)) if head.is_name() => {
                Some(head.text().to_string())
            }
            _ => None,
        })
        .filter(|f| g.functions.contains_key(f.as_str()))
        .collect()
}

/// A theorem this corpus proves, as a citation of it reads it: the theorem,
/// and the sort of each name its statement settles. The checker lends the
/// sorts it read the whole theorem with; the build reads them off the
/// statement, which is all a citation reads, and owns them.
#[derive(Clone)]
pub struct Proved<'a> {
    pub thm: &'a Theorem,
    pub sorts: Cow<'a, Sorts>,
}

/// What each item asks a citation to supply.
///
/// Only the hypotheses that are facts. `let X be a set`, `let P be a point`
/// and a function type declare a variable and are filled by the
/// instantiation, which is what Metamath calls a floating hypothesis; a
/// membership and an `assume` are essential and a step citing the item has
/// to supply them.
///
/// A record with two `then` groups states each conclusion under the
/// hypotheses written above it, so the groups are kept apart and a citation
/// satisfies any one of them. Items are asked for by their full name.
pub struct Library<'a> {
    pub env: Env<'a>,
    records: &'a [Record],
    /// The sort of each name an item record's statement uses, by the
    /// record's place in `records`.
    record_sorts: Cow<'a, IndexMap<usize, Sorts>>,
    items: IndexMap<String, usize>,
    proved: IndexMap<String, Proved<'a>>,
    cache: Memo<String, Option<Arc<Vec<Group>>>>,
    /// Every item's groups as the checker read them, where this library is
    /// the build's: it then reads no item itself (`read_by_checker`).
    read_by_checker: Option<&'a IndexMap<String, Option<Arc<Vec<Group>>>>>,
    /// Which notations are a universal over a set, a membership and a
    /// negation, taken from what they target in the kernel rather than
    /// named here; an existential, a conjunction, an implication and a
    /// biconditional are the context's (`Context::existences`,
    /// `conjunctions`, `implications`, `biconditionals`).
    pub every: FxIndexSet<NotationId>,
    pub members: FxIndexSet<NotationId>,
    pub negations: FxIndexSet<NotationId>,
    pub ctx: Context,
    /// The notations' and library functions' targets, which the deciders
    /// read a term by (`methods::terms`).
    pub targets: Targets,
    /// `place_systems`, read once.
    places: OnceCell<Arc<PlaceSystems>>,
}

/// The library as one citation reads it: with the defines the citing step
/// cites, which a match or comparison reads out where the other tree asks
/// for what one names (`matching::Reading`). It stands for the library
/// wherever one is asked for, and its matches read through `reading`.
#[derive(Clone, Copy)]
pub struct Cite<'l, 'a> {
    pub library: &'l Library<'a>,
    pub unfolds: Option<&'l Unfolds>,
}

impl<'l, 'a> Cite<'l, 'a> {
    /// The library read with no defines to read out.
    pub fn plain(library: &'l Library<'a>) -> Cite<'l, 'a> {
        Cite {
            library,
            unfolds: None,
        }
    }

    /// What a match or comparison of this citation reads with.
    pub fn reading(&self) -> matching::Reading<'l> {
        match self.unfolds {
            Some(unfolds) => matching::Reading::with(&self.library.ctx, unfolds),
            None => matching::Reading::plain(&self.library.ctx),
        }
    }
}

impl<'a> Deref for Cite<'_, 'a> {
    type Target = Library<'a>;
    fn deref(&self) -> &Library<'a> {
        self.library
    }
}

/// The number system each place of a notation is in, by the definition
/// that defines it: `definition divides` lets d and n in ℤ, so both places
/// of "d divides n" are in ℤ. None at a place the definition leaves open.
pub type PlaceSystems = FxIndexMap<NotationId, Vec<Option<System>>>;

regex!(FIRST_WORD, r"^[a-z0-9-]+");

impl<'a> Library<'a> {
    /// `record_sorts` holds every item record's sorts, and `proved` gives
    /// the theorems a citation may name besides the records, each by its
    /// full name.
    pub fn new(
        records: &'a [Record],
        record_sorts: Cow<'a, IndexMap<usize, Sorts>>,
        proved: IndexMap<String, Proved<'a>>,
        env: Env<'a>,
    ) -> Library<'a> {
        let mut items = IndexMap::new();
        for (i, r) in records.iter().enumerate() {
            if r.kind.is_item() {
                items.insert(r.qualified(), i);
            }
        }
        let ctx = Context::new(env.g, records);
        let targets = Targets::of(env.g, records).with_phrases(phrase_meanings(
            records,
            &record_sorts,
            env.g,
        ));
        let mut lib = Library {
            env,
            records,
            record_sorts,
            items,
            proved,
            cache: Memo::default(),
            read_by_checker: None,
            every: FxIndexSet::default(),
            members: FxIndexSet::default(),
            negations: FxIndexSet::default(),
            ctx,
            targets,
            places: OnceCell::new(),
        };
        // A metamath field may say more after the target, as "wral over a
        // power set" does, so the target is its first word.
        for r in records {
            if r.kind != RecordKind::Notation {
                continue;
            }
            let Some(first) = FIRST_WORD.find(str::trim(r.syntax())) else {
                continue;
            };
            let set = match first.as_str() {
                "wral" => &mut lib.every,
                "wcel" => &mut lib.members,
                "wn" => &mut lib.negations,
                _ => continue,
            };
            set.insert(NotationId::of(&r.name));
        }
        lib
    }

    /// The build's library: `new`, with every item's groups as the checker
    /// read them (`all_groups`), so that it reads no item again.
    pub fn read_by_checker(
        records: &'a [Record],
        record_sorts: Cow<'a, IndexMap<usize, Sorts>>,
        proved: IndexMap<String, Proved<'a>>,
        env: Env<'a>,
        groups: &'a IndexMap<String, Option<Arc<Vec<Group>>>>,
    ) -> Library<'a> {
        Library {
            read_by_checker: Some(groups),
            ..Library::new(records, record_sorts, proved, env)
        }
    }

    /// The item of that full name, a record or a theorem this corpus proves.
    pub fn item(&self, name: &str) -> Option<Item<'a>> {
        if let Some(&i) = self.items.get(name) {
            return Some(Item::Record(&self.records[i]));
        }
        self.proved.get(name).map(|k| Item::Theorem(k.thm))
    }

    /// The sorts the item of that full name is read with, a record's or a
    /// theorem's this corpus proves: what each of its letters is.
    pub fn item_sorts(&self, name: &str) -> Option<&Sorts> {
        match self.items.get(name) {
            Some(i) => self.record_sorts.get(i),
            None => self.proved_sorts(name),
        }
    }

    /// The sorts a theorem this corpus proves, of that full name, is read
    /// with (`Proved`).
    pub fn proved_sorts(&self, name: &str) -> Option<&Sorts> {
        self.proved.get(name).map(|k| k.sorts.as_ref())
    }

    /// What a theorem this corpus proves, of that full name, supposes and
    /// concludes, a tree for each sentence, with its defines' names kept.
    pub fn stated_as_written(&self, name: &str) -> Vec<Node> {
        let Some(k) = self.proved.get(name) else {
            return Vec::new();
        };
        let facts = self.facts(&self.proved_hypotheses(k), &k.sorts);
        let conclusion =
            Written::new(&k.thm.conclusion, &k.thm.path, k.thm.conclusion_line);
        let mut out: Vec<Node> = facts.into_iter().map(|w| w.tree).collect();
        out.extend(self.trees(&[conclusion], &k.sorts));
        out
    }

    /// The groups of the item of that full name, or None where no item has
    /// it.
    pub fn groups(&self, name: &str) -> Option<Arc<Vec<Group>>> {
        if let Some(read) = self.read_by_checker {
            return read.get(name).cloned().flatten();
        }
        self.cache
            .get_or_make(name, || self.read(name).map(Arc::new))
    }

    /// The names a graph given in full in a `let` line of the theorem of
    /// that full name gives: the graph, its vertices and edges, and each
    /// vertex and edge it lists. They are no letters a citation chooses: the
    /// line lists those things, and a step citing the theorem means by each
    /// name what it means by it itself, as the elaborator reads it
    /// (`cite_corpus`). Left free, the listed names are matched every way
    /// the graph's symmetries allow, and Königsberg's seven bridges allow
    /// more than a search can try.
    pub fn listed_names(&self, name: &str) -> Vec<String> {
        let Some(k) = self.proved.get(name) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for h in k.thm.hypotheses.iter().filter(|h| h.kind == Intro::Let) {
            let introduced = Introduction::read(h.body(&k.thm.path));
            if let Form::GraphListed(line) = introduced.form {
                out.extend([
                    line.graph.clone(),
                    line.vertices.clone(),
                    line.edges.clone(),
                ]);
                if let Some(listing) = &line.listed {
                    out.extend(listing.vertices.iter().cloned());
                    out.extend(listing.edges.iter().cloned());
                }
            }
        }
        out
    }

    /// What the `let` lines of the item of that full name say its functions
    /// map between, `g : D → ℝ`, as trees in the item's own letters. The
    /// groups leave these out, since a function the theorem has asks
    /// nothing; one the citing proof defines is asked it in a requires line.
    pub fn function_types(&self, name: &str) -> Vec<Node> {
        self.function_type_lines(name)
            .into_iter()
            .map(|w| w.tree)
            .collect()
    }

    /// What the `let` lines of the item of that full name say of each matrix
    /// and vector, `A ∈ the n × n matrices over ℝ`, in the item's own
    /// letters. The groups leave these out, as they do a function's type:
    /// the citing proof's own let says them once. Each with where the item
    /// writes it.
    pub fn shapes_said(&self, name: &str) -> Vec<Want> {
        let Some(h) = self.hypotheses_of(name) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for (line, (kind, body)) in h.said.into_iter().enumerate() {
            if kind != Intro::Let {
                continue;
            }
            let text = body.text().to_string();
            let introduced = Introduction::read(body);
            if !matches!(introduced.form, Form::Matrix { .. } | Form::Vector { .. }) {
                continue;
            }
            // A let the item's own check has read; one that does not read
            // is that check's to report.
            if let Ok(said) = introduced.asserted(self.env.g, h.sorts) {
                for (sentence, tree) in said.into_iter().enumerate() {
                    out.push(Want {
                        text: text.clone(),
                        tree,
                        at: HypothesisAt { line, sentence },
                    });
                }
            }
        }
        out
    }

    /// `shapes_said` of every item a citation may name, by its full name.
    pub fn all_shapes_said(&self) -> IndexMap<String, Vec<Want>> {
        self.items
            .keys()
            .chain(self.proved.keys())
            .map(|name| (name.clone(), self.shapes_said(name)))
            .filter(|(_, said)| !said.is_empty())
            .collect()
    }

    /// The shapes of the letters the item of that full name states: those
    /// its `let` lines introduce, and the values of those a binder of its
    /// statement types into a set of matrices or vectors
    /// (`Shapes::read_binders`). A citation's build reads the item's
    /// statement in these, its letters being the item's own and not the
    /// citing proof's.
    pub fn statement_shapes(&self, name: &str) -> Option<Shapes> {
        let h = self.hypotheses_of(name)?;
        let mut out = Shapes::default();
        let mut said = Vec::new();
        for (kind, body) in h.said {
            if kind == Intro::Let {
                out.read_let(&Introduction::read(body.clone()), self.env.g, h.sorts);
            }
            said.push(body);
        }
        match self.items.get(name) {
            Some(&i) => said.extend(self.records[i].stated()),
            None => said.extend(self.proved.get(name).map(|k| k.thm.stated())),
        }
        let trees = self.trees(&said, h.sorts);
        for tree in &trees {
            out.read_binders(tree);
        }
        out.read_bound_letters(&trees);
        Some(out)
    }

    /// `statement_shapes` of every item a citation may name whose
    /// statement gives a letter a shape, by its full name.
    pub fn all_statement_shapes(&self) -> IndexMap<String, Shapes> {
        self.items
            .keys()
            .chain(self.proved.keys())
            .filter_map(|name| Some((name.clone(), self.statement_shapes(name)?)))
            .filter(|(_, shapes)| {
                !shapes.letters.is_empty() || !shapes.values.is_empty()
            })
            .collect()
    }

    /// `function_types`, each with where the item writes it.
    pub fn function_type_lines(&self, name: &str) -> Vec<Want> {
        match self.hypotheses_of(name) {
            Some(h) => self.function_lines(h.said, h.sorts),
            None => Vec::new(),
        }
    }

    /// The `let` lines of the item of that full name that name a thing of a
    /// kind the page never states of it, each with the item's letter for
    /// the thing: a set, a point, an element, a group, a graph, the sethood
    /// of `a ∉ X`, and the type of `f : A → B be one-to-one`. What set.mm
    /// asks of them, A ∈ V or G ∈ Grp, is the build's own; where the
    /// citing proof says the thing is one is the checker's to record
    /// (`Cited::kinds`).
    pub fn kind_lines(&self, name: &str) -> Vec<KindLine> {
        let Some(h) = self.hypotheses_of(name) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for (line, (kind, body)) in h.said.into_iter().enumerate() {
            if kind != Intro::Let {
                continue;
            }
            let introduced = Introduction::read(body);
            let of_kind = matches!(
                introduced.form,
                Form::Set(_)
                    | Form::Point(_)
                    | Form::Element(_)
                    | Form::NotIn(_)
                    | Form::Group { .. }
                    | Form::Graph(_)
                    | Form::GraphListed(_)
                    | Form::FunctionBeing { .. }
                    | Form::Matrix { .. }
                    | Form::Vector { .. }
            );
            if let (true, Some(letter)) = (of_kind, introduced.name()) {
                out.push(KindLine {
                    at: HypothesisAt { line, sentence: 0 },
                    letter: letter.to_string(),
                });
            }
        }
        out
    }

    /// What the `let` lines of the item of that full name say of a group
    /// beyond naming it, `G is finite` of `G be a finite group with …`,
    /// each with where the item writes it. The groups leave these out, as
    /// they do a function's type; a citation supplies them all the same.
    pub fn group_assertion_lines(&self, name: &str) -> Vec<Want> {
        match self.hypotheses_of(name) {
            Some(h) => self.finite_group_lines(h.said, h.sorts),
            None => Vec::new(),
        }
    }

    /// The `let` lines of the item of that full name that let a group, finite
    /// or not, each by the item's letters for its set and its identity.
    pub fn group_lines(&self, name: &str) -> Vec<GroupLine> {
        let Some(h) = self.hypotheses_of(name) else {
            return Vec::new();
        };
        h.said
            .into_iter()
            .filter(|(kind, _)| *kind == Intro::Let)
            .filter_map(|(_, body)| GroupLine::of(&Introduction::read(body)))
            .collect()
    }

    /// The hypotheses of the item of that full name, a record or a theorem
    /// this corpus proves, with the sorts they are read with; None for any
    /// other name.
    fn hypotheses_of(&self, name: &str) -> Option<ItemHypotheses<'_>> {
        if let Some(&i) = self.items.get(name) {
            return Some(ItemHypotheses {
                said: self.record_hypotheses(i),
                sorts: &self.record_sorts[&i],
            });
        }
        let k = self.proved.get(name)?;
        Some(ItemHypotheses {
            said: self.proved_hypotheses(k),
            sorts: &k.sorts,
        })
    }

    /// The hypotheses of the record at `i` in `records`, each with its kind.
    fn record_hypotheses(&self, i: usize) -> Vec<(Intro, Written)> {
        let record = &self.records[i];
        record
            .hypotheses
            .iter()
            .map(|h| (h.kind, h.body(&record.path)))
            .collect()
    }

    /// The hypotheses of a theorem this corpus proves, each with its kind.
    fn proved_hypotheses(&self, k: &Proved<'a>) -> Vec<(Intro, Written)> {
        k.thm
            .hypotheses
            .iter()
            .map(|h| (h.kind, h.body(&k.thm.path)))
            .collect()
    }

    /// The finite groups' `let` lines among `said`, each as the fact that
    /// its set is finite (`Introduction::asserted`), at the line's first
    /// sentence.
    fn finite_group_lines(
        &self,
        said: Vec<(Intro, Written)>,
        sorts: &Sorts,
    ) -> Vec<Want> {
        let mut out = Vec::new();
        for (line, (kind, body)) in said.into_iter().enumerate() {
            let introduced = Introduction::read(body.clone());
            if kind != Intro::Let
                || !matches!(introduced.form, Form::Group { finite: true, .. })
            {
                continue;
            }
            // A line that does not read is the item's own check's to report
            // (`check_introductions`), as for `function_lines`.
            let Ok(asserted) = introduced.asserted(self.env.g, sorts) else {
                continue;
            };
            for tree in asserted {
                out.push(Want {
                    text: body.text().to_string(),
                    tree,
                    at: HypothesisAt { line, sentence: 0 },
                });
            }
        }
        out
    }

    /// The function types the `let` lines among `said` say, the item's
    /// hypotheses from its first, read with `sorts`, each sentence with where
    /// it stands: `let f : A → B`, and the type of `let p : ℂ → ℂ be a
    /// polynomial`, which stands before what the phrase says of p.
    fn function_lines(&self, said: Vec<(Intro, Written)>, sorts: &Sorts) -> Vec<Want> {
        let mut out = Vec::new();
        for (line, (kind, body)) in said.into_iter().enumerate() {
            if kind != Intro::Let {
                continue;
            }
            let introduced = Introduction::read(body.clone());
            if let Form::FunctionBeing { .. } = introduced.form {
                // A line that does not read is `check_statements`'s to report.
                let asserted = introduced.asserted(self.env.g, sorts);
                for tree in asserted.unwrap_or_default() {
                    if tree.notation() == FUNCTION_TYPE {
                        out.push(Want {
                            text: self.env.g.print(&tree),
                            tree,
                            at: HypothesisAt { line, sentence: 0 },
                        });
                    }
                }
                continue;
            }
            if !matches!(introduced.form, Form::Function) {
                continue;
            }
            for (sentence, s) in body.sentences().iter().enumerate() {
                if let Ok(tree) = s.read(self.env.g, sorts) {
                    out.push(Want {
                        text: s.text().to_string(),
                        tree,
                        at: HypothesisAt { line, sentence },
                    });
                }
            }
        }
        out
    }

    /// The number system each place of each notation a definition defines
    /// is in (`PlaceSystems`), read once.
    pub fn place_systems(&self) -> Arc<PlaceSystems> {
        self.places
            .get_or_init(|| Arc::new(self.read_place_systems()))
            .clone()
    }

    /// `place_systems`, read from the definition records: the side of a
    /// definition's `then` it defines, the left of an equivalence or an
    /// equation, is the notation at letters, and its `let` lines put each
    /// letter in a number system. A function's application, φ(n), is the
    /// one notation of every function, and says no function's domain.
    fn read_place_systems(&self) -> PlaceSystems {
        let mut out = PlaceSystems::default();
        for &i in self.items.values() {
            let record = &self.records[i];
            if record.kind != RecordKind::Definition {
                continue;
            }
            let Some(sorts) = self.record_sorts.get(&i) else {
                continue;
            };
            let lets: Vec<Written> = record
                .hypotheses
                .iter()
                .filter(|h| h.kind == Intro::Let)
                .map(|h| h.body(&record.path))
                .collect();
            let systems: FxIndexMap<String, System> = self
                .trees(&lets, sorts)
                .iter()
                .filter_map(letter_system)
                .collect();
            for stated in self.trees(&record.stated(), sorts) {
                let Some(defined) = defined_side(&stated, &self.ctx.biconditionals)
                else {
                    continue;
                };
                let places: Vec<Option<System>> = defined
                    .children()
                    .iter()
                    .map(|c| match c.is_name() {
                        true => systems.get(c.text().as_ref()).copied(),
                        false => None,
                    })
                    .collect();
                if places.iter().any(Option::is_some) {
                    out.entry(defined.notation()).or_insert(places);
                }
            }
        }
        out
    }

    /// The groups of every item a citation may name, a record's and a
    /// proved theorem's, by its full name, for the build to cite from
    /// (`LibraryReading`).
    pub fn all_groups(&self) -> IndexMap<String, Option<Arc<Vec<Group>>>> {
        self.items
            .keys()
            .chain(self.proved.keys())
            .map(|name| (name.clone(), self.groups(name)))
            .collect()
    }

    /// What every item's function-type `let` lines say (`function_types`),
    /// by the item's full name, for the build to read from.
    pub fn all_function_types(&self) -> IndexMap<String, Vec<Want>> {
        self.items
            .keys()
            .chain(self.proved.keys())
            .map(|name| (name.clone(), self.function_type_lines(name)))
            .collect()
    }

    /// Every sentence of every item a citation may name, read with the
    /// item's own sorts, by where it is written: each hypothesis, a `let`
    /// line part by part (`Introduction::parts`), each conclusion, and each
    /// formula a record's target fills its lemma's letters with. The build
    /// reads an item from here, never again (`ItemReading`).
    pub fn item_readings(&self) -> ItemReading {
        let mut out = ItemReading::default();
        for (i, r) in self.records.iter().enumerate() {
            let Some(sorts) = self.record_sorts.get(&i) else {
                continue;
            };
            let lines = r.hypotheses.iter().map(|h| (h.kind, h.body(&r.path)));
            let mut said: Vec<Written> = hypothesis_parts(lines);
            said.extend(r.stated());
            let (_, fills) = targets::lemma(r);
            said.extend(fills.values().map(|f| Written::new(f, &r.path, r.line)));
            self.read_into(&mut out, &said, sorts);
        }
        for k in self.proved.values() {
            let thm = k.thm;
            let lines = thm.hypotheses.iter().map(|h| (h.kind, h.body(&thm.path)));
            let mut said: Vec<Written> = hypothesis_parts(lines);
            said.push(thm.stated());
            self.read_into(&mut out, &said, &k.sorts);
        }
        out
    }

    /// Each sentence of `said`, read with `sorts`, kept in `out`.
    fn read_into(&self, out: &mut ItemReading, said: &[Written], sorts: &Sorts) {
        for sentence in said.iter().flat_map(Written::sentences) {
            let read = sentence.read(self.env.g, sorts);
            out.keep(&sentence, read);
        }
    }

    /// One (hypotheses, conclusion sentences) pair per `then` group.
    ///
    /// A library theorem proved in Parley has a record too, which is its
    /// statement, and is read as the record (`check_record_proofs` holds
    /// the two to one statement).
    fn read(&self, name: &str) -> Option<Vec<Group>> {
        if let Some(&i) = self.items.get(name) {
            return Some(self.read_record(i));
        }
        self.proved.get(name).map(|k| self.read_proved(k))
    }

    /// Where the record `record` and the theorem `proof` this corpus proves
    /// do not state one thing, what differs: each as a citation reads it,
    /// the facts asked and the sentences concluded, in order. None where
    /// they agree, or either is not there.
    pub fn statement_differs(&self, record: &str, proof: &str) -> Option<String> {
        let &i = self.items.get(record)?;
        let k = self.proved.get(proof)?;
        let (said, proved) = (self.read_record(i), self.read_proved(k));
        let (wants, proved_wants) = (wants_of(&said), wants_of(&proved));
        for (n, (a, b)) in wants.iter().zip(&proved_wants).enumerate() {
            if !written_alike(slice::from_ref(&a.tree), slice::from_ref(&b.tree)) {
                return Some(format!(
                    "its fact {} is {} where the proof's is {}",
                    n + 1,
                    a.text,
                    b.text
                ));
            }
        }
        if wants.len() != proved_wants.len() {
            return Some(format!(
                "it asks {} facts and the proof {}",
                wants.len(),
                proved_wants.len()
            ));
        }
        if !written_alike(&gives_of(&said), &gives_of(&proved)) {
            return Some("it concludes something else than the proof".to_string());
        }
        let trees = |typed: Vec<Want>| -> Vec<Node> {
            typed.into_iter().map(|w| w.tree).collect()
        };
        let maps = trees(
            self.function_lines(self.record_hypotheses(i), &self.record_sorts[&i]),
        );
        let proved_maps =
            trees(self.function_lines(self.proved_hypotheses(k), &k.sorts));
        if !written_alike(&maps, &proved_maps) {
            return Some(
                "its functions map between other sets than the proof's".to_string(),
            );
        }
        None
    }

    /// A theorem this corpus proves, read as a citation reads it: one group.
    fn read_proved(&self, k: &Proved<'a>) -> Vec<Group> {
        let thm = k.thm;
        let lines: Vec<(Intro, Written)> = thm
            .hypotheses
            .iter()
            .map(|h| (h.kind, h.body(&thm.path)))
            .collect();
        // A theorem's statement means what it meant in its own file: a
        // definition it names is written out there, so what cites it is
        // compared with the rule and never with a name of its own. Each
        // sentence is kept as written, and a comparison or fit reads it in
        // the standard spelling (`matching::standard`).
        let own =
            statement_definitions(thm, self.env, &sorts_of_statement(thm, self.env));
        let read_facts = self.facts(&lines, &k.sorts);
        let conclusion = Written::new(&thm.conclusion, &thm.path, thm.conclusion_line);
        let read_gives = self.trees(&[conclusion], &k.sorts);
        // A define written out brings the letters its rule binds, which
        // are spelt apart from the statement's own: P(n) = ∫ t^n dt,
        // with P's rule an integral over t, holds two integrals, and a
        // citation may spell their letters as two.
        let names: BTreeSet<String> = read_facts
            .iter()
            .map(|w| &w.tree)
            .chain(&read_gives)
            .flat_map(|t| t.names())
            .collect();
        let own = defines_apart(&own, &names, &self.ctx.binders);
        let facts: Vec<Want> = read_facts
            .into_iter()
            .map(|w| Want {
                tree: expand(&w.tree, &own, &self.ctx.binders),
                ..w
            })
            .collect();
        let gives: Vec<Node> = read_gives
            .iter()
            .map(|t| expand(t, &own, &self.ctx.binders))
            .collect();
        let functions = applied_functions(
            gives.iter().chain(facts.iter().map(|w| &w.tree)),
            &lines,
            &k.sorts,
            self.env,
        );
        let group = Group {
            wants: facts,
            gives,
            functions,
            defines: false,
        };
        vec![group.bound_apart(&self.ctx.binders)]
    }

    /// The record at `i` in `records`, read as a citation reads it: one
    /// group for each `then` line.
    fn read_record(&self, i: usize) -> Vec<Group> {
        let item = &self.records[i];
        let sorts = &self.record_sorts[&i];
        let defines = item.kind == RecordKind::Definition && item.phrase.is_some();
        let mut out = Vec::new();
        for stated in &item.conclusions {
            let lines: Vec<(Intro, Written)> = item
                .hypotheses
                .iter()
                // A define's `for` conditions stand on the line that
                // concludes its value, and all of them come before it.
                .filter(|h| defines || h.line < stated.line())
                .map(|h| (h.kind, h.body(&item.path)))
                .collect();
            let wants = self.facts(&lines, sorts);
            let gives = self.trees(slice::from_ref(stated), sorts);
            let functions = applied_functions(
                gives.iter().chain(wants.iter().map(|w| &w.tree)),
                &lines,
                sorts,
                self.env,
            );
            let group = Group {
                wants,
                gives,
                functions,
                defines,
            };
            out.push(group.bound_apart(&self.ctx.binders));
        }
        if out.is_empty() {
            out.push(Group {
                wants: Vec::new(),
                gives: Vec::new(),
                functions: BTreeSet::new(),
                defines,
            });
        }
        out
    }

    /// Each sentence of what is written, read, as written. A sentence that
    /// does not read is `check_statements`'s to report in a record, and
    /// `check_statement_alone`'s in a proved theorem.
    fn trees(&self, written: &[Written], sorts: &Sorts) -> Vec<Node> {
        written
            .iter()
            .flat_map(Written::sentences)
            .filter_map(|s| s.read(self.env.g, sorts).ok())
            .collect()
    }

    /// What each hypothesis asks of a citation, by the sentence that says
    /// it, read, and where it stands: `lines` are the item's hypotheses from
    /// its first, in order.
    fn facts(&self, lines: &[(Intro, Written)], sorts: &Sorts) -> Vec<Want> {
        let mut out = Vec::new();
        for (line, (kind, body)) in lines.iter().enumerate() {
            let mut keep = |sentence: usize, text: String, tree: &Node| {
                out.push(Want {
                    text,
                    tree: tree.clone(),
                    at: HypothesisAt { line, sentence },
                })
            };
            if *kind != Intro::Let {
                for (at, sentence) in body.sentences().iter().enumerate() {
                    if let Ok(tree) = sentence.read(self.env.g, sorts) {
                        keep(at, sentence.text().to_string(), &tree);
                    }
                }
                continue;
            }
            let introduced = Introduction::read(body.clone());
            match &introduced.form {
                // A thing named of a sort, and a function's type, are
                // declared and asked for by nothing.
                Form::Set(_)
                | Form::Point(_)
                | Form::Function
                | Form::Element(_)
                | Form::Group { .. }
                | Form::Graph(_) => {}
                // What `be` says of a function is a fact like any other,
                // asked for as `let y ∈ Y` is: `let g : Y → X be one-to-one`
                // asks that g be one-to-one. A part, a function on a set
                // and a graph given in full say what they are the
                // same way; a graph's listed names are the citing proof's
                // (`listed_names`).
                Form::FunctionBeing { .. }
                | Form::FunctionOn { .. }
                | Form::GraphListed(_)
                | Form::Part { .. } => {
                    // A part that does not read is `check_statements`'s to
                    // report.
                    let asserted =
                        introduced.asserted(self.env.g, sorts).unwrap_or_default();
                    for (at, tree) in asserted.iter().enumerate() {
                        // The type a phrase stands beside is asked for as any
                        // function's is (`function_lines`).
                        if tree.notation() != FUNCTION_TYPE {
                            keep(at, self.env.g.print(tree), tree);
                        }
                    }
                }
                _ => {
                    for (at, sentence) in body.sentences().iter().enumerate() {
                        if let Ok(tree) = sentence.read(self.env.g, sorts) {
                            keep(at, sentence.text().to_string(), &tree);
                        }
                    }
                }
            }
        }
        out
    }
}

/// What each phrase a define gives means, read off the definition record
/// the define stands for, whose statement is the phrase, `↔` or `=` and the
/// meaning, as both backends write it out (`written::define_phrase`). A
/// statement that does not read is reported where the records' sentences
/// are read (`Library::item_readings`), and gives no meaning here.
fn phrase_meanings(
    records: &[Record],
    record_sorts: &IndexMap<usize, Sorts>,
    g: &Grammar,
) -> FxIndexMap<NotationId, PhraseMeaning> {
    let mut out = FxIndexMap::default();
    for (i, r) in records.iter().enumerate() {
        if r.phrase.is_none() || r.kind != RecordKind::Definition {
            continue;
        }
        let Some(sorts) = record_sorts.get(&i) else {
            continue;
        };
        for sentence in r.stated().iter().flat_map(Written::sentences) {
            let Ok(read) = sentence.read(g, sorts) else {
                continue;
            };
            if let Some((notation, phrase)) = written::define_phrase(r, &read) {
                let groups = r
                    .slot_kinds
                    .iter()
                    .filter_map(|said| {
                        let KindSaid::Group { identity } = &said.kind else {
                            return None;
                        };
                        let at = phrase
                            .slots
                            .iter()
                            .position(|s| *s.as_str() == *said.slot)?;
                        Some(GroupSlot {
                            at,
                            identity: identity.clone(),
                        })
                    })
                    .collect();
                out.insert(
                    notation,
                    PhraseMeaning {
                        slots: phrase.slots,
                        meaning: phrase.meaning,
                        groups,
                    },
                );
            }
        }
    }
    out
}

/// The parts of hypothesis lines that are formula text: a `let` line's
/// parts (`Introduction::parts`), and an `assume` line whole.
/// The letter a `let` line puts in a number system, `d ∈ ℤ`, with the
/// system; None for any other line.
fn letter_system(line: &Node) -> Option<(String, System)> {
    let (MEMBERSHIP, [letter, set]) = (line.notation(), line.children()) else {
        return None;
    };
    if !letter.is_name() || set.notation() != NUMBER_SYSTEMS {
        return None;
    }
    let system = System::of_sign(&set.text())?;
    Some((letter.text().to_string(), system))
}

/// The side of a definition's `then` it defines: the left of an
/// equivalence or an equation, where that is a notation other than a
/// function's application or a membership; None for any other sentence.
/// A membership's definition, `k ∈ {a, …, b}`, defines the set, and says
/// nothing of what may be put in front of ∈.
fn defined_side<'n>(
    stated: &'n Node,
    bicond: &FxIndexSet<NotationId>,
) -> Option<&'n Node> {
    let defines = stated.notation() == EQUALITY || bicond.contains(&stated.notation());
    let side = stated.children().first().filter(|_| defines)?;
    let general = matches!(
        side.notation(),
        APPLICATION | APPLICATION_TO_SEVERAL | MEMBERSHIP
    );
    (!side.is_name() && !general).then_some(side)
}

fn hypothesis_parts(lines: impl Iterator<Item = (Intro, Written)>) -> Vec<Written> {
    let mut out = Vec::new();
    for (kind, body) in lines {
        match kind {
            Intro::Let => out.extend(Introduction::read(body).parts()),
            _ => out.push(body),
        }
    }
    out
}

/// The facts, and each part of one that is a conjunction.
///
/// A line of two sentences supplies each, since a claim of several sentences
/// is their conjunction; a line saying `P and Q` is that same conjunction
/// written as one formula, and supplies each part the same way.
pub fn with_parts(facts: &[Node], library: &Library) -> Vec<Node> {
    let mut out: Vec<Node> = facts.to_vec();
    for fact in facts {
        for part in supplies(fact, library) {
            if out.iter().all(|x| !part.spelt_alike(x)) {
                out.push(part);
            }
        }
    }
    out
}

/// What a cited line saying `node` supplies besides `node` itself: its parts
/// (`conjuncts`), and of a chain of equations the equation between any two
/// of its terms (`SYNTAX.md`).
pub fn supplies(node: &Node, library: &Library) -> Vec<Node> {
    let mut out = conjuncts(node, library);
    out.extend(pairs_within(node, library));
    out
}

/// The pairs of every chain of equations a line says, as a sentence of it
/// or as a part of the conjunction its sentences read as.
fn pairs_within(node: &Node, library: &Library) -> Vec<Node> {
    if let Some(pairs) = chain_pairs(library.env.g, node) {
        return pairs;
    }
    if library.ctx.conjunctions.contains(&node.notation()) && node.children().len() == 2
    {
        return node
            .children()
            .iter()
            .flat_map(|c| pairs_within(c, library))
            .collect();
    }
    Vec::new()
}

/// A conjunction taken apart, and a chain of equations into the equations
/// between neighbouring terms it states. A claim may take one part of what it gets,
/// and a fact may supply one part of what is asked, because a line is a
/// conjunction at kernel level either way and the projection lives in the
/// method's expansion.
pub fn conjuncts(node: &Node, library: &Library) -> Vec<Node> {
    conjuncts_in(node, &library.ctx, library.env.g)
}

/// `conjuncts`, with the notations `ctx` reads and the grammar `g`.
pub fn conjuncts_in(node: &Node, ctx: &Context, g: &Grammar) -> Vec<Node> {
    if let Some(links) = chain_links(g, node) {
        return links;
    }
    if ctx.conjunctions.contains(&node.notation()) && node.children().len() == 2 {
        let mut out = conjuncts_in(&node.children()[0], ctx, g);
        out.extend(conjuncts_in(&node.children()[1], ctx, g));
        return out;
    }
    vec![node.clone()]
}

/// Where a part of a node stands, as `conjuncts` counts its parts: the side
/// of each "and" taken to reach it from the root, 0 the left and 1 the
/// right, and where it is one link of a chain of equations standing there,
/// which link, from 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartAt {
    pub sides: Vec<usize>,
    pub link: Option<usize>,
}

/// Where part `i` of `node` stands, counted as `conjuncts_in` counts the
/// parts: every "and" taken apart, and a chain of equations read as its
/// links, with `conjunctions` the notations read as "and"
/// (`Context::conjunctions`). None where the node has no part `i`. Each
/// backend projects the part from its own form of the node by this one
/// count.
pub fn part_at(
    node: &Node,
    i: usize,
    conjunctions: &FxIndexSet<NotationId>,
) -> Option<PartAt> {
    if node.notation() == EQUAL_CHAIN {
        let links = node.children().len().saturating_sub(1);
        return (i < links).then_some(PartAt {
            sides: Vec::new(),
            link: Some(i),
        });
    }
    if conjunctions.contains(&node.notation()) && node.children().len() == 2 {
        let left = part_count(&node.children()[0], conjunctions);
        let (side, at) = match i < left {
            true => (0, part_at(&node.children()[0], i, conjunctions)?),
            false => (1, part_at(&node.children()[1], i - left, conjunctions)?),
        };
        let mut sides = vec![side];
        sides.extend(at.sides);
        return Some(PartAt {
            sides,
            link: at.link,
        });
    }
    (i == 0).then_some(PartAt {
        sides: Vec::new(),
        link: None,
    })
}

/// How many parts `conjuncts_in` takes `node` apart into.
fn part_count(node: &Node, conjunctions: &FxIndexSet<NotationId>) -> usize {
    if node.notation() == EQUAL_CHAIN {
        return node.children().len().saturating_sub(1);
    }
    if conjunctions.contains(&node.notation()) && node.children().len() == 2 {
        return part_count(&node.children()[0], conjunctions)
            + part_count(&node.children()[1], conjunctions);
    }
    1
}

/// The ways a pattern may be read: as written, and where it is an equation
/// or the denial of one, turned round, since its sides say the same either
/// way (`SYNTAX.md`). Which way a pattern is read is decided by what the
/// search matches after it as much as by what it is matched with, so the
/// search tries each, where a match of one tree commits to the first way
/// that fits.
pub fn either_way(node: &Node, library: &Library) -> Vec<Node> {
    let turn = |eq: &Node| -> Option<Node> {
        (library.ctx.equations.contains(&eq.notation()) && eq.children().len() == 2)
            .then(|| {
                let sides = vec![eq.children()[1].clone(), eq.children()[0].clone()];
                eq.with_children(sides)
            })
    };
    let turned =
        if library.negations.contains(&node.notation()) && node.children().len() == 1 {
            turn(&node.children()[0]).map(|eq| node.with_children(vec![eq]))
        } else {
            turn(node)
        };
    match turned {
        Some(turned) if !turned.spelt_alike(node) => vec![node.clone(), turned],
        _ => vec![node.clone()],
    }
}

/// Which way a sentence of an item's conclusion is read (`readings`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Way {
    /// The sentence claimed as it stands.
    AsWritten,
    /// "A ↔ B" or "if A then B", with A stated first and B claimed.
    Forward,
    /// "A ↔ B", with B stated first and A claimed.
    Backward,
    /// A define's "X = (the map sending x ∈ S to e)", with a ∈ S stated
    /// first and X(a) = e at a claimed (`at_a_point`).
    AtAPoint,
}

/// One reading of a sentence of an item's conclusion.
pub struct Reading {
    /// What a step may claim.
    pub claimed: Node,
    /// What a fact must state first.
    pub first: Vec<Node>,
    pub way: Way,
    /// The letter a reading at a point is taken at, which the citation
    /// gives a value as it gives the item's own letters; None for any other
    /// reading.
    pub point: Option<String>,
}

/// Each reading of one sentence of an item's conclusion, a sentence of
/// `group`.
///
/// `SYNTAX.md` gives the moves: a sentence may be claimed as it stands;
/// where it is "A ↔ B" and a fact states A the step may claim B, and the
/// other way round; where it is "if A then B" and a fact states A the step
/// may claim B; and where a define gives its name a map, the step may claim
/// the name applied at a point a fact puts in the map's domain is the map's
/// rule there.
pub fn readings(node: &Node, group: &Group, library: &Library) -> Vec<Reading> {
    let mut out = vec![Reading {
        claimed: node.clone(),
        first: Vec::new(),
        way: Way::AsWritten,
        point: None,
    }];
    if let Some(right) = forward_side(node, &library.ctx) {
        let left = &node.children()[0];
        out.push(Reading {
            claimed: right.clone(),
            first: vec![left.clone()],
            way: Way::Forward,
            point: None,
        });
        if library.ctx.biconditionals.contains(&node.notation()) {
            out.push(Reading {
                claimed: left.clone(),
                first: vec![right.clone()],
                way: Way::Backward,
                point: None,
            });
        }
    }
    if group.defines {
        out.extend(at_a_point(node, library));
    }
    out
}

/// A define's sentence "X = (the map sending x ∈ S to e)" read at a point
/// a: a ∈ S stated first, and X(a) = e with a put for x claimed. In a step
/// citing a define the name and its value are one formula, and a map
/// applied at a member of its domain is its rule there (`SYNTAX.md`), so
/// `f′(c) = the y ∈ ℝ such that f has derivative y at c` is what the
/// derivative's define says at c, once a line puts c in the set f′ is on.
/// The point is a letter the sentence does not write, so that the
/// citation gives it a value as it gives the item's own letters. None for
/// any other sentence, and for a map of several letters.
fn at_a_point(node: &Node, library: &Library) -> Option<Reading> {
    let (EQUALITY, [named, map]) = (node.notation(), node.children()) else {
        return None;
    };
    let (MAP, [letter, domain, rule]) = (map.notation(), map.children()) else {
        return None;
    };
    if !letter.is_name() {
        return None;
    }
    let written = node.names();
    let point = matching::fresh_letters()
        .into_iter()
        .find(|l| !written.contains(l))?;
    let at = Node::name(letter.sort().clone(), &point);
    let put: Binding = [(letter.text(), at.clone())].into_iter().collect();
    let value = matching::substitute_apart(rule, &put, &library.ctx);
    let g = library.env.g;
    let applied = page::made_by_name(g, APPLICATION, vec![named.clone(), at.clone()]);
    Some(Reading {
        claimed: node.with_children(vec![applied, value]),
        first: vec![page::made(g, IN, vec![at, domain.clone()])],
        way: Way::AtAPoint,
        point: Some(point),
    })
}

/// What "if A then B" or "A ↔ B" gives once A is stated: B, the side a
/// forward reading claims (`Way::Forward`). None for any other sentence.
pub fn forward_side<'n>(node: &'n Node, ctx: &Context) -> Option<&'n Node> {
    let joins = ctx.implications.contains(&node.notation())
        || ctx.biconditionals.contains(&node.notation());
    match (joins, node.children()) {
        (true, [_, right]) => Some(right),
        _ => None,
    }
}
