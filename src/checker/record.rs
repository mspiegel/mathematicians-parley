//! What the checker decides about a theorem, once, for itself and for the
//! build: the block each step stands in and which part of it, each block's
//! steps and its last, the place each define is written in, the sort of
//! each name, the functions typed at each step, and the problems it finds.
//!
//! The build is handed this rather than working it out again as it walks
//! the proof, so the two cannot read one proof two ways.

use std::collections::BTreeSet;
use std::iter;
use std::sync::Arc;

use indexmap::IndexMap;
use rustc_hash::FxHashMap;

use crate::checker::shapes::Shapes;
use crate::citing::bounds::{PartBounds, SaidBounds};
use crate::citing::finite::{FiniteSets, SaidFinite};
use crate::citing::number_sets::Between;
use crate::citing::things::ThingTypes;
use crate::citing::{
    Concluded, Group, HypothesisAt, Implication, Introduced, SaidOnceFact, Want,
};
use crate::corpus::proof::RowsMet;
use crate::corpus::{DefineLine, HeadArgument, Recursion, Step, StepPlace, Theorem};
use crate::formula::grammar::Grammar;
use crate::formula::node::ByShape;
use crate::formula::page::{self, Sentence};
use crate::formula::symbol::Symbol;
use crate::formula::{Node, Sorts};
use crate::matching::{
    Binding, Definitions, Dropped, Flip, Meeting, SubstitutionPlaces,
};
pub use crate::methods::inequalities::{Added, Multiple, Weighed};
pub use crate::methods::matrix_algebra::Side;
pub use crate::methods::membership::{InDomain, Shown, ShownPart};
use crate::methods::pairs::Coordinate;
use crate::methods::terms::Targets;
use crate::notations::{DIVIDED, SCALAR_TIMES_MATRIX, THERE_IS, THERE_IS_SOME, TIMES};
use crate::outcome::{Checked, Problem};
use crate::rules::System;
use crate::sorts::CitedStatement;

/// Where a step or a define stands: directly in a block, and in which part
/// of it where the block has parts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    /// The block, by its index in `CheckedTheorem::blocks`.
    pub block: usize,
    /// The part, counted from 0, of a block with parts.
    pub part: Option<usize>,
}

/// A step that owns a block: what it opens, and what stands in it.
#[derive(Clone, Debug)]
pub struct Block {
    /// The owning step, by its index in the theorem's steps.
    pub owner: usize,
    /// Where the owner itself stands; None at the proof's outermost level.
    pub within: Option<Place>,
    /// The steps standing directly in the block, in the order written.
    pub children: Vec<usize>,
    /// What each part of an induction, a `cases` block or a `proof` block
    /// owes, which its last step is to claim (`SYNTAX.md`, the methods that
    /// open a block); none for another block.
    pub owes: Vec<Owed>,
}

/// What one part of a block owes: the sentences its last step is to claim,
/// read with no define written out.
#[derive(Clone, Debug)]
pub struct Owed {
    /// The part, counted from 0; None for a `proof` block, which has none.
    pub part: Option<usize>,
    pub claim: Vec<Node>,
    /// What the part's last step ends on, where the part names a method on
    /// a `by` line (`Step::by_lines`): under `by proof`, the claim with the
    /// part's inner `let` and `assume` lines taken off; empty under `by
    /// contradiction`, whose last step contradicts a line. The claim itself
    /// for a part with no `by` line.
    pub ends: Vec<Node>,
    /// The same, read as the page writes it, with its defines kept and in
    /// the order written: the goal a backend has when the part ends, the
    /// claim it states with the block's lines taken off.
    pub written: Vec<Node>,
}

impl Block {
    /// The block's last step of its own: the last child, never a step of a
    /// block inside it.
    pub fn last(&self) -> Option<usize> {
        self.children.last().copied()
    }

    /// What part `part` ends on as the page writes it (`Owed::written`);
    /// None where the block records nothing owed, as a contradiction block
    /// does.
    pub fn ends_written(&self, part: Option<usize>) -> Option<&[Node]> {
        self.owes
            .iter()
            .find(|o| o.part == part)
            .map(|o| o.written.as_slice())
    }
}

impl CheckedTheorem {
    /// The last step of its own that part `part` of block `block` holds.
    pub fn last_in(&self, block: usize, part: Option<usize>) -> Option<usize> {
        self.blocks[block]
            .children
            .iter()
            .rev()
            .copied()
            .find(|&c| self.places[c].is_some_and(|p| p.part == part))
    }
}

/// Where a sentence is written and what it says: the line, and the text.
/// A theorem's lines are its own, so within one theorem this names one
/// sentence of its page.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PartKey {
    pub line: usize,
    pub text: String,
}

impl PartKey {
    pub fn of(sentence: &Sentence) -> PartKey {
        PartKey {
            line: sentence.line(),
            text: sentence.text().to_string(),
        }
    }
}

/// Every formula on a theorem's page as the checker read it: each
/// sentence's tree, by where it is written. The build takes a sentence of
/// the page from here and never parses one again, so the two read one
/// proof one way.
#[derive(Clone, Debug, Default)]
pub struct PageReading {
    read: FxHashMap<PartKey, Node>,
}

impl PageReading {
    pub fn new(read: FxHashMap<PartKey, Node>) -> PageReading {
        PageReading { read }
    }

    /// The tree of a sentence of the page, as the checker read it.
    pub fn get(&self, sentence: &Sentence) -> Option<&Node> {
        self.read.get(&PartKey::of(sentence))
    }

    /// The tree of the sentence written at `key`.
    pub fn at(&self, key: &PartKey) -> Option<&Node> {
        self.read.get(key)
    }

    /// Every sentence read, in no order, for a record printed in review.
    pub fn entries(&self) -> impl Iterator<Item = (&PartKey, &Node)> {
        self.read.iter()
    }
}

/// Where a sentence of an item is written and what it says: its file, its
/// line and its text.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ItemKey {
    pub path: String,
    pub line: usize,
    pub text: String,
}

impl ItemKey {
    pub fn of(sentence: &Sentence) -> ItemKey {
        ItemKey {
            path: sentence.path().to_string(),
            line: sentence.line(),
            text: sentence.text().to_string(),
        }
    }
}

/// Every sentence of every item a citation may name, a record of the
/// library or a theorem of the corpus, read once as the item means it, with
/// its own sorts (`citing::Library::item_readings`), by where it is
/// written. The build takes an item's sentence from here, so it reads what
/// it cites as the checker does. A sentence that does not read keeps its
/// problem, which the build reports where it asks for it.
#[derive(Clone, Debug, Default)]
pub struct ItemReading {
    read: FxHashMap<ItemKey, Checked<Node>>,
}

impl ItemReading {
    /// A sentence of an item, read, kept.
    pub fn keep(&mut self, sentence: &Sentence, read: Checked<Node>) {
        self.read.entry(ItemKey::of(sentence)).or_insert(read);
    }

    /// The reading of a sentence of an item, where the checker read one.
    pub fn get(&self, sentence: &Sentence) -> Option<&Checked<Node>> {
        self.read.get(&ItemKey::of(sentence))
    }
}

/// What the checker read of every item a citation may name, once for the
/// corpus, which the build cites from and never reads again.
#[derive(Default)]
pub struct LibraryReading {
    /// The sorts of every item record, by its place in the records
    /// (`sorts::sorts_of_records`).
    pub record_sorts: IndexMap<usize, Sorts>,
    /// How a citation reads each proved theorem's statement, by its full
    /// name (`sorts::cited_statement`).
    pub cited: IndexMap<String, CitedStatement>,
    /// Each item's groups, by its full name, a record's and a proved
    /// theorem's (`citing::Library::groups`).
    pub groups: IndexMap<String, Option<Arc<Vec<Group>>>>,
    /// What each item's function-type `let` lines say, `t : {a, …, b} → ℝ`,
    /// by its full name, which its groups leave out, each with where the
    /// item writes it (`citing::Library::function_type_lines`).
    pub function_types: IndexMap<String, Vec<Want>>,
    /// What each item's matrix and vector `let` lines say, `A ∈ the n × n
    /// matrices over ℝ`, by its full name, which its groups leave out, each
    /// with where the item writes it (`citing::Library::shapes_said`).
    pub shapes: IndexMap<String, Vec<Want>>,
    /// The shape of each letter each item's statement gives one, by its
    /// full name, which the build reads a cited statement in
    /// (`citing::Library::statement_shapes`).
    pub statement_shapes: IndexMap<String, Shapes>,
    /// What each group of each item says of its terms, its phrases written
    /// out, by the item's full name and the group's place
    /// (`checker::written::item_facts`).
    pub item_facts: IndexMap<String, Vec<GroupFacts>>,
    /// The set each property an item's `let` lines name is of, read, by
    /// the item's full name and the property's letter: ℕ of `P be a
    /// property of the elements of ℕ`.
    pub property_domains: IndexMap<String, IndexMap<String, Node>>,
    /// The set each `for` condition of a phrase's define puts its slot in,
    /// read, by the definition record's full name and the slot: ℝ of `h ∈
    /// ℝ`. The record's groups leave a membership in a number system out,
    /// and a backend types the slot by it.
    pub slot_sets: IndexMap<String, IndexMap<String, Node>>,
    /// The notations' and library functions' targets, which the build reads
    /// a size by as a term of algebra, as the checker does
    /// (`checker::shapes::ShapeReading`).
    pub targets: Targets,
    /// How each phrase define with a `commutes` line meets itself with its
    /// two slots swapped, by its notation's name (`CommutingMeaning`).
    pub commuting: IndexMap<String, CommutingMeaning>,
    /// Each symbol a define gives by recursion, `f♯⁽ᵏ⁾`, by its notation's
    /// name (`SymbolRecursion`).
    pub symbol_recursions: IndexMap<String, SymbolRecursion>,
}

/// A symbol a define gives by recursion, `define repeated-shift: f♯⁽⁰⁾ = f,
/// f♯⁽ᵏ⁺¹⁾ = …, for f a function from reals to reals, k ∈ ℕ₀`, as the
/// checker read its rules (`structure::symbol_recursions`). The symbol is
/// the one function of the recursion, on the index alone; the function in
/// its slot stands in every rule as it is, so a step writes the symbol of
/// any function and the rules are read with that function in the slot.
#[derive(Clone, Debug)]
pub struct SymbolRecursion {
    /// The definition record the define stands for, by its full name,
    /// which a step citing the define cites.
    pub item: String,
    /// The module of the library the definition record is in, which names
    /// the backends' module of its items.
    pub module: String,
    /// The define's name, `repeated-shift`.
    pub name: String,
    /// The define's label, `D1`.
    pub label: String,
    /// The letter in the symbol's slot, f.
    pub slot: String,
    /// The recursion, its one name the symbol as written, `f♯⁽ᵏ⁾`, and its
    /// one argument the index.
    pub recursion: Recursion,
    /// The set its `for` part puts the index in, ℕ₀, as the checker read
    /// it.
    pub index_set: Node,
    /// Each rule's value, `the function g on ℝ with g(x) = f♯⁽ᵏ⁾(x + 1)`,
    /// in the order written, as the checker read it.
    pub values: Vec<Node>,
    /// Each rule's calls of the symbol, rule by rule in the order written,
    /// and where each is below its rule's head, as
    /// `CheckedTheorem::recursion_calls` holds a define's.
    pub calls: Vec<Vec<CallBelow>>,
}

/// A phrase define whose `commutes` line names two slots in no order, and
/// how its meaning meets the meaning with those two swapped: which parts of
/// the meaning flip by their own notation's order and which equations turn
/// round (`structure::swap_meeting`). Where a step meets the phrase with
/// those slots exchanged, a backend writes the exchange from this, at what
/// fills the slots, rather than comparing the two meanings itself.
#[derive(Clone, Debug)]
pub struct CommutingMeaning {
    /// The phrase's slots in the order its holes stand.
    pub slots: Vec<Symbol>,
    /// The meaning, its slots free.
    pub meaning: Node,
    /// The meaning met with the meaning swapped: the first tree is the
    /// meaning, the second the meaning with the two slots exchanged.
    pub meeting: Meeting,
}

/// Two terms the checker took as one, written apart and equal by algebra
/// with no facts (`CheckedTheorem::equal_by_algebra`).
#[derive(Clone, Debug)]
pub struct EqualByAlgebra {
    pub one: Node,
    pub other: Node,
}

impl EqualByAlgebra {
    /// Whether this pair is `a` and `b`, either way round.
    pub fn pairs(&self, a: &Node, b: &Node) -> bool {
        (self.one.spelt_alike(a) && self.other.spelt_alike(b))
            || (self.one.spelt_alike(b) && self.other.spelt_alike(a))
    }
}

/// The terms the checker took as one where the page writes them apart
/// (`CheckedTheorem::equal_by_algebra`).
#[derive(Clone, Debug, Default)]
pub struct TakenAsOne {
    /// Two sizes of matrices, wherever the page meets them: (n + 1) − 1
    /// and n, 2·n and n + n.
    pub sizes: Vec<EqualByAlgebra>,
    /// Two values of a function an `algebra` reason was decided with as one
    /// value, f(n) and f(n + 1 − 1), their arguments pairwise spelt alike
    /// or equal by algebra, by the line the reason is on
    /// (`CheckedTheorem::combinations`).
    pub values: IndexMap<usize, Vec<EqualByAlgebra>>,
}

impl TakenAsOne {
    /// The values the reason on `line` took as one.
    pub fn values_at(&self, line: usize) -> &[EqualByAlgebra] {
        self.values.get(&line).map_or(&[], Vec::as_slice)
    }
}

impl ReadWithout {
    /// `formula` with each drop made, what each leaves put at its place: the
    /// formula as the reason reads it. A drop inside another's leftover is
    /// already made in that leftover. None where a drop's place is no part
    /// of `formula`.
    pub fn without(&self) -> Option<Node> {
        let mut formula = self.formula.clone();
        for d in self.drops.iter().filter(|d| self.outermost(d)) {
            formula = put_at(&formula, &d.at, &d.left)?;
        }
        Some(formula)
    }

    /// Whether no other drop holds `d` inside the term it drops from.
    fn outermost(&self, d: &IdentityDropped) -> bool {
        !self
            .drops
            .iter()
            .any(|o| o.at.len() < d.at.len() && d.at.starts_with(&o.at))
    }
}

/// `node` with the part at `at`, a child's index at each level, put as
/// `by`; None where `node` has no part there.
fn put_at(node: &Node, at: &[usize], by: &Node) -> Option<Node> {
    let Some((first, rest)) = at.split_first() else {
        return Some(by.clone());
    };
    let mut children = node.children().to_vec();
    let child = children.get_mut(*first)?;
    *child = put_at(child, rest, by)?;
    Some(node.with_children(children))
}

/// A formula a reason reads with its identity elements dropped, and each
/// element it drops there (`CheckedTheorem::identities_dropped`).
#[derive(Clone, Debug)]
pub struct ReadWithout {
    /// Which of the reason's formulas it is.
    pub read: DroppedIn,
    /// The formula as the reason read it, its defines written out as the
    /// reason reads them and nothing dropped: the tree each drop's place is
    /// counted in.
    pub formula: Node,
    /// Each element dropped, parts before the terms that hold them.
    pub drops: Vec<IdentityDropped>,
}

/// Which equation citing a define a `DroppedIn::DefineEquation` is a side
/// of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DefineAt {
    /// The reason line of the step whose claim it is, or of the step whose
    /// chain it is a link of; the line of a calculation link.
    pub line: usize,
    /// Of a link of a `transitivity` chain, its place in the chain
    /// (`Chain::links`): `line` does not say which link it is where the
    /// chain cites two defines. None for a step or a calculation link.
    pub in_chain: Option<usize>,
}

/// Which formula of a reason a `ReadWithout` is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DroppedIn {
    /// The reason's claim: a step's, a requires line's or a row's, its
    /// sentences joined by "and".
    Claim,
    /// A line the reason cites, by the reference that names it.
    Cited { line: String },
    /// A requires line, the step's own or one above the requires line the
    /// reason is of, by the page line it is on.
    Requires { line: usize },
    /// A row of the step, an `inequalities` row or a `substitute` row, by
    /// the page line it is on.
    Row { line: usize },
    /// A term of a calculation link naming `arithmetic`, by the link's page
    /// line: the term it starts from, written on the line above, where
    /// `from`, and otherwise the term it reaches.
    Link { line: usize, from: bool },
    /// The assumption of a case of a `cases` step, by the page line of its
    /// `assume`.
    Case { line: usize },
    /// A hypothesis of the group of the item the reason cites, at the
    /// citation's values (`Cited::binding_with_written`), by its place
    /// among `Cited::supplied`.
    Hypothesis { index: usize },
    /// What an `instantiate` reason's line says at its values, less the
    /// conditions taken off on the way to the claim
    /// (`Instantiated::met_trees`), by the reference that names the line.
    Instance { line: String },
    /// A condition an `instantiate` reason takes off on the way to its
    /// claim, by its place among `Instantiated::conditions`, met with the
    /// line that supplies it: the condition at the values, or, where
    /// `line`, the line's fact. `|x − 0| < p` met with the line's `|x| < p`.
    Condition { index: usize, line: bool },
    /// The membership of a value an `instantiate` reason puts in a domain,
    /// by its place among `Instantiated::guards`, met with the line that
    /// supplies it, as `Condition` is.
    Guard { index: usize, line: bool },
    /// A sentence of the item the reason cites, at the citation's values,
    /// as it met the claim (`Cited::met_trees`), by its place among
    /// `Cited::concluded`: `C(0 − 0, 0)` of sum-single at a := 0, met with
    /// `C(0, 0)`.
    Concluded { index: usize },
    /// A part a reading of the item the reason cites asks first, at the
    /// citation's values, as the line supplying it met it
    /// (`Cited::firsts`): by the reading's place among `Cited::concluded`
    /// and the part's among what it asks. `|a(n) − 0| < ε` of sequence-limit at
    /// L := 0, read backwards, met with `|a(n)| < ε`.
    Asked { index: usize, part: usize },
    /// What a `substitute` reason makes, its equation put into what it
    /// starts from at the places `Substituted::put` gives, as it met the
    /// claim (`Substituted::meeting`): `1 + 0` of `1 + C(1 − 1, 1)` with
    /// `C(1 − 1, 1) = 0` put in, met with `1`.
    Put,
    /// A part of the step's "and", by its place, where the step ends a
    /// block, a part of one or the proof, met with what it owes there
    /// (`CheckedTheorem::ends_met`): the part as the step says it, or, where
    /// `owed`, what it owes. `S(0 + 1) = G(0 + 1)`, the base's instance,
    /// met with `S(1) = G(1)`.
    Ended { part: usize, owed: bool },
    /// An end of a `transitivity` step's chain, its first where not `last`,
    /// met with the claim's side there (`CheckedTheorem::links`,
    /// `Chain::ends`): the chain's term as the cited line writes it, or,
    /// where `claim`, the claim's side. `n·1` of `n·1 ≤ n·n` met with the
    /// claim's `n`.
    ChainEnd { last: bool, claim: bool },
    /// A middle term of a `transitivity` step's chain, where the link `link`
    /// meets the one before it (`ChainLink::joint`): the right side of the
    /// link before, or, where not `before`, the link's own left side.
    /// `c/1` of `b ≤ c/1` met with the `c` of `c ≤ d`.
    ChainJoint { link: usize, before: bool },
    /// The value a define by recursion's rule gives at the point a step's
    /// claim names, met with the claim's other side
    /// (`CheckedTheorem::recursion_steps`): the rule's value, or, where
    /// `claim`, the claim's side. `B(0, 0 + 1)` of B(n + 1, k + 1) at
    /// B(1, 1) met with the claim's `B(0, 1)`.
    RuleValue { claim: bool },
    /// A fact an `exhibit` asks of its values, by its place among them
    /// (`Exhibit::shown`), met with the line that shows it: the fact at
    /// the values, or, where `line`, the line's fact as compared.
    /// `k·N + 0 = A` at q := k met with the line's `k·N = A`.
    Exhibited { index: usize, line: bool },
    /// A part of what an `obtain` claims, by its place among them
    /// (`CheckedTheorem::obtained_parts`), met with the part of the "there
    /// is" it obtains: the claim's part, or, where `owed`, the "there is"'s.
    /// `q·N + 0 = A` of the "there is" met with the claim's `q·N = A`.
    Obtained { index: usize, owed: bool },
    /// A fact of a cited definition's right side read backwards, at the
    /// citation's values and its witnesses (`Cited::unfolded`), that no
    /// line shows: an equation whose sides are one once its elements are
    /// dropped (`SuppliedBy::Identity`), by its concluded sentence and its
    /// place among the facts in order. `P = 1·P` of "1 divides P".
    Unfolded { index: usize, part: usize },
    /// A calculation link citing a line, met with what that line says
    /// (`CheckedTheorem::link_meetings`): the link's equation, or, where
    /// `cited`, the line's fact. `1·(b·u + c·v) = 1` met with the cited
    /// `b·u + c·v = 1`.
    LinkLine { line: usize, cited: bool },
    /// A side of the equation a step citing a define claims, a calculation
    /// link citing one, or a link of a `transitivity` chain citing one, as
    /// it met the other side with the defines it cites read out
    /// (`CheckedTheorem::define_links`, `ChainLink::define_met`), by the
    /// step's reason line or the calculation link's line, and a chain's
    /// link by its place (`DefineAt`): the left side, or the right where
    /// `right`. `h(x)` of `h(x) = 2·x`, h the map sending y to 2·y + 0,
    /// read out as `2·x + 0`.
    DefineEquation { at: DefineAt, right: bool },
    /// A fact the one membership rule took with an element dropped where
    /// the reason asked a membership (`membership::BaredFacts::used`):
    /// what a line it rests on says, a function's type in scope, or what
    /// the page says once, as the rule read it.
    Fact,
}

/// An identity element dropped from a formula a reason reads
/// (`ReadWithout`), and how what it leaves is a number: an identity law
/// holds of a number (`SYNTAX.md`, "An identity element goes without
/// saying"), so a backend proving x + 0 = x proves x ∈ ℂ as `shown` says.
#[derive(Clone, Debug)]
pub struct IdentityDropped {
    /// The place of the operation that holds the element, in
    /// `ReadWithout::formula`: the way down to it, a child's index at each
    /// level.
    pub at: Vec<usize>,
    /// The operation and the element, and the hole it stands in.
    pub dropped: Dropped,
    /// What dropping it leaves, the operation's other part, with its own
    /// identity elements dropped: 1 of 0 + 1, and j of f(j + 0) + 0.
    pub left: Node,
    /// How the page says `left` is in ℂ, by what the reason rests on
    /// (`methods::membership::shown`): a numeral or a letter said once, a
    /// line it cites, or a requires line.
    pub shown: Shown,
    /// The letters a binder of the formula holds at the element
    /// (`matching::letters_bound_around`): x of "for all x ∈ ℝ, w(x) =
    /// 1·s(x)", which is not the x a block of the step's may have let.
    pub bound: BTreeSet<String>,
    /// Each letter `left` names that a binder of the formula binds over a
    /// set letter, with the fact the reason rests on that puts that set
    /// inside a number system (`membership::bound_systems`): x of "for all
    /// x ∈ D, h(x) = 1·x + 0" with `D ⊆ ℝ`, which a backend proves x is a
    /// number by under the binder.
    pub bound_inside: Vec<BoundInside>,
}

/// A letter bound over a set letter, and the fact putting that set inside
/// a number system (`IdentityDropped::bound_inside`).
#[derive(Clone, Debug)]
pub struct BoundInside {
    /// The letter as the formula writes it, x.
    pub letter: String,
    /// The fact, `D ⊆ ℝ` as the line the reason rests on says it.
    pub fact: Node,
}

/// What one group of an item says of its terms, read as a theorem's lines
/// are (`LibraryReading::item_facts`).
#[derive(Clone, Debug)]
pub struct GroupFacts {
    /// What its hypotheses bound below (`citing::bounds`).
    pub bounds: SaidBounds,
    /// The sets its hypotheses make finite (`citing::finite::said_finite`).
    pub finite: SaidFinite,
    /// For each sentence it concludes, the number system each set letter of
    /// numbers holds by the hypotheses and that sentence
    /// (`citing::number_sets::set_letter_systems`).
    pub set_systems: Vec<IndexMap<String, System>>,
    /// The function letters its function-type lines and hypotheses give a
    /// type between sets of numbers, `t : {a, …, b} → ℝ`, with the systems
    /// of the domain and the codomain, as a theorem's are
    /// (`CheckedTheorem::function_systems`).
    pub function_systems: IndexMap<String, Between>,
    /// What the parts of its sentences bound inside them, and its binders'
    /// letters by their sets, read with its letters and `bounds`
    /// (`CheckedTheorem::part_bounds`).
    pub part_bounds: PartBounds,
}

/// A condition of a define by cases that a step citing it passes: `t = c`
/// of "F(t) = 0 if t = c, f(t) otherwise".
#[derive(Clone, Debug)]
pub struct PassedCondition {
    /// Whether it holds, giving its case, or fails, passing to the next.
    pub holds: bool,
    /// The fact that says so, where a line the step cites states it; None
    /// where it comes from a requires line or is not found in one.
    pub said_by: Option<FirstAt>,
    /// How the line's part as the page writes it (the first tree) meets the
    /// condition (the second), where `said_by` places one: `0 = b(k)` meets
    /// `b(k) = 0` turned. None where the two meet only with the citation's
    /// defines written out.
    pub meeting: Option<Meeting>,
}

/// The case of a define by cases a step takes, as the checker read it.
#[derive(Clone, Debug)]
pub struct TakenCase {
    /// The conditions passed to reach it, in the define's order: each
    /// failing, for the cases before it, and the last holding, unless the
    /// case is the one written `otherwise`.
    pub passed: Vec<PassedCondition>,
    /// Whether the define's name is on the claim's right side, so the case
    /// is read off the right and meets the left; false where it is on the
    /// left.
    pub turned: bool,
    /// How the case's value meets the claim's other side (`Known::alike_how`):
    /// as it stands, or with arithmetic left; None where they met only as
    /// `Known::alike` reads them.
    pub meeting: Option<Meeting>,
}

/// A theorem as the checker reads it.
#[derive(Clone, Debug, Default)]
pub struct CheckedTheorem {
    /// Every formula on the page, read.
    pub page: PageReading,
    /// The page as read before its phrases and the file's functions were
    /// written out (`written::written_out`), where any were: the page's own
    /// "and"s, which a sentence's parts are counted at, beside those a
    /// phrase's meaning writes. None where nothing was written out, and
    /// `page` is the page as read.
    pub page_as_read: Option<PageReading>,
    /// Every sentence of every item the corpus may cite, read: one reading
    /// for the corpus, shared by each theorem's record.
    pub items: Arc<ItemReading>,
    /// What each definition the theorem sees from outside it stands for,
    /// written out where it was defined (`sorts::file_definitions`).
    pub outside: Definitions,
    /// What the theorem's statement is read with, written out: the
    /// definitions from outside it and those of its header, read with its
    /// sorts (`sorts::statement_definitions`).
    pub statement_definitions: Definitions,
    pub blocks: Vec<Block>,
    /// Where each step stands, by its index in the theorem's steps; None at
    /// the outermost level.
    pub places: Vec<Option<Place>>,
    /// Where each of the theorem's defines stands, by its index in
    /// `Theorem::defines`: the place of the first step written after it,
    /// which is where the build opens it.
    pub defines: Vec<Option<Place>>,
    /// The sort of each name, as the theorem's one reading settles it, its
    /// citations fitted as it goes.
    pub sorts: Sorts,
    /// What the checker reports in the theorem, in the order it finds it;
    /// the build builds a theorem only where this is empty.
    pub problems: Vec<Problem>,
    /// The function types the lines in scope at each step say, `v : {0, …,
    /// n} → V`, by the step's index (`typed_in_scope`): what a citation of
    /// an item over a function is read with (`citing::typed_seed`).
    pub typed: Vec<Vec<Node>>,
    /// The sums each step writes that the page says are numbers once, by
    /// their terms at every index, as written, by the step's index
    /// (`library::sums_said_once`): what the build proves a member of ℝ or
    /// ℂ without a line saying so.
    pub said_sums: Vec<Vec<Node>>,
    /// The sets the theorem's hypotheses, defines and bound letters make
    /// finite (`citing::finite::said_finite`): what a backend that writes a
    /// count by whether its set is finite asks with `citing::finite::is_finite`.
    pub said_finite: SaidFinite,
    /// The shape of each matrix and vector letter and defined name, `A` of
    /// `let A be an n × m matrix over ℝ` (`checker::shapes`): what a backend
    /// that builds a product of matrices at its sizes builds it at.
    pub shapes: Shapes,
    /// The terms the checker took as one where the page writes them apart,
    /// each pair equal by algebra with no facts (`checker::equal_by_algebra`).
    /// A backend proves each pair equal where it needs the two one.
    pub equal_by_algebra: TakenAsOne,
    /// Each formula a reason reads with its identity elements dropped, with
    /// each element dropped, where it stands, what it leaves and how that is
    /// a number, by the line the reason is on: a step's, a requires line's,
    /// a calculation's or a substitution's row
    /// (`formulas::identities_read`). The page's lines stay as written
    /// everywhere else in the record: B(0, 0 + 1) = 0 cited for B(0, 1) is
    /// recorded as written, and here as read without the 0 of 0 + 1, which
    /// leaves 1. A backend proves each drop by the operation's identity law
    /// where it needs the two forms one.
    pub identities_dropped: IndexMap<usize, Vec<ReadWithout>>,
    /// The number system each set letter of numbers holds, D of `D ⊆ ℝ` or
    /// c of `{1, …, i} ∖ c` (`citing::number_sets::set_letter_systems`):
    /// what a backend whose sets are typed gives the letter.
    pub set_systems: IndexMap<String, System>,
    /// Which of the theorem's sets, members and maps' sides hold things of
    /// one type, read over every line of its page in order
    /// (`citing::things::ThingTypes`): A and B of `f : A → B` apart, C of
    /// `C ⊆ A` with A. What a backend whose sets are typed gives each its
    /// type variable by.
    pub thing_types: ThingTypes,
    /// The number system each letter in scope at a step is introduced in,
    /// by the step's index (`library::introduced`): the narrower of two
    /// where a later line narrows it, q ∈ ℕ₀ of a q let in ℤ. What the
    /// said-once walk reads letters by (`citing::reason`), so that a backend
    /// asking it of a term asks with the checker's letters.
    pub introduced: Vec<Introduced>,
    /// Where each letter of `introduced` is put in its number system, by
    /// the step's index (`library::introduced_places`): the line, and the
    /// sentence and part of it, that last says the letter's membership, as
    /// a citation of that line is placed. A letter of a `let` with no label
    /// has no place.
    pub introduced_at: Vec<IndexMap<String, FirstAt>>,
    /// The letters in scope introduced as points, by the step's index
    /// (`library::points_introduced`): `let A be a point`, or a line saying
    /// A ∈ 𝔼². A point is in no number system the page writes; a backend
    /// that encodes points as complex numbers reads them here.
    pub points_at: Vec<BTreeSet<String>>,
    /// Each step's citation of an item, by the step's index; None for a step
    /// that cites none, or whose citation no group of the item reads, which
    /// the checker reports.
    pub cited: Vec<Option<Cited>>,
    /// Each requires line's citation of an item, by the line it is on, read
    /// as the step the line would be (`requires_as_step`).
    pub cited_requires: IndexMap<usize, Cited>,
    /// The relation each line a `transitivity` step cites gives its chain,
    /// in the order cited, by the line of its justification: the line's
    /// own, or of a line saying several, the one that meets the chain
    /// (`ChainLink`).
    pub links: IndexMap<usize, Chain>,
    /// What each `inequalities` step, each requires line whose reason is
    /// `inequalities`, and each requires line naming one manipulation rests
    /// on, by the line of its justification (`formulas::order_steps`). A
    /// step whose facts do not all stand where a backend can name them is
    /// left out.
    pub orders: IndexMap<usize, OrderStep>,
    /// How each `antisymmetry` step's lines make its equation, by the line
    /// of its justification (`formulas::antisymmetries`).
    pub antisymmetric: IndexMap<usize, Antisymmetric>,
    /// Where each part of each `join` step's claim stands among the lines
    /// it cites, by the line of its justification: for each sentence of the
    /// claim, each of its parts joined by "and", in order
    /// (`citations::join_places`). A step with a part found in no one line,
    /// one said only with a define's name read out, is left out.
    pub joined: IndexMap<usize, Vec<Vec<JoinedPart>>>,
    /// Of each `join` step in `joined`, each run of its claim's parts, a
    /// sentence or an "and" of several parts, that one line it cites states
    /// whole, by the line of its justification (`citations::join_wholes`):
    /// the page joins that line as it stands.
    pub joined_wholes: IndexMap<usize, Vec<JoinedWhole>>,
    /// Of each `join` step in `joined`, each part of its claim as the page
    /// writes it, in the order `joined` places them
    /// (`citations::join_claim_parts`): a phrase whose meaning is an "and",
    /// `a is odd`, is one part.
    pub joined_claim: IndexMap<usize, Vec<Node>>,
    /// Of each `join` step in `joined_claim`, what each part says of its
    /// own sets, a count it gives as a number at least 1 by the step's
    /// letters and `bounds`, in the order `joined_claim` holds them
    /// (`citing::finite::finite_sets_vouched`). Lean writes each part as a
    /// line of its own, which vouches for what it counts.
    pub joined_finite: IndexMap<usize, Vec<FiniteSets>>,
    /// What each `exhibit` step shows, by the line of its justification: for each
    /// sentence of its claim, the values of its "there is" and where each
    /// fact it says of them stands (`citations::exhibit_values`).
    pub exhibited: IndexMap<usize, Vec<Option<Exhibit>>>,
    /// How each obtain step's sentences after its memberships are the parts
    /// of the "there is" it obtains from, by the line of its justification
    /// (`citations::obtained_parts`).
    pub obtained_parts: IndexMap<usize, Vec<ObtainedPart>>,
    /// Where on the line it names the "there is" each obtain step that
    /// cites no item obtains from stands, by the line of its justification:
    /// the line's one "there is" among what it says, a sentence, a part of
    /// one, or a "for all" read at a block's letter (`Known::says`); or, of
    /// a line of one sentence that says it otherwise, "there is a ∈ A" with
    /// no body, that sentence.
    pub obtained_from: IndexMap<usize, FirstAt>,
    /// The "there is" each obtain step obtains from, read at the step's
    /// values, by the line of its justification: "there is n ∈ ℤ with n·2 =
    /// a". Its parts' places are `ObtainedPart::owed_at`.
    pub obtained_existence: IndexMap<usize, Node>,
    /// How each membership an obtain step claims meets the one the "there
    /// is" gives its name, in the order the names are obtained, by the line
    /// of its justification (`Known::alike_how`), the claim's sentence the
    /// first tree: `T ⊆ X` for T ∈ 𝒫X. None for a membership the page
    /// writes in a notation of its own, `f : X → Y`, which the backend
    /// reads.
    pub obtained_memberships: IndexMap<usize, Vec<Option<Meeting>>>,
    /// How each instantiation's instance reaches its claim, a step's, a
    /// calculation row's or a requires line's, by the line of its
    /// justification
    /// (`citations::instantiations`).
    pub instantiated: IndexMap<usize, Instantiated>,
    /// How the lines give each `restate` step's claim of one sentence, and
    /// each requires line reasoned from lines alone (`Restated`), by the
    /// line of its justification (`citations::restatements`).
    pub restated: IndexMap<usize, Restated>,
    /// Of a `restate` step of several sentences, how the lines give each, in
    /// order, by the line of its justification; None for a sentence no line
    /// states (`citations::restated_sentences`).
    pub restated_sentences: IndexMap<usize, Vec<Option<Restated>>>,
    /// How each calculation link citing a define, and each step whose reason
    /// is defines, meets: its equation's two sides, a "for all"'s at its
    /// body, each define it cites read out where the sides differ and the
    /// meeting saying where (`Meeting::unfolded`); None where they do not
    /// meet and arithmetic is left. By the link's or the step's line
    /// (`formulas::define_link_meetings`).
    pub define_links: IndexMap<usize, Option<Meeting>>,
    /// Of each step citing a define by cases whose value it claims in one
    /// case, how it reaches that case and meets it. By the step's line
    /// (`formulas::define_cases`).
    pub define_cases: IndexMap<usize, TakenCase>,
    /// Of each step whose equation is a define's value, a step citing the
    /// define or a `substitute` from it, how the value at the side the
    /// define names (the first tree) meets the other side, the step's
    /// defines read out where the two differ (`formulas::value_given`). By
    /// the step's line, or a requires line's read as a step
    /// (`formulas::value_meetings`).
    pub value_meetings: IndexMap<usize, Meeting>,
    /// Of each step citing a define of a name, a function or a recursion
    /// whose claim is one equation, which side has the define at its head
    /// (`formulas::define_sides`), by the step's line. A step that claims a
    /// function on a set is left out.
    pub define_sides: IndexMap<usize, DefineSide>,
    /// Where in the line each calculation link cites the link stands, by
    /// the link's line (`formulas::link_places`). A link read off a chain,
    /// a = c of a = b = c, is placed at the chain's sentence with the pair it
    /// reads as `written`.
    pub link_places: IndexMap<usize, FirstAt>,
    /// How the line met each calculation link it does not state as written,
    /// as a restatement's (`Restated::Stated`): `F(0) + G(0) = G(1)` of `G(0 + 1) = F(0) +
    /// G(0)`, the link the first tree and the line the second. By the
    /// link's line (`formulas::link_places`).
    pub link_meetings: IndexMap<usize, Meeting>,
    /// Which way each calculation link that cites a line faces what the line
    /// says, an equation of the line's turned round where the link writes
    /// its sides the other way (`citations::facing_of`), by the link's line
    /// (`formulas::link_places`). None where the line says no equation or no
    /// side meets; left out where the link is not placed.
    pub link_facings: IndexMap<usize, Option<Facing>>,
    /// Which way each calculation link citing a define of a name, and each
    /// step citing one, faces the define's equation, by the link's line or
    /// the line of the step's justification (`formulas::define_facings`);
    /// left out where no side meets, and for a define of a function or a
    /// recursion, which says no one equation.
    pub define_facings: IndexMap<usize, Facing>,
    /// How each `substitute` step and calculation row writing no rows makes
    /// its claim, by the line of its justification; none where the
    /// equation is put at places only a standard order of the trees finds,
    /// or an identity element is dropped on the way
    /// (`citations::substitutions`). Of a `substitute` step writing rows,
    /// each identity element a row drops where it parts from the row above
    /// is in `identities_dropped` (`DroppedIn::Row`), with how what it
    /// leaves is a number.
    pub substituted: IndexMap<usize, Substituted>,
    /// How each row of a `substitute` step after the first makes the row:
    /// the change its reason proves put into the row above, by the line of
    /// the row's reason (`citations::row_substitutions`). Apart from
    /// `substituted`, which has under that line how the reason itself makes
    /// the change.
    pub substituted_rows: IndexMap<usize, Substituted>,
    /// Of a substitution into a line's sentences together whose claim has
    /// as many sentences, each claim sentence as made from the line's
    /// sentence in its place, by the line of the justification and the
    /// sentence's place (`citations::sentence_substitutions`): a backend
    /// that names the sentences apart puts the equation into each.
    pub substituted_sentences: IndexMap<(usize, usize), Substituted>,
    /// What each of the theorem's `let` lines asserts that the page does not
    /// read as a formula, `f : A → B be one-to-one` as `f : A → B is
    /// one-to-one`, by the hypothesis's index; empty for any other line
    /// (`library::let_assertions`).
    pub asserted: Vec<Vec<Node>>,
    /// The same of each `let` opening a block, `let X ⊆ A`, by the line it
    /// is on (`library::opener_assertions`).
    pub opener_asserted: IndexMap<usize, Vec<Node>>,
    /// How each contradiction's supposition stands to what it shows, by the
    /// line its `suppose` is on (`formulas::suppositions`).
    pub supposed: IndexMap<usize, Supposition>,
    /// The two lines each step written `contradicting N` that ends a block
    /// or a case closes it on, by the line of its justification
    /// (`formulas::contradictions`).
    pub contradicted: IndexMap<usize, Contradicted>,
    /// What each `cases` step splits, by the line of its justification
    /// (`formulas::cases_splits`): one split for each line it cites, in
    /// the order it cites them.
    pub cases_from: IndexMap<usize, Vec<CasesSplit>>,
    /// How each step that ends a block, a part of one or the proof meets
    /// what it owes, by the line of its justification: one meeting for each
    /// part of its "and" in order (`formulas::ended_meetings`), what the
    /// step says the first tree and what it owes the second.
    pub ends_met: IndexMap<usize, Vec<Meeting>>,
    /// How the step ending the proof meets the conclusion as the statement
    /// means it, its defines written out as set.mm states it
    /// (`sorts::statement_definitions`), by the line of its justification:
    /// one meeting for each part of its "and", each define read out where
    /// the two differ (`formulas::ended_written_out`). Only for a theorem
    /// whose statement writes a define out. A backend that states the
    /// conclusion with the defines' names reads `ends_met` instead.
    pub ends_written_out: IndexMap<usize, Vec<Meeting>>,
    /// How each `both directions` step's directions assume the claim's
    /// sides: for each direction in order, its assumption as written (the
    /// first tree) met with the side it starts from (the second). By the
    /// step's line (`formulas::assumed_meetings`).
    pub assumed_met: IndexMap<usize, Vec<Meeting>>,
    /// How each opener that stands for part of its block's claim meets that
    /// part, by the opener's line (`formulas::opener_meetings`): a `proof`
    /// block's `assume` line, as the page writes it (the first tree), with
    /// what the claim supposes there, and a case that says it is the claim
    /// with the claim. A backend carries the one to the other as they met:
    /// `0 ≠ b` assumed where the claim supposes `b ≠ 0` is met turned.
    pub opener_met: IndexMap<usize, Meeting>,
    /// How each calculation's first and last terms meet the step's claim,
    /// by the line of its justification: permuted where a listed set's
    /// members stand in another order (`formulas::calculation_meetings`).
    /// The claim is the first tree and the chain's ends the second.
    pub calculation_ends: IndexMap<usize, Meeting>,
    /// The terms of each calculation as its rows read them, by the line of
    /// its justification, where one reads otherwise than alone: the 1 of
    /// `= 1` under a term of 𝔽₂[G] is the ring's (`page::chain_terms`).
    /// The Lean writer writes the chain's terms so; Metamath reads each row as
    /// one relation, whose two terms it reads together.
    pub calculation_terms: IndexMap<usize, Vec<Node>>,
    /// Where the first row of each `substitute` step with rows stands in the
    /// line it cites, and how its last row meets the step's claim, by the
    /// line of the step's justification (`formulas::substitute_row_ends`).
    pub substitute_ends: IndexMap<usize, RowEnds>,
    /// How far out each row of a `substitute` step reads the change it
    /// makes to the row above: the term whose sides are its reason's
    /// equation's (`formulas::rows_met`). A backend reads the rows with it
    /// (`proof::substitute_rows`).
    pub rows_met: RowsMet,
    /// Each term a step puts where a notation asks a number system, a of
    /// a ≡ b (mod n) in ℤ, with how the step shows it is in that system
    /// (`formulas::check_place_systems`), by the step's index: so that a
    /// backend proves the membership as the check found it.
    pub places_shown: Vec<Vec<PlaceShown>>,
    /// Each claim the `membership` method proves, by the line its reason
    /// is on, whose term is in its system beside an equation a line it
    /// names says (`ShownBy::Beside`): a^(p − 1) ∈ ℤ from a^(p − 1) =
    /// a^(p − 2)·a and a^(p − 2) ∈ ℤ. A backend proves it the same way.
    pub members_shown: IndexMap<usize, PlaceShown>,
    /// Each claim the `inspection` method decides holds, a step's or a
    /// requires line's, by the line its reason is on: the case that decided
    /// it (`methods::inspection::Case`), and for an "or" of what a term is,
    /// the cited line whose membership it is read against. A backend
    /// proves each case one way: r = 0 or r = 1 or r = 2 from r ∈ {0, …, 2}
    /// by the range's bounds.
    pub inspected: IndexMap<usize, Inspection>,
    /// Each claim that two pairs differ, by the line its reason is on, with
    /// the coordinate its method found them apart at
    /// (`formulas::pairs_apart`): the first of (1, 1) ≠ (2, 3) by
    /// arithmetic, the second of (a, b) ≠ (c, d) by algebra from b ≠ d. A
    /// backend proves the pairs apart there.
    pub pairs_apart: IndexMap<usize, Coordinate>,
    /// The parts of the terms a reason's claim and lines write that the
    /// lines it names put in a number system, each with how, by the line
    /// the reason is on: a step's, or a requires line's
    /// (`formulas::held_by_lines`). The said-once walk takes a term apart
    /// into its parts and reads each here, so that a backend names a part
    /// whole from the line the check found, m of m² from `m ∈ ℕ`, and from
    /// no line the reason does not name.
    pub held_by_lines: IndexMap<usize, Vec<HeldByLines>>,
    /// The notations whose parts stand in no order (`commutes any order`)
    /// that a reason's claim and the lines it names write with their parts
    /// in more than one order, |AB| in one and |BA| in another, by the line
    /// the reason is on: a step's, or a requires line's
    /// (`formulas::commuted_by_lines`). The reason reads them as one term;
    /// a backend turns each by its own lemma where it works on the terms
    /// as written.
    pub commuted_by_lines: IndexMap<usize, Vec<String>>,
    /// The notations whose parts stand in no order that an `inequalities`
    /// row and the row above write with their parts in more than one
    /// order, |AB| in one and |BA| in the other, by the row's line; and
    /// that a requires line naming one manipulation and the relation of the
    /// line it is made of write so, by the requires line
    /// (`formulas::rows_commuted`). A row is read as the row above with one
    /// manipulation, so a backend reading the two as they are spelt puts
    /// every such pair in order first.
    pub rows_commuted: IndexMap<usize, Vec<String>>,
    /// Each denominator an `algebra` or `inequalities` reason clears, with
    /// why it is not zero there, by the line the reason is on: a step's, a
    /// requires line's or a calculation row's (`formulas::cleared`). The
    /// reason multiplies through by it, in its claim or in a line it
    /// combines, and that holds only where it is not zero, so a backend
    /// clears each knowing why: `3n − 1` by the line saying `3n − 1 ≠ 0`,
    /// N! as a positive integer. A division the line writes is asked of
    /// where it is written as well (`conditions`); this is what the reason
    /// uses.
    pub cleared: IndexMap<usize, Vec<NotZero>>,
    /// Each partial operation a step's claim, a requires line or a row
    /// writes, with what its condition asks there and how that is shown, by
    /// the line the claim's reason is on (`formulas::conditions`,
    /// `DATABASE.md`, condition).
    pub conditions: IndexMap<usize, Vec<PartialCondition>>,
    /// How an `algebra` claim is made of the lines it cites, by the line
    /// its reason is on, as `cleared` keys them
    /// (`formulas::combinations`): the backends write what is recorded,
    /// and do not look for it.
    pub combinations: IndexMap<usize, AlgebraMade>,
    /// How an `algebra` claim between matrices or vectors, or of numbers
    /// with a 1 × 1 product in it, read its 1 × 1 products as numbers, by
    /// the line its reason is on, as `combinations` keys them; only where
    /// it met one (`formulas::combinations`). A backend takes the same
    /// pieces out and turns the same ones, and does not look for them.
    pub one_by_one: IndexMap<usize, OneByOneRead>,
    /// Each closed interval the page lets a letter range over, by a `let`,
    /// an `obtain`, a "for all" or a "there is", with how its ends are
    /// numbers (`intervals::interval_ends`), once for each interval. The
    /// interval's shape puts its members in ℝ; a backend proving a member
    /// real from the interval proves the ends as recorded here.
    pub interval_ends: Vec<IntervalEnds>,
    /// What each step, block and requires line may rest on
    /// (`checker::rests`).
    pub rests_on: RestsOn,
    /// The defined names a reason is read with written out, by the line the
    /// reason is on: a step's, a requires line's, a calculation's or a
    /// substitution's row, or the reason under a define that says a kind
    /// (`formulas::defines_read`). Each is a define the reason cites, or one
    /// a theorem of the file it cites is stated over, that the claim, a line
    /// it cites or a requires line above names, or that such a define's value
    /// names, in the order the defines are written. A define is written in
    /// terms of those above it, so a backend writing each out in turn from
    /// the last leaves none. A function's name stands for each of its
    /// applications, written out at its argument.
    pub defines_read: IndexMap<usize, Vec<String>>,
    /// For each reason, by the line it is on, each application of a
    /// function a define in scope gives, in its claim and the lines it
    /// cites, with what says the argument is in the define's domain
    /// (`citations::domains_read`). A backend writing the define out at the
    /// argument proves the membership so.
    pub domains_read: IndexMap<usize, Vec<AppliedDomain>>,
    /// For each substitution of a function, by the line it is on, f of
    /// `substitute f = g`: each place what it is put into applies f, with
    /// what says the argument is in the domain f's type gives, in X where f
    /// is one of the permutations of X, or in `the domain of f` where neither
    /// is said (`citations::functions_put`). A
    /// backend whose f is defined off its domain puts g(c) for f(c) by that
    /// membership; in Metamath f and g are one function, and it reads none.
    /// The trees are as the page reads (`page_as_read`), but for what a line
    /// that says the membership writes, which is written out as the line is.
    /// An application placed only by the other function's domain is left
    /// out; one nothing places is a problem (`citations::check_functions_put`).
    pub functions_put: IndexMap<usize, Vec<AppliedDomain>>,
    /// The conclusion's applications of the defines in scope, which the last
    /// step carried to the statement as set.mm writes it reads at each
    /// argument, each placed from what the proof holds at its outermost
    /// level, with the last step's reason line, where the carrying is built
    /// (`citations::conclusion_domains`). None where the conclusion applies
    /// none, or the proof has no last step.
    pub conclusion_domains: Option<ConclusionDomains>,
    /// For each reason, by its line, the function types it has in reach,
    /// as the page writes them: those the `let` and `obtain` lines in scope
    /// give, and those the lines it names write (`citations::function_types`).
    /// A backend proving a function's value takes the function's type from
    /// these.
    pub function_types: IndexMap<usize, Vec<Node>>,
    /// Of each step citing a define by recursion, the value it takes and
    /// the index the step rule is taken at, with what says the index is in
    /// the domain (`citations::recursion_steps`). By the step's line.
    pub recursion_steps: IndexMap<usize, RecursionStep>,
    /// Of each define by recursion, by its label, each rule's calls of the
    /// functions the define gives, rule by rule in the order written, and
    /// where each is below its rule's head (`formulas::recursion_calls`): a
    /// backend that proves such functions exist proves each call below.
    pub recursion_calls: IndexMap<String, Vec<Vec<CallBelow>>>,
    /// Each step and requires line the checker reads at a member of its
    /// claim's "for all" (`SYNTAX.md`, a step said of every member;
    /// `citing::at_a_member`), by the line of its justification, with the
    /// binder taken off. A backend proves the body at that letter and
    /// generalises; one not here is proved whole.
    pub at_member: IndexMap<usize, AtMember>,
    /// Each "for all" a line a step may cite says that the step reads at a
    /// block's letter, with that letter, by the step's index
    /// (`Known::letters_read_at`): 5.6's "for all a ∈ {2, …, p − 2}, f(a) ∈
    /// ℤ" says f(a) ∈ ℤ at the a of the block 5.7 stands in. A backend
    /// reads the line at the letter the check read it at.
    pub read_at: Vec<Vec<ReadAt>>,
    /// What the statement's hypotheses bound below, y − 3 ≥ 0 of `y ≥ 3`
    /// (`citing::bounds`), read with the letters the header lets.
    pub statement_bounds: SaidBounds,
    /// What the hypotheses say without writing it: `A ≥ 0` of a real letter A
    /// where one asserts an order √A is a side of, as only a real number is
    /// ordered and √A is real only of an A at least 0
    /// (`checker::bounds::roots_said`). None of a letter a hypothesis bounds.
    /// Each is among the statement's bounds and every step's. A backend
    /// whose real root is taken of every number states it.
    pub statement_roots: Vec<Node>,
    /// The labels of the header's defines of functions and recursions whose
    /// names the statement does not write: not in a hypothesis, not in the
    /// conclusion, and not in a define of the header the statement writes. A
    /// backend that states a header's function opens these in the proof, as
    /// a define below the conclusion is opened (`opened_in_proof`).
    pub unstated_defines: BTreeSet<String>,
    /// What the lines in scope at each step bound below, by the step's
    /// index, read with the step's letters (`checker::bounds`). A backend
    /// writes a square root or a real power of a base at least 0 as a real
    /// one, as Metamath proves `√x ∈ ℝ` from `0 ≤ x`.
    pub bounds: Vec<SaidBounds>,
    /// What each step's own lines bound below besides, by the step's index:
    /// `bounds`, with what its requires lines and the facts its reason
    /// reads bound (`checker::bounds::said_beside`), as `φ(p) = p − 1`
    /// is written in ℕ where a requires line says p − 1 ∈ ℕ₀.
    pub step_bounds: Vec<SaidBounds>,
    /// What any line of the theorem bounds below: the statement's
    /// hypotheses, the lines in scope at every step and every requires
    /// line, a step's or a naming `let`'s, together (`statement_bounds`,
    /// `bounds`). A backend writes a square root or a
    /// real power of a base the page shows at least 0 anywhere in one form
    /// throughout, as the statement's own may come before the line that
    /// shows it.
    pub page_bounds: SaidBounds,
    /// What the parts before a part of each formula of a step bound below,
    /// by the step's index, by those parts (`citing::bounds::PartBounds`,
    /// `checker::bounds::parts_bounded`): its claim and requires lines, read
    /// with the step's letters and `bounds`. A backend that writes a later
    /// part knowing the earlier reads it here.
    pub part_bounds: Vec<PartBounds>,
    /// Each formula of the page, and each assertion a `let` makes, with every
    /// name a term define of the statement gives written out as the term it
    /// names (`statement_definitions`), by the formula as the page writes
    /// it; a formula it leaves as it is has no entry. Lean states the
    /// statement so.
    pub statement_written: IndexMap<ByShape, Node>,
    /// `part_bounds` of the statement's formulas, its hypotheses, its
    /// conclusion and its defines, read with the header's letters and
    /// `statement_bounds`: x ≥ 0 of `x > 0` for the √x of "there is x ∈ ℝ
    /// such that x > 0 and x² < √x".
    pub statement_part_bounds: PartBounds,
    /// The sets the lines in scope at each step say are finite in words,
    /// `W is finite` or `B ⊆ A` of a finite A, as printed, each with why,
    /// by the step's index (`citing::finite::finite_sets_in_words`): a
    /// count of one is a natural number from there on, as of one
    /// `said_finite` holds.
    pub finite_at: Vec<FiniteSets>,
    /// Each sentence of each step's claim, by the step's index and the
    /// sentence's place in the claim, with the sets it is written with as
    /// finite (`SentenceFinite`), a count at least 1 read by the step's
    /// letters and `bounds`.
    pub claim_finite: Vec<Vec<SentenceFinite>>,
    /// Of each "if P then Q" on the page, the sets P makes finite within Q,
    /// as `finite_sets` reads P: X of "if |X| = m then |𝒫X| = 2^m", by the
    /// whole sentence as a tree (`formulas::finite_under`). A backend that
    /// writes a count by whether its set is finite writes Q's so.
    pub finite_under: IndexMap<ByShape, FiniteSets>,
    /// The number system each letter the page's lines put in sets of
    /// numbers is in, the widest of them, A of `let A be an element` and
    /// `A ∈ ℝ ∖ ℚ` (`citing::number_sets::element_systems`): what a backend
    /// whose letters are typed gives the letter.
    pub element_systems: IndexMap<String, System>,
    /// The function letters the page's lines give a type between sets of
    /// numbers, f of `f : D → ℝ`, with the systems of the domain and the
    /// codomain (`citing::number_sets::function_systems`).
    pub function_systems: IndexMap<String, Between>,
    /// The steps that say which numbers a define's values, or a defined
    /// set's members, are among, by the define's name, in page order: `f :
    /// ℕ → ℚ`, `for all x ∈ ℚ, g(x) ∈ ℕ`, `S ⊆ ℚ` (`SYNTAX.md`, a define's
    /// numbers). The define says none itself. A backend whose numbers are
    /// typed builds the define in the widest, and takes a narrower one
    /// from the step that says it.
    pub define_values: IndexMap<String, Vec<ValuesSaid>>,
    /// The record with what the theorem's file defines outside it written
    /// out, and each phrase as its meaning, read again of the page as
    /// written (`checker::written`); None where the file defines nothing
    /// so and the record stands as read.
    pub written: Option<Box<CheckedTheorem>>,
    /// The defined names that stand for a number system, their defines read
    /// out, W of `let W = ℤ` and of `let W = V` with `let V = ℤ`
    /// (`Known::systems`). The page is read with each written as the
    /// system wherever it stands, so a backend names none of them.
    pub system_names: BTreeSet<String>,
}

/// A "for all" a cited line says, and the block's letter it is read at
/// (`CheckedTheorem::read_at`).
#[derive(Clone, Debug)]
pub struct ReadAt {
    /// The line that says the "for all", by the reference that names it.
    pub line: String,
    /// The "for all", as the line says it.
    pub said: Node,
    /// The letter of the block around the step that its set holds.
    pub letter: Node,
    /// Where the block's `let` line says the letter is in that set, `K7` of
    /// `let a ∈ {2, …, p − 2} (K7)`: what proves the letter is there.
    pub opened_by: FirstAt,
}

/// A part a reason's lines put in a number system, and how
/// (`CheckedTheorem::held_by_lines`): the derivation the one membership
/// rule gives for a part the walk takes as it stands
/// (`methods::membership::held_shown`), a stated line, a row of the
/// closure or a cited equation, never `Shown::Walked` at its root.
#[derive(Clone, Debug)]
pub struct HeldByLines {
    pub term: Node,
    pub system: System,
    pub shown: Shown,
    /// Where `shown` is `Shown::Stated`, the line the reason names that
    /// states it, and the sentence or part: line 1b of `a/k ∈ ℤ`, which a
    /// backend writing `a/k` as the integer that line gives names it by.
    /// None of any other derivation, and of a membership a backend proves
    /// for itself and holds as stated.
    pub stated_at: Option<FirstAt>,
    /// Each other spelling the page writes `term` in, which the check reads
    /// as `term`: `3 · m²` of `3 · m^2`. A backend asks the record of a part
    /// by the tree it writes, `term` or one of these.
    pub spelt: Vec<Node>,
}

impl HeldByLines {
    /// Whether the entry is of `part`, as the check reads it or as the page
    /// spells it (`spelt`).
    pub fn is_of(&self, part: &Node) -> bool {
        iter::once(&self.term)
            .chain(&self.spelt)
            .any(|t| t.spelt_alike(part))
    }
}

/// The sets one sentence of a step's claim is written with as finite
/// (`CheckedTheorem::claim_finite`), beside those the lines in scope make
/// finite (`finite_at`).
#[derive(Clone, Debug, Default)]
pub struct SentenceFinite {
    /// What the claim's other sentences make finite, W of "W is finite and
    /// |W| ≥ k" at its second sentence (`citing::finite::finite_sets`).
    pub by_others: FiniteSets,
    /// What the sentence says of itself, a count it gives as a number at
    /// least 1, which vouches for its own set; a count that may be 0 does
    /// not (`citing::finite::finite_sets_vouched`).
    pub by_itself: FiniteSets,
}

/// One thing on the page a step, a block or a requires line may rest on
/// (`CheckedTheorem::rests_on`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Resting {
    /// A line by the number or label the page cites it by: a step, a
    /// hypothesis, a block's opener, or a define.
    Named(String),
    /// A requires line, by the page line it is on.
    Requires(usize),
    /// What the block of the step so numbered assumes.
    Assumes(String),
    /// A define the page imports without a label, by the name it gives,
    /// which no line can cite.
    Unlabelled(String),
}

/// What each step and requires line may rest on, by the page's rules
/// (`checker::rests`, `ELABORATION.md` proof rules). A backend that builds
/// a proof by a search of its own checks the proof against it.
#[derive(Clone, Debug, Default)]
pub struct RestsOn {
    /// Each step alone, by the step's index: the lines its reason cites,
    /// the line it contradicts, its requires lines, and the defines its
    /// reason and its chain's reasons read with.
    pub steps: Vec<BTreeSet<Resting>>,
    /// Each step closing the block it opens, by the step's index: what the
    /// step alone may rest on, and the block's own steps and their requires
    /// lines, its openers, what it assumes, the defines inside it, the lines
    /// a `join` or `restate` inside it cites, and the line a step closing on
    /// a contradiction contradicts.
    pub blocks: Vec<BTreeSet<Resting>>,
    /// Each requires line, by the page line it is on: the lines its reason
    /// cites, the defines it reads with, and itself. A chain's line also
    /// rests on its step's requires lines, and a let's reason on the let's.
    pub requires: IndexMap<usize, BTreeSet<Resting>>,
    /// What each step, its block and its requires lines may rest on without
    /// naming it, by the step's index (`READERS.md`, what is said once).
    pub unnamed: Vec<BTreeSet<Unnamed>>,
    /// The labels of the theorem's sort lines: `let X be a set`, a point, a
    /// function, a group or a graph, and a subgroup an `assume` says there
    /// is. A sort is stated once, like a declared type, and every step may
    /// rest on it without naming it.
    pub sorts: BTreeSet<String>,
}

/// A line, or one sentence of it, a step may rest on without naming it
/// (`RestsOn::unnamed`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Unnamed {
    /// The line, by the reference that names it.
    pub line: String,
    /// The sentence of the line, by its place among the sentences it writes,
    /// from 0; None for the whole line.
    pub sentence: Option<usize>,
    pub why: UnnamedWhy,
}

/// Why a step may rest on a line it does not name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnnamedWhy {
    /// It introduces a letter in a set, `let u ∈ A ∖ B` or `N ∈ ℕ` of an
    /// `obtain`: the letter's membership of that set and of each number
    /// system containing it is said once, where the letter is introduced
    /// (`READERS.md`; `CheckedTheorem::introduced_at`). A block's `let`
    /// line is one, so a "for all" the step cites is read at the block's
    /// letter by it.
    SaidOnce,
    /// It gives a function obtained by a step its type, or says a letter is
    /// a point, as a sort line does.
    Typed,
    /// It bounds a term below or makes a set finite, which a backend whose
    /// library asks more than the page does takes from the lines in scope
    /// (`LEAN.md`): `bounds`, `finite_at` and `said_finite`, and a define
    /// those name.
    InScope,
}

/// A closed interval a line lets a letter range over, its ends each in the
/// system the interval asks, ℝ for [a, b], as the one membership rule
/// shows it over no lines (`CheckedTheorem::interval_ends`).
#[derive(Clone, Debug)]
pub struct IntervalEnds {
    /// The interval, without any points the line takes out of it.
    pub interval: Node,
    pub low: Shown,
    pub high: Shown,
}

/// A part a reason divides by, and why it is not zero
/// (`CheckedTheorem::cleared`, `methods::membership::nonzero_how`).
#[derive(Clone, Debug)]
pub struct NotZero {
    pub term: Node,
    pub by: NonzeroBy,
}

/// The binder a step read at a member takes off its claim
/// (`CheckedTheorem::at_member`): "for all k ∈ X" gives letter k over X, and
/// "for all X ⊆ A" letter X over the parts of A.
#[derive(Clone, Debug)]
pub struct AtMember {
    pub letter: String,
    pub set: Node,
}

/// How a line about an absolute value shows a term's condition, since |t| >
/// 0 exactly when t ≠ 0 (`SYNTAX.md`, what shows an operation's
/// condition).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Absolute {
    /// The line says `0 < |t|` or `|t| > 0`, and t is not zero.
    OfPositive,
    /// The term is |t|, and the line says `t ≠ 0` either way round or `t >
    /// 0` either way round: |t| is not zero, and above 0.
    OfInside,
}

/// Why a part a reason divides by is not zero.
#[derive(Clone, Debug)]
pub enum NonzeroBy {
    /// A line the reason rests on says so: `line` is what says it, as the
    /// check read it, `d ≠ 0` either way round or a sign, `0 < d`, `d > 0`,
    /// `d < 0` or `0 > d`; `from` is the sentence it is read from, `line`
    /// itself or a fact implying it, `d ∈ ℕ` of `d > 0`; `at` is where the
    /// page writes `from`, and `place` the sentence and part there, with
    /// `from` as the page writes it, which a backend finds the line by.
    /// None of a member a claim said of every member gives.
    /// `absolute` is how the line meets the part where it speaks of an
    /// absolute value (`Absolute`), and None where it speaks of the part
    /// itself.
    Stated {
        line: Node,
        from: Node,
        at: StatedIn,
        place: Option<FirstAt>,
        absolute: Option<Absolute>,
    },
    /// Numerals alone, whose value is not zero.
    Numerals,
    /// A positive integer: the one membership rule puts it in ℕ, as it
    /// does k, j·(j + 1), 2^n and (k + 1)! where k, j and n are letters in
    /// ℕ, and f(k) where f : ℕ → ℕ; `shown` is how.
    /// `stated_at` is where the page states the membership `shown` takes
    /// as it stands, d ∈ ℕ, which a backend finds the line by; None where
    /// `shown` is no stated line.
    Positive {
        shown: Shown,
        stated_at: Option<FirstAt>,
    },
}

/// A partial operation the page writes, what its record's condition asks
/// of its inputs there, and how that is shown (`CheckedTheorem::conditions`,
/// `DATABASE.md`, condition).
#[derive(Clone, Debug)]
pub struct PartialCondition {
    /// The operation as the page writes it, `1/(n − 2)`.
    pub applied: Node,
    /// What it asks, its holes filled: `n − 2 ≠ 0`.
    pub asks: Node,
    /// Each part what it asks follows from, with how each is shown: the
    /// parts of `n − 2` where it is a product, and one part otherwise. Of
    /// a condition of two ways, `_2 ∈ ℕ₀ or _1 ≠ 0`, the way shown.
    pub parts: Vec<ConditionPart>,
}

/// One part of what a partial operation asks, and how it is shown.
#[derive(Clone, Debug)]
pub struct ConditionPart {
    pub term: Node,
    pub sign: Sign,
    pub by: ConditionBy,
}

/// What a condition asks of a part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sign {
    /// `t ≠ 0`.
    NotZero,
    /// `t > 0`.
    Positive,
    /// `t ≥ 0`.
    AtLeastZero,
    /// `t ∈ ℕ₀`.
    Whole,
    /// `t ∈ ℤ`, of the exponent of a group element's power.
    Integer,
    /// `t ∈ ℕ`, of a size of a matrix or a vector.
    Natural,
    /// A fact of numerals alone, decided whole: `5 is odd`.
    Closed,
    /// A membership in the set the condition names, whole: `i ∈ {1, …, n}`
    /// of an entry A(i, j) of an n × m matrix.
    Member,
    /// A least value the condition names, whole: `n ≥ 2` of a minor of an
    /// n × n matrix, whose size n − 1 is at least 1.
    AtLeast,
}

/// How a part of a condition is shown: by the short list or by a line
/// (`SYNTAX.md`).
#[derive(Clone, Debug)]
pub enum ConditionBy {
    /// A line the claim rests on says so: `line` is what says it, as the
    /// check read it, `t ≠ 0`, `t > 0` or `t ≥ 0` either way round; `from`
    /// the sentence it is read from, `line` itself or a fact implying it;
    /// `at` where the page writes `from`.
    Stated {
        line: Node,
        from: Node,
        at: StatedIn,
    },
    /// The line itself says so: another sentence of its claim, or what a
    /// binder or an "if" it opens says of the part, `x > 0` of "for all
    /// x ∈ (0, 1]".
    Opened { line: Node },
    /// Numerals alone decide it, by `arithmetic` or `real arithmetic`.
    Numerals,
    /// The one membership rule puts it in ℕ, a positive integer, or for
    /// `t ≥ 0` and `t ∈ ℕ₀` in ℕ₀; `shown` is how.
    Member { system: System, shown: Shown },
    /// A letter in the range its introducing line puts it in, said once,
    /// uncited: `i ∈ {1, …, n}` of `let i ∈ {1, …, n}`; `at` is where that
    /// line says it.
    Introduced { at: FirstAt },
    /// A permutation's value at a member of the set it permutes: σ(x) ∈ X,
    /// where a line or a binder says σ ∈ the permutations of X; `map` is
    /// how σ ∈ the permutations of X is shown, `argument` how x ∈ X is.
    Permuted {
        map: Box<ConditionBy>,
        argument: Box<ConditionBy>,
    },
    /// A member of a part of the set is a member of the set: τ ∈ S where a
    /// fact says τ ∈ Y and another Y ⊆ S, a ∈ S where one says a ∈ S ∖ Y,
    /// and τ ∈ S of τ ∈ Y ∪ {a} where facts say both parts are within S.
    /// `member` is the membership read from; `parts` the facts that put its
    /// set within S, Y ⊆ S and a ∈ S ∖ Y, none for a difference alone.
    Within { member: Node, parts: Vec<Node> },
    /// A line about an absolute value, which `by` shows, says so: `0 < |t|`
    /// of t ≠ 0, and `t ≠ 0` of |t| ≠ 0 and |t| > 0; `way` is which.
    Absolute { way: Absolute, by: Box<ConditionBy> },
}

/// Where the page writes a line a reason rests on (`NonzeroBy::Stated`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StatedIn {
    /// A line the reason cites, by the reference that names it.
    Cited { line: String },
    /// A requires line, the step's own or one above the requires line the
    /// reason is of, by the page line it is on.
    Requires { line: usize },
    /// What a claim said of every member gives its member: x ∈ [a, b] of
    /// "for all x ∈ [a, b], …".
    Member,
}

/// A term a step puts where a notation asks a number system, and how the
/// step shows it is in that system.
#[derive(Clone, Debug)]
pub struct PlaceShown {
    pub term: Node,
    pub system: System,
    pub by: ShownBy,
}

/// The case of `inspection` that decided a claim
/// (`CheckedTheorem::inspected`, `methods::inspection::Case`).
#[derive(Clone, Debug)]
pub enum Inspection {
    /// A line of "or"s saying what a term is, one equation for each element
    /// of the set a cited membership puts it in: where that membership
    /// stands among the cited lines, and whether the set is a range of
    /// integers.
    OneOf { at: FirstAt, range: bool },
    /// Whether a number is prime.
    Prime,
    /// That nothing is in ∅.
    Empty,
    /// A membership of a set listed in full, or its denial. Of a pair said
    /// not to be in it, `apart` says of each listed member, in the list's
    /// order, the coordinate it differs from the pair at; empty otherwise.
    Member { apart: Vec<Option<Coordinate>> },
    /// The size of a set listed in full.
    Size,
    /// The size of a set taken by a property from a set listed in full;
    /// `kept` says of each listed member, in the list's order, whether the
    /// property holds of it.
    TakenSize { kept: Vec<bool> },
    /// A set taken by a property from a set listed in full, said equal to
    /// the members it keeps; `kept` as of `TakenSize`.
    Taken { kept: Vec<bool> },
    /// Any other the method decides.
    Other,
}

/// A step saying which numbers a define's values are among, or a defined
/// set's members (`CheckedTheorem::define_values`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ValuesSaid {
    /// The step's index.
    pub step: usize,
    /// The numbers it says: ℕ of `for all x ∈ ℚ, g(x) ∈ ℕ`, ℚ of `f : ℕ →
    /// ℚ`.
    pub system: System,
    /// Whether the step gives the function's type, `f : ℕ → ℚ`, which a
    /// backend whose functions are typed gives the function; or says its
    /// values at every member, or a set's members, a fact of numbers that
    /// may be wider than the define's.
    pub typed: bool,
}

/// How a step shows a term is in a number system.
#[derive(Clone, Debug)]
pub enum ShownBy {
    /// By what the page says once and the lines the step names that state
    /// memberships (`methods::membership::said`).
    Said,
    /// By an equation a line the step names says, which puts the term
    /// beside `other`, a term in the system: a·f(a) of a·f(a) = f(a)·a
    /// where a requires line says f(a)·a ∈ ℤ (`Besides`).
    Beside(Box<Besides>),
    /// A function's value at a point of its domain, by its type `map`,
    /// `f : ℕ → ℕ` of f(a) with a ∈ ℕ, the function applied at `at`.
    Typed { map: Node, at: Node },
    /// The term as a define the claim cites writes it out, `value`: e(i) ∈
    /// ℕ of `let e(i) = p` with p ∈ ℕ, as p is.
    Define { value: Node },
}

/// A row of the closure table (`rules::WHOLE`) that puts a term in a
/// system by its operation, and the term's two parts in the systems the
/// row asks: (t + 1) mod 10 ∈ ℕ₀, an integer modulo a natural number.
#[derive(Clone, Debug)]
pub struct WholeRow {
    /// The row, by its operation.
    pub op: String,
    pub left: Node,
    pub right: Node,
}

/// An equation that puts a term beside `other`, a term in a number system
/// (`ShownBy::Beside`, `LinesHold::Beside`).
#[derive(Clone, Debug)]
pub struct Besides {
    /// The equation, as the lines hold it.
    pub equation: Node,
    /// Where the page states the equation, which a backend finds it by;
    /// None where no line the reason names does.
    pub equation_at: Option<FirstAt>,
    /// Its side that is not the term.
    pub other: Node,
    /// Which side the term is: straight where it is the left side, a·f(a)
    /// of a·f(a) = f(a)·a; turned where it is the right.
    pub facing: Facing,
    /// The line stating `other` is in the system, as the lines hold it;
    /// None where the page says it once or the closure table puts it there.
    pub other_stated: Option<Node>,
    /// Where the page states `other_stated`, which a backend finds it by.
    pub other_at: Option<FirstAt>,
    /// The closure table's row that puts `other` in the system, where no
    /// line states it: (t + 1) mod 10 beside s(t).
    pub other_row: Option<WholeRow>,
    /// Another equation the lines hold that puts `other` beside a term in
    /// the system, where no line states it, no row puts it there and the
    /// page does not say it once: y = r of `let r ∈ ℝ` and x = y = r,
    /// carrying x on from x = y.
    pub other_beside: Option<Box<Besides>>,
}

impl Besides {
    /// The equation a derivation holds a term by, where it holds the term
    /// itself so (`Shown::as_held`), with how the other side is held: a
    /// stated line, a whole number's row, another equation, or else as the
    /// page says it once. None where the term is held otherwise. `place`
    /// gives where the page states a fact the reason rests on.
    pub fn of(
        shown: &Shown,
        place: &dyn Fn(&Node) -> Option<FirstAt>,
    ) -> Option<Besides> {
        let Shown::Beside {
            equation,
            other,
            term_left,
            other_shown,
        } = shown.as_held()
        else {
            return None;
        };
        let held = other_shown.as_held();
        let other_stated = match held {
            Shown::Stated { line } => Some(line.clone()),
            _ => None,
        };
        Some(Besides {
            equation: equation.clone(),
            equation_at: place(equation),
            other: other.clone(),
            facing: match term_left {
                true => Facing::Straight,
                false => Facing::Turned,
            },
            other_at: other_stated.as_ref().and_then(place),
            other_stated,
            other_row: match held {
                Shown::Whole { op, parts } => match parts.as_slice() {
                    [left, right] => Some(WholeRow {
                        op: op.clone(),
                        left: left.term.clone(),
                        right: right.term.clone(),
                    }),
                    _ => None,
                },
                _ => None,
            },
            other_beside: Besides::of(held, place).map(Box::new),
        })
    }
}

/// A step's citation of an item as the checker reads it (`citing::taken`,
/// or `citing::obtained` for an obtain): the group of the item's
/// conclusions it takes, and what each of the item's letters stands for.
#[derive(Clone, Debug)]
pub struct Cited {
    /// The item, by its full name.
    pub item: String,
    pub group: usize,
    /// For an obtain, the sentence that says the "there is", by its place
    /// among the sentences of all the item's groups, counted across them in
    /// order as `Concluded::sentence` is (`Taken::obtained` gives its place
    /// in its group).
    pub obtained: Option<usize>,
    pub binding: Binding,
    /// What the reading gave each letter a binder of the item holds
    /// (`Taken::bound`): for a "there is" the citation asks, or a definition
    /// folds, the witness a line names, which the build exhibits.
    pub bound: Binding,
    /// The sentences of the item's conclusions the claim takes, and which
    /// way each is read, each sentence by its place among them all, counted
    /// across the groups in order: the place of the lemma that proves it in
    /// the item's target, which names one lemma to a sentence
    /// (`targets::clauses`). None for an obtain, which takes its group's
    /// "there is" whole.
    pub concluded: Vec<Concluded>,
    /// What each reading of `concluded` is taken from, by the reading's
    /// place there, an obtain's "there is" its one: each part of what the
    /// reading asks first (`Taken::asks_first`), in order, with where it
    /// stands. Empty for a reading as written, which asks nothing first.
    pub firsts: Vec<Vec<First>>,
    /// What supplies each hypothesis of the group the citation takes, in
    /// the group's order: the fact the search took for it (`supplier`),
    /// and where that fact stands.
    pub supplied: Vec<Supplied>,
    /// Each hypothesis of the item that names a thing of a kind, with the
    /// line that introduces what stands for it (`citations::kinds_said`).
    pub kinds: Vec<KindSaid>,
    /// Each item letter the binding gives a value, with the number system
    /// the item takes it in and its value's (`citations::item_letters`).
    pub item_letters: Vec<ItemLetter>,
    /// For each of `concluded`, where the sentence read at the binding and
    /// the claim's sentence it gives are both equations, which way the one
    /// faces the other (`citations::facings`); None where either is no
    /// equation, or no side of the one is alike a side of the other.
    pub facings: Vec<Option<Facing>>,
    /// For each of `concluded`, how the sentence read at the binding met
    /// the claim's sentence it gives (`Known::alike_how`): the identity
    /// elements dropped among it, x − 0 read as x, and the parts of a
    /// notation that stand in no order taken in another order. Of the part
    /// the claim is, where it is one part of the sentence's "and"
    /// (`Concluded::part`, `within`); None where nothing of it meets the
    /// claim's sentence. The item's sentence is the first tree and the
    /// claim's the second (`MetTrees`).
    pub meetings: Vec<Option<Meeting>>,
    /// For each of `meetings`, the two trees it is a meeting of
    /// (`MetTrees`), which its places are counted in.
    pub met_trees: Vec<Option<MetTrees>>,
    /// For each of `concluded`, what the item's sentence gives at the
    /// citation's values, read the recorded way (`Concluded::way`), whole:
    /// "0 − ε < x and x < 0 + ε" of abs-difference-lt at c := 0, δ := ε,
    /// read forwards, whichever part of it met the claim. A backend writes a
    /// citation's part from it (`citing::filled`). None where the item's
    /// group has no such reading.
    pub given: Vec<Option<Node>>,
    /// Each set `given` counts, in its standard spelling, that the claim
    /// counts written otherwise, with the claim's (`CountedAs`): a backend
    /// finds why the set is finite by the claim's spelling, which the
    /// theorem's finite sets are kept under (`counted_as_of`).
    pub counted_as: Vec<CountedAs>,
    /// For each of `concluded`, where the claim's sentence is one part of
    /// what the sentence's part gives once read at the binding, a property
    /// applied taken as its body: which part of that "and", counted from 0
    /// with every conjunction taken apart (`citations::parts_within`). `P(u)` at
    /// P := S ↦ N ∈ S and for all p ∈ S, p ≤ N gives "for all p ∈ T, p ≤ N"
    /// as its part 1. None where the claim's sentence meets the part whole,
    /// or meets no part of it.
    pub within: Vec<Option<usize>>,
    /// What the citation's own pairs make the item's letters, `n := b`, as
    /// the checker reads them (`Parts::seed`): what an obtain unfolds a
    /// definition at, where it claims no conclusion of the item.
    pub written: Binding,
    /// For each of `concluded` read backwards, what the right side of its
    /// `↔` asks at the citation's values, its parts joined by "and" in
    /// order, and where each fact stands (`citations::unfolded`): `u ∈ X
    /// and P(u)` of set-builder at u := L(k), P := "there is a ∈ ℕ₀ with y
    /// = N(a)/10^a", bound a := k, is L(k) ∈ ℝ, then the witness k with k ∈
    /// ℕ₀ and L(k) = N(k)/10^k. None for a sentence read otherwise.
    pub unfolded: Vec<Option<Vec<Unfolded>>>,
    /// Each recursion the cited theorem is stated over, by its define's
    /// label, with the citing proof's define that is the same recursion,
    /// by its label: `D1` of fibonacci-natural is `D1` of a proof that
    /// defines F and G the same way (`citations::recursions_met`).
    pub recursions: IndexMap<String, String>,
}

impl Cited {
    /// The binding with what the citation's own pairs give the letters it
    /// leaves out (`written`), Z of `Z := B` where Z is named only in a
    /// map's type, as the checker finds what supplies a hypothesis
    /// (`citations::with_seed`).
    pub fn binding_with_written(&self) -> Binding {
        let mut out = self.binding.clone();
        for (letter, value) in &self.written {
            out.entry(*letter).or_insert_with(|| value.clone());
        }
        out
    }

    /// How the right side the `k`th concluded sentence reads backwards was
    /// shown (`unfolded`); None for a sentence read otherwise.
    pub fn unfolding(&self, k: usize) -> Option<Unfolding> {
        let parts = self.unfolded.get(k)?.as_ref()?;
        let stated = parts.iter().all(|p| matches!(p, Unfolded::Fact { .. }))
            && parts.iter().any(|p| {
                matches!(
                    p,
                    Unfolded::Fact { fact, by: SuppliedBy::Line(_), .. }
                        if matches!(fact.notation(), THERE_IS | THERE_IS_SOME)
                )
            });
        Some(match parts.as_slice() {
            _ if stated => Unfolding::Stated,
            [Unfolded::Witness { .. }] => Unfolding::Witnessed,
            _ => Unfolding::Parts,
        })
    }
}

/// A set a cited item counts at the citation's values that the step's
/// claim counts written otherwise, one set to the checker
/// (`Cited::counted_as`).
#[derive(Clone, Debug)]
pub struct CountedAs {
    /// The set as the item counts it at the citation's values, in its
    /// standard spelling, `{x ∈ X : 0 < x}`.
    pub item: Node,
    /// The same set as the step's claim writes it, `{b ∈ X : b > 0}`.
    pub page: Node,
}

/// The two trees a concluded sentence's meeting is of (`Cited::meetings`),
/// each before its standard form, in which the meeting's places are
/// counted (`matching::standard`, `Meeting::with_changes`).
#[derive(Clone, Debug)]
pub struct MetTrees {
    /// What the item gives at the citation's values, as the checker
    /// compared it: its sentence read the recorded way, or the part of it
    /// that met; the first tree.
    pub item: Node,
    /// The claim's part, as the checker read it, with the defines the step
    /// cites read out; the second tree.
    pub claim: Node,
}

/// How a definition's right side read backwards was shown, as the checker
/// unfolded it (`Cited::unfolding`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unfolding {
    /// Its "there is" a cited line states whole, with no witness shown: the
    /// line says what the right side asks.
    Stated,
    /// It is one "there is", shown at the witness the citation gives it.
    Witnessed,
    /// Its parts, each where the checker found it supplied.
    Parts,
}

/// One part of what a definition's right side asks, at a citation's values
/// (`Cited::unfolded`).
#[derive(Clone, Debug)]
pub enum Unfolded {
    /// A fact, what supplies it, and how the fact the supplier states met
    /// it (`Supplied::meeting`): `|a(n)| < ε` on a line for `|a(n) − 0| <
    /// ε`, the identity element dropped. None where no line writes it.
    Fact {
        fact: Node,
        by: SuppliedBy,
        meeting: Option<Box<Meeting>>,
    },
    /// A "there is": the witness the citation gives its letter, that the
    /// witness is in the letter's domain, and the parts of its body at the
    /// witness.
    Witness {
        value: Node,
        member: Box<Unfolded>,
        body: Vec<Unfolded>,
    },
}

/// Which way an item's equation, read at a citation's values, faces the
/// claim's: `P(j+1) = P(j)·h(j+1)` faces `P(j)·h(j+1) = P(j+1)` turned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Facing {
    /// A side of the one is alike the same side of the other.
    Straight,
    /// A side of the one is alike the other side of the other, and neither
    /// is alike its own.
    Turned,
}

/// A contradiction's supposition as the checker relates it to what the
/// block or part is to show.
#[derive(Clone, Debug)]
pub struct Supposition {
    pub shape: Supposed,
    /// What the supposition is set against: the block's claim, or what the
    /// part owes, with the block's `let` and `assume` lines taken off it.
    pub against: Node,
    /// How what the one denies meets the other (`Known::alike_how`).
    pub meeting: Meeting,
}

/// How a contradiction's supposition stands to what the block or part is
/// to show, the two shapes `METHODS.md` gives `contradiction`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Supposed {
    /// The supposition is the claim negated: the claim is shown by
    /// reductio.
    ClaimDenied,
    /// The claim is the supposition negated: a negation is shown directly.
    Denial,
}

/// The two lines a step written `contradicting N` closes its block or case
/// on.
#[derive(Clone, Debug)]
pub struct Contradicted {
    /// What of line N the step's claim opposes, and where it stands in the
    /// line: a sentence of it, a part of one, the sentences together, or a
    /// "for all" of it read at a block's letter.
    pub at: FirstAt,
    /// Which of the two says the other negated.
    pub negated: Negating,
    /// How what the negating one denies meets the other
    /// (`Known::alike_how`): what it denies is the first tree, and the
    /// other the second.
    pub meeting: Meeting,
}

/// The line a `cases` step splits, the first it cites that is not a
/// define, and how its cases' assumptions joined by "or" meet it
/// (`formulas::cases_splits`): `cases, from H9` of H9 "H = C or H ≠ C".
#[derive(Clone, Debug)]
pub struct CasesSplit {
    /// What of the line the cases split: its one sentence, its sentences
    /// together, or its sentence read at a block's letter.
    pub at: FirstAt,
    /// How the cases' assumptions joined by "or", the first tree, meet it
    /// (`Known::alike_through`): an equation or an order either way round,
    /// a define the step cites read out where the two differ.
    pub meeting: Meeting,
    /// How many sides of the line the cases take. Under several lines each
    /// case assumes one side of each, in the order the lines are cited,
    /// and the cases run through every combination with the first line's
    /// sides varying slowest.
    pub sides: usize,
    /// Under several lines, how a case's assumption of this line, as the
    /// step reads it (an identity element dropped, `DroppedIn::Case`), meets
    /// the side the line's "or" takes, which the first case assuming that
    /// side writes, by the assumption's line: `1 = x` of one case where the
    /// others assume `x = 1` is met turned (the assumption the first tree).
    /// Only those not spelt as the side are here.
    pub met: IndexMap<usize, Meeting>,
}

/// Of a step and the line it contradicts, the one that says the other
/// negated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Negating {
    /// The step's claim is the line negated: `a ≠ 0` against `a = 0`.
    Step,
    /// The line is the step's claim negated.
    Line,
}

/// Where a step citing a define of a name or a function has the define in
/// its equation (`CheckedTheorem::define_sides`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefineSide {
    /// The left side is the name, applied or not, and the right is its
    /// value.
    Left,
    /// The right side is the name, applied or not.
    Right,
    /// Neither side is the name at its head; it stands inside a side, as p
    /// does in ∫(0 to 1) p(t) dt, and the equation is read where it stands.
    Inside,
}

/// The two ends of a `substitute` step's rows as the checker met them
/// (`CheckedTheorem::substitute_ends`).
#[derive(Clone, Debug)]
pub struct RowEnds {
    /// Where in the line the first row cites that row stands; None where
    /// the line's sentences say it only together.
    pub first: Option<FirstAt>,
    /// How that fact of the line, the first tree, meets the first row
    /// (`Known::alike_how`); None where the two meet only as `Known::alike`
    /// reads them, or no line's fact is found.
    pub first_met: Option<Meeting>,
    /// How the last row meets the claim (`Known::alike_how`), the claim's
    /// other form read where the last row writes it (`Meeting::other_forms`).
    pub last: Meeting,
}

/// A part of an "and" no one line says (`SuppliedBy::Parts`).
#[derive(Clone, Debug)]
pub struct SuppliedPart {
    /// The part, at the citation's values.
    pub fact: Node,
    pub by: SuppliedBy,
    /// How the part, the first tree, meets the fact the line writes for it
    /// (`Known::alike_how`). None where no line writes it.
    pub meeting: Option<Meeting>,
}

/// A line a citation names that states a fact its reading is taken from.
#[derive(Clone, Debug)]
pub struct FirstAt {
    /// The line, by the reference that names it.
    pub line: String,
    /// The sentence of the line that states the fact, or a part of which
    /// does, by its place among the sentences the line writes, from 0; past
    /// them, a "for all" of the line read at a block's letter, in the order
    /// the line writes them. None where the fact is the line's sentences
    /// together.
    pub sentence: Option<usize>,
    /// Where the fact is one part of the sentence's conjunction, which part,
    /// counted from 0 left to right with every conjunction taken apart
    /// (`citing::conjuncts`).
    pub part: Option<usize>,
    /// Whether the fact is that part, a "for all", read at a block's letter:
    /// p(x) = … of "q is a polynomial and (for all x ∈ ℂ, p(x) = …)" at the
    /// block's x. The letter is the one the line is read at
    /// (`CheckedTheorem::read_at`).
    pub at_letter: bool,
    /// The fact as the page writes it, with its defines kept: what a
    /// backend that names the line's sentences its own way finds it by.
    pub written: Node,
    /// Where the line does not write the fact but implies it, the rule:
    /// the sentence or part named above says what implies it, `k ∈ {1, …,
    /// n}` of `k ≤ n`.
    pub implied: Option<Implication>,
    /// Of an implied fact, what the line writes that implies it, `q ∈ ℕ` of
    /// `q > 0`: a backend finds the part by it.
    pub implying: Option<Box<Node>>,
    /// Where the fact is the equation between two terms of a chain the
    /// sentence writes, x = w of x = y = z = w, which two: a backend proves
    /// it by joining the chain's links between them.
    pub pair: Option<ChainTerms>,
}

/// The name the record gives a requires line, by the page line it is on,
/// where a place names it (`FirstAt::line`): the page cites no requires
/// line, so it has no number or label of its own. Each backend keeps a
/// step's requires lines under this name.
pub fn requires_label(line: usize) -> String {
    format!("{REQUIRES_PREFIX}{line}")
}

/// What every requires line's name (`requires_label`) opens with.
pub const REQUIRES_PREFIX: &str = "requires@";

/// Two terms of a chain of equations, by their places among its terms from
/// 0, the first before the second (`FirstAt::pair`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainTerms {
    pub from: usize,
    pub to: usize,
}

/// A part of the body of a line's "for all", joined by "and"
/// (`Restated::UnderClaim`): s(x) ∈ ℕ₀, the first of two, of
/// "for all x ∈ ℚ, s(x) ∈ ℕ₀ and numer(x) = …".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BodyPart {
    /// Its place among the parts, from 0.
    pub part: usize,
    /// How many parts the body has.
    pub of: usize,
}

/// An application of a function a define lets on a domain, or of a map the
/// page writes, in a reason, and what says its argument is in the domain
/// (`CheckedTheorem::domains_read`).
#[derive(Clone, Debug)]
pub struct AppliedDomain {
    /// What is applied: a define's function, or a map.
    pub applies: Applies,
    /// The argument, a of q(a).
    pub arg: Node,
    pub said: DomainSaid,
    /// Each letter of the argument a binder of the reason's claim gives,
    /// with the set it runs over: j of `for all j ∈ ℕ₀, s(n + j) ≤ …`,
    /// over ℕ₀. What `said` derives takes the letter there; a backend binds
    /// it to whatever letter it gave the binder.
    pub binders: Vec<BinderLetter>,
}

/// The conclusion's applications (`CheckedTheorem::conclusion_domains`):
/// the last step's reason line, and an entry for each.
#[derive(Clone, Debug)]
pub struct ConclusionDomains {
    pub line: usize,
    pub entries: Vec<AppliedDomain>,
}

/// What an application in `domains_read` or `functions_put` applies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Applies {
    /// The function a define lets, by the define's label, D1.
    Define(String),
    /// A map the page writes, `(n ∈ ℕ ↦ s(n))`, or one a define names, read
    /// as written there.
    Map,
    /// A function a `let` or `obtain` line types, f of `let f : D → ℝ`.
    Typed,
}

impl AppliedDomain {
    /// The label of the define whose function this applies; None for a map
    /// and for a function a line types.
    pub fn define(&self) -> Option<&str> {
        match &self.applies {
            Applies::Define(label) => Some(label),
            Applies::Map | Applies::Typed => None,
        }
    }
}

/// A letter a binder gives, and the set it runs over
/// (`AppliedDomain::binders`).
#[derive(Clone, Debug)]
pub struct BinderLetter {
    pub letter: String,
    pub set: Node,
}

/// The value a step citing a define by recursion takes
/// (`CheckedTheorem::recursion_steps`): F(n + 1) by the rule for F(k + 1)
/// at n.
#[derive(Clone, Debug)]
pub struct RecursionStep {
    /// The function, F.
    pub name: String,
    /// Its arguments as the claim writes them, n + 1 of F(n + 1).
    pub args: Vec<Node>,
    /// The rule that gives the value, by its place among the define's
    /// rules in the order written (`corpus::Recursion::rules`).
    pub rule: usize,
    /// Each index the rule's head binds a letter at, and each parameter
    /// over ℕ or ℕ₀ it binds, in bracket order, at the value the claim
    /// gives it, as an application of the rule at it whose argument is in
    /// the domain: n of F(n + 1), and none at F(0), where the head binds no
    /// letter. A parameter over a whole number system asks nothing, and has
    /// none.
    pub indices: Vec<AppliedDomain>,
    /// Each call the rule makes of the functions the define gives, in the
    /// order written, and where it is below the rule's head.
    pub calls: Vec<CallBelow>,
}

/// A call a recursion's rule makes of the functions the define gives, and
/// the index at which it is below the rule's head (`RecursionStep::calls`).
///
/// Comparing the indices in bracket order, the call's are the head's up to
/// the one at `at`, where the call's is smaller at every value the head's
/// letters take; after it the call may put any term. C(n, k + 1) in the
/// rule for C(n + 1, k + 1) is below at n; A(m + 1, n) in the rule for
/// A(m + 1, n + 1) is below at n.
#[derive(Clone, Debug)]
pub struct CallBelow {
    /// The call as the rule writes it, F(k) of F(k + 2) := F(k + 1) + F(k).
    pub call: Node,
    /// The place among the arguments, from 0 in bracket order, of the index
    /// at which the call is below.
    pub at: usize,
    /// The head's argument there, k + 2.
    pub head: HeadArgument,
    /// The call's argument there as the rule writes it: k, `k + i` with i
    /// less than the head adds, or a numeral below the least value the
    /// head's argument takes.
    pub argument: Node,
}

/// What says a define's argument is in the define's domain
/// (`CheckedTheorem::domains_read`).
#[derive(Clone, Debug)]
pub enum DomainSaid {
    /// A line the step cites says it, at `at`, meeting the membership asked
    /// as `meeting` says (`Known::alike_how`), the membership the first
    /// tree and the line's fact the second: `C ⊆ A` for C ∈ 𝒫A. None where
    /// the two were not compared, a requires line's.
    Line {
        at: FirstAt,
        meeting: Option<Meeting>,
    },
    /// The `let` line introducing the argument, a letter, says it: said
    /// once, which a step rests on without citing the line.
    Introduced(FirstAt),
    /// A line the step cites, or the `let` introducing the argument, says
    /// it is in the domain with points taken out, `x ∈ V ∖ {v(0)}` over a
    /// define on V: a member of S ∖ C is a member of S.
    TakenFrom(FirstAt),
    /// The claim is said of every member of a set inside the domain, and the
    /// argument is the member: `for all j ∈ {1, …, m}` over a define on ℕ.
    /// `set` is the set the claim's binder runs over, {1, …, m}; so too a
    /// map's letter, n of `lim(n → ∞) S(n)/n = K`, which runs over the
    /// map's set.
    Member { set: Node },
    /// The argument is the index of a sum in the claim, and the range the
    /// sum runs over lies inside the domain: k of Σ(k = 1 to n) t(k) over a
    /// define on ℕ. `range` is that range, {1, …, n}.
    SumRange { range: Node },
    /// The domain is a number system, and the one membership rule puts the
    /// argument in it, as `shown` derives (`methods::membership::shown`):
    /// n of F(n) over a define on ℕ₀ where n ∈ ℕ.
    Shown { system: System, shown: Shown },
    /// The domain is a number system, and the one membership rule puts the
    /// argument in it once the defines the step's citation reads are written
    /// out of it, `read` (`methods::membership::shown`): s(D(f(n), n)) over
    /// a define of s on ℤ, read as (D(f(n), n) + 1) mod 10, where a cited
    /// line says D(f(n), n) ∈ ℤ.
    ShownReadOut {
        system: System,
        shown: Shown,
        read: Node,
        /// Each line the derivation names, with where the step supplies it
        /// as it supplies a cited item's hypothesis (`Suppliers::by`): the
        /// D(f(n), n) ∈ ℤ the derivation states is line 1's "for all" read
        /// at the step's n.
        stated: Vec<StatedSupply>,
    },
    /// Where the step supplies it as a cited item's hypothesis is supplied
    /// (`citations::Suppliers::by`): a cited "for all n ∈ ℕ, D(f(n), n) ∈
    /// ℤ" read at the step's n, of s(D(f(n), n)) over a define on ℤ.
    Supplied(SuppliedBy),
    /// The domain is a range of integers, and the argument is an integer
    /// between its ends: k − 1 in {0, …, b}, k the index of Σ(k = 0 + 1 to
    /// b + 1). `low` makes the first end at most the argument, and `high`
    /// the argument at most the last, each of what memberships imply.
    Between {
        low: Weighed<MemberBound>,
        high: Weighed<MemberBound>,
    },
    /// The argument is a function's value, and the function's type has the
    /// domain for codomain: r(y) in {1, …, n} for r : {0, …, m} → {1, …, n}.
    /// `typed` is the type and `by` where the step supplies it; `at` places
    /// the function's own argument, y, in the type's domain.
    Valued {
        typed: Node,
        by: SuppliedBy,
        at: Box<AppliedDomain>,
    },
}

/// A bound a membership implies (`DomainSaid::Between`): k ≥ 1 of k ∈ {1,
/// …, n}, a binder's or a `let`'s.
#[derive(Clone, Debug)]
pub struct MemberBound {
    pub member: Node,
    pub bound: Node,
}

/// A line a membership's derivation names, and where the step supplies it
/// (`DomainSaid::ShownReadOut`).
#[derive(Clone, Debug)]
pub struct StatedSupply {
    /// The line's fact as the derivation names it.
    pub fact: Node,
    pub by: SuppliedBy,
}

impl FirstAt {
    /// What the line itself writes: what implies the fact, or the fact.
    pub fn line_writes(&self) -> &Node {
        self.implying.as_deref().unwrap_or(&self.written)
    }

    /// The place with `out` applied to what the line writes.
    pub fn write_out(&mut self, out: &impl Fn(&Node) -> Node) {
        self.written = out(&self.written);
        self.implying = self.implying.as_deref().map(|n| Box::new(out(n)));
    }

    /// Whether the two name one place: the line, sentence and part.
    pub fn same_place(&self, other: &FirstAt) -> bool {
        self.line == other.line
            && self.sentence == other.sentence
            && self.part == other.part
            && self.at_letter == other.at_letter
    }
}

/// One part of what an obtain step claims after its memberships, and the
/// part of the "there is" it obtains from that the part is
/// (`citations::check_obtained_claims`).
#[derive(Clone, Debug)]
pub struct ObtainedPart {
    /// The claim's sentence, by its place among the step's sentences.
    pub sentence: usize,
    /// The part of that sentence, joined by "and", counted from 0
    /// (`citing::conjuncts`).
    pub part: usize,
    /// The part of the "there is"'s body it is, counted alike.
    pub owed: usize,
    /// That part as the checker read it, with each letter obtained put in
    /// for the one the "there is" binds: what a backend finds among the
    /// body's parts.
    pub owed_written: Node,
    /// The claim's part as the checker read it, the first tree of
    /// `meeting`.
    pub claimed: Node,
    /// How the two meet (`Known::alike_how`), the claim's part the first
    /// tree: its places count from that part.
    pub meeting: Meeting,
    /// Where the claim's part stands in its sentence, the side of each "and"
    /// taken to it (`citing::part_at`): a place of `meeting` in the part is
    /// `part_at` and that place in the sentence. None for a link of a
    /// chain of equations, which has no place of its own.
    pub part_at: Option<Vec<usize>>,
    /// Where the "there is"'s part stands in it (`obtained_existence`), down
    /// each "there is" to its body and the side of each "and" taken there:
    /// a place of `meeting` is `owed_at` and that place in the "there is".
    /// None for a link of a chain of equations.
    pub owed_at: Option<Vec<usize>>,
}

/// A `transitivity` step's chain (`CheckedTheorem::links`): its links in
/// the order cited, and whether the claim writes the chain the other way
/// round, `c = a` of `a = b = c`.
#[derive(Clone, Debug)]
pub struct Chain {
    pub links: Vec<ChainLink>,
    pub claim_turned: bool,
    /// Whether each link's right side is the next one's left side, and the
    /// chain's ends the claim's sides, as the page writes them; not where
    /// the checker met them only with identity elements dropped, `n·1`
    /// beside `n`.
    pub as_written: bool,
    /// Whether the chain goes down as the lines are cited, an order link of
    /// it `≥` or `>` as the chain reads it, so that a writer that builds an
    /// order low side first folds the links from the last.
    pub falls: bool,
    /// How the chain's first term meets the claim's first, and its last the
    /// claim's last (`Known::alike_how`), the claim read as `claim_turned`
    /// says.
    pub ends: ChainEnds,
}

/// How a chain's ends meet the claim's (`Chain::ends`).
#[derive(Clone, Debug, Default)]
pub struct ChainEnds {
    pub first: Meeting,
    pub last: Meeting,
}

/// One link of a `transitivity` step's chain (`CheckedTheorem::links`).
#[derive(Clone, Debug)]
pub struct ChainLink {
    /// The relation the cited line gives the chain, as the line writes it.
    pub said: Node,
    /// Where it stands: a sentence of the line or a part of one, or the
    /// equation of a define the step cites. None where the checker finds
    /// it in neither.
    pub at: Option<OrderFact>,
    /// Whether the chain reads it from its right side: `b = a` as `a = b`,
    /// `b > a` as `a < b`.
    pub turned: bool,
    /// How the chain's term before this link, the previous link's right
    /// side as the chain reads it, meets this link's left side
    /// (`Known::alike_how`): as written for the first link, and where the
    /// two are written alike. A middle term the page writes two ways, |AB|
    /// and |BA|, meets by a flip.
    pub joint: Meeting,
    /// Where the link cites a define, which way `said` faces the define's
    /// equation (`formulas::define_link_facing`): a define of a name's as
    /// the two meet, a function's as `define_met` read the define out of
    /// one side whole. None where no side meets, where the meeting read out
    /// neither side whole or both, or where the link cites no define.
    pub define_facing: Option<Facing>,
    /// Where the link cites a define, how its two sides meet with the define
    /// read out where they differ (`formulas::define_link_meeting`), the
    /// left side the first tree; None where the link cites no define.
    pub define_met: Option<Meeting>,
}

/// What an order step rests on, by sentence of its claim
/// (`CheckedTheorem::orders`): for each sentence, each of its parts joined
/// by "and", in order.
#[derive(Clone, Debug)]
pub struct OrderStep {
    pub sentences: Vec<Vec<OrderPart>>,
}

/// What one part of an order step's claim rests on (`OrderStep`).
#[derive(Clone, Debug)]
pub struct OrderPart {
    /// The facts the method adds to reach it, in order: for a plain step,
    /// the combination the checker found
    /// (`methods::inequalities::combined`), then the equation of each
    /// define the step cites, which it reads written out; for rows, or a
    /// requires line naming one manipulation, the line the first row or the
    /// manipulation starts from.
    pub uses: Vec<OrderFact>,
    /// The disequalities the combination takes both ways, below and above.
    pub split: Vec<OrderFact>,
    /// Where the part is a disequality a fact says, that fact.
    pub restates: Option<OrderRestated>,
    /// Where the part is a disequality a `weakening` row or manipulation
    /// makes of an order, which way the order runs.
    pub weakened: Option<Weakened>,
    /// How the facts it rests on and the part denied contradict, each with
    /// its multiple, the part denied taken once: the combination the checker
    /// decided a plain step by, each fact at 1 or, an equation turned, −1. A
    /// disequality taken both ways has a combination for each reading. None
    /// for a part that restates a disequality, and for rows or a
    /// manipulation, each row of which names how it is made.
    pub combination: Option<Weighed<OrderFact>>,
}

/// How an `algebra` claim is made of the lines it cites
/// (`CheckedTheorem::combinations`, `methods::algebra::Made`).
#[derive(Clone, Debug)]
pub enum AlgebraMade {
    /// An equation, the sum of cited equations.
    Sum(Combination),
    /// A disequality, a cited one rescaled.
    Rescaled(Rescaled),
    /// A relation between two pairs, by coordinate: each coordinate's
    /// equation, or the disequality at the coordinate the pairs are apart
    /// at (`CheckedTheorem::pairs_apart`).
    Pairs(Vec<(Coordinate, AlgebraMade)>),
    /// An equation between matrices or vectors, or of numbers that writes
    /// a 1 × 1 product, xᵀ·y or x·y: the sum of the cited equations each
    /// times its multiplier, in the order the step cites them. How its 1 × 1
    /// products were read is `CheckedTheorem::one_by_one`; an equation
    /// between matrices in a claim of numbers is taken into a number
    /// (`MatrixCombined::into_number`).
    Matrices(MatricesCombined),
    /// An equation between elements of a group, by `group algebra`.
    Group(GroupMade),
    /// An equation between elements of the ring 𝔽₂[G], by `ring algebra`.
    Ring(RingMade),
}

/// How a `group algebra` equation is made (`methods::group_algebra`).
#[derive(Clone, Debug)]
pub struct GroupMade {
    /// The group's letter, and its identity's.
    pub group: Symbol,
    pub identity: String,
    /// The cited equation the claim's sides are made one by; None where
    /// they are one product as they stand.
    pub used: Option<EquationUsed>,
}

/// A cited equation u = v multiplied on both sides: the claim's sides are
/// the words of `before`·u·`after` and `before`·v·`after`.
#[derive(Clone, Debug)]
pub struct EquationUsed {
    /// Where the equation stands.
    pub fact: OrderFact,
    /// Its two sides, as the step reads the line.
    pub left: Node,
    pub right: Node,
    /// Whether it is read from its right side, u being `right`.
    pub turned: bool,
    /// What multiplies it on the left and on the right; None where nothing
    /// does.
    pub before: Option<Node>,
    pub after: Option<Node>,
}

/// How a `ring algebra` equation is made (`methods::ring_algebra`): each side
/// is multiplied out, each word's elements are moved as `moves` say until
/// none can be, and words that come up twice are gone.
#[derive(Clone, Debug)]
pub struct RingMade {
    /// The group's letter, and its identity's.
    pub group: Symbol,
    pub identity: String,
    /// The cited lines that move one element past another, in the order the
    /// step cites them. Each is needed.
    pub moves: Vec<ElementMoved>,
    /// The cited equation u = v used once besides: the claim's two sides
    /// differ by `before`·(u + v)·`after`.
    pub used: Option<EquationInRing>,
}

/// A cited equation used in the ring, its multipliers written as elements of
/// the ring.
#[derive(Clone, Debug)]
pub struct EquationInRing {
    pub equation: EquationUsed,
    /// Whether the line says it of two elements of the group, x = y, of
    /// which the ring's equation is said, x and y standing in the ring.
    pub lifted: bool,
}

/// How one element moves past another, `mover`·`past` = `becomes`·`mover`,
/// all elements of the group, and the cited equation that says so
/// (`methods::ring_algebra::Move`).
#[derive(Clone, Debug)]
pub struct ElementMoved {
    /// The equation, which multiplied is that one.
    pub used: EquationUsed,
    /// An element g; or its inverse, where `becomes` is neither `past` nor
    /// its inverse.
    pub mover: Node,
    pub past: Node,
    pub becomes: Node,
}

/// How an equation between matrices, or of numbers that writes a 1 × 1
/// product, is made of the cited equations (`AlgebraMade::Matrices`). Each
/// equation and the claim are taken as the difference of their sides with
/// the denominators cleared: w = x/c as c·(w − x/c). The terms, each times
/// its multiplier, sum to the claim's difference times `cleared`.
#[derive(Clone, Debug)]
pub struct MatricesCombined {
    pub terms: Vec<MatrixCombined>,
    /// The number the claim's difference is multiplied by to clear its
    /// denominators, as a term of the page's; None where it has none to
    /// clear, and the number is 1.
    pub cleared: Option<Node>,
}

impl MatricesCombined {
    /// What `term`'s equation, as the page writes it, is multiplied by for
    /// the products to sum to the claim's difference as the page writes
    /// it: the multiplier times the factor clearing the equation, over the
    /// factor clearing the claim. Of w = x/c in c·w = x, c. A matrix
    /// multiplier M is that number times M.
    pub fn multiplier_as_written(&self, term: &MatrixCombined, g: &Grammar) -> Node {
        let scale = match (&term.cleared, &self.cleared) {
            (None, None) => return term.multiplier.clone(),
            (Some(f), None) => f.clone(),
            (None, Some(c)) => {
                page::made(g, DIVIDED, vec![Node::numeral("1"), c.clone()])
            }
            (Some(f), Some(c)) => page::made(g, DIVIDED, vec![f.clone(), c.clone()]),
        };
        if term.multiplier.sort().name() == Some("matrix") {
            return page::made_by_name(
                g,
                SCALAR_TIMES_MATRIX,
                vec![scale, term.multiplier.clone()],
            );
        }
        match term.multiplier.by_shape() == Node::numeral("1").by_shape() {
            true => scale,
            false => page::made(g, TIMES, vec![term.multiplier.clone(), scale]),
        }
    }
}

/// One equation of a combination of matrices (`AlgebraMade::Matrices`).
#[derive(Clone, Debug)]
pub struct MatrixCombined {
    /// Where the equation stands.
    pub fact: OrderFact,
    /// What it is multiplied by, as a term of the page's: a number, or a
    /// matrix built from terms the step writes.
    pub multiplier: Node,
    /// The side a matrix multiplier stands on; of a number, `Left`.
    pub side: Side,
    /// The number the equation's difference is multiplied by to clear its
    /// denominators before `multiplier` multiplies it, as a term of the
    /// page's: c of w = x/c. None where it has none to clear, and the
    /// number is 1.
    pub cleared: Option<Node>,
    /// Whether the equation is transposed before it is multiplied: x = y
    /// as xᵀ = yᵀ, times y on the right, in xᵀ·y = yᵀ·y. Of a number
    /// multiplier, false, unless `into_number` takes the equation into a
    /// number.
    pub transposed: bool,
    /// Where the claim is of numbers and the equation is between matrices,
    /// the row and the column it is taken into a number between: the
    /// equation, transposed first where `transposed` says so, multiplied by
    /// the row on its left and the column on its right, is an equation of
    /// 1 × 1 matrices, and its one entry an equation of numbers, which
    /// `multiplier`, a number, then multiplies as it would any cited
    /// equation of numbers. x = y in xᵀ·x = xᵀ·y is taken between xᵀ and
    /// nothing, as xᵀ·x = xᵀ·y. None of every other equation.
    pub into_number: Option<RowAndColumn>,
}

/// The row and the column an equation between matrices is taken into a
/// number between (`MatrixCombined::into_number`), each a product of the
/// matrices the step writes, as the record writes a product
/// (`OneByOneRead`).
#[derive(Clone, Debug)]
pub struct RowAndColumn {
    /// What multiplies the equation on its left; None where nothing does.
    pub row: Option<Node>,
    /// What multiplies the equation on its right; None where nothing does.
    pub column: Option<Node>,
}

/// How an `algebra` step read its 1 × 1 products as numbers
/// (`CheckedTheorem::one_by_one`, `methods::matrix_algebra::OneByOneMet`).
///
/// The step's sides are read with each transpose pushed down to the atoms,
/// (A·B)ᵀ as Bᵀ·Aᵀ and (Aᵀ)ᵀ as A, and the dot product x·y as xᵀ·y. A
/// product of atoms then has 1 × 1 pieces, read left to right: from each
/// atom of one row to the nearest atom from it of one column. Each piece
/// is a number, held in one of its two orientations, w and wᵀ, so the two
/// are one number. Every product here is a term the checker builds of the
/// page's notations: the atoms left to right, a transpose on an atom alone,
/// joined by `matrix-product` and, where the whole is 1 × 1, by
/// `one-by-one-product` last: xᵀ·A·y is (xᵀ·A)·y, the outer product the
/// 1 × 1 one.
#[derive(Clone, Debug, Default)]
pub struct OneByOneRead {
    /// Each 1 × 1 piece the step read as a number, as it is held: two are
    /// one number exactly where they are held alike.
    pub held: Vec<Node>,
    /// Each piece the step met the other way round from how it is held:
    /// yᵀ·x held as xᵀ·y, since a 1 × 1 matrix is its own transpose.
    pub turned: Vec<TurnedOneByOne>,
    /// Each product the step met with pieces taken out of it as numbers,
    /// where something is left or there are two pieces or more: u·uᵀ·v,
    /// the piece uᵀ·v, and u left, which the number then multiplies.
    pub taken_out: Vec<PiecesTakenOut>,
}

/// A 1 × 1 piece met the other way round from how it is held
/// (`OneByOneRead::turned`).
#[derive(Clone, Debug)]
pub struct TurnedOneByOne {
    /// The piece as met: yᵀ·x.
    pub met: Node,
    /// The piece as held, `met` transposed with the transpose pushed down
    /// to its atoms: xᵀ·y.
    pub held: Node,
}

/// A product of atoms with 1 × 1 pieces taken out of it as numbers
/// (`OneByOneRead::taken_out`).
#[derive(Clone, Debug)]
pub struct PiecesTakenOut {
    /// The product as met: (u·uᵀ)·v.
    pub word: Node,
    /// The pieces, as the product meets them, left to right: uᵀ·v. A
    /// piece met the other way round from how it is held is also in
    /// `OneByOneRead::turned`.
    pub pieces: Vec<Node>,
    /// The atoms left, the pieces taken out, in their order: u. None where
    /// nothing is left, and the product is the pieces' product, a number.
    pub rest: Option<Node>,
}

/// A disequality that is a cited one rescaled (`AlgebraMade::Rescaled`).
#[derive(Clone, Debug)]
pub struct Rescaled {
    /// Where the cited disequality stands.
    pub fact: OrderFact,
    /// The number the cited disequality's polynomial is multiplied by to be
    /// the claim's (`methods::algebra::rescales`), as a term of the page's.
    pub by: Node,
    /// The cited disequality's equation as the claim's equation times a
    /// number: what a backend writes that supposes the claim's equation and
    /// reaches the cited one's, which the cited line denies.
    pub back: Scaled,
}

/// One equation as another times a multiplier (`Rescaled::back`): the
/// reading of the one made (`methods::algebra::readings`), and the
/// multiplier as a term of the page's.
#[derive(Clone, Debug)]
pub struct Scaled {
    pub reading: usize,
    pub multiplier: Node,
}

/// How an `algebra` equation is made of the equations it cites
/// (`AlgebraMade::Sum`, `methods::algebra::Sum`): one reading
/// of the claim, with the divisors it writes divided out or not, is the sum
/// of each cited equation, read with the most divided out, times its
/// multiplier.
#[derive(Clone, Debug)]
pub struct Combination {
    /// The reading of the claim, by its place among
    /// `methods::algebra::readings` of it.
    pub reading: usize,
    /// Whether the step reads its sums as linear
    /// (`field::says_something_linear`).
    pub linear: bool,
    /// Each equation the sum takes, in the order the step cites them.
    pub terms: Vec<Combined>,
}

/// One equation of a combination (`Combination`).
#[derive(Clone, Debug)]
pub struct Combined {
    /// Where the equation stands.
    pub fact: OrderFact,
    /// What it is multiplied by, as a term of the page's: a number, or a
    /// polynomial in terms the step writes.
    pub multiplier: Node,
}

/// A disequality a fact says (`OrderPart::restates`).
#[derive(Clone, Debug)]
pub struct OrderRestated {
    pub by: OrderFact,
    /// Whether the fact says it the other way round, `b ≠ a` of `a ≠ b`.
    pub turned: bool,
}

/// The order a `weakening` makes a disequality of, read from the
/// disequality's left side (`OrderPart::weakened`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Weakened {
    /// `a < b`, for `a ≠ b`.
    Below,
    /// `a > b`, for `a ≠ b`.
    Above,
}

/// Where a fact an order step adds stands (`OrderPart`).
#[derive(Clone, Debug)]
pub enum OrderFact {
    /// A line the step cites: a sentence, a part of one, or what one
    /// implies, `k ≥ 1` of `k ∈ ℕ`.
    Line(FirstAt),
    /// A define the step cites, its equation.
    Define(String),
    /// What the kind a define the step cites says its name is implies,
    /// `n ≥ 1` of `let n = gcd(t, w), a positive integer`: the define's
    /// label, the rule, and the fact as the page writes it.
    Kind {
        define: String,
        implied: Implication,
        written: Node,
    },
    /// What the member a claim said of every member is read at implies,
    /// `i ≥ 1` of `i ∈ ℕ`: the rule, and the fact as the page writes it.
    Member { implied: Implication, written: Node },
}

/// A run of a `join` step's claim's parts that one line it cites states as
/// one fact (`CheckedTheorem::joined_wholes`): `a > 0 and b > 0` of the
/// claim `a > 0 and b > 0 and c > 0`, from a line saying it whole.
#[derive(Clone, Debug)]
pub struct JoinedWhole {
    /// The run's first part, by its place among the claim's parts, counted
    /// from 0 across its sentences (`citing::conjuncts`).
    pub first: usize,
    /// How many parts the run holds, more than one.
    pub count: usize,
    /// Where the line states the run.
    pub at: FirstAt,
    /// How the line met the run (`JoinedPart::meeting`).
    pub meeting: Option<Meeting>,
}

/// One part of a `join` step's claim and where it stands
/// (`CheckedTheorem::joined`).
#[derive(Clone, Debug)]
pub struct JoinedPart {
    pub at: FirstAt,
    /// How the line met the part as the page writes it (`Known::alike_how`),
    /// a define the step cites read out where the two differ
    /// (`Meeting::unfolded`), as `Supplied::meeting` records it for a
    /// hypothesis.
    pub meeting: Option<Meeting>,
}

/// How an `antisymmetry` step's two lines make its equation
/// (`CheckedTheorem::antisymmetric`): `below` says the claim's left side is
/// at most its right, `above` the converse, each as its line writes it.
#[derive(Clone, Debug)]
pub struct Antisymmetric {
    pub below: FirstAt,
    pub above: FirstAt,
}

/// How an `instantiate` step's instance of the line it names reaches its
/// claim (`citations::check_instance_claimed`).
#[derive(Clone, Debug)]
pub struct Instantiated {
    /// The sentence of the line, or the part of one, instantiated.
    pub at: FirstAt,
    /// The conditions of the instance, `if A then`, taken off on the way to
    /// the claim, outermost first, each with where the line the step names
    /// that meets it stands.
    pub conditions: Vec<Condition>,
    /// How what is left meets the claim (`Known::alike_how`).
    pub meeting: Meeting,
    /// The two trees `meeting` is of: what is left of the instance, the
    /// first, and the claim, the second.
    pub met_trees: MetTrees,
    /// Each value the step puts in a domain, in the order the line binds
    /// their letters, with where its membership of the domain stands
    /// (`citations::value_guards`).
    pub guards: Vec<Guard>,
    /// The letter of the line the values leave open that the step reads at
    /// its claim's own letter (`citations::open_at_claim`): k of "for all N,
    /// for all k ∈ {1, …, N}, P" at N := n, in a claim "for all k ∈ {1, …,
    /// n}". Such a step is read at a member (`CheckedTheorem::at_member`).
    pub at_claim: Option<AtClaim>,
}

/// A letter an instantiation leaves open, read at the claim's own
/// (`Instantiated::at_claim`).
#[derive(Clone, Debug)]
pub struct AtClaim {
    /// The letter of the line, as the page writes it, as a guard names it.
    pub letter: String,
    /// The letter of the claim's "for all", which the step gives it.
    pub claim: Node,
}

/// A condition of an instance an instantiation takes off: `for all s ∈ S,
/// s ≤ U(k)` of "if u is an upper bound of S then c ≤ u" at u := U(k), and
/// what supplies it.
#[derive(Clone, Debug)]
pub struct Condition {
    /// The condition at the values, as compared, defined names written out.
    pub read: Node,
    pub by: SuppliedBy,
    /// How the fact the line writes met the condition (`Supplied::meeting`).
    pub meeting: Option<Meeting>,
}

/// A value an instantiation puts in a domain: `f(a) ∈ {2, …, p − 2}` of
/// `a := f(a)` in "for all a ∈ {2, …, p − 2}", and what supplies it.
#[derive(Clone, Debug)]
pub struct Guard {
    /// The letter of the line the value is given to.
    pub letter: String,
    /// The membership as the page writes it, at the value as written.
    pub written: Node,
    /// The membership as compared, defined names written out: the first of
    /// the trees `meeting` is of.
    pub read: Node,
    pub by: SuppliedBy,
    /// How the fact the line writes met the membership
    /// (`Supplied::meeting`): `X ⊆ X` read as X ∈ 𝒫X for "for all Y ⊆ X"
    /// at Y := X. None where no line writes it.
    pub meeting: Option<Meeting>,
}

/// Where a substitution puts its equation, and what at (`Substituted`).
#[derive(Clone, Debug)]
pub enum SubstitutedInto {
    /// A fact of the line the step names, where it stands there.
    Line(FirstAt),
    /// A side of the claim `t = t′`, by its place, 0 or 1: the side the
    /// equation is put into makes the other.
    ClaimSide(usize),
    /// The row above, of a `substitute` step's rows: the row's change, as
    /// its reason proves it, put into the row before it makes the row
    /// (`CheckedTheorem::substituted_rows`).
    RowAbove,
    /// Something the line says that no sentence or part of it states, a
    /// part of a "for all" read at a block's letter or a set's members;
    /// `Substituted::start` is what it says.
    Unplaced,
}

/// How a `substitute` step or calculation row makes its claim: the
/// equation it puts in, which way round, and the places of what it is put
/// into that it is put at (`citations::substitutions`).
#[derive(Clone, Debug)]
pub struct Substituted {
    /// The equation, as the page writes it: the step's own, or the one the
    /// line it is taken from says.
    pub equation: Node,
    /// Where the equation stands in the line it is taken from; None where
    /// the step writes it from a define or from arithmetic, or the line
    /// says it as a whole.
    pub from: Option<FirstAt>,
    /// What the equation is put into (`SubstitutedInto`).
    pub into: SubstitutedInto,
    /// What it is put into, as the page writes it.
    pub start: Node,
    /// Where it is put (`matching::substitution_places`): which way round,
    /// and each place by its path of children from the top of `start`.
    pub put: SubstitutionPlaces,
    /// How what the putting makes meets the claim (`Known::alike_how`): as
    /// written; with identity elements the putting makes and the claim
    /// leaves out, `1·x` written `x`; or turned round, `b ≡ c` of the claim
    /// `c ≡ b`, or a listed set's members in another order.
    pub meeting: Meeting,
    /// Where a place writes the side put for with the parts of a notation
    /// that stands in no order in another order, |BA| for the side |AB|
    /// (`matching::places_alike`): each such flip, the side's term first
    /// (`Known::alike_how` of the side and the place). Empty where every
    /// place is written as the side is.
    pub place_flips: Vec<Flip>,
    /// Where the step writes its equation with the parts of a notation that
    /// stands in no order in another order than the line it is taken from
    /// says it, `|AC| = 4` of a line `|CA| = 4`: each such flip, the step's
    /// equation's term first (`Known::alike_how` of the equation and the
    /// line). Empty where the two are written alike, or no line gives it.
    pub equation_flips: Vec<Flip>,
    /// Of an equation a define gives, which way the step writes it beside
    /// the define's own, name or function applied on the left: straight
    /// for `q(a) = a + 1`, turned for `a + 1 = q(a)`. None of an equation
    /// from a line or from arithmetic.
    pub define_facing: Option<Facing>,
    /// Of an equation a line gives (`from`), which way the line writes it
    /// beside `equation`: turned where the step writes `b = a` of the
    /// line's `a = b`. None where no line gives it.
    pub line_facing: Option<Facing>,
}

/// One letter of a cited item the citation gives a value, with the number
/// systems the page puts the two in (`Cited::item_letters`): for
/// `mun:abs-nonneg x := C` with C real, x is taken in ℂ by the item's
/// `x ∈ ℂ`, and C is in ℝ.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ItemLetter {
    /// The item's letter, as the binding names it.
    pub letter: Symbol,
    /// The number system the item takes it in, by its own hypothesis
    /// `x ∈ S`; None where it asks it in none.
    pub item_system: Option<System>,
    /// The narrowest number system the page says its value is in once;
    /// None for a value in none, a set or a function.
    pub value_system: Option<System>,
    /// For a letter that stands for a set, the number system its value is
    /// as a set, ℕ of `X := ℕ`; None for any other value.
    pub value_set: Option<System>,
}

/// What one sentence of an exhibit's claim shows, a "there is".
#[derive(Clone, Debug)]
pub struct Exhibit {
    /// What each letter of the "there is" stands for.
    pub values: Binding,
    /// Each fact the "there is" asks of its values, in order: each letter
    /// in its domain, then each part of its body joined by "and"
    /// (`citing::conjuncts`), with where it stands, as a citation's
    /// hypotheses are placed.
    pub shown: Vec<Supplied>,
}

/// One part of what a reading of a cited item asks first, the definition's
/// side it is unfolded from (`Cited::firsts`): where it stands, found as a
/// hypothesis the citation needs is (`Cited::supplied`), the cited line,
/// the sentence of it, a requires line or the `let` line that says a
/// membership once, or `Unstated` where nothing does, a part the
/// citation's values make true.
#[derive(Clone, Debug)]
pub struct First {
    /// The part as the item writes it, at the citation's values: the tree
    /// `meeting` counts its first places in.
    pub asked: Node,
    pub by: SuppliedBy,
    /// How the line met the part at the citation's values
    /// (`Known::alike_how`), as `Supplied::meeting` records it for a
    /// hypothesis: the part's own parts in another order, the sides turned,
    /// identity elements dropped. None where no line writes it.
    pub meeting: Option<Meeting>,
    /// The two trees `meeting` is a meeting of, as `Supplied::met_trees`
    /// records them. None where `meeting` is.
    pub met_trees: Option<MetTrees>,
}

/// A hypothesis of a cited item that names a thing of a kind the page never
/// states of it, `let A be a set`, `let G be a group with …`
/// (`Library::kind_lines`; `Cited::kinds`), and where the citing proof
/// says what stands for it is one.
#[derive(Clone, Debug)]
pub struct KindSaid {
    pub at: HypothesisAt,
    /// The item's letter for the thing.
    pub letter: String,
    /// The line in scope that introduces the citation's value for the
    /// letter, by its label: a `let` of the header or of a block around the
    /// step, or an `obtain` above it. None where the value is no letter so
    /// introduced, ℝ or sup S, whose kind its own shape gives.
    pub line: Option<String>,
}

/// What supplies one hypothesis of a cited item (`Cited::supplied`).
#[derive(Clone, Debug)]
pub struct Supplied {
    /// The hypothesis as the item's group asks it, in the item's letters.
    pub want: Node,
    pub by: SuppliedBy,
    /// Where the item writes the hypothesis, by which a backend that
    /// states the item finds it among its own; None for a fact that is no
    /// item's hypothesis, a value's domain or an exhibit's.
    pub at: Option<HypothesisAt>,
    /// How the fact the line writes met the hypothesis at the citation's
    /// values (`Known::alike_how`), as `Cited::meetings` records it for a
    /// conclusion: a listed set's members in another order, the identity
    /// elements dropped, the two sides turned. None where no line writes
    /// it.
    pub meeting: Option<Meeting>,
    /// The two trees `meeting` is a meeting of: the hypothesis at the
    /// citation's values (`MetTrees::item`) and the line's fact as it was
    /// compared (`MetTrees::claim`), which its places are counted in. None
    /// where `meeting` is.
    pub met_trees: Option<MetTrees>,
    /// Where the line says a "for all" over a set the hypothesis asks of a
    /// set inside it (`SYNTAX.md`; `citing::supply::narrowed`): "for all k ∈
    /// ℕ" for "for all k ∈ {1, …, n}". None where the two are over one set.
    pub narrowed: Option<Narrowed>,
    /// Of a "there is" no line states whole, each letter it binds, outermost
    /// first, with the value the search gave it (`Cited::bound`) and where
    /// that value's membership of the letter's domain stands: `by` then
    /// says where the body stands at those values, a line that states it
    /// (`citations::witnessed_at`) or none, where the body says what goes
    /// without saying. Empty where a line states the "there is" whole, and
    /// for any other hypothesis.
    pub witnesses: Vec<WitnessIn>,
}

/// A value a "there is" hypothesis is supplied at
/// (`Supplied::witnesses`): k′ := m·(2m + 1) of "there is k′ ∈ ℤ with
/// 3·k·(k + 1) = 6·k′", with where m·(2m + 1) ∈ ℤ stands.
#[derive(Clone, Debug)]
pub struct WitnessIn {
    /// The item's letter.
    pub letter: String,
    pub value: Node,
    /// The value's membership of the letter's domain at the citation's
    /// values, in the standard order.
    pub said: Node,
    /// Where that membership stands.
    pub member: SuppliedBy,
}

/// A part a said-once walk takes from a line (`OnceReason::Stated`) and
/// where it stands (`SaidOnceFact::stated`): a(n) in ℝ of `a(n) + 1 ∈ ℝ`,
/// through the type line `a : ℕ → ℝ` and n's `let`.
#[derive(Clone, Debug)]
pub struct StatedAt {
    pub term: Node,
    pub system: System,
    /// Where the part's membership stands, found as a hypothesis's is
    /// (`Suppliers::placed`), never by the walk itself.
    pub by: SuppliedBy,
}

/// A "for all" a line says over one set and a hypothesis asks over a set
/// inside it (`Supplied::narrowed`), by the row of `rules::RANGE_WITHIN`
/// or `rules::WITHIN` that puts the one inside the other.
#[derive(Clone, Debug)]
pub struct Narrowed {
    /// The line's set, ℕ.
    pub from: Node,
    /// The set the hypothesis asks, {1, …, n}.
    pub to: Node,
}

/// How the lines a `restate` step or a requires line names give its fact
/// (`CheckedTheorem::restated`).
#[derive(Clone, Debug)]
pub enum Restated {
    /// A line states it, a "for all" read at a block's letter or what a line
    /// implies among them, `k ≥ 1: from K` of K saying `k ∈ ℕ`; with how the
    /// line met it where not as written: turned, identity elements dropped,
    /// bound letters renamed, `d = n` of `n = d·1`. The fact is the first
    /// tree of the meeting and the line the second.
    Stated {
        at: FirstAt,
        meeting: Option<Meeting>,
    },
    /// A requires line a line states under the claim's leading "for all",
    /// not alone: `g′(x) ≠ 0: from H11` of a claim "for all x ∈ D" and H11
    /// "for all x ∈ D, g′(x) ≠ 0"; with how the line met it, the fact under
    /// the claim's binders the first tree and the line the second, and the
    /// part of the line's own "for all" body the fact is, where it is one
    /// part of several.
    UnderClaim {
        at: FirstAt,
        meeting: Option<Meeting>,
        part: Option<BodyPart>,
    },
    /// A requires line saying "for all" over a set inside the one a line
    /// says it over, `for all k ∈ {1, …, n}, F(k) ∈ ℝ` from `for all k ∈ ℕ,
    /// F(k) ∈ ℝ`: where the line says it, and the two sets.
    Narrowed { at: FirstAt, narrowed: Narrowed },
    /// A requires line no one line states, given by what the lines give
    /// together (`SuppliedBy`): a function's value in its codomain from its
    /// type and its argument's membership, each on its line
    /// (`SuppliedBy::Through`), or a membership said once.
    Lines(SuppliedBy),
}

impl Restated {
    /// Where the one line that gives the fact says it; None where the lines
    /// give it together.
    pub fn at(&self) -> Option<&FirstAt> {
        match self {
            Restated::Stated { at, .. }
            | Restated::UnderClaim { at, .. }
            | Restated::Narrowed { at, .. } => Some(at),
            Restated::Lines(_) => None,
        }
    }

    /// How the line met the claim, where the record says.
    pub fn meeting(&self) -> Option<&Meeting> {
        match self {
            Restated::Stated { meeting, .. } | Restated::UnderClaim { meeting, .. } => {
                meeting.as_ref()
            }
            Restated::Narrowed { .. } | Restated::Lines(_) => None,
        }
    }

    /// `at`, to rewrite.
    pub fn at_mut(&mut self) -> Option<&mut FirstAt> {
        match self {
            Restated::Stated { at, .. }
            | Restated::UnderClaim { at, .. }
            | Restated::Narrowed { at, .. } => Some(at),
            Restated::Lines(_) => None,
        }
    }
}

/// Where the fact a hypothesis is supplied by stands.
#[derive(Clone, Debug)]
pub enum SuppliedBy {
    /// A line the citation names, a sentence of it, or a part of one.
    Line(FirstAt),
    /// A `let` line in scope the step does not name: a membership said once
    /// where the letter is let, or what that membership implies.
    SaidOnce(FirstAt),
    /// No line: a membership the page says once of a term no `let` line
    /// writes, `k + 1 ∈ ℕ₀` of a k in ℕ₀, for the reason the said-once walk
    /// gives.
    Walked(SaidOnceFact),
    /// No one line: a membership a function's type or a subset carries,
    /// `f(x) ∈ Y` of `f : X → Y` and `x ∈ X` (`citing::function_values`),
    /// `k ∈ B` of `A ⊆ B` and `k ∈ A`: where each of the two stands.
    Through {
        /// The function's type, or the subset.
        carrier: Box<SuppliedBy>,
        /// The membership of the argument, or of the smaller set.
        member: Box<SuppliedBy>,
        /// How the fact met what the carrier, a "for all", says at the
        /// member, the fact the first tree: turned, `0 ≠ 1 + u²` of `for all
        /// x ∈ ℝ, 1 + x² ≠ 0`. None of a type or a subset.
        meeting: Option<Meeting>,
    },
    /// No line: the membership a step's claim "for all t ∈ A, …" gives the
    /// step that proves it in one line (`citing::claimed_member`), by the
    /// letter as the page writes it.
    Bound { letter: String },
    /// No line: an equation whose two sides are one once the citation's
    /// values are put in, `P = 1·P` (`SYNTAX.md`, an identity element goes
    /// without saying), with how the two met (`Known::alike_how`).
    Identity(Meeting),
    /// No one line: an "and" no one line says, each part placed as a fact
    /// is, in the order the "and" joins them (`citing::conjuncts`).
    Parts(Vec<SuppliedPart>),
    /// No line: a function's type where the citation's values give the
    /// function as a rule, `t : {1, …, n + 1} → ℝ` of b ↦ 1/2^(b!), with
    /// why the rule's term is in the codomain at its letter (`Pointwise`).
    /// Metamath reads it; Lean's types carry the fact.
    Pointwise(Pointwise),
    /// No line: a function's type where the citation's values give the
    /// function as a rule into a set of square matrices, `(k ↦ t^k·F(k)) :
    /// {0, …, n} → the n × n matrices over ℂ`, the rule's term held at
    /// every point of the domain by the matrix membership rule from the
    /// lines the step names (`MatrixPointwise`).
    MatrixPointwise(MatrixPointwise),
    /// A page function's type cited on a part of the domain the page
    /// declares it on, `B : {1, …, p} → ℝ` of the page's `B : ℕ → ℝ`: the
    /// declared type, where it stands, and the domain narrowed. Metamath
    /// reads it; Lean proves the guard over the whole type.
    OnAPart {
        /// The type as the page declares it, `B : ℕ → ℝ`.
        declared: Node,
        /// Where the declared type stands.
        typed: Box<SuppliedBy>,
        /// The declared domain and the part the citation asks, by the row
        /// of `rules::RANGE_WITHIN` or `WITHIN` that puts the one inside
        /// the other.
        narrowed: Narrowed,
    },
    /// A defined function's type the citation asks on a set, or a rule's
    /// type, said of its values there by a line, `for all i ∈ {1, …,
    /// m + 1}, q(i) ∈ ℝ` of `q : {1, …, m + 1} → ℝ` (`citations::
    /// values_said`), or `for all k ∈ {1, …, n}, 1/k ∈ ℝ` of `(k ↦ 1/k) :
    /// {1, …, n} → ℝ`: the line's fact and where it stands. Metamath reads
    /// it; Lean proves the guard over the whole type.
    DefinedValues {
        /// The "for all" the line says.
        values: Node,
        /// Where it stands.
        by: Box<SuppliedBy>,
        /// The domain the citation asks, where the line's set is it only
        /// with identity elements dropped (`Meeting::identities`): {0, …,
        /// 0 + 1} for a line over {0, …, 1}, which a backend carries the
        /// line to by its identity laws. None where the line's set is
        /// written as the domain, or is a number system holding it.
        over: Option<Node>,
    },
    /// No line: a fact numerals alone decide, `0 < 1/3`, as they decide a
    /// partial operation's condition (`citing::numerals_hold`). Where the
    /// fact says two pairs differ, `apart` is the coordinate they differ at,
    /// the first of (4, 1) ≠ (5, 0), where a backend proves them apart.
    Numerals { apart: Option<Coordinate> },
    /// No one line: an "or" one of whose two sides is supplied, `0 < x or
    /// 0 < 1/3` by its second: which side, and where it stands.
    Either { side: OrSide, by: Box<SuppliedBy> },
    /// No line: a fact the citation's values make true.
    Unstated,
}

/// The side of an "or" that supplies it (`SuppliedBy::Either`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrSide {
    Left,
    Right,
}

/// A rule's term held in a set of square matrices at every point of its
/// domain (`SuppliedBy::MatrixPointwise`), by the matrix membership rule
/// (`methods::matrix_membership`): a sum, a product, a number times a
/// matrix and a power are in the set where their parts are, and a
/// function's value where a line the step names types the function there.
/// A backend holds the term as it holds a `membership` step into a set of
/// matrices, with the letter in the domain.
#[derive(Clone, Debug)]
pub struct MatrixPointwise {
    /// The rule's letter, k of k ↦ t^k·F(k).
    pub letter: String,
    /// The rule's term at the letter, t^k·F(k).
    pub term: Node,
    /// The domain the letter ranges over, {0, …, n}.
    pub domain: Node,
    /// The set of matrices the codomain names, the n × n matrices over ℂ.
    pub set: Node,
}

/// Why a rule's term lies in the codomain a function's type asks, at every
/// point of its domain (`SuppliedBy::Pointwise`): the letter put in the
/// domain's system, and its range where the domain is one, or in the
/// system a line the step names says a set that is no range lies inside
/// (`within`), by the one membership rule (`methods::membership::shown`).
#[derive(Clone, Debug)]
pub struct Pointwise {
    /// The rule's letter, b of b ↦ 1/2^(b!).
    pub letter: String,
    /// The rule's term at the letter, 1/2^(b!).
    pub term: Node,
    /// The domain the letter ranges over, {1, …, n + 1}.
    pub domain: Node,
    /// The number system the codomain names, which the term is shown in.
    pub system: System,
    /// How the term is shown there.
    pub shown: Shown,
    /// Over a domain that is neither a range nor a number system, the line
    /// putting it inside the system the letter is in, `U ⊆ ℤ`. None over a
    /// range or a number system, or where no line the step names does, and
    /// the letter is in no system.
    pub within: Option<SubsetLine>,
}

/// A line the step names saying a rule's domain lies inside a number
/// system, `U ⊆ ℤ`, or `U ∈ 𝒫ℤ` as `let U ⊆ ℤ` is read, which puts the
/// rule's letter in that system (`Pointwise::within`).
#[derive(Clone, Debug)]
pub struct SubsetLine {
    /// The system the set lies inside, ℤ.
    pub system: System,
    /// The line's fact as the step reads it.
    pub line: Node,
    /// Where the line stands.
    pub by: Box<SuppliedBy>,
}

/// Whether `step` owns a block: it opens one with a line above its steps,
/// or it has parts.
fn owns_block(step: &Step) -> bool {
    !step.openers.is_empty() || !step.parts.is_empty()
}

impl CheckedTheorem {
    /// The shape of `thm`'s proof. A step stands in the innermost block
    /// whose owner's number is a proper prefix of its own, in the part its
    /// parse gives it; a number written out of its block is
    /// `check_numbering`'s to report, and here stands in the outermost block
    /// it still fits.
    pub fn of(thm: &Theorem) -> CheckedTheorem {
        let mut out = CheckedTheorem::default();
        let mut open: Vec<usize> = Vec::new();
        for (i, step) in thm.steps.iter().enumerate() {
            while let Some(&b) = open.last() {
                let owner = &thm.steps[out.blocks[b].owner].number;
                if step.number.depth() > owner.depth()
                    && step.number.prefix(owner.depth()) == *owner
                {
                    break;
                }
                open.pop();
            }
            let place = open.last().map(|&b| Place {
                block: b,
                part: step.part,
            });
            if let Some(p) = place {
                out.blocks[p.block].children.push(i);
            }
            out.places.push(place);
            if owns_block(step) {
                out.blocks.push(Block {
                    owner: i,
                    within: place,
                    children: Vec::new(),
                    owes: Vec::new(),
                });
                open.push(out.blocks.len() - 1);
            }
        }
        for d in &thm.defines {
            let next = thm.steps.iter().position(|s| s.line > d.line);
            out.defines.push(next.and_then(|i| out.places[i]));
        }
        out
    }

    /// The index of `step` among `thm`'s steps. A requires line read as a
    /// step (`requires_as_step`) stands where its step does, and so does the
    /// reason of a chain's line or a row (`chain_reasons`).
    pub fn index_of(thm: &Theorem, step: &Step) -> Option<usize> {
        thm.steps
            .iter()
            .position(|s| s.line == step.line)
            .or_else(|| {
                thm.steps.iter().position(|s| {
                    s.requires.iter().any(|r| r.line == step.line)
                        || s.just.chain.iter().any(|(_, no)| *no == step.line)
                        || s.just.rows.iter().any(|(_, no)| *no == step.line)
                })
            })
    }

    /// Whether `define`, a define of `thm`, is one the proof opens and the
    /// statement does not write: one below the conclusion, or a function of
    /// the header's the statement says nothing of (`unstated_defines`).
    pub fn opened_in_proof(&self, thm: &Theorem, define: &DefineLine) -> bool {
        define.line > thm.conclusion_line
            || self.unstated_defines.contains(&define.label)
    }

    /// The block the step at `owner` opens, where it opens one.
    pub fn block_of(&self, owner: usize) -> Option<&Block> {
        self.blocks.iter().find(|b| b.owner == owner)
    }

    /// Every place the step at `at` stands in, innermost first: its own
    /// place, the place its block's owner stands in, and so out.
    pub fn around(&self, at: usize) -> Vec<Place> {
        let mut out = Vec::new();
        let mut here = self.places.get(at).copied().flatten();
        while let Some(p) = here {
            out.push(p);
            here = self.blocks[p.block].within;
        }
        out
    }

    /// Whether what stands at `place` is in scope at the step at `at`: what
    /// stands at the outermost level is everywhere; what stands in a block
    /// is inside that block only, and in a block with parts inside its own
    /// part only.
    pub fn encloses(&self, place: Option<Place>, at: usize) -> bool {
        let Some(p) = place else { return true };
        self.around(at)
            .iter()
            .any(|a| a.block == p.block && (p.part.is_none() || a.part == p.part))
    }

    /// Whether the define at `index` among the theorem's defines is in scope
    /// at `step`: written above it, in a place that encloses it.
    pub fn define_in_scope(&self, thm: &Theorem, index: usize, step: &Step) -> bool {
        let Some(d) = thm.defines.get(index) else {
            return false;
        };
        if d.line >= step.line {
            return false;
        }
        match Self::index_of(thm, step) {
            Some(at) => self.encloses(self.defines.get(index).copied().flatten(), at),
            None => true,
        }
    }

    /// The step at `number` written nearest above `step`.
    pub fn written(thm: &Theorem, number: &StepPlace, step: &Step) -> Option<usize> {
        thm.steps
            .iter()
            .rposition(|s| &s.number == number && s.line < step.line)
    }
}
