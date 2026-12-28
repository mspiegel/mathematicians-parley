//! What the elaborator holds while it works on one theorem.
//!
//! The elaborator is seven parts that share some fifty fields. The fields
//! are one struct, and each part is an `impl` block in a module of its own:
//! reading, scopes, provenance, tables, the matcher, the calculators, and
//! the step loop in `elaborate`. What the whole corpus shares —
//! the grammar, the database, set.mm — is borrowed; what belongs to this
//! theorem is owned, and goes when the theorem is written.

use std::borrow::Cow;
use std::cell::{OnceCell, RefCell};
use std::collections::BTreeSet;
use std::rc::Rc;

use rustc_hash::FxHashSet;

use indexmap::{IndexMap, IndexSet};

use super::calculators::Respelt;
use super::matcher::ItemHypotheses;
use super::recursion::{CallsRead, Recurrence, SymbolKey};
use super::{Facts, Lines, Written};
use crate::checker::record::{
    AlgebraMade, CheckedTheorem, HeldByLines, IdentityDropped, NotZero,
};
use crate::checker::shapes::Shapes;
use crate::checker::LibraryReading;
use crate::citing;
use crate::corpus::{proof, written_text, FileScope, Item, Record, Step, Theorem};
use crate::formula::notation_id::{LiteralId, NotationId, Spelling};
use crate::formula::symbol::Symbol;
use crate::formula::{self, Grammar, Node, Sorts};
use crate::matching::Meeting;
use crate::matching::{binding_context, Defined, FxIndexMap};
use crate::metamath::library::{render, Layered, Signature};
use crate::metamath::spell::{Binds, Builder, Proof};
use crate::metamath::syntax::term_of;
use crate::methods::pairs::Coordinate;
use crate::outcome::{Decline, Problem, Route};
use crate::rules::System;
use crate::sorts::Env;
use crate::targets::{self, Commuting, Identity};
use crate::term::{match_term, FloatLabels, Rpn, Term, VarSet};

/// Variables for a name the proof does not spell: what a `define` renames
/// its body's binders to, and what an `obtain` introduces. A name the text
/// does spell keeps its own letter, so this holds what a reader is least
/// likely to write. After them come the letters readers write most, which a
/// proof spelling them never draws, and last set.mm's primed and
/// double-primed setvars, which no reader writes: Lagrange's theorem spells
/// fifteen letters and fixes some twenty names in its blocks.
pub const SPARE_VARS: [&str; 72] = [
    "vm", "vk", "vj", "vi", "vp", "vq", "vr", "vs", "vt", "vu", "vo", "vl", "vg", "vh",
    "vf", "vw", "vv", "ve", "vd", "vc", "vb", "va", "vn", "vz", "vy", "vx", "bnjvam",
    "bnjvbm", "bnjvcm", "bnjvdm", "bnjvem", "bnjvfm", "bnjvgm", "bnjvhm", "bnjvim",
    "bnjvjm", "bnjvkm", "bnjvlm", "bnjvmm", "bnjvnm", "bnjvpm", "bnjvqm", "bnjvrm",
    "bnjvtm", "bnjvum", "bnjvwm", "bnjvxm", "bnjvym", "bnjvzm", "bnjvan", "bnjvbn",
    "bnjvcn", "bnjvdn", "bnjven", "bnjvfn", "bnjvgn", "bnjvhn", "bnjvin", "bnjvjn",
    "bnjvkn", "bnjvln", "bnjvmn", "bnjvnn", "bnjvpn", "bnjvqn", "bnjvrn", "bnjvtn",
    "bnjvun", "bnjvwn", "bnjvxn", "bnjvyn", "bnjvzn",
];

/// Every letter standing alone as a name in `text`, as `k` does in `Σ(k =
/// 0 to m)`, and not inside a word such as `calculation`.
fn lone_letters(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    (0..chars.len())
        .filter(|&i| {
            letter_at(&chars, i)
                && !(i > 0 && letter_at(&chars, i - 1))
                && !letter_at(&chars, i + 1)
        })
        .map(|i| chars[i].to_string())
        .collect()
}

/// The hypotheses and statements of every item `thm` cites, as written.
fn cited_text(thm: &Theorem, items: &IndexMap<String, Item>) -> String {
    let mut parts: Vec<&str> = Vec::new();
    for (name, _) in proof::cited_items(thm) {
        match items.get(&name) {
            Some(Item::Record(r)) => {
                parts.extend(r.hypotheses.iter().map(|h| h.text.as_str()));
                parts.extend(r.conclusions.iter().map(|stated| stated.text()));
            }
            Some(Item::Theorem(t)) => {
                parts.extend(t.hypotheses.iter().map(|h| h.text.as_str()));
                parts.push(&t.conclusion);
            }
            None => {}
        }
    }
    parts.join(" ")
}

/// Whether the character at `i` is a Latin letter.
fn letter_at(chars: &[char], i: usize) -> bool {
    chars.get(i).is_some_and(char::is_ascii_alphabetic)
}

/// A kernel term's variables and what each stands for.
pub type Binding = IndexMap<Symbol, Term>;

/// The variables a lemma's statement mentions, which a match may bind.
pub type Vars = BTreeSet<Symbol>;

/// Which part of a lemma's conclusion a citation's claim is, as the record
/// reads it: the item's sentence read the way the checker recorded
/// (`Concluded::way`), through the side its `metamath-reads` names. "A ↔
/// B" read forwards is the lemma's right side; as written, with the record
/// saying `left side`, its left.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LemmaSide {
    /// The conclusion as it stands.
    Whole,
    /// The left side of its `↔`, whose right side is given.
    Left,
    /// The right side of its `↔`, whose left side is given.
    Right,
}

/// The set a letter was let into, and the number system its members are in
/// as the checker reads the set (`citing::set_system`), worked out once
/// where the letter is let in (`Elaborator::let_into`).
#[derive(Clone, Debug)]
pub struct LetSet {
    pub set: Rpn,
    /// ℝ for [0, 1], ℕ for {1, …, n}; None for a set no number system
    /// holds the members of, a set named by a letter.
    pub system: Option<System>,
}

/// One scope frame: the scope with an assumption conjoined, the assumption,
/// and what is known there.
#[derive(Clone)]
pub struct Frame {
    pub scope: Rpn,
    pub added: Option<Rpn>,
    pub facts: Facts,
}

/// A shape a `metamath-builds` pattern reads as, so a rewrite can walk down it.
#[derive(Clone, Debug)]
pub enum Shape {
    Hole(usize),
    Const(String),
    /// A constructor, the operation it wraps where that is a constant, and
    /// its arguments.
    App(String, Option<String>, Vec<Shape>),
}

/// What a scope a step opened discharges into where the scope ends.
#[derive(Clone)]
pub enum Closer {
    /// An `obtain`'s existential, eliminated around the goal.
    Obtain(Rc<ObtainCloser>),
    /// A `define`'s equation, eliminated around the goal.
    Define(Rc<DefineCloser>),
}

pub struct ObtainCloser {
    pub line: usize,
    pub scope: Rpn,
    pub ex: Rpn,
    pub p_ex: Proof,
    pub body: Rpn,
    pub outer: Rpn,
    pub inner: Rpn,
    pub pushed: Vec<Rpn>,
    /// Each layer's variable, by its float, and the set it ranges over.
    pub layers: Vec<(String, Rpn)>,
    pub discharge: &'static str,
}

pub struct DefineCloser {
    pub scope: Rpn,
    pub said: Rpn,
    pub var: String,
    pub ex: Rpn,
    pub p_ex: Proof,
    pub line: usize,
    pub label: String,
}

/// The drops the record gives for a formula being carried to its reading
/// (`Elaborator::drops_placed`).
#[derive(Clone)]
pub struct PlacedDrops {
    /// The step whose reason reads the formula.
    pub step: Step,
    /// Each element the record says it drops.
    pub drops: Vec<IdentityDropped>,
}

/// A binder's letter moved to a letter nothing holds for a walk under the
/// binder (`Elaborator::letters_moved`).
#[derive(Clone)]
pub struct LetterMoved {
    /// The setvar the binder bound.
    pub from: Rpn,
    /// The setvar it is moved to.
    pub to: Rpn,
}

/// One `assume` line of a case or a direction.
#[derive(Clone)]
pub struct Assumed {
    /// What it assumes, read.
    pub node: Node,
    pub label: String,
    /// The page line of its `assume`, which the record keys a case's
    /// reading by (`DroppedIn::Case`).
    pub line: usize,
}

/// A block being elaborated: what it opened over and what it opened.
pub struct Block {
    pub owner: Step,
    pub outer: Rpn,
    pub outside: Facts,
    /// Index into the scope frames.
    pub frame: usize,
    pub scope: Rpn,
    pub facts: Facts,
    /// A contradiction's supposition.
    pub supposed: Option<Rpn>,
    /// An induction's name and spare.
    pub over: Option<String>,
    pub base: Option<String>,
    /// The setvar a `proof` block's `let` introduced.
    pub variable: Option<String>,
    /// The setvar the step part of an induction over the parts of a set
    /// adds, its `let a ∈ X ∖ Y`.
    pub added: Option<String>,
    /// How many block letters were in hand before it opened, which closing
    /// it gives back (`Elaborator::block_letters`).
    pub letters_at: usize,
    /// What each opener of a `proof` block laid down, as it is written, in
    /// order: the scope its steps are proved under.
    pub opened: Vec<Rpn>,
    /// The names in hand before it opened, and which variable each binder
    /// had; and which each had while it was open.
    pub named: IndexMap<String, Rpn>,
    pub bound: IndexMap<String, String>,
    pub inner: IndexMap<String, String>,
    /// The lines in hand before it opened, which closing it gives back: a
    /// label its openers or steps give again, `J` in a block inside a block
    /// labelling a line `J`, is the outer line again once it closes, as the
    /// checker reads a label in scope.
    pub lines: Lines,
    /// Cases: part number -> what it assumes, one for each line its cases
    /// split, in the order the page writes them.
    pub assumed: IndexMap<usize, Vec<Assumed>>,
    pub entered: Option<usize>,
    pub case_opened_at: Option<usize>,
    pub opened_at: usize,
    pub claim: Rpn,
    pub proof: Option<Proof>,
    /// Part number -> the last fact in it.
    pub parts: IndexMap<usize, PartEnd>,
    /// For the block a part's `by` line opens (`Step::by_lines`): the step
    /// whose part it is and the part. Its `owner` then stands in for that
    /// step, with the `by` method and the openers after the line.
    pub by_part: Option<ByPart>,
    /// For a `proof` block, how its last step meets what the block owes,
    /// one meeting for each part of its "and", as the checker recorded it
    /// (`CheckedTheorem::ends_met`); empty until the block closes.
    pub last_meetings: Vec<Meeting>,
    /// For a `proof` block, the line of its last step's justification,
    /// under which the checker records what that step drops where it ends
    /// the block (`DroppedIn::Ended`); None until the block closes.
    pub last_line: Option<usize>,
    /// The frames the block opened, given back when it closes and kept
    /// here: its last line is carried to what it owes inside them, where a
    /// lemma it asks is proved at the frame its letters stand in.
    pub frames_inside: Vec<Frame>,
    /// The names the block let, given back when it closes and kept here:
    /// what an identity element dropped where its last line meets what it
    /// owes leaves is spelt with them, x of x·1 under the x it lets.
    pub names_inside: IndexMap<String, Rpn>,
}

/// The part of a block whose `by` line opened a block of its own.
#[derive(Clone, Copy)]
pub struct ByPart {
    /// The step owning the part's block, by its index in the theorem.
    pub owner: usize,
    /// The part; None for a block with no parts.
    pub part: Option<usize>,
}

/// A letter a block's `let x ∈ X` introduces: the letter as a kernel term,
/// the set, the `let` line that lets it, by its reference, and its
/// membership with the proof laid down for it and the scope that proof is
/// under.
#[derive(Clone)]
pub struct BlockLetter {
    pub letter: Rpn,
    pub set: Rpn,
    pub opened_by: String,
    pub member: Rpn,
    pub proof: Proof,
    pub at: Rpn,
}

/// What a part of a block ends on.
#[derive(Clone)]
pub struct PartEnd {
    pub claim: Rpn,
    pub proof: Proof,
    /// The scope the claim is proved under.
    pub scope: Rpn,
    /// What is known there, which is what carrying the claim to the instance
    /// the block wants may rest on (`Elaborator::end_met`).
    pub facts: Facts,
    /// The line of the justification of the step that ends the part, by
    /// which the checker records how it meets what it owes
    /// (`CheckedTheorem::ends_met`); None for a part that ends on what it
    /// assumes.
    pub ended_by: Option<usize>,
    /// Where the part ends on a block its `by` line opened, how that block's
    /// last step meets what the part owes (`Block::last_meetings`): the
    /// block hands up what its last line says, over the bound letters the
    /// build chose inside it, and the part's end carries it to the instance
    /// (`Elaborator::end_met`). None for any other part.
    pub by_block: Option<Vec<Meeting>>,
    /// The page's names where the claim was proved, the part's own letters
    /// among them: what a drop the record places at the end leaves is
    /// spelt by them, m + 1 of (m + 1) + 0 under the step's `let m`.
    pub names: IndexMap<String, Rpn>,
}

/// A claim and its denial, which a block or a case closes on (`pm2.21dd`):
/// the step's line and the line it contradicts, as the checker recorded
/// which denies the other (`CheckedTheorem::contradicted`), the one that
/// asserts carried to what the other denies; or a step shown impossible
/// and its denial (`denial_of`).
#[derive(Clone)]
pub struct Contradicted {
    /// What the denial denies, as it denies it.
    pub holds: ProvedClaim,
    /// `¬ holds`.
    pub denial: ProvedClaim,
}

/// The divisors a reason's denominator is asked of, as the checker
/// recorded each not zero (`CheckedTheorem::cleared`), and the lines the
/// page writes in scope, where the line a `NonzeroBy::Stated` entry names
/// may stand when it is no fact a membership is answered from.
#[derive(Clone)]
pub struct Divided {
    pub recorded: Vec<NotZero>,
    pub written: Option<super::Facts>,
}

/// A claim and its proof under the scope it was proved in.
#[derive(Clone)]
pub struct ProvedClaim {
    pub claim: Rpn,
    pub proof: Proof,
}

/// A requires line's proof, and the scope it was proved under.
#[derive(Clone)]
pub struct RequiresMade {
    pub scope: Rpn,
    pub claim: Rpn,
    pub proof: Proof,
}

pub struct Elaborator<'a> {
    pub thm: &'a Theorem,
    /// The theorem as the checker reads it (`checker::CheckedTheorem`): the
    /// block each step stands in, where each define is in scope, the sorts,
    /// and the functions typed at each step.
    pub checked: CheckedTheorem,
    /// The step being elaborated, by its index in the theorem's steps; None
    /// before the first.
    pub step_now: Option<usize>,
    pub g: &'a Grammar,
    pub items: &'a IndexMap<String, Item<'a>>,
    pub records: &'a [Record],
    pub scopes: &'a [FileScope],
    /// The sort of each name, as the grammar reads it now.
    pub sorts_now: Sorts,
    pub b: Builder,
    /// Notation record -> the `metamath-builds` entry of each of its patterns.
    pub terms: FxIndexMap<NotationId, Vec<Option<String>>>,
    /// Letters the notations' own targets bind and the proof writes.
    pub taken: IndexSet<String>,
    pub spare: Vec<String>,
    pub commutes: Vec<Commuting>,
    /// The notations' pairs of holes in no order, `commutes any order of
    /// holes 1 and 2`, which the standard form puts in order.
    pub pairs_in_any_order: Vec<targets::PairInAnyOrder>,
    /// The identity elements the notation records declare, which a literal
    /// instance is written without (`Row::Identity`).
    pub identities: Vec<Identity>,
    /// For each method, the words whose records name it in their `decided`
    /// field, each the kernel form of what its `then` line defines, read
    /// when a method first asks (`decided_by`).
    pub decided: IndexMap<String, Vec<Term>>,
    /// Corpus theorems this proof leans on.
    pub cited: Vec<String>,
    /// What the last step of the contradiction block being elaborated
    /// contradicts, which the block closes on with that step's own line.
    pub contradicted: Option<Contradicted>,
    /// Whether the step being elaborated sits directly inside a
    /// contradiction.
    pub in_contradiction: bool,
    pub shapes: IndexMap<String, Shape>,
    /// Where the elaborator has got to, for whatever it reads there.
    pub at: usize,
    /// Readable name -> kernel term.
    pub names: IndexMap<String, Rpn>,
    /// Readable name -> the set it was let into, with its number system.
    pub sets: IndexMap<String, LetSet>,
    /// The letters the `let x ∈ X` lines opening the blocks around the
    /// step introduce, outermost first (`know_at_letters`).
    pub block_letters: Vec<BlockLetter>,
    /// A line as a block reads it, by its term there -> what its "for all"
    /// parts say at the block's letter, in the order the checker counts them
    /// as sentences after the line's own (`know_in_scope_at_letters`).
    pub at_letters_of: IndexMap<Rpn, Vec<Rpn>>,
    /// Readable name -> its membership as each line introducing it says it:
    /// the claim, its proof, and the scope that proof is under, carried to
    /// any scope inside that one (`introduced_membership`). Two cases may
    /// each obtain a δ, so a name may be introduced more than once.
    pub introduced: IndexMap<String, Vec<(Rpn, Proof, Rpn)>>,
    /// Setvars the conclusion quantifies over, and those a step said of
    /// every member was proved over: none is a letter nothing holds.
    pub reserved: IndexSet<String>,
    /// Map -> its rule spelt apart (`rule_apart`).
    pub rules_read: IndexMap<Rpn, Term>,
    /// `requires` terms being discharged now.
    pub supplying: IndexSet<Rpn>,
    /// Each requires line's proofs, by its name (`requirement`), one for
    /// each scope it was proved under, which `tied` puts into its step's
    /// proof where the step did not use it.
    pub requires_made: IndexMap<String, Vec<RequiresMade>>,
    /// Terms whose membership is being read from an equation now, so that
    /// `x = y` and `y = x` do not send `part` from one to the other.
    pub equating: IndexSet<Rpn>,
    /// The claim `tidied` is reaching now by dropping identity elements.
    /// What the identity law asks inside is not reached that way: a ∈ ℂ
    /// from a + 0 ∈ ℂ asks the law for a ∈ ℂ, and reaching that from
    /// a + 0 ∈ ℂ again never ends.
    pub tidying: IndexSet<Rpn>,
    /// The record's pairs the step being decided is written with
    /// (`calculators::Respelt`), while it is: a matrix letter is held at its
    /// sizes written so.
    pub(in crate::metamath) respelling: Option<Respelt>,
    /// Terms the one membership rule is putting in a system now
    /// (`member_by_rule`), so that carrying a line the derivation takes a
    /// part from does not ask the rule of the same term again inside it.
    pub ruling: IndexSet<Rpn>,
    /// (from system, to system) -> one lemma.
    pub bridges: Option<IndexMap<(String, String), String>>,
    /// Term, bound letters and the defined names it may read -> its standard
    /// form.
    pub standards: IndexMap<(Rpn, Vars, String), Term>,
    /// Claim -> the key a fact of it is stored and found by
    /// (`Elaborator::fact_key`), which depends on the claim alone.
    pub fact_keys: IndexMap<Rpn, Rpn>,
    /// Reverse Polish -> the tree it builds (`to_term`), which depends on the
    /// tokens and the labels' signatures alone, and a label's signature does
    /// not change once declared. Reading the same tokens again was a sixth of
    /// a run that elaborates every theorem.
    trees: RefCell<FxIndexMap<Rpn, Term>>,
    /// Whether the facts are being read in standard form, so that the
    /// comparisons the reading makes are offered the facts as they stand.
    pub reading_facts: bool,
    /// While a step said of every member is proved at one, that member's
    /// membership: what the claim's "for all k ∈ X" gives the step, as a
    /// cited line would.
    pub member: Option<Rpn>,
    /// While `algebra` proves a step, the one letter nothing holds that
    /// every finite sum it reads is written over, so that sums over
    /// different letters are one atom; None outside it, where a sum is one.
    pub sum_letter: Option<String>,
    /// (scope, sum) -> ( scope -> sum e. CC ), for each sum a linear reading
    /// wrote, proved from its terms when it was written.
    pub sums_in_cc: IndexMap<(Rpn, Rpn), Proof>,
    /// The rules of the standard form set.mm has, plain and conditional,
    /// read once.
    pub rewrite_rules: Option<[Rc<[super::matcher::Rewrite]>; 2]>,
    /// Each library label's statement as a term, read from its text the
    /// first time it is asked (`statement`). A label the theorem adds is
    /// read each time, since what it says is the theorem's to change.
    pub statements_read: RefCell<FxIndexMap<String, Term>>,
    /// Letters `same` reads as blanks.
    pub binding: Vars,
    /// How many families' values are being read: a sum's terms, or what an
    /// item asks of every member. There a function's type gives its values
    /// as the sort it is (`function_value`).
    pub in_family: usize,
    /// The sums the step being elaborated writes that the page says are
    /// numbers once, as kernel terms (`CheckedTheorem::said_sums`).
    pub said_sums: BTreeSet<Rpn>,
    /// Where messages are being tested, each sentence said back as another
    /// term (`Options::say_back`).
    pub said_back: Option<Vec<String>>,
    /// What the proof being built may rest on.
    pub resting: Option<BTreeSet<String>>,
    /// The defines, by label, whose names the proof being built keeps
    /// standing rather than reading as what they name: those a `membership`
    /// step cites that say their kind of number, whose kind gives the
    /// value's membership (`SYNTAX.md`).
    pub kept_named: BTreeSet<String>,
    /// While a record's lemma is applied for a step citing it, each
    /// hypothesis of the record, in set.mm at the citation's values, with the
    /// proof of the fact the checker recorded as supplying it
    /// (`recorded_hypotheses`): what an antecedent that is one of them is
    /// discharged by.
    pub hypotheses_given: Option<super::Facts>,
    /// The same hypotheses, each by its place among the item's
    /// (`RecordedHypotheses::items`), with the item's record: what the
    /// lemma's hypotheses are proved from, as `metamath-hypotheses` pairs
    /// them (`asked_from_items`).
    pub item_facts: Option<ItemHypotheses>,
    /// For the next lemma a record's citation applies, the part of its
    /// conclusion the claim is, as the record reads it (`LemmaSide`): taken
    /// by that application alone, and by none it makes inside itself.
    pub lemma_side: Option<LemmaSide>,
    /// While a reason is built (`by_method`), each part it divides by with
    /// why the checker found it not zero (`CheckedTheorem::cleared`),
    /// none where the record names none; None outside one.
    pub reason_divided: Option<Vec<NotZero>>,
    /// While a reason is built (`by_method`), the parts of its terms its
    /// lines put in a number system, with how, as the checker found them
    /// (`CheckedTheorem::held_by_lines`); None outside one.
    pub reason_held: Option<Vec<HeldByLines>>,
    /// While a reason is built (`by_method`), the defined names the checker
    /// read it with written out (`CheckedTheorem::defines_read`); None
    /// outside one.
    pub reason_defines: Option<Vec<String>>,
    /// While a reason is built (`by_method`), how the checker found its
    /// `algebra` claim made of the lines it cites
    /// (`CheckedTheorem::combinations`); None outside one, or of a reason
    /// that is no `algebra`.
    pub reason_made: Option<AlgebraMade>,
    /// While a reason is built, the coordinate the checker found its claim
    /// that two pairs differ apart at (`CheckedTheorem::pairs_apart`); None
    /// outside one, or of a claim that says no two pairs differ.
    pub reason_apart: Option<Coordinate>,
    /// While a reason is built, the line it is on, by which the checker
    /// keys what it recorded of the reason; None outside one.
    pub reason_line: Option<usize>,
    /// While a formula is carried across the drops the record gives for
    /// it (`Elaborator::read_across`), those drops and the step they are
    /// of, which the identity laws take before the reason's; None
    /// otherwise.
    pub drops_placed: Option<PlacedDrops>,
    /// Each binder letter a walk under a binder has moved to a letter
    /// nothing holds (`over_spare_letter`), outermost first, while the walk
    /// is under it.
    pub letters_moved: Vec<LetterMoved>,
    /// `reason_divided` while a calculator or the normaliser asks a
    /// denominator's `≠ 0` (`not_zero_named`, `Oracle::nonzero`), which
    /// `divisor_apart` proves it by; None otherwise, where a membership
    /// asked on the way is no divisor of the reason's.
    pub divided: Option<Divided>,
    /// How many searches for a divisor's `≠ 0` enclose this point. That a
    /// divisor is not zero is the page's to say, so no membership said once
    /// is offered on the way to it (`introduced_membership`, `not_zero`).
    pub beyond_once: u32,
    /// Labels of sort lines and `define` lines.
    pub sorts: BTreeSet<String>,
    /// Labels of every `let` line, the statement's and each block's: what
    /// says a function's type and a set's parts once (`said_by_lets`).
    pub let_lines: BTreeSet<String>,
    /// Side conditions the step being proved wrote, with the scope each was
    /// proved under.
    pub written: Written,
    pub rewriting: IndexSet<Rpn>,
    pub numbering: IndexSet<Rpn>,
    /// (membership, scope) -> what it came to.
    pub numbers: IndexMap<(Rpn, Rpn), Route<Proof>>,
    /// Binder name -> the setvar it stands for, and back.
    pub bound_as: IndexMap<String, String>,
    pub written_as: IndexMap<String, String>,
    /// The variable a quantifier over groups binds -> the letter the page
    /// gives that group's identity.
    pub identity_as: IndexMap<String, String>,
    /// How far down the `define` lines we have read.
    pub unread: usize,
    /// A defined name's setvar -> the term it names.
    pub definitions: IndexMap<String, Rpn>,
    /// A defined name's setvar -> the label of the define that names it, which
    /// a step cites to read the name as what it names.
    pub defined_by: IndexMap<String, String>,
    /// Name -> tree, while a statement is read.
    pub from_outside: IndexMap<String, Defined>,
    /// A define by recursion: its label -> each name's map; its function,
    /// frecs(T, D, G) -> how it is built; and while its rules are read,
    /// what a call of its names is (`recursion`).
    pub recursion_maps: IndexMap<String, IndexMap<String, Rpn>>,
    pub recursions: IndexMap<Rpn, Recurrence>,
    pub recurring: Option<CallsRead>,
    /// A symbol given by recursion with a term in its slot -> its function
    /// (`symbol_function`).
    pub symbol_functions: IndexMap<SymbolKey, Rpn>,
    /// The letters symbols' functions bind, in the order first drawn, which
    /// the next one binds again (`function_letter`).
    pub symbol_letters: Vec<String>,
    pub file_given: bool,
    pub last: Option<String>,
    /// The scope frames, innermost last.
    pub frames: Vec<Frame>,
    pub lines: Lines,
    /// Notation record -> the literals of its patterns, in the order the
    /// `pattern` and `metamath-builds` fields both use, each as a spelling of the
    /// record's own notation.
    pub literals: FxIndexMap<NotationId, Vec<Spelling>>,
    /// Notation -> which holes each binder introduces a name in, at any
    /// count of children (`Elaborator::bound_holes`).
    pub binders: FxIndexMap<NotationId, formula::Binds>,
    /// The statement a cited theorem's file proves, where it is known.
    pub statements: &'a dyn Fn(&str) -> Option<String>,
    /// Whether the search is offered every fact in scope (`Options`).
    pub whole_scope: bool,
    /// Whether the route proving a defined function's type is off
    /// (`Options::map_types_off`).
    pub map_types_off: bool,
    /// What each record asks a citation and concludes, read as the checker
    /// reads it (`citing`), the first time a citation asks.
    pub item_library: OnceCell<Rc<citing::Library<'a>>>,
    /// Every item a citation may name, as the checker read it.
    pub library_read: &'a LibraryReading,
    /// The shapes of the letters of the item whose statement is being read
    /// (`Elaborator::in_its_names`); None while the theorem's own lines are.
    pub cited_shapes: Option<&'a Shapes>,
    /// Every reading the grammar has, in the order a term is read back to
    /// the page by (`reading_table`), made the first time one is.
    pub(super) readings: OnceCell<Vec<super::spoken::Ranked>>,
    /// What each phrase a define gives means, by its notation, made the first
    /// time a phrase is read (`Elaborator::phrase_written_out`).
    pub(super) phrases: OnceCell<Rc<FxIndexMap<NotationId, PhraseMeaning>>>,
    /// The kernel variables the meanings of the phrases the theorem meets
    /// bind, made the first time a page letter is given a setvar
    /// (`Elaborator::phrase_bound`).
    pub(super) phrase_bound: OnceCell<BTreeSet<String>>,
    /// Each map a phrase the page writes means, f′ of f, its bound letters
    /// canonical (`bound_canonical`): a phrase applied to
    /// a value, f′(c), is a term the page writes as it stands, and is not
    /// read as its rule at the value (`applies_page_map`).
    pub(super) phrase_maps: FxHashSet<Rpn>,
}

/// What a phrase a define gives says: its slots' letters, in the order the
/// phrase writes them, and its meaning, written in them.
#[derive(Clone, Debug)]
pub struct PhraseMeaning {
    pub slots: Vec<Symbol>,
    /// The meaning, each letter it binds already the kernel variable it is
    /// in every theorem (`Elaborator::phrase_meanings`).
    pub meaning: Node,
    /// Whether it is said of a group, whose identity the meaning may write
    /// by a letter that is no slot.
    pub of_a_group: bool,
    /// Those variables, and those of every phrase the meaning writes, at
    /// any depth (`Elaborator::phrase_letters`).
    pub own: BTreeSet<String>,
}

impl<'a> Elaborator<'a> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        thm: &'a Theorem,
        checked: CheckedTheorem,
        g: &'a Grammar,
        items: &'a IndexMap<String, Item<'a>>,
        sigs: Layered,
        records: &'a [Record],
        library_read: &'a LibraryReading,
        scopes: &'a [FileScope],
        statements: &'a dyn Fn(&str) -> Option<String>,
    ) -> Elaborator<'a> {
        let sorts_now = checked.sorts.clone();
        let b = Builder::new(sigs);
        let terms: FxIndexMap<NotationId, Vec<Option<String>>> =
            targets::terms(records)
                .into_iter()
                .map(|(name, entries)| (NotationId::of(&name), entries))
                .collect();
        let mut taken: IndexSet<String> = IndexSet::new();
        for entries in terms.values() {
            for e in entries.iter().flatten() {
                for t in e.split_whitespace() {
                    taken.insert(t.to_string());
                }
            }
        }
        // Every single letter the page shows anywhere, in a formula, a label
        // or a word, keeps its kernel variable: a spare one never looks like
        // a letter on the page. This reads no formula; it is wider than the
        // names the formulas write (`sorts::names_written`), and narrowing it
        // to those would rename the spare variables of elaborated proofs.
        // A sentence of an item the theorem cites is read in the item's own
        // letters and said at the step, so its letters are the page's too:
        // `for all s ∈ S` of well-ordering, with S held as a spare s, would
        // have its s bind the S put in it.
        let text = written_text(thm) + " " + &cited_text(thm, items);
        for letter in lone_letters(&text) {
            if let Some(label) = b.flabel.get(&letter) {
                taken.insert(label.to_string());
            }
        }
        // A letter a notation writes alone, i and e, is that notation on the
        // page, so a spare variable spelt so reads back as the constant: a
        // sum moved to the index i has the term 1/i², which no page tree
        // writes over a letter.
        for n in &g.notations {
            if n.pattern.chars().count() == 1 {
                if let Some(label) = b.flabel.get(&n.pattern) {
                    taken.insert(label.to_string());
                }
            }
        }
        let spare = SPARE_VARS
            .iter()
            .filter(|v| !taken.contains(**v))
            .map(|v| v.to_string())
            .collect();
        let mut literals: FxIndexMap<NotationId, Vec<Spelling>> = FxIndexMap::default();
        for n in &g.notations {
            literals.entry(n.record_id).or_default().push(Spelling::new(
                n.record_id,
                LiteralId::of(n.record_id, &n.literal),
            ));
        }
        let binders = binding_context(&g.notations).0;
        Elaborator {
            thm,
            checked,
            step_now: None,
            g,
            items,
            records,
            scopes,
            sorts_now,
            b,
            taken,
            spare,
            commutes: targets::commuting(records),
            pairs_in_any_order: targets::pairs_in_any_order(records),
            identities: targets::identities(records),
            decided: IndexMap::new(),
            cited: Vec::new(),
            contradicted: None,
            in_contradiction: false,
            shapes: IndexMap::new(),
            at: thm.line,
            names: IndexMap::new(),
            sets: IndexMap::new(),
            block_letters: Vec::new(),
            at_letters_of: IndexMap::new(),
            introduced: IndexMap::new(),
            reserved: IndexSet::new(),
            rules_read: IndexMap::new(),
            supplying: IndexSet::new(),
            requires_made: IndexMap::new(),
            equating: IndexSet::new(),
            tidying: IndexSet::new(),
            respelling: None,
            ruling: IndexSet::new(),
            bridges: None,
            standards: IndexMap::new(),
            fact_keys: IndexMap::new(),
            trees: RefCell::new(FxIndexMap::default()),
            reading_facts: false,
            member: None,
            sum_letter: None,
            sums_in_cc: IndexMap::new(),
            rewrite_rules: None,
            statements_read: RefCell::new(FxIndexMap::default()),
            binding: Vars::new(),
            in_family: 0,
            said_sums: BTreeSet::new(),
            said_back: None,
            resting: None,
            kept_named: BTreeSet::new(),
            hypotheses_given: None,
            item_facts: None,
            lemma_side: None,
            reason_divided: None,
            reason_held: None,
            reason_defines: None,
            reason_made: None,
            reason_apart: None,
            reason_line: None,
            drops_placed: None,
            letters_moved: Vec::new(),
            divided: None,
            beyond_once: 0,
            sorts: BTreeSet::new(),
            let_lines: BTreeSet::new(),
            written: Written::new(),
            rewriting: IndexSet::new(),
            numbering: IndexSet::new(),
            numbers: IndexMap::new(),
            bound_as: IndexMap::new(),
            written_as: IndexMap::new(),
            identity_as: IndexMap::new(),
            unread: 0,
            definitions: IndexMap::new(),
            defined_by: IndexMap::new(),
            from_outside: IndexMap::new(),
            recursion_maps: IndexMap::new(),
            recursions: IndexMap::new(),
            symbol_functions: IndexMap::new(),
            symbol_letters: Vec::new(),
            recurring: None,
            file_given: false,
            last: None,
            frames: Vec::new(),
            lines: Lines::new(),
            literals,
            binders,
            terms,
            statements,
            whole_scope: false,
            map_types_off: false,
            item_library: OnceCell::new(),
            library_read,
            cited_shapes: None,
            readings: OnceCell::new(),
            phrases: OnceCell::new(),
            phrase_bound: OnceCell::new(),
            phrase_maps: FxHashSet::default(),
        }
    }

    /// The children of `node` holding the letters its notation binds, none
    /// where it binds nothing: holes 1 and 3 of a map of two, and 1, 3 and
    /// 5 of a map of three.
    pub fn bound_holes(&self, node: &Node) -> Vec<usize> {
        self.binders
            .get(&node.notation())
            .map(|b| b.held_of(node))
            .unwrap_or_default()
    }

    /// What each record asks a citation and concludes, read once. Only
    /// records: a theorem of the corpus is cited by what its own file proves.
    pub fn item_library(&self) -> Rc<citing::Library<'a>> {
        let library = self.item_library.get_or_init(|| {
            let env = Env {
                g: self.g,
                scopes: self.scopes,
            };
            // The corpus theorems this theorem cites, which a citation
            // matches as it matches a record: each with the sorts the
            // checker read its statement with (`cited_statement`).
            let mut proved = IndexMap::new();
            for (name, _) in proof::cited_items(self.thm) {
                if let (Some(Item::Theorem(t)), Some(cited)) =
                    (self.items.get(&name), self.library_read.cited.get(&name))
                {
                    proved.entry(name).or_insert_with(|| citing::Proved {
                        thm: t,
                        sorts: Cow::Borrowed(&cited.sorts),
                    });
                }
            }
            Rc::new(citing::Library::read_by_checker(
                self.records,
                Cow::Borrowed(&self.library_read.record_sorts),
                proved,
                env,
                &self.library_read.groups,
            ))
        });
        library.clone()
    }

    /// Something a person has to fix, and where in the proof it is: every
    /// defect raised here is a place in the text this elaborator is reading,
    /// in the file the theorem was read from.
    pub fn defect(&self, line: usize, message: impl Into<String>) -> Problem {
        Problem::new(&self.thm.path, line, message)
    }

    /// A page shape the build stops at that the checker refuses
    /// (`Problem::internal`): a guard the guard audit found the checker
    /// holds, which a page the checker accepts never reaches.
    pub fn unreached(&self, line: usize, message: impl Into<String>) -> Problem {
        Problem::internal(&self.thm.path, line, message)
    }

    /// This route does not apply, and why, in the terms as they stand. The
    /// words are put together only if something reads them.
    pub fn no<T>(
        &self,
        shape: impl Into<Cow<'static, str>>,
        terms: &[&Rpn],
    ) -> Route<T> {
        Route::Declined(Decline::shaped(
            shape,
            terms.iter().map(|t| t.to_string()).collect(),
        ))
    }

    /// A decline's reason, with its terms written as a Metamath file writes
    /// them. A decline holds its terms as text, as every route's does.
    pub fn say(&self, decline: &Decline) -> String {
        decline.render(|t| self.render(&Rpn::read(t)))
    }

    /// A term as a message names it: in the page's notation, or the way a
    /// Metamath file writes it where some part has no page reading
    /// (`spoken`). A defect met reading the term is said beside it, since
    /// a message has no way to pass it up.
    pub fn render(&self, rpn: &Rpn) -> String {
        match self.spoken(rpn) {
            Ok(Some(said)) => said,
            Ok(None) => self.kernel_text(rpn),
            Err(defect) => format!(
                "{} (reading it back: {})",
                self.kernel_text(rpn),
                defect.message
            ),
        }
    }

    /// A term the way a Metamath file writes it, for the file itself.
    pub fn kernel_text(&self, rpn: &Rpn) -> String {
        render(&rpn.to_string(), &self.b.sigs)
    }

    pub fn flabel(&self) -> &FloatLabels {
        &self.b.flabel
    }

    /// The label of a variable's float, or the name itself where it has none.
    pub fn float_of(&self, var: &str) -> String {
        self.b
            .flabel
            .get(var)
            .map_or_else(|| var.to_string(), |f| f.to_string())
    }

    /// A term the proof holds, read back as a tree.
    pub fn to_term(&self, rpn: &Rpn) -> Term {
        if let Some(found) = self.trees.borrow().get(rpn) {
            return found.clone();
        }
        let made = term_of(rpn, &self.b.sigs);
        self.trees.borrow_mut().insert(rpn.clone(), made.clone());
        made
    }

    /// A term as a proof spells it.
    pub fn rpn(&self, term: &Term) -> Rpn {
        term.rpn(&self.b.flabel)
    }

    pub fn sig(&self, label: &str) -> &Signature {
        self.b
            .sigs
            .get(label)
            .unwrap_or_else(|| panic!("no label {label} in the library"))
    }

    /// The typecode of what a label builds.
    pub fn typecode(&self, label: &str) -> &str {
        &self.sig(label).statement[0]
    }

    /// Whether a label is a set variable's float.
    pub fn is_setvar(&self, label: &str) -> bool {
        self.b
            .sigs
            .get(label)
            .is_some_and(|s| s.statement[0] == "setvar")
    }

    /// What a labelled statement claims, as a term.
    pub fn statement(&self, label: &str) -> Term {
        if let Some(read) = self.statements_read.borrow().get(label) {
            return read.clone();
        }
        let sig = self.sig(label);
        let read = self
            .b
            .syntax()
            .statement(sig)
            .unwrap_or_else(|p| panic!("{label} does not parse: {p}"));
        if self.b.sigs.is_library(label) {
            self.statements_read
                .borrow_mut()
                .insert(label.to_string(), read.clone());
        }
        read
    }

    /// An essential hypothesis's claim, as a term.
    pub fn essential(&self, tokens: &[Symbol]) -> Term {
        let words: Vec<&str> = tokens[1..].iter().map(|t| t.as_str()).collect();
        self.b
            .syntax()
            .parse(&words, "wff")
            .unwrap_or_else(|p| panic!("{words:?} does not parse: {p}"))
    }

    /// A binding of kernel terms, as the reverse Polish `ap` wants pushed.
    pub fn spelt(&self, binding: &Binding) -> Binds {
        binding
            .iter()
            .map(|(v, t)| (v.to_string(), self.rpn(t)))
            .collect()
    }

    /// The set variable a setvar's label stands for, as a term.
    pub fn var_of(&self, label: &str) -> Term {
        Term::var(self.sig(label).statement[1])
    }

    /// The setvar labels every name the proof holds as `x cv` stands for, or
    /// as the base or the identity of a group whose structure is `x cv`
    /// (`Elaborator::name_group`).
    pub fn names_held(&self) -> IndexSet<String> {
        self.names
            .values()
            .filter(|t| match t.len() {
                0 | 1 => false,
                4 => t.tokens()[1] == "cv" && t.ends_with(&["cfv"]),
                _ => t.ends_with(&["cv"]),
            })
            .filter_map(|t| t.first().map(String::from))
            .collect()
    }

    /// A proof that is one label taking nothing.
    pub fn step(&self, label: &str) -> Proof {
        self.b.step(label)
    }
}

/// Bind the pattern's variables so that it becomes the ground term.
pub fn fit<V: VarSet + ?Sized>(
    pattern: &Term,
    ground: &Term,
    binding: &Binding,
    variables: &V,
) -> Option<Binding> {
    match_term(pattern, ground, binding, variables)
}

/// `fit` up to the letters a lemma was given of its own: `fresh` stands for
/// the lemma's bound variables as the lemma is applied, and a fact binds its
/// own letters there, so the pattern is fitted with those left open, what it
/// says of every other variable is kept, and the fresh letters stay.
pub fn fit_respelt<V: VarSet + ?Sized>(
    pattern: &Term,
    ground: &Term,
    binding: &Binding,
    variables: &V,
    fresh: &Binding,
) -> Option<Binding> {
    if fresh.is_empty() {
        return fit(pattern, ground, binding, variables);
    }
    let mut open = binding.clone();
    for k in fresh.keys() {
        open.shift_remove(k);
    }
    let filled = fit(pattern, ground, &open, variables)?;
    let mut out = binding.clone();
    for (k, v) in filled {
        if !fresh.contains_key(&k) {
            out.entry(k).or_insert(v);
        }
    }
    Some(out)
}

/// The variables a term mentions, as a set a match may bind.
pub fn names_of(term: &Term) -> Vars {
    (*term.names()).clone()
}

/// The steps of a block, as their numbers are written; `the theorem` for
/// the step a theorem proved `by` a method is, which has no number, and
/// whose line is kept apart from an unlabelled hypothesis's, kept under "";
/// the goal's label where a `suffices` line names one, by which the line's
/// step cites it (`Step::reference`).
pub fn number_of(step: &Step) -> String {
    step.reference()
}
