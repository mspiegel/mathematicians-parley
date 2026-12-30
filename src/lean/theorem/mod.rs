//! One theorem of the corpus written as a Lean theorem, step by step.
//!
//! Each step is a `have` whose type is the step's claim and whose proof is
//! what its method is in Lean (`LEAN.md`, "What each method becomes"). A
//! step that owns a block proves its claim by the block's steps, opened by
//! what the block's lines introduce. Tactics see every line above them, as
//! Mathlib's proofs do. A comment above each step says where it stands on
//! the page, and each line written records the step it was written for, so
//! that a line Lean refuses is reported against the page.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::iter;
use std::rc::Rc;

use indexmap::{IndexMap, IndexSet};

use super::doc::bridges::BridgeModule;
use super::doc::{Level, ListReason, Tactic, TacticArg};
use super::expr::{AndSides, LetterType, MemberForm, Printed, Writer};
use super::items::{Item, Sentence};
use super::names::{line_name, snake};
use super::spelling::{fields_of, number_types};
use super::statement::{binders, introduces, Asked, Binder, StatedAt};
use super::templates::Templates;
use crate::checker::record::{
    Cited, Contradicted, Facing, FirstAt, Negating, Supplied, SuppliedBy, Supposed,
    Unfolded,
};
use crate::checker::{CheckedCorpus, CheckedTheorem};
use crate::citing::bounds::SaidBounds;
use crate::citing::Way;
use crate::corpus::{Head, Intro, Justification, Method, Step, Theorem};
use crate::formula::page::Written;
use crate::formula::{ByShape, Node};
use crate::matching::{Context, FxIndexSet};
use crate::notations::{BICONDITIONAL, CONDITIONAL, EQUALITY, IMPLICATION, ORDER};
use crate::outcome::{Checked, Route};

use self::conversions::*;
use self::headers::*;
use self::helpers::*;
use self::proved::*;
use self::recursions::*;
use self::terms::*;
pub use self::terms::{
    as_item, as_written, set_valued, Origin, Sources, Spot, SET_VALUED,
};
use super::doc::{Op, TermKind};
use super::expr::System;
use super::templates::Num;
use crate::checker::record::HeldByLines;
use crate::citing::{listed_system, range_system, HypothesisAt, Introduced};
use crate::corpus::{DefineParts, Recursion};
use crate::notations::{INTEGER_RANGE, MEMBERSHIP, NUMBER_SYSTEMS, WITHOUT};
use crate::sorts::introduction::{Form, Introduction};
use crate::{corpus, rules};

mod blocks;
mod cited_lines;
mod citing;
mod conversions;
mod domains;
mod headers;
mod helpers;
mod kinds;
mod orders;
mod proved;
mod reading;
mod reasons;
mod recursions;
mod rests;
mod roots;
mod substitution;
pub mod symbols;
mod terms;

/// A theorem's Lean declaration, and for each of its lines the place on
/// the page it was written for.
#[derive(Clone, Debug)]
pub struct LeanFile {
    pub decl: super::doc::file::Declaration,
    pub origins: Vec<Origin>,
}

/// An item applied to what a citation gives it.
pub struct Instance {
    /// The item's declaration applied to its arguments, with the
    /// projection that takes the sentence: `(Decl (x := v) h).2`.
    pub term: super::expr::Printed,
    /// What it then says: the item's sentence with each letter put for by
    /// the value the citation gives it, to be compared with the line it
    /// proves.
    pub statement: super::expr::Printed,
    /// The label of each function the citing header lets that the citation
    /// gives the item by name (`Proof::header_given`): the item speaks of it
    /// as the claim does, and neither is written out.
    pub headers: Vec<String>,
}

fn statement(
    writer: &mut Writer,
    thm: &Theorem,
    rec: &CheckedTheorem,
) -> Route<Statement> {
    let said = hypothesis_sentences(thm, rec);
    // A `let` that is no formula, `A be a set` or `x be an element`, gives
    // its letter the type its sort settles, ahead of the lines that use it.
    let mut binders_of_sets = Vec::new();
    // Each sentence the page reads is read once; a line read by what the
    // checker reads it to assert, a graph given in full with its lists and
    // joins, is read whole, however many facts it asserts.
    let mut read: usize = said
        .iter()
        .zip(&thm.hypotheses)
        .map(|((_, s), h)| {
            let sentences = h.body(&thm.path).sentences();
            let on_page = sentences
                .iter()
                .filter(|t| rec.page.get(t).is_some())
                .count();
            match (on_page, s.is_empty()) {
                (0, false) => sentences.len(),
                _ => s.len(),
            }
        })
        .sum();
    // The first `let` that is no formula and that no Lean type is given
    // for, `let A be a point`: what keeps the theorem out.
    let mut untyped: Option<String> = None;
    for (i, h) in thm.hypotheses.iter().enumerate() {
        let body = h.body(&thm.path);
        if body.sentences().iter().all(|s| rec.page.get(s).is_some()) {
            continue;
        }
        let name = match Introduction::read(body.clone()).form {
            Form::Set(name)
            | Form::Element(name)
            | Form::Property { name, .. }
            | Form::FunctionOn { name, .. } => name,
            // `let P be a point`: a point is a complex number, as the plane
            // is ℂ in set.mm (`docs/GEOMETRY.md`).
            Form::Point(name) => {
                let ty = LetterType::Number(Num::Complex);
                writer.introduce(&name, System::Type(Num::Complex));
                binders_of_sets.push(Binder::Letter {
                    name: super::names::letter(&name),
                    page: name,
                    general: false,
                    ty,
                });
                if asserted_in_lean(rec, i).is_empty() {
                    read += body.sentences().len();
                }
                continue;
            }
            // `let G be a group with operation · and identity e`: the type
            // of its elements with Mathlib's group on it, and e its 1. What
            // else the line asserts, that G is finite, is among `said`.
            Form::Group {
                group, identity, ..
            } => {
                writer.letters.insert(group.clone(), LetterType::Group);
                writer
                    .letters
                    .insert(identity, LetterType::Identity(group.clone()));
                binders_of_sets.push(Binder::Letter {
                    name: super::names::letter(&group),
                    page: group,
                    general: false,
                    ty: LetterType::Group,
                });
                if asserted_in_lean(rec, i).is_empty() {
                    read += body.sentences().len();
                }
                continue;
            }
            // `let G be an undirected multigraph with vertices V and edges
            // E`: the sets V and E, of the things the checker types them
            // by, and G the function sending each edge to its two ends. A
            // graph given in full asserts its lists and joins, which are
            // among `said`.
            Form::Graph(line) | Form::GraphListed(line) => {
                let part = |name: &str| match super::sets::set_type_in(
                    Some(&rec.sorts),
                    &rec.thing_types,
                    name,
                ) {
                    Some(LetterType::Set(m)) => Some(m),
                    _ => None,
                };
                let (Some(vertex), Some(edge)) =
                    (part(&line.vertices), part(&line.edges))
                else {
                    untyped.get_or_insert_with(|| body.text().to_string());
                    continue;
                };
                let graph = LetterType::Graph {
                    vertices: line.vertices.clone(),
                    edges: line.edges.clone(),
                    vertex: vertex.clone(),
                    edge: edge.clone(),
                };
                // A graph given in full names each vertex and edge, a member
                // of the vertices' type or the edges'.
                let listed: Vec<(&String, LetterType)> = line
                    .listed
                    .iter()
                    .flat_map(|l| {
                        let vertices = l
                            .vertices
                            .iter()
                            .map(|n| (n, LetterType::Member(vertex.clone())));
                        let edges = l
                            .edges
                            .iter()
                            .map(|n| (n, LetterType::Member(edge.clone())));
                        vertices.chain(edges).collect::<Vec<_>>()
                    })
                    .collect();
                let parts = [
                    (&line.vertices, LetterType::Set(vertex)),
                    (&line.edges, LetterType::Set(edge)),
                    (&line.graph, graph),
                ];
                for (name, ty) in parts.into_iter().chain(listed) {
                    writer.letters.insert(name.clone(), ty.clone());
                    binders_of_sets.push(Binder::Letter {
                        name: super::names::letter(name),
                        page: name.clone(),
                        general: false,
                        ty,
                    });
                }
                if asserted_in_lean(rec, i).is_empty() {
                    read += body.sentences().len();
                }
                continue;
            }
            _ => {
                untyped.get_or_insert_with(|| body.text().to_string());
                continue;
            }
        };
        // An element nothing settles a sort of, `let B be an element` of a
        // B only listed, {B}, is a thing.
        let unsorted_element =
            matches!(Introduction::read(body.clone()).form, Form::Element(_))
                && rec.sorts.get(name.as_str()).is_none();
        let Some(ty) =
            super::sets::set_type_in(Some(&rec.sorts), &rec.thing_types, &name)
                .or_else(|| element_number_type(&name, rec))
                .or_else(|| recorded_number_set_type(&name, rec))
                .or_else(|| {
                    unsorted_element.then_some(LetterType::Member(
                        super::expr::Members::Things(rec.thing_types.of_letter(&name)),
                    ))
                })
        else {
            untyped.get_or_insert_with(|| body.text().to_string());
            continue;
        };
        writer.letters.insert(name.clone(), ty.clone());
        binders_of_sets.push(Binder::Letter {
            name: super::names::letter(&name),
            page: name,
            general: false,
            ty,
        });
        // A line that asserts something of its letter, F is a function on
        // A, is read among `said` already.
        if asserted_in_lean(rec, i).is_empty() {
            read += body.sentences().len();
        }
    }
    let written: usize = thm
        .hypotheses
        .iter()
        .map(|h| h.body(&thm.path).sentences().len())
        .sum();
    if read != written {
        return match untyped {
            Some(line) => {
                Route::no(format!("let {line}, a line Lean has no type for yet"))
            }
            None => Route::no("a hypothesis the checker did not read"),
        };
    }
    // A define the statement is read with is written out in it: Lean's
    // statement says what the name stands for, and the proof names it again
    // (`theorem`, `set!`).
    // The hypotheses above a recursion or function the header lets are
    // read before it, as its rules may use their letters, F(0) = M; those
    // below after it, as they may use its functions.
    let recursion_line = thm
        .defines
        .iter()
        .filter(|d| !rec.opened_in_proof(thm, d))
        .filter(|d| match corpus::define_parts(&d.text) {
            Route::Built(DefineParts::Recursion(_)) => true,
            Route::Built(DefineParts::One(one)) => !one.params.is_empty(),
            _ => false,
        })
        .map(|d| d.line)
        .min();
    let above = |label: &str| {
        let line = thm
            .hypotheses
            .iter()
            .find(|h| h.label.as_deref() == Some(label))
            .map(|h| h.line);
        match (recursion_line, line) {
            (Some(r), Some(l)) => l < r,
            _ => true,
        }
    };
    let mut written_above: Vec<StatedHypothesis> = Vec::new();
    let mut written_below: Vec<StatedHypothesis> = Vec::new();
    for (line, (label, s)) in said.iter().enumerate() {
        let into = match above(label) {
            true => &mut written_above,
            false => &mut written_below,
        };
        for s in s {
            if let Some(name) = &s.name {
                into.push(StatedHypothesis {
                    node: defined_out(&s.node, rec),
                    name: name.clone(),
                    at: HypothesisAt {
                        line,
                        sentence: s.at,
                    },
                });
            }
        }
    }
    let first = match binders(writer, &asked_of(&written_above), &[]) {
        Route::Built(b) => b,
        Route::Declined(d) => return Route::Declined(d),
    };
    let recursions = match header_recursions(writer, thm, rec) {
        Route::Built(b) => b,
        Route::Declined(d) => return Route::Declined(d),
    };
    let binders = match binders(writer, &asked_of(&written_below), &[]) {
        Route::Built(b) => binders_of_sets
            .into_iter()
            .chain(first)
            .chain(recursions)
            .chain(b)
            .collect::<Vec<_>>(),
        Route::Declined(d) => return Route::Declined(d),
    };
    let mut binders = binders;
    for h in written_above.iter().chain(&written_below) {
        if let Route::Declined(d) = integer_read_without(writer, rec, h) {
            return Route::Declined(d);
        }
    }
    for at_least in &rec.statement_roots {
        let says = match writer.formula(at_least) {
            Route::Built(says) => says,
            Route::Declined(d) => return Route::Declined(d),
        };
        let letter = at_least.children()[0].text().to_string();
        binders.push(Binder::Fact {
            name: root_name(&letter),
            says,
            at: Some(super::statement::StatedAt::Root(letter)),
        });
    }
    let mut conclusion = Vec::new();
    for s in thm.stated().sentences() {
        let Some(node) = rec.page.get(&s) else {
            return Route::no(format!("{}, which the checker did not read", s.text()));
        };
        let node = &defined_out(node, rec);
        let prop = match writer.formula(node) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        conclusion.push(Concluded {
            says: node.clone(),
            prop,
        });
    }
    let props: Vec<&Printed> = conclusion.iter().map(|c| &c.prop).collect();
    let lets = super::statement::let_letters(&thm.hypotheses, &thm.path);
    let binders = super::statement::with_sethoods(binders, &lets, &props);
    Route::Built(Statement {
        binders,
        conclusion,
    })
}

/// The universe of the groups a proof binds: that of the statement's, where
/// it lets a group or has a type variable or says something of all groups.
fn level_of(binders: &[Binder], conclusion: &[Concluded]) -> Level {
    let lets = binders.iter().any(|b| match b {
        Binder::Letter { ty, .. } => {
            *ty == LetterType::Group || !ty.things_vars().is_empty()
        }
        Binder::Fact { says, .. } => says.binds_group(),
    });
    match lets || conclusion.iter().any(|c| c.prop.binds_group()) {
        true => Level::Any,
        false => Level::Zero,
    }
}

/// The name of the hypothesis that the letter `page` is at least 0
/// (`StatedAt::Root`).
fn root_name(page: &str) -> String {
    format!("h{}_nonneg", super::names::letter(page))
}

/// Writes one theorem's proof.
struct Proof<'a> {
    sources: &'a Sources<'a>,
    thm: &'a Theorem,
    rec: &'a CheckedTheorem,
    writer: Writer<'a>,
    /// The proof's lines in order, each with what it was written for.
    lines: Vec<ProofLine>,
    /// The Lean names of each line the page can cite, by the reference
    /// that cites it: a step's number or a label. A line said as
    /// projections of one hypothesis, an `assume` of several sentences, is
    /// named by that hypothesis.
    named: IndexMap<String, Vec<String>>,
    /// What each line the page can cite says, sentence by sentence, with
    /// the Lean name of each sentence's proof, by the reference that cites
    /// it.
    trees: IndexMap<String, Vec<LineSentence>>,
    /// The defines written so far, by their index in the theorem's.
    defined: IndexSet<usize>,
    /// While a calculation's rows are written, the type it is worked out
    /// in: a row's claim alone, Σ j² = 1², may hold in a narrower type than
    /// the calculation's ℚ, which a citation in the row is applied at.
    worked_in: Cell<Option<super::templates::Num>>,
    /// While a calculation's row is written, the row as the calculation
    /// states it in Lean, `_ = ((2 : ℕ) : ℕ∞)` of a chain of counts: what a
    /// citation in the row is compared with.
    row_stated: RefCell<Option<Printed>>,
    /// While the part a witness's `refine` leaves open is proved: the step's
    /// `have` states the whole "there is", and the goal is what the claim
    /// says of the witness, as the writer writes the claim with its number
    /// named.
    in_witness: Cell<bool>,
    /// The lines whose numbers a citation was given while its step was
    /// written, A/B of `A/B ∈ ℤ`, which the step's goal is put in terms of.
    said_used: RefCell<Vec<SaidUsed>>,
    /// While a step that names whole numbers is written
    /// (`proof_with_named`), the equations of each with its term: what a
    /// row citing a line in the page's forms is put in terms of.
    named_specs: Vec<Printed>,
    /// The labels of the defines that name the number their reason shows,
    /// `let e = p/d, a positive integer` (`kinded_witness`), or whose
    /// function a step has narrowed (`narrowed_function`): their equation
    /// is a line about an obtained number or function, cited as any line
    /// is, not a `set` written out.
    witnessed: BTreeSet<String>,
    /// The narrowings written in the blocks open at the step being
    /// written, innermost last, each put back where its block ends.
    narrowings: Vec<NarrowingUndo>,
    /// Each such define's value, m/p, and the letter that names the number,
    /// r: a citation given the value, as the checker reads one from the
    /// define's fact `m/p ∈ ℕ`, is given the letter.
    witness_letters: Vec<WitnessLetter>,
    /// Each name a define gives a finite set, U of `let U = {c ∈ G(m, n) :
    /// …}`, with the `have` that says it is (`hD3_finite`), which proves it
    /// finite for the reason the record gives a define's name
    /// (`FiniteBy::Define`).
    finite_defined: IndexMap<String, String>,
    /// While a step's reason is written, the lines it names, by the keys of
    /// `trees`: the references it cites and its requires lines. A line
    /// saying a term is an integer is one of these (`integer_line`), as
    /// the page puts a term in a system only in the steps that name the
    /// line (`docs/SYNTAX.md`).
    named_now: RefCell<Option<BTreeSet<String>>>,
    /// While a reason is written, the parts its lines put in a number
    /// system, as the check found them (`CheckedTheorem::held_by_lines`).
    held_now: RefCell<Vec<HeldByLines>>,
    /// The index of the step being written, whose lines a witness's whole
    /// number is named from (`witness`).
    step_now: Cell<Option<usize>>,
    /// The step the `let` whose kind is being proved stands before, by its
    /// index (`kind_proof`); None while anything else is proved. The letters
    /// in scope at the reason are that step's, and the lines it may use are
    /// its own, not the step's.
    kind_before: Cell<Option<usize>>,
    /// While a requires line is proved, how many of that step's own are
    /// stated above it (`step_facts`); None once they all are.
    requires_now: Cell<Option<usize>>,
    /// The names a claim's leading "for all" is opened under while its
    /// proof is written, `x h_x` of `intro x h_x` (`peel`): a line Lean
    /// states under the same binders is read at them, and a member's fact
    /// is the guard's name.
    intros_now: RefCell<Vec<String>>,
    /// The "for all" a requires line is proved under, whose binders
    /// `intros_now` holds: the claim of its step, or what a `let` says of
    /// every member, `t(k) = (−1)ᵏ/(2k + 1)` of every k ∈ ℕ₀, which is no
    /// step's claim. None elsewhere, where they are the step's claim's.
    under_now: RefCell<Option<Node>>,
    /// The sentence of a claim whose proof is being written (`proof_of`),
    /// by which the step's proof puts its cited lines in terms of the
    /// numbers lines name (`specs_in`).
    claim_now: RefCell<Option<Node>>,
    /// While a citation's closing is written, the equations of the defines
    /// the citation has already put into the goal (`written_out`), `hD1`:
    /// the closing does not put them in again.
    defines_in_goal: RefCell<Vec<String>>,
    /// While a block's part is opened, the goal it opens, as Lean states it
    /// (`OpeningGoal`): an `assume` takes its statement from it, as `intro`
    /// does, `V.encard = 2` of a direction of `V.encard = 2 ↔ …`.
    opening_goal: Option<OpeningGoal>,
    /// The statement's facts that a thing is one of ZF's sets, by name with
    /// what each says as a Lean tree, the page's `assume X exists` and
    /// those its `let` lines give (`statement::with_sethoods`): what meets
    /// a cited item's own (`StatedAt::Sethood`).
    sethoods: Vec<Sethood>,
    /// The equation for every x of each function the header lets, by its
    /// binder's name, `hD1` with `∀ j : ℤ, 0 < j → q j = j + 1`
    /// (`headers::header_function`), which a step applying the function
    /// reads at its argument.
    header_equations: BTreeMap<String, Printed>,
    /// The page lines each proof written for a step or a requires line
    /// uses, which the theorem's record must let it rest on
    /// (`rests::rests_checked`).
    rested: Vec<rests::Rested>,
}

/// A statement's fact that a thing is one of ZF's sets.
struct Sethood {
    name: String,
    /// What it says, as a Lean tree.
    says: Printed,
}

/// The goal a part of a block opens, and where its own lines start.
struct OpeningGoal {
    /// The goal before the part's `intro`s, as Lean states it.
    goal: Printed,
    /// The proof's line count when the part began opening.
    from: usize,
    /// The depth the part's lines are at.
    depth: usize,
}

/// The fact a define of a kind says of its value, as `Proof::kind_shown`
/// reads it.
struct KindShown {
    /// The fact, `gcd(t, w) ∈ ℕ`.
    fact: Node,
    /// The fact in Lean.
    says: Printed,
    /// Its proof by the define's reason.
    proof: super::doc::Proof,
}

/// A whole number a step names for a term Lean does not compute as one,
/// 2^(p − 1): the `have` that names it, and the term written as it.
struct NamedAtom {
    have: Tactic,
    said: super::expr::SaidInteger,
}

/// A whole number a line or the step names for a term (`number_named`).
struct NumberNamed {
    /// The term, as a line writes it.
    term: Printed,
    /// The number's equation with it, `↑(Classical.choose h) = t`.
    equation: Printed,
}

/// The part of a sentence in scope a term proves (`part_proved`).
struct PartProved<'s, 'h> {
    sentence: &'s LineSentence,
    /// The part's path in the sentence's "and", `.1.2`; empty for the whole.
    path: Vec<&'h str>,
}

/// A line taken to the numbers lines name for the terms it gives as whole
/// numbers (`at_named_numbers`).
struct LineAtNumbers {
    /// Its proof at those numbers.
    proof: Printed,
    /// What it then says.
    says: Printed,
}

/// Whether a statement opens with the whole number a term is, `∃ m : ℤ, (m :
/// ℚ) = a/k ∧ …`.
fn opens_with_number(statement: &Printed) -> bool {
    match &statement.kind {
        TermKind::Paren(inner) => opens_with_number(inner),
        TermKind::Quantified {
            quant: super::doc::Quant::Exists,
            letter,
            guard: Some(guard),
            ..
        } => witness_equation(guard, letter).is_some(),
        _ => false,
    }
}

/// The `t` of `↑m = t`, the equation a "there is" of the letter `m` gives
/// its number; None of any other formula.
fn witness_equation(p: &Printed, letter: &str) -> Option<Printed> {
    fn bare_letter(p: &Printed) -> Option<&str> {
        match &p.kind {
            TermKind::Letter(l) => Some(l),
            TermKind::Paren(inner) | TermKind::Cast { inner, .. } => bare_letter(inner),
            _ => None,
        }
    }
    let TermKind::Infix { op, lhs, rhs } = &p.kind else {
        return None;
    };
    (*op == Op::EQUALS && bare_letter(lhs) == Some(letter)).then(|| (**rhs).clone())
}

/// A cited line's sentence a step restates of the numbers it names, within
/// that step's proof: where it is kept, and what it said before.
struct RestatedInStep {
    /// The label the line is kept under.
    line: String,
    /// The sentence's place among the line's.
    place: usize,
    /// What the sentence said before the step restated it.
    before: Option<Printed>,
}

/// A line a step names that puts a term in a number system, `p − 1 ∈ ℕ₀`:
/// its Lean name and the system it says.
struct NamedLine {
    name: Printed,
    system: rules::System,
}

/// The system a membership puts its term in, and how the line's proof is
/// taken to what Lean states of a member of that system.
struct SystemSaid {
    system: rules::System,
    from: SaidFrom,
}

/// What set a membership's line writes, as `SystemSaid` takes it to its
/// system.
enum SaidFrom {
    /// The system with this many sets of points taken out: 1 of `x ∈ ℕ ∖
    /// {1}`.
    TakenOut(usize),
    /// A range {a, …, b} from a numeral, which lies inside the system
    /// (`rules::RANGE_WITHIN`), by the row's Lean lemma from a's own bound.
    Range { lemma: &'static str },
    /// A listed set, {2, 5}, whose elements the page says once are each in
    /// the system (`citing::listed_system`), with points taken out or not.
    Listed { membership: Node },
}

impl SystemSaid {
    /// The line's proof, `line` stating `says`, taken to what Lean states
    /// of a member of the system: a member of S ∖ {c} is a member of S,
    /// `h.1` (`Set.mem_diff`), once for each set taken out; a member of a
    /// range from 1 is above 0, `lt_of_lt_of_le (by norm_num)
    /// (Finset.mem_Icc.mp h).1` (`range_bound`). None of a range line Lean
    /// states as a witness, `∃ m : ℤ, ↑m = f a ∧ m ∈ Finset.Icc 0 (p − 1)`
    /// of a term it does not compute as a whole number: the bound is of the
    /// witness, not of the line. A member of a listed set is in the system
    /// as each element is (`Proof::listed_bound`).
    fn of_system(
        &self,
        proof: &Proof,
        line: Printed,
        says: Option<&Printed>,
    ) -> Option<Printed> {
        match self.from {
            SaidFrom::Listed { ref membership } => {
                proof.listed_bound(membership, line, self.system)
            }
            SaidFrom::TakenOut(n) => Some(fields(line, &vec!["1"; n])),
            SaidFrom::Range { lemma } => {
                if says.is_some_and(|s| {
                    matches!(
                        s.kind,
                        super::doc::TermKind::Quantified {
                            quant: super::doc::Quant::Exists,
                            ..
                        }
                    )
                }) {
                    return None;
                }
                let set_lemma = match says.is_some_and(|s| s.names("Set.Icc")) {
                    true => "Set.mem_Icc",
                    false => "Finset.mem_Icc",
                };
                Some(range_bound(lemma, set_lemma, line))
            }
        }
    }
}

/// Where a reason reads the hypothesis `h`, a term said to be an integer
/// that Lean names the integer of (`SaidInteger`), without identity
/// elements (`CheckedTheorem::identities_dropped`), `g(j) + 0 ∈ ℤ` as
/// `g(j) ∈ ℤ`: the term as read names that integer too, by the hypothesis
/// read so, `(show ∃ m : ℤ, ↑m = g j by simpa only [add_zero] using hH6)`.
/// A term has one Lean form in a theorem, so a step asking `g(j)` for an
/// integer is given this one. Nothing where no reason reads it so.
fn integer_read_without(
    writer: &mut Writer,
    rec: &CheckedTheorem,
    h: &StatedHypothesis,
) -> Route<()> {
    let ([term, _], MEMBERSHIP) = (h.node.children(), h.node.notation()) else {
        return Route::Built(());
    };
    let Some(read) = rec
        .identities_dropped
        .values()
        .flatten()
        .find(|r| !r.drops.is_empty() && r.formula.spelt_alike(&h.node))
    else {
        return Route::Built(());
    };
    let line = super::tactics::hyp(&h.name);
    let Some(named) = writer
        .integers
        .iter()
        .find(|i| i.term.spelt_alike(term) && i.proof.text() == line.text())
    else {
        return Route::Built(());
    };
    let (ty, slot_only) = (named.ty, named.slot_only);
    let dropped = match dropped_read(read) {
        Route::Built(d) => d,
        Route::Declined(d) => return Route::Declined(d),
    };
    let [read_term, _] = dropped.formula.children() else {
        return Route::Built(());
    };
    let says = match writer.formula(&dropped.formula) {
        Route::Built(s) => s,
        Route::Declined(d) => return Route::Declined(d),
    };
    let proof = super::tactics::bracket(shown(
        says,
        super::doc::Proof::By(super::tactics::simpa_only(dropped.lemmas, line)),
    ));
    writer.integers.push(super::expr::SaidInteger {
        term: read_term.clone(),
        proof,
        ty,
        value: None,
        slot_only,
        back: None,
    });
    Route::Built(())
}

/// The system a membership `x ∈ S` puts its term in, as the checker reads
/// a line stating it (`membership::shown`, `stated_system`): S a number
/// system, one with points taken out, ℕ of `x ∈ ℕ ∖ {1}`, or a range lying
/// inside one, ℕ of `x ∈ {1, …, n}` (`citing::range_system`), where Lean
/// states that system's membership as a bound; or a listed set of members of
/// one, by `letters`, those in scope. None of another fact.
fn system_said(fact: &Node, letters: &Introduced) -> Option<SystemSaid> {
    let [_, set] = fact.children() else {
        return None;
    };
    if fact.notation() != MEMBERSHIP {
        return None;
    }
    if set.notation() == INTEGER_RANGE {
        let system = range_system(set)?;
        let lemma = range_row(Some(system), set.children().first()?)?.lean?;
        return Some(SystemSaid {
            system,
            from: SaidFrom::Range { lemma },
        });
    }
    let mut set = set;
    let mut taken_out = 0;
    while let ([from, _], true) = (set.children(), set.spelling() == WITHOUT) {
        set = from;
        taken_out += 1;
    }
    if let Some(system) = listed_system(set, letters) {
        return Some(SystemSaid {
            system,
            from: SaidFrom::Listed {
                membership: fact.clone(),
            },
        });
    }
    if set.notation() != NUMBER_SYSTEMS {
        return None;
    }
    let system = rules::System::of_sign(&set.text())?;
    Some(SystemSaid {
        system,
        from: SaidFrom::TakenOut(taken_out),
    })
}

/// A term a formula puts in a whole-number slot that Lean does not compute
/// as one, which Lean states of the whole number it is
/// (`Writer::slot_witness`).
struct WideTerm {
    /// The term, a/k of gcd(a/k, b/k) = 1.
    term: Node,
    /// The type of its witness, ℤ or ℕ.
    whole: super::templates::Num,
}

/// A line a step cites in the witness form, `∃ m : ℤ, ↑m = t ∧ P m`, or its
/// negation, which the step restates of the numbers it names for its terms.
struct CitedWitness {
    /// The line's Lean name.
    name: String,
    /// The terms the witnesses stand for, the outermost first.
    terms: Vec<WideTerm>,
    /// Whether the line says no whole number is t with P.
    negated: bool,
}

/// A define that names the number its reason shows its value is.
struct WitnessLetter {
    /// The value, m/p.
    value: Node,
    /// The letter, r.
    letter: Node,
}

/// A line whose number a citation was given: its Lean name, and the term
/// it says is in ℤ or ℚ.
struct SaidUsed {
    line: SaidLine,
    /// The term, which the cited lines are put in terms of the number at
    /// where the claim does not have it (`line_number_rules`).
    value: Node,
}

/// A rewrite that puts a named number for its term, `← Classical.choose_spec
/// h`, with the term as the page's tree and as Lean writes it where the
/// rewrite finds it.
struct NumberRule {
    term: Node,
    /// None where the writer cannot write the term, and the rewrite is put
    /// in the goal alone.
    lean: Option<Printed>,
    rule: super::doc::Rule,
}

/// A function a step narrows, for `narrowed_function`: the define's name,
/// the types of its arguments and of the narrower values, and the step's
/// `have` that says the narrowing.
struct Narrowing {
    function: String,
    from: super::templates::Num,
    to: super::templates::Num,
    hyp: String,
}

/// A define's equation said at every member of its domain, by the define's
/// label, for `narrowed_function` and `let_requires`.
struct DefineEquation {
    label: String,
    said: Node,
}

/// What a narrowing changed, put back where the block it stands in ends:
/// the function's type and what the define's label names.
struct NarrowingUndo {
    /// The depth the narrowing was written at.
    depth: usize,
    function: String,
    letter: Option<LetterType>,
    label: String,
    tree: Option<Vec<LineSentence>>,
    named: Option<Vec<String>>,
    witnessed: bool,
}

/// A line saying a term is a whole number, `∃ m : ℤ, ↑m = t`; of ℕ and ℕ₀
/// with its order, `∃ m : ℤ, 0 ≤ m ∧ ↑m = t`; or of a range, `∃ m : ℤ, ↑m
/// = t ∧ m ∈ Finset.Icc a b` (`integer_line`).
#[derive(Clone)]
struct SaidLine {
    /// Its Lean name, or a part of one; of a number written out (`value`),
    /// the proof of its equation with the term.
    proof: Printed,
    /// What the line says of its number besides the equation.
    beside: Beside,
    /// The number written out, where the step's lines name it so,
    /// `a ^ (p - 2).toNat % p` (`Proof::whole_written`); None where it is
    /// the line's witness.
    value: Option<Printed>,
}

/// What a `SaidLine` says of its number besides its equation with the term.
#[derive(Clone, Copy, PartialEq)]
enum Beside {
    /// Nothing: `↑m = t`.
    Nothing,
    /// Its order, first: `0 ≤ m ∧ ↑m = t`.
    Order,
    /// Its range, after: `↑m = t ∧ m ∈ Finset.Icc a b`.
    Range,
}

impl SaidLine {
    /// The number it gives, `Classical.choose h`, or the number written out.
    fn chosen(&self, ty: super::templates::Num) -> Printed {
        if let Some(value) = &self.value {
            return value.clone();
        }
        Printed::applied(
            "Classical.choose",
            super::doc::Source::Core,
            vec![self.proof.clone()],
            super::doc::LeanType::Num(ty),
        )
    }

    /// `Classical.choose_spec h`, or of a number written out its equation.
    fn spec(&self) -> Printed {
        if self.value.is_some() {
            return self.proof.clone();
        }
        Printed::applied(
            "Classical.choose_spec",
            super::doc::Source::Core,
            vec![self.proof.clone()],
            super::doc::LeanType::Prop,
        )
    }

    /// One part of the spec, `.1` or `.2`.
    fn part(&self, field: &str) -> Printed {
        Printed {
            kind: super::doc::TermKind::Field {
                inner: Box::new(super::tactics::bracket(self.spec())),
                field: field.to_string(),
            },
            ty: None,
        }
    }

    /// The number's equation with the term: the spec, or its part that is
    /// the equation where the line says more of the number.
    fn equation(&self) -> Printed {
        match self.beside {
            Beside::Nothing => self.spec(),
            Beside::Order => self.part("2"),
            Beside::Range => self.part("1"),
        }
    }

    /// What else the line says of the number, its order or its range; None
    /// where it says only the equation.
    fn besides(&self) -> Option<Printed> {
        match self.beside {
            Beside::Nothing => None,
            Beside::Order => Some(self.part("1")),
            Beside::Range => Some(self.part("2")),
        }
    }
}

/// A recursion the header lets, as a step cites it.
struct CitedRecursion {
    rule: Recursion,
    /// The Lean name of its hypothesis, `hD1`.
    hypothesis: String,
    /// Whether each rule, in the order written, gives its value by cases,
    /// F(k) if b(k) = 0, G(k) otherwise.
    by_cases: Vec<bool>,
}

/// A writer for a theorem's statement, with what the checker records of it
/// that the statement is written by: its function letters' systems, the
/// terms it holds real, the sets it makes finite and the bounds its
/// hypotheses say. The theorem's own file and a citation of it write the
/// statement alike.
pub(super) fn statement_writer<'a>(
    sources: &'a Sources<'a>,
    rec: &CheckedTheorem,
) -> Writer<'a> {
    let mut writer = Writer::new(
        sources.grammar,
        sources.templates,
        sources.ctx,
        sources.targets,
        &sources.library.commuting,
        &sources.library.symbol_recursions,
    );
    writer.function_systems = Rc::new(rec.function_systems.clone());
    writer.things = Rc::new(rec.thing_types.clone());
    writer.reals = held_real(rec, &writer);
    writer.finite_from(&rec.said_finite);
    writer.finite_under = Rc::new(rec.finite_under.clone());
    writer.bounds = rec.statement_bounds.clone();
    writer.whole_bounds = header_bounds(rec);
    writer.page_bounds = Rc::new(rec.page_bounds.clone());
    writer.part_bounds = Rc::new(rec.statement_part_bounds.clone());
    writer.sizes_read = Rc::new(sizes_read(rec));
    writer.meaning_ands = Rc::new(meaning_ands(rec, sources.ctx));
    writer
}

/// What the statement's hypotheses and the theorem's outermost steps bound
/// below (`CheckedTheorem::statement_bounds`, `CheckedTheorem::bounds` at
/// the last outermost step): `n − 1` of a step `n − 1 ∈ ℕ₀` beside the
/// header's n ∈ ℕ. Each holds wherever its letters stand, so a power to
/// such a term is written as a natural power throughout, before the line
/// that shows it as after. A line inside a block is left out: what a case
/// or a block's letter says, m ≥ 0 of the case m ≥ 0, holds in that block
/// alone.
fn header_bounds(rec: &CheckedTheorem) -> SaidBounds {
    let mut out = rec.statement_bounds.clone();
    let last = rec.places.iter().rposition(Option::is_none);
    if let Some(at) = last.and_then(|i| rec.bounds.get(i)) {
        out.terms.extend(at.terms.iter().cloned());
    }
    out
}

/// Each "and" of the record's page that the page did not write, by its
/// shape: the page as read and as written out walked together
/// (`CheckedTheorem::page_as_read`), an "and" in the written tree where
/// the read one has none is a meaning's, and so is every "and" inside it.
/// A shape the page also writes as an "and" of its own, a phrase's meaning
/// written beside the phrase, is left out, and taken apart wherever it
/// stands: a shape alone cannot say which of the two a sentence holds.
fn meaning_ands(rec: &CheckedTheorem, ctx: &Context) -> FxIndexSet<ByShape> {
    let mut ands = WrittenAnds::default();
    let Some(as_read) = &rec.page_as_read else {
        return FxIndexSet::default();
    };
    for (key, read) in as_read.entries() {
        if let Some(written) = rec.page.at(key) {
            ands_written_out(read, written, ctx, &mut ands);
        }
    }
    ands.meanings.retain(|a| !ands.page.contains(a));
    ands.meanings
}

/// The "and"s of a written-out page, by shape: those the page writes, and
/// those a phrase's meaning writes (`meaning_ands`).
#[derive(Default)]
struct WrittenAnds {
    page: FxIndexSet<ByShape>,
    meanings: FxIndexSet<ByShape>,
}

/// The "and"s of `written`, sorted by whether `read`, the same sentence
/// before its phrases were written out, holds each (`meaning_ands`).
fn ands_written_out(
    read: &Node,
    written: &Node,
    ctx: &Context,
    ands: &mut WrittenAnds,
) {
    let is_and =
        |n: &Node| ctx.conjunctions.contains(&n.notation()) && n.children().len() == 2;
    let alike = read.notation() == written.notation()
        && read.children().len() == written.children().len();
    if !alike {
        for n in written.walk().into_iter().filter(|n| is_and(n)) {
            ands.meanings.insert(ByShape(n.clone()));
        }
        return;
    }
    if is_and(written) {
        ands.page.insert(ByShape(written.clone()));
    }
    for (r, w) in read.children().iter().zip(written.children()) {
        ands_written_out(r, w, ctx, ands);
    }
}

/// Each size of a set of matrices that a membership the record says a
/// reason reads without an identity element writes otherwise than the
/// reason reads it, `A ∈ the (n + 0) × n matrices over ℝ` read with n
/// rows (`CheckedTheorem::identities_dropped`).
fn sizes_read(rec: &CheckedTheorem) -> Vec<super::expr::SizeRead> {
    let mut out = Vec::new();
    for read in rec.identities_dropped.values().flatten() {
        let (MEMBERSHIP, [_, set]) = (read.formula.notation(), read.formula.children())
        else {
            continue;
        };
        if super::expr::entries_of(set).is_none() || read.drops.is_empty() {
            continue;
        }
        let Route::Built(dropped) = dropped_read(read) else {
            continue;
        };
        let Some(read_set) = dropped.formula.children().get(1) else {
            continue;
        };
        for (written, read) in set.children().iter().zip(read_set.children()) {
            let new = !out
                .iter()
                .any(|s: &super::expr::SizeRead| s.written.spelt_alike(written));
            if !written.spelt_alike(read) && new {
                out.push(super::expr::SizeRead {
                    written: written.clone(),
                    read: read.clone(),
                });
            }
        }
    }
    out
}

/// The theorem written as a Lean file's declaration: its statement and its
/// proof, with an origin for every line, counted from the first line of
/// the declaration. A proof of a step that rests on a line the record does
/// not let it rest on is a defect (`rests::rests_checked`).
pub fn theorem(
    sources: &Sources,
    thm: &Theorem,
    rec: &CheckedTheorem,
) -> Checked<Route<LeanFile>> {
    let WrittenFile { file, rested } = match written(sources, thm, rec) {
        Route::Built(w) => w,
        Route::Declined(d) => return Ok(Route::Declined(d)),
    };
    rests::rests_checked(thm, rec, &rested)?;
    Ok(Route::Built(file))
}

/// A theorem's Lean file, with the page lines each of its steps' proofs
/// uses.
struct WrittenFile {
    file: LeanFile,
    rested: Vec<rests::Rested>,
}

/// The theorem written (`theorem`), not yet checked for what its steps
/// rest on.
fn written(
    sources: &Sources,
    thm: &Theorem,
    rec: &CheckedTheorem,
) -> Route<WrittenFile> {
    let rec = as_written(rec);
    let mut proof = Proof {
        sources,
        thm,
        rec,
        writer: statement_writer(sources, rec),
        lines: Vec::new(),
        named: IndexMap::new(),
        trees: IndexMap::new(),
        defined: IndexSet::new(),
        worked_in: Cell::new(None),
        row_stated: RefCell::new(None),
        in_witness: Cell::new(false),
        said_used: RefCell::new(Vec::new()),
        named_specs: Vec::new(),
        witnessed: BTreeSet::new(),
        witness_letters: Vec::new(),
        narrowings: Vec::new(),
        finite_defined: IndexMap::new(),
        named_now: RefCell::new(None),
        held_now: RefCell::new(Vec::new()),
        step_now: Cell::new(None),
        kind_before: Cell::new(None),
        requires_now: Cell::new(None),
        intros_now: RefCell::new(Vec::new()),
        under_now: RefCell::new(None),
        claim_now: RefCell::new(None),
        defines_in_goal: RefCell::new(Vec::new()),
        opening_goal: None,
        sethoods: Vec::new(),
        header_equations: BTreeMap::new(),
        rested: Vec::new(),
    };
    let Statement {
        binders,
        conclusion,
    } = match statement(&mut proof.writer, thm, rec) {
        Route::Built(s) => s,
        Route::Declined(d) => return Route::Declined(d),
    };
    proof.writer.level = level_of(&binders, &conclusion);
    // A hypothesis Lean's types give, M ∈ ℕ₀ of a natural M, has no binder
    // and is no line in Lean: a step that uses it has the type.
    // Each says what its binder states, which a later reading reads: a
    // count the hypothesis alone makes finite stays in ℕ∞ there, where the
    // proof's writer counts it in ℕ.
    let stated: BTreeMap<&str, &Printed> = binders
        .iter()
        .filter_map(|b| match b {
            Binder::Fact { name, says, .. } => Some((name.as_str(), says)),
            Binder::Letter { .. } => None,
        })
        .collect();
    let bound: BTreeSet<&str> = binders.iter().map(Binder::name).collect();
    for (label, said) in hypothesis_sentences(thm, rec) {
        let said: Vec<LineSentence> = said
            .into_iter()
            .filter(|s| s.name.as_deref().is_some_and(|n| bound.contains(n)))
            .map(|s| LineSentence {
                says: s
                    .name
                    .as_deref()
                    .and_then(|n| stated.get(n))
                    .map(|p| (*p).clone()),
                ..s
            })
            .collect();
        let names: Vec<String> = said.iter().filter_map(|s| s.name.clone()).collect();
        proof.named.insert(label.clone(), names);
        proof.store(label, said);
    }
    // What the hypotheses say of a root's number, which the page cites by no
    // label and a bound is proved from (`bound_nonneg`).
    for at_least in &rec.statement_roots {
        let name = root_name(&at_least.children()[0].text());
        let said = LineSentence {
            says: stated.get(name.as_str()).map(|p| (*p).clone()),
            ..LineSentence::only(at_least.clone(), name.clone())
        };
        proof.store(name, vec![said]);
    }
    // A recursion or a function the statement lets is cited by its label,
    // as its hypothesis (`header_recursions`).
    for d in thm.defines.iter().filter(|d| !rec.opened_in_proof(thm, d)) {
        let function = match corpus::define_parts(&d.text) {
            Route::Built(DefineParts::Recursion(_)) => true,
            Route::Built(DefineParts::One(one)) => !one.params.is_empty(),
            _ => false,
        };
        if function {
            proof
                .named
                .insert(d.label.clone(), vec![line_name(&d.label)]);
            if let Some(says) = stated.get(line_name(&d.label).as_str()) {
                proof
                    .header_equations
                    .insert(line_name(&d.label), (*says).clone());
            }
        }
    }
    let props: Vec<&Printed> = conclusion.iter().map(|c| &c.prop).collect();
    proof.sethoods = binders
        .iter()
        .filter_map(|b| match b {
            Binder::Fact { name, says, .. }
                if says
                    .constants()
                    .iter()
                    .any(|c| c.name == super::expr::IS_SET) =>
            {
                Some(Sethood {
                    name: name.clone(),
                    says: says.clone(),
                })
            }
            _ => None,
        })
        .collect();
    let decl_binders: Vec<super::doc::file::Binder> =
        super::statement::things_binder(&binders, &props)
            .into_iter()
            .chain(binders.iter().map(Binder::doc))
            .collect();
    let says = all_of(&props);
    // The names the statement wrote out, named again for the proof.
    // Only those the theorem's page writes: a file's other defines are its
    // other theorems'.
    let written: BTreeSet<String> = rec
        .page
        .entries()
        .flat_map(|(_, node)| node.names())
        .collect();
    for (name, body) in statement_terms(rec) {
        if !written.contains(&name) {
            continue;
        }
        let own = thm.defines.iter().position(|d| {
            d.line < thm.conclusion_line
                && matches!(
                    corpus::define_parts(&d.text),
                    Route::Built(DefineParts::One(ref one)) if one.name == name
                )
        });
        let named = match own {
            Some(d) => proof.define(d, 1),
            None => proof.define_outside(&name, &body),
        };
        if let Route::Declined(d) = named {
            return Route::Declined(d);
        }
    }
    if let Route::Declined(d) = proof.header_as_the_page_writes(&stated, &says) {
        return Route::Declined(d);
    }
    if let Route::Declined(d) = proof.assumed_requires(1) {
        return Route::Declined(d);
    }
    let top: Vec<usize> = (0..thm.steps.len())
        .filter(|&i| rec.places[i].is_none())
        .collect();
    if let Route::Declined(d) = proof.steps(&top, 1) {
        return Route::Declined(d);
    }
    // One term, one form: a square root or real power the lines in scope
    // put at least 0 in one place and not in another is reported, not
    // converted between.
    if let Some(root) = proof.writer.roots_written_both_ways() {
        return Route::no(format!(
            "{root} is written as Mathlib's real one in one place and the principal one in ℂ in another"
        ));
    }
    // What the theorem owes is its statement as Lean states it, whatever the
    // last step's lines let it write: |H| counted in ℕ∞ where only a step
    // shows H finite.
    let owed: Vec<Node> = conclusion.iter().map(|c| c.says.clone()).collect();
    let goal: Vec<Printed> = conclusion.iter().map(|c| c.prop.clone()).collect();
    let owing = Owing::Lean {
        nodes: Some(&owed),
        goal,
    };
    let closing = match proof.closing(top.last().copied(), owing) {
        Route::Built(c) => c,
        Route::Declined(d) => return Route::Declined(d),
    };
    proof.close(1, closing, thm.conclusion_line, Spot::Statement);
    // Every bound inside a formula is the record's (`part_bounds`): one the
    // writer asked of parts or a binder the checker read nowhere is a tree
    // the writer made for itself.
    if let Some(what) = proof.writer.part_misses.borrow().first() {
        return Route::no(format!(
            "the writer asked what {what} bound, which the checker read nowhere"
        ));
    }
    let decl = super::doc::file::Declaration {
        called: thm.called,
        name: snake(&thm.name),
        binders: decl_binders,
        says,
        proof: super::doc::file::DeclProof::Steps(Vec::new()),
    };
    // Each line of the file, from 1, and what it was written for: the
    // statement's lines, then each step's.
    let mut origins = Vec::new();
    for _ in decl.head().lines() {
        origins.push(Origin {
            line: origins.len() + 1,
            page_line: thm.line,
            spot: Spot::Statement,
        });
    }
    let mut steps = Vec::new();
    for line in proof.lines {
        let step = super::doc::file::Step {
            depth: line.depth,
            tactic: line.tactic,
        };
        for _ in step.text().lines() {
            origins.push(Origin {
                line: origins.len() + 1,
                ..line.origin.clone()
            });
        }
        steps.push(step);
    }
    Route::Built(WrittenFile {
        file: LeanFile {
            decl: super::doc::file::Declaration {
                proof: super::doc::file::DeclProof::Steps(steps),
                ..decl
            },
            origins,
        },
        rested: proof.rested,
    })
}

impl Proof<'_> {
    /// Each line of the header, and the goal, said as the page writes it,
    /// `change p * u = v at hH4`, where the statement writes out a name a
    /// define of it gives. The names stand in the proof from here on
    /// (`Tactic::Set`), and a step reads the line with them. `stated` is
    /// what each hypothesis says in the statement, by its name, and `goal`
    /// what the theorem concludes there.
    ///
    /// Only where the line with each value put for its name is the
    /// statement's own: of `let M = 2N + 1` in a line of fractions the
    /// statement writes 2·(N : ℚ) + 1 and the page's line (M : ℚ), which are
    /// one by moving a cast and not by computing, and the steps move it.
    fn header_as_the_page_writes(
        &mut self,
        stated: &BTreeMap<&str, &Printed>,
        goal: &Printed,
    ) -> Route<()> {
        let values = self.set_values();
        let named_in = |page: &Printed, written: &Printed| {
            let put = super::doc::forms::with_values(page, &values, values.len());
            page.text() != written.text()
                && substitution::written_alike(Some(put), Some(written.clone()))
        };
        let mut changed: Vec<(String, Printed)> = Vec::new();
        for (_, said) in hypothesis_sentences(self.thm, self.rec) {
            for s in said {
                let written = s.name.as_deref().and_then(|name| stated.get(name));
                let (Some(name), Some(written)) = (s.name, written) else {
                    continue;
                };
                let page = match self.writer.formula(&s.node) {
                    Route::Built(page) => page,
                    Route::Declined(d) => return Route::Declined(d),
                };
                if named_in(&page, written) {
                    changed.push((name, page));
                }
            }
        }
        // A function the header lets, p(t) = det(t·I − A).
        let by_name = CheckedTheorem {
            statement_written: IndexMap::new(),
            ..self.rec.clone()
        };
        let functions = match header_recursions(&mut self.writer, self.thm, &by_name) {
            Route::Built(b) => b,
            Route::Declined(d) => return Route::Declined(d),
        };
        for b in functions {
            let Binder::Fact { name, says, .. } = b else {
                continue;
            };
            let written = stated.get(name.as_str());
            if written.is_some_and(|written| named_in(&says, written)) {
                self.header_equations.insert(name.clone(), says.clone());
                changed.push((name, says));
            }
        }
        let mut concluded = Vec::new();
        for s in self.thm.stated().sentences() {
            let Some(node) = self.rec.page.get(&s) else {
                return Route::no(format!(
                    "{}, which the checker did not read",
                    s.text()
                ));
            };
            match self.writer.formula(node) {
                Route::Built(says) => concluded.push(says),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        let concluded = all_of(&concluded.iter().collect::<Vec<_>>());
        let goal = named_in(&concluded, goal).then_some((None, concluded));
        for (name, says) in &changed {
            for said in self.trees.values_mut().flatten() {
                if said.name.as_ref() == Some(name) {
                    said.says = Some(says.clone());
                }
            }
        }
        let line = self.thm.conclusion_line;
        let lines = changed.into_iter().map(|(name, says)| (Some(name), says));
        for (at, says) in lines.chain(goal) {
            let at = at.map(|name| {
                TacticArg::At(vec![super::doc::Location::Hypothesis(name)])
            });
            let args = iter::once(TacticArg::Term(says)).chain(at).collect();
            let change = super::tactics::call("change", args);
            self.push_at(1, change, line, Spot::Statement);
        }
        Route::Built(())
    }
}

/// The sentences of a statement as one, joined by `∧`, each bracketed
/// where it binds more loosely: what a theorem of several says.
fn all_of(props: &[&Printed]) -> Printed {
    let parts = props.iter().map(|p| (*p).clone()).collect();
    super::expr::joined(super::doc::Op::AND, parts, 36).unwrap_or_else(Printed::truth)
}

/// What proves a claim: a justification, and what the checker read of the
/// item it cites. A step has one, and so does each of its requires lines
/// and each line of a calculation that gives a reason of its own.
#[derive(Clone, Copy)]
struct Reason<'r> {
    just: &'r Justification,
    cited: Option<&'r Cited>,
}
