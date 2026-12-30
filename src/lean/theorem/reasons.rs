//! Proof methods: a step's reason: defines, methods, closing.

use crate::lean::names::HELD;
use std::iter;
use std::mem;
use std::slice;

use super::super::doc::forms::{differences, relation_type, FormDifference};
use super::super::doc::{forms, CountForm, LeanType, Location, Op, TermKind};
use super::super::expr::{letter_type_of, ELEMENT_OF_RING};
use super::super::templates::Num;
use super::super::{doc, tactics as t};
use super::*;
use crate::checker::record::{
    AlgebraMade, AppliedDomain, ElementMoved, EquationUsed, GroupMade, Inspection,
    MatricesCombined, OrderFact, Restated, RingMade, RowAndColumn, Side, SuppliedBy,
    TakenCase, TurnedOneByOne,
};
use crate::citing::finite::FiniteSets;
use crate::citing::{claimed_member, finite, ReadAtMember};
use crate::corpus;
use crate::corpus::{skeleton, DefineParts};
use crate::formula::grammar::{Grammar, RING_ELEMENT};
use crate::formula::notation_id::NotationId;
use crate::formula::page;
use crate::matching::{self, Meeting, Tree};
use crate::methods::matrix_algebra;
use crate::methods::pairs::Coordinate;
use crate::notations::{
    BY_CASES, CARDINALITY, COMPOSITION, CONJUNCTION, DISJUNCTION, FOR_ALL,
    GROUP_INVERSE, INTEGER_RANGE, JOINS, LOGICAL_NOT, MAP, MATRIX_PRODUCT, MEMBERSHIP,
    NUMERAL, ONE_BY_ONE_PRODUCT, SET_BUILDER,
};

/// A set of things taken by a property from one a cited equation lists in
/// full, {x ∈ E : P(x)} of E = {b₁, b₂} (`things_listed`).
struct ThingsListed {
    /// x, the letter the property is said of.
    letter: Node,
    /// P(x).
    property: Node,
    /// What E holds.
    members: super::super::expr::Members,
    /// The cited equation's proof, `hE`.
    listing: Printed,
    /// E's members as the equation lists them, b₁ and b₂.
    listed: Vec<Node>,
}

/// What an `algebra` step between matrices compares
/// (`Proof::matrices_combined`).
#[derive(Clone, Copy)]
enum Compared {
    /// Matrices, vectors among them, whose entries are of this type.
    Matrices(Num),
    /// Numbers of this type, some of which are 1 × 1 matrices, xᵀ·A·y.
    Numbers(Num),
}

impl Compared {
    /// The type the step's numbers are taken at.
    fn entries(self) -> Num {
        match self {
            Compared::Matrices(n) | Compared::Numbers(n) => n,
        }
    }
}

/// What a claim of an `algebra` step between matrices compares: matrices
/// where its left side is one, numbers where it is a number, in the type
/// both sides are in, so that 0 = xᵀ·y is not taken in the type of 0.
fn compared_in(claim: &Node, writer: &Writer) -> Route<Compared> {
    let [left, _] = claim.children() else {
        return Route::no("a claim of matrices that is no equation");
    };
    match writer.is_number(left) {
        true => super::super::algebra::carrier_of(writer, claim).map(Compared::Numbers),
        false => match writer.matrix_term(left) {
            Route::Built(Printed {
                ty: Some(LeanType::Matrix { entries, .. }),
                ..
            }) => Route::Built(Compared::Matrices(entries.num())),
            Route::Built(_) => Route::no("a side that is no matrix"),
            Route::Declined(d) => Route::Declined(d),
        },
    }
}

/// An `algebra` step between matrices as `Proof::combination` combines
/// it: the record's terms, and the equation they are combined into.
#[derive(Clone, Copy)]
struct Combined<'c> {
    made: &'c MatricesCombined,
    /// The step's claim, the equation the terms are combined into.
    claim: &'c Node,
    compared: Compared,
    /// The step divides by a number, each part of which a fact `hz` says
    /// is not 0.
    divided: bool,
}

/// `linear_combination (norm := …) sum`, closed as `closing` says.
fn combination_closed(closing: MatrixClosing, sum: Option<Printed>) -> Tactic {
    let mut args = vec![TacticArg::Setting {
        key: "norm",
        value: Box::new(closing.normalizer()),
    }];
    args.extend(sum.map(TacticArg::Term));
    t::call("linear_combination", args)
}

/// How an `algebra` step between matrices is closed once its cited
/// equations are combined (`Proof::matrices_combined`).
struct MatrixClosing {
    compared: Compared,
    /// The step divides by a number, each part of which a fact `hz` says
    /// is not 0.
    divided: bool,
    /// The facts `ht` that a 1 × 1 product met the other way round is the
    /// one held, which rewrite the normal form.
    turned_by: Vec<Printed>,
}

/// A `group algebra` step in Lean.
struct GroupStep {
    /// What stands before the proof: the cited equation under a name of its
    /// own, the names the step's defines give written out in it.
    before: Vec<Tactic>,
    proof: doc::Proof,
}

/// What a step cites besides lines, which it writes out in the lines.
struct Cites<'a> {
    defines: &'a [CitedDefine],
    headers: &'a [HeaderApplied],
}

/// A cited equation as a step uses it.
struct CitedEquation {
    /// What stands before the proof, as `GroupStep::before`.
    before: Vec<Tactic>,
    proof: Printed,
}

/// The bridge's tactic for an equation between two words of a group.
fn group_words() -> Tactic {
    Tactic::Call {
        tactic: doc::TacticRef::Bridge {
            module: BridgeModule::Groups,
            name: "group_words",
        },
        args: vec![],
    }
}

/// The bridge's theorem for how a line moves an element past another, and
/// the elements it is said of: the one that moves, the one it passes and,
/// where that is not left as it is or inverted, what is left.
fn moving_lemma(moved: &ElementMoved) -> (&'static str, Vec<&Node>) {
    let ElementMoved {
        mover,
        past,
        becomes,
        ..
    } = moved;
    if becomes.by_shape() == past.by_shape() {
        return ("LeanBridges.Groups.commuting", vec![mover, past]);
    }
    let inverted = |n: &Node, of: &Node| matches!((n.notation(), n.children()), (GROUP_INVERSE, [x]) if x.by_shape() == of.by_shape());
    if inverted(becomes, past) {
        return ("LeanBridges.Groups.inverting", vec![mover, past]);
    }
    match (mover.notation(), mover.children()) {
        (GROUP_INVERSE, [a]) => {
            ("LeanBridges.Groups.inverse_leaving", vec![a, past, becomes])
        }
        _ => ("LeanBridges.Groups.leaving", vec![mover, past, becomes]),
    }
}

impl MatrixClosing {
    /// The `norm` of the step's `linear_combination`: the bridge's
    /// `matrix_expand` or `one_by_one_expand` where the normal form needs
    /// nothing of the record; otherwise `matrix_normal`, the turned
    /// products rewritten as held, and what settles the rest: `module` or
    /// `ring1`, or of a step that divides, the bridge's `module_field` or
    /// `field`.
    fn normalizer(self) -> Tactic {
        let bridge = |name| Tactic::Call {
            tactic: doc::TacticRef::Bridge {
                name,
                module: BridgeModule::Matrices,
            },
            args: Vec::new(),
        };
        let settled = match (self.compared, self.divided) {
            (Compared::Matrices(_), false) if self.turned_by.is_empty() => {
                return bridge("matrix_expand")
            }
            (Compared::Numbers(_), false) if self.turned_by.is_empty() => {
                return bridge("one_by_one_expand")
            }
            (Compared::Matrices(_), false) => t::call("module", Vec::new()),
            (Compared::Numbers(_), false) => t::call("ring1", Vec::new()),
            (Compared::Matrices(_), true) => bridge("module_field"),
            (Compared::Numbers(_), true) => t::call("field", Vec::new()),
        };
        let mut steps = vec![bridge("matrix_normal")];
        if !self.turned_by.is_empty() {
            steps.push(t::call("rw", vec![t::rules(self.turned_by)]));
        }
        steps.push(settled);
        Tactic::Group(Box::new(Tactic::Seq(steps)))
    }
}

/// `have ht1 : entry (yᵀ * x) 1 1 = entry (xᵀ * y) 1 1`: a 1 × 1 product as
/// the step met it is the product as it is held, its transpose
/// (`TurnedOneByOne`), in `at`. Each product is grouped on the right, as
/// `matrix_normal` leaves it, so that the fact rewrites it there. It is
/// shown by taking the transpose of the one met (`entry_transpose_one`) and
/// pushing it to the letters: `Matrix.transpose_mul`,
/// `Matrix.transpose_transpose` and `Matrix.mul_assoc` make it the one
/// held.
fn turned_have(
    name: &str,
    turned: &TurnedOneByOne,
    at: Num,
    writer: &Writer,
) -> Route<Tactic> {
    let g = writer.grammar;
    let met = word_atoms(&turned.met);
    let held = word_atoms(&turned.held);
    let (Some(met_number), Some(held_number), Some(met_matrix)) = (
        grouped_right(&met, ONE_BY_ONE_PRODUCT, g),
        grouped_right(&held, ONE_BY_ONE_PRODUCT, g),
        grouped_right(&met, MATRIX_PRODUCT, g),
    ) else {
        return Route::no("a turned 1 × 1 product of fewer than two matrices");
    };
    let (met_number, held_number, met_matrix) = match (
        writer.number(&met_number, at),
        writer.number(&held_number, at),
        writer.matrix_term(&met_matrix),
    ) {
        (Route::Built(a), Route::Built(b), Route::Built(m)) => (a, b, m),
        (Route::Declined(d), _, _)
        | (_, Route::Declined(d), _)
        | (_, _, Route::Declined(d)) => return Route::Declined(d),
    };
    let transposed = Printed::applied(
        "LeanBridges.Matrices.entry_transpose_one",
        doc::Source::Bridge(BridgeModule::Matrices),
        vec![met_matrix],
        LeanType::Prop,
    );
    let pushed = [
        "Matrix.transpose_mul",
        "Matrix.transpose_transpose",
        "Matrix.mul_assoc",
    ]
    .into_iter()
    .map(t::lemma)
    .collect();
    let proof = Tactic::Seq(vec![
        t::call("rw", vec![TacticArg::Rules(vec![t::backwards(transposed)])]),
        t::call("simp", vec![TacticArg::Only, t::rules(pushed)]),
    ]);
    Route::Built(Tactic::Have {
        name: name.to_string(),
        says: Printed::infix(Op::EQUALS, met_number, held_number, LeanType::Prop),
        proof: Box::new(doc::Proof::By(proof)),
    })
}

/// The matrices of a product the record builds, left to right: through
/// the matrix product and the 1 × 1 product, which join them
/// (`OneByOneRead`), each other term one matrix.
fn word_atoms(node: &Node) -> Vec<Node> {
    match (node.notation(), node.children()) {
        (MATRIX_PRODUCT | ONE_BY_ONE_PRODUCT, [a, b]) => {
            let mut out = word_atoms(a);
            out.extend(word_atoms(b));
            out
        }
        _ => vec![node.clone()],
    }
}

/// The product of `atoms` grouped on the right, a·(b·c), the outer product
/// by `outer` and those inside it by the matrix product. None of fewer
/// than two.
fn grouped_right(atoms: &[Node], outer: NotationId, g: &Grammar) -> Option<Node> {
    let (first, rest) = atoms.split_first()?;
    let (last, between) = rest.split_last()?;
    let inner = between.iter().rev().fold(last.clone(), |acc, a| {
        page::made_by_name(g, MATRIX_PRODUCT, vec![a.clone(), acc])
    });
    Some(page::made_by_name(g, outer, vec![first.clone(), inner]))
}

/// The number a 1 × 1 matrix is, `LeanBridges.Matrices.entry m 1 1`, of
/// type `n`.
fn one_entry(m: Printed, n: Num) -> Printed {
    let one = || Printed::numeral("1", LeanType::Num(Num::Int));
    Printed::applied(
        "LeanBridges.Matrices.entry",
        doc::Source::Bridge(BridgeModule::Matrices),
        vec![m, one(), one()],
        LeanType::Num(n),
    )
}

/// `congrArg (fun Y => body) h`, Y of type `y_ty`: the equation `h` with
/// `body` applied to both its sides.
fn congruence_in_y(y_ty: LeanType, body: Printed, h: Printed) -> Printed {
    let lambda = Printed {
        kind: doc::TermKind::Quantified {
            quant: doc::term::Quant::Fun,
            letter: "Y".to_string(),
            letter_ty: y_ty,
            guard: None,
            body: Box::new(body),
            bounded: false,
        },
        ty: None,
    };
    Printed::applied(
        "congrArg",
        doc::Source::Core,
        vec![lambda, h],
        LeanType::Prop,
    )
}

/// `congrArg (fun Y => Matrix.transpose Y) h`: the cited equation
/// `cited`, proved by `h`, transposed, as the record takes it
/// (`MatrixCombined::transposed`).
fn transposed_equation(cited: &Node, h: Printed, writer: &Writer) -> Route<Printed> {
    let y_ty = match cited.children().first().map(|s| writer.matrix_term(s)) {
        Some(Route::Built(Printed { ty: Some(ty), .. })) => ty,
        Some(Route::Declined(d)) => return Route::Declined(d),
        _ => return Route::no("a cited side of no type"),
    };
    let Some(body) = super::super::expr::transposed(Printed::letter("Y", y_ty.clone()))
    else {
        return Route::no("a cited side that is no matrix");
    };
    Route::Built(congruence_in_y(y_ty, body, h))
}

/// A cited equation between matrices as the record takes it into a number
/// in a claim of numbers (`MatrixCombined::into_number`).
struct TakenIntoNumber<'t> {
    /// The cited equation.
    cited: &'t Node,
    /// Whether it is transposed first (`MatrixCombined::transposed`).
    transposed: bool,
    /// The row on its left and the column on its right.
    between: &'t RowAndColumn,
    /// The type of the claim's numbers.
    entries: Num,
}

impl TakenIntoNumber<'_> {
    /// `congrArg (fun Y => entry (M * Y * N) 1 1) h`, Yᵀ for Y where the
    /// equation is transposed, M or N left out where the record has none:
    /// the cited equation, proved by `h`, as the equation of numbers it is
    /// taken into.
    fn equation(&self, h: Printed, writer: &Writer) -> Route<Printed> {
        let y_ty = match self.cited.children().first().map(|s| writer.matrix_term(s)) {
            Some(Route::Built(Printed { ty: Some(ty), .. })) => ty,
            Some(Route::Declined(d)) => return Route::Declined(d),
            _ => return Route::no("a cited side of no type"),
        };
        let y = Printed::letter("Y", y_ty.clone());
        let mut body = match self.transposed {
            false => y,
            true => match super::super::expr::transposed(y) {
                Some(turned) => turned,
                None => return Route::no("a cited side that is no matrix"),
            },
        };
        if let Some(row) = &self.between.row {
            let m = match writer.matrix_term(row) {
                Route::Built(m) => m,
                Route::Declined(d) => return Route::Declined(d),
            };
            body = Printed::infix(Op::TIMES, m, body, LeanType::Prop);
        }
        if let Some(column) = &self.between.column {
            let n = match writer.matrix_term(column) {
                Route::Built(n) => n,
                Route::Declined(d) => return Route::Declined(d),
            };
            body = Printed::infix(Op::TIMES, body, n, LeanType::Prop);
        }
        Route::Built(congruence_in_y(y_ty, one_entry(body, self.entries), h))
    }
}

impl<'a> Proof<'a> {
    /// Whether the define of that label gives its value by cases, as the
    /// page reads its line (the `by-cases` notation).
    /// For each matrix the reason's cited defines write entry by entry
    /// (`Shapes::entrywise`), the rewrite of its entry where the step
    /// applies it, `LeanBridges.Matrices.entry_ofEntries _ hx hy`: hx and
    /// hy the proofs that the row and the column are in their ranges, from
    /// where the record found each (`domains_read`), in the order the
    /// entry writes them. None where the reason cites no such define.
    pub(super) fn entries_put(
        &self,
        just: &Justification,
    ) -> Route<Vec<super::super::doc::Rule>> {
        let mut out = Vec::new();
        for label in &just.refs {
            let Some(d) = self.thm.defines.iter().find(|d| d.label == *label) else {
                continue;
            };
            let Route::Built(DefineParts::One(def)) = corpus::define_parts(&d.text)
            else {
                continue;
            };
            if !self.rec.shapes.entrywise.contains(&def.name) {
                continue;
            }
            let indices: Vec<&AppliedDomain> = self
                .rec
                .domains_read
                .get(&just.line)
                .map(|all| all.iter().filter(|a| a.define() == Some(label)).collect())
                .unwrap_or_default();
            for pair in indices.chunks(2) {
                let [row, column] = pair else {
                    return Route::no(
                        "an entry of a matrix a define writes, of one index",
                    );
                };
                let (row, column) = match (
                    self.domain_proof(row, None),
                    self.domain_proof(column, None),
                ) {
                    (Route::Built(r), Route::Built(c)) => (r, c),
                    (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                        return Route::Declined(d)
                    }
                };
                let rewrite = super::terms::hyp_applied(
                    "LeanBridges.Matrices.entry_ofEntries",
                    vec![super::terms::elided_term(), row, column],
                );
                out.push(t::forwards(rewrite));
            }
        }
        Route::Built(out)
    }

    pub(super) fn define_by_cases(&self, label: &str) -> bool {
        let Some(d) = self.thm.defines.iter().find(|d| d.label == label) else {
            return false;
        };
        self.rec
            .page
            .entries()
            .filter(|(key, _)| key.line == d.line)
            .any(|(_, n)| n.walk().iter().any(|m| m.notation() == BY_CASES))
    }

    /// The recursion a step cites by its label, the header's or one the
    /// proof lets, whose hypotheses are written alike; None for a citation
    /// of any other define.
    pub(super) fn recursion_cited(
        &self,
        just: &Justification,
    ) -> Option<CitedRecursion> {
        let label = just.defined.as_deref()?;
        let d = self.thm.defines.iter().find(|d| d.label == label)?;
        match corpus::define_parts(&d.text) {
            Route::Built(DefineParts::Recursion(rule)) => Some(CitedRecursion {
                by_cases: rule
                    .rules
                    .iter()
                    .map(|r| {
                        rule_tree(&r.rule, d, self.rec).is_some_and(|tree| {
                            tree.walk().iter().any(|m| m.notation() == BY_CASES)
                        })
                    })
                    .collect(),
                rule,
                hypothesis: line_name(&d.label),
            }),
            _ => None,
        }
    }

    /// The rewrites that take a recursion's step rule by cases to the case
    /// the checker took at the step on `line` (`CheckedTheorem::define_cases`),
    /// each condition as `case_conditions` proves it. The rule is that of the
    /// sequence `name`, of the recursion whose hypothesis is `hyp`.
    pub(super) fn recursion_case(
        &self,
        line: usize,
        hyp: &str,
        name: &str,
    ) -> Route<Vec<Tactic>> {
        let Some(taken) = self.rec.define_cases.get(&line) else {
            return Route::no("a recursion's case the checker did not record");
        };
        let stated = self
            .define_stated(hyp)
            .and_then(|stated| sequence_rule(stated, name))
            .map_or_else(Vec::new, conditions_stated);
        self.case_conditions(taken, &stated).map(|conditions| {
            conditions
                .into_iter()
                .map(|c| t::call("rw", vec![t::rules(vec![c]), t::at_h(false)]))
                .collect()
        })
    }

    /// A claim that a term of a wider type is an integer, a rational or a
    /// real, (A + B) − B ∈ ℚ of reals or √b + 1 ∈ ℝ of a square root in ℂ,
    /// where some part of it a line the step names says is in that type, as
    /// the check found it (`integer_line`): the term written there, that
    /// part the number the line gives, as Lean's witness. A citation of an item over ℚ gives such a
    /// claim nothing, as of rationals it holds by their type.
    pub(super) fn member_by_integers(
        &self,
        node: &Node,
    ) -> Option<super::super::doc::Proof> {
        let [term, set] = node.children() else {
            return None;
        };
        if node.notation() != MEMBERSHIP {
            return None;
        }
        // The type the term is said to be in, and the type its parts are
        // said to be in, where Lean states the claim as the number of that
        // type the wider term is: ℕ₀ is said of an integer, its parts
        // integers.
        let (claimed, ty) = match self.writer.member_form(term, set).built()? {
            MemberForm::Witness(System::Type(
                t @ (Num::Int | Num::Rat | Num::Real),
            )) => (t, t),
            MemberForm::Witness(System::NonNegative) => (Num::Nat, Num::Int),
            _ => return None,
        };
        // The whole term put in a range by a line the step names, f(a) ∈
        // {0, …, p − 1}: the range's integer is the claim's witness, with its
        // equation, `⟨Classical.choose h, (Classical.choose_spec h).1⟩`. A
        // line saying the term is in the claim's own system is the claim.
        if claimed == ty {
            if let Some(said) = self
                .integer_line(term, ty)
                .filter(|s| matches!(s.beside, Beside::Range))
            {
                return Some(super::super::doc::Proof::Term(
                    super::super::expr::anonymous(vec![
                        said.chosen(ty),
                        said.equation(),
                    ]),
                ));
            }
        }
        let mut writer = self.writer.with_letters(self.writer.letters.clone());
        let mut lines = Vec::new();
        // The parts within the term: the term itself is what the step
        // claims, and a letter of the type said is in it already; a letter
        // of a wider type, A ∈ ℝ, may be said an integer.
        for part in term.walk() {
            let typed = part.is_name()
                && writer.carrier(&part).built().is_some_and(|c| c <= ty);
            if typed || part.notation() == NUMERAL || part.spelt_alike(term) {
                continue;
            }
            if let Some(said) = self.integer_line(&part, ty) {
                let line = said.proof;
                if lines.contains(&line) {
                    continue;
                }
                writer.integers.push(super::super::expr::SaidInteger {
                    term: part.clone(),
                    proof: line.clone(),
                    ty,
                    value: None,
                    slot_only: false,
                    back: None,
                });
                lines.push(line);
            }
        }
        if lines.is_empty() {
            return None;
        }
        let witness = writer.number_fixed(term, ty).built()?;
        let rules: Vec<super::super::doc::Rule> = lines
            .iter()
            .map(|line| {
                t::forwards(Printed::applied(
                    "Classical.choose_spec",
                    super::super::doc::Source::Core,
                    vec![line.clone()],
                    super::super::doc::LeanType::Prop,
                ))
            })
            .collect();
        // The witness is the term written with the named integers, so their
        // equations put in leave the two sides one.
        let equal = super::super::tactics::by_term(super::super::doc::Proof::By(
            specs_then(&rules),
        ));
        let parts = match claimed {
            // In ℕ₀: the integer, beside its being at least 0, by the
            // said-once walk's reason for the term (`nonneg_by`).
            Num::Nat => {
                let order = self.said_nonneg(term)?;
                vec![witness, order, equal]
            }
            _ => vec![witness, equal],
        };
        let shown = Tactic::Exact(super::super::expr::anonymous(parts));
        Some(super::super::doc::Proof::By(Tactic::Group(Box::new(shown))))
    }

    pub(super) fn proof_by_reason(
        &self,
        reason: Reason,
        k: usize,
        node: &Node,
    ) -> Route<super::super::doc::Proof> {
        // A restate step, or a requires line of lines alone, whose claim the
        // checker found a line states (`restated`): that line, met as a
        // whole before any "for all" of the claim is taken apart.
        if matches!(
            reason.just.head,
            Head::Method(Method::Restate) | Head::Lines
        ) {
            if let Some(proof) = self.restated_proof(reason.just, k, node) {
                return Route::Built(proof);
            }
        }
        match &reason.just.head {
            // A rule of a symbol given by recursion is its lemma beside the
            // function its define's module chooses.
            Head::Item { .. } => match self.cited_symbol(reason) {
                Some(symbol) => self.symbol_clause(reason.just.line, node, symbol),
                None => self.citation(reason, k, node),
            },
            Head::Method(m) => {
                // A claim said of every member of a set is proved of one,
                // taken as the method's letter, where the checker read it at
                // one (`CheckedTheorem::at_member`), and whole otherwise.
                let at_member = self.rec.at_member.contains_key(&reason.just.line);
                let (intros, body, writer) = match at_member {
                    false => (
                        Vec::new(),
                        node,
                        self.writer.with_letters(self.writer.letters.clone()),
                    ),
                    true => self.peel(node),
                };
                let opened = !intros.is_empty();
                if opened {
                    *self.intros_now.borrow_mut() = intros.clone();
                }
                let proof = self.method_proof(reason, *m, k, body, None, &writer);
                if opened {
                    self.intros_now.borrow_mut().clear();
                }
                let proof = match proof {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let before = self.counts_to_integers(*m, reason.just);
                let proof = match before.is_empty() {
                    true => proof,
                    false => doc::Proof::By(Tactic::Seq(
                        before.into_iter().chain([tactic_of(&proof)]).collect(),
                    )),
                };
                Route::Built(with_intros(&intros, proof))
            }
            // A step citing a define claims its equation, which Lean's `set`
            // put in scope under the define's label.
            Head::Define => match self.recursion_cited(reason.just) {
                // A rule said for every n, F(n + 1) = 2F(n): said of one n.
                Some(r) => {
                    let (intros, _, writer) = self.peel(node);
                    // The claim's member, where it is said of every one.
                    let member = match (
                        claimed_member(node, self.writer.grammar),
                        &intros[..],
                    ) {
                        (Some(ReadAtMember { member, .. }), [_, h]) => {
                            match cited_lines::member_fact(&member, h, &self.writer) {
                                Route::Built(p) => Some(p),
                                Route::Declined(d) => return Route::Declined(d),
                            }
                        }
                        _ => None,
                    };
                    self.recursion_clause(&r, reason.just.line, member, &writer)
                        .map(|clause| match intros.is_empty() {
                            true => clause,
                            false => doc::Proof::By(Tactic::Seq(vec![
                                Tactic::Intro(intros.clone()),
                                tactic_of(&clause),
                            ])),
                        })
                }
                // A function the header lets by its value: its equation
                // put in, f(a) its value at a, and the claim closed, as it
                // stands where the checker met the claim's sides with the
                // value read out (`define_links`), and once worked out
                // where it recorded arithmetic left. Not of a value by cases,
                // whose case the record does not say, nor of a claim "for
                // all", where the equation's condition, its argument in the
                // function's domain, is to be shown of the claim's letter
                // and `omega` does not show it.
                None => match self.header_function_cited(reason.just) {
                    // A function the header lets by cases on a domain: its
                    // equation at the argument the cited line puts in the
                    // domain (`domains_read`), `hD1 _ h`, and the case the
                    // checker took (`define_cases`).
                    Some(hyp)
                        if reason
                            .just
                            .defined
                            .as_deref()
                            .is_some_and(|l| self.define_by_cases(l))
                            && self
                                .rec
                                .define_cases
                                .contains_key(&reason.just.line) =>
                    {
                        let taken = &self.rec.define_cases[&reason.just.line];
                        let equation = self.header_equation(&hyp, reason.just.line);
                        match (equation, self.conditions_put(taken, &hyp)) {
                            (Route::Built(equation), Route::Built(conditions)) => {
                                let mut rules = vec![t::forwards(equation)];
                                rules.extend(conditions);
                                let alone = taken
                                    .meeting
                                    .as_ref()
                                    .is_some_and(Meeting::renamed_only);
                                Route::Built(doc::Proof::By(simp_unfolded(
                                    rules,
                                    alone,
                                    node.notation() == FOR_ALL,
                                )))
                            }
                            _ => Route::Built(header_ways(&hyp)),
                        }
                    }
                    Some(hyp)
                        if self.rec.define_links.contains_key(&reason.just.line)
                            && !reason
                                .just
                                .defined
                                .as_deref()
                                .is_some_and(|l| self.define_by_cases(l))
                            && node.notation() != FOR_ALL =>
                    {
                        let met = &self.rec.define_links[&reason.just.line];
                        let cast = self.writer.formula(node).built().is_some_and(|c| {
                            match &bare_term(&c).kind {
                                TermKind::Infix { lhs, rhs, .. } => {
                                    self.unfolds_to_casts(lhs, rhs)
                                }
                                _ => false,
                            }
                        });
                        let alone =
                            met.as_ref().is_some_and(Meeting::renamed_or_read_out)
                                && !cast;
                        self.define_rule(&hyp, reason.just.line).map(|rule| {
                            doc::Proof::By(simp_unfolded(
                                vec![t::forwards(rule)],
                                alone,
                                false,
                            ))
                        })
                    }
                    // A claim "for all" of a header's function: its equation
                    // at the member, where the record says what puts the
                    // member in the domain (`domains_read`).
                    Some(hyp)
                        if node.notation() == FOR_ALL
                            && !reason
                                .just
                                .defined
                                .as_deref()
                                .is_some_and(|l| self.define_by_cases(l)) =>
                    {
                        match self.for_all_by_header(&hyp, node, reason.just.line) {
                            Route::Built(p) => Route::Built(p),
                            Route::Declined(_) => Route::Built(header_ways(&hyp)),
                        }
                    }
                    Some(hyp) => Route::Built(header_ways(&hyp)),
                    // A define of the proof's, its equation under the
                    // define's label: unfolded, as a calculation row
                    // citing it is, L(k) = N(k)/10^k of L's `set`.
                    None => {
                        let unfold: Vec<String> = reason
                            .just
                            .refs
                            .iter()
                            .filter(|r| self.thm.defines.iter().any(|d| d.label == **r))
                            .filter_map(|r| self.named.get(r).and_then(|n| n.first()))
                            .cloned()
                            .collect();
                        // The claim's sides as the checker met them with the
                        // defines read out (`define_links`).
                        let met = self.rec.define_links.get(&reason.just.line);
                        // A define by cases, `h(i) = g(i) if i ≤ j, else p`,
                        // whose case the cited lines show: what the record
                        // says of its sides does not say which case holds.
                        let by_cases = reason.just.refs.iter().any(|r| {
                            self.thm.defines.iter().any(|d| d.label == *r)
                                && self.define_by_cases(r)
                        });
                        if let (Some(met), false, false) =
                            (met, unfold.is_empty(), by_cases)
                        {
                            if unfold.iter().any(|d| self.folded_since(d)) {
                                if let Route::Built(rfl) = self.sides_by_computing(node)
                                {
                                    return Route::Built(rfl);
                                }
                            }
                            let cast = match self.writer.formula(node) {
                                Route::Built(claim) => match &claim.kind {
                                    super::super::doc::TermKind::Infix {
                                        lhs,
                                        rhs,
                                        ..
                                    } => self.unfolds_to_casts(lhs, rhs),
                                    _ => false,
                                },
                                Route::Declined(_) => false,
                            };
                            let alone =
                                met.as_ref().is_some_and(Meeting::renamed_or_read_out);
                            let mut rules: Vec<super::super::doc::Rule> =
                                unfold.iter().map(|d| t::forwards(t::hyp(d))).collect();
                            match self.entries_put(reason.just) {
                                Route::Built(entries) => rules.extend(entries),
                                Route::Declined(d) => return Route::Declined(d),
                            }
                            return Route::Built(doc::Proof::By(simp_unfolded(
                                rules,
                                alone && !cast,
                                node.notation() == FOR_ALL,
                            )));
                        }
                        // A define by cases at the case the checker took
                        // (`define_cases`): each condition it passed put by
                        // the line that says it, `if_pos` where it holds and
                        // `if_neg` where it fails, and the case's value met
                        // with the other side as the record met them.
                        if let (Some(taken), false, true) = (
                            self.rec.define_cases.get(&reason.just.line),
                            unfold.is_empty(),
                            by_cases,
                        ) {
                            let cased = reason
                                .just
                                .refs
                                .iter()
                                .find(|r| self.define_by_cases(r))
                                .and_then(|r| self.named.get(r))
                                .and_then(|names| names.first());
                            let conditions = match cased {
                                Some(hyp) => self.conditions_put(taken, hyp),
                                None => {
                                    Route::no("a define by cases Lean does not name")
                                }
                            };
                            if let Route::Built(conditions) = conditions {
                                let alone = taken
                                    .meeting
                                    .as_ref()
                                    .is_some_and(Meeting::renamed_only);
                                let mut rules: Vec<super::super::doc::Rule> = unfold
                                    .iter()
                                    .map(|d| t::forwards(t::hyp(d)))
                                    .collect();
                                match self.entries_put(reason.just) {
                                    Route::Built(entries) => rules.extend(entries),
                                    Route::Declined(d) => return Route::Declined(d),
                                }
                                rules.extend(conditions);
                                return Route::Built(doc::Proof::By(simp_unfolded(
                                    rules,
                                    alone,
                                    node.notation() == FOR_ALL,
                                )));
                            }
                        }
                        // A define Lean writes out in place, a function's
                        // value at its argument, leaves the two sides alike,
                        // a bound letter as any other: `rfl`.
                        if let Route::Built(claim) = self.writer.formula(node) {
                            if let super::super::doc::TermKind::Infix { op, lhs, rhs } =
                                &bare_term(&claim).kind
                            {
                                let alike = |t: &Printed| {
                                    forms::bound_renamed(bare_term(t)).untyped()
                                };
                                if op.symbol == "=" && alike(lhs) == alike(rhs) {
                                    return Route::Built(doc::Proof::Term(
                                        Printed::constant(
                                            "rfl",
                                            super::super::doc::Source::Core,
                                            super::super::doc::LeanType::Prop,
                                        ),
                                    ));
                                }
                            }
                        }
                        // The same of every member of a set, under the
                        // claim's binder.
                        if node.notation() == FOR_ALL {
                            let (intros, body, inner) = self.peel(node);
                            let sides = inner.formula(body).built();
                            let alike = sides.as_ref().is_some_and(|c| {
                                matches!(&bare_term(c).kind,
                                    TermKind::Infix { op, lhs, rhs } if op.symbol == "="
                                        && bare_term(lhs).untyped()
                                            == bare_term(rhs).untyped())
                            });
                            if alike {
                                let rfl = doc::Proof::By(Tactic::Exact(t::hyp("rfl")));
                                return Route::Built(after_intros(&intros, rfl));
                            }
                        }
                        if unfold.is_empty() {
                            return Route::no(
                                "a define step Lean writes with two sides apart",
                            );
                        }
                        let why = match by_cases {
                            true => ListReason::DefineByCases,
                            false => ListReason::DefineSides,
                        };
                        ways_proof(why, unfolded(&unfold))
                    }
                },
            },
            // One manipulation of a line: linear arithmetic on the line the
            // checker found it made from (`orders`).
            Head::Manipulation(_) => {
                self.order_proof(reason.just.line, k, node, &self.writer)
            }
            // A requires line's lines: the fact is what they say, or
            // follows from it by arithmetic.
            // A fact a line says of every member, taken at the member the
            // record names (`SuppliedBy::Through`): `h2 x` of `for all x ∈
            // ℝ, 1 + x² > 0` at a block's x.
            // A membership of ℕ₀ or ℕ they give, `gcd(s, w)² ∈ ℕ: from 1`,
            // by the said-once walk over them (`member_bound`).
            Head::Lines => match self.rec.restated.get(&reason.just.line) {
                Some(Restated::Lines(by @ SuppliedBy::Through { .. })) => {
                    let wanted = match self.writer.formula(node) {
                        Route::Built(w) => w,
                        Route::Declined(d) => return Route::Declined(d),
                    };
                    self.supplied_proof(by, &wanted, None).map(doc::Proof::Term)
                }
                _ => match self.member_bound(reason.just, node, &self.writer) {
                    Some(p) => Route::Built(doc::Proof::Term(p)),
                    None => Route::no("a requires line its lines give no bound for"),
                },
            },
        }
    }

    /// A step that computes by a ring or an order, which ℕ∞ is not, takes
    /// each line it cites that counts a finite set in ℕ∞ as an equation or
    /// an order of integers, in the step's own proof: `A.encard = n` as
    /// `(A.ncard : ℤ) = n`, as the step's own claim counts the set, proved
    /// from the line as any other step's is (`counted_between`). Any other
    /// step meets its lines as they are written.
    pub(super) fn counts_to_integers(
        &self,
        m: Method,
        just: &Justification,
    ) -> Vec<Tactic> {
        if !matches!(
            m,
            Method::Algebra | Method::Arithmetic | Method::Inequalities
        ) {
            return Vec::new();
        }
        let mut out = Vec::new();
        for cited in self.cited_parts(&just.refs) {
            let (Some(says), TermKind::Letter(name)) = (&cited.says, &cited.proof.kind)
            else {
                continue;
            };
            if !says.has_count(CountForm::Extended) {
                continue;
            }
            let Route::Built(wanted) = self.writer.formula(&cited.node) else {
                continue;
            };
            if wanted.has_count(CountForm::Extended) {
                continue;
            }
            if let Some(proof) =
                self.counted_between(&cited.proof, says, &wanted, &[&cited.node])
            {
                // Bracketed, as a proof opening `by` would otherwise take
                // the tactics after it for its own.
                out.push(Tactic::Group(Box::new(Tactic::Replace {
                    name: name.clone(),
                    says: wanted,
                    proof: Box::new(doc::Proof::Term(proof)),
                })));
            }
        }
        out
    }

    /// A claim's outer "for all" taken off: the names its letter and its
    /// guard are introduced by, the body, and the letters in scope with the
    /// claim's own added.
    pub(super) fn peel<'n>(
        &self,
        node: &'n Node,
    ) -> (Vec<String>, &'n Node, Writer<'a>) {
        let mut writer = self.writer.with_letters(self.writer.letters.clone());
        let mut intros = Vec::new();
        let mut body = node;
        // The claim's outer binder, as the checker takes it off
        // (`CheckedTheorem::at_member`), and no other.
        if body.notation() == FOR_ALL {
            let [letter, set, inner] = body.children() else {
                return (intros, body, writer);
            };
            let name = super::super::names::letter(&letter.text());
            // Over a range, a number system or another set of numbers, [0,
            // 1]: the letter of the numbers' type, and where the type does
            // not say it, the fact that it is in the set. Over a set of
            // things, sets or a group's elements, a member of their type,
            // and the fact.
            let ty = if set.notation() == INTEGER_RANGE {
                writer.introduce(
                    &letter.text(),
                    super::super::expr::range_letter_system(set),
                );
                None
            } else {
                match (
                    super::super::expr::system_of(set),
                    self.writer.set_members(set),
                ) {
                    (Some(s), _) => {
                        writer.introduce(&letter.text(), s);
                        None
                    }
                    (None, Some(super::super::expr::Members::Numbers(n))) => {
                        Some(LetterType::Number(n))
                    }
                    (None, Some(m)) => Some(LetterType::Member(m)),
                    (None, None) => return (intros, body, writer),
                }
            };
            let guarded = !super::super::expr::whole_type(set);
            if let Some(ty) = ty {
                writer.letters.insert(letter.text().to_string(), ty);
                writer.wholes.shift_remove(&*letter.text());
            }
            intros.push(name.clone());
            if guarded {
                intros.push(format!("h_{name}"));
            }
            body = inner;
        }
        (intros, body, writer)
    }

    /// A claim that two pairs are equal or differ, by a method that decides
    /// pairs coordinate by coordinate (`METHODS.md`, Pairs): equal by both
    /// coordinates' equations, `Prod.ext (show a = c by …) (show b = d by
    /// …)`; apart at the coordinate the checker found them apart at
    /// (`CheckedTheorem::pairs_apart`), `fun h => (show a ≠ c by …)
    /// (congrArg Prod.fst h)`. Each coordinate's claim is proved as the
    /// method proves a claim of numbers. None where the claim is no
    /// relation between two pairs.
    /// How the `algebra` claim whose reason is on `line` is made of the
    /// lines it cites, as the checker recorded it
    /// (`CheckedTheorem::combinations`): of two pairs compared, the claim
    /// at coordinate `at`.
    fn algebra_made(&self, line: usize, at: Option<Coordinate>) -> Route<&AlgebraMade> {
        let Some(made) = self.rec.combinations.get(&line) else {
            return Route::no("an algebra claim the checker recorded no making of");
        };
        match (made, at) {
            (AlgebraMade::Pairs(each), Some(at)) => {
                match each.iter().find(|(c, _)| *c == at) {
                    Some((_, one)) => Route::Built(one),
                    None => Route::no("a coordinate the checker recorded no making at"),
                }
            }
            (AlgebraMade::Pairs(_), None) => {
                Route::no("two pairs compared as one claim")
            }
            (one, None) => Route::Built(one),
            (_, Some(_)) => {
                Route::no("a coordinate of a claim the checker recorded whole")
            }
        }
    }

    /// Where an `algebra` step's claim and lines write powers to whole
    /// exponents both ways, `a ^ e` of an integer e and `a ^ e.toNat`: each
    /// integer power to an exponent the record shows at least 0 written the
    /// natural way, `have n1 := h; simp only [parley_zpow_toNat (n := e) (h
    /// := q)] at n1 ⊢`, and each line so written cited by its new name.
    /// Empty where they write them one way.
    fn natural_powers_in_algebra(
        &self,
        claim: &Node,
        cited: &mut [super::super::algebra::Cited],
        writer: &Writer,
    ) -> Vec<Tactic> {
        let written = |n: &Node| writer.formula(n).built();
        let Some(goal) = written(claim) else {
            return Vec::new();
        };
        let lines: Vec<Option<Printed>> =
            cited.iter().map(|c| written(&c.node)).collect();
        if !iter::once(&goal)
            .chain(lines.iter().flatten())
            .any(Printed::has_to_nat)
        {
            return Vec::new();
        }
        let pages: Vec<&Node> = iter::once(claim)
            .chain(cited.iter().map(|c| &c.node))
            .collect();
        let whole = self.exponents_whole_in(&pages, &[]);
        let rules_of = |p: &Printed| -> Vec<super::super::doc::Rule> {
            let integer = forms::integer_exponents(p);
            whole
                .iter()
                .filter(|w| integer.iter().any(|e| forms::alike(e, &w.exponent)))
                .map(natural_power)
                .collect()
        };
        let mut out = Vec::new();
        for (k, (c, line)) in cited.iter_mut().zip(&lines).enumerate() {
            let rules = line.as_ref().map(rules_of).unwrap_or_default();
            if rules.is_empty() {
                continue;
            }
            let name = format!("n{}", k + 1);
            out.push(Tactic::Name {
                name: name.clone(),
                term: c.proof.clone(),
            });
            let at = Location::Hypothesis(name.clone());
            out.push(t::simp_only(
                false,
                None,
                rules,
                Some(TacticArg::At(vec![at])),
            ));
            c.proof = t::hyp(&name);
        }
        let rules = rules_of(&goal);
        if !rules.is_empty() {
            out.push(t::simp_only(false, None, rules, None));
        }
        out
    }

    /// A line an `algebra` claim is made of, where the checker found it
    /// (`OrderFact`), as Lean states it: a sentence or part of a line as
    /// its tree holds it, the defines Lean writes out written out
    /// (`put_into_line`); any other fact as an order step adds it.
    fn algebra_fact(
        &self,
        fact: &OrderFact,
        writer: &Writer,
    ) -> Route<super::super::algebra::Cited> {
        if let OrderFact::Line(at) = fact {
            return self.put_into_line(at);
        }
        self.order_fact(fact, writer)
            .map(|f| super::super::algebra::Cited {
                node: f.node,
                proof: f.proof,
                says: Some(f.says),
            })
    }

    /// A `group algebra` step (`LEAN.md`, Groups): the bridge's
    /// `group_words` where the two sides are one product, and otherwise its
    /// `multiplied_equation` of the cited equation, between what the checker
    /// recorded multiplies it, whose two sides `group_words` makes the
    /// claim's.
    fn group_combined(
        &self,
        made: &GroupMade,
        cites: &Cites,
        writer: &Writer,
    ) -> Route<GroupStep> {
        let Some(used) = &made.used else {
            return Route::Built(GroupStep {
                before: Vec::new(),
                proof: doc::Proof::By(group_words()),
            });
        };
        let CitedEquation { before, proof } =
            match self.equation_multiplied(used, "e1", &made.identity, cites, writer) {
                Route::Built(e) => e,
                Route::Declined(d) => return Route::Declined(d),
            };
        let proof = doc::Proof::Term(proof);
        Route::Built(GroupStep { before, proof })
    }

    /// The equation a step uses, as the record has it multiplied: what
    /// `multiplied_equation` gives, its two sides the claim's words, or
    /// those of a move.
    fn equation_multiplied(
        &self,
        used: &EquationUsed,
        name: &str,
        identity: &str,
        cites: &Cites,
        writer: &Writer,
    ) -> Route<CitedEquation> {
        let CitedEquation { before, proof } =
            match self.equation_cited(used, name, cites, writer) {
                Route::Built(e) => e,
                Route::Declined(d) => return Route::Declined(d),
            };
        // Nothing on a side is the identity there.
        let identity = Node::name(used.left.sort().clone(), identity);
        let mut args = Vec::new();
        for by in [&used.before, &used.after] {
            match writer.set_term(by.as_ref().unwrap_or(&identity)) {
                Route::Built(p) => args.push(p),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        args.push(proof);
        for _ in 0..2 {
            args.push(t::by_term(doc::Proof::By(group_words())));
        }
        let proof = Printed::applied(
            "LeanBridges.Groups.multiplied_equation",
            doc::Source::Bridge(BridgeModule::Groups),
            args,
            doc::LeanType::Prop,
        );
        Route::Built(CitedEquation { before, proof })
    }

    /// The equation a step uses, read from the side the record says, with
    /// the names the step's defines give written out in it.
    fn equation_cited(
        &self,
        used: &EquationUsed,
        name: &str,
        cites: &Cites,
        writer: &Writer,
    ) -> Route<CitedEquation> {
        let mut cited = match self.algebra_fact(&used.fact, writer) {
            Route::Built(c) => c,
            Route::Declined(d) => return Route::Declined(d),
        };
        // The equation with the names the step's defines give written out,
        // under a name of its own. The names are those the page writes in
        // it: a define of the header is folded into every line below it.
        let here = Location::Hypothesis(name.to_string());
        let as_written = match &used.fact {
            OrderFact::Line(at) => at.written.clone(),
            _ => cited.node.clone(),
        };
        let place = RewriteAt {
            at: here.clone(),
            said: vec![as_written.clone()],
            stated: Vec::new(),
        };
        let mut before = written_out(cites.defines, &[place], writer);
        let rules = header_rules(cites.headers, &as_written);
        if !rules.is_empty() {
            let at = TacticArg::At(vec![here]);
            before.push(t::call("rw", vec![TacticArg::Rules(rules), at]));
        }
        if !before.is_empty() {
            let term = mem::replace(&mut cited.proof, t::hyp(name));
            let name = name.to_string();
            before.insert(0, Tactic::Name { name, term });
        }
        let proof = match used.turned {
            false => cited.proof,
            true => Printed::applied(
                "Eq.symm",
                doc::Source::Core,
                vec![cited.proof],
                doc::LeanType::Prop,
            ),
        };
        Route::Built(CitedEquation { before, proof })
    }

    /// A `ring algebra` step (`LEAN.md`, "What each method becomes"): each
    /// cited line that moves an element, a fact `m1` of the bridge's
    /// `commuting` or its like, and the bridge's `ring_words` with them. A
    /// cited equation used once besides is the bridge's `used_once`, between
    /// what the checker recorded multiplies it.
    fn ring_combined(
        &self,
        made: &RingMade,
        cites: &Cites,
        writer: &Writer,
    ) -> Route<GroupStep> {
        let mut before = Vec::new();
        let mut rules = Vec::new();
        for (k, moved) in made.moves.iter().enumerate() {
            let cited = format!("e{}", k + 1);
            let equation = match self.equation_multiplied(
                &moved.used,
                &cited,
                &made.identity,
                cites,
                writer,
            ) {
                Route::Built(e) => e,
                Route::Declined(d) => return Route::Declined(d),
            };
            before.extend(equation.before);
            let (lemma, of) = moving_lemma(moved);
            let mut args = Vec::new();
            for node in of {
                match writer.set_term(node) {
                    Route::Built(p) => args.push(p),
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
            args.push(equation.proof);
            let name = format!("m{}", k + 1);
            rules.push(doc::Rule {
                by: t::hyp(&name),
                way: doc::Way::Forwards,
            });
            let term = Printed::applied(
                lemma,
                doc::Source::Bridge(BridgeModule::Groups),
                args,
                doc::LeanType::Prop,
            );
            before.push(Tactic::Name { name, term });
        }
        let words = Tactic::Call {
            tactic: doc::TacticRef::Bridge {
                module: BridgeModule::GroupRings,
                name: "ring_words",
            },
            args: vec![TacticArg::Rules(rules)],
        };
        let Some(used) = &made.used else {
            let proof = doc::Proof::By(words);
            return Route::Built(GroupStep { before, proof });
        };
        let name = format!("e{}", made.moves.len() + 1);
        let equation = match self.equation_cited(used, &name, cites, writer) {
            Route::Built(e) => e,
            Route::Declined(d) => return Route::Declined(d),
        };
        before.extend(equation.before);
        // An equation of the group is one of its ring.
        let group = made.group.to_string();
        let ring = doc::LeanType::GroupRing(group);
        let of_ring = |n: &Node| n.sort().is(RING_ELEMENT);
        let lifted = !of_ring(&used.left) && !of_ring(&used.right);
        let element = |args| {
            let bridge = doc::Source::Bridge(BridgeModule::GroupRings);
            Printed::applied(ELEMENT_OF_RING, bridge, args, ring.clone())
        };
        let mut args = Vec::new();
        for by in [&used.before, &used.after] {
            let Some(by) = by else {
                args.push(Printed::numeral("1", ring.clone()));
                continue;
            };
            match writer.set_term(by) {
                Route::Built(p) if lifted => args.push(element(vec![p])),
                Route::Built(p) => args.push(p),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        args.push(match lifted {
            true => Printed::applied(
                "congrArg",
                doc::Source::Core,
                vec![element(Vec::new()), equation.proof],
                doc::LeanType::Prop,
            ),
            false => equation.proof,
        });
        args.push(t::by_term(doc::Proof::By(words)));
        let proof = doc::Proof::Term(Printed::applied(
            "LeanBridges.GroupRings.used_once",
            doc::Source::Bridge(BridgeModule::GroupRings),
            args,
            doc::LeanType::Prop,
        ));
        Route::Built(GroupStep { before, proof })
    }

    /// An `algebra` step between matrices, vectors among them (`LEAN.md`,
    /// Matrices): one `linear_combination` of the cited equations as the
    /// checker records them, each times a number `c • h`, multiplied by a
    /// matrix on its side `congrArg (fun Y => M * Y) h`, or of numbers
    /// times a matrix `h • M`; closed by the bridge's `matrix_expand`. A
    /// claim of numbers some of which are 1 × 1 matrices, xᵀ·A·y = c + 1,
    /// combines its cited equations of numbers as numbers, `c * h`, and a
    /// cited equation between matrices as the number the record takes it
    /// into (`MatrixCombined::into_number`), between a row M and a column
    /// N, `c * congrArg (fun Y => entry (M * Y * N) 1 1) h`. An equation
    /// the record transposes (`MatrixCombined::transposed`) is taken as
    /// Yᵀ, `congrArg (fun Y => Matrix.transpose Y * M) h`. A claim of
    /// numbers is closed by the bridge's `one_by_one_expand`, which takes an
    /// entry through the matrix's sums, multiples and products down to the
    /// numbers the page writes. Each multiplier is the record's
    /// with the factors that clear the equation's and the claim's
    /// denominators (`MatricesCombined::multiplier_as_written`): c times
    /// w = x/c makes c·w = x.
    ///
    /// The record of the reason on `line` supplies what the normal form
    /// does not see. Each 1 × 1 product the step met the other way round
    /// from how it is held (`CheckedTheorem::one_by_one`), yᵀ·x held as
    /// xᵀ·y, is a fact `ht1` that the two are one number, which rewrites
    /// it once the sides are in normal form. Each part the step divides by
    /// (`CheckedTheorem::cleared`), c of x/c, is a fact `hz1 : c ≠ 0`, and
    /// the equations of numbers left are settled by `field` rather than
    /// `ring1`.
    fn matrices_combined(
        &self,
        line: usize,
        defines: &[CitedDefine],
        made: &MatricesCombined,
        claim: &Node,
        writer: &Writer,
    ) -> Route<doc::Proof> {
        let compared = match compared_in(claim, writer) {
            Route::Built(c) => c,
            Route::Declined(d) => return Route::Declined(d),
        };
        let entries = compared.entries();
        let divisors = match self.divisors_at(line, defines) {
            Route::Built(d) => d,
            Route::Declined(d) => return Route::Declined(d),
        };
        let mut lines =
            match super::super::algebra::nonzero_facts(writer, &divisors, entries) {
                Route::Built(h) => h,
                Route::Declined(d) => return Route::Declined(d),
            };
        let divided = !divisors.is_empty();
        let combined = Combined {
            made,
            claim,
            compared,
            divided,
        };
        let closing = match self.combination(&combined, writer) {
            Route::Built(sum) => sum,
            Route::Declined(d) => return Route::Declined(d),
        };
        let turned_by = match self.turned_haves(line, entries, &mut lines, writer) {
            Route::Built(by) => by,
            Route::Declined(d) => return Route::Declined(d),
        };
        let closing_by = MatrixClosing {
            compared,
            divided,
            turned_by,
        };
        lines.push(combination_closed(closing_by, closing));
        Route::Built(match lines.len() {
            1 => doc::Proof::By(lines.remove(0)),
            _ => doc::Proof::Block(lines),
        })
    }

    /// The facts `ht1`, `ht2`, … that each 1 × 1 product the step on
    /// `line` met the other way round from how it is held
    /// (`CheckedTheorem::one_by_one`) is the one held (`turned_have`),
    /// pushed onto `lines`; what rewrites the normal form by them.
    fn turned_haves(
        &self,
        line: usize,
        entries: Num,
        lines: &mut Vec<Tactic>,
        writer: &Writer,
    ) -> Route<Vec<Printed>> {
        let turned = self
            .rec
            .one_by_one
            .get(&line)
            .map_or(&[][..], |read| read.turned.as_slice());
        let mut turned_by = Vec::new();
        for (k, each) in turned.iter().enumerate() {
            let name = format!("ht{}", k + 1);
            match turned_have(&name, each, entries, writer) {
                Route::Built(have) => lines.push(have),
                Route::Declined(d) => return Route::Declined(d),
            }
            turned_by.push(t::hyp(&name));
        }
        Route::Built(turned_by)
    }

    /// The sum of the cited equations of `combined`, each as the record
    /// multiplies it, that `linear_combination` takes; None of a step that
    /// cites none.
    fn combination(
        &self,
        combined: &Combined,
        writer: &Writer,
    ) -> Route<Option<Printed>> {
        let Combined {
            made,
            claim,
            compared,
            divided,
        } = *combined;
        let entries = compared.entries();
        let matrix = |n: &Node| n.sort().name() == Some("matrix");
        let mut sum: Option<Printed> = None;
        // The sides of the claim and of each equation it is made of.
        let mut sides: Vec<Node> = claim.children().to_vec();
        for t in &made.terms {
            let multiplier = made.multiplier_as_written(t, writer.grammar);
            let cited = match self.algebra_fact(&t.fact, writer) {
                Route::Built(c) => c,
                Route::Declined(d) => return Route::Declined(d),
            };
            sides.extend(cited.node.children().iter().cloned());
            let of_matrices = cited.node.children().first().is_some_and(matrix);
            let piece = match (matrix(&multiplier), of_matrices) {
                (true, true) => {
                    let m = match writer.matrix_term(&multiplier) {
                        Route::Built(m) => m,
                        Route::Declined(d) => return Route::Declined(d),
                    };
                    // Y stands for a side of the cited equation, at its type.
                    let y_ty = match cited
                        .node
                        .children()
                        .first()
                        .map(|s| writer.matrix_term(s))
                    {
                        Some(Route::Built(Printed { ty: Some(ty), .. })) => ty,
                        Some(Route::Declined(d)) => return Route::Declined(d),
                        _ => return Route::no("a cited side of no type"),
                    };
                    if let Compared::Numbers(_) = compared {
                        return Route::no(
                            "an equation of matrices multiplied in a claim read as numbers",
                        );
                    }
                    let y = Printed::letter("Y", y_ty.clone());
                    // An equation the record transposes is multiplied as
                    // Yᵀ, x = y as xᵀ = yᵀ.
                    let y = match t.transposed {
                        false => y,
                        true => match super::super::expr::transposed(y) {
                            Some(turned) => turned,
                            None => return Route::no("a cited side that is no matrix"),
                        },
                    };
                    let body = match t.side {
                        Side::Left => Printed::infix(Op::TIMES, m, y, LeanType::Prop),
                        Side::Right => Printed::infix(Op::TIMES, y, m, LeanType::Prop),
                    };
                    congruence_in_y(y_ty, body, cited.proof)
                }
                (true, false) => {
                    if let Compared::Numbers(_) = compared {
                        return Route::no(
                            "an equation of numbers times a matrix in a claim of numbers",
                        );
                    }
                    let m = match writer.matrix_term(&multiplier) {
                        Route::Built(m) => m,
                        Route::Declined(d) => return Route::Declined(d),
                    };
                    Printed::infix(Op::SMUL, cited.proof, m, LeanType::Prop)
                }
                (false, true)
                    if matches!(compared, Compared::Numbers(_))
                        && t.into_number.is_none() =>
                {
                    return Route::no(
                        "an equation of matrices taken into no number in a claim of numbers",
                    );
                }
                (false, _) => {
                    let c = match writer.number(&multiplier, entries) {
                        Route::Built(c) => c,
                        Route::Declined(d) => return Route::Declined(d),
                    };
                    let c = Printed::cast(c, writer.num_type(entries));
                    let op = match compared {
                        Compared::Matrices(_) => Op::SMUL,
                        Compared::Numbers(_) => Op::TIMES,
                    };
                    let h = match (&t.into_number, t.transposed) {
                        (Some(between), _) => {
                            let taken = TakenIntoNumber {
                                cited: &cited.node,
                                transposed: t.transposed,
                                between,
                                entries,
                            };
                            match taken.equation(cited.proof, writer) {
                                Route::Built(h) => h,
                                Route::Declined(d) => return Route::Declined(d),
                            }
                        }
                        (None, false) => cited.proof,
                        (None, true) => {
                            match transposed_equation(&cited.node, cited.proof, writer)
                            {
                                Route::Built(h) => h,
                                Route::Declined(d) => return Route::Declined(d),
                            }
                        }
                    };
                    Printed::infix(op, c, h, LeanType::Prop)
                }
            };
            sum = Some(match sum {
                None => piece,
                Some(s) => Printed::infix(Op::PLUS, s, piece, LeanType::Prop),
            });
        }
        // A matrix divided by a number asks of the record the fact that the
        // number is not 0, as a quotient of numbers does.
        let divided_matrix = sides.iter().flat_map(matrix_algebra::divisors_in).next();
        if let (Some(c), false) = (divided_matrix, divided) {
            return Route::no(format!(
                "a matrix divided by {}, which the record names no fact is not 0 for",
                writer.grammar.print(&c)
            ));
        }
        Route::Built(sum)
    }

    fn pairs_compared(
        &self,
        reason: Reason,
        m: Method,
        k: usize,
        node: &Node,
        writer: &Writer,
    ) -> Option<Route<super::super::doc::Proof>> {
        let (equation, negated) = match (node.notation(), node.children()) {
            (LOGICAL_NOT, [inner]) if inner.notation() == EQUALITY => (inner, true),
            (EQUALITY, _) => (node, false),
            _ => return None,
        };
        let [left, right] = equation.children() else {
            return None;
        };
        let l = super::super::expr::pair_coordinates(left)?;
        let r = super::super::expr::pair_coordinates(right)?;
        // The claim of one coordinate, a = c or a ≠ c, shown by the method.
        let coordinate = |i: usize| -> Route<Printed> {
            let equal = equation.with_children(vec![l[i].clone(), r[i].clone()]);
            let claim = match negated {
                true => node.with_children(vec![equal]),
                false => equal,
            };
            let says = match writer.formula(&claim) {
                Route::Built(s) => s,
                Route::Declined(d) => return Route::Declined(d),
            };
            self.method_proof(reason, m, k, &claim, Some(Coordinate::BOTH[i]), writer)
                .map(|proof| super::conversions::shown(says, proof))
        };
        if !negated {
            return Some(match (coordinate(0), coordinate(1)) {
                (Route::Built(a), Route::Built(b)) => {
                    Route::Built(doc::Proof::Term(Printed::applied(
                        "Prod.ext",
                        doc::Source::Core,
                        vec![a, b],
                        LeanType::Prop,
                    )))
                }
                (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
            });
        }
        let Some(at) = self.rec.pairs_apart.get(&reason.just.line) else {
            return Some(Route::no("pairs apart at no coordinate the checker found"));
        };
        let (i, projection) = match at {
            Coordinate::First => (0, "Prod.fst"),
            Coordinate::Second => (1, "Prod.snd"),
        };
        Some(coordinate(i).map(|apart| {
            let equal_there = Printed::applied(
                "congrArg",
                doc::Source::Core,
                vec![
                    Printed::constant(projection, doc::Source::Core, LeanType::Prop),
                    t::hyp(HELD),
                ],
                LeanType::Prop,
            );
            doc::Proof::Term(Printed::of(
                TermKind::Lambda {
                    letters: vec![HELD.to_string()],
                    body: Box::new(applied_to(apart, equal_there)),
                },
                LeanType::Prop,
            ))
        }))
    }

    /// The proof of a claim by a method that closes it, with the letters
    /// `writer` holds: of two pairs compared, the claim at one coordinate,
    /// `at`.
    pub(super) fn method_proof(
        &self,
        reason: Reason,
        m: Method,
        k: usize,
        node: &Node,
        at: Option<Coordinate>,
        writer: &Writer,
    ) -> Route<super::super::doc::Proof> {
        let just = reason.just;
        if at.is_none()
            && matches!(
                m,
                Method::Algebra | Method::Arithmetic | Method::RealArithmetic
            )
        {
            if let Some(compared) = self.pairs_compared(reason, m, k, node, writer) {
                return compared;
            }
        }
        Route::Built(match m {
            Method::Algebra | Method::GroupAlgebra | Method::RingAlgebra => {
                // The lines the checker found the claim is made of, each
                // where it found it, and how it is made of them.
                let made = match self.algebra_made(just.line, at) {
                    Route::Built(made) => made,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let (facts, making) = match made {
                    AlgebraMade::Sum(sum) => (
                        sum.terms.iter().map(|t| &t.fact).collect::<Vec<_>>(),
                        super::super::algebra::Making::Sum {
                            reading: sum.reading,
                            multipliers: sum
                                .terms
                                .iter()
                                .map(|t| t.multiplier.clone())
                                .collect(),
                        },
                    ),
                    AlgebraMade::Rescaled(r) => (
                        vec![&r.fact],
                        super::super::algebra::Making::Rescaled(r.back.clone()),
                    ),
                    AlgebraMade::Pairs(_) => {
                        return Route::no("two pairs compared as one claim");
                    }
                    AlgebraMade::Group(_) | AlgebraMade::Ring(_) => {
                        // A define the step cites is written out in the
                        // claim first, as for numbers.
                        let defines = match self.defines_read(just.line, &just.refs) {
                            Route::Built(d) => d,
                            Route::Declined(d) => return Route::Declined(d),
                        };
                        // A function the header lets is rewritten by its
                        // equation, and both in the cited equation too.
                        let headers = match self.header_functions_applied(just, &[]) {
                            Route::Built(h) => h,
                            Route::Declined(d) => return Route::Declined(d),
                        };
                        let goal = RewriteAt {
                            at: Location::Goal,
                            said: vec![node.clone()],
                            stated: writer.formula(node).built().into_iter().collect(),
                        };
                        let mut lines = written_out(&defines, &[goal], writer);
                        let rules = header_rules(&headers, node);
                        if !rules.is_empty() {
                            lines.push(t::call("rw", vec![TacticArg::Rules(rules)]));
                        }
                        let cites = Cites {
                            defines: &defines,
                            headers: &headers,
                        };
                        let combined = match made {
                            AlgebraMade::Group(made) => {
                                self.group_combined(made, &cites, writer)
                            }
                            AlgebraMade::Ring(made) => {
                                self.ring_combined(made, &cites, writer)
                            }
                            _ => Route::no("no equation of a group or its ring"),
                        };
                        let GroupStep { before, proof } = match combined {
                            Route::Built(p) => p,
                            Route::Declined(d) => return Route::Declined(d),
                        };
                        lines.extend(before);
                        return Route::Built(haves_then(lines, proof));
                    }
                    AlgebraMade::Matrices(made) => {
                        // A define the step cites is written out in the
                        // claim first, as for numbers: `matrix_expand`
                        // takes apart only what the claim writes.
                        let defines = match self.defines_read(just.line, &just.refs) {
                            Route::Built(d) => d,
                            Route::Declined(d) => return Route::Declined(d),
                        };
                        let proof = match self
                            .matrices_combined(just.line, &defines, made, node, writer)
                        {
                            Route::Built(p) => p,
                            Route::Declined(d) => return Route::Declined(d),
                        };
                        let lines =
                            written_out(&defines, &self.rewritten_at(node), writer);
                        return Route::Built(haves_then(lines, proof));
                    }
                };
                // A cited equation of a narrower type is combined as the
                // claim's type has it.
                let mut cited = Vec::new();
                for fact in facts {
                    match self.algebra_fact(fact, writer) {
                        Route::Built(c) => cited.push(c),
                        Route::Declined(d) => return Route::Declined(d),
                    }
                }
                for c in &mut cited {
                    if let Some(read) = self.at_recorded_letter(c, &node.names()) {
                        *c = read;
                    }
                }
                // A define the step cites is written out, in the claim and
                // in each line it cites, as the checker reads the step: in
                // Lean, its equation rewrites them all, and the casts it
                // leaves are pushed in. Lines are widened after, as they
                // then read.
                // The defines are those the checker read the step with
                // written out. A define is written in terms of those above
                // it, so each put in once, from the last, leaves none: v
                // before ω₁ where v's value names ω₁.
                let defines = match self.defines_read(just.line, &just.refs) {
                    Route::Built(d) => d,
                    Route::Declined(d) => return Route::Declined(d),
                };
                // A function the header lets, rewritten by its equation at
                // each argument the record found (`header_functions_applied`),
                // under a sum term by term.
                let headers = match self.header_functions_applied(just, &[]) {
                    Route::Built(h) => h,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let rewritten = |n: &Node, at: Option<Location>| {
                    let rules = header_rules(&headers, n);
                    let mut args = vec![TacticArg::Rules(rules.clone())];
                    args.extend(at.map(|at| TacticArg::At(vec![at])));
                    (!rules.is_empty()).then(|| t::call("rw", args))
                };
                let mut header_rewrite: Vec<Tactic> =
                    rewritten(node, None).into_iter().collect();
                // Each line it cites that applies one, rewritten as the claim
                // is, under a name of its own.
                for (k, c) in cited.iter_mut().enumerate() {
                    let name = format!("e{}", k + 1);
                    let at = Location::Hypothesis(name.clone());
                    if let Some(rewrite) = rewritten(&c.node, Some(at)) {
                        header_rewrite.push(Tactic::Name {
                            name: name.clone(),
                            term: c.proof.clone(),
                        });
                        header_rewrite.push(rewrite);
                        c.proof = t::hyp(&name);
                    }
                }
                let put_headers = |n: &Node| {
                    headers
                        .iter()
                        .fold(n.clone(), |n, h| self.put_define(&n, &h.define))
                };
                for c in &mut cited {
                    c.node = put_headers(&c.node);
                }
                let mut claim = put_headers(node);
                let mut making = making.map_multipliers(put_headers);
                for d in &defines {
                    cited.retain(|c| c.proof != super::super::tactics::hyp(&d.proof));
                }
                for d in defines.iter().rev() {
                    claim = self.put_define(&claim, d);
                    for c in &mut cited {
                        c.node = self.put_define(&c.node, d);
                    }
                    making = making.map_multipliers(|m| self.put_define(m, d));
                }
                // A claim whose two sides are one term once the defines are
                // put in is closed by writing them out in it, which leaves
                // `a = a`.
                let same_sides = claim.notation() == EQUALITY
                    && matches!(claim.children(),
                        [l, r] if l.spelt_alike(r));
                if same_sides && !claim.spelt_alike(node) {
                    let goal = RewriteAt {
                        at: super::super::doc::Location::Goal,
                        said: vec![node.clone()],
                        stated: writer.formula(node).built().into_iter().collect(),
                    };
                    let mut lines = header_rewrite;
                    lines.extend(self.sides_written_out(&defines, goal, writer));
                    return Route::Built(doc::Proof::By(Tactic::Seq(lines)));
                }
                // An identity element the record drops inside a term `ring`
                // takes whole, `0 + 0 − i` in a product over i or `u(0 + k)`:
                // `ring` does not look inside, so the goal is taken to the
                // claim without it first.
                let laws = match self.dropped_inside_terms(just.line, &claim) {
                    Route::Built(None) => None,
                    Route::Built(Some(read)) => {
                        claim = read.formula;
                        let laws = read.lemmas.iter().map(|l| t::forwards(t::lemma(l)));
                        Some(t::simp_only(false, None, laws.collect(), None))
                    }
                    Route::Declined(d) => return Route::Declined(d),
                };
                let mut haves = Vec::new();
                for c in &mut cited {
                    match self.widened(&c.node, &c.proof, &claim, writer) {
                        Route::Built(w) => {
                            haves.extend(w.have);
                            c.proof = w.name;
                        }
                        Route::Declined(d) => return Route::Declined(d),
                    }
                }
                // Each read without the identity elements the record says
                // the step drops (`CheckedTheorem::identities_dropped`):
                // F(0 + 1) and F(1) are one term, and (d·1).toNat and
                // d.toNat. Lean has them one where the check normalises
                // inside each term (`algebra`'s `inside_terms`): where
                // dropping changes a line, or a function's argument is
                // numerals worked on, F(1 + 1).
                let mut inside_terms = numerals_in_an_argument(&claim)
                    || cited.iter().any(|c| numerals_in_an_argument(&c.node));
                // A power one line writes to an integer exponent, a^(j − 1 +
                // 1), and the claim or another line to a natural one, a^j,
                // which `ring` takes as two terms: each to an exponent the
                // record shows at least 0 is written the natural way.
                let natural = self.natural_powers_in_algebra(node, &mut cited, writer);
                inside_terms |= !natural.is_empty();
                haves.extend(natural);
                // Two values of a function the record says the step took
                // as one, f(n + 1 − 1) and f(n)
                // (`CheckedTheorem::equal_by_algebra`).
                // One at a letter a binder holds, u(k + 1 − 1) and u(k)
                // under Σ(k = 1 to n), has nothing to be rewritten by
                // outside the binder: the check normalises inside each
                // term.
                let free: BTreeSet<String> = iter::once(&claim)
                    .chain(cited.iter().map(|c| &c.node))
                    .flat_map(|n| matching::free_names(n, &writer.ctx.binders))
                    .collect();
                let (values, under_binder): (Vec<_>, Vec<_>) = self
                    .rec
                    .equal_by_algebra
                    .values_at(just.line)
                    .iter()
                    .cloned()
                    .partition(|pair| {
                        [&pair.one, &pair.other].iter().all(|side| {
                            matching::free_names(side, &writer.ctx.binders)
                                .is_subset(&free)
                        })
                    });
                inside_terms |= !under_binder.is_empty();
                for c in &mut cited {
                    match self.recorded_without(just.line, &c.node) {
                        Route::Built(Some(read)) => {
                            inside_terms = true;
                            c.node = read;
                        }
                        Route::Built(None) => {}
                        Route::Declined(d) => return Route::Declined(d),
                    }
                }
                let divisors = match self.divisors_at(just.line, &defines) {
                    Route::Built(d) => d,
                    Route::Declined(d) => return Route::Declined(d),
                };
                // The type the step's line is stated in, which a define read
                // out may leave the claim narrower than: t·j = 1 of a real t
                // reads as (1/j)·j = 1.
                let stated_in = match self
                    .stated_form(just.line, node)
                    .as_ref()
                    .and_then(relation_type)
                {
                    Some(LeanType::Num(n)) if !defines.is_empty() => Some(n),
                    _ => None,
                };
                let proof = match super::super::algebra::algebra(
                    writer,
                    self.sources.targets,
                    &claim,
                    &cited,
                    making,
                    super::super::algebra::AlgebraReading {
                        inside_terms,
                        values: &values,
                        divisors: &divisors,
                        worked_in: self.worked_in.get().or(stated_in),
                        commuted: self.commuted_here(just.line),
                        numeral_first: self.numeral_first_in_scope(),
                    },
                ) {
                    Route::Built(p) if self.commuted_here(just.line) => {
                        super::terms::haves_in_one_order(p)
                    }
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let mut lines: Vec<Tactic> = header_rewrite;
                lines.extend(written_out(&defines, &self.rewritten_at(node), writer));
                lines.extend(laws);
                lines.extend(haves);
                return Route::Built(haves_then(lines, proof));
            }
            Method::Arithmetic => {
                let says = match writer.formula(node) {
                    Route::Built(s) => s,
                    Route::Declined(d) => return Route::Declined(d),
                };
                match worked_out(&says) {
                    Route::Built(tactic) => doc::Proof::By(tactic),
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
            // Arithmetic of real numbers, √8 = 2√2 or ln(2) ≠ 0: each
            // special value put as its value by its law, and the sides
            // compared, as Metamath proves it (`reals`).
            Method::RealArithmetic => {
                match super::super::reals::real_arithmetic(
                    writer,
                    self.sources.targets,
                    node,
                ) {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
            // Rows are linear moves on the line the first row cites, so the
            // claim follows from that line by linear arithmetic, as a step
            // with no rows does from the lines it cites.
            Method::Inequalities | Method::Transitivity | Method::Antisymmetry => {
                // What the checker recorded the step rests on: a chain's
                // links, composed link by link (`chain_composed`); the facts
                // of an order step (`orders`); the two lines of an
                // antisymmetry (`antisymmetric`).
                return match m {
                    Method::Inequalities => {
                        self.order_proof(just.line, k, node, writer)
                    }
                    Method::Antisymmetry => {
                        self.antisymmetry_proof(just.line, node, writer)
                    }
                    _ => self.chain_composed(just, node, writer),
                };
            }
            // A claim that writes one root as `Real.sqrt` and another as a
            // complex power, √a = √b put from √a with a = b: the putting
            // makes each as it writes the first, so the goal is put so too.
            Method::Substitute => {
                let claim = writer.formula(node).built();
                let rules = claim.map_or(Vec::new(), |c| self.roots_as_powers(&c));
                return self
                    .substitute(just, k, node, writer)
                    .map(|proof| match rules.is_empty() {
                        true => proof,
                        false => doc::Proof::By(Tactic::Seq(vec![
                            t::call("rw", vec![TacticArg::Rules(rules)]),
                            tactic_of(&proof),
                        ])),
                    });
            }
            Method::Calculation => return self.calculation(just, writer),
            Method::Exhibit => return self.exhibit(just, node),
            Method::Instantiate => {
                return self.sentence_proof(just.line, k, node, |claim| {
                    self.instance_with_headers(just, k, claim, writer)
                })
            }
            Method::Membership => return self.membership(just, node, writer),
            // The lines the checker found each part of the claim in
            // (`joined`), put together.
            Method::Join => return self.join_proof(just.line, k, node, writer),
            // A restate no one line states whole, its claim grouping the
            // lines' parts otherwise, is put together as a join is.
            Method::Restate if self.rec.joined.contains_key(&just.line) => {
                return self.join_proof(just.line, k, node, writer)
            }
            Method::Inspection => {
                let Some(proof) = self.inspection_proof(just, node) else {
                    return Route::no("an inspection the record names no case of");
                };
                proof
            }
            Method::Restate => {
                return Route::no("a restatement the record places in no line")
            }
            other => {
                return Route::no(format!(
                    "the method {} is not written in Lean yet",
                    other.as_str()
                ))
            }
        })
    }

    /// Whether a line in scope is an equation with numerals alone on its
    /// left, `1 = s + 2/d`.
    fn numeral_first_in_scope(&self) -> bool {
        self.trees.values().flatten().any(|s| {
            matches!(
                (s.node.notation(), s.node.children()),
                (EQUALITY, [left, right])
                    if left.names().is_empty() && !right.names().is_empty()
            )
        })
    }

    /// An `inspection` claim, by the case the checker found decides it
    /// (`CheckedTheorem::inspected`):
    /// - an "or" of what a term is, read against a cited range, `r ∈ {0, …,
    ///   2}`: the range's bounds, `simp only [Finset.mem_Icc] at hyp; omega`;
    ///   against a set listed in full: its members' equations, `simp only
    ///   [Set.mem_insert_iff, Set.mem_singleton_iff] at hyp; tauto`;
    /// - nothing in ∅: `Set.notMem_empty _`;
    /// - a membership of a set listed in full, or its denial, and the size
    ///   of one: `simp`, with the cited equations that give a set or a
    ///   value, and the size lemmas;
    /// - whether a number is prime: `norm_num`, with those equations.
    ///
    /// None for any other case, or where the record has none.
    pub(super) fn inspection_proof(
        &self,
        just: &Justification,
        node: &Node,
    ) -> Option<super::super::doc::Proof> {
        // The cited lines that are equations, which give a set or a value,
        // or an edge's ends, which its "joins" gives; and two terms said to
        // differ, each way round, so that a denial reads whichever side it
        // meets first. Each as the step reads it, without the identity
        // elements the record says it drops: `m = 97` of `m + 0 = 97`.
        let mut cited = Vec::new();
        for r in &just.refs {
            for mut c in self.cited_parts(slice::from_ref(r)) {
                match self.cited_without(just.line, r, &c.node, &c.proof, &self.writer)
                {
                    Route::Built(Some(read)) => {
                        c.node = read.node;
                        c.proof = read.proof;
                        c.says = Some(read.says);
                    }
                    Route::Built(None) => {}
                    Route::Declined(_) => return None,
                }
                cited.push(c);
            }
        }
        let mut equations: Vec<super::super::doc::Rule> = Vec::new();
        for c in &cited {
            match (c.node.notation(), c.node.children()) {
                // A value written first, 97 = m, gives it to the name after.
                (EQUALITY, [value, name])
                    if value.names().is_empty() && !name.names().is_empty() =>
                {
                    equations.push(t::backwards(c.proof.clone()))
                }
                (EQUALITY | JOINS, _) => equations.push(t::forwards(c.proof.clone())),
                (LOGICAL_NOT, [inner]) if inner.notation() == EQUALITY => {
                    equations.push(t::forwards(c.proof.clone()));
                    equations.push(t::forwards(Printed::applied(
                        "Ne.symm",
                        super::super::doc::Source::Core,
                        vec![c.proof.clone()],
                        super::super::doc::LeanType::Prop,
                    )));
                }
                _ => {}
            }
        }
        let inspected = self.rec.inspected.get(&just.line)?;
        // A set of things taken by a property from one a cited equation
        // lists, {x ∈ E : A is incident with x} of E = {b₁, b₂}: kept or
        // left out member by member, as the checker found each.
        if let (
            Inspection::Taken { kept } | Inspection::TakenSize { kept },
            Some(listed),
        ) = (inspected, self.things_listed(node, &cited))
        {
            let size = matches!(inspected, Inspection::TakenSize { .. });
            return self.taken_things(node, size, kept, &listed, &cited, equations);
        }
        Some(match inspected {
            Inspection::OneOf { at, range } => {
                // The membership where the checker found it (`line_says`).
                let ProofSays { proof: member, .. } = self.line_says(at).built()?;
                // The set read through the cited equations that name it, then
                // a range by its bounds, worked out and taken to ℤ where
                // they are written in a wider type; a listed set by its
                // members' equations.
                let steps = match range {
                    // A range of one number, whose equation `norm_num` may
                    // find the goal by: its bounds alone.
                    true if node.notation() == EQUALITY => {
                        let mut rules = equations;
                        rules.extend(lemma_rules(&["Finset.mem_Icc", "Set.mem_Icc"]));
                        vec![
                            t::simp_only(false, None, rules, Some(t::at_h(false))),
                            t::call("omega", vec![]),
                        ]
                    }
                    true => {
                        let mut rules = equations;
                        rules.extend(lemma_rules(&["Finset.mem_Icc", "Set.mem_Icc"]));
                        vec![
                            t::call(
                                "norm_num",
                                vec![TacticArg::Rules(rules), t::at_h(false)],
                            ),
                            t::call("norm_cast", vec![t::at_h(false)]),
                            t::call("omega", vec![]),
                        ]
                    }
                    false => {
                        let mut rules = equations;
                        rules.extend(lemma_rules(&[
                            "Set.mem_insert_iff",
                            "Set.mem_singleton_iff",
                        ]));
                        vec![
                            t::simp_only(false, None, rules, Some(t::at_h(false))),
                            t::call("tauto", vec![]),
                        ]
                    }
                };
                doc::Proof::By(t::on_h(&member, steps))
            }
            Inspection::Empty => doc::Proof::Term(Printed::applied(
                "Set.notMem_empty",
                super::super::doc::Source::Mathlib,
                vec![Printed::of(
                    super::super::doc::TermKind::Elided,
                    super::super::doc::LeanType::Prop,
                )],
                super::super::doc::LeanType::Prop,
            )),
            Inspection::Member { .. } => simp_call("simp", equations),
            Inspection::Size => {
                let mut rules =
                    lemma_rules(&["Set.ncard_insert_of_notMem", "Set.ncard_singleton"]);
                rules.extend(equations);
                simp_call("simp", rules)
            }
            Inspection::Prime => simp_call("norm_num", equations),
            // The set listed as Lean's finite set and counted.
            Inspection::TakenSize { .. } => doc::Proof::By(Tactic::Seq(vec![
                t::call(
                    "rw",
                    vec![TacticArg::Rules(lemma_rules(&[
                        "Set.ncard_eq_toFinset_card'",
                    ]))],
                ),
                t::call("decide", vec![]),
            ])),
            // Member by member: each side's members' equations, and the
            // property, odd or even, by the divisibility `omega` reads, with
            // the `True` an integer's membership is dropped.
            Inspection::Taken { .. } => doc::Proof::By(Tactic::Seq(vec![
                t::call("ext", vec![TacticArg::Term(t::hyp("x"))]),
                t::simp_only(
                    false,
                    None,
                    lemma_rules(&[
                        "Set.mem_ofPred_eq",
                        "Set.mem_insert_iff",
                        "Set.mem_singleton_iff",
                        "true_and",
                    ]),
                    None,
                ),
                t::call("omega", vec![]),
            ])),
            Inspection::Other => return None,
        })
    }

    /// Of a claim about a set of things taken by a property, {x ∈ E : P(x)},
    /// what it takes and the cited equation that lists E, `E = {b₁, b₂}`;
    /// None where the claim takes no set of things, or nothing cited lists
    /// it.
    fn things_listed(
        &self,
        node: &Node,
        cited: &[super::super::algebra::Cited],
    ) -> Option<ThingsListed> {
        let (letter, over, property, members) =
            node.walk().into_iter().find_map(|n| {
                match (n.notation(), n.children()) {
                    (SET_BUILDER, [letter, over, property]) => {
                        match self.writer.set_members(over) {
                            Some(m @ super::super::expr::Members::Things(_)) => Some((
                                letter.clone(),
                                over.clone(),
                                property.clone(),
                                m,
                            )),
                            _ => None,
                        }
                    }
                    _ => None,
                }
            })?;
        cited.iter().find_map(|c| match c.node.children() {
            [set, list] if c.node.notation() == EQUALITY && set.spelt_alike(&over) => {
                Some(ThingsListed {
                    letter: letter.clone(),
                    property: property.clone(),
                    members: members.clone(),
                    listing: c.proof.clone(),
                    listed: list.children().to_vec(),
                })
            }
            _ => None,
        })
    }

    /// {x ∈ E : P(x)} of E listed, said equal to the members it keeps, or
    /// counted (`size`): E written as its list, `rw [hE]`, then each listed
    /// member kept or left out as the checker found (`kept`), by
    /// `LeanBridges.Sets.sep_insert_of` or `sep_insert_of_not` (the last by
    /// the singleton's), each with P stated of that member or denied and
    /// proved from the cited facts, the vertices of an edge read by
    /// `Sym2.mem_iff`; then the members kept counted in the claim's count
    /// form, each different from the others by the facts. None where the
    /// checker's list and the cited one are of different lengths.
    fn taken_things(
        &self,
        claim: &Node,
        size: bool,
        kept: &[bool],
        listed: &ThingsListed,
        cited: &[super::super::algebra::Cited],
        facts: Vec<super::super::doc::Rule>,
    ) -> Option<super::super::doc::Proof> {
        if kept.len() != listed.listed.len() {
            return None;
        }
        // How each member's P is settled, by what P says. A P that counts a
        // set, deg(x) is odd, is settled by the cited lines that count it,
        // each in ℕ∞ as P counts (`counts_extended`), and the number then
        // worked out: `simp only [hS, ENat.coe_inj, exists_eq_left']; decide`.
        // Any other P, an edge's ends, by the cited facts and `simp`.
        let counts = listed
            .property
            .walk()
            .iter()
            .any(|n| n.notation() == CARDINALITY);
        let settle = match counts {
            true => {
                let mut rules = self.counts_extended(cited)?;
                rules.extend(lemma_rules(&["ENat.natCast_inj", "exists_eq_left'"]));
                Tactic::Seq(vec![
                    t::simp_only(false, None, rules, None),
                    t::call("decide", vec![]),
                ])
            }
            false => {
                let mut decide = facts.clone();
                if self
                    .writer
                    .letters
                    .values()
                    .any(|ty| matches!(ty, LetterType::Graph { .. }))
                {
                    decide.extend(lemma_rules(&["Sym2.mem_iff"]));
                }
                t::call("simp", vec![TacticArg::Rules(decide)])
            }
        };
        // P as a function of its letter, `fun x => A ∈ G x`, which Lean
        // cannot read back from P of one member.
        let mut inner = self.writer.with_letters(self.writer.letters.clone());
        inner
            .letters
            .insert(listed.letter.text().to_string(), listed.members.letter());
        let body = inner.formula(&listed.property).built()?;
        let letter = super::super::names::letter(&listed.letter.text());
        let p = lambda(&letter, listed.members.member_type(), body.clone());
        let mut rules = Vec::new();
        for (i, (member, holds)) in listed.listed.iter().zip(kept).enumerate() {
            // P of the member is `p` applied to it, as Lean reduces it: the
            // body with the member, a letter, put for P's.
            if !member.is_name() {
                return None;
            }
            let value = Printed::letter(
                super::super::names::letter(&member.text()),
                listed.members.member_type(),
            );
            let says = super::super::doc::forms::substituted(&body, &letter, &value);
            let says = match holds {
                true => says,
                false => Printed::of(
                    super::super::doc::TermKind::Not(Box::new(says)),
                    super::super::doc::LeanType::Prop,
                ),
            };
            let shown = Printed::of(
                super::super::doc::TermKind::Show {
                    says: Box::new(says),
                    proof: Box::new(t::by_term(super::super::doc::Proof::By(
                        settle.clone(),
                    ))),
                },
                super::super::doc::LeanType::Prop,
            );
            let last = i + 1 == listed.listed.len();
            let lemma = match (last, holds) {
                (false, true) => "LeanBridges.Sets.sep_insert_of",
                (false, false) => "LeanBridges.Sets.sep_insert_of_not",
                (true, true) => "LeanBridges.Sets.sep_singleton_of",
                (true, false) => "LeanBridges.Sets.sep_singleton_of_not",
            };
            rules.push(t::forwards(Printed::of(
                super::super::doc::TermKind::App {
                    head: Box::new(t::bridge_lemma(
                        lemma,
                        super::super::doc::bridges::BridgeModule::Sets,
                    )),
                    args: vec![
                        super::super::doc::Arg::Named {
                            name: "p".to_string(),
                            value: p.clone(),
                        },
                        super::super::doc::Arg::Explicit(shown),
                    ],
                    explicit: false,
                },
                super::super::doc::LeanType::Prop,
            )));
        }
        let mut steps = vec![
            t::call(
                "rw",
                vec![TacticArg::Rules(vec![t::forwards(listed.listing.clone())])],
            ),
            t::simp_only(false, None, rules, None),
        ];
        if size {
            let natural =
                self.writer.formula(claim).built().is_some_and(|c| {
                    c.has_count(super::super::doc::CountForm::Natural)
                });
            let mut count = match natural {
                true => {
                    lemma_rules(&["Set.ncard_insert_of_notMem", "Set.ncard_singleton"])
                }
                false => lemma_rules(&[
                    "Set.encard_insert_of_notMem",
                    "Set.encard_singleton",
                ]),
            };
            count.extend(facts);
            steps.push(t::call("norm_num", vec![TacticArg::Rules(count)]));
        }
        Some(super::super::doc::Proof::By(Tactic::Seq(steps)))
    }

    /// Each cited line that counts a set as a numeral at least 1 in ℕ,
    /// `(S.ncard : ℤ) = 2`, as the count in ℕ∞ it gives, `(show S.encard =
    /// ((2 : ℕ) : ℕ∞) by rw [← Set.Finite.cast_ncard_eq p]; exact_mod_cast
    /// h)`, S finite by that line. None where such a line's set has no Lean
    /// form or its finiteness no proof.
    fn counts_extended(
        &self,
        cited: &[super::super::algebra::Cited],
    ) -> Option<Vec<super::super::doc::Rule>> {
        let mut out = Vec::new();
        for c in cited {
            let (EQUALITY, [count, value]) = (c.node.notation(), c.node.children())
            else {
                continue;
            };
            let (CARDINALITY, [set], NUMERAL) =
                (count.notation(), count.children(), value.notation())
            else {
                continue;
            };
            // Finite by the cited line itself, which another line in scope
            // may say again: a restate of it.
            let counted = LineSentence {
                at: 0,
                node: c.node.clone(),
                name: None,
                proof: c.proof.clone(),
                says: c
                    .says
                    .clone()
                    .or_else(|| self.writer.formula(&c.node).built()),
            };
            let shown = ShownFinite {
                set: self.writer.set_term(set).built()?,
                proof: self.counted_finite(&counted, true, set)?,
            };
            // `((2 : ℕ) : ℕ∞)`, a natural number cast up, as a count Lean
            // states in ℕ∞ writes its number (`Writer::count_term`), which
            // `ENat.natCast_inj` takes back to ℕ.
            let nat = LeanType::Num(super::super::templates::Num::Nat);
            let number = Printed::cast(
                Printed::cast(Printed::numeral(&*value.text(), nat.clone()), nat),
                LeanType::ENat,
            );
            let says = super::super::expr::relation_of(
                "=",
                super::super::sets::count_of(shown.set.clone(), CountForm::Extended),
                number,
            )
            .built()?;
            let proof = Tactic::Seq(vec![
                t::call(
                    "rw",
                    vec![TacticArg::Rules(vec![t::backwards(cast_ncard_eq(&shown))])],
                ),
                t::exact_mod_cast(c.proof.clone()),
            ]);
            out.push(t::forwards(Printed::of(
                super::super::doc::TermKind::Show {
                    says: Box::new(says),
                    proof: Box::new(t::by_term(super::super::doc::Proof::By(proof))),
                },
                LeanType::Prop,
            )));
        }
        Some(out)
    }

    /// A define in a proof, `let t = 1/j, a real number`: Lean's `set`, of
    /// the type the line names, or else of the least that holds its value,
    /// whose hypothesis is the define's equation, named by its label.
    pub(super) fn define(&mut self, d: usize, depth: usize) -> Route<()> {
        self.defined.insert(d);
        if let Route::Declined(why) = self.let_requires(d, depth) {
            return Route::Declined(why);
        }
        let line = &self.thm.defines[d];
        let def = match corpus::define_parts(&line.text) {
            Route::Built(DefineParts::One(def)) => def,
            Route::Built(DefineParts::Recursion(r)) => {
                return self.define_recursion(d, &r, depth);
            }
            _ => return Route::no("a define of a phrase"),
        };
        // A name for a number system is written out wherever it stands
        // (`CheckedTheorem::system_names`): Lean holds the system as a type,
        // and no set is named by it.
        if self.rec.system_names.contains(&def.name) {
            return Route::Built(());
        }
        if !def.params.is_empty() {
            return self.define_function(d, &def, depth);
        }
        let bodies: Vec<&Node> = self
            .rec
            .page
            .entries()
            .filter(|(key, _)| key.line == line.line)
            .map(|(_, node)| node)
            .collect();
        let [body] = bodies.as_slice() else {
            return Route::no(
                "a define whose value the checker did not read as one term",
            );
        };
        let body = (*body).clone();
        // A name for a matrix or a vector, `let I = the n × n identity
        // matrix`: of the type its value has.
        if body.sort().is("matrix") {
            let value = match self.writer.matrix_term(&body) {
                Route::Built(v) => v,
                Route::Declined(why) => return Route::Declined(why),
            };
            let Some(ty) = value.ty.as_ref().and_then(letter_type_of) else {
                return Route::no("a define of a matrix of no matrix type");
            };
            self.name_value(d, &def.name, ty, value, body, depth);
            return Route::Built(());
        }
        // A name for an element or a set, `let b = a⁻¹`: of the type its
        // value has, written as the writer writes such terms.
        let set_like = self
            .writer
            .member_kind(&body)
            .map(|m| m.letter())
            .or_else(|| self.writer.set_members(&body).map(LetterType::Set));
        if let Some(ty) = set_like.filter(|_| def.kind.is_none()) {
            let value = match self.writer.set_term(&body) {
                Route::Built(v) => v,
                Route::Declined(why) => return Route::Declined(why),
            };
            self.name_value(d, &def.name, ty, value, body, depth);
            return Route::Built(());
        }
        // A name for a map, `let p = (t ∈ [a, b] ↦ f(t))`: a function of the
        // types it takes and gives, as a define of a function on its set is
        // (`define_function`), with that set its domain where it is no
        // whole type of reals or wider.
        if let (MAP, [_, set, _]) = (body.notation(), body.children()) {
            if def.kind.is_some() {
                return Route::no("a define of a map said of a kind");
            }
            let super::super::expr::FunctionTypes { from, to } =
                match self.writer.function_type(&body) {
                    Route::Built(t) => t,
                    Route::Declined(why) => return Route::Declined(why),
                };
            let value = match self.writer.function_printed(&body) {
                Route::Built(v) => v,
                Route::Declined(why) => return Route::Declined(why),
            };
            let whole = super::super::expr::system_of(set).is_some();
            if !whole && from >= super::super::templates::Num::Real {
                match self.writer.numbers_at(set, from) {
                    Route::Built(p) => {
                        self.writer.domains.insert(def.name.clone(), p);
                    }
                    Route::Declined(why) => return Route::Declined(why),
                }
            }
            let ty = LetterType::function(from, to);
            self.name_value(d, &def.name, ty, value, body, depth);
            return Route::Built(());
        }
        // A name for functions combined at each point, `let F = f + h`: a
        // function of the types they take and give, written as a formula
        // writes it, `(f + h)` (`Writer::function_printed`), defined where they all
        // are (`the_domain`).
        if super::super::expr::Pointwise::of(&body).is_some() {
            if def.kind.is_some() {
                return Route::no(
                    "a define of functions combined at each point said of a kind",
                );
            }
            let super::super::expr::FunctionTypes { from, to } =
                match self.writer.function_type(&body) {
                    Route::Built(t) => t,
                    Route::Declined(why) => return Route::Declined(why),
                };
            let value = match self.writer.function_printed(&body) {
                Route::Built(v) => v,
                Route::Declined(why) => return Route::Declined(why),
            };
            if let Route::Built(p) = self.writer.the_domain(&body) {
                self.writer.domains.insert(def.name.clone(), p);
            }
            let ty = LetterType::function(from, to);
            self.name_value(d, &def.name, ty, value, body, depth);
            return Route::Built(());
        }
        // A name for maps between sets composed, `let v = u ∘ r`: a map from
        // what the inner takes to what the outer gives, on the inner's
        // domain.
        if let (COMPOSITION, [_, inner], Some(types), Some(value)) = (
            body.notation(),
            body.children(),
            self.writer.map_types(&body),
            self.writer.map_term(&body),
        ) {
            if def.kind.is_some() {
                return Route::no("a define of a composition said of a kind");
            }
            if let Route::Built(p) = self.writer.the_domain(inner) {
                self.writer.domains.insert(def.name.clone(), p);
            }
            let ty = LetterType::Map {
                from: vec![types.from],
                to: types.to,
            };
            self.name_value(d, &def.name, ty, value, body, depth);
            return Route::Built(());
        }
        // A positive or nonnegative whole number is a natural number named
        // from its kind's fact, whatever its value's type, as `let m ∈ ℕ`
        // names one and as the elaborator puts the name among ℕ's members
        // once the kind is shown (`GOALS.md` decision 20).
        if matches!(
            def.kind.as_deref(),
            Some(
                "a positive integer"
                    | "a natural number"
                    | "a nonnegative integer"
                    | "a natural number or 0"
            )
        ) {
            return self.kinded_witness(d, &def.name, body, depth);
        }
        let ty = match def.kind.as_deref() {
            Some("a real number") => Num::Real,
            Some("a rational number") => Num::Rat,
            Some("an integer") => Num::Int,
            Some("a complex number") => Num::Complex,
            Some(other) => return Route::no(format!("a define of {other}")),
            None => match self.writer.carrier(&body) {
                Route::Built(n) => n,
                Route::Declined(why) => return Route::Declined(why),
            },
        };
        // An integer whose value is wider, `let e = p/d, an integer`: Lean's
        // ℤ division would round, so the name is the number its reason
        // shows the value to be.
        let wider = match self.writer.carrier(&body) {
            Route::Built(n) => n > ty,
            Route::Declined(why) => return Route::Declined(why),
        };
        if def.kind.is_some() && wider {
            return self.kinded_witness(d, &def.name, body, depth);
        }
        let value = match self.writer.number_fixed(&body, ty) {
            Route::Built(v) => v,
            Route::Declined(why) => return Route::Declined(why),
        };
        self.name_value(d, &def.name, LetterType::Number(ty), value, body, depth);
        // A define of a kind whose value is already of the type, `let n =
        // a·b, an integer`: the kind's fact is still a line, proved by the
        // define's reason; none where Lean's types give it, `True` of `let
        // X = A^k − 1, a real number`, as a requires line of that is none.
        if def.kind.is_some() {
            let KindShown { says, proof, .. } = match self.kind_shown(d) {
                Route::Built(s) => s,
                Route::Declined(why) => return Route::Declined(why),
            };
            if says.is_truth() {
                return Route::Built(());
            }
            let line = &self.thm.defines[d];
            let label = line_name(&line.label);
            self.push_at(
                depth,
                Tactic::Have {
                    name: format!("{label}_kind"),
                    says,
                    proof: Box::new(proof),
                },
                line.line,
                Spot::Statement,
            );
        }
        Route::Built(())
    }

    /// What closes a block, a part of one or a theorem once its steps are
    /// written, its last step being `last` and what it owes `owed`, the
    /// goal with the block's lines taken off (`Owed::written`): nothing
    /// after a step shown impossible, which closed it; the two lines a step
    /// written `contradicting N` opposes; and otherwise each part of the
    /// last step's "and" proving the part it owes, as the checker met them
    /// (`CheckedTheorem::ends_met`).
    pub(super) fn closing(&self, last: Option<usize>, owed: Owing) -> Route<Closing> {
        let Some(at) = last else {
            return Route::no("a block with no steps");
        };
        let step = &self.thm.steps[at];
        if step.impossible {
            return Route::Built(Closing::Closed);
        }
        let lean_goal = matches!(owed, Owing::Lean { .. });
        let (owes, owed_nodes) = match owed {
            Owing::Written(Some(owed)) => {
                // Written where the part closes, in its last step's scope.
                let writer = self.writer_of(step);
                let mut owes = Vec::new();
                for o in owed {
                    match writer.formula(o) {
                        Route::Built(p) => owes.push(p),
                        Route::Declined(d) => return Route::Declined(d),
                    }
                }
                (owes, owed.to_vec())
            }
            Owing::Written(None) => (Vec::new(), Vec::new()),
            Owing::Lean { nodes, goal } => (goal, nodes.unwrap_or_default().to_vec()),
        };
        // Two lines that oppose close a contradiction, whose goal is False;
        // a case or a proof block whose assumption cannot hold they close by
        // `absurd`, whatever it owes.
        if let Some(c) = self.rec.contradicted.get(&step.just.line) {
            return self
                .contradiction_closed(step, c, owes.is_empty())
                .map(|t| Closing::Tactic(Box::new(Tactic::Exact(t))));
        }
        if owes.is_empty() {
            return Route::no(format!(
                "{} ends a block that owes nothing it says, and contradicts no line",
                step.called()
            ));
        }
        // How the step meets what it owes, one meeting to each part of its
        // "and", as the checker paired them.
        let Some(meetings) = self.rec.ends_met.get(&step.just.line) else {
            return Route::no(format!(
                "{} ends its block, and the checker recorded no meeting of it with what it owes",
                step.called()
            ));
        };
        let all = match self.claimed_all(step) {
            Route::Built(c) => c,
            Route::Declined(d) => return Route::Declined(d),
        };
        let named = all.iter().filter(|(_, _, says)| !says.is_truth()).count();
        let names = Self::names_of(step, named);
        let mut name_of = names.iter();
        // Each side taken apart at the page's "and", as the checker paired
        // them, not at an "and" Lean's statement alone writes.
        let mut parts = Vec::new();
        for (_, node, says) in &all {
            let proof = match says.is_truth() {
                true => None,
                false => name_of.next().map(|n| super::super::tactics::hyp(n)),
            };
            and_leaves(node, says, proof, &mut parts, &self.writer);
        }
        if owed_nodes.len() != owes.len() {
            return Route::no(format!(
                "{} ends a block whose goal the record says in {} sentences and Lean in {}",
                step.called(),
                owed_nodes.len(),
                owes.len()
            ));
        }
        let mut owed_parts = Vec::new();
        for (node, owe) in owed_nodes.iter().zip(&owes) {
            and_leaves(node, owe, None, &mut owed_parts, &self.writer);
        }
        // A sentence the checker met whole that the record writes out as an
        // "and", on either side, a phrase as its meaning, is met whole here
        // too.
        let mut whole = false;
        if let ([(_, _, says)], [owe], [_]) =
            (all.as_slice(), owes.as_slice(), meetings.as_slice())
        {
            if parts.len() != 1 || owed_parts.len() != 1 {
                parts = vec![(
                    says.clone(),
                    names.first().map(|n| super::super::tactics::hyp(n)),
                )];
                owed_parts = vec![(owe.clone(), None)];
                whole = true;
            }
        }
        if parts.len() != owed_parts.len() || parts.len() != meetings.len() {
            return Route::no(format!(
                "{} ends its block in {} parts, and it owes {}, of which the checker met {}",
                step.called(),
                parts.len(),
                owed_parts.len(),
                meetings.len()
            ));
        }
        let values = self.set_values();
        // The last step that says what is owed as written, each of its parts
        // met as written, proves it by its `have`, the goal's own proof.
        if let ([(_, node, says)], [owe], [name]) =
            (all.as_slice(), owes.as_slice(), names.as_slice())
        {
            // A statement that is no "there is" is no proof of one as it
            // stands: a count Lean asks as some natural number is made
            // below (`count_witness_made`).
            let exists = |p: &Printed| {
                matches!(
                    &p.kind,
                    super::super::doc::TermKind::Quantified {
                        quant: super::super::doc::Quant::Exists,
                        ..
                    }
                )
            };
            if !meetings.is_empty()
                && meetings.iter().all(|met| met.as_written())
                && super::super::doc::forms::casts_differ(says, owe, &values).is_none()
                && exists(says) == exists(owe)
            {
                // A count the step writes in ℕ of a set a line shows finite,
                // which what is owed counts in ℕ∞, |H| of a theorem that does
                // not assume H finite, is taken across (`counts_converted`).
                let line = super::super::tactics::hyp(name);
                // What is owed writes a count of a set the statement does not
                // know finite as some natural number inside a set's property,
                // `{x ∈ V | ∃ m : ℕ, S x.encard = m ∧ Odd m}`, where the step
                // writes its count, each such set finite here: the property
                // opened (`some_counts_opened`), and the counts that are left
                // taken across.
                if says.untyped() != owe.untyped()
                    && owe.has_count(super::super::doc::CountForm::Extended)
                {
                    if let Some(opened) = self.some_counts_opened(node) {
                        let mut finite = Vec::new();
                        for set in self.counted_sets(&[node]) {
                            if self.writer.set_term(&set).built().is_none() {
                                continue;
                            }
                            match self.shown_finite(&set) {
                                Some(f) => finite.push(f),
                                None => {
                                    return Route::no(
                                        "a closing that counts a set not finite here",
                                    )
                                }
                            }
                        }
                        let across = super::conversions::forms_converted(
                            &line,
                            &super::conversions::Conversion {
                                finite: &finite,
                                whole: &[],
                                bound: &[],
                                cast_powers: false,
                                identities: &[],
                                numeral_to_nat: false,
                            },
                            false,
                        );
                        let shown = super::super::tactics::call(
                            "show",
                            vec![super::super::doc::TacticArg::Term(owe.clone())],
                        );
                        return Route::Built(Closing::Tactic(Box::new(Tactic::Seq(
                            vec![shown, opened, tactic_of(&across)],
                        ))));
                    }
                }
                if let Some(converted) =
                    self.counts_converted(line, says, owe, node, None)
                {
                    // The goal shown as the statement writes it first: a
                    // define's `set` writes its name for its value in the
                    // goal, `t '' H` for gH, which the count's rewrite does
                    // not meet.
                    let shown = super::super::tactics::call(
                        "show",
                        vec![super::super::doc::TacticArg::Term(owe.clone())],
                    );
                    return Route::Built(Closing::Tactic(Box::new(Tactic::Seq(vec![
                        shown,
                        Tactic::Exact(converted),
                    ]))));
                }
                // A goal Lean made, an induction's motive at its start, is
                // not the step's line where it casts a numeral up to ℝ, as
                // the motive at 0 holds `((0 : ℤ) : ℝ)` where the page's
                // base writes 0, and Lean does not take the one for the
                // other: the parts below convert it.
                let numeral_cast = lean_goal
                    && super::super::doc::forms::casts_numeral_to_reals(owe)
                    && !super::super::doc::forms::taken_as_is(says, owe, &values);
                // A step that applies a map the proof names, h(x), where what
                // is owed writes its value, 2x + 0, keeps its `have`: its
                // proof rewrites by the map's equation, and what is owed
                // has no h to rewrite.
                let applies_named = |p: &Printed| {
                    p.walk().iter().any(|n| match &n.kind {
                        TermKind::App { head, .. } => match &head.kind {
                            TermKind::Letter(l) => values.contains_key(l),
                            _ => false,
                        },
                        _ => false,
                    })
                };
                if applies_named(says) && !applies_named(owe) {
                    return Route::Built(Closing::Tactic(Box::new(Tactic::Exact(
                        super::super::tactics::hyp(name),
                    ))));
                }
                if !numeral_cast {
                    return Route::Built(Closing::Last(name.clone()));
                }
            }
        }
        let mut proofs = Vec::new();
        // The page's sentence each part is of, where the step's claim has one
        // for each: a count of a set the closing shows finite is of it.
        let page_parts: Vec<&Node> = match all.len() == parts.len() {
            true => all.iter().map(|(_, node, _)| node).collect(),
            false => Vec::new(),
        };
        for (i, (((says, proof), (owe, _)), met)) in
            parts.iter().zip(&owed_parts).zip(meetings).enumerate()
        {
            // A part that counts a finite set in ℤ, ending a block that owes
            // its count as some natural number (`count_witness_made`).
            let counted_set = page_parts
                .get(i)
                .and_then(|n| n.children().first())
                .filter(|c| c.notation() == CARDINALITY)
                .and_then(|c| c.children().first());
            let witness = match (proof, counted_set) {
                (Some(proof), Some(set)) if met.as_written() => {
                    self.count_witness_made(set, proof, says, owe)
                }
                _ => None,
            };
            // A count the step writes in ℕ of a set it shows finite, where
            // what is owed counts it in ℕ∞, |H| of a theorem that does not
            // assume H finite: each such count taken across
            // (`counted_across`).
            let facing = match met.turned {
                true => super::super::doc::forms::turned_statement(says),
                false => says.clone(),
            };
            let counted = match (proof, page_parts.get(i)) {
                (Some(proof), Some(node)) => {
                    let faced = match met.turned {
                        true => turned_proof(proof.clone(), says),
                        false => proof.clone(),
                    };
                    // What the sentence says of its own sets, as the
                    // checker recorded it (`SentenceFinite::by_itself`).
                    let vouched = all
                        .get(i)
                        .and_then(|(at, _, _)| self.sentence_finite(step, *at))
                        .map(|f| &f.by_itself);
                    self.counts_converted(faced, &facing, owe, node, vouched)
                }
                _ => None,
            };
            let proved = match (owe.is_truth(), proof, witness.or(counted)) {
                (true, _, _) => Some(Proved::Term(trivial())),
                (false, _, Some(made)) => Some(Proved::Term(made)),
                // What the step says is the first tree of its meeting with
                // what it owes (`CheckedTheorem::ends_met`).
                (false, Some(proof), None) => {
                    self.met_proof(proof.clone(), says, owe, met, Tree::First)
                }
                (false, None, None) => None,
            };
            match proved {
                Some(p) => proofs.push(p),
                None => {
                    return Route::no(format!(
                        "{} ends its block on {}, met with {} as {met:?}, which no one tactic takes to the other",
                        step.called(),
                        says.text(),
                        owe.text()
                    ))
                }
            }
        }
        let mut assembled = Vec::new();
        match whole {
            true => assembled = proofs,
            false => {
                let mut proofs = proofs.into_iter();
                for (node, owe) in owed_nodes.iter().zip(&owes) {
                    match assembled_as(node, owe, &mut proofs, &self.writer) {
                        Some(p) => assembled.push(p),
                        None => {
                            return Route::no(
                                "an ending whose parts do not make what it owes",
                            )
                        }
                    }
                }
            }
        }
        Route::Built(Closing::Tactic(Box::new(match assembled.len() {
            1 => assembled.remove(0).closer(),
            _ => Tactic::Exact(super::super::expr::anonymous(
                assembled.into_iter().map(Proved::term).collect(),
            )),
        })))
    }

    /// The sets the two count in two forms, `ncard` in one and `encard` in
    /// the other (`forms::FormDifference::Count`), as Lean writes each.
    fn counted_apart(&self, says: &Printed, wanted: &Printed) -> Vec<Printed> {
        let templates = self.sources.templates;
        let widen = |head: &str, at| templates.same_function_at(head, at);
        differences(says, wanted, &widen)
            .into_iter()
            .filter_map(|d| match d {
                FormDifference::Count { line_set, .. } => Some(line_set),
                _ => None,
            })
            .collect()
    }

    /// `wanted` from `proof` of `says`, where the two count sets of `node`,
    /// the page's sentence, in two forms and are otherwise alike: each such
    /// set, shown finite, counted in ℕ (`forms_converted`). None where they
    /// count none apart, or one is not shown finite.
    pub(super) fn counts_converted(
        &self,
        proof: Printed,
        says: &Printed,
        wanted: &Printed,
        node: &Node,
        vouched: Option<&FiniteSets>,
    ) -> Option<Printed> {
        let apart = self.counted_apart(says, wanted);
        if apart.is_empty() {
            return None;
        }
        // A count said to be a number, `(Y.ncard : ℤ) = m`, asked in ℕ∞ at
        // that number's natural form, `Y.encard = ((m.toNat : ℕ) : ℕ∞)`,
        // differs in the number too.
        if let (EQUALITY, [count, value]) = (node.notation(), node.children()) {
            if let Some(Route::Built(met)) =
                self.count_values(count, value, &proof, says, wanted)
            {
                return Some(met);
            }
        }
        // What is finite here; and where the line is a `have` of its own, a
        // part of the last step's "and", what it says of itself (`vouched`),
        // a count it gives as a number at least 1, as that `have` was
        // written (`claimed_all`). A last step of one sentence is the goal's
        // own proof, written in the goal's form, and vouches nothing.
        let mut known = self.writer.finite.clone();
        for (set, why) in vouched.into_iter().flatten() {
            known.entry(set.clone()).or_insert(why.clone());
        }
        let mut finite = Vec::new();
        for set in self.counted_sets(&[node]) {
            // A set counted inside another's condition, of a letter that
            // set binds, {a ∈ E : x is incident with a} of {x ∈ V : …}, has
            // no term of its own here and is not one the two count apart.
            // The set is met as written but for its casts, `2 ∣ m` of
            // `(2 : ℤ) ∣ (m : ℤ)`.
            let Route::Built(written) = self.writer.set_term(&set) else {
                continue;
            };
            if apart
                .iter()
                .any(|a| super::super::doc::forms::alike(a, &written))
            {
                let why = finite::finite_by(&known, &set)?;
                finite.push(ShownFinite {
                    set: written,
                    proof: self.proof_of_finite(&why, &set)?,
                });
            }
        }
        if finite.len() != apart.len() {
            return None;
        }
        let conversion = super::conversions::Conversion {
            finite: &finite,
            whole: &[],
            bound: &[],
            cast_powers: false,
            identities: &[],
            numeral_to_nat: false,
        };
        Some(super::super::tactics::by_term(
            super::conversions::forms_converted(&proof, &conversion, false),
        ))
    }

    /// Whether two statements in the same types are not alike as they stand,
    /// and are alike as `norm_cast` leaves them, every cast of both one it
    /// moves.
    fn casts_alone_apart(&self, says: &Printed, wanted: &Printed) -> bool {
        use super::super::casts::{norm_cast_form, norm_cast_moves_all};
        let values = self.set_values();
        forms::relation_types_agree(says, wanted)
            && !forms::alike_once_set(says, wanted, &values)
            && norm_cast_moves_all(says)
            && norm_cast_moves_all(wanted)
            && forms::alike_once_set(
                &norm_cast_form(says),
                &norm_cast_form(wanted),
                &values,
            )
    }

    /// How `proof`, a line that says `says`, proves `wanted`, the two met as
    /// the checker recorded (`Meeting`): turned round by `.symm`, its
    /// identity elements dropped by `simpa only`, and otherwise as it is,
    /// its casts moved where the writer placed them otherwise on the two.
    /// `line_is` is which of the meeting's two trees the line is, as the
    /// record holding the meeting says: a flip is rewritten from the way
    /// that tree writes it. None for parts paired out of order, which no one
    /// tactic takes.
    pub(super) fn met_proof(
        &self,
        proof: Printed,
        says: &Printed,
        wanted: &Printed,
        met: &Meeting,
        line_is: Tree,
    ) -> Option<Proved> {
        // Parts of a notation that stand in no order, paired in another
        // order. Every such notation is written in one order, so a line and
        // the claim that differ only in the order the page writes them are
        // alike as Lean has them; where the line is the item's statement at
        // the citation's values, its parts as the item has them, it is
        // turned by an exact instance of the notation's swap lemma at each
        // node the checker recorded a flip of (`turning_rewrites`).
        let turned_notations: Vec<&str> = met
            .flips
            .iter()
            .map(|f| f.notation.as_str())
            .filter(|n| super::terms::turns_notation(&self.writer, n))
            .collect();
        if met.permuted && turned_notations.is_empty() {
            return None;
        }
        if !met.drops_identity() && !turned_notations.is_empty() {
            // A flip at the root is the claim's own notation read in another
            // order, which is the whole turn; any other turn is an equation
            // with its sides exchanged, which the lemmas do not do.
            let root_flip = met.flips.iter().any(|f| f.at.is_empty());
            let line = match met.turned && !root_flip {
                true => turned_proof(proof, says),
                false => proof,
            };
            let rewrites = super::terms::flip_rewrites(
                &self.writer,
                &met.flips,
                super::terms::Toward::from_line(line_is),
            )?;
            return Some(Proved::Term(super::terms::rewritten_to(
                line, rewrites, wanted,
            )));
        }
        let (proof, says) = match met.turned {
            true => (
                super::terms::turned_at(proof, says, &met.turns)?,
                forms::turned_statement_at(says, &met.turns),
            ),
            false => (proof, says.clone()),
        };
        // A numeral the writer takes to ℕ on one side, `2 ^ (1 : ℤ).toNat`
        // beside 2 ^ 1, is worked out as identity elements are dropped.
        let to_nat: Vec<&'static str> = match forms::written_alike(&says, wanted) {
            true => Vec::new(),
            false => forms::to_nat_rules(&says)
                .into_iter()
                .chain(forms::to_nat_rules(wanted))
                .collect(),
        };
        // A numeral's `toNat` is worked out by its simprocs (`to_nat_rules`),
        // and the cast of a numeral it leaves, ↑0 beside 0, from ℕ or from
        // ℤ, is that numeral (`casts::NUMERAL_CASTS`).
        if !met.drops_identity() && !to_nat.is_empty() {
            let mut rules = to_nat;
            rules.extend(
                super::super::casts::NUMERAL_CASTS
                    .iter()
                    .filter(|(from, _, _)| matches!(from, Num::Nat | Num::Int))
                    .map(|(_, _, lemma)| *lemma),
            );
            return Some(Proved::Simplified { rules, line: proof });
        }
        if met.drops_identity() {
            // The whole of a type Lean writes where the page names a number
            // system, `∀ x ∈ Set.univ`, is read away first, as Lean's
            // writing alone puts it there (`forms::universe_read`).
            let (mut rules, through) =
                match forms::universe_read(&says, wanted, &self.set_values()) {
                    Some(forms::Meets::Universe { rules, through }) => (rules, through),
                    _ => (Vec::new(), Vec::new()),
                };
            for d in met.identities() {
                let rule = identity_lemma(d)?;
                if !rules.contains(&rule) {
                    rules.push(rule);
                }
            }
            // A 0 or 1 Lean writes cast up, `((1 : ℤ) : ℂ) * T`, is the
            // numeral before the identity is dropped (`cast_unit_lemmas`).
            let units = forms::cast_unit_lemmas(&says)
                .into_iter()
                .chain(forms::cast_unit_lemmas(wanted));
            for rule in to_nat.into_iter().chain(units) {
                if !rules.contains(&rule) {
                    rules.push(rule);
                }
            }
            // The two apart by casts as well once the elements are dropped,
            // `|x − 0| > 0` for a complex item's `‖(x : ℂ)‖ > 0`: dropped
            // from both, then the casts moved.
            let drop = |t: &Printed| forms::with_identities_dropped(t, &rules);
            let (line, asked) = (drop(&says), drop(wanted));
            if through.is_empty() && self.casts_alone_apart(&line, &asked) {
                let laws = rules.iter().map(|r| t::forwards(t::lemma(r))).collect();
                return Some(Proved::Term(t::by_term(doc::Proof::By(t::on_h(
                    &proof,
                    vec![
                        t::simp_only(false, None, laws, Some(t::at_h(true))),
                        t::exact_mod_cast(t::hyp(HELD)),
                    ],
                )))));
            }
            if through.is_empty() {
                return Some(Proved::Simplified { rules, line: proof });
            }
            // Each `set` letter named by its equation first, as a meeting
            // across the whole of a type is (`proof_meeting`).
            let mut by: Vec<Printed> = through.iter().map(|e| t::hyp(e)).collect();
            by.extend(rules.into_iter().map(t::lemma));
            return Some(Proved::Term(t::by_term(doc::Proof::By(t::call(
                "simpa",
                vec![
                    doc::TacticArg::Only,
                    t::rules(by),
                    doc::TacticArg::Using(proof),
                ],
            )))));
        }
        // A root the line writes as the real root and the hypothesis as the
        // complex power, or the other way, crossed once the line is turned,
        // as a line met as written is (`roots_crossed`).
        if let Some(by) = self.roots_crossed(&proof, &says, wanted) {
            return Some(Proved::Term(t::by_term(doc::Proof::By(by))));
        }
        match self.casts_apart(&says, wanted) {
            Some(apart) => cast_proved(apart, proof, &says, wanted),
            None => Some(Proved::Term(proof)),
        }
    }

    /// Keeps a line's sentences under its label. A sentence the writer
    /// states, a step's `have`, keeps what that states (`LineSentence::says`),
    /// which every later reading reads; one Lean states for it, a part an
    /// `obtain` takes from an item, is read as the writer writes its tree.
    pub(super) fn store(&mut self, label: String, said: Vec<LineSentence>) {
        self.trees.insert(label, said);
    }

    /// A line's one sentence that the writer states here as a hypothesis,
    /// a case, an induction's hypothesis, a `let`'s fact or a supposition,
    /// with what Lean is told it says, written now: later readings read it
    /// so, though the writer would write the tree otherwise by then, a
    /// count Lean took in ℕ∞, `V.encard = 2`, before its set was known
    /// finite.
    pub(super) fn stated_here(&self, node: Node, name: String) -> LineSentence {
        Self::stated_with(&self.writer, node, name)
    }

    /// `stated_here`, written with `writer`: an induction's hypothesis, the
    /// body of the owner's claim, in the owner's scope (`writer_of`).
    pub(super) fn stated_with(
        writer: &Writer,
        node: Node,
        name: String,
    ) -> LineSentence {
        LineSentence {
            says: writer.formula(&node).built(),
            ..LineSentence::only(node, name)
        }
    }

    /// What the next `intro` takes as a hypothesis where a part's goal
    /// (`opening_goal`) is an "if" once the part's `intro`s so far are taken
    /// off it, `A` of `A → B`, as Lean states it. None where no goal is
    /// known or it is no "if" there.
    pub(super) fn assumed_here(&self) -> Option<Printed> {
        let open = self.opening_goal.as_ref()?;
        let introduced: usize = self.lines[open.from..]
            .iter()
            .filter(|l| l.depth == open.depth)
            .map(|l| match &l.tactic {
                Tactic::Intro(names) => names.len(),
                _ => 0,
            })
            .sum();
        let goal = goal_after_intros(&open.goal, introduced)?;
        match &bare_term(&goal).kind {
            super::super::doc::TermKind::Infix { op, lhs, .. } if op.symbol == "→" => {
                Some((**lhs).clone())
            }
            _ => None,
        }
    }

    /// The guard of the "for all" the next `intro` opens, `k ∈ Finset.Icc 1
    /// ↑(N + 1)` of `∀ k, k ∈ Finset.Icc 1 ↑(N + 1) → P k`, as Lean states
    /// it in the part's goal (`opening_goal`). None where no goal is known
    /// or the next binder has no guard.
    pub(super) fn next_guard(&self) -> Option<Printed> {
        let open = self.opening_goal.as_ref()?;
        let introduced: usize = self.lines[open.from..]
            .iter()
            .filter(|l| l.depth == open.depth)
            .map(|l| match &l.tactic {
                Tactic::Intro(names) => names.len(),
                _ => 0,
            })
            .sum();
        let goal = goal_after_intros(&open.goal, introduced + 1)?;
        match &bare_term(&goal).kind {
            super::super::doc::TermKind::Infix { op, lhs, .. } if op.symbol == "→" => {
                Some((**lhs).clone())
            }
            _ => None,
        }
    }

    /// What a line says in Lean: as it was stated (`store`), or, of a line
    /// not stated so, as the writer writes its tree now.
    pub(super) fn line_statement(
        &self,
        line: &super::super::algebra::Cited,
    ) -> Route<Printed> {
        match &line.says {
            Some(says) => Route::Built(says.clone()),
            None => self.writer.formula(&line.node),
        }
    }

    /// Whether the equation `define` of a define has the name of a define
    /// standing below it in its value: Lean's `set J := {x ∈ …}` puts
    /// J for that set wherever it stands, in `hD1 : S = |{x ∈ …}|` too, and
    /// `hD1` then gives |J| for the S whose value the page writes out.
    pub(super) fn folded_since(&self, define: &str) -> bool {
        let values = self.set_values();
        let read = |t: &Printed| forms::bound_renamed(bare_term(t)).untyped();
        let from = values.values().skip_while(|v| v.equation != define);
        let mut from = from.map(|v| &v.value);
        let Some(value) = from.next() else {
            return false;
        };
        let parts: Vec<Printed> = value.walk().into_iter().map(read).collect();
        from.any(|later| parts.contains(&read(later)))
    }

    /// `rfl`, where the two sides of the equation `node` are one term once
    /// each `set` letter is its value; any other claim is declined.
    fn sides_by_computing(&self, node: &Node) -> Route<doc::Proof> {
        let claim = match self.writer.formula(node) {
            Route::Built(c) => c,
            Route::Declined(d) => return Route::Declined(d),
        };
        let TermKind::Infix { op, lhs, rhs } = &bare_term(&claim).kind else {
            return Route::no("a claim that is no equation, closed by computing");
        };
        let one =
            op.symbol == "=" && forms::one_term_once_set(lhs, rhs, &self.set_values());
        match one {
            true => Route::Built(doc::Proof::Term(t::hyp("rfl"))),
            false => Route::no("two sides that are not one term by computing"),
        }
    }

    /// The letters the proof so far names by `set`, with their values.
    pub(super) fn set_values(&self) -> super::super::doc::forms::Values {
        self.lines
            .iter()
            .filter_map(|l| match &l.tactic {
                Tactic::Set {
                    name, value, with, ..
                } => Some((
                    name.clone(),
                    super::super::doc::forms::Value {
                        value: value.clone(),
                        equation: with.clone(),
                    },
                )),
                _ => None,
            })
            .collect()
    }

    /// What closes a block on a step written `contradicting N`: the line that
    /// says the other negated, applied to the other, `h₁ h₂`, where the goal
    /// is False, and otherwise `absurd h₂ h₁`; the other turned round where
    /// Lean writes its equation the other way.
    pub(super) fn contradiction_closed(
        &self,
        step: &Step,
        c: &Contradicted,
        to_false: bool,
    ) -> Route<Printed> {
        let own = match self.claim(step) {
            Route::Built(said) => match said.as_slice() {
                [(_, says)] => ProofSays {
                    proof: super::super::tactics::hyp(&Self::names_of(step, 1)[0]),
                    says: says.clone(),
                },
                // Several sentences, which are their "and", joined from the
                // left as the page joins them.
                several => {
                    let names = Self::names_of(step, several.len());
                    let joined = several
                        .iter()
                        .zip(&names)
                        .map(|((_, says), name)| (t::hyp(name), says.clone()))
                        .reduce(|(left, says_left), (right, says_right)| {
                            (
                                super::super::expr::anonymous(vec![left, right]),
                                Printed::infix(
                                    Op::AND,
                                    says_left,
                                    says_right,
                                    LeanType::Prop,
                                ),
                            )
                        });
                    match joined {
                        Some((proof, says)) => ProofSays { proof, says },
                        None => {
                            return Route::no(format!(
                                "{} contradicts a line and claims nothing Lean states",
                                step.called()
                            ))
                        }
                    }
                }
            },
            Route::Declined(d) => return Route::Declined(d),
        };
        let other = match self.line_says(&c.at) {
            Route::Built(o) => o,
            Route::Declined(d) => return Route::Declined(d),
        };
        let (
            ProofSays {
                proof: negation,
                says: says_not,
            },
            ProofSays {
                proof: positive,
                says,
            },
        ) = match c.negated {
            Negating::Step => (own, other),
            Negating::Line => (other, own),
        };
        let Some(denied) = forms::denied(&says_not) else {
            return Route::no(format!(
                "{} contradicts {}, and Lean writes neither as a negation",
                step.called(),
                c.at.line
            ));
        };
        // The one met with what the other denies as the checker met them
        // (`Contradicted::meeting`), the one met the second tree.
        let positive = match self.met_proof(positive, &says, &denied, &c.meeting, Tree::Second)
        {
            Some(Proved::Term(t)) => t,
            Some(other) => other.term(),
            None => {
                return Route::no(format!(
                    "{} contradicts {}: Lean writes the one as {} and the other denies {}, met as {:?}",
                    step.called(),
                    c.at.line,
                    says.text(),
                    denied.text(),
                    c.meeting
                ))
            }
        };
        Route::Built(match to_false {
            true => applied_to(negation, positive),
            false => Printed::applied(
                "absurd",
                super::super::doc::Source::Core,
                vec![positive, negation],
                super::super::doc::LeanType::Prop,
            ),
        })
    }

    /// The fact a substitution is put into, where the checker found it in a
    /// line (`FirstAt`): the sentence or part there, or a fact the line
    /// implies, `k ≤ n` of `k ∈ {1, …, n}`, proved from it (`line_says`).
    pub(super) fn put_into_line(
        &self,
        at: &FirstAt,
    ) -> Route<super::super::algebra::Cited> {
        if at.implied.is_none() {
            // The membership a define says of what it names, m + 1 ∈ ℕ of
            // `let q = m + 1, a natural number`, which stands beside its
            // equation (`line_says`).
            let kind = self
                .trees
                .get(&super::kinds::kind_key(&at.line))
                .filter(|_| at.written.notation() == MEMBERSHIP)
                .and_then(|said| said.first());
            return match kind {
                Some(said) => Route::Built(said.cited()),
                None => self.line_part(at),
            };
        }
        self.line_says(at).map(|ProofSays { proof, says }| {
            super::super::algebra::Cited {
                node: at.written.clone(),
                proof,
                says: Some(says),
            }
        })
    }

    /// What stands where the checker found a fact in a line (`FirstAt`), as
    /// a term that proves it and the statement Lean writes for it: the
    /// sentence at that place, a "for all" of the line read at the block's
    /// letter the step names, `hH1 y`, or one part of either joined by
    /// "and", `hH1.2`.
    pub(super) fn line_says(&self, at: &FirstAt) -> Route<ProofSays> {
        // A membership a define says of the name it gives, `let r = m/p, a
        // natural number`, is the define's kind, kept apart from its
        // equation (`define`). A line citing such a define is given its kind
        // in place of its equation (`Stated::Kind`), so every place the
        // checker records in it is in the kind.
        let kind = self
            .trees
            .get(&super::kinds::kind_key(&at.line))
            .and_then(|said| said.first());
        let found = match kind {
            Some(said) => said.cited(),
            None => match self.line_part(at) {
                Route::Built(f) => f,
                Route::Declined(d) => return Route::Declined(d),
            },
        };
        let Some(rule) = at.implied else {
            return self.line_statement(&found).map(|says| ProofSays {
                proof: found.proof,
                says,
            });
        };
        let says = match self.writer.formula(&at.written) {
            Route::Built(s) => s,
            Route::Declined(d) => return Route::Declined(d),
        };
        self.implied_proof(&found, rule, &says)
            .map(|proof| ProofSays { proof, says })
    }

    /// The proof of a substitution's own equation where no line says it
    /// (`Substituted::from` None), by the source the step names: worked out
    /// by arithmetic or real arithmetic, a `have` proved as the method table
    /// says (`worked_out`, `reals`); or a define of a name, its hypothesis, turned where
    /// the step writes the name on the right. None of any other source.
    pub(super) fn equation_given(
        &self,
        just: &Justification,
    ) -> Option<(Option<Tactic>, GivenEquation)> {
        let rec = self.rec.substituted.get(&just.line)?;
        if rec.from.is_some() {
            return None;
        }
        // Worked out by arithmetic, or by real arithmetic, a `have` its
        // tactic proves.
        let worked = |name: &str, real: bool| {
            let says = self.writer.formula(&rec.equation).built()?;
            let proof = match real {
                true => super::super::reals::real_arithmetic(
                    &self.writer,
                    self.sources.targets,
                    &rec.equation,
                )
                .built()?,
                false => super::super::doc::Proof::By(worked_out(&says).built()?),
            };
            let have = Tactic::Have {
                name: name.to_string(),
                says: says.clone(),
                proof: Box::new(proof),
            };
            Some((
                Some(have),
                GivenEquation {
                    change: super::super::algebra::Cited {
                        node: rec.equation.clone(),
                        proof: t::hyp(name),
                        says: Some(says),
                    },
                    above: None,
                },
            ))
        };
        match just.source.as_ref()? {
            skeleton::Source::Arithmetic => worked("e_arith", false),
            skeleton::Source::RealArithmetic => worked("e_real", true),
            skeleton::Source::At(place) => {
                let label = place.named();
                let d = self.thm.defines.iter().find(|d| d.label == label)?;
                let Route::Built(DefineParts::One(one)) = corpus::define_parts(&d.text)
                else {
                    return None;
                };
                // A define of a name, its equation under the define's label;
                // a function the header lets, its equation at the arguments
                // the record puts in their domains (`domains_read`), `hD1 _
                // h`.
                let equation = match one.params.len() {
                    0 => t::hyp(self.named.get(label)?.first()?),
                    _ => {
                        let hyp = self.header_function_named(label)?;
                        self.header_equation(&hyp, just.line).built()?
                    }
                };
                // Turned where the step writes it the other way round from
                // the define, as the checker found (`define_facing`).
                let proof = faced(equation, rec.define_facing?);
                Some((
                    None,
                    GivenEquation {
                        change: super::super::algebra::Cited {
                            node: rec.equation.clone(),
                            proof,
                            says: None,
                        },
                        above: None,
                    },
                ))
            }
        }
    }

    /// The equation of a function the header lets, its hypothesis `hyp`, at
    /// the argument the reason on `line` gives it: `hD1 _ h`, h what puts the
    /// argument in the domain (`domains_read`), or `hD1 _` where Lean states
    /// the equation of the whole type and asks nothing of the argument.
    fn header_equation(&self, hyp: &str, line: usize) -> Route<Printed> {
        let applications = self.header_applications(hyp, line);
        match applications.first() {
            Some(first) => self.header_applied(hyp, first, None),
            None => self.header_applied(hyp, &[], None),
        }
    }

    /// The record's domain of each argument of each application, on
    /// `line`, of the header function of equation `hyp`, one list to an
    /// application, in the order the arguments are written
    /// (`domains_read`), as the record lists them for each application in
    /// turn.
    pub(super) fn header_applications(
        &self,
        hyp: &str,
        line: usize,
    ) -> Vec<Vec<&AppliedDomain>> {
        let Some(equation) =
            self.header_equations.get(hyp).and_then(HeaderEquation::of)
        else {
            return Vec::new();
        };
        let Some(d) = self.thm.defines.iter().find(|d| line_name(&d.label) == hyp)
        else {
            return Vec::new();
        };
        let entries: Vec<&AppliedDomain> = self
            .rec
            .domains_read
            .get(&line)
            .map(|all| {
                all.iter()
                    .filter(|a| a.define() == Some(d.label.as_str()))
                    .collect()
            })
            .unwrap_or_default();
        entries
            .chunks(equation.arguments.len())
            .map(<[&AppliedDomain]>::to_vec)
            .collect()
    }

    /// The equation of a header function, `hyp`, at one application,
    /// `entries` the record's domain of each argument in order: `hD1 _ h`,
    /// `hD1 _ h1 _ h2`, an argument its equation asks nothing of given `_`
    /// alone, `hD1 _`. h is what puts the argument in its domain, `member`
    /// where that is the claim's member's fact. An argument whose proof has a
    /// tactic block in it is written, `hD1 (0 : ℤ) (by norm_num)`: the block
    /// fixes nothing before it runs, which `simp` asks of its rules.
    pub(super) fn header_applied(
        &self,
        hyp: &str,
        entries: &[&AppliedDomain],
        member: Option<Printed>,
    ) -> Route<Printed> {
        let Some(equation) =
            self.header_equations.get(hyp).and_then(HeaderEquation::of)
        else {
            return Route::no("a header's function with no equation in Lean");
        };
        let mut args = Vec::new();
        for (i, a) in equation.arguments.iter().enumerate() {
            if a.guard.is_none() {
                args.push(elided_term());
                continue;
            }
            let Some(applied) = entries.get(i) else {
                return Route::no("a header's function at an argument with no domain");
            };
            let proof = match self.domain_proof(applied, member.clone()) {
                Route::Built(p) => p,
                Route::Declined(why) => return Route::Declined(why),
            };
            // A proof with a tactic in it, `add_nonneg h (by norm_num)`, is
            // run at an argument Lean has by then, so the argument is
            // written.
            let by_tactic = proof.has(|k| matches!(k, TermKind::By(_)));
            let value = match (by_tactic, &a.letter_ty) {
                (true, LeanType::Num(n)) => {
                    match self.writer.number_fixed(&applied.arg, *n) {
                        Route::Built(v) => v,
                        Route::Declined(why) => return Route::Declined(why),
                    }
                }
                (true, _) => match self.writer.set_term(&applied.arg) {
                    Route::Built(v) => v,
                    Route::Declined(why) => return Route::Declined(why),
                },
                _ => elided_term(),
            };
            args.push(value);
            args.push(proof);
        }
        Route::Built(hyp_applied(hyp, args))
    }

    /// The equation of a define, `hyp`, as `simp` puts it in for the reason on
    /// `line`: the hypothesis, whose condition `omega` shows; or, of a header
    /// function with an argument on a set, `i ∈ Finset.Icc 1 n`, at the
    /// reason's arguments (`header_equation`).
    pub(super) fn define_rule(&self, hyp: &str, line: usize) -> Route<Printed> {
        match self.header_on_a_set(hyp) {
            true => self.header_equation(hyp, line),
            false => Route::Built(t::hyp(hyp)),
        }
    }

    /// The equation of a define, `hyp`, as `simp` puts it in for a
    /// calculation's row (`define_rule`); of a header function with an
    /// argument on a set, at each argument the row's two terms give it,
    /// `hD4 _ hx` and `hD4 _ hy` of a row of A(x) + A(y). A row citing the
    /// define alone gives no reason of its own, so its applications are
    /// recorded by the calculation's line.
    pub(super) fn row_define_rules(
        &self,
        hyp: &str,
        row: CalcRow<'_>,
    ) -> Route<Vec<Printed>> {
        if !self.header_on_a_set(hyp) {
            return Route::Built(vec![t::hyp(hyp)]);
        }
        let terms: Vec<Node> = [&row.terms[row.index], &row.terms[row.index + 1]]
            .into_iter()
            .flat_map(Node::walk)
            .collect();
        let mut applications = self.header_applications(hyp, row.line.line);
        if applications.is_empty() {
            applications = self.header_applications(hyp, row.calculation);
        }
        let mut rules: Vec<Printed> = Vec::new();
        for entries in &applications {
            let in_row = entries
                .iter()
                .all(|e| terms.iter().any(|n| n.spelt_alike(&e.arg)));
            if !in_row {
                continue;
            }
            match self.header_applied(hyp, entries, None) {
                Route::Built(rule) if !rules.contains(&rule) => rules.push(rule),
                Route::Built(_) => {}
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        match rules.is_empty() {
            true => Route::no("a header's function the row applies at no argument"),
            false => Route::Built(rules),
        }
    }

    /// Whether the header function of equation `hyp` has an argument on a
    /// set, `i ∈ Finset.Icc 1 n`, whose membership its equation asks.
    fn header_on_a_set(&self, hyp: &str) -> bool {
        self.header_equations
            .get(hyp)
            .and_then(HeaderEquation::of)
            .is_some_and(|e| {
                e.arguments
                    .iter()
                    .any(|a| a.guard.as_ref().is_some_and(asks_membership))
            })
    }

    /// A header function's equation `hyp` at the argument the step at `line`
    /// gives it, `hD1 i h_i` of a claim "for all i" and `hD1 _ h` of any
    /// other. None where the record puts the argument in no domain.
    pub(super) fn header_equation_of_claim(
        &self,
        hyp: &str,
        line: usize,
    ) -> Option<Printed> {
        let Some(member) = self.claim_member_fact(hyp, line) else {
            return self.header_equation(hyp, line).built();
        };
        let applications = self.header_applications(hyp, line);
        let first = applications.first()?;
        match first.as_slice() {
            [applied] => {
                let domain = self.domain_proof(applied, Some(member.fact)).built()?;
                Some(hyp_applied(hyp, vec![t::hyp(&member.letter), domain]))
            }
            _ => self.header_applied(hyp, first, Some(member.fact)).built(),
        }
    }

    /// The member the step at `line` says its claim of, with its fact as what
    /// puts it in the domain of the header function of equation `hyp`: the
    /// fact itself where it is what the equation asks, and otherwise as
    /// `member_fact` takes it. None of a claim that is no "for all".
    pub(super) fn claim_member_fact(
        &self,
        hyp: &str,
        line: usize,
    ) -> Option<ClaimMember> {
        let step = self.thm.steps.iter().find(|s| s.just.line == line)?;
        let claim = self.tree(&step.claim).built()?;
        if claim.notation() != FOR_ALL {
            return None;
        }
        let (intros, _, writer) = self.peel(&claim);
        let [letter, h] = intros.as_slice() else {
            return None;
        };
        let member = claimed_member(&claim, self.writer.grammar)?.member;
        let asked = self.header_guard(hyp)?.at(letter).untyped();
        let fact = match writer.formula(&member).built()?.untyped() == asked {
            true => t::hyp(h),
            false => super::cited_lines::member_fact(&member, h, &writer).built()?,
        };
        Some(ClaimMember {
            letter: letter.clone(),
            fact,
        })
    }

    /// Whether a header function's equation `hyp` asks a condition of any of
    /// its arguments, so that it is applied to a proof of each.
    pub(super) fn header_asks(&self, hyp: &str) -> bool {
        self.header_equations
            .get(hyp)
            .and_then(HeaderEquation::of)
            .is_some_and(|e| e.arguments.iter().any(|a| a.guard.is_some()))
    }

    /// The condition a header function's equation `hyp` asks of its argument.
    /// None of one said of the whole type, or of any other define.
    pub(super) fn header_guard(&self, hyp: &str) -> Option<HeaderGuard> {
        match &bare_term(self.header_equations.get(hyp)?).kind {
            TermKind::Quantified {
                letter,
                guard: Some(guard),
                ..
            } => Some(HeaderGuard {
                letter: letter.clone(),
                says: (**guard).clone(),
            }),
            _ => None,
        }
    }

    /// The letters defines name, with their values: those the proof names by
    /// `set` (`set_values`), and each function the header lets, `fun m => ∑ j
    /// ∈ Finset.Icc 1 m, j` of `∀ m, 0 < m → S m = ∑ j ∈ Finset.Icc 1 m, j`,
    /// whose equation puts its value in as a `set`'s does.
    pub(super) fn define_values(&self) -> super::super::doc::forms::Values {
        let mut out = self.set_values();
        for (hyp, said) in &self.header_equations {
            let Some(equation) = HeaderEquation::of(said) else {
                continue;
            };
            let value = super::super::doc::forms::Value {
                value: equation.value(),
                equation: hyp.clone(),
            };
            out.entry(equation.name).or_insert(value);
        }
        out
    }

    /// What Lean states a define as, its equation `hyp`: the hypothesis of
    /// one the header lets, and the value `set` gives one of the proof's.
    /// None where it states neither.
    fn define_stated(&self, hyp: &str) -> Option<Printed> {
        self.header_equations.get(hyp).cloned().or_else(|| {
            self.set_values()
                .into_values()
                .find(|v| v.equation == hyp)
                .map(|v| v.value)
        })
    }

    /// The rewrites that take a define by cases to the case the checker
    /// took (`define_cases`), each condition as `case_conditions` proves it.
    /// `hyp` is the define's equation.
    pub(super) fn conditions_put(
        &self,
        taken: &TakenCase,
        hyp: &str,
    ) -> Route<Vec<super::super::doc::Rule>> {
        let stated = self
            .define_stated(hyp)
            .map_or_else(Vec::new, conditions_stated);
        self.case_conditions(taken, &stated).map(|conditions| {
            conditions
                .into_iter()
                .map(super::super::tactics::before)
                .collect()
        })
    }

    /// Each condition of a define by cases passed to reach the case the
    /// checker took: `ite_eq_left h` of one that holds and `ite_eq_right h`
    /// of one that fails, h what the line the record names says or implies
    /// (`line_says`), with each equation the record met turned turned where
    /// it stands (`PassedCondition::meeting`, `turned_as_met`), `0 = b(k)`
    /// for `b(k) = 0`. Each is in the type the define states its condition
    /// in, `stated`, in the define's order: ℤ of `k = 0` whatever the type of
    /// the values is.
    fn case_conditions(
        &self,
        taken: &TakenCase,
        stated: &[Printed],
    ) -> Route<Vec<Printed>> {
        let mut out = Vec::new();
        for (k, condition) in taken.passed.iter().enumerate() {
            let own_type = stated.get(k).and_then(relation_type);
            let Some(at) = &condition.said_by else {
                return Route::no("a case's condition said by no line the step cites");
            };
            let ProofSays { proof: held, says } = match self.line_says(at) {
                Route::Built(found) => found,
                Route::Declined(d) => return Route::Declined(d),
            };
            let met = condition.meeting.as_ref().filter(|m| !m.turns.is_empty());
            let (held, written) = match met {
                Some(met) => {
                    let (Some(proof), Some(written)) = (
                        turned_as_met(held, &says, &at.written, &met.turns),
                        met.with_turned(&at.written),
                    ) else {
                        return Route::no(
                            "a case's condition met turned where no lemma turns it",
                        );
                    };
                    (proof, written)
                }
                None => (held, at.written.clone()),
            };
            // A line Lean states in a narrower type than the define's
            // condition is the condition stated in the define's type: cast
            // up, `(by exact_mod_cast hyp : …)`, or, a fact of numerals alone,
            // `¬ (1/2 : ℚ) < 1/2` beside a define over ℝ, which holds no cast
            // to move, worked out there, `(by norm_num : ¬ (1/2 : ℝ) < 1/2)`.
            // Only numbers are cast, and not a condition of things, t ∉ C.
            let proof = match (relation_type(&says), &own_type) {
                (
                    Some(super::super::doc::LeanType::Num(l)),
                    Some(super::super::doc::LeanType::Num(c)),
                ) if l != *c => {
                    if l > *c {
                        return Route::no(
                            "a case's condition said by a line in a wider type than the define's",
                        );
                    }
                    let restated = match self.writer.closed_formula(&written, *c) {
                        Route::Built(r) => r,
                        Route::Declined(d) => return Route::Declined(d),
                    };
                    let up = match restated.lettered() {
                        false => norm_num_term(),
                        true => super::super::tactics::by_term(
                            super::super::doc::Proof::By(
                                super::super::tactics::exact_mod_cast(held),
                            ),
                        ),
                    };
                    ascribed(up, restated)
                }
                _ => held,
            };
            let lemma = match condition.holds {
                true => "ite_eq_left",
                false => "ite_eq_right",
            };
            out.push(Printed::applied(
                lemma,
                super::super::doc::Source::Core,
                vec![proof],
                super::super::doc::LeanType::Prop,
            ));
        }
        Route::Built(out)
    }
}

/// The condition and what stands otherwise of a term by cases, `c` and `b`
/// of `@ite _ c _ a b`; None of any other term.
fn cased(term: &Printed) -> Option<Cased<'_>> {
    let TermKind::App { head, args, .. } = &bare_term(term).kind else {
        return None;
    };
    let (
        TermKind::Const(c),
        [_, doc::Arg::Explicit(condition), _, _, doc::Arg::Explicit(otherwise)],
    ) = (&head.kind, args.as_slice())
    else {
        return None;
    };
    (c.name == "ite").then_some(Cased {
        condition,
        otherwise,
    })
}

/// A term by cases, `@ite _ c _ a b`, by its condition `c` and what stands
/// otherwise, `b`.
struct Cased<'p> {
    condition: &'p Printed,
    otherwise: &'p Printed,
}

/// The conditions of the first term by cases `stated` writes, as it states
/// them, in order: each case's, through what stands otherwise.
fn conditions_stated(stated: Printed) -> Vec<Printed> {
    let mut out = Vec::new();
    let mut at = stated.walk().into_iter().find(|t| cased(t).is_some());
    while let Some(Cased {
        condition,
        otherwise,
    }) = at.and_then(cased)
    {
        out.push(condition.clone());
        at = Some(otherwise);
    }
    out
}

/// The rule of the sequence `name` in a recursion's hypothesis: what stands
/// right of the equation for its value at a step that is by cases. None
/// where no equation for it is.
fn sequence_rule(stated: Printed, name: &str) -> Option<Printed> {
    let letter = super::super::names::letter(name);
    stated.walk().into_iter().find_map(|t| {
        let TermKind::Infix { op, lhs, rhs } = &t.kind else {
            return None;
        };
        let TermKind::App { head, .. } = &bare_term(lhs).kind else {
            return None;
        };
        let of = matches!(&head.kind, TermKind::Letter(l) if *l == letter);
        (op.symbol == "=" && of && rhs.walk().into_iter().any(|r| cased(r).is_some()))
            .then(|| (**rhs).clone())
    })
}

/// `proof` of `says`, which writes the page's `node`, with each equation
/// a meeting took the other way round turned at its place (`turns`, as
/// `Meeting::turns`): `.symm` or `Ne.symm` where the equation is the whole
/// of it (`turned_proof`), and otherwise carried across the "and", "or" and
/// "not" above it by their congruences, `(and_congr eq_comm Iff.rfl).mp h`.
/// None where an equation stands under anything else. Turning is its own
/// inverse, so a proof of what `node` is turned becomes one of `node` alike.
pub(super) fn turned_as_met(
    proof: Printed,
    says: &Printed,
    node: &Node,
    turns: &[Vec<usize>],
) -> Option<Printed> {
    let whole = match (node.notation(), node.children()) {
        (LOGICAL_NOT, [inner]) if inner.notation() == EQUALITY => vec![vec![0]],
        _ => vec![Vec::new()],
    };
    if turns == whole {
        return Some(super::terms::turned_proof(proof, says));
    }
    let across = turning_iff(node, turns)?;
    Some(applied_to(fields(t::bracket(across), &["mp"]), proof))
}

/// The proof that `node` holds just when it does with the equation at each
/// of `places` turned: `eq_comm` of the equation, the congruence of each
/// "and", "or" and "not" above one, and `Iff.rfl` of a part with none. None
/// where a place is under anything else, or is no equation.
fn turning_iff(node: &Node, places: &[Vec<usize>]) -> Option<Printed> {
    if places.is_empty() {
        return Some(Printed::constant(
            "Iff.rfl",
            doc::Source::Core,
            LeanType::Prop,
        ));
    }
    if node.notation() == EQUALITY && places.iter().all(Vec::is_empty) {
        return Some(Printed::constant(
            "eq_comm",
            doc::Source::Core,
            LeanType::Prop,
        ));
    }
    let congruence = match node.notation() {
        CONJUNCTION => "and_congr",
        DISJUNCTION => "or_congr",
        LOGICAL_NOT => "not_congr",
        _ => return None,
    };
    let mut parts = Vec::new();
    for (k, child) in node.children().iter().enumerate() {
        let inside: Vec<Vec<usize>> = places
            .iter()
            .filter(|p| p.first() == Some(&k))
            .map(|p| p[1..].to_vec())
            .collect();
        parts.push(turning_iff(child, &inside)?);
    }
    let reached = places
        .iter()
        .all(|p| p.first().is_some_and(|k| *k < node.children().len()));
    reached
        .then(|| Printed::applied(congruence, doc::Source::Core, parts, LeanType::Prop))
}
