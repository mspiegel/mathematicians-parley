//! A theorem's header, recursions and given things.

use std::collections::{BTreeMap, BTreeSet};

use super::super::doc::CountForm::{Extended, Natural};
use super::super::doc::{Arg, Brackets, LeanType, Quant, TermKind};
use super::super::expr::Members;
use super::super::tactics as t;
use super::super::templates::Num;
use super::*;
use crate::checker::shapes::Shape;
use crate::citing::HypothesisAt;
use crate::corpus;
use crate::corpus::{Define, DefineLine, DefineParts, RuleText};
use crate::formula::ByShape;
use crate::formula::Sort;
use crate::matching::Defined;
use crate::notations::{IN, INTEGER_RANGE, MEMBERSHIP, NUMBER_SYSTEMS};
use crate::sorts::introduction::Entries;

/// A statement with the numbers a step names as an integer's `toNat` put
/// back as the integers (`put_back`).
pub(super) struct PutBack {
    /// The statement with each such number written as its integer.
    pub(super) left: Printed,
    /// The integers written for them, `2^p − 1`.
    pub(super) integers: Vec<Printed>,
    /// The rewrites, each a name's own equation, that turn the statement
    /// as asked into `left`.
    pub(super) rules: Vec<super::super::doc::Rule>,
}

impl PutBack {
    /// `by rw [rules]; exact proof`, `proof` proving `left`.
    pub(super) fn then(self, proof: Printed) -> Printed {
        t::by_term(super::super::doc::Proof::By(Tactic::Seq(vec![
            t::call("rw", vec![TacticArg::Rules(self.rules)]),
            Tactic::Exact(proof),
        ])))
    }
}

/// Mathlib's lemmas `names`, each a rule used forwards.
pub(super) fn lemma_rules(names: &[&str]) -> Vec<super::super::doc::Rule> {
    names
        .iter()
        .map(|n| super::super::tactics::forwards(super::super::tactics::lemma(n)))
        .collect()
}

/// `tactic`, `simp` or `norm_num`, with `rules` where there are any.
pub(super) fn simp_call(
    tactic: &'static str,
    rules: Vec<super::super::doc::Rule>,
) -> super::super::doc::Proof {
    let args = match rules.is_empty() {
        true => vec![],
        false => vec![TacticArg::Rules(rules)],
    };
    super::super::doc::Proof::By(super::super::tactics::call(tactic, args))
}

/// `0 ≤ v` of a value `v` a row of the closure table (`rules::WHOLE`) puts
/// in ℕ₀, by the row's operation `op`: Lean holds a gcd, lcm or binomial
/// coefficient as a natural number cast up, and a remainder by a divisor
/// not 0 at least 0, the divisor's `0 < n` (`divisor`) turned by
/// `ne_of_gt`. None for any other operation, or a divisor with no bound.
pub(super) fn whole_nonneg(
    op: &str,
    divisor: impl FnOnce() -> Option<Printed>,
) -> Option<Printed> {
    let hole = || {
        Printed::of(
            super::super::doc::TermKind::Elided,
            super::super::doc::LeanType::Prop,
        )
    };
    let mathlib = |name: &str, args: Vec<Printed>| {
        Printed::applied(
            name,
            super::super::doc::Source::Mathlib,
            args,
            super::super::doc::LeanType::Prop,
        )
    };
    match op {
        "cbc" | "cgcd" | "clcm" => Some(mathlib("Nat.cast_nonneg", vec![hole()])),
        "cmo" => {
            let positive = divisor()?;
            Some(mathlib(
                "Int.emod_nonneg",
                vec![
                    hole(),
                    mathlib("ne_of_gt", vec![super::super::tactics::bracket(positive)]),
                ],
            ))
        }
        _ => None,
    }
}

/// The part of `node`, an "and" of the page, that is `written`, with the
/// term that proves it and what Lean states of it: `proof` and `says`
/// taken apart along the "and"s to it, as `conjuncts` takes them. The
/// first such part from the left; None where none is.
pub(super) fn part_written(
    node: &Node,
    proof: Printed,
    says: Option<Printed>,
    written: &Node,
    w: &Writer,
) -> Option<super::super::algebra::Cited> {
    if node.spelt_alike(written) {
        return Some(super::super::algebra::Cited {
            node: node.clone(),
            proof,
            says,
        });
    }
    let AndSides { left, right } = w.and_sides(node)?;
    let (said_left, said_right) = match says.as_ref().and_then(and_sides) {
        Some(AndSides { left: l, right: r }) => (Some(l), Some(r)),
        None => (None, None),
    };
    part_written(left, fields(proof.clone(), &["1"]), said_left, written, w)
        .or_else(|| part_written(right, fields(proof, &["2"]), said_right, written, w))
}

/// A calculation's row as Lean states it: `a ≡ b [ZMOD n]` of a congruence
/// with its modulus `n`, else `a R b` by the relation. None of a relation
/// Lean has no operator for.
pub(super) fn calc_row(
    relation: &str,
    modulus: Option<&Printed>,
    from: &Printed,
    to: &Printed,
) -> Option<Printed> {
    match modulus {
        Some(n) => Some(Printed::of(
            TermKind::ModEq {
                a: Box::new(from.clone()),
                b: Box::new(to.clone()),
                n: Box::new(n.clone()),
            },
            LeanType::Prop,
        )),
        None => Some(Printed::infix(
            super::super::doc::Op::of(relation)?,
            from.clone(),
            to.clone(),
            LeanType::Prop,
        )),
    }
}

/// What `statement` says under its leading "for all"s, `P` of `∀ x ∈ S, ∀
/// y, P`; the statement itself where it opens with none.
pub(super) fn under_for_alls(statement: &Printed) -> &Printed {
    let bare = bare_term(statement);
    match &bare.kind {
        super::super::doc::TermKind::Quantified {
            quant: super::super::doc::Quant::ForAll,
            body,
            ..
        } => under_for_alls(body),
        _ => bare,
    }
}

/// `t` with each natural number cast back to the integer it was taken
/// from, `((u).toNat : ℤ)`, written as that integer `u`, each such `u`
/// pushed to `found`.
pub(super) fn to_nat_casts_removed(t: &Printed, found: &mut Vec<Printed>) -> Printed {
    if let TermKind::Cast {
        inner,
        to: LeanType::Num(Num::Int),
    } = &t.kind
    {
        if let TermKind::ToNat(u) = &unparenthesized(inner).kind {
            found.push((**u).clone());
            return (**u).clone();
        }
    }
    let mut out = t.clone();
    for c in out.children_mut() {
        *c = to_nat_casts_removed(c, found);
    }
    out
}

/// Whether `t` writes the integer `u` outside any `toNat`: `2^p − 1` in
/// `0 < 2^p − 1`, and not in `(2^p − 1).toNat`.
pub(super) fn writes_outside_to_nat(t: &Printed, u: &Printed) -> bool {
    match &t.kind {
        TermKind::ToNat(_) => false,
        _ if bare_term(t).untyped() == bare_term(u).untyped() => true,
        _ => t.children().iter().any(|c| writes_outside_to_nat(c, u)),
    }
}

/// The two sets of a subset, `A ⊆ B`; None of anything else.
fn subset_sides(says: &Printed) -> Option<SetsCarried> {
    match &unparenthesized(says).kind {
        super::super::doc::TermKind::Infix { op, lhs, rhs } if op.symbol == "⊆" => {
            Some(SetsCarried {
                from: (**lhs).clone(),
                into: (**rhs).clone(),
            })
        }
        _ => None,
    }
}

/// The two sets a line carries a membership between (`sets_carried`).
pub(super) struct SetsCarried {
    /// The set a member is taken from, `A` of `A ⊆ B`.
    pub(super) from: Printed,
    /// The set the line puts it in, `B`.
    pub(super) into: Printed,
}

/// The range a term is, `Finset.Icc` or `Set.Icc`, of the set itself or of
/// a membership of it; None of anything else.
pub(super) fn range_head(t: &Printed) -> Option<&'static str> {
    let set = match &bare_term(t).kind {
        TermKind::Infix { op, rhs, .. } if op.symbol == "∈" => bare_term(rhs),
        _ => bare_term(t),
    };
    let TermKind::App { head, .. } = &set.kind else {
        return None;
    };
    ["Finset.Icc", "Set.Icc"]
        .into_iter()
        .find(|name| is_constant(head, name))
}

/// Whether `t` says a term is in a set listed by its members, `x ∈ {1, 2}`.
pub(super) fn listed_membership(t: &Printed) -> bool {
    matches!(
        &bare_term(t).kind,
        TermKind::Infix { op, rhs, .. } if op.symbol == "∈"
            && matches!(&bare_term(rhs).kind, TermKind::Listed { brackets: Brackets::Brace, .. })
    )
}

/// Whether `t` says two pairs are equal, `((a, b) : ℝ × ℝ) = (c, d)`.
pub(super) fn pair_equation(t: &Printed) -> bool {
    let pair = |side: &Printed| {
        let side = match &bare_term(side).kind {
            TermKind::Cast { inner, .. } => bare_term(inner),
            _ => bare_term(side),
        };
        matches!(
            &side.kind,
            TermKind::Listed {
                brackets: Brackets::Round,
                ..
            }
        )
    };
    matches!(
        &bare_term(t).kind,
        TermKind::Infix { op, lhs, rhs } if op.symbol == "=" && pair(lhs) && pair(rhs)
    )
}

/// Whether `t` is the constant `name`, `(Set.univ : Set ℝ)` of `Set.univ`.
pub(super) fn is_constant(t: &Printed, name: &str) -> bool {
    matches!(&bare_term(t).kind, super::super::doc::TermKind::Const(c) if c.name == name)
}

/// The set a statement `Set.MapsTo f X Y` says the map takes X into, Y;
/// None for any other statement.
pub(super) fn maps_to_codomain(statement: &Printed) -> Option<&Printed> {
    maps_to_sets(statement).map(|sets| sets.into)
}

/// The two sets of a statement `Set.MapsTo f X Y`; None for any other
/// statement.
fn maps_to_sets(statement: &Printed) -> Option<MapsToSets<'_>> {
    let TermKind::App { head, args, .. } = &bare_term(statement).kind else {
        return None;
    };
    let [.., Arg::Explicit(from), Arg::Explicit(into)] = args.as_slice() else {
        return None;
    };
    is_constant(head, "Set.MapsTo").then_some(MapsToSets { from, into })
}

/// The sets of `Set.MapsTo f X Y`.
struct MapsToSets<'a> {
    /// The set the map takes, X.
    from: &'a Printed,
    /// The set its values are in, Y.
    into: &'a Printed,
}

/// The sets a line carries a membership between: `A` to `B` of `A ⊆ B`, and
/// `X` to `Y` of `Set.MapsTo f X Y`. None for any other line.
pub(super) fn sets_carried(says: &Printed) -> Option<SetsCarried> {
    subset_sides(says).or_else(|| {
        maps_to_sets(says).map(|sets| SetsCarried {
            from: sets.from.clone(),
            into: sets.into.clone(),
        })
    })
}

/// Whether `statement` is `Set.MapsTo f X Y`.
pub(super) fn is_maps_to(statement: &Printed) -> bool {
    maps_to_codomain(statement).is_some()
}

/// Whether `term` writes a set by a condition, `{n : ℤ | 0 < n}`.
pub(super) fn has_set_builder(term: &Printed) -> bool {
    term.walk().iter().any(|t| {
        matches!(
            &t.kind,
            super::super::doc::TermKind::Bound {
                form: super::super::doc::BoundForm::SetOf,
                ..
            }
        )
    })
}

/// Whether an item's statement, as the writer prints it, counts a set: its
/// count stands in the writer's type, ℤ, where Lean takes the item's own,
/// ℕ or ℕ∞, so no line is known to say it from its printed form.
pub(super) fn item_counts(statement: &Printed) -> bool {
    statement.has_count(Natural) || statement.has_count(Extended)
}

/// What a forward reading of an "if and only if" or an "if" reaches, `B` of
/// `A ↔ B` and of `A → B`; None for another statement.
pub(super) fn consequent(statement: &Printed) -> Option<Printed> {
    match &statement.kind {
        super::super::doc::TermKind::Paren(inner) => consequent(inner),
        super::super::doc::TermKind::Infix { op, rhs, .. }
            if matches!(op.symbol, "↔" | "→") =>
        {
            Some((**rhs).clone())
        }
        _ => None,
    }
}

/// The part of an "and" a projection path takes, `.1.2`, as Lean groups the
/// sentence's parts (`Nest`); None where the sentence has no such part.
pub(super) fn node_along(sentence: &Node, path: &[&str], w: &Writer) -> Option<Node> {
    let nest = super::terms::Nest::of(sentence, w);
    nest.along(path).map(|at| at.whole().clone())
}

/// The part of an "and" a projection path takes, `.1.2`, as Lean writes the
/// "and"; None where the statement has no such part.
pub(super) fn along(statement: &Printed, path: &[&str]) -> Option<Printed> {
    let mut at = statement.clone();
    for side in path {
        let AndSides { left: l, right: r } = and_sides(&at)?;
        at = match *side {
            "1" => l,
            _ => r,
        };
    }
    Some(at)
}

/// The right side of an "if and only if", `B` of `A ↔ B`; None for another
/// statement.
pub(super) fn right_side(statement: &Printed) -> Option<Printed> {
    match &statement.kind {
        super::super::doc::TermKind::Paren(inner) => right_side(inner),
        super::super::doc::TermKind::Infix { op, rhs, .. } if op.symbol == "↔" => {
            Some((**rhs).clone())
        }
        _ => None,
    }
}

/// A "there is" given its witness `value`: what its guard then says, where
/// it has one, and its body at the witness; nothing known of either where
/// `statement` is no "there is" over a type, or is not known.
pub(super) fn exists_at(statement: Option<&Printed>, value: &Printed) -> ExistsAt {
    let unknown = ExistsAt {
        guard: None,
        body: None,
    };
    let Some(statement) = statement else {
        return unknown;
    };
    match &statement.kind {
        TermKind::Paren(inner) => exists_at(Some(inner), value),
        TermKind::Quantified {
            quant: Quant::Exists,
            letter,
            guard,
            body,
            ..
        } => {
            let at =
                |t: &Printed| super::super::doc::forms::substituted(t, letter, value);
            ExistsAt {
                guard: guard.as_deref().map(at),
                body: Some(at(body)),
            }
        }
        _ => unknown,
    }
}

/// What a "there is" says at a witness (`exists_at`).
pub(super) struct ExistsAt {
    /// What its guard says, where it has one and the statement is known.
    pub(super) guard: Option<Printed>,
    /// Its body, where the statement is known.
    pub(super) body: Option<Printed>,
}

/// The symbol of the relation `statement` states, `<` of `0 < x`; None for
/// a statement that is no relation of two sides.
pub(super) fn relation_symbol(statement: &Printed) -> Option<&'static str> {
    match &unparenthesized(statement).kind {
        super::super::doc::TermKind::Infix { op, .. } => Some(op.symbol),
        _ => None,
    }
}

/// `proof` of an order turned by `lemma`, `gt_iff_lt.mp h` of `h : a > b`
/// saying `b < a`.
pub(super) fn turned_order(lemma: &str, proof: Printed) -> Printed {
    Printed::applied(
        lemma,
        super::super::doc::Source::Core,
        vec![proof],
        super::super::doc::LeanType::Prop,
    )
}

/// `term` with its outer brackets taken off.
pub(super) fn unparenthesized(term: &Printed) -> Printed {
    match &term.kind {
        super::super::doc::TermKind::Paren(inner) => unparenthesized(inner),
        _ => term.clone(),
    }
}

/// How many statements Lean's `statement` joins by "and", each function
/// applied taken as its body at its value: `L k ∈ Set.univ ∧ (fun y => ∃ k,
/// …) (L k)` joins two.
pub(super) fn lean_conjuncts(statement: &Printed) -> usize {
    let at = super::super::doc::forms::beta_reduced(&unparenthesized(statement));
    match &at.kind {
        super::super::doc::TermKind::Infix { op, lhs, rhs } if op.symbol == "∧" => {
            lean_conjuncts(lhs) + lean_conjuncts(rhs)
        }
        _ => 1,
    }
}

/// Whether `part` is a fact that a term is in a number system that is a
/// Lean type, ℤ or ℝ, which Lean states by the term's type and not as a
/// fact.
pub(super) fn type_membership(part: &Unfolded) -> bool {
    let Unfolded::Fact { fact, .. } = part else {
        return false;
    };
    match (fact.notation(), fact.children()) {
        (MEMBERSHIP, [_, set]) => super::super::expr::whole_type(set),
        _ => false,
    }
}

/// The proofs `first`, then `rest`, as one anonymous constructor: `rest`'s
/// own parts where it is one, as Lean's "and" and "there is" nest to the
/// right; `first`'s one proof alone where `rest` adds nothing.
pub(super) fn joined(mut first: Vec<Printed>, rest: Printed) -> Printed {
    match rest.kind {
        super::super::doc::TermKind::Listed {
            brackets: super::super::doc::Brackets::Angle,
            items,
        } => first.extend(items),
        _ => first.push(rest),
    }
    super::super::expr::anonymous(first)
}

/// The side of an "if and only if" or an "if" a forward reading starts
/// from, `A` of `A ↔ B` and of `A → B`; None for another statement.
pub(super) fn left_side(statement: &Printed) -> Option<Printed> {
    match &statement.kind {
        super::super::doc::TermKind::Paren(inner) => left_side(inner),
        super::super::doc::TermKind::Infix { op, lhs, .. }
            if matches!(op.symbol, "↔" | "→") =>
        {
            Some((**lhs).clone())
        }
        _ => None,
    }
}

/// A term taken along a projection path, `(t).1.2`.
pub(super) fn projected(term: Printed, path: &[&str]) -> Printed {
    path.iter()
        .fold(super::super::tactics::bracket(term), |inner, field| {
            Printed {
                kind: super::super::doc::TermKind::Field {
                    inner: Box::new(inner),
                    field: field.to_string(),
                },
                ty: None,
            }
        })
}

/// The fields that take sentence `i` of `n` joined by `∧`, which chains to
/// the right: `["1"]`, `["2", "1"]`, …, and the last `["2", "2", …]`.
pub(super) fn projection_path(i: usize, n: usize) -> Vec<&'static str> {
    if n == 1 {
        return Vec::new();
    }
    let mut out = vec!["2"; i];
    if i + 1 < n {
        out.push("1");
    }
    out
}

/// A term's fields taken in turn, `h.2.1`.
pub(super) fn fields(term: Printed, path: &[&str]) -> Printed {
    path.iter().fold(term, |inner, field| Printed {
        kind: super::super::doc::TermKind::Field {
            inner: Box::new(inner),
            field: field.to_string(),
        },
        ty: None,
    })
}

/// The letters that tell the parts of one line apart, by the part's place
/// from 0: a, …, z, then aa, ab, …, as a graph given in full asserts more
/// than twenty-six facts in one line.
pub(super) fn part_suffix(k: usize) -> String {
    let letter = |i: usize| (b'a' + (i % 26) as u8) as char;
    match k < 26 {
        true => letter(k).to_string(),
        false => format!("{}{}", part_suffix(k / 26 - 1), letter(k)),
    }
}

/// Each `let` and `assume` line of a theorem, by its label, with each of
/// its sentences and the Lean name of the hypothesis it is: the label, or
/// `H3a`, `H3b` for a line of several sentences.
pub(super) fn hypothesis_sentences(
    thm: &Theorem,
    rec: &CheckedTheorem,
) -> Vec<(String, Vec<LineSentence>)> {
    let mut out = Vec::new();
    for (i, h) in thm.hypotheses.iter().enumerate() {
        let label = h.label.clone().unwrap_or_else(|| format!("H{}", i + 1));
        let mut nodes: Vec<(usize, Node)> = h
            .body(&thm.path)
            .sentences()
            .iter()
            .enumerate()
            .filter_map(|(at, s)| rec.page.get(s).map(|n| (at, n.clone())))
            .collect();
        // A `let` the page does not read as a formula, `f : A → B be
        // one-to-one`, says what the checker reads it to assert.
        if nodes.is_empty() {
            nodes = rec
                .asserted
                .get(i)
                .cloned()
                .unwrap_or_default()
                .into_iter()
                .enumerate()
                .collect();
        }
        let base = line_name(&label);
        let n = nodes.len();
        let said = nodes
            .into_iter()
            .enumerate()
            .map(|(k, (at, node))| {
                let name = if n == 1 {
                    base.clone()
                } else {
                    format!("{base}{}", part_suffix(k))
                };
                LineSentence::named(at, node, name)
            })
            .collect();
        out.push((label, said));
    }
    out
}

/// A tree of the statement with each name a define of it, or of its file,
/// gives written out as the term it names, as the checker wrote it
/// (`CheckedTheorem::statement_written`); the tree itself where that
/// leaves it as it is.
pub(super) fn defined_out(node: &Node, rec: &CheckedTheorem) -> Node {
    match rec.statement_written.get(&ByShape(node.clone())) {
        Some(written) => written.clone(),
        None => node.clone(),
    }
}

/// The defines a theorem's statement is read with, each a name and the term
/// it stands for, in the order defined.
pub(super) fn statement_terms(rec: &CheckedTheorem) -> Vec<(String, Node)> {
    rec.statement_definitions
        .iter()
        .filter_map(|(name, d)| match d {
            Defined::Term(t) => Some((name.clone(), t.clone())),
            Defined::Rule(_) => None,
        })
        .collect()
}

/// What a citation gives an item's things (`Proof::things_given`).
#[derive(Default)]
pub(super) struct ThingsGiven {
    /// The least type that holds the numbers given each type variable's
    /// things, by the variable.
    pub(super) at: BTreeMap<usize, super::super::templates::Num>,
    /// The type variables whose sets are given sets of numbers, X := {2n :
    /// n ∈ ℤ}.
    pub(super) numbers: BTreeSet<usize>,
    /// What the members are of a set given for each type variable's set
    /// where they are not numbers, sets of integers of X := {e ⊆ {1, …, m}
    /// : |e| = m}.
    pub(super) others: BTreeMap<usize, super::super::expr::Members>,
}

impl ThingsGiven {
    /// The type the numbers given a type variable's things are taken at:
    /// where a set of numbers is given, {m ∈ {1, …, x} : …}, the least that
    /// holds the members of each set given and each member; otherwise at
    /// least the type a calculation's row is worked in, `worked_in`. A row
    /// of ℚ that counts a set of integers leaves its members in ℤ.
    pub(super) fn taken_at(
        &self,
        var: usize,
        worked_in: Option<super::super::templates::Num>,
    ) -> super::super::templates::Num {
        let given = self.at.get(&var).copied();
        match given {
            Some(at) if self.numbers.contains(&var) => at,
            _ => given
                .max(worked_in)
                .unwrap_or(super::super::templates::Num::Nat),
        }
    }

    /// What an item's members are here, its things given numbers or sets
    /// put for them at any depth: a property of sets of α, given sets of
    /// integers, is one of `Set ℤ`. `at` is the type each variable's
    /// numbers are taken at.
    pub(super) fn put(
        &self,
        members: &super::super::expr::Members,
        at: &dyn Fn(&usize) -> super::super::templates::Num,
    ) -> super::super::expr::Members {
        match members {
            Members::Things(var) if self.numbers.contains(var) => {
                Members::Numbers(at(var))
            }
            Members::Things(var) if self.others.contains_key(var) => {
                self.others[var].clone()
            }
            Members::Sets(inner) => Members::Sets(Box::new(self.put(inner, at))),
            other => other.clone(),
        }
    }

    pub(super) fn raise(&mut self, var: usize, n: super::super::templates::Num) {
        let at = self.at.entry(var).or_insert(n);
        *at = (*at).max(n);
    }
}

/// What a theorem states, in Lean.
pub(super) struct Statement {
    /// Its binders, from its `let` and `assume` lines.
    pub(super) binders: Vec<Binder>,
    /// Each sentence of its `then` line.
    pub(super) conclusion: Vec<Concluded>,
}

/// One sentence a theorem concludes: its tree, and its Lean text.
pub(super) struct Concluded {
    pub(super) says: Node,
    pub(super) prop: Printed,
}

/// The number type of `let A be an element` where later lines say A is in
/// sets of numbers, A ∈ ℝ ∖ ℚ: the widest of those sets' types, as the
/// checker records it (`CheckedTheorem::element_systems`). None where no
/// line puts A in a set of numbers.
pub(super) fn element_number_type(
    name: &str,
    rec: &CheckedTheorem,
) -> Option<LetterType> {
    let system = rec.element_systems.get(name)?;
    Some(LetterType::Number(super::super::expr::recorded_set_type(
        *system,
    )))
}

/// The type of `let T be a set` where T is a set of numbers the checker
/// records the system of, T of {1, …, i} ∩ T or D of D ⊆ ℝ
/// (`CheckedTheorem::set_systems`): a set of those. None where it records
/// none.
pub(super) fn recorded_number_set_type(
    name: &str,
    rec: &CheckedTheorem,
) -> Option<LetterType> {
    let system = rec.set_systems.get(name)?;
    Some(LetterType::Set(super::super::expr::Members::Numbers(
        super::super::expr::recorded_set_type(*system),
    )))
}

/// One argument of a function the header lets, as read: its letter, the
/// set it is in, what it is among, and its membership in the set.
pub(super) struct HeaderArgument {
    /// The page's letter, x.
    pub(super) name: String,
    /// The set it is in, with the header's own names written out.
    pub(super) domain: Node,
    /// What it is among: the domain's numbers, integers for ℕ, ℕ₀ or a
    /// range as the writer's sequences take; or the things of a set of
    /// things.
    pub(super) takes: Members,
    /// `x ∈ D`.
    pub(super) member: Node,
}

/// A function the header lets by its value, as read: each argument, in the
/// order the name takes them, and its value.
pub(super) struct HeaderReading {
    pub(super) arguments: Vec<HeaderArgument>,
    pub(super) body: Node,
}

/// What `header_function` reads of a function the header lets, the
/// read-back counts the arithmetic of alike, and `define_several` reads of
/// one of several arguments a proof lets: each argument's set and the
/// value, as the checker read them, with the header's own names written
/// out, as the statement is: the I of p(t) = det(t·I − A) is the identity.
pub(super) fn header_reading(
    writer: &Writer,
    d: &DefineLine,
    def: &Define,
    rec: &CheckedTheorem,
) -> Route<HeaderReading> {
    let mut arguments = Vec::new();
    for param in &def.params {
        let read = match param.domain_written(&d.path, d.line).sentences().as_slice() {
            [one] => rec.page.get(one).map(|n| defined_out(n, rec)),
            _ => None,
        };
        let Some(domain) = read else {
            return Route::no(format!(
                "a function the header lets whose set for {} did not read",
                param.name
            ));
        };
        let Some(takes) = taken_from(writer, &domain) else {
            return Route::no(
                "a function the header lets on no set Lean has a type for",
            );
        };
        let x = Node::name(Sort::none(), &param.name);
        let member = Node::of(IN, Sort::none(), vec![x, domain.clone()]);
        arguments.push(HeaderArgument {
            name: param.name.clone(),
            domain,
            takes,
            member,
        });
    }
    let Some(body) = rule_tree(&def.body, d, rec) else {
        return Route::no("a function the header lets whose value did not read");
    };
    Route::Built(HeaderReading {
        arguments,
        body: defined_out(&body, rec),
    })
}

/// What an argument in `domain` is among: the domain's numbers, integers
/// for ℕ, ℕ₀ or a range as the writer's sequences take; or the things of a
/// set of things. None of a set Lean has no type for.
fn taken_from(writer: &Writer, domain: &Node) -> Option<Members> {
    match super::super::expr::system_of(domain) {
        Some(system) => Some(Members::Numbers(
            super::super::expr::letter_type(system).max(Num::Int),
        )),
        None if domain.notation() == INTEGER_RANGE => Some(Members::Numbers(Num::Int)),
        None => writer.set_members(domain),
    }
}

/// The type of a function a define lets, read as `reading`, and its value
/// as Lean writes it, read with `inside` (`HeaderReading::inside`). Its
/// value a matrix: a map into their type, as a `let` line's `B : {0, …, n}
/// → the n × n matrices over ℂ` is. A set (`set_valued`): a map to sets of
/// the value's members. Of numbers: a function, which of a real or complex
/// argument gives values of at least that type, as continuity and
/// derivatives read it: a step of 0 and 1 on [0, 1] is a function into ℝ.
/// Of things: a map into the members the value is among, or into numbers,
/// |{i ∈ {1, …, j} : y is incident with e(i)}|.
pub(super) fn function_value(
    inside: &Writer,
    reading: &HeaderReading,
    set_valued: bool,
) -> Route<(LetterType, Printed)> {
    let body = &reading.body;
    let from: Vec<Members> =
        reading.arguments.iter().map(|a| a.takes.clone()).collect();
    let numbers: Option<Vec<Num>> = from
        .iter()
        .map(|m| match m {
            Members::Numbers(n) => Some(*n),
            _ => None,
        })
        .collect();
    let map = |to: Members, v: Printed| {
        (
            LetterType::Map {
                from: from.clone(),
                to,
            },
            v,
        )
    };
    if body.sort().is("matrix") {
        return match inside.matrix_term(body) {
            Route::Built(v) => match v.ty.clone() {
                Some(ty) => Route::Built(map(Members::Matrices(Box::new(ty)), v)),
                None => {
                    Route::no("a function a define lets whose value has no Lean type")
                }
            },
            Route::Declined(why) => Route::Declined(why),
        };
    }
    if set_valued {
        return match inside.members_of(body) {
            Some(members) => inside
                .set_term(body)
                .map(|v| map(Members::Sets(Box::new(members)), v)),
            None => Route::no("a function a define lets whose value has no Lean type"),
        };
    }
    match numbers {
        Some(nums) => match inside.carrier(body) {
            Route::Built(to) => {
                let to = nums
                    .iter()
                    .filter(|n| **n >= Num::Real)
                    .fold(to, |to, n| to.max(*n));
                inside
                    .number_fixed(body, to)
                    .map(|v| (LetterType::Function { from: nums, to }, v))
            }
            Route::Declined(why) => Route::Declined(why),
        },
        None => match inside.member_kind(body) {
            Some(to) => inside.set_term(body).map(|v| map(to, v)),
            None => match inside.carrier(body) {
                Route::Built(to) => inside
                    .number_fixed(body, to)
                    .map(|v| map(Members::Numbers(to), v)),
                Route::Declined(why) => Route::Declined(why),
            },
        },
    }
}

impl HeaderReading {
    /// The writer the value is read with: each argument of what it takes,
    /// knowing it is in its set, √x of x ∈ {y ∈ ℝ : y > 0} the real square
    /// root.
    pub(super) fn inside<'a>(&self, writer: &Writer<'a>) -> Writer<'a> {
        let mut w = writer.with_letters(writer.letters.clone());
        for a in &self.arguments {
            w.letters.insert(a.name.clone(), a.takes.letter());
        }
        for a in &self.arguments {
            let x = Node::name(Sort::none(), &a.name);
            w = w.in_domain(&x, &a.domain);
            // A whole number of its domain, k of "for k ∈ ℕ₀" or "for k ∈
            // {0, …, n}": a power to it is a natural power here as on every
            // line that writes the rule out.
            let system = match a.domain.notation() {
                NUMBER_SYSTEMS => super::super::expr::system_of(&a.domain),
                INTEGER_RANGE => {
                    Some(super::super::expr::range_letter_system(&a.domain))
                }
                _ => None,
            };
            if let Some(s @ (System::Positive | System::NonNegative)) = system {
                w.introduce(&a.name, s);
            }
        }
        w
    }
}

/// A function the header lets by its value, `let f(x) = 2x + 1, for x ∈ ℝ`
/// or `let c(j, y) = …, for j ∈ ℕ₀, y ∈ V`: as the page reads a let, a
/// letter taking each argument's numbers or things in turn (integers for
/// ℕ, ℕ₀ or a range, as the writer's sequences do) into the type the value
/// computes in, and its equation for every argument, each guarded by its
/// set where that is no whole type, as one hypothesis named by the label,
/// `∀ j : ℤ, 0 ≤ j → ∀ y : α, y ∈ V → c j y = …`.
pub(super) fn header_function(
    writer: &mut Writer,
    d: &DefineLine,
    def: &Define,
    rec: &CheckedTheorem,
) -> Route<Vec<Binder>> {
    let reading = match header_reading(writer, d, def, rec) {
        Route::Built(r) => r,
        Route::Declined(d) => return Route::Declined(d),
    };
    // Said for every argument of its set: all of a type, or each member of
    // a set, x ∈ D, as the writer writes that membership.
    let mut letters = writer.letters.clone();
    for a in &reading.arguments {
        letters.insert(a.name.clone(), a.takes.letter());
    }
    let outside = writer.with_letters(letters);
    let mut guards = Vec::new();
    for a in &reading.arguments {
        guards.push(match super::super::expr::whole_type(&a.domain) {
            true => None,
            false => match outside.formula(&a.member) {
                Route::Built(g) => Some(g),
                Route::Declined(why) => return Route::Declined(why),
            },
        });
    }
    // The value is read where each argument is in its set: √x of x ∈ {y ∈
    // ℝ : y > 0} the real square root.
    let inside = reading.inside(writer);
    let value = function_value(&inside, &reading, set_valued(rec, &def.name));
    let (ty, value) = match value {
        Route::Built(v) => v,
        Route::Declined(why) => return Route::Declined(why),
    };
    writer.letters.insert(def.name.clone(), ty.clone());
    // Of one argument on a set, D ∖ {c}: that set is its domain, within
    // which its images, preimages and limits are taken (`domain_of`).
    if let [a] = reading.arguments.as_slice() {
        if !super::super::expr::whole_type(&a.domain) {
            let written = match &a.takes {
                Members::Numbers(n) => writer.numbers_at(&a.domain, *n),
                _ => writer.set_term(&a.domain),
            };
            match written {
                Route::Built(p) => {
                    writer.domains.insert(def.name.clone(), p);
                }
                Route::Declined(why) => return Route::Declined(why),
            }
        }
    }
    let f = super::super::names::letter(&def.name);
    // ∀ x : T, guard → ∀ y : U, guard → f x y = value.
    let args: Vec<Printed> = reading
        .arguments
        .iter()
        .map(|a| {
            Printed::letter(
                super::super::names::letter(&a.name),
                a.takes.letter().lean_type(),
            )
        })
        .collect();
    let applied = Printed {
        kind: TermKind::App {
            head: Box::new(Printed::letter(f.clone(), ty.lean_type())),
            args: args.into_iter().map(Arg::Explicit).collect(),
            explicit: false,
        },
        ty: value.ty.clone(),
    };
    let equation = Printed::infix(
        super::super::doc::Op::EQUALS,
        applied,
        value,
        LeanType::Prop,
    );
    let says = reading.arguments.iter().zip(guards).rev().fold(
        equation,
        |body, (a, guard)| {
            Printed::of(
                TermKind::Quantified {
                    quant: Quant::ForAll,
                    letter: super::super::names::letter(&a.name),
                    letter_ty: a.takes.letter().lean_type(),
                    guard: guard.map(Box::new),
                    body: Box::new(body),
                    bounded: false,
                },
                LeanType::Prop,
            )
        },
    );
    Route::Built(vec![
        Binder::Letter {
            name: f.clone(),
            page: def.name.clone(),
            general: false,
            ty,
        },
        Binder::Fact {
            name: line_name(&d.label),
            says,
            at: None,
        },
    ])
}

/// A matrix a define writes entry by entry, as Lean writes it
/// (`entrywise_written`).
pub(super) struct Entrywise {
    /// The bridges' `ofEntries` of its entries.
    pub(super) matrix: Printed,
    /// Its `Matrix` type.
    pub(super) ty: LeanType,
    /// Its letter's type.
    pub(super) letter: LetterType,
}

/// A matrix a define writes entry by entry, `let E(x, y) = …, for x ∈ {1,
/// …, n}, y ∈ {1, …, m}` (`Shapes::entrywise`): the bridges' `ofEntries`
/// of its value at each row and column, of the size and entries the
/// checker found.
pub(super) fn entrywise_written(
    writer: &Writer,
    line: &DefineLine,
    def: &Define,
    rec: &CheckedTheorem,
) -> Route<Entrywise> {
    let [row, column] = def.params.as_slice() else {
        return Route::no("a matrix written entry by entry of other than two indices");
    };
    let Some(Shape {
        rows,
        columns,
        entries,
    }) = rec.shapes.letters.get(&def.name).cloned()
    else {
        return Route::no("a matrix written entry by entry of no size");
    };
    let indices = [row.name.as_str(), column.name.as_str()];
    let values: Vec<&Node> = rec
        .page
        .entries()
        .filter(|(key, _)| key.line == line.line)
        .map(|(_, node)| node)
        .filter(|n| {
            n.notation() != INTEGER_RANGE
                && !(n.is_name() && indices.contains(&n.text().as_str()))
        })
        .collect();
    let [value] = values.as_slice() else {
        return Route::no("a matrix written entry by entry of no one value");
    };
    let map = super::super::expr::EntrywiseMap {
        row: &row.name,
        rows: &rows,
        column: &column.name,
        columns: &columns,
        value,
    };
    let entries = match entries {
        Entries::Real => Num::Real,
        Entries::Complex => Num::Complex,
    };
    let matrix = match writer.entrywise_matrix(&map, entries) {
        Route::Built(m) => m,
        Route::Declined(d) => return Route::Declined(d),
    };
    let Some(ty) = matrix.ty.clone() else {
        return Route::no("a matrix written entry by entry of no type");
    };
    let Some(letter) = super::super::expr::letter_type_of(&ty) else {
        return Route::no("a matrix written entry by entry of no matrix type");
    };
    Route::Built(Entrywise { matrix, ty, letter })
}

/// A matrix the header writes entry by entry, `let C(i, j) = A(i, j) +
/// conj(A(i, j)), for i ∈ {1, …, n}, j ∈ {1, …, n}`: a letter of its
/// `Matrix` type, and its hypothesis, named by the label, that it is the
/// matrix of those entries (`entrywise_written`), as a proof's `set` of it
/// says.
fn header_entrywise(
    writer: &mut Writer,
    d: &DefineLine,
    def: &Define,
    rec: &CheckedTheorem,
) -> Route<Vec<Binder>> {
    let Entrywise { matrix, ty, letter } = match entrywise_written(writer, d, def, rec)
    {
        Route::Built(e) => e,
        Route::Declined(why) => return Route::Declined(why),
    };
    let name = super::super::names::letter(&def.name);
    writer.letters.insert(def.name.clone(), letter.clone());
    let says = Printed::infix(
        super::super::doc::Op::EQUALS,
        Printed::letter(name.clone(), ty),
        matrix,
        LeanType::Prop,
    );
    Route::Built(vec![
        Binder::Letter {
            name,
            page: def.name.clone(),
            general: false,
            ty: letter,
        },
        Binder::Fact {
            name: line_name(&d.label),
            says,
            at: None,
        },
    ])
}

/// A rule of a recursion as the checker read it; None where it read none.
pub(super) fn rule_tree(
    rule: &RuleText,
    d: &DefineLine,
    rec: &CheckedTheorem,
) -> Option<Node> {
    match rule.written(&d.path, d.line).sentences().as_slice() {
        [one] => rec.page.get(one).cloned(),
        _ => None,
    }
}

/// The arithmetic the page writes in the recursions and functions a
/// theorem's header lets, as their hypotheses state them
/// (`header_recursions`): each rule's value, and each k + 1 a rule's head
/// writes.
pub(super) fn recursion_arithmetic(
    writer: &Writer,
    thm: &Theorem,
    rec: &CheckedTheorem,
) -> BTreeMap<String, usize> {
    let mut out = BTreeMap::new();
    for d in thm.defines.iter().filter(|d| !rec.opened_in_proof(thm, d)) {
        match corpus::define_parts(&d.text) {
            Route::Built(DefineParts::Recursion(r)) => {
                for (op, n) in recursion_counts(writer, &r, d, rec) {
                    *out.entry(op).or_insert(0) += n;
                }
            }
            // A function the header lets by its value: the value, which its
            // hypothesis states (`header_function`).
            Route::Built(DefineParts::One(one))
                if !one.params.is_empty()
                    && !rec.shapes.entrywise.contains(&one.name) =>
            {
                let values: Vec<Node> = rec
                    .page
                    .entries()
                    .filter(|(key, _)| key.line == d.line)
                    .map(|(_, n)| n.clone())
                    .filter(|n| !matches!(n.notation(), NUMBER_SYSTEMS | INTEGER_RANGE))
                    .filter(|n| !n.is_name())
                    .collect();
                // The value as `header_function` reads it, knowing its
                // argument is in the set; the rest as it stands.
                let reading = header_reading(writer, d, &one, rec).built();
                let (inside, rest): (Vec<Node>, Vec<Node>) =
                    values.into_iter().partition(|n| {
                        reading.as_ref().is_some_and(|r| r.body.spelt_alike(n))
                    });
                let mut counts = super::super::readback::page_arithmetic(writer, &rest);
                if let Some(r) = &reading {
                    let w = r.inside(writer);
                    for (op, n) in super::super::readback::page_arithmetic(&w, &inside)
                    {
                        *counts.entry(op).or_insert(0) += n;
                    }
                }
                for (op, n) in counts {
                    *out.entry(op).or_insert(0) += n;
                }
            }
            // A matrix the header writes entry by entry: its value, which its
            // hypothesis states, and its rows and its columns, which its
            // `Matrix` type writes each once, as the record sizes it
            // (`header_entrywise`).
            Route::Built(DefineParts::One(one))
                if rec.shapes.entrywise.contains(&one.name) =>
            {
                let mut written: Vec<Node> = rec
                    .page
                    .entries()
                    .filter(|(key, _)| key.line == d.line)
                    .map(|(_, n)| n.clone())
                    .filter(|n| n.notation() != INTEGER_RANGE && !n.is_name())
                    .collect();
                if let Some(shape) = rec.shapes.letters.get(&one.name) {
                    written.extend([shape.rows.clone(), shape.columns.clone()]);
                }
                for (op, n) in super::super::readback::page_arithmetic(writer, &written)
                {
                    *out.entry(op).or_insert(0) += n;
                }
            }
            _ => {}
        }
    }
    out
}

/// The recursions and functions a theorem's header lets, `let F(0) = 0,
/// G(0) = 1, F(k + 1) = G(k), G(k + 1) = F(k) + G(k), for k ∈ ℕ₀`: as the
/// page reads a let, letters for its functions, an integer for each index
/// (`recursion_written`), and its rules one hypothesis named by its label,
/// each rule said for every value of its letters from where their domains
/// start. Of every pair F, G the rules hold of, which agree there, the
/// theorem says what it says of the Fibonacci numbers.
pub(super) fn header_recursions(
    writer: &mut Writer,
    thm: &Theorem,
    rec: &CheckedTheorem,
) -> Route<Vec<Binder>> {
    let mut out = Vec::new();
    for d in thm.defines.iter().filter(|d| !rec.opened_in_proof(thm, d)) {
        let r = match corpus::define_parts(&d.text) {
            Route::Built(DefineParts::Recursion(r)) => r,
            Route::Built(DefineParts::One(one))
                if rec.shapes.entrywise.contains(&one.name) =>
            {
                match header_entrywise(writer, d, &one, rec) {
                    Route::Built(b) => {
                        out.extend(b);
                        continue;
                    }
                    Route::Declined(why) => return Route::Declined(why),
                }
            }
            // A function the header lets by its value, f(x) = 2x + 1, for x
            // ∈ ℝ: a function letter, and that equation for every x.
            Route::Built(DefineParts::One(one)) if !one.params.is_empty() => {
                match header_function(writer, d, &one, rec) {
                    Route::Built(b) => {
                        out.extend(b);
                        continue;
                    }
                    Route::Declined(why) => return Route::Declined(why),
                }
            }
            _ => continue,
        };
        let written = match recursion_written(writer, &r, d, rec) {
            Route::Built(w) => w,
            Route::Declined(why) => return Route::Declined(why),
        };
        for (name, letter) in r.names.iter().zip(&written.letters) {
            writer.letters.insert(name.clone(), written.ty.clone());
            out.push(Binder::Letter {
                name: letter.clone(),
                page: name.clone(),
                general: false,
                ty: written.ty.clone(),
            });
        }
        out.push(Binder::Fact {
            name: line_name(&d.label),
            says: written.said(),
            at: Some(StatedAt::Recursion(d.label.clone())),
        });
    }
    Route::Built(out)
}

/// Hypothesis sentences, each its tree and its Lean name, as `binders`
/// takes them.
/// A hypothesis sentence of a theorem as its statement states it.
pub(super) struct StatedHypothesis {
    /// The sentence with the defines written out (`defined_out`).
    pub(super) node: Node,
    /// Its Lean name.
    pub(super) name: String,
    pub(super) at: HypothesisAt,
}

pub(super) fn asked_of(written: &[StatedHypothesis]) -> Vec<Asked<'_>> {
    written
        .iter()
        .map(|h| Asked {
            node: &h.node,
            name: h.name.clone(),
            at: h.at,
        })
        .collect()
}
