//! The one place Lean text is made from the document model.
//!
//! A term is bracketed only where Lean would read it otherwise: each kind
//! has a precedence, and each place a term stands needs one at least
//! (`Term::at`), as `Printed::at` brackets the writer's text.

use super::tactic::{Location, Pattern, Proof, Tactic, TacticArg, Way};
use super::term::{
    Arg, BoundForm, Brackets, CountForm, LeanType, Level, PostfixMark, PrefixMark,
    Quant, Term, TermKind,
};
use crate::lean::expr::{bracketed, things_name, APP, GENERAL, MAX};
use crate::lean::names;
use crate::lean::templates::Num;

impl LeanType {
    /// How Lean writes the type.
    pub fn text(&self) -> String {
        match self {
            LeanType::Num(n) => n.lean().to_string(),
            LeanType::General => GENERAL.to_string(),
            LeanType::ENat => "ℕ∞".to_string(),
            LeanType::Prop => "Prop".to_string(),
            LeanType::Set(m) => format!("Set {}", bracketed(&m.text())),
            LeanType::Sym2(m) => format!("Sym2 {}", bracketed(&m.text())),
            LeanType::Things(var) => things_name(*var),
            LeanType::Elements(g) => names::letter(g),
            LeanType::GroupRing(g) => {
                format!("MonoidAlgebra (ZMod 2) {}", names::letter(g))
            }
            LeanType::Fun { from, to } => format!("{} → {}", from.text(), to.text()),
            LeanType::Universe => "Type*".to_string(),
            LeanType::Carrier(Level::Zero) => "Type".to_string(),
            LeanType::Carrier(level) => format!("Type {}", level.text()),
            LeanType::GroupOn(g) => format!("Group {g}"),
            LeanType::Subgroup(g) => {
                format!("Subgroup {}", names::letter(g))
            }
            // × binds tighter than →, and groups to the right.
            LeanType::Prod(a, b) => {
                let left = match **a {
                    LeanType::Fun { .. } | LeanType::Prod(..) => {
                        format!("({})", a.text())
                    }
                    _ => a.text(),
                };
                let right = match **b {
                    LeanType::Fun { .. } => format!("({})", b.text()),
                    _ => b.text(),
                };
                format!("{left} × {right}")
            }
            LeanType::Matrix {
                rows,
                columns,
                entries,
            } => format!(
                "Matrix {} {} {}",
                bracketed(&rows.text()),
                bracketed(&columns.text()),
                entries.lean()
            ),
        }
    }
}

impl Term {
    /// The precedence of the term's outermost operator.
    pub fn prec(&self) -> u32 {
        match &self.kind {
            TermKind::By(_) => 0,
            TermKind::App { .. } => APP,
            TermKind::Infix { op, .. } => op.prec,
            TermKind::ModEq { .. } => 50,
            TermKind::Neg(_) => 75,
            TermKind::Quantified { .. } => 0,
            TermKind::Lambda { .. }
            | TermKind::DependentIf { .. }
            | TermKind::Show { .. } => 0,
            // Mathlib's `𝒫` binds at 100.
            TermKind::Prefix { .. } => 100,
            TermKind::Listed { .. }
            | TermKind::Ascribed { .. }
            | TermKind::Postfix { .. }
            | TermKind::Section { .. } => MAX,
            TermKind::Bound { form, .. } => match form {
                BoundForm::BigOp { .. }
                | BoundForm::Union { .. }
                | BoundForm::Inter { .. } => 10,
                BoundForm::SetOf | BoundForm::SetOfMember { .. } => MAX,
            },
            TermKind::Letter(_)
            | TermKind::Const(_)
            | TermKind::Numeral(_)
            | TermKind::Hole(_)
            | TermKind::Elided
            | TermKind::Open
            | TermKind::Enclosed { .. }
            | TermKind::Not(_)
            | TermKind::Cast { .. }
            | TermKind::Count { .. }
            | TermKind::ToNat(_)
            | TermKind::Field { .. }
            | TermKind::Paren(_) => MAX,
        }
    }

    /// The text, bracketed unless it binds at least as tightly as `need`.
    pub fn at(&self, need: u32) -> String {
        if self.prec() >= need {
            self.text()
        } else {
            format!("({})", self.text())
        }
    }

    /// The term as Lean text.
    pub fn text(&self) -> String {
        match &self.kind {
            TermKind::By(proof) => proof.text(),
            TermKind::Letter(name) => name.clone(),
            TermKind::Const(c) => match c.level {
                Some(level) => format!("{}.{{{}}}", c.name, level.text()),
                None => c.name.clone(),
            },
            TermKind::Numeral(digits) => digits.clone(),
            TermKind::Hole(i) => format!("_{i}"),
            TermKind::Elided => "_".to_string(),
            TermKind::Open => "?_".to_string(),
            TermKind::Enclosed { open, close, inner } => {
                format!("{open}{}{close}", inner.text())
            }
            TermKind::ModEq { a, b, n } => {
                format!("{} ≡ {} [ZMOD {}]", a.at(51), b.at(51), n.at(MAX))
            }
            TermKind::App {
                head,
                args,
                explicit,
            } => {
                let mut out = match explicit {
                    true => format!("@{}", head.at(MAX)),
                    false => head.at(MAX),
                };
                for a in args {
                    out.push(' ');
                    out.push_str(&arg_text(a));
                }
                out
            }
            TermKind::Infix { op, lhs, rhs } => {
                let needs = op.needs();
                format!("{} {} {}", lhs.at(needs.lhs), op.symbol, rhs.at(needs.rhs))
            }
            TermKind::Not(p) => format!("¬ {}", p.at(40)),
            TermKind::Neg(x) => format!("-{}", x.at(76)),
            // An application to a `fun` takes its type from what it is
            // given, and Lean gives it the type it is cast to: it elaborates
            // `(LeanBridges.Reasoning.the … : ℂ)` at ℂ, a thing described
            // there. Its own type said first, `((LeanBridges.Reasoning.the …
            // : ℝ) : ℂ)`, casts the real one.
            // An operation of integers, `a ^ n % p`, is elaborated so too, at
            // the type it is cast to; said as an integer first, `((a ^ n % p
            // : ℤ) : ℝ)`, it casts the integer.
            TermKind::Cast { inner, to } => match (&inner.kind, &inner.ty) {
                (TermKind::App { args, .. }, Some(from @ LeanType::Num(_)))
                    if from != to && args.iter().any(Arg::is_fun) =>
                {
                    format!("(({} : {}) : {})", inner.text(), from.text(), to.text())
                }
                (kind, Some(from @ LeanType::Num(Num::Int)))
                    if from != to && integer_operation(kind) =>
                {
                    format!("(({} : {}) : {})", inner.text(), from.text(), to.text())
                }
                _ => format!("({} : {})", inner.text(), to.text()),
            },
            TermKind::Count { set, form } => {
                let field = match form {
                    CountForm::Natural => "ncard",
                    CountForm::Extended => "encard",
                };
                format!("{}.{field}", set.at(MAX))
            }
            // A numeral is bracketed with its type: Lean reads `0.toNat` as a
            // decimal.
            TermKind::ToNat(x) if matches!(x.kind, TermKind::Numeral(_)) => {
                format!("({} : ℤ).toNat", x.text())
            }
            TermKind::ToNat(x) => format!("{}.toNat", x.at(MAX)),
            TermKind::Field { inner, field } => format!("{}.{field}", inner.at(MAX)),
            TermKind::Quantified {
                quant,
                letter,
                letter_ty,
                guard,
                body,
                bounded,
            } => {
                let ty = letter_ty.text();
                // `∀ x ∈ S, body`: the guard `x ∈ S` written as the binder's.
                if let (true, Some(g), Quant::ForAll | Quant::Exists) =
                    (bounded, guard, quant)
                {
                    if let TermKind::Infix { rhs: set, .. } = &g.kind {
                        let mark = match quant {
                            Quant::Exists => "∃",
                            _ => "∀",
                        };
                        return format!(
                            "{mark} {letter} ∈ {}, {}",
                            set.at(51),
                            body.text()
                        );
                    }
                }
                match (quant, guard) {
                    (Quant::Exists, None) => {
                        format!("∃ {letter} : {ty}, {}", body.text())
                    }
                    (Quant::Exists, Some(g)) => {
                        format!("∃ {letter} : {ty}, {} ∧ {}", g.text(), body.at(36))
                    }
                    (Quant::ForAll, None) => {
                        format!("∀ {letter} : {ty}, {}", body.text())
                    }
                    (Quant::ForAll, Some(g)) => {
                        format!("∀ {letter} : {ty}, {} → {}", g.text(), body.at(25))
                    }
                    (Quant::Fun, _) => {
                        format!("fun {letter} : {ty} => {}", body.text())
                    }
                }
            }
            TermKind::Paren(inner) => format!("({})", inner.text()),
            TermKind::Bound {
                form,
                letter,
                letter_ty,
                body,
            } => match form {
                // Mathlib reads a big operator's body at 67.
                BoundForm::BigOp {
                    product,
                    finite,
                    set,
                    need,
                } => {
                    let mark = match product {
                        true => "∏",
                        false => "∑",
                    };
                    let finite = if *finite { "ᶠ" } else { "" };
                    format!(
                        "{mark}{finite} {letter} ∈ {}, {}",
                        set.at(*need),
                        body.at(67)
                    )
                }
                BoundForm::SetOf => {
                    format!("{{{letter} : {} | {}}}", letter_ty.text(), body.at(0))
                }
                BoundForm::SetOfMember { set } => {
                    format!("{{{letter} ∈ {} | {}}}", set.at(0), body.at(0))
                }
                BoundForm::Union { set } => {
                    format!("⋃ {letter} ∈ {}, {}", set.at(MAX), body.at(67))
                }
                BoundForm::Inter { set } => {
                    format!("⋂ {letter} ∈ {}, {}", set.at(MAX), body.at(67))
                }
            },
            TermKind::Lambda { letters, body } => {
                format!("fun {} => {}", letters.join(" "), body.text())
            }
            TermKind::Listed { brackets, items } => {
                let (open, close) = match brackets {
                    Brackets::Angle => ("⟨", "⟩"),
                    Brackets::Brace => ("{", "}"),
                    Brackets::Round => ("(", ")"),
                };
                let items: Vec<String> = items.iter().map(|i| i.at(0)).collect();
                format!("{open}{}{close}", items.join(", "))
            }
            TermKind::Show { says, proof } => {
                format!("show {} {}", says.at(0), proof.at(0))
            }
            TermKind::Ascribed { proof, says } => {
                format!("({} : {})", proof.at(0), says.at(0))
            }
            TermKind::Prefix { mark, inner } => match mark {
                PrefixMark::Powerset => format!("𝒫 {}", inner.at(MAX)),
            },
            TermKind::Postfix { mark, inner } => match mark {
                PostfixMark::Inverse => format!("{}⁻¹", inner.at(MAX)),
            },
            TermKind::Section { op, left } => {
                format!("({} {} ·)", left.at(op.needs().lhs), op.symbol)
            }
            TermKind::DependentIf {
                proof,
                cond,
                yes,
                no,
            } => format!(
                "if {proof} : {} then {} else {}",
                cond.text(),
                yes.at(MAX),
                no.at(MAX)
            ),
        }
    }
}

/// An argument as it stands after what is applied: by place, bracketed as
/// an argument, or by name.
/// Whether a term is an operation, `a ^ n % p`, bracketed or not.
fn integer_operation(kind: &TermKind) -> bool {
    match kind {
        TermKind::Infix { .. } => true,
        TermKind::Paren(inner) => integer_operation(&inner.kind),
        _ => false,
    }
}

fn arg_text(arg: &Arg) -> String {
    match arg {
        Arg::Explicit(t) => t.at(MAX),
        Arg::Named { name, value } => format!("({name} := {})", value.text()),
    }
}

impl Pattern {
    /// The pattern as Lean text: an "or" whose left is an "or" bracketed,
    /// `(a | b) | c`.
    pub fn text(&self) -> String {
        match self {
            Pattern::Name(name) => name.clone(),
            Pattern::Or(left, right) => {
                let left = match **left {
                    Pattern::Or(..) => format!("({})", left.text()),
                    Pattern::Name(_) | Pattern::Each(_) => left.text(),
                };
                format!("{left} | {}", right.text())
            }
            Pattern::Each(each) => {
                let each: Vec<String> = each.iter().map(Pattern::text).collect();
                format!("⟨{}⟩", each.join(", "))
            }
        }
    }
}

impl Tactic {
    /// The tactic as Lean text, on one line.
    pub fn text(&self) -> String {
        match self {
            Tactic::Exact(t) => format!("exact {}", t.text()),
            Tactic::Call { tactic, args } => {
                let mut out = tactic.name().to_string();
                for a in args {
                    out.push(' ');
                    out.push_str(&a.text());
                }
                out
            }
            Tactic::Name { name, term } => format!("have {name} := {}", term.text()),
            Tactic::Fact(term) => format!("have := {}", term.text()),
            Tactic::Seq(ts) => {
                let steps: Vec<String> = ts.iter().map(Tactic::text).collect();
                steps.join("; ")
            }
            Tactic::Group(t) => format!("({})", t.text()),
            Tactic::Have { name, says, proof } => {
                format!("have {name} : {} := {}", says.text(), proof.text())
            }
            Tactic::Comment(text) => format!("-- {text}"),
            Tactic::Bullet(t) => format!("· {}", t.text()),
            Tactic::Intro(names) => format!("intro {}", names.join(" ")),
            Tactic::Rcases { from, pattern } => {
                let from: Vec<String> = from.iter().map(Term::text).collect();
                format!("rcases {} with {}", from.join(", "), pattern.text())
            }
            Tactic::Replace { name, says, proof } => {
                format!("replace {name} : {} := {}", says.text(), proof.text())
            }
            Tactic::Induction { on, using } => {
                format!("induction {} using {} with", on.join(", "), using.text())
            }
            Tactic::Alternative(pattern) => format!("| {pattern} =>"),
            Tactic::Calc { first, links } => {
                let mut out = format!("calc {}", first.at(51));
                for (k, link) in links.iter().enumerate() {
                    let reached = match &link.modulus {
                        Some(m) => format!(
                            "{} {} [ZMOD {}]",
                            link.relation,
                            link.term.at(51),
                            m.text()
                        ),
                        None => format!("{} {}", link.relation, link.term.at(51)),
                    };
                    // A proof of several lines stands under its link,
                    // deeper than the link's own lines.
                    let proof = link.proof.text().replace('\n', "\n    ");
                    match k {
                        0 => out.push_str(&format!(" {reached} := {proof}")),
                        _ => out.push_str(&format!("\n  _ {reached} := {proof}")),
                    }
                }
                out
            }
            Tactic::Obtain { names, says, from } => match says {
                Some(s) => format!(
                    "obtain ⟨{}⟩ : {} := {}",
                    names.join(", "),
                    s.text(),
                    from.text()
                ),
                None => format!("obtain ⟨{}⟩ := {}", names.join(", "), from.text()),
            },
            Tactic::Set {
                name,
                ty,
                value,
                with,
                folds,
            } => format!(
                "set{} {name} : {} := {} with {with}",
                if *folds { "" } else { "!" },
                ty.text(),
                value.text()
            ),
        }
    }
}

impl TacticArg {
    /// What follows a tactic's name, as Lean text.
    pub fn text(&self) -> String {
        match self {
            TacticArg::Term(t) => t.text(),
            TacticArg::Setting { key, value } => format!("({key} := {})", value.text()),
            TacticArg::Only => "only".to_string(),
            TacticArg::Flag(flag) => flag.to_string(),
            TacticArg::Rules(rules) => {
                let rules: Vec<String> = rules
                    .iter()
                    .map(|r| match r.way {
                        Way::Backwards => format!("← {}", r.by.text()),
                        Way::Before => format!("↓{}", r.by.text()),
                        Way::Forwards => r.by.text(),
                    })
                    .collect();
                format!("[{}]", rules.join(", "))
            }
            TacticArg::Using(t) => format!("using {}", t.text()),
            TacticArg::At(places) => {
                let places: Vec<String> = places
                    .iter()
                    .map(|p| match p {
                        Location::Hypothesis(h) => h.clone(),
                        Location::Goal => "⊢".to_string(),
                        Location::Everywhere => "*".to_string(),
                    })
                    .collect();
                format!("at {}", places.join(" "))
            }
        }
    }
}

impl Proof {
    /// The proof as Lean text: a block's tactics each on a line of its
    /// own, two spaces in, the lines a tactic runs over in with it.
    pub fn text(&self) -> String {
        match self {
            Proof::Term(t) => t.text(),
            Proof::By(t) => format!("by {}", t.text()),
            Proof::Block(tactics) => {
                let mut out = String::from("by");
                for t in tactics {
                    out.push_str("\n  ");
                    out.push_str(&t.text().replace('\n', "\n  "));
                }
                out
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::term::{ConstRef, Op, Source};
    use super::*;
    use crate::lean::templates::Num;

    fn letter(name: &str, n: Num) -> Term {
        Term::of(TermKind::Letter(name.to_string()), LeanType::Num(n))
    }

    fn infix(symbol: &str, lhs: Term, rhs: Term, ty: LeanType) -> Term {
        let op = Op::of(symbol).expect("an operator");
        Term::of(
            TermKind::Infix {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
            ty,
        )
    }

    #[test]
    fn a_sum_under_a_product_is_bracketed_and_a_product_under_a_sum_is_not() {
        let int = LeanType::Num(Num::Int);
        let sum = infix(
            "+",
            letter("a", Num::Int),
            letter("b", Num::Int),
            int.clone(),
        );
        let product = infix("*", sum.clone(), letter("c", Num::Int), int.clone());
        assert_eq!(product.text(), "(a + b) * c");
        let other = infix(
            "*",
            letter("a", Num::Int),
            letter("b", Num::Int),
            int.clone(),
        );
        assert_eq!(
            infix("+", other, letter("c", Num::Int), int).text(),
            "a * b + c"
        );
    }

    #[test]
    fn subtraction_brackets_a_difference_on_its_right_only() {
        let int = LeanType::Num(Num::Int);
        let ab = infix(
            "-",
            letter("a", Num::Int),
            letter("b", Num::Int),
            int.clone(),
        );
        let left = infix("-", ab.clone(), letter("c", Num::Int), int.clone());
        let right = infix("-", letter("c", Num::Int), ab, int);
        assert_eq!(left.text(), "a - b - c");
        assert_eq!(right.text(), "c - (a - b)");
    }

    #[test]
    fn a_count_a_cast_and_a_quantifier_print_as_the_writer_writes_them() {
        let set = Term::of(
            TermKind::Letter("d".to_string()),
            LeanType::Set(Box::new(LeanType::Num(Num::Int))),
        );
        let count = Term::of(
            TermKind::Count {
                set: Box::new(set),
                form: CountForm::Natural,
            },
            LeanType::Num(Num::Nat),
        );
        let cast = Term::cast(count, LeanType::Num(Num::Int));
        let m = letter("m", Num::Int);
        let one = Term::of(TermKind::Numeral("1".to_string()), LeanType::Num(Num::Int));
        let claim = infix(
            "=",
            cast,
            infix("-", m, one, LeanType::Num(Num::Int)),
            LeanType::Prop,
        );
        assert_eq!(claim.text(), "(d.ncard : ℤ) = m - 1");
        let quantified = Term::of(
            TermKind::Quantified {
                quant: Quant::Exists,
                letter: "m₀".to_string(),
                letter_ty: LeanType::Num(Num::Nat),
                guard: None,
                body: Box::new(claim),
                bounded: false,
            },
            LeanType::Prop,
        );
        assert_eq!(quantified.text(), "∃ m₀ : ℕ, (d.ncard : ℤ) = m - 1");
    }

    #[test]
    fn named_arguments_print_on_one_line() {
        let item = Term::of(
            TermKind::Const(ConstRef {
                name: "Parley.Items.Stdlib.Counting.mun_card_singleton".to_string(),
                source: Source::Item("Parley.Items.Stdlib.Counting".to_string()),
                level: None,
            }),
            LeanType::Prop,
        );
        let applied = Term::of(
            TermKind::App {
                head: Box::new(item),
                args: vec![Arg::Named {
                    name: "x".to_string(),
                    value: Term::cast(
                        Term::constant(
                            "∅",
                            Source::Core,
                            LeanType::Set(Box::new(LeanType::Things(0))),
                        ),
                        LeanType::Set(Box::new(LeanType::Things(0))),
                    ),
                }],
                explicit: false,
            },
            LeanType::Prop,
        );
        let proof = Proof::By(Tactic::Exact(applied.clone()));
        assert_eq!(
            proof.text(),
            "by exact Parley.Items.Stdlib.Counting.mun_card_singleton (x := (∅ : Set α))"
        );
        let names: Vec<&str> = applied
            .constants()
            .iter()
            .map(|c| c.name.as_str())
            .collect();
        assert_eq!(
            names,
            ["Parley.Items.Stdlib.Counting.mun_card_singleton", "∅"]
        );
    }
}
