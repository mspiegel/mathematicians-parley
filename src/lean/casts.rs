//! Which operations Lean moves a cast through: the facts the writer's
//! closers rest on where a statement it writes and the goal differ only in
//! where casts stand (`docs/LEAN.md`, how a line proves a statement).
//!
//! Each entry says, of one operation and one pair of number types, whether
//! `push_cast` takes `((a ∘ b : {S}) : {T})` to `(a : {T}) ∘ (b : {T})`, and whether
//! `norm_cast` does, which is what `exact_mod_cast` moves casts by. The two
//! differ: `norm_cast` takes `‖(a : ℂ)‖` to `|a|` and `push_cast` does not.
//! A closer chooses `exact_mod_cast` only where every operation between a
//! cast and the top of the statement is one `norm_cast` moves through.
//!
//! The table is checked by Lean: `parley build lean` writes
//! `lean/Parley/Tests/CastTable.lean` from it (`lean_test`), an `example` for
//! each fact, proved by the tactic where the fact says it moves and by
//! `fail_if_success` where it says it does not, so `lake build` fails when
//! an entry is wrong or a Mathlib upgrade changes one.

use super::doc::{Arg, LeanType, Op, Term, TermKind};
use super::templates::Num;

/// An operation the writer writes, as the cast table knows it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CastOp {
    Add,
    Sub,
    Mul,
    Div,
    Neg,
    /// A power to a natural exponent, `a ^ n`.
    NatPow,
    /// A power to an integer exponent, `a ^ k` in a field.
    IntPow,
    Abs,
    /// The norm of a complex number, `‖z‖`.
    Norm,
    /// A real power, `a ^ b` with a real or complex exponent.
    RealPow,
    Sqrt,
    Exp,
    Log,
    Sin,
    Cos,
    Floor,
    /// An integer taken to ℕ, `n.toNat`, of a natural number cast up:
    /// `((a : ℕ) : ℤ).toNat` is a.
    ToNat,
    Sum,
    Prod,
    /// An equation, `a = b`.
    Eq,
    /// An order, `a < b`.
    Lt,
    /// An order, `a ≤ b`.
    Le,
    /// A quotient of numerals, `1 / 3`, in a statement a line says and a
    /// goal asks with its casts set otherwise: `norm_cast` takes a cast
    /// numeral under it to `NNRat.divNat 1 3`, which the goal's `1 / 3` is
    /// not, and `push_cast` takes the cast to the numeral.
    NumeralQuotient,
    /// A power of a numeral to an integer exponent, `3 ^ k`, in a
    /// statement a line says with the power cast up whole and a goal asks
    /// in the wider field: `norm_cast` reads the goal's numeral as cast
    /// from ℕ, which has no such power, and leaves the two apart, and
    /// `push_cast` takes the line's cast to the numeral.
    NumeralIntPow,
    /// A quotient of integers cast up, `(a : ℚ) / (b : ℚ)`, in a statement a
    /// line says and a goal asks with the quotient in a wider field.
    IntegerQuotient,
}

/// A type the table casts between: a number type, or ℕ∞, where a count of
/// any set is, and a calculation's rows over counts are taken.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Carrier {
    Num(Num),
    ENat,
}

impl Carrier {
    /// The type, as the writer names Lean's types.
    pub fn lean_type(self) -> super::doc::LeanType {
        match self {
            Carrier::Num(n) => super::doc::LeanType::Num(n),
            Carrier::ENat => super::doc::LeanType::ENat,
        }
    }

    /// The type a term is in, where the table knows it.
    fn of(ty: &super::doc::LeanType) -> Option<Carrier> {
        match ty {
            super::doc::LeanType::Num(n) => Some(Carrier::Num(*n)),
            super::doc::LeanType::ENat => Some(Carrier::ENat),
            _ => None,
        }
    }
}

/// What `push_cast` and `norm_cast` do with a cast from one type to another
/// around one operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CastFacts {
    pub from: Carrier,
    pub to: Carrier,
    pub push_cast: bool,
    pub norm_cast: bool,
}

/// One operation's facts, and the statement each is checked by: `lhs` the
/// operation in `{S}` cast to `{T}`, `rhs` it on the casts, joined by `=`,
/// or by `↔` for a relation, whose cast sides say what it says uncast; over
/// the letters `binders` declares, each with the two types put for `{S}` and
/// `{T}`.
struct OpTable {
    op: CastOp,
    binders: &'static str,
    lhs: &'static str,
    rhs: &'static str,
    facts: &'static [CastFacts],
}

impl OpTable {
    /// What joins the two sides of its check.
    fn joined_by(&self) -> &'static str {
        match self.op {
            CastOp::Eq | CastOp::Lt | CastOp::Le => "↔",
            CastOp::NumeralQuotient
            | CastOp::NumeralIntPow
            | CastOp::IntegerQuotient => "→",
            _ => "=",
        }
    }

    /// The tactics each fact is checked by. A statement taken from a line
    /// to a goal, `→`, is checked as a closer takes it, the line `h` to the
    /// goal: `norm_cast` on an `↔` or `=` would bring both sides to one form
    /// alike and say nothing of a line against a goal.
    fn tactics(&self) -> CheckTactics {
        match self.op {
            CastOp::NumeralQuotient
            | CastOp::NumeralIntPow
            | CastOp::IntegerQuotient => CheckTactics {
                push_cast: "intro h; push_cast at h ⊢; exact h",
                norm_cast: "intro h; exact_mod_cast h",
            },
            _ => CheckTactics {
                push_cast: "push_cast; try rfl",
                norm_cast: "norm_cast",
            },
        }
    }
}

/// The tactics an operation's two facts are checked by.
struct CheckTactics {
    /// Checks the fact `push_cast`, whether it moves a cast through.
    push_cast: &'static str,
    /// Checks the fact `norm_cast`, whether it moves a cast through.
    norm_cast: &'static str,
}

const fn moves_both(from: Carrier, to: Carrier) -> CastFacts {
    CastFacts {
        from,
        to,
        push_cast: true,
        norm_cast: true,
    }
}

const fn moves_by_norm_cast(from: Carrier, to: Carrier) -> CastFacts {
    CastFacts {
        from,
        to,
        push_cast: false,
        norm_cast: true,
    }
}

const fn stops(from: Carrier, to: Carrier) -> CastFacts {
    CastFacts {
        from,
        to,
        push_cast: false,
        norm_cast: false,
    }
}

const N: Carrier = Carrier::Num(Num::Nat);
const Z: Carrier = Carrier::Num(Num::Int);
const Q: Carrier = Carrier::Num(Num::Rat);
const R: Carrier = Carrier::Num(Num::Real);
const C: Carrier = Carrier::Num(Num::Complex);
/// ℕ∞, where a count of any set is.
const E: Carrier = Carrier::ENat;

/// The lemma that takes a numeral of one type cast up to the numeral in the
/// wider type: `Nat.cast_zero` of `((0 : ℕ) : ℤ)`, `Nat.cast_ofNat` of any
/// other numeral, by the type cast from and the numeral, `n` standing for
/// any but 0 and 1.
pub const NUMERAL_CASTS: &[(Num, &str, &str)] = &[
    (Num::Nat, "n", "Nat.cast_ofNat"),
    (Num::Nat, "0", "Nat.cast_zero"),
    (Num::Nat, "1", "Nat.cast_one"),
    (Num::Int, "n", "Int.cast_ofNat"),
    (Num::Int, "0", "Int.cast_zero"),
    (Num::Int, "1", "Int.cast_one"),
    (Num::Rat, "0", "Rat.cast_zero"),
    (Num::Rat, "1", "Rat.cast_one"),
];

/// Every widening between the number types the writer casts between, and
/// the further ones given after them.
macro_rules! widenings {
    ($($more:expr),*) => {
        &[
            moves_both(N, Z),
            moves_both(N, Q),
            moves_both(N, R),
            moves_both(N, C),
            moves_both(Z, Q),
            moves_both(Z, R),
            moves_both(Z, C),
            moves_both(Q, R),
            moves_both(Q, C),
            moves_both(R, C),
            $($more),*
        ]
    };
}

/// Every widening between the number types the writer casts between.
const WIDENINGS: &[CastFacts] = widenings!();

/// The widenings from a type that has subtraction and negation.
const FROM_RINGS: &[CastFacts] = &[
    moves_both(Z, Q),
    moves_both(Z, R),
    moves_both(Z, C),
    moves_both(Q, R),
    moves_both(Q, C),
    moves_both(R, C),
];

/// The widenings from a field.
const FROM_FIELDS: &[CastFacts] =
    &[moves_both(Q, R), moves_both(Q, C), moves_both(R, C)];

/// The widenings between ordered types, for an order: `push_cast` leaves a
/// cast on each side of it, and `norm_cast` takes the order to the uncast
/// one (`Nat.cast_lt`, `Int.cast_le`, …).
const ORDERED: &[CastFacts] = &[
    moves_by_norm_cast(N, Z),
    moves_by_norm_cast(N, Q),
    moves_by_norm_cast(N, R),
    moves_by_norm_cast(Z, Q),
    moves_by_norm_cast(Z, R),
    moves_by_norm_cast(Q, R),
    moves_by_norm_cast(N, E),
];

/// The widenings a sum is taken through: every one between number types,
/// and a count's from ℕ to ℕ∞, where a calculation adds counts.
const ADDED: &[CastFacts] = widenings!(moves_both(N, E));

const TABLES: &[OpTable] = &[
    OpTable {
        op: CastOp::Add,
        binders: "(a b : {S})",
        lhs: "((a + b : {S}) : {T})",
        rhs: "(a : {T}) + (b : {T})",
        facts: ADDED,
    },
    OpTable {
        op: CastOp::Sub,
        binders: "(a b : {S})",
        lhs: "((a - b : {S}) : {T})",
        rhs: "(a : {T}) - (b : {T})",
        facts: FROM_RINGS,
    },
    OpTable {
        op: CastOp::Mul,
        binders: "(a b : {S})",
        lhs: "((a * b : {S}) : {T})",
        rhs: "(a : {T}) * (b : {T})",
        facts: WIDENINGS,
    },
    OpTable {
        op: CastOp::Div,
        binders: "(a b : {S})",
        lhs: "((a / b : {S}) : {T})",
        rhs: "(a : {T}) / (b : {T})",
        facts: FROM_FIELDS,
    },
    OpTable {
        op: CastOp::Neg,
        binders: "(a : {S})",
        lhs: "((-a : {S}) : {T})",
        rhs: "-(a : {T})",
        facts: FROM_RINGS,
    },
    OpTable {
        op: CastOp::NatPow,
        binders: "(a : {S}) (n : ℕ)",
        lhs: "((a ^ n : {S}) : {T})",
        rhs: "(a : {T}) ^ n",
        facts: WIDENINGS,
    },
    OpTable {
        op: CastOp::IntPow,
        binders: "(a : {S}) (k : ℤ)",
        lhs: "((a ^ k : {S}) : {T})",
        rhs: "(a : {T}) ^ k",
        facts: FROM_FIELDS,
    },
    OpTable {
        op: CastOp::Abs,
        binders: "(a : {S})",
        lhs: "((|a| : {S}) : {T})",
        rhs: "|(a : {T})|",
        facts: &[moves_both(Z, Q), moves_both(Z, R), moves_both(Q, R)],
    },
    OpTable {
        op: CastOp::Norm,
        binders: "(a : {S})",
        lhs: "((|a| : {S}) : ℝ)",
        rhs: "‖(a : {T})‖",
        facts: &[moves_by_norm_cast(R, C)],
    },
    OpTable {
        op: CastOp::RealPow,
        binders: "(a b : {S})",
        lhs: "((a ^ b : {S}) : {T})",
        rhs: "(a : {T}) ^ (b : {T})",
        facts: &[stops(R, C)],
    },
    OpTable {
        op: CastOp::Sqrt,
        binders: "(a : {S})",
        lhs: "((Real.sqrt a : {S}) : {T})",
        rhs: "(a : {T}) ^ ((1 : {T}) / 2)",
        facts: &[stops(R, C)],
    },
    OpTable {
        op: CastOp::Exp,
        binders: "(a : {S})",
        lhs: "((Real.exp a : {S}) : {T})",
        rhs: "Complex.exp (a : {T})",
        facts: &[moves_both(R, C)],
    },
    OpTable {
        op: CastOp::Log,
        binders: "(a : {S})",
        lhs: "((Real.log a : {S}) : {T})",
        rhs: "Complex.log (a : {T})",
        facts: &[stops(R, C)],
    },
    OpTable {
        op: CastOp::Sin,
        binders: "(a : {S})",
        lhs: "((Real.sin a : {S}) : {T})",
        rhs: "Complex.sin (a : {T})",
        facts: &[moves_both(R, C)],
    },
    OpTable {
        op: CastOp::Cos,
        binders: "(a : {S})",
        lhs: "((Real.cos a : {S}) : {T})",
        rhs: "Complex.cos (a : {T})",
        facts: &[moves_both(R, C)],
    },
    OpTable {
        op: CastOp::Floor,
        binders: "(a : {S})",
        lhs: "(⌊a⌋ : ℤ)",
        rhs: "⌊(a : {T})⌋",
        facts: &[moves_by_norm_cast(Q, R)],
    },
    OpTable {
        op: CastOp::ToNat,
        binders: "(a : {S})",
        lhs: "((a : {S}) : {T}).toNat",
        rhs: "a",
        facts: &[moves_both(N, Z)],
    },
    OpTable {
        op: CastOp::Sum,
        binders: "(s : Finset ℕ) (f : ℕ → {S})",
        lhs: "((∑ i ∈ s, f i : {S}) : {T})",
        rhs: "∑ i ∈ s, (f i : {T})",
        facts: WIDENINGS,
    },
    OpTable {
        op: CastOp::NumeralQuotient,
        binders: "(x : {S})",
        lhs: "((1 : {S}) : {T}) / 3 ≤ (x : {T})",
        rhs: "(1 : {T}) / 3 ≤ (x : {T})",
        facts: &[
            CastFacts {
                from: Z,
                to: Q,
                push_cast: true,
                norm_cast: false,
            },
            CastFacts {
                from: Z,
                to: R,
                push_cast: true,
                norm_cast: false,
            },
            CastFacts {
                from: Q,
                to: R,
                push_cast: true,
                norm_cast: false,
            },
        ],
    },
    OpTable {
        op: CastOp::NumeralIntPow,
        binders: "(x : {T}) (k : ℤ)",
        lhs: "x = (((3 : {S}) ^ k : {S}) : {T})",
        rhs: "x = (3 : {T}) ^ k",
        facts: &[CastFacts {
            from: Q,
            to: R,
            push_cast: true,
            norm_cast: false,
        }],
    },
    OpTable {
        op: CastOp::IntegerQuotient,
        binders: "(a b : ℤ) (x : {S})",
        lhs: "x = (a : {S}) / (b : {S})",
        rhs: "(x : {T}) = (a : {T}) / (b : {T})",
        facts: &[moves_by_norm_cast(Q, R)],
    },
    OpTable {
        op: CastOp::Eq,
        binders: "(a b : {S})",
        lhs: "((a : {S}) : {T}) = ((b : {S}) : {T})",
        rhs: "a = b",
        facts: &[
            moves_by_norm_cast(N, Z),
            moves_by_norm_cast(N, Q),
            moves_by_norm_cast(N, R),
            moves_by_norm_cast(N, C),
            moves_by_norm_cast(Z, Q),
            moves_by_norm_cast(Z, R),
            moves_by_norm_cast(Z, C),
            moves_by_norm_cast(Q, R),
            moves_by_norm_cast(Q, C),
            moves_by_norm_cast(R, C),
            moves_by_norm_cast(N, E),
        ],
    },
    OpTable {
        op: CastOp::Lt,
        binders: "(a b : {S})",
        lhs: "((a : {S}) : {T}) < ((b : {S}) : {T})",
        rhs: "a < b",
        facts: ORDERED,
    },
    OpTable {
        op: CastOp::Le,
        binders: "(a b : {S})",
        lhs: "((a : {S}) : {T}) ≤ ((b : {S}) : {T})",
        rhs: "a ≤ b",
        facts: ORDERED,
    },
    OpTable {
        op: CastOp::Prod,
        binders: "(s : Finset ℕ) (f : ℕ → {S})",
        lhs: "((∏ i ∈ s, f i : {S}) : {T})",
        rhs: "∏ i ∈ s, (f i : {T})",
        facts: WIDENINGS,
    },
];

/// What `push_cast` and `norm_cast` do with a cast from `from` to `to`
/// around `op`; None where the table has no entry, which a closer takes as
/// moving by neither.
pub fn facts(op: CastOp, from: Carrier, to: Carrier) -> Option<CastFacts> {
    TABLES
        .iter()
        .filter(|t| t.op == op)
        .flat_map(|t| t.facts)
        .find(|f| f.from == from && f.to == to)
        .copied()
}

/// The Lean file that checks every entry: for each operation and pair, its
/// equation proved by each tactic the entry says moves the cast, and the
/// tactic shown to fail where it says it does not.
pub fn lean_test(module: &str) -> String {
    let mut out = String::from(
        "module\n\npublic import Mathlib\n\n/-! Written from the cast table (`src/lean/casts.rs`) by parley build lean. -/\n\npublic section\n\nset_option linter.unusedTactic false\n\n",
    );
    out.push_str(&format!("namespace {module}\n\n"));
    for table in TABLES {
        for f in table.facts {
            let (s, t) = (f.from.lean_type().text(), f.to.lean_type().text());
            let put = |text: &str| text.replace("{S}", &s).replace("{T}", &t);
            let equation = format!(
                "{} {} {}",
                put(table.lhs),
                table.joined_by(),
                put(table.rhs)
            );
            let binders = put(table.binders);
            // A fact that the tactic moves the cast is the equation proved
            // by it; one that it does not, the tactic failing on it, with
            // nothing left unproved.
            // The letters the binders give, which the failing check takes by
            // name, as the proving one has them.
            let names: Vec<&str> = binders
                .split(['(', ')'])
                .filter_map(|group| group.split(':').next())
                .flat_map(str::split_whitespace)
                .collect();
            let names = names.join(" ");
            let checked = |tactic: &str, moves: bool| {
                match moves {
                true => format!("example {binders} : {equation} := by {tactic}\n"),
                false => format!(
                    "example : True := by\n  fail_if_success (have : ∀ {binders}, {equation} := by intro {names}; {tactic})\n  trivial\n"
                ),
            }
            };
            out.push_str(&format!(
                "-- {:?} {s} to {t}: push_cast {}, norm_cast {}\n",
                table.op,
                if f.push_cast { "moves" } else { "stops" },
                if f.norm_cast { "moves" } else { "stops" },
            ));
            let tactics = table.tactics();
            out.push_str(&checked(tactics.push_cast, f.push_cast));
            out.push_str(&checked(tactics.norm_cast, f.norm_cast));
            out.push('\n');
        }
    }
    out.push_str(&format!("end {module}\n"));
    out
}

/// Whether `norm_cast` moves every cast in `term`, a statement as the writer
/// writes it, to where it stands nowhere but on letters and numerals: each
/// operation between a cast and the top is one the table says `norm_cast`
/// moves a cast of that pair of types through. `exact_mod_cast` closes a
/// goal from a term whose statement differs from it only in casts where
/// this holds of both, as `norm_cast` brings both to the same form. A cast
/// of a term to its own type is no cast.
pub fn norm_cast_moves_all(term: &Term) -> bool {
    moves_all(term, &[], Mover::NormCast)
}

/// Whether `norm_cast` takes a relation with each side cast up as a whole to
/// the type `to`, `((a : ℤ) : ℝ) < ((b : ℤ) : ℝ)`, back to `relation` itself,
/// `a < b`: the table says it moves a cast of that pair of types through the
/// relation (`Nat.cast_lt`, `Int.cast_inj`, …). What stands inside each side
/// is alike in the two and moves nowhere.
pub fn norm_cast_lifts_relation(relation: &Term, to: &super::doc::LeanType) -> bool {
    let Some((relation, op)) = relation_op(relation) else {
        return false;
    };
    let from = super::doc::forms::relation_type(relation);
    match (from.as_ref().and_then(Carrier::of), Carrier::of(to)) {
        (Some(from), Some(to)) if from != to => {
            facts(op, from, to).is_some_and(|f| f.norm_cast)
        }
        _ => false,
    }
}

/// The relation, out of its brackets, and the operation the table names it
/// by: `=` and `≠` by `Eq`, the orders by `Lt` and `Le`. None of any other
/// term.
fn relation_op(relation: &Term) -> Option<(&Term, CastOp)> {
    let relation = match &relation.kind {
        TermKind::Paren(inner) => inner,
        _ => relation,
    };
    let TermKind::Infix { op, .. } = &relation.kind else {
        return None;
    };
    let op = match op.symbol {
        "=" | "≠" => CastOp::Eq,
        "<" | ">" => CastOp::Lt,
        "≤" | "≥" => CastOp::Le,
        _ => return None,
    };
    Some((relation, op))
}

/// Whether two relations in types neither widens to, `¬ ((n : ℕ) : ℕ∞) =
/// ((0 : ℕ) : ℕ∞)` and `¬ (n : ℤ) = 0`, are the one relation in a narrower
/// type cast up to each: every side of both is a cast from that type or a
/// numeral, and the table says `norm_cast` takes the relation in each type
/// down to it (`Nat.cast_inj`, `ENat.coe_inj`, …).
fn lowered_alike(says: &Term, claim: &Term, s: Carrier, c: Carrier) -> bool {
    let (Some((says, op)), Some((claim, claim_op))) =
        (relation_op(says), relation_op(claim))
    else {
        return false;
    };
    let lowers =
        |from: Carrier, to: Carrier| facts(op, from, to).is_some_and(|f| f.norm_cast);
    op == claim_op
        && [N, Z, Q, R].into_iter().any(|b| {
            b != s
                && b != c
                && lowers(b, s)
                && lowers(b, c)
                && sides_cast_from(says, b)
                && sides_cast_from(claim, b)
        })
}

/// Whether each side of the relation is a cast up from `from` or a numeral.
fn sides_cast_from(relation: &Term, from: Carrier) -> bool {
    let TermKind::Infix { lhs, rhs, .. } = &relation.kind else {
        return false;
    };
    cast_from(lhs, from) && cast_from(rhs, from)
}

/// Whether the term is a cast up from `from`, `(n : ℤ)` of n in ℕ, or a
/// numeral.
fn cast_from(term: &Term, from: Carrier) -> bool {
    match &term.kind {
        TermKind::Paren(inner) => cast_from(inner, from),
        TermKind::Numeral(_) => true,
        TermKind::Cast { inner, .. } => {
            inner.ty.as_ref().and_then(Carrier::of) == Some(from)
        }
        _ => false,
    }
}

/// Whether the table says `exact_mod_cast` takes `says` to `claim`: every
/// cast of both moves (`norm_cast_moves_all`), and each relation of the one
/// is in the type of the other's, or is one `norm_cast` takes to it
/// (`norm_cast_lifts_relation`), under the same binders, "and"s, "or"s,
/// arrows and "not"s. Both are read as Lean's notations unfold, `a > b` as
/// `b < a`.
pub fn norm_cast_crosses(says: &Term, claim: &Term) -> bool {
    let read = super::doc::forms::unfolded;
    let (says, claim) = (read(says), read(claim));
    // A quotient of integers in ℚ is taken to the one in ℝ as it stands,
    // where the table says so: none of its casts has to move through it.
    let quotients = facts(CastOp::IntegerQuotient, Q, R).is_some_and(|f| f.norm_cast);
    let held = |t: &Term| match quotients {
        true => integer_quotients_held(t),
        false => t.clone(),
    };
    norm_cast_moves_all(&held(&says))
        && norm_cast_moves_all(&held(&claim))
        && relations_cross(&says, &claim)
}

/// The term with each quotient of integers cast to ℚ or ℝ read as one letter
/// of its type. One of integers themselves, which Lean rounds, is left.
fn integer_quotients_held(term: &Term) -> Term {
    let cast_integer = |t: &Term, ty: &super::doc::LeanType| {
        let mut at = t;
        while let TermKind::Paren(inner) = &at.kind {
            at = inner;
        }
        matches!(&at.kind, TermKind::Cast { inner, to } if to == ty
            && matches!(inner.kind, TermKind::Letter(_))
            && inner.ty == Some(super::doc::LeanType::Num(Num::Int)))
    };
    if let (TermKind::Infix { op, lhs, rhs }, Some(ty)) = (&term.kind, &term.ty) {
        let field = [Num::Rat, Num::Real].map(super::doc::LeanType::Num);
        if op.symbol == "/"
            && field.contains(ty)
            && cast_integer(lhs, ty)
            && cast_integer(rhs, ty)
        {
            return Term::letter("q", ty.clone());
        }
    }
    let mut out = term.clone();
    for c in out.children_mut() {
        *c = integer_quotients_held(c);
    }
    out
}

/// Whether the two are one statement but for how each writes the casts on
/// its leaves, `((gcd a b : ℤ) : ℚ)` beside `(gcd a b : ℚ)`: every cast of
/// both stands on a letter, a numeral or a function's value, so none has to
/// move through an operation, and each relation is in the other's type.
pub fn leaf_casts_apart(says: &Term, claim: &Term) -> bool {
    let read = super::doc::forms::unfolded;
    let (says, claim) = (read(says), read(claim));
    casts_at_leaves(&says)
        && casts_at_leaves(&claim)
        && norm_cast_form(&says) == norm_cast_form(&claim)
        && relations_cross(&says, &claim)
}

/// Whether no cast of `term` stands on an operation.
fn casts_at_leaves(term: &Term) -> bool {
    let on_operation = |t: &Term| {
        let TermKind::Cast { inner, .. } = &t.kind else {
            return false;
        };
        let mut at: &Term = inner;
        while let TermKind::Cast { inner, .. } | TermKind::Paren(inner) = &at.kind {
            at = inner;
        }
        matches!(
            at.kind,
            TermKind::Infix { .. } | TermKind::Neg(_) | TermKind::Bound { .. }
        )
    };
    !term.walk().into_iter().any(on_operation)
}

/// Whether each relation of `says` is in the type of `claim`'s in its place,
/// or is one the table says `norm_cast` takes to it, either way.
fn relations_cross(says: &Term, claim: &Term) -> bool {
    use super::doc::forms::relation_type;
    match (&says.kind, &claim.kind) {
        (TermKind::Paren(s), _) => relations_cross(s, claim),
        (_, TermKind::Paren(c)) => relations_cross(says, c),
        (TermKind::Not(s), TermKind::Not(c)) => relations_cross(s, c),
        (
            TermKind::Quantified {
                quant: sq,
                letter_ty: st,
                guard: sg,
                body: sb,
                ..
            },
            TermKind::Quantified {
                quant: cq,
                letter_ty: ct,
                guard: cg,
                body: cb,
                ..
            },
        ) => {
            let guards = match (sg, cg) {
                (Some(s), Some(c)) => relations_cross(s, c),
                (None, None) => true,
                _ => false,
            };
            sq == cq && st == ct && guards && relations_cross(sb, cb)
        }
        (
            TermKind::Infix {
                op: so,
                lhs: sl,
                rhs: sr,
            },
            TermKind::Infix {
                op: co,
                lhs: cl,
                rhs: cr,
            },
        ) if matches!(so.symbol, "∧" | "∨" | "→" | "↔") => {
            so == co && relations_cross(sl, cl) && relations_cross(sr, cr)
        }
        _ => match (relation_type(says), relation_type(claim)) {
            (Some(s), Some(c)) if s != c => {
                let lowered = match (Carrier::of(&s), Carrier::of(&c)) {
                    (Some(sc), Some(cc)) => lowered_alike(says, claim, sc, cc),
                    _ => false,
                };
                let crosses = norm_cast_lifts_relation(says, &c)
                    || norm_cast_lifts_relation(claim, &s)
                    || lowered;
                // A quotient stands between ℚ and ℝ alone, which is what the
                // table says of it.
                let divides = |t: &Term| {
                    t.walk().into_iter().any(
                        |n| matches!(&n.kind, TermKind::Infix { op, .. } if op.symbol == "/"),
                    )
                };
                let rational = super::doc::LeanType::Num(Num::Rat);
                let real = super::doc::LeanType::Num(Num::Real);
                let fields =
                    (s == rational && c == real) || (s == real && c == rational);
                crosses && (fields || !(divides(says) || divides(claim)))
            }
            (Some(_), Some(_)) => true,
            // No relation of numbers: the same statement but for casts.
            (None, None) => norm_cast_form(says) == norm_cast_form(claim),
            _ => false,
        },
    }
}

/// Whether `push_cast` moves every cast in `term` to the letters and
/// numerals, as `norm_cast_moves_all` asks of `norm_cast`: the casts of two
/// statements alike but for them are then pushed in alike, and what is left
/// between them is the ring's, which `push_cast` then `ring1` checks. Of a
/// relation, within each side: `push_cast` moves the casts
/// inside each side and never through the relation, which the table says it
/// does not, and the closers it serves compare the sides so pushed:
/// `linear_combination` takes their difference, `a - b - (c - d) = 0`, and
/// `push_cast at hyp ⊢; exact hyp` the two relations side by side.
pub fn push_cast_moves_all_in_sides(term: &Term) -> bool {
    match &term.kind {
        TermKind::Paren(inner) | TermKind::Not(inner) => {
            push_cast_moves_all_in_sides(inner)
        }
        TermKind::Infix { op, lhs, rhs }
            if matches!(op.symbol, "=" | "≠" | "<" | ">" | "≤" | "≥") =>
        {
            push_cast_moves_all(lhs) && push_cast_moves_all(rhs)
        }
        // The logic around relations: each relation's sides are pushed
        // where it stands, under "and"s, "not"s and quantifiers alike.
        TermKind::Infix { op, lhs, rhs }
            if matches!(op.symbol, "∧" | "∨" | "→" | "↔") =>
        {
            push_cast_moves_all_in_sides(lhs) && push_cast_moves_all_in_sides(rhs)
        }
        TermKind::Quantified { guard, body, .. } => {
            guard
                .as_ref()
                .is_none_or(|g| push_cast_moves_all_in_sides(g))
                && push_cast_moves_all_in_sides(body)
        }
        _ => push_cast_moves_all(term),
    }
}

/// Whether `push_cast` brings `term` to its form with a cast on nothing but
/// a letter or a numeral: every cast on more goes through each operation it
/// is to pass, and one on a letter is there already, `(k : ℝ)` of `1 / k`,
/// whatever stands above it. Two statements alike but for their casts are
/// then one once pushed. The one thing a property holds of, a series' value,
/// is such where the property it names is, whose relations are its own.
pub fn push_cast_reaches_letters(term: &Term) -> bool {
    match &term.kind {
        TermKind::Paren(inner) | TermKind::Not(inner) => {
            push_cast_reaches_letters(inner)
        }
        TermKind::Infix { op, lhs, rhs }
            if matches!(
                op.symbol,
                "=" | "≠" | "<" | ">" | "≤" | "≥" | "∧" | "∨" | "→" | "↔"
            ) =>
        {
            push_cast_reaches_letters(lhs) && push_cast_reaches_letters(rhs)
        }
        TermKind::Quantified { guard, body, .. } => {
            guard.as_ref().is_none_or(|g| push_cast_reaches_letters(g))
                && push_cast_reaches_letters(body)
        }
        TermKind::Lambda { body, .. } => push_cast_reaches_letters(body),
        TermKind::App { head, args, .. } if matches!(&head.kind, TermKind::Const(c) if c.name == super::sets::THE) =>
        {
            args.iter().all(|arg| {
                let (Arg::Explicit(value) | Arg::Named { value, .. }) = arg;
                match &value.kind {
                    // The set given its type, `(Set.univ : Set ℝ)`, holds
                    // no cast.
                    TermKind::Cast { inner, .. }
                        if matches!(inner.kind, TermKind::Const(_)) =>
                    {
                        true
                    }
                    _ => push_cast_reaches_letters(value),
                }
            })
        }
        _ => moves_all(term, &[], Mover::PushCastToLetters),
    }
}

/// Whether `push_cast` moves every cast of `term` to its letters and
/// numerals, by the cast table, through every operation above each.
pub fn push_cast_moves_all(term: &Term) -> bool {
    moves_all(term, &[], Mover::PushCast)
}

/// A statement as `norm_cast` leaves it where it moves every cast
/// (`norm_cast_moves_all`), for comparing two such: its casts gone and
/// brackets with them, and the norm of a cast real its absolute value,
/// `‖(a : ℂ)‖` as `|a|`, which the table says `norm_cast` takes it to.
/// Two statements in one type whose forms are alike `norm_cast` brings to
/// one, and `exact_mod_cast` closes the one by the other.
pub fn norm_cast_form(term: &Term) -> Term {
    match &term.kind {
        TermKind::Cast { inner, .. } | TermKind::Paren(inner) => {
            return norm_cast_form(inner)
        }
        // A natural number written in ℤ and taken back to ℕ is that number
        // (the table's `ToNat`).
        TermKind::ToNat(inner) => {
            if let Some(natural) = as_natural(inner) {
                return norm_cast_form(&natural);
            }
        }
        // A norm of reals cast up, or of their sums, differences, products
        // and quotients, which `norm_cast` gathers into one cast first:
        // `‖(x : ℂ) - (a : ℂ)‖` as `|x - a|`.
        TermKind::Enclosed {
            open: "‖", inner, ..
        } if of_casts(inner) => {
            return absolute(norm_cast_form(inner));
        }
        // `abs x` and `|x|` are one function written two ways.
        TermKind::App { head, args, .. } => {
            if let (TermKind::Const(c), [super::doc::Arg::Explicit(x)]) =
                (&head.kind, args.as_slice())
            {
                if c.name == "abs" {
                    return absolute(norm_cast_form(x));
                }
            }
        }
        _ => {}
    }
    let mut out = term.clone();
    for c in out.children_mut() {
        *c = norm_cast_form(c);
    }
    out.untyped()
}

/// A term written in ℤ that is a natural number as `norm_cast` reads it,
/// as that natural number: a natural number cast up, an integer's `toNat`,
/// a numeral, and a sum, product or power to a natural exponent of such,
/// `(2 : ℤ) ^ k.toNat` as `2 ^ k.toNat`. None of any other term, a
/// difference among them, which ℕ does not compute as ℤ does.
pub fn as_natural(term: &Term) -> Option<Term> {
    let nat = LeanType::Num(Num::Nat);
    if term.ty == Some(nat.clone()) {
        return Some(term.clone());
    }
    match &term.kind {
        TermKind::Paren(inner) => as_natural(inner),
        TermKind::Cast { inner, .. } => as_natural(inner),
        TermKind::ToNat(_) => Some(term.clone()),
        TermKind::Numeral(_) => Some(Term {
            kind: term.kind.clone(),
            ty: Some(nat),
        }),
        TermKind::Infix { op, lhs, rhs } if *op == Op::PLUS || *op == Op::TIMES => {
            Some(Term::infix(*op, as_natural(lhs)?, as_natural(rhs)?, nat))
        }
        TermKind::Infix { op, lhs, rhs }
            if *op == Op::POWER && rhs.ty == Some(nat.clone()) =>
        {
            Some(Term::infix(*op, as_natural(lhs)?, (**rhs).clone(), nat))
        }
        _ => None,
    }
}

/// Whether `term` is a cast, or a sum, difference, product, quotient or
/// negation of casts and numerals with at least one cast: a term
/// `norm_cast` writes as one cast of the operation done before it.
fn of_casts(term: &Term) -> bool {
    match &term.kind {
        TermKind::Cast { .. } => true,
        TermKind::Paren(inner) | TermKind::Neg(inner) => of_casts(inner),
        TermKind::Infix { op, lhs, rhs }
            if matches!(op.symbol, "+" | "-" | "*" | "/") =>
        {
            let part = |t: &Term| of_casts(t) || numeral(t);
            part(lhs) && part(rhs) && (of_casts(lhs) || of_casts(rhs))
        }
        _ => false,
    }
}

/// `|x|`.
fn absolute(x: Term) -> Term {
    Term {
        kind: super::doc::TermKind::Enclosed {
            open: "|",
            close: "|",
            inner: Box::new(x),
        },
        ty: None,
    }
}

/// The tactic a walk asks of the table.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mover {
    PushCast,
    /// `push_cast`, a cast on a letter being where it is to be
    /// (`push_cast_reaches_letters`).
    PushCastToLetters,
    NormCast,
}

impl Mover {
    fn moves(self, f: CastFacts) -> bool {
        match self {
            Mover::PushCast | Mover::PushCastToLetters => f.push_cast,
            Mover::NormCast => f.norm_cast,
        }
    }
}

/// Whether `term` is a numeral, cast or not, `3` or `((1 : ℤ) : ℚ)`.
fn numeral(term: &Term) -> bool {
    match &term.kind {
        TermKind::Numeral(_) => true,
        TermKind::Cast { inner, .. } | TermKind::Paren(inner) => numeral(inner),
        _ => false,
    }
}

/// Whether `term` is a numeral to an integer exponent, `3 ^ k`.
fn numeral_int_power(term: &Term) -> bool {
    match &term.kind {
        TermKind::Paren(inner) => numeral_int_power(inner),
        TermKind::Cast { inner, to } if inner.ty.as_ref() == Some(to) => {
            numeral_int_power(inner)
        }
        TermKind::Infix { op, lhs, rhs } if op.symbol == "^" => {
            numeral(lhs) && rhs.ty == Some(LeanType::Num(Num::Int))
        }
        _ => false,
    }
}

/// `norm_cast_moves_all` of `term`, which stands under the operations
/// `over`, outermost first; an operation the table does not know stops a
/// cast below it.
fn moves_all(term: &Term, over: &[Option<CastOp>], by: Mover) -> bool {
    let num = |t: &Term| match &t.ty {
        Some(LeanType::Num(n)) => Some(*n),
        _ => None,
    };
    let under = |op: Option<CastOp>| {
        let mut more = over.to_vec();
        more.push(op);
        more
    };
    match &term.kind {
        // A numeral given its type, `(1 : ℚ)`, is that numeral of the type,
        // which Lean elaborates as one: no cast. A numeral of another type
        // cast to it, `((1 : ℤ) : ℚ)`, is a cast.
        TermKind::Cast { inner, to }
            if matches!(inner.kind, TermKind::Numeral(_))
                && inner.ty.as_ref().is_none_or(|t| t == to) =>
        {
            true
        }
        // A letter of a general item's type α ascribed the type the item
        // is taken at, `(x : ℤ)`: Lean has x in ℤ already, and no cast.
        TermKind::Cast { inner, .. }
            if matches!(inner.ty, Some(LeanType::Things(_))) =>
        {
            moves_all(inner, over, by)
        }
        TermKind::Cast { inner, to } => {
            let (Some(from), Some(to)) =
                (inner.ty.as_ref().and_then(Carrier::of), Carrier::of(to))
            else {
                return inner.ty.as_ref() == Some(to) && moves_all(inner, over, by);
            };
            if from == to {
                return moves_all(inner, over, by);
            }
            if by == Mover::PushCastToLetters && on_letter(inner) {
                return true;
            }
            let through = over.iter().all(|op| {
                op.is_some_and(|op| facts(op, from, to).is_some_and(|f| by.moves(f)))
            });
            let power = !numeral_int_power(inner)
                || facts(CastOp::NumeralIntPow, from, to).is_none_or(|f| by.moves(f));
            through && power && moves_all(inner, &[], by)
        }
        TermKind::Paren(inner) => moves_all(inner, over, by),
        // The logic around statements passes a cast through to them.
        TermKind::Not(inner) => moves_all(inner, over, by),
        TermKind::Quantified { guard, body, .. } => {
            guard.as_ref().is_none_or(|g| moves_all(g, over, by))
                && moves_all(body, over, by)
        }
        // A quotient of numerals, cast or not, which the table says
        // `norm_cast` takes otherwise than the goal has it.
        TermKind::Infix { op, lhs, rhs }
            if op.symbol == "/" && numeral(lhs) && numeral(rhs) =>
        {
            let quotient = |f: CastFacts| by.moves(f);
            [(Z, Q), (Z, R), (Q, R)].iter().all(|(from, to)| {
                facts(CastOp::NumeralQuotient, *from, *to).is_some_and(quotient)
            })
        }
        TermKind::Infix { op, lhs, rhs } => {
            let at = match op.symbol {
                "∧" | "∨" | "→" | "↔" => {
                    return moves_all(lhs, over, by) && moves_all(rhs, over, by)
                }
                "+" => Some(CastOp::Add),
                "-" => Some(CastOp::Sub),
                "*" => Some(CastOp::Mul),
                "/" => Some(CastOp::Div),
                "^" => match num(rhs) {
                    Some(Num::Nat) => Some(CastOp::NatPow),
                    Some(Num::Int) => Some(CastOp::IntPow),
                    Some(Num::Real | Num::Complex) => Some(CastOp::RealPow),
                    _ if matches!(
                        rhs.kind,
                        TermKind::ToNat(_) | TermKind::Numeral(_)
                    ) =>
                    {
                        Some(CastOp::NatPow)
                    }
                    _ => None,
                },
                "=" | "≠" => Some(CastOp::Eq),
                "<" | ">" => Some(CastOp::Lt),
                "≤" | "≥" => Some(CastOp::Le),
                _ => None,
            };
            moves_all(lhs, &under(at), by) && moves_all(rhs, &under(at), by)
        }
        TermKind::Neg(inner) => moves_all(inner, &under(Some(CastOp::Neg)), by),
        // An integer taken to ℕ is a natural number whatever it is of: a
        // cast inside it stands under it alone, as under a norm.
        TermKind::ToNat(inner) => moves_all(inner, &[Some(CastOp::ToNat)], by),
        TermKind::Enclosed { open, inner, .. } => {
            match *open {
                "|" => moves_all(inner, &under(Some(CastOp::Abs)), by),
                // A norm is real and a floor an integer, whatever they are
                // of: a cast inside one stands under it alone, and what is
                // above it is in another type than the cast's.
                "‖" => moves_all(inner, &[Some(CastOp::Norm)], by),
                "⌊" => moves_all(inner, &[Some(CastOp::Floor)], by),
                _ => moves_all(inner, &under(None), by),
            }
        }
        TermKind::App { head, args, .. } => {
            let at = match &head.kind {
                TermKind::Const(c) => match c.name.as_str() {
                    "abs" => Some(CastOp::Abs),
                    "Real.sqrt" => Some(CastOp::Sqrt),
                    "Real.exp" | "Complex.exp" => Some(CastOp::Exp),
                    "Real.log" | "Complex.log" => Some(CastOp::Log),
                    "Real.sin" | "Complex.sin" => Some(CastOp::Sin),
                    "Real.cos" | "Complex.cos" => Some(CastOp::Cos),
                    _ => None,
                },
                _ => None,
            };
            // A function the table does not know, `Polynomial.aeval x p`:
            // a cast inside an argument stands under it alone, as under a
            // norm, since `push_cast` and `norm_cast` rewrite inside the
            // argument and take no cast across the function.
            let below = match at {
                Some(_) => under(at),
                None => Vec::new(),
            };
            moves_all(head, &below, by)
                && args.iter().all(|a| match a {
                    Arg::Explicit(t) | Arg::Named { value: t, .. } => {
                        moves_all(t, &below, by)
                    }
                })
        }
        TermKind::Bound { form, .. } => {
            let at = match form {
                super::doc::BoundForm::BigOp { product: false, .. } => {
                    Some(CastOp::Sum)
                }
                super::doc::BoundForm::BigOp { product: true, .. } => {
                    Some(CastOp::Prod)
                }
                _ => None,
            };
            let below = under(at);
            term.children().iter().all(|c| moves_all(c, &below, by))
        }
        _ => term
            .children()
            .iter()
            .all(|c| moves_all(c, &under(None), by)),
    }
}

/// Whether `term` is a letter, or a cast of one.
fn on_letter(term: &Term) -> bool {
    match &term.kind {
        TermKind::Letter(_) => true,
        TermKind::Cast { inner, .. } | TermKind::Paren(inner) => on_letter(inner),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::super::doc::{LeanType, TermKind};
    use super::*;

    /// A sum is taken through every widening between number types, and a
    /// count's from ℕ to ℕ∞ besides.
    #[test]
    fn a_sum_takes_every_widening_and_counts_into_extended_naturals() {
        for w in WIDENINGS {
            assert!(
                ADDED.contains(w),
                "{:?} → {:?} missing from ADDED",
                w.from,
                w.to
            );
        }
        assert!(ADDED.contains(&moves_both(N, E)));
        assert_eq!(ADDED.len(), WIDENINGS.len() + 1);
    }

    /// `norm_cast` takes an order of integers cast up to the reals back to
    /// the order, as the table's order row says; not to a type it is in
    /// already.
    #[test]
    fn an_order_cast_up_as_a_whole_is_lifted_back() {
        let int = LeanType::Num(Num::Int);
        let lt = super::super::doc::Op::of("<").expect("less");
        let a = Term::letter("a", int.clone());
        let b = Term::letter("b", int.clone());
        let order = Term::infix(lt, a, b, LeanType::Prop);
        assert!(matches!(order.kind, TermKind::Infix { .. }));
        assert!(norm_cast_lifts_relation(&order, &LeanType::Num(Num::Real)));
        assert!(!norm_cast_lifts_relation(&order, &int));
    }

    /// "There is m with `of(m)`", m an integer, `of` given m as it stands.
    fn there_is(of: impl Fn(Term) -> Term) -> Term {
        let int = LeanType::Num(Num::Int);
        let body = of(Term::letter("m", int.clone()));
        Term::of(
            TermKind::Quantified {
                quant: super::super::doc::Quant::Exists,
                letter: "m".to_string(),
                letter_ty: int,
                guard: None,
                body: Box::new(body),
                bounded: false,
            },
            LeanType::Prop,
        )
    }

    fn infix(op: &str, lhs: Term, rhs: Term, ty: LeanType) -> Term {
        let op = super::super::doc::Op::of(op).expect("an operator");
        Term::infix(op, lhs, rhs, ty)
    }

    /// An order of integers under a "there is" is taken to the reals; one
    /// under another quantifier, or of another type's letter, is not it.
    #[test]
    fn an_order_under_there_is_crosses() {
        let (int, real) = (LeanType::Num(Num::Int), LeanType::Num(Num::Real));
        let big = || Term::letter("M", int.clone());
        let up = |t: Term| Term::cast(t, real.clone());
        let narrow = there_is(|m| infix("<", big(), m, LeanType::Prop));
        let wide = there_is(|m| infix("<", up(big()), up(m), LeanType::Prop));
        assert!(norm_cast_crosses(&wide, &narrow));
        assert!(norm_cast_crosses(&narrow, &wide));
        let TermKind::Quantified { body, .. } = &wide.kind else {
            panic!("a there is");
        };
        assert!(!norm_cast_crosses(body, &narrow));
    }

    /// `m = 7 / 2` of integers, which Lean rounds, is not `m = 7 / 2` of
    /// reals, of letters or of numerals.
    #[test]
    fn a_division_of_integers_does_not_cross() {
        let (int, real) = (LeanType::Num(Num::Int), LeanType::Num(Num::Real));
        let up = |t: Term| Term::cast(t, real.clone());
        let a = |n: &str| Term::letter(n, int.clone());
        let narrow = there_is(|m| {
            let quotient = infix("/", a("a"), a("b"), int.clone());
            infix("=", m, quotient, LeanType::Prop)
        });
        let wide = there_is(|m| {
            let quotient = infix("/", up(a("a")), up(a("b")), real.clone());
            infix("=", up(m), quotient, LeanType::Prop)
        });
        assert!(!norm_cast_crosses(&wide, &narrow));
        let digits = |d: &str, ty: &LeanType| Term::numeral(d, ty.clone());
        let narrow = there_is(|m| {
            let quotient =
                infix("/", digits("7", &int), digits("2", &int), int.clone());
            infix("=", m, quotient, LeanType::Prop)
        });
        let wide = there_is(|m| {
            let quotient =
                infix("/", digits("7", &real), digits("2", &real), real.clone());
            infix("=", up(m), quotient, LeanType::Prop)
        });
        assert!(!norm_cast_crosses(&wide, &narrow));
    }

    /// A quotient of integers crosses from ℚ to ℝ, where it is one fact, and
    /// not from ℤ, where Lean rounds it.
    #[test]
    fn a_quotient_of_integers_crosses_between_fields_alone() {
        let int = LeanType::Num(Num::Int);
        let (rat, real) = (LeanType::Num(Num::Rat), LeanType::Num(Num::Real));
        let over = |ty: &LeanType| {
            let up = |n: &str| Term::cast(Term::letter(n, int.clone()), ty.clone());
            infix("/", up("a"), up("b"), ty.clone())
        };
        let says = infix(
            "=",
            Term::letter("x", rat.clone()),
            over(&rat),
            LeanType::Prop,
        );
        let claim = infix(
            "=",
            Term::cast(Term::letter("x", rat.clone()), real.clone()),
            over(&real),
            LeanType::Prop,
        );
        assert!(norm_cast_crosses(&says, &claim));
        let rounded = infix(
            "=",
            Term::letter("y", int.clone()),
            infix(
                "/",
                Term::letter("a", int.clone()),
                Term::letter("b", int.clone()),
                int.clone(),
            ),
            LeanType::Prop,
        );
        assert!(!norm_cast_crosses(&rounded, &claim));
        assert!(!norm_cast_crosses(&rounded, &says));
    }

    /// The type the table casts between prints as Lean writes it.
    #[test]
    fn a_carrier_prints_as_lean_writes_its_type() {
        assert_eq!(E.lean_type().text(), "ℕ∞");
        assert_eq!(Q.lean_type().text(), "ℚ");
    }
}
