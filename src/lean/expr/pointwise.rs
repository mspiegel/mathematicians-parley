//! Functions combined at each point (`SYNTAX.md`, "Functions combine at
//! each point"). f + g, f − g and f·g are Mathlib's operations on functions
//! of the whole type, `f + g`, `f - g` and `f * g`, and a number beside a
//! function is the constant function `(fun _ : α => (c : ℝ))` combined with
//! it so, `(fun _ : ℝ => (c : ℝ)) * f`. The value at x is then `f x + g x` by definition,
//! and the domain is the common part of the domains the writer keeps, or
//! f's own beside a number (`the_domain`).

use super::*;
use crate::lean::doc::{Op, Quant, TermKind};
use crate::notations::{
    FUNCTION_DIFFERENCE, FUNCTION_MINUS_NUMBER, FUNCTION_PLUS_NUMBER, FUNCTION_PRODUCT,
    FUNCTION_SUM, NUMBER_MINUS_FUNCTION, NUMBER_PLUS_FUNCTION, NUMBER_TIMES_FUNCTION,
};

/// One side of a function combined at each point.
#[derive(Clone, Copy)]
pub enum Side<'n> {
    /// A function it combines.
    Function(&'n Node),
    /// The number beside the function, the same at every point.
    Number(&'n Node),
}

/// A function combined at each point, taken apart (`Pointwise::of`).
pub struct Pointwise<'n> {
    /// Lean's operation on the values, and on the functions.
    pub op: Op,
    pub left: Side<'n>,
    pub right: Side<'n>,
}

impl<'n> Pointwise<'n> {
    /// `node` taken apart, where it combines functions at each point; None
    /// for any other term.
    pub fn of(node: &'n Node) -> Option<Pointwise<'n>> {
        let [a, b] = node.children() else {
            return None;
        };
        let (f, c) = (Side::Function, Side::Number);
        let (op, left, right) = match node.notation() {
            FUNCTION_SUM => (Op::PLUS, f(a), f(b)),
            FUNCTION_DIFFERENCE => (Op::MINUS, f(a), f(b)),
            FUNCTION_PRODUCT => (Op::TIMES, f(a), f(b)),
            NUMBER_TIMES_FUNCTION => (Op::TIMES, c(a), f(b)),
            FUNCTION_PLUS_NUMBER => (Op::PLUS, f(a), c(b)),
            NUMBER_PLUS_FUNCTION => (Op::PLUS, c(a), f(b)),
            FUNCTION_MINUS_NUMBER => (Op::MINUS, f(a), c(b)),
            NUMBER_MINUS_FUNCTION => (Op::MINUS, c(a), f(b)),
            _ => return None,
        };
        Some(Pointwise { op, left, right })
    }

    /// The functions it combines, one or two, the left first.
    pub fn functions(&self) -> Vec<&'n Node> {
        [self.left, self.right]
            .into_iter()
            .filter_map(|side| match side {
                Side::Function(f) => Some(f),
                Side::Number(_) => None,
            })
            .collect()
    }

    /// The number beside the function, where there is one.
    fn number(&self) -> Option<&'n Node> {
        [self.left, self.right]
            .into_iter()
            .find_map(|side| match side {
                Side::Number(c) => Some(c),
                Side::Function(_) => None,
            })
    }
}

impl Writer<'_> {
    /// What a function combined at each point takes and gives: what the
    /// functions it combines take and give, one type for both, which holds
    /// the number beside one. Declined where they take or give two types,
    /// or the number is of a wider type than the values.
    pub(super) fn pointwise_applied(&self, p: &Pointwise) -> Route<Applied> {
        let mut found: Option<Applied> = None;
        for f in p.functions() {
            let applied = match self.function_applied(f) {
                Route::Built(a) => a,
                Route::Declined(d) => return Route::Declined(d),
            };
            match &found {
                None => found = Some(applied),
                Some(was)
                    if was.takes == applied.takes && was.gives == applied.gives => {}
                Some(_) => {
                    return Route::no("functions of two types combined at each point")
                }
            }
        }
        let Some(applied) = found else {
            return Route::no("a combination at each point of no function");
        };
        if let Some(c) = p.number() {
            match self.carrier(c) {
                Route::Built(n) if n <= applied.gives => {}
                Route::Built(_) => {
                    return Route::no(
                        "a number beside a function, of a wider type than its values",
                    )
                }
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        Route::Built(applied)
    }

    /// The function as Lean writes it, in brackets: `(f + g)`, or `((fun _
    /// : ℝ => (c : ℝ)) * f)` with a number beside f, the number at the type
    /// of f's values (`pointwise_applied`).
    pub(super) fn pointwise_printed(&self, p: &Pointwise) -> Route<Printed> {
        let Applied { takes, gives } = match self.pointwise_applied(p) {
            Route::Built(a) => a,
            Route::Declined(d) => return Route::Declined(d),
        };
        let ty = LeanType::Fun {
            from: Box::new(takes.member_type()),
            to: Box::new(LeanType::Num(gives)),
        };
        let side = |side: Side| -> Route<Printed> {
            match side {
                Side::Function(f) => self.function_printed(f),
                Side::Number(c) => self.number(c, gives).map(|c| {
                    // The body is told its type, since Lean elaborates the
                    // function before the operation unifies it with f's,
                    // and a numeral alone is a natural number.
                    let c = match c.kind {
                        TermKind::Cast { .. } => c,
                        _ => Printed::cast(c, LeanType::Num(gives)),
                    };
                    paren(Printed::of(
                        TermKind::Quantified {
                            quant: Quant::Fun,
                            letter: "_".to_string(),
                            letter_ty: takes.member_type(),
                            guard: None,
                            body: Box::new(c),
                            bounded: false,
                        },
                        ty.clone(),
                    ))
                }),
            }
        };
        match (side(p.left), side(p.right)) {
            (Route::Built(lhs), Route::Built(rhs)) => {
                Route::Built(paren(Printed::infix(p.op, lhs, rhs, ty.clone())))
            }
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        }
    }
}
