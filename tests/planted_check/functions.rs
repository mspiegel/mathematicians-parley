//! The planted cases about functions combined at each point (`SYNTAX.md`,
//! "Functions combine at each point"): a power of a function, a quotient
//! with one in it, a number after a function in a product, and a function
//! where an operation wants a number, each refused with its own message.

use super::*;

const FILE: &str = "tests/notations/combined-functions.proof";

/// The line of the first theorem the cases write a claim after.
const ANCHOR: &str =
    "  assume x ∈ J                                                        (H6)\n";

/// An edit that adds `assume <claim>` to the first theorem, where f : I → ℝ
/// and g : J → ℝ.
fn assumed(claim: &str) -> Vec<Edit> {
    vec![edit(
        FILE,
        Some(ANCHOR.to_string()),
        format!("{ANCHOR}  assume {claim}    (H7)\n"),
    )]
}

pub(super) fn cases() -> Vec<Case> {
    vec![
        // f² may mean f(x)² or f(f(x)), so neither is read.
        case(
            "a power of a function",
            assumed("f^2 = g"),
            "'f^2 = g': f is a function, and a power of a function is not read: it may mean a power of each value, as f(x)², or the function applied again, as f(f(x)), and a reader cannot tell which; the square of the values is written f·f",
        ),
        case(
            "a function raised",
            assumed("f² = g"),
            "'f² = g': f is a function, and a power of a function is not read",
        ),
        case(
            "a quotient of functions",
            assumed("f/g = g"),
            "'f/g = g': f is a function, and a quotient with a function in it, as f/g, is not read until a theorem needs one",
        ),
        case(
            "a function divided by a number",
            assumed("f/2 = g"),
            "'f/2 = g': f is a function, and a quotient with a function in it",
        ),
        // A number times a function is written with the number first.
        case(
            "a number after a function in a product",
            assumed("f·2 = g"),
            "'f·2 = g': f is a function and 2 a number: a number times a function is written with the number first, 2·f",
        ),
        // A function beside a number under any other operator.
        case(
            "a function compared with a number",
            assumed("f ≤ 1"),
            "'f ≤ 1': f is a function, and `_ ≤ _` wants a number: functions combine at each point only as f + g, f − g and f·g, and a function and a number only as f + C, C + f, f − C, C − f and c·f",
        ),
        case(
            "a number compared with a function",
            assumed("1 < f"),
            "'1 < f': f is a function, and `_ < _` wants a number",
        ),
        case(
            "functions compared",
            assumed("f + g ≤ g"),
            "'f + g ≤ g': g is a function, and `_ ≤ _` wants a number",
        ),
    ]
}
