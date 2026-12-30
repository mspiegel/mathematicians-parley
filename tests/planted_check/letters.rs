//! The planted cases of a step claiming "for all x ∈ S, …" where a line of
//! the page introduces another x: what is said of that one is not said of
//! the members of S (`SYNTAX.md`, A step said of every member). Each claim
//! is false.

use super::*;

/// A theorem of the given `lines`, a claim, and the one step that proves it.
fn planted(lines: &[&str], claimed: &str, reason: &str) -> Edit {
    let lines: String = lines.iter().map(|line| format!("  {line}\n")).collect();
    let text = format!(
        "\
import mundane theorem    stdlib/numbers/square-nonneg

theorem planted
{lines}  then {claimed}

1.  {claimed}
    {reason}
"
    );
    edit("proofs/wiedijk/planted.proof", None, text)
}

pub(super) fn cases() -> Vec<Case> {
    vec![
        // What the other x's `let` line says.
        case(
            "put every member of a set in ℝ by a let of another x",
            vec![planted(
                &["let S ⊆ ℂ    (H1)", "let x ∈ ℝ    (H2)"],
                "for all x ∈ S, x·x ∈ ℝ",
                "membership",
            )],
            "for all x ∈ S, x·x ∈ ℝ is not built from what step 1 cites: nothing says x ∈ ℝ, which it needs",
        ),
        case(
            "put every member of a set in a group by a let of another x",
            vec![planted(
                &[
                    "let G be a group with operation · and identity e    (H1)",
                    "let K be a group with operation · and identity i    (H2)",
                    "let x ∈ G    (H3)",
                ],
                "for all x ∈ K, x ∈ G",
                "membership",
            )],
            "for all x ∈ K, x ∈ G is not built from what step 1 cites: nothing says x ∈ G, which step 1 needs",
        ),
        case(
            "cite a theorem at every member of a set by a let of another x",
            vec![planted(
                &["let S ⊆ ℂ    (H1)", "let x ∈ ℝ    (H2)"],
                "for all x ∈ S, x² ≥ 0",
                "mun:square-nonneg",
            )],
            "step 1 cites mun:square-nonneg, which asks for x ∈ ℝ, and what it cites does not supply it",
        ),
        // A cited line that speaks of the other x.
        case(
            "take an equation about another x for one about every x by algebra",
            vec![planted(
                &["let x ∈ ℝ    (H1)", "assume x = 1    (H2)"],
                "for all x ∈ ℝ, x + 1 = 2",
                "algebra, from H2",
            )],
            "step 1 says something for all x, and cites H2, which speaks of another x; a letter names one thing",
        ),
        case(
            "take a bound on another x for one on every x by inequalities",
            vec![planted(
                &["let x ∈ ℝ    (H1)", "assume x > 1    (H2)"],
                "for all x ∈ ℝ, x + 1 > 2",
                "inequalities, from H2",
            )],
            "step 1 says something for all x, and cites H2, which speaks of another x; a letter names one thing",
        ),
        case(
            "take a membership about another x for one about every x",
            vec![planted(
                &["let x ∈ ℂ    (H1)", "assume x² ∈ ℝ    (H2)"],
                "for all x ∈ ℂ, x²·2 ∈ ℝ",
                "membership, from H2",
            )],
            "step 1 says something for all x, and cites H2, which speaks of another x; a letter names one thing",
        ),
        case(
            "take a define of another x for one of every x",
            vec![planted(
                &[
                    "let x ∈ ℝ    (H1)",
                    "let c = x²    (D1)\n    reads c is a square",
                ],
                "for all x ∈ ℝ, c = x²",
                "D1",
            )],
            "step 1 says something for all x, and cites D1, which speaks of another x; a letter names one thing",
        ),
        case(
            "require of every x what a line says of another",
            vec![planted(
                &["let x ∈ ℂ    (H1)", "assume x² ∈ ℝ    (H2)"],
                "for all x ∈ ℂ, x²·2 ∈ ℝ",
                "membership\n    requires x² ∈ ℝ: from H2",
            )],
            "step 1 says something for all x, and cites H2, which speaks of another x; a letter names one thing",
        ),
    ]
}
