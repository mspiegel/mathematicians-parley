//! The planted cases about the ring 𝔽₂[G] of a group: a 1 beside a group
//! element where no line names the ring, what the ring has no notation for,
//! and a 1 or 0 of the ring dropped with no reason given, as a number's is.

use super::*;

/// A theorem of a group G, x of G, and u and v of 𝔽₂[G], with a hypothesis H5,
/// a claim, and the one step that proves it.
fn of_the_ring(assumed: &str, claimed: &str, reason: &str) -> Edit {
    let text = format!(
        "\
theorem planted
  let G be a group with operation · and identity e                    (H1)
  let x ∈ G                                                           (H2)
  let u ∈ 𝔽₂[G]                                                       (H3)
  let v ∈ 𝔽₂[G]                                                       (H4)
  assume {assumed}    (H5)
  then {claimed}

1.  {claimed}
    {reason}
"
    );
    edit("proofs/wiedijk/planted.proof", None, text)
}

/// A theorem of a group G alone, which names no ring.
fn of_the_group(lines: &str, claimed: &str) -> Edit {
    let text = format!(
        "\
theorem planted
  let G be a group with operation · and identity e                    (H1)
  let x ∈ G                                                           (H2)
{lines}  then {claimed}

1.  {claimed}
    group algebra
"
    );
    edit("proofs/wiedijk/planted.proof", None, text)
}

pub(super) fn cases() -> Vec<Case> {
    vec![
        case(
            "add 1 to a group element where no line names the ring",
            vec![of_the_group("", "1 + x = x + 1")],
            "x is an element of the group G, and `_ + _` beside a number takes one only in a ring the page names",
        ),
        case(
            "the ring of a subgroup",
            vec![of_the_group(
                "  assume H is a subgroup of G                                         (H3)\n  let u ∈ 𝔽₂[H]                                                       (H4)\n",
                "x = x",
            )],
            "𝔽₂[H]: what stands in the brackets is no group a `let` line or a binder introduces",
        ),
        // The ring's 1 and 0 are not dropped in silence (`SYNTAX.md`).
        case(
            "take 1·u for u by restate",
            vec![of_the_ring("1·u = v", "u = v", "restate H5")],
            "step 1 restates H5 and claims u = v, which no line it restates says",
        ),
        case(
            "take u + 0 for u by restate",
            vec![of_the_ring("u + 0 = v", "u = v", "restate H5")],
            "step 1 restates H5 and claims u = v, which no line it restates says",
        ),
        case(
            "write 1·v for v by substitute",
            vec![of_the_ring("u = v", "1·v = v", "substitute u = v (H5) into H5")],
            "which putting one side of u = v for the other does not make",
        ),
        case(
            "take 1·u for u by instantiate",
            vec![of_the_ring(
                "for all w ∈ 𝔽₂[G], 1·w = v",
                "u = v",
                "instantiate w := u in H5, from H3",
            )],
            "H5 at those terms says 1 · u = v, and the step claims u = v",
        ),
        // 1 + 1 with nothing of the ring beside it is a sum of numbers.
        case(
            "claim 1 + 1 = 0 of numbers",
            vec![of_the_ring("u = v", "1 + 1 = 0", "arithmetic")],
            "step 1 claims 1 + 1 = 0, which is false",
        ),
        // The ring has a sum, a product, 1 and 0, and nothing more.
        case(
            "twice an element of the ring",
            vec![of_the_ring("u = v", "2·u = v", "restate H5")],
            "of the numbers 𝔽₂ has 1 and 0 alone",
        ),
        case(
            "a difference in the ring",
            vec![of_the_ring("u = v", "u − v = v", "restate H5")],
            "u is a ring element, and `_ − _` wants",
        ),
        case(
            "minus an element of the ring",
            vec![of_the_ring("u = v", "v = −u", "restate H5")],
            "u is a ring element, and `−_` wants",
        ),
        case(
            "divide an element of the ring",
            vec![of_the_ring("u = v", "u/1 = v", "restate H5")],
            "u is a ring element, and `_ / _` wants",
        ),
        case(
            "the inverse of an element of the ring",
            vec![of_the_ring("u = v", "u⁻¹ = v", "restate H5")],
            "u is a ring element, and `_⁻¹` wants",
        ),
        case(
            "the square of an element of the ring",
            vec![of_the_ring("u = v", "u² = v", "restate H5")],
            "u is a ring element, and `_ⁿ` wants",
        ),
        // Σ is of numbers, vectors and matrices.
        case(
            "a sum over a range in the ring",
            vec![of_the_ring("u = v", "Σ(i = 1 to 3) u = v", "restate H5")],
            "`Σ(_ = _ to _) _` joins an element of a ring to a number",
        ),
        // An element of the ring need not be one of the group.
        case(
            "an element of the ring in the group",
            vec![of_the_ring("u = v", "u ∈ G", "restate H5")],
            "G: a set of group elements of G where a set of ring elements of 𝔽₂[G] is wanted",
        ),
    ]
}
