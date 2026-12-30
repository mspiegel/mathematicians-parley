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

/// A theorem of a group G, a, b and y of G and u and v of 𝔽₂[G], with lines
/// A1, A2, … assumed, a claim, and the one step that proves it.
fn by_lines(assumed: &[&str], claimed: &str, reason: &str) -> Edit {
    let lines: String = assumed
        .iter()
        .zip(1..)
        .map(|(line, n)| format!("  assume {line}    (A{n})\n"))
        .collect();
    let text = format!(
        "\
theorem planted
  let G be a group with operation · and identity e                    (H1)
  let a ∈ G                                                           (H2)
  let b ∈ G                                                           (H3)
  let y ∈ G                                                           (H4)
  let u ∈ 𝔽₂[G]                                                       (H5)
  let v ∈ 𝔽₂[G]                                                       (H6)
{lines}  then {claimed}

1.  {claimed}
    {reason}
"
    );
    edit("proofs/wiedijk/planted.proof", None, text)
}

/// The sum of 24 powers of `element`, from the power `first`.
fn powers(element: &str, first: usize) -> String {
    let each = (first..first + 24).map(|k| format!("{element}^{k}"));
    each.collect::<Vec<_>>().join(" + ")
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
        // `ring algebra` moves an element past another only as a cited line
        // says, and any other equation is used once (`METHODS.md`).
        case(
            "turn two elements round in the ring with no line cited",
            vec![by_lines(&[], "a·b + u = b·a + u", "ring algebra")],
            "the two sides of a·b + u = b·a + u do not come to one sum, and step 1 cites no equation that makes them one",
        ),
        case(
            "a wrong sign in an exponent in the ring",
            vec![by_lines(&["a·y = y⁻¹·a"], "a·y² + u = y²·a + u", "ring algebra, from A1")],
            "the two sides of a·y² + u = y²·a + u do not come to one sum, nor are they made one by the equations step 1 cites",
        ),
        case(
            "leave a term of a product out",
            vec![by_lines(&[], "(1 + y)·(u + v) = u + v + y·v", "ring algebra")],
            "the two sides of (1 + y)·(u + v) = u + v + y·v do not come to one sum, and step 1 cites no equation that makes them one",
        ),
        case(
            "take u + u for u",
            vec![by_lines(&[], "u + u = u", "ring algebra")],
            "the two sides of u + u = u do not come to one sum, and step 1 cites no equation that makes them one",
        ),
        case(
            "lines that move each of two elements past the other for ever",
            vec![by_lines(
                &["a·b = b²·a", "b·a = a²·b"],
                "a·b·a + u = b²·a² + u",
                "ring algebra, from A1, A2",
            )],
            "A1 moves a past b and A2 moves b past a, so that step 1 could move them for ever",
        ),
        case(
            "an equation that moves nothing, needed twice",
            vec![by_lines(
                &["u·v = 1 + y"],
                "u·v·u·v = 1 + y²",
                "ring algebra, from A1",
            )],
            "the two sides of u·v·u·v = 1 + y² do not come to one sum, nor are they made one by the equations step 1 cites",
        ),
        case(
            "cite a line that moves an element and need not",
            vec![by_lines(
                &["a·y = y⁻¹·a", "a·b = b·a"],
                "a·y + u = y⁻¹·a + u",
                "ring algebra, from A1, A2",
            )],
            "step 1 cites A2 and uses nothing it says",
        ),
        case(
            "give ring algebra for a cited equation turned round",
            vec![by_lines(&["u·v = 1 + y"], "1 + y = u·v", "ring algebra, from A1")],
            "step 1 says an equation A1 says, which is `restate A1`, not ring algebra",
        ),
        case(
            "give ring algebra for an equation of a group's elements",
            vec![by_lines(&[], "a·a⁻¹ = e", "ring algebra")],
            "a·a⁻¹ = e is an equation between elements of a group, which group algebra decides",
        ),
        case(
            "give ring algebra for an equation of numbers",
            vec![by_lines(&[], "2 + 2 = 4", "ring algebra")],
            "2 + 2 = 4 is no equation between two elements of the ring of a group, which is what ring algebra decides",
        ),
        case(
            "give algebra for an equation in the ring",
            vec![by_lines(&[], "u + u = 0", "algebra")],
            "u + u = 0 is an equation between elements of 𝔽₂[G], which ring algebra decides",
        ),
        case(
            "give group algebra for an equation in the ring",
            vec![by_lines(&[], "u + u = 0", "group algebra")],
            "u + u = 0 is an equation between elements of 𝔽₂[G], which ring algebra decides",
        ),
        case(
            "give arithmetic for an equation in the ring",
            vec![by_lines(&[], "u + u = 0", "arithmetic")],
            "u + u = 0 is an equation between elements of 𝔽₂[G], which ring algebra decides",
        ),
        // The numbers' records say nothing of the ring, nor the ring's of them.
        case(
            "cite a record about numbers of elements of the ring",
            vec![edit(
                "proofs/wiedijk/planted.proof",
                None,
                "\
import mundane theorem    stdlib/numbers/product-nonzero

theorem planted
  let G be a group with operation · and identity e                    (H1)
  let u ∈ 𝔽₂[G]                                                       (H2)
  let v ∈ 𝔽₂[G]                                                       (H3)
  assume u ≠ 0                                                        (H4)
  assume v ≠ 0                                                        (H5)
  then u·v ≠ 0

1.  u·v ≠ 0
    mun:product-nonzero x := u, y := v, from H2, H3, H4, H5
"
                    .to_string(),
            )],
            "citing stdlib/numbers/product-nonzero with x := u: a ring element of 𝔽₂[G] where a number is wanted",
        ),
        case(
            "cite a record about the ring of numbers",
            vec![edit(
                "proofs/wiedijk/planted.proof",
                None,
                "\
import mundane theorem    stdlib/group-rings/ring-sum-closed

theorem planted
  let G be a group with operation · and identity e                    (H1)
  let x ∈ ℝ                                                           (H2)
  let y ∈ ℝ                                                           (H3)
  let u ∈ 𝔽₂[G]                                                       (H4)
  then x + y ∈ ℝ

1.  x + y ∈ ℝ
    mun:ring-sum-closed u := x, v := y, from H2, H3
"
                    .to_string(),
            )],
            "citing stdlib/group-rings/ring-sum-closed with u := x: a number where a ring element is wanted",
        ),
        // What a lemma asks about an element of G in the ring is asked of
        // whoever cites it: dropped, this proves u + u = u of every u.
        case(
            "leave out a lemma's hypothesis about an element in the ring",
            vec![edit(
                "proofs/wiedijk/planted.proof",
                None,
                "\
lemma a-sum-that-is-its-element
  let G be a group with operation · and identity e                    (H1)
  let u ∈ 𝔽₂[G]                                                       (H2)
  let w ∈ G                                                           (H3)
  assume u + w = w                                                    (H4)
  then u + u = u

1.  u + u = u
    ring algebra, from H4

theorem planted
  let G be a group with operation · and identity e                    (H1)
  let u ∈ 𝔽₂[G]                                                       (H2)
  let g ∈ G                                                           (H3)
  then u + u = u

1.  u + u = u
    lem:a-sum-that-is-its-element w := g, from H2, H3
"
                    .to_string(),
            )],
            "step 1 cites lem:a-sum-that-is-its-element, which asks for u + g = g, and what it cites does not supply it",
        ),
        case(
            "name a ring in a proof and not in the statement above it",
            vec![edit(
                "proofs/wiedijk/planted.proof",
                None,
                "\
import theorem            stdlib/group-rings/coefficient-of-itself

theorem planted
  let G be a group with operation · and identity e                    (H1)
  let g ∈ G                                                           (H2)
  then the coefficient of g in g = 1

1.  g ∈ 𝔽₂[G]. the coefficient of g in g = 1.
    thm:coefficient-of-itself, from H2

2.  The coefficient of g in g = 1
    restate 1
"
                    .to_string(),
            )],
            "the statement of planted reads only with its proof, which a citation of it does not see",
        ),
        // An element of the ring has no inverse: where u·u = 0, the line says
        // 0 = 0 and the claim is false.
        case(
            "take 64 of 65 factors off both sides of a cited equation",
            vec![by_lines(
                &[&format!("{0}·v = {0}", ["u"; 65].join("·"))],
                "u·v = u",
                "ring algebra, from A1",
            )],
            "the two sides of u·v = u do not come to one sum, nor are they made one by the equations step 1 cites",
        ),
        case(
            "lay an equation of 576 terms on a claim of as many",
            vec![by_lines(
                &[&format!("({})·({}) = u", powers("a", 0), powers("b", 0))],
                &format!("({})·({}) = u", powers("a", 0), powers("b", 1)),
                "ring algebra, from A1",
            )],
            "multiplies out to more than ring algebra writes out; it wants smaller steps",
        ),
        // `membership` in a group and in its ring.
        case(
            "put a product in a group with a factor no line puts there",
            vec![edit(
                "proofs/wiedijk/planted.proof",
                None,
                "\
theorem planted
  let G be a group with operation · and identity e                    (H1)
  let x ∈ G                                                           (H2)
  let f : G → G                                                       (H3)
  then x·f(x) ∈ G

1.  x·f(x) ∈ G
    membership
"
                    .to_string(),
            )],
            "x·f(x) ∈ G is not built from what step 1 cites: nothing says f(x) ∈ G, which step 1 needs",
        ),
        case(
            "put a product in a subgroup by membership",
            vec![edit(
                "proofs/wiedijk/planted.proof",
                None,
                "\
theorem planted
  let G be a group with operation · and identity e                    (H1)
  let H ⊆ G                                                           (H2)
  let x ∈ H                                                           (H3)
  let y ∈ H                                                           (H4)
  then x·y ∈ H

1.  x·y ∈ H
    membership
"
                    .to_string(),
            )],
            "step 1 names membership for x·y ∈ H, which says no term is in a number system, a set of matrices, a group or its ring",
        ),
        case(
            "cite a line membership does not use",
            vec![edit(
                "proofs/wiedijk/planted.proof",
                None,
                "\
theorem planted
  let G be a group with operation · and identity e                    (H1)
  let x ∈ G                                                           (H2)
  let y ∈ G                                                           (H3)
  assume x = y                                                        (H4)
  then x·y ∈ G

1.  x·y ∈ G
    membership, from H4
"
                    .to_string(),
            )],
            "step 1 cites H4 and uses nothing it says",
        ),
        case(
            "raise an element to a power that is no integer by membership",
            vec![edit(
                "proofs/wiedijk/planted.proof",
                None,
                "\
theorem planted
  let G be a group with operation · and identity e                    (H1)
  let x ∈ G                                                           (H2)
  let n ∈ ℝ                                                           (H3)
  then xⁿ ∈ G

1.  xⁿ ∈ G
    membership
"
                    .to_string(),
            )],
            "step 1 writes x^n, which asks n ∈ ℤ, and nothing it cites or requires says so",
        ),
        case(
            "put a sum in a ring with a term no line puts there",
            vec![edit(
                "proofs/wiedijk/planted.proof",
                None,
                "\
theorem planted
  let G be a group with operation · and identity e                    (H1)
  let x ∈ G                                                           (H2)
  let f : 𝔽₂[G] → 𝔽₂[G]                                               (H3)
  let u ∈ 𝔽₂[G]                                                       (H4)
  then x + f(u) ∈ 𝔽₂[G]

1.  x + f(u) ∈ 𝔽₂[G]
    membership
"
                    .to_string(),
            )],
            "x + f(u) ∈ 𝔽₂[G] is not built from what step 1 cites: nothing says f(u) ∈ 𝔽₂[G], which step 1 needs",
        ),
    ]
}
