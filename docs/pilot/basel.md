# Pilot: the Basel problem

Theorem 54 of `SELECTION.md`, Wiedijk #14:

  Σ(k = 1 to ∞) 1/k² = π²/6.

set.mm's `basel` is proved the same way. It is not cited.

---

## Theorems

The proof is `proofs/wiedijk/basel.proof`, sixteen theorems. The ones that
carry the argument:

- `sine-of-an-odd-multiple`: sin((2m + 1)x) as sin(x) times a sum of
  products of cos(x)² and sin(x)², by De Moivre and the binomial theorem.
- `cotangent-squared-is-a-root`: where sin((2m + 1)x) = 0, the square of the
  cotangent of x is a root of a polynomial of degree m.
- `sum-of-squared-cotangents`: the squares of the cotangents of kπ/(2m + 1),
  k from 1 to m, add up to m(2m − 1)/3.
- `partial-sum-near-its-limit`: the sum of the first m terms is within π²/m
  of π²/6.

---

## Rendered view

**Theorem.** Σ(k = 1 to ∞) 1/k² = π²/6.

*Proof.* Let m ∈ ℕ and x(k) = kπ/(2m + 1), for k from 1 to m.

1. sin((2m + 1)·x(k)) = sin(kπ) = 0, so (cos x(k)/sin x(k))² is a root of
   Σ(j = 0 to m) C(2m + 1, 2j + 1)·(−1)ʲ·tᵐ⁻ʲ. The angles lie between 0 and
   π/2, so these m roots are different, and they are all the roots.
2. The sum of the roots is read off the first two coefficients. It is
   C(2m + 1, 3)/C(2m + 1, 1) = m(2m − 1)/3.
3. For x between 0 and π/2, sin(x) < x and x·cos(x) < sin(x), so
   (cos x/sin x)² ≤ 1/x² ≤ (cos x/sin x)² + 1. Add these over the x(k).
4. The sum of 1/k² for k from 1 to m, times (2m + 1)²/π², is between
   m(2m − 1)/3 and m(2m − 1)/3 + m. So the sum is within π²/m of π²/6, and
   π²/m tends to 0. ∎

---

## Decisions

1. **Cauchy's proof.** It needs no power series and no infinite product.
2. **sin(x) < x and x·cos(x) < sin(x) come from the backends.** They are the
   item `sin-below-angle`. sin and cos are the backends' own, so the page has
   no definition to prove these from.
3. **The cotangent is written cos(x)/sin(x).** It is no notation of the page.

---

## What the pilot reveals

No rule of the page was added. `stdlib/polynomials` gained
`difference-of-polynomial-values` and `sum-of-roots`, proved in Parley. The
binomial theorem was proved here over ℂ, since the library's is over ℝ.
