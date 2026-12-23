# Pilot: Taylor's theorem

Theorem 52 of `SELECTION.md`, Wiedijk #35:

  if f has n + 1 derivatives on an open interval containing c and x, then
  f(x) is its Taylor polynomial of degree n at c plus
  f⁽ⁿ⁺¹⁾(ξ)/(n + 1)!·(x − c)ⁿ⁺¹, for some ξ between c and x.

set.mm's `taylth` has Peano's remainder, a limit, and is not cited. The
derivative, the n-th derivative and the Taylor polynomial are Parley's own
defines.

---

## Theorems

The proof is `proofs/wiedijk/taylor.proof`, sixteen theorems. The ones that
carry the argument:

- `equal-slopes-between`: two functions equal at c and at z have equal
  slopes somewhere between, by Rolle's theorem.
- `taylor-step`: if f(z) is its polynomial of degree n + 1 plus
  K/(n + 2)!·(z − c)ⁿ⁺², then at some w between c and z, f′(w) is the
  polynomial of f′ of degree n plus K/(n + 1)!·(w − c)ⁿ⁺¹.
- `taylor-first-case`: degree 0, the mean value theorem on either side of c.
- `taylor-for-each-degree`: the induction.
- `taylor`: the theorem.

The others are facts these use: the polynomial's value at c, the slope of
the remainder term, and what "between" gives.

---

## Rendered view

**Theorem.** Let D ⊆ ℝ, f : D → ℝ and n ∈ ℕ₀, with f⁽ⁿ⁺¹⁾ defined on (a, b).
Let c, x ∈ (a, b) with x ≠ c, and let P be the Taylor polynomial of f of
degree n at c. Then there is ξ between c and x with
f(x) = P(x) + f⁽ⁿ⁺¹⁾(ξ)/(n + 1)!·(x − c)ⁿ⁺¹.

*Proof.* Let K be the number with f(x) = P(x) + K/(n + 1)!·(x − c)ⁿ⁺¹. We
show f⁽ⁿ⁺¹⁾(ξ) = K for some ξ between c and x, by induction on n, for every
function and every x at once.

1. n = 0: this is the mean value theorem.
2. From n to n + 1: f and P plus the remainder term are equal at c and at x,
   so their slopes are equal at some w between. The slope of P is the Taylor
   polynomial of f′ of degree n, and that of the remainder term is
   K/(n + 1)!·(w − c)ⁿ⁺¹. So f′ satisfies the hypothesis at w, and there is ξ
   between c and w with (f′)⁽ⁿ⁺¹⁾(ξ) = K. That is f⁽ⁿ⁺²⁾(ξ) = K, and ξ is
   between c and x. ∎

---

## Decisions

1. **Induction over all functions.** The usual proof applies Rolle's theorem
   n + 1 times to one function φ, and needs φ's derivatives of every order.
   Here each step needs only a first derivative, and the hypothesis is used
   at f′.
2. **K is fixed throughout.** It is chosen once, for x, and is the same
   number at every degree.
3. **The hypothesis is (a, b) ⊆ the domain of f⁽ⁿ⁺¹⁾.** That f and its earlier
   derivatives are defined there follows, and is proved on the page.
4. **x ≠ c is assumed.** At x = c no point is between them.

---

## What the pilot reveals

No rule of the page was added. Both backends had gaps where a statement
speaks of every function and is used at f′, or holds g⁽ⁿ⁾ under "for all g".
Each has a test in
`tests/elaborator/a-derivative-in-a-sum-and-in-a-hypothesis.proof` or
`a-sum-of-functions-on-one-set.proof`.
