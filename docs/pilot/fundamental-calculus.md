# Pilot: the fundamental theorem of calculus

Theorem 30 of `SELECTION.md`, set.mm's `ftc1` and `ftc2`, Wiedijk #15. Let f
be continuous on [a, b].

- Part 1: ∫(a to x) f(t) dt exists for every x ∈ [a, b], is continuous in x
  on [a, b], and has derivative f(x) at each x ∈ (a, b).
- Part 2: if F is continuous on [a, b] and F′ = f on (a, b), then
  ∫(a to b) f(t) dt = F(b) − F(a).

The integral is Parley's own (`stdlib/integrals`): the limit of the Riemann
sums over all divisions of [a, b] into short pieces, with any point taken in
each piece. set.mm's and Mathlib's integrals are not used or cited.

---

## Theorems

The proof is `proofs/wiedijk/fundamental-calculus.proof`, twenty-two lemmas
and the theorem. The ones that carry the argument:

- `integral-from-antiderivative`: part 2, on its own.
- `rising-function`: there is a G on [a, b] that rises with f. Over each
  piece [s, t] it rises by between the length times any lower bound of f
  there and the length times any upper bound.
- `derivative-of-the-rise` and `rise-is-continuous`: such a G has derivative
  f on (a, b) and is continuous on [a, b].
- `antiderivative-exists`: so f has an antiderivative. `circle-area` cites it.

---

## Rendered view

*Part 2.* Cut [a, b] into pieces at x(0), …, x(n). F(b) − F(a) is the sum of
F(x(k)) − F(x(k − 1)), and by the mean value theorem each is
f(c(k))·(x(k) − x(k − 1)) for some c(k) in the piece. f is uniformly
continuous, so once the pieces are short f(c(k)) is within η of f(t(k)),
whatever point t(k) the sum takes. The sum is then within η·(b − a) of
F(b) − F(a).

*An antiderivative.* Take the functions H on [a, b] with H(a) = 0 that rise
over each piece by at most its length times any upper bound of f there. Let
G(x) be the least upper bound of their values at x. G rises with f. Near x,
f is within ε of f(x), so (G(u) − G(x))/(u − x) is too, and G′(x) = f(x).

*Part 1.* By part 2 on [a, x], ∫(a to x) f(t) dt = G(x) − G(a). So the
integral exists, and it is continuous and has derivative f, as G does. ∎

---

## Decisions

1. **Riemann sums over all divisions**, with any points taken, as a textbook
   defines the integral.
2. **Part 2 comes first.** Part 1 is read off it, once f has an
   antiderivative.
3. **No division is merged with another.** The textbook shows that the
   integral exists by comparing two divisions through a common refinement.
   Merging divisions is long to write out, and nothing else needs it. The
   least upper bound of the functions H takes its place.
4. **a ≤ b throughout.** With b < a there is no division, and
   ∫(a to b) f(t) dt names nothing a step can use.
