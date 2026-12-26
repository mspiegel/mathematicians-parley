# Pilot: Leibniz's series for π

Theorem 49 of `SELECTION.md`, set.mm's `leibpisum`, Wiedijk #26:

  Σ(k = 0 to ∞) (−1)ᵏ/(2k + 1) = π/4.

set.mm proves it through the power series of arctan and Abel's theorem. The
page takes the finite sum and writes what is left as an integral.

---

## Theorems

The proof is `proofs/wiedijk/leibniz.proof`, six lemmas and the theorem. The
ones that carry the argument:

- `remainder-functions`: for each n there is F with F(0) = 0,
  F′(x) = x²ⁿ⁺²/(1 + x²) and π/4 − Σ(k = 0 to n) (−1)ᵏ/(2k + 1) =
  (−1)ⁿ⁺¹·F(1).
- `remainder-between-bounds`: if F(0) = 0 and F′(x) = xᵐ/(1 + x²), then
  0 ≤ F(1) ≤ 1/(m + 1).

---

## Rendered view

1. x − arctan(x) is 0 at 0 and has derivative 1 − 1/(1 + x²) = x²/(1 + x²).
   At 1 it is 1 − π/4. This is the F for n = 0.
2. Let F be the one for n. Then x²ⁿ⁺³/(2n + 3) − F(x) is the one for n + 1,
   since x²ⁿ⁺² − x²ⁿ⁺²/(1 + x²) = x²ⁿ⁺⁴/(1 + x²).
3. By the fundamental theorem F(1) = ∫(0 to 1) t²ⁿ⁺²/(1 + t²) dt. The
   integrand is between 0 and t²ⁿ⁺², so F(1) is between 0 and 1/(2n + 3).
4. So the sum up to n is within 1/(2n + 3) of π/4, and tends to it. ∎

---

## Decisions

1. **The induction is on antiderivatives, not on integrals.** The usual
   proof is by induction on J(n) = ∫(0 to 1) t²ⁿ/(1 + t²) dt. With F in place
   of J(n), the integral is needed once, for the bounds.
2. **arctan′(x) = 1/(1 + x²) comes from the backends**, as the item
   `derivative-arctan`. arctan is the backends' own, so the page has no
   definition to prove it from. It is the one fact this stage took from
   them.
