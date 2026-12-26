# Pilot: e is transcendental

Theorem 56 of `SELECTION.md`, Wiedijk #67:

  e is a root of no polynomial with integer coefficients, other than 0.

set.mm's `etransc` is not cited.

---

## Theorems

The proof is `proofs/wiedijk/e-transcendental.proof`, twenty-three theorems
on two defines. The defines:

- `weighted-integral`: "f has weighted integral M", M being the integral of
  f(x)·exp(−x) over all x ≥ 0.
- `integer-moments`: "g has integer moments": for every q, x^q·g(x) has
  weighted integral q!·g(0), up to a multiple of (q + 1)!.

The theorems that carry the argument:

- `weighted-integral-power`: x^q has weighted integral q!.
- `weighted-integral-shift`: the weighted integrals of f(x) and f(x + k)
  differ, up to the factor exp(k), by a value of f and small factors.
- `product-has-integer-moments`: a product of the factors (x + t − i)^p has
  integer moments.
- `integers-near-the-powers-of-e`: the integers A and p·N with p·N near
  exp(k)·A.
- `constant-term-zero`: the contradiction, for a(0).
- `all-coefficients-zero`: the other coefficients, by induction.

---

## Rendered view

**Theorem.** e is transcendental.

*Proof.* Let Σ(k = 0 to n) a(k)·eᵏ = 0 with integers a(k). We show a(0) = 0.
Then e divides out, and by induction every a(k) is 0.

Suppose a(0) ≠ 0. Let p be a prime above n and |a(0)|, and let
f(x) = xᵖ⁻¹·∏(i = 1 to n) (x − i)ᵖ.

1. The integral of x^q·exp(−x) from 0 on is q!. So the weighted integral of
   f is (p − 1)!·A, where A is ∏(i = 1 to n) (−i)ᵖ up to a multiple of p. No
   factor of that product is divisible by p, so p does not divide A.
2. For k from 1 to n, f(x + k) has the factor xᵖ. So its weighted integral
   is p!·N with an integer N.
3. The first integral times eᵏ differs from the second by the part of it
   from 0 to k. Over (p − 1)! that is less than a constant times
   Cᵖ⁻¹/(p − 1)!, which tends to 0.
4. Multiply Σ a(k)·eᵏ = 0 by A. For a large p, a(0)·A plus a multiple of p is
   within less than 1 of 0. It is an integer, so it is 0, and p divides
   a(0)·A. But p divides neither. ∎

---

## Decisions

1. **Hilbert's proof, with his integrals.** The first plan was to add up the
   derivatives of f. That needs the derivatives of a product of n + 1
   powers, and the integrals need only products with one more linear factor.
2. **An integral here is a function with the right derivative and limit.**
   "f has weighted integral M" says there is u with u(0) = M, derivative
   −f(x)·exp(−x), and limit 0. The page's own integral is Stage 7, and the
   backends' would be a fact taken from them.
3. **The powers of e are written exp(k)**, as `exp-power` allows.

---

## What the pilot reveals

`g(e)` read as binding a letter e where g is a function. It applies g to the
number, and `tests/elaborator/e-as-an-argument.proof` tests it.
