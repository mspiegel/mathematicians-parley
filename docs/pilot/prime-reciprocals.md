# Pilot: the reciprocals of the primes

Theorem 53 of `SELECTION.md`, Wiedijk #81:

  the sum of 1/p over the primes p up to n passes every bound as n grows,
  and so has no limit.

Two theorems say so, as `harmonic` has two: `prime-reciprocals-unbounded`,
the partial sums pass every bound, and `prime-reciprocals`, they have no
limit. set.mm's `prmrec` says the second. It is not cited.

---

## Theorems

The proof is `proofs/wiedijk/prime-reciprocals.proof`, nine theorems. The
ones that carry the argument:

- `few-with-a-large-prime`: of 1, …, x, those with a prime factor from
  K + 1 to K + j number at most x·(R(K + j) − R(K)).
- `few-with-small-primes-only`: of 1, …, q², those with no prime factor
  above K number at most q·2ᴷ.
- `prime-reciprocals-unbounded`: the two counts together.

R(n) is a define of the file, the sum of 1/p over the primes up to n. The
others say how R(n + 1) comes from R(n).

---

## Rendered view

**Theorem.** For every real M there is n ∈ ℕ with R(n) > M.

*Proof.* Suppose every R(n) is at most M. The sums grow, so they have a
limit, and there is K with R(n) − R(K) < 1/2 for every n ≥ K. Let
q = 2ᴷ⁺¹, and sort the numbers 1, …, q² by their prime factors.

1. Those with a prime factor above K: the multiples of p number at most
   q²/p, so these number at most q²·(R(n) − R(K)) for a large n, which is
   less than q²/2.
2. The others: each is s² times a product of different primes up to K. There
   are at most 2ᴷ products and at most q values of s, so these number at most
   q·2ᴷ = q²/2.

Together they are fewer than q², and yet they are all of 1, …, q². ∎

---

## Decisions

1. **Erdős's proof.** It counts, and needs no product over the primes and no
   logarithm.
2. **x = q², not any x.** Then √x is the whole number q, and the count needs
   no whole part.
3. **The sums are written over a set**, {k ∈ {1, …, n} : k is prime}, and
   not as Σ over a condition. The page can then say of the set that no
   member is 0, which 1/p asks.

---

## What the pilot reveals

No rule of the page was added. `stdlib/divisibility` gained
`count-of-multiples` and `square-times-distinct-primes`, and
`stdlib/counting` gained `size-of-image`, all proved in Parley. In Lean, a
sum over a set could not be taken from ℚ to ℝ. The bridge
`LeanBridges.Sums.rat_cast_finsum` says it can, and
`tests/elaborator/a-sum-over-a-set-taken-to-the-reals.proof` tests it.
