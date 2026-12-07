# Pilot: perfect numbers

Theorem 17 of `SELECTION.md`, the Euclid–Euler theorem, Wiedijk #70.
Euclid's half, set.mm's `perfect1`:

  if 2^p − 1 is prime, then 2^(p − 1)·(2^p − 1) is perfect.

The proof is ProofWiki's ("Theorem of Even Perfect Numbers/Sufficient
Condition"), checked against it before the pilot: 2^(p − 1) and 2^p − 1
share no factor, σ is multiplicative, σ of a prime q is q + 1, and σ of a
power of 2 is a geometric series. It follows `perfect1` step for step.

---

## Theorem euclid-perfect

The proof is the first theorem of `proofs/wiedijk/perfect-numbers.proof`. It elaborates to
`corpus/elaboration/proofs/wiedijk/perfect-numbers/euclid-perfect.mm`, assumes
nothing, and verifies.

Numbers: 35 numbered steps, 25 of them at the top. Steps 1 to 7 are
memberships and 2^p = 2^(p − 1)·2; 8 is one contradiction showing that
2^p − 1 does not divide 2^(p − 1); 9 to 11 make the two coprime; 12 to 24
compute σ; 25 says the number is perfect.

---

## Rendered view

Let p ∈ ℕ with 2^p − 1 prime, and write q = 2^p − 1.

**Theorem.** 2^(p − 1)·q is perfect.

*Proof.* q does not divide 2^(p − 1): if it did, it would divide
2^(p − 1)·2 = 2^p, and also q itself, so it would divide 2^p − q = 1, and
then q = 1, which no prime is. So, q being prime, gcd(2^(p − 1), q) = 1, and
since σ is multiplicative

  σ(2^(p − 1)·q) = σ(2^(p − 1))·σ(q).

σ(q) = q + 1 = 2^p, since q is prime. The divisors of 2^(p − 1) are 1, 2,
…, 2^(p − 1), so σ(2^(p − 1)) = Σ(j = 0 to p − 1) 2^j, a geometric series,
whose sum is (1 − 2^p)/(1 − 2) = 2^p − 1. So

  σ(2^(p − 1)·q) = (2^p − 1)·2^p = 2·(2^(p − 1)·q),

and 2^(p − 1)·q is perfect, by definition. ∎

---

## Decisions made with the reader

1. **σ is a definition, by a sum over a set given by a condition:**
   σ(n) = Σ(d ∈ ℕ : d divides n) d, one letter for the sum and the
   condition, as a reader writes it. The theorem was chosen to test exactly
   this feature, so it is a notation, `Σ(_ ∈ _ : _) _`, and not only facts
   about σ. A notation for divisors alone, `Σ(d divides n) d`, was weighed
   and not taken: it would serve one condition.
2. **σ is named, not mundane.** Reader A has not met σ, so a proof using it
   names it. Its three facts, multiplicativity, its value at a prime and at
   a prime's power, are named theorems, as ProofWiki names them.
3. **"Perfect" is a named definition,** n is perfect ↔ σ(n) = 2n, and the
   last step cites it, as ProofWiki's last line does.
4. **σ of a power of 2 is the corpus's own geometric series.** Steps 12 to
   16 read σ(2^(p − 1)) as Σ(j = 0 to p − 1) 2^j and cite
   `thm:proofs/wiedijk/geometric-series/geometric-sum`, where set.mm has
   `1sgm2ppw` in one label.
5. **p ∈ ℕ,** as ProofWiki writes it, where `perfect1` allows any integer:
   2^p − 1 is prime only for p ≥ 2.
6. **Coprimality is argued as `perfect1` argues it,** by q dividing 1 if it
   divided 2^(p − 1), and not through q being odd, so no fact about odd
   numbers is added.

---

## What the pilot reveals

1. **A sum over a set is a notation,** `Σ(_ ∈ _) _`, built to set.mm's
   `csu`, and so is a sum over those members of a set that meet a
   condition, `Σ(_ ∈ _ : _) _`, built to `csu` over `crab` with one letter
   binding both. Σ(k = a to b) stays as it is, the same sum over
   {a, …, b} written the way a reader writes a range.
2. **An item's name may open with a Greek letter,** so σ's record is
   `definition σ`, a step cites `def:σ` and a proof imports
   `stdlib/divisibility/σ`. Metamath reads ASCII only, in labels, file
   names and comments, so wherever the elaborator writes a name into a
   Metamath file it spells a Greek letter by its English name
   (`spelt_in_ascii`): σ's restatement is `tests/restated/divisibility/
   sigma.mm`. Before this, the gate's verifier was handed `σ.mm` and
   crashed while reporting it.
3. **set.mm's σ takes a power first.** σ(n) is `1 sigma n`, and set.mm
   states its value and its value at a prime's power with the power left
   in, k^1 and P^c 1. Two lemmas in `proved.mm` write the power away,
   `g1sgmval` and `g1sgmppw` (`src/metamath/proofs/stdlib/divisors.rs`).
   Multiplicativity needs none: `sgmmul with A := 1`.
4. **One letter where set.mm's lemma has two.** `sgmval2`, and so
   `g1sgmval`, keeps its two bound letters distinct, k in the sum and p in
   the set, where σ's definition binds d in both. No lemma is changed for
   it: the elaborator's renaming of bound letters (`METAMATH.md`, the
   renaming apart) applies `g1sgmval` with a fresh letter for the sum and
   renames it to d with `cbvsumv`.
5. **`membership` does not give n − 1 ∈ ℕ₀ from n ∈ ℕ,** so the library has
   `nat-minus-one` (`nnm1nn0`). The other new mundane items are what the
   proof cites in passing: `power-nat`, `prime-nat`, `two-prime`,
   `divides-self` and `prime-coprime`.

---

## Theorem euler-perfect

Euler's half, set.mm's `perfect`: every even perfect number is
2^(p − 1)·(2^p − 1) with 2^p − 1 prime. It is the second theorem of
`proofs/wiedijk/perfect-numbers.proof`, with two of its own:
- `odd-part`, every n ∈ ℕ is 2^k·m with m odd, by induction on a bound as
  the factorisation pilot does;
- `three-divisors`, σ(m) ≥ 1 + e + m for three different divisors
  1 < e < m, used twice, since there is no "similarly".

The argument is `perfectlem1` and `perfectlem2`'s:
- Write n = 2^k·m with k ≥ 1, and put p = k + 1.
- Then (2^p − 1)·σ(m) = 2^p·m, and 2^p − 1, prime to 2^p, divides m, say
  m = (2^p − 1)·c.
- So σ(m) = m + c. If c > 1, then 1, c and m are three divisors and
  σ(m) ≥ 1 + c + m, which is impossible; so c = 1.
- Then σ(m) = m + 1 leaves m no divisor but 1 and itself.

New items:
- `sigma-part`, a sum of some of n's divisors is at most σ(n), proved in
  `proved.mm` as `g1sgmpart` from `fsumless`, `dvdsfi` and `g1sgmval`;
- `sigma-nat`, `one-divides`, `coprime-power` (`rpexp1i`),
  `odd-not-divisible`, `sum-of-three` (`sumtp` at ℝ) and `triple-subset`
  (`tpssi`).

"m is odd" and "not (2 divides m)" are one kernel formula and two page
formulas, so `odd-not-divisible` carries one to the other, as `odd-not-even`
does for "even".

---

## Status

Checker clean, elaborated with nothing assumed, verified. Planted checker
defects: a Greek-named item imported from a file that does not hold it, and
a name that is no item's name.
