# Pilot: quadratic reciprocity

Wiedijk #7: for two different odd primes p and q, whether p is a square
modulo q and whether q is a square modulo p are the same question, except
where p and q both leave 3 on dividing by 4, where the answers are opposite.
set.mm's `lgsquad` states it. The page does not cite it, nor `lgsquad2` or
`lgsquad3`. The proof followed is the one with points of a rectangle in Hardy
and Wright, *An Introduction to the Theory of Numbers*, as R. Chapman's note
on the lattice-point proof writes it out.

---

## Theorem quadratic-reciprocity

The proof is `proofs/wiedijk/quadratic-reciprocity.proof`. The file proves
Euler's criterion, Gauss's lemma, the law for all odd p and q that share no
factor (`reciprocity-for-odd-numbers`), and the law for primes.

---

## Rendered view

Write p = 2h + 1 and q = 2k + 1. For p prime and not a divisor of a, (a | p)
is 1 where a is a square modulo p and −1 where it is not.

**Theorem (Euler's criterion).** a^h ≡ 1 (mod p) if a is a square modulo p,
and a^h ≡ −1 (mod p) if not.

*Proof.* If a ≡ b², then a^h ≡ b^(p − 1) ≡ 1. If a is no square, each x in
{1, …, p − 1} has a different partner f(x) with x·f(x) ≡ a, so the product of
them all is a^h, and by Wilson's theorem it is −1. ∎

**Theorem (Gauss's lemma).** Let N be how many of a, 2a, …, h·a leave a
remainder above p/2 on dividing by p. Then (a | p) = (−1)^N.

*Proof.* Let g(x) be how far a·x is from the nearest multiple of p. The g(x)
are 1, …, h in another order, and a·x is −g(x) modulo p for N of the x and
g(x) for the rest. The product of the a·x is a^h·h! and also (−1)^N·h!. So
a^h ≡ (−1)^N, and by Euler's criterion (a | p) ≡ (−1)^N. Both are 1 or −1,
which are not the same modulo p. ∎

**Theorem (the law for odd numbers).** Let p and q share no factor. Let S be
how many of q, 2q, …, h·q leave a remainder above p/2 on dividing by p, and T
how many of p, 2p, …, k·p leave one above q/2 on dividing by q. Then
(−1)^S·(−1)^T = (−1)^(h·k).

*Proof.* Take the points (x, y) with 1 ≤ x ≤ h and 1 ≤ y ≤ k, and let
v(x, y) = q·x − p·y, which is 0 on the line through (0, 0) and (p, q):

```
 6  D  D  D  D  D  D  D  D  B
 5  D  D  D  D  D  D  A  C  C        A   −p < 2v < 0
 4  D  D  D  D  D  B  C  C  C        B    0 < 2v < q
 3  D  D  D  A  C  C  C  C  C        C    q ≤ 2v
 2  D  D  B  C  C  C  C  C  C        D   2v ≤ −p
 1  A  C  C  C  C  C  C  C  C
    1  2  3  4  5  6  7  8  9
```

This is p = 19 and q = 13, so h = 9 and k = 6. A has 3 points, B has 3, and C
and D have 24 each: 54 = 3 + 3 + 2·24.

1. A point of A is the only one in its column, and x is the column of one
   exactly where q·x leaves a remainder above p/2. So A has S points.
2. Exchanging the coordinates turns B into A for q and p. So B has T points.
   No point has v = 0, since p would divide x.
3. (x, y) ↦ (h + 1 − x, k + 1 − y) takes 2v to q − p − 2v. So it takes D to C
   and back, and they have the same number of points, e.
4. h·k = S + T + 2e. ∎

**Theorem (quadratic reciprocity).** For different primes p = 2h + 1 and
q = 2k + 1, (p | q)·(q | p) = (−1)^(h·k).

*Proof.* Gauss's lemma twice, and the law for odd numbers. ∎

---

## Database items

- `corpus/db/notation.records`: `legendre-symbol`, `(a | p)`, and
  `application-to-pair`, which makes v(a, b) and v((a, b)) one formula.
- `corpus/stdlib/divisibility.records`: `legendre-symbol`, from `lgsqr`;
  `legendre-symbol-sign`, from `lgsabs1`; `legendre-symbol-integer`.
- `corpus/stdlib/sets.records`: `product-set-members`, from `elxp2`.

---

## What the pilot reveals

1. **A point is an argument.** `let v(x, y) = q·x − p·y, for (x, y) ∈ X × Y`
   was new. The argument of the text is about points, and it is written with
   them: sets of points, and maps from points to points.
2. **The symbol is written (a | p).** A book sets a over p in brackets, and on
   one line that is a divided by p.
3. **The exponent is h·k.** The textbook writes (p − 1)/2·(q − 1)/2. Parley
   takes an exponent that is written as a quotient for a real one, and
   (−1)^r for a real r is another power. h and k are what the proof uses, so
   the statement names them (`TODO.md`, Which power an exponent makes).
4. **A map kept to a part of its domain is a define.**
   `let g(y) = f(y), for y ∈ Y`, in `matched-parts`. The three counts of
   points are that one lemma.
5. **A lemma about a turn needs no coordinates.** `matched-by-a-turn` is said
   of any v and g on a finite set. Said of the coordinates, every step asked
   for the domain of v and of g.

## Gaps met and not closed

Each was met on the way, and the page was written another way.

- The Lean writer does not write a theorem whose header names a range, `let X
  = {1, …, h}`, and defines a function on X: "notation integer-range has no
  lean-builds field". The headers write {1, …, h} out.
- The Metamath build does not cite `product-congruent-termwise` over a part M
  of the domain of a function g : X → ℤ, with a line saying g(x) ∈ ℤ for all
  x ∈ M: "what the checker recorded as supplying g : M → ℤ does not give it".
  `matched-parts` lets a function on the part (item 4).
- The Metamath build does not prove "for all Y ⊆ X, ∏(x ∈ Y) a·x ∈ ℤ" by
  `product-integer-terms`: it reads the item's f as a map where the checker
  read it as the claim's.
