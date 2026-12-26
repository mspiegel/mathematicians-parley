# Pilot: derangements

Theorem 55 of `SELECTION.md`, Wiedijk #88:

  the permutations of a set of n things that leave none in its place number
  n!·Σ(k = 0 to n) (−1)ᵏ/k!, and that count over n! tends to 1/e.

The count is `derangements`, and the limit `derangement-limit`. set.mm's
`derangfmla` gives the count as the whole number nearest n!/e. It is not
cited.

---

## Theorems

The proof is `proofs/wiedijk/derangements.proof`, seventeen theorems. The
ones that carry the argument:

- `permutations-fixing-a-part`: the permutations of A that fix each member
  of S number |A ∖ S|!.
- `permutations-moving-one-more`: of those that fix S and move B, the ones
  that also move a are all but the ones that fix a.
- `table-start`, `table-step`, `table-end`: the table of differences
  T(b, m) = Σ(j = 0 to b) (−1)ʲ·C(b, j)·(m + b − j)!.
- `permutations-moving-every-member`: the count, by induction on B.

---

## Rendered view

**Theorem.** Let A have n members. The permutations σ of A with σ(x) ≠ x for
every x ∈ A number n!·Σ(k = 0 to n) (−1)ᵏ/k!.

*Proof.* For S and B, parts of A with no member in common, count the
permutations that fix every member of S and move every member of B. Let r be
the number of members in neither. We show the count is T(|B|, r), by
induction on B.

1. B = ∅: the permutations that fix S number (n − |S|)!, which is
   r! = T(0, r).
2. From B to B ∪ {a}: those that move a too are those that move B, less
   those that also fix a. So the count is T(|B|, r + 1) − T(|B|, r), which
   by Pascal's rule is T(|B| + 1, r).

At S = ∅ and B = A the count is T(n, 0). Since C(n, j)·(n − j)! = n!/j!, it
is n!·Σ(j = 0 to n) (−1)ʲ/j!. ∎

**Limit.** The count over n! is the series of exp(−1), cut off after n. ∎

---

## Decisions

1. **Euler's differences, not inclusion and exclusion.** The usual proof
   adds (−1)^|S| over the sets S of points a permutation fixes, and swaps two
   sums over sets. Here each step takes one set away from another.
2. **A permutation is a function σ : A → A that is one-to-one and onto**, a
   member of `the functions from A to A`.
3. **That the permutations number |A|! is proved here**, with the count of
   those that fix a part, by where each sends one more member.

---

## What the pilot reveals

The page gained no rule. The checker learned that a set is finite where its
count is given by counts of finite sets, and that the values of a function on
a finite set are finite. In Lean, `the functions from A to B` are Lean
functions on the whole type, all with one value off A, so that two that agree
on A are equal.
