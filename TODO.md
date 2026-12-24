# TODO

## n-tuples

A pair is the only tuple the page has: `pair of α and β`, written `(x, y)`,
with `A × B` the set of pairs and f(x, y) applying a function on pairs
(`application-to-pair`). No notation reads `(x, y, z)`, and `A × B × C`
groups to the left, so its members are `((x, y), z)`.

To do: an n-tuple sort, `(x, y, z)` a tuple of three, `A × B × C` the set
of triples, and f(x, y, z) applying a function on triples where f's sort
says so. The arrow form of a map then takes both spellings, each meaning
what it says: `x ∈ A, y ∈ B ↦ e` a function of two arguments, and
`(x, y) ∈ A × B ↦ e` a function on pairs.

## Unused citations

The checker does not report a header `let` line cited for nothing in a
requires line's reason. `proofs/hammack/sign-has-no-limit.proof` cited H1,
`let f : ℝ ∖ {0} → ℝ`, in `requires f(p/2) ∈ ℝ: mun:function-value, from
H1, 7`. The checker supplies f's type from the header without the citation,
so H1 did no work. Only the mutation test caught it, and the two citations
have been removed from that page.

Other proofs cite a `let` line the same way, for example
`corpus/stdlib/matrices.proof` (`mun:function-value f := c, from K10, 3.7`)
and `corpus/stdlib/sums.proof:62` (`from H3, 1.3`). Which of these do work
is not known.

To do: make the checker report a line cited for nothing here, as it does
for a step's own citation (`checker::formulas::check_method_cites_used`),
then fix each page it reports. This changes a checker rule, so the change
is shown first.

## Witness name

The Lean writer names the witness of a membership in a number system `m`
(`witness_letter` in `src/lean/expr/mod.rs`), avoiding only the letters of
the membership itself. In an item with a size letter `m`, the hypothesis
reads `∃ m : ℝ, (m : ℂ) = entry X i j`, and the witness shadows the size.
Lean reads it correctly, since the shadowing holds only inside the `∃`, but
the text misleads.

To do: have the witness avoid every letter the writer has in scope. This
renames the witness in about 91 generated Lean files, each of which needs
building again.

## Planted cases by module

`planted_check` takes 7–10 minutes, nearly all of it in two tests that run
every case: `the_checker_catches_every_planted_defect` and
`a_clean_reading_kept_reports_what_a_fresh_one_does`. Each already uses
all 8 slots, so splitting them into more tests would not run faster, and
the first holds every message to some case, which needs every case.

To do: let a run during development take only the cases of one module
(`citations.rs`, say), chosen by an environment variable, with the
every-message check skipped when the run is filtered. The full run stays
the one before a commit.

## An interval says its member is a number

`membership::shown` reads `x ∈ S` as putting x in a number system where S
is a number system, a range, or S ∖ {c} (`stated_system`). It does not
read `s ∈ [a, b]` that way, though `citing::set_system` does. Reading it
there changed two records (intermediate-value gained "holds s in cr
stated"), and Lean's `system_said` reads only plain number systems, so a
stated interval line would make Lean decline.

To do: teach Lean's `system_said` (and Metamath's reading of the same
record line) an interval, then have `stated_system` read intervals as
`set_system` does.

## A function written as a formula

`lim(x → a)` takes only a named function applied to its letter, so
`lim(x → 2) (x² + 3x) = 10` does not read. The page names the function
first, `let g be the function on ℝ with g(x) = x² + 3x`. A function written
as a formula elsewhere writes its domain too: `the map sending x ∈ A to e`,
`x ∈ A ↦ e`.

To do: a function written as a formula in a bound letter, with no domain
written. Its domain is worked out from the formula's conditions, as a
define's domain is: `(x ↦ 1/x) has derivative −1/c² at c` on ℝ ∖ {0}, and
`lim(x → a) e` of any expression e. This is a new reading, with checker and
both-backend work, so its doc text is shown first.

## Records of theorems proved in Parley

A theorem proved in `corpus/stdlib/<subject>.proof` has a record whose
`metamath-proof` and `lean-proof` both name the Parley proof,
`stdlib/<subject>/<name>`. The two fields say nothing the proof file does
not, and suggest that the proof is the backend's, where each backend checks
the Parley proof.

To do: a record of a theorem proved in Parley names no backend proof. The
two fields stay for items proved otherwise: a set.mm label, a Mathlib term,
a bridge, `none`. This changes the record format (`DATABASE.md`), the
checker's matching of records with proofs, and about 90 records, so it is
shown first.

## Another wording for an unwritten "for all"

A define's sentences bind a letter the meaning leaves unbound with a range
sentence, `ε, δ and x range over ℝ.` To do: allow `x is any real number.`
as another wording of that sentence, building the same formula.

## Gaps in the checker

Found while Stage 6's theorems were written, and checked again on
2026-12-24. No proof in the corpus is known to depend on one.

The checker accepts, and should ask about:

- A function written in a step. `the map sending x ∈ ℝ to 1/x` is not asked
  that x ≠ 0. A function a `let` or a `define` names is asked, and so is one
  in a limit or a series.
- A file's define at its own domain. `define R(n) := 1/n, for n ∈ ℝ` is not
  asked that n ≠ 0. A step writing 1/n out is asked.

The checker refuses, and should accept:

- An induction over the parts of a finite set, `by induction` with `requires
  A is finite`.
- A library function in a file's define, `define K(n) := C(n, 1)`, which is
  said not to be imported.
- `f : A → A` where a line says f is one of the functions from A to A, and
  the other way round.
- `for all p ∈ P(n), p ≠ 0` in a requires line of a step citing the define
  of P: the requires line is read with P written out, and the claim as it is
  written.
- `Σ(p ∈ ℕ : p ≤ n) 1/p`, which is said not to show p ≠ 0, though every
  member of ℕ is at least 1.

To do: the first two make the checker stricter, so count the proofs each
would ask a line of, and show the count before the change.
