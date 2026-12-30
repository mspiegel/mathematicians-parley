# TODO

## n-tuples

A pair is the only tuple the page has: `pair of α and β`, written `(x, y)`,
with `A × B` the set of pairs and f(x, y) applying a function on pairs
(`application-to-pair`). A define gives such a function by its two
coordinates, `let v(x, y) = …, for (x, y) ∈ X × Y`. No notation reads `(x, y, z)`, and `A × B × C`
groups to the left, so its members are `((x, y), z)`.

To do: an n-tuple sort, `(x, y, z)` a tuple of three, `A × B × C` the set
of triples, and f(x, y, z) applying a function on triples where f's sort
says so, with defines on triples. The arrow form of a map then takes both spellings, each meaning
what it says: `x ∈ A, y ∈ B ↦ e` a function of two arguments, and
`(x, y) ∈ A × B ↦ e` a function on pairs.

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

## A group made on the page

A proof can take a group only from a `let` line or from a theorem that says
there is one. So `free-group`, `quotient-group` and `permutation-group` are
proved by each backend and not in Parley, though the group laws of the last
two are ordinary steps.

To do: one basic record in place of the special ones. Where a set X has an
operation that satisfies the group laws, there is a group S and j : S → X,
one-to-one and onto, that takes g·h to j(g) and j(h) combined by it.
`permutation-group` is then proved in Parley, and perhaps `quotient-group`.
`free-group` also needs a notation for strings of letters. The proofs need a
record the library lacks: two functions with the same values are equal. None
of this has been tried.

## Another wording for an unwritten "for all"

A define's sentences bind a letter the meaning leaves unbound with a range
sentence, `ε, δ and x range over ℝ.` To do: allow `x is any real number.`
as another wording of that sentence, building the same formula.

## Gaps in the checker

Found while the theorems of Stages 6 and 7 were written, and checked again
on 2026-12-25. No proof in the corpus is known to depend on one.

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
- `let z(x) = 0, for x ∈ ℝ` cited at 1 or at a block's x: it asks for
  `1 ∈ ℝ` or `x ∈ ℝ`, though a `let` may say it.
- A lemma stated of a define at a letter its claim binds, `for all x ∈ ℝ,
  g(n, x) = c·x²`, cited with the same define: it asks for `x ∈ ℝ`, which
  the "for all" says.
- `f has derivative 0 at c` folded from its meaning at L := 0, unless a
  requires line says the quotient left by `− 0` is a number.
- A `substitute` row that puts f(x)/x for f(a)/a by `f(a)/a = f(x)/x`: it is
  read as putting x for a.

The checker does not ask, and should:

- That a sum's index is in a define's domain, where the define stands in a
  middle line of a calculation. It asks in the step's claim.

The Lean writer does not write:

- √(r² − u²) under an integral over u, where the page says r² − t² ≥ 0 for
  every t: it writes the root as a complex number.
- `∫(a to b) f(t) dt` in a step citing a theorem whose statement defines f
  by `let f(t) = …`.

Neither backend builds, and the checker accepts:

- A line saying "for all g ∈ the functions from A to A" instantiated at h,
  where h is given by `let h ∈ the functions from A to A`. Metamath finds no
  line for the membership, and Lean reads h as a map of other types.

## What a Lean statement says, checked against the page

Lean checks each proof, and not that the statement proved is the page's. The
gate reads each statement back only to see that nothing in it is computed in
a type that stops at 0 or rounds.

To do:

- Read each statement Lean elaborated back as a formula of the page, and
  compare the two whole: every term, relation and quantifier.
- Prove in Lean, as tests, that Parley's defines of the calculus say what
  Mathlib's definitions do: a limit, continuity, `f has derivative L at c`
  and `HasDerivAt`, a series, the integral. No Parley proof rests on them.

## Which power an exponent makes

We cannot rely only on the types to determine which kind of exponent is
being applied. `x^y` is read as a product of copies or as the principal power
e^(y·ln x) by what the types of the exponent's parts say (`GRAMMAR.md`,
"Powers and roots"). An exponent holding a division is read as the principal
power, and a line proving it whole does not change that. So
`(−1)^((p − 1)/2·((q − 1)/2))`, for odd p and q, is not read as the textbook's
product of copies, though the exponent is a whole number. Quadratic reciprocity
is stated with p = 2h + 1, q = 2k + 1 and `(−1)^(h·k)` instead.

## A define whose name is a word

A define names one letter, perhaps with a subscript or a prime
(`GRAMMAR.md`), since a run of letters that no notation declares is read
letter by letter: `avg(x)` would be a, v and g. A define could declare its
name as a word instead, in the file that writes it and in each file that
imports it, as the words of a phrase define are:

    define Sym(X) := the permutations of X, for X a set
    define avg(x, y) := (x + y)/2, for x ∈ ℝ, y ∈ ℝ
    define deg(v) := |{e ∈ E : v ∈ e}|, for v ∈ V

A reader would then see what a textbook writes:

    There exists a function f : S → Sym(ℤ) such that f(g) = σ for some g ∈ S.

and a file could import it under a name of its own:

    import definition stdlib/functions/Sym as Perm

To decide:

- What happens where the name is a word another notation writes, or is the
  beginning of one.
- How a define says that its argument is any set. `for X a set` is refused
  today, since a `for` part says `x ∈ D` or `X ⊆ A`; and with `for X ⊆ ℤ`
  each use at ℤ needs a line saying ℤ ⊆ ℤ.

## Two letters under one "for all"

`for all x, y ∈ A, x < y` is read, and so is `for all x ∈ A, for all y ∈ B,
x < y`. Three more ways a textbook writes the same are not:

    for all x ∈ A and y ∈ B, x < y
    x < y for all x, y ∈ A
    x < y for all x ∈ A and y ∈ B

Each would be another spelling of the two that are read, as "there are x ∈ A
and y ∈ B with …" is of two "there is".

To decide: how the "and" between the letters is told from an "and" that joins
two statements.
