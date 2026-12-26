# The database and the proof files

`SYNTAX.md` fixes how a proof is written. This document fixes where proofs and
the items they point to are stored, what a stored record looks like, and what
the merge of the ten pilots' item tables decided.

## Layout

```
corpus/db/notation.records   symbols a claim may use
corpus/db/methods.records    the justification vocabulary
corpus/stdlib/*.records      the standard library: axioms, theorems and
                             definitions, some theorems marked mundane
corpus/stdlib/*.proof        Parley proofs of library items, beside the
                             records of their subject
corpus/elaboration/          what parley build metamath writes from all of it
proofs/wiedijk/*.proof       the pilots, theorems of Wiedijk's list of 100
proofs/setmm/*.proof         theorems set.mm proves, written in proof trials
proofs/hammack/*.proof       exercises of Hammack's Book of Proof, likewise
proofs/halmos/*.proof        proofs from the axioms of set theory, after
                             Halmos's Naive Set Theory
tests/stdlib/*.proof         a test for each library item no proof cites
docs/*.md                    the design documents, this one among them
docs/pilot/*.md              the design commentary for each pilot
```

Everything is read from the directory `parley` is run in. A name is read from
inside `corpus/`, so that directory's name is in none: the records of
`corpus/stdlib/numbers.records` are the module `stdlib/numbers`.

## Names and the standard library

An item is named by the file that holds it and then its own name:
`stdlib/divisibility/odd`, `stdlib/numbers/int-real`,
`proofs/wiedijk/triangle-inequality/abs-bounds`. The file is its path without the
extension, so the full name says where to look. A proof file imports each item
it cites from another file by that full name, one to a line, after the words
its record's header says before its name, `import mundane theorem
stdlib/numbers/int-real`; a step then cites it by its name and the prefix
those words give, `mun:` for a theorem taken for granted and the kind's
otherwise, `mun:int-real`. A theorem of the citing file is
cited the same way, `thm:sqrt2-irrational`, and has no import. `GRAMMAR.md` gives
the rules under "Names". Prose outside a proof, as in this document and the
records' notes, names an item by its prefix and full name,
`def:stdlib/divisibility/odd`, since it has no imports to say where to look.

The standard library is every item a proof cites, or may: each supplied by
a statement of a build's library, by a proof in
`corpus/stdlib/<subject>.proof`, by a bridge, or not yet. A record whose
lemma is a bridge in `corpus/metamath-bridges/` is one the page cannot state
the reason for, as a fact about the argument of a complex number is. A
theorem with a textbook proof from what the library already has is proved on
the page, in its subject's proof file, and has a record all the same: the
record is the library's statement of it, and the proof proves that
statement as written. The record says, for each build, how that build proves
it: `metamath-proof` for the Metamath build and `lean-proof` for the Lean
build. Nothing is assumed: a record whose proof is on the page names that
proof, `stdlib/numbers/abs-bounds`, for each build that uses it.
A definition a phrase states, "u is an upper bound of S", may be written on
the page too, as a define of the phrase in the subject's proof file
(`SYNTAX.md`, "A define may name a phrase"): `upper-bound` and
`least-upper-bound` are defined in `corpus/stdlib/calculus.proof`, and have
no record and no notation of their own.

An item's statement is written by hand beside the lemma it names, and only a
citation that elaborates asks whether the two agree: the elaborator applies
the lemma to what the item says, and the result verifies or it does not. So
every item is cited by a proof, or by its test in `tests/stdlib/<subject>.proof`,
a theorem whose one step cites it: the item's hypotheses, and its conclusion,
or for a definition its right side from its left. One direction is enough,
since the lemma applied either way has the whole statement to match. The
gate's cited-or-tested stage is red for an item neither cites; an item that
states nothing has no lemma and is not asked. An item may be added before a proof needs it,
and its test is what checks it until one does.

Which items are added ahead is chosen, not swept. They come from the set.mm
sections the library already cites from, and only facts with one natural
statement: what it means to belong to a set or range, and the value of an
operation at a point or its identities. Facts set.mm states in several ways
— the Archimedean property is `arch`, `nnrecl`, `nnunb` and `btwnz` — wait
for the proof that says which one it needs. Field and order identities are
not items at all: `algebra` and `inequalities` prove them, as `membership`
proves closure.

The library is split by subject, in words a reader of `READERS.md` already
has, and a subject is one file:

| file | holds | items |
|---|---|---|
| `corpus/stdlib/reasoning.records` | the laws of logic a proof cites by name | 15 |
| `corpus/stdlib/numbers.records` | the number systems, closure, order, powers and real powers, roots, absolute value, Bernoulli's inequality | 134 |
| `corpus/stdlib/divisibility.records` | even and odd, divisors, primes, gcd, division, congruence, Euler's φ, the sum of divisors σ, the multiples of a number counted, a number as a square times different primes | 86 |
| `corpus/stdlib/sums.records` | sums over a range, and the ranges; products over a finite set | 76 |
| `corpus/stdlib/sets.records` | subsets, set-builder, union, intersection, difference, power set, listed sets | 89 |
| `corpus/stdlib/functions.records` | functions, their values, images, and inverses, and functions added, subtracted and multiplied at each point | 60 |
| `corpus/stdlib/counting.records` | the size of a set, factorials, binomial coefficients, counting by parts, the pigeonhole principle | 53 |
| `corpus/stdlib/calculus.records` | intervals, bounds and completeness | 8 |
| `corpus/stdlib/sequences.records` | limits of sequences: uniqueness, constants, sums, multiples and products, the squeeze, bounds, monotone sequences, a later start and a subsequence; series: the value from the partial sums, sums and multiples, terms at least 0, first terms and tails | 32 |
| `corpus/stdlib/limits.records` | limits of functions: uniqueness, sums, differences, multiples and products, the squeeze, functions agreeing near a point, signs | 20 |
| `corpus/stdlib/continuity.records` | continuity at a point and on a set: constants, sums, products, powers and quotients, boundedness on a closed interval, the extreme value theorem | 20 |
| `corpus/stdlib/derivatives.records` | the derivative and the n-th derivative: uniqueness, the derivative as a limit, sums, products, powers and finite sums, differentiable functions are continuous, Fermat, Rolle, the mean value theorems, continuous extension | 55 |
| `corpus/stdlib/taylor.records` | the derivative taken first, the derivative of a Taylor polynomial | 4 |
| `corpus/stdlib/geometry.records` | points, distance, angles and signed angles, triangles, congruence, parallels and sides of a line, lines and perpendiculars, midpoints, chords of a circle, area, the laws of sines and cosines, coordinates, supplementary angles, the triangle inequality, the addition of angles, the foot of a perpendicular, where a point of a line lies, the cosine in a right triangle, a triangle cut off by a point of a side | 160 |
| `corpus/stdlib/groups.records` | groups, their laws, subgroups, cosets | 12 |
| `corpus/stdlib/trigonometry.records` | cos and sin, their addition formulas, signs, bounds and order, the special angles, the supplement, sin(x) < x and x·cos(x) < sin(x), arctan with its values | 27 |
| `corpus/stdlib/logarithms.records` | the natural logarithm and the exponential function, their laws, order and signs, 1 + x ≤ exp(x) | 15 |
| `corpus/stdlib/exponential.records` | the derivatives of exp, and exp near 0 | 5 |
| `corpus/stdlib/polynomials.records` | polynomials with real or complex coefficients, their values, division by x − a, the Bernoulli polynomials, polynomials with integer coefficients and their degree, algebraic numbers, roots set apart, the sum of the roots | 18 |
| `corpus/stdlib/graphs.records` | walks, Euler paths, traversable graphs, degree | 10 |
| `corpus/stdlib/matrices.records` | matrices over ℝ and ℂ: determinants, the adjugate, the transpose, the inverse and the trace, a column replaced, sums and powers of matrices | 43 |

Where a record is copied for a second number system, the plain name is the
copy over ℝ and the one over ℂ is named `<name>-complex`, `sum-add` and
`sum-add-complex`. A matrix law has one record, stated over ℂ, which a real
matrix cites as it stands; a matrix record has a `-complex` copy only where
the two say different things, as `determinant-of-a-linear-matrix` gives
real coefficients for real matrices. A record over ℤ that has a real copy is named `<name>-integer`, and one stated over a
set rather than a range, `<name>-set`.

A proof imports each library item it cites, as it imports each theorem of
another proof file it cites, so its head says where everything it cites comes
from and of what kind it is. The library is the one directory the tools know
by name, and a module anywhere else is a proof file. The library's own records
import nothing: they cite no item, and every library function is in scope in
them.

A `.proof` file holds only the skeleton. `SYNTAX.md` says the stored text is
every line a field the elaborator reads and nothing else, so the commentary that
used to surround these proofs in markdown stays in `docs/pilot/`, which now points at
the proof file rather than containing it.

Getting out of markdown also repaired the database. Inside a markdown table a
vertical bar has to be escaped, so absolute value, cardinality and distance were
all stored with backslashes inside the formula. The `.records` files store them
plainly.

## Record format

A record begins at column 0 with its kind and name, and `mundane` before
`theorem` where a proof takes the theorem for granted. Its fields are indented two
spaces, one field per line, the field name then its value, continuation lines
indented further. A line beginning with `#` is a comment.

An item's statement is written in the theorem form of `SYNTAX.md`: labelled
`let` and `assume` lines, any `ε, δ range over ℝ` lines its quantifiers lean
on, then a `then` line. The database and the proof files therefore share one
grammar, and one parser reads both.

A function a proof may apply is a definition with a `sort` line: its name is
the function's, its `sort` line gives one place before the arrow for each
argument, its `metamath-builds` line gives the set.mm term an application stands for,
and its `reads` line says it in words. A proof file that applies it imports
it as it imports any item, `import definition stdlib/divisibility/gcd`, and the
name is then read
wherever the file applies it, as a proof's own `T(k)` is; nothing about it is
notation (`GRAMMAR.md`, "Database records").

Every item in the standard library carries two fields, one for each build,
saying how that build proves it. Both take the same kinds of value, and each
means the same thing in both:

| value | `metamath-proof` | `lean-proof` |
|---|---|---|
| the library's own statement | a set.mm label, `dvdsmultr1` | a Mathlib proof, `Dvd.dvd.mul_right h4 x` |
| a Parley proof of the corpus | its full name, `stdlib/numbers/abs-bounds` | the same |
| a bridge | its full name, `metamath-bridges/numbers/gzmodlt` | its full name, `lean-bridges/counting/pascal` |
| `none` | the build has nothing to prove | the same |
| `not yet implemented` | the build cannot use the item yet | the same |

A full name is written as an import writes one, without `corpus/` or the
file's extension, and the checker finds the theorem or lemma it names. A
bare label is set.mm's. In a list, one entry for each `then` group, each
entry is a label or a full name of its own, and a `with` clause stands at the
end: `absid, metamath-bridges/numbers/absnid`.

**Nothing to prove.** An item that states nothing has no `then` line: a
function, `ln`, whose definition is what an application of it builds, or a
word the readable layer cannot yet state, `collinear`, whose note says why.
An item whose two sides are one formula in a library has nothing to prove
there: `def:stdlib/divisibility/congruent-mod` is `none` for the Metamath
build, since its notation builds a ≡ b (mod n) as n ∥ (a − b), and a step
citing it reads the line it cites as its claim; it has a `lean-proof`,
since Lean writes the two sides differently. `none` is said for each build
on its own.

**Not yet implemented.** A build cannot use the item, and every theorem
citing it is out of that build: the Lean build leaves such a theorem out
and says so.

**Where a proof comes from, in order of preference.**

1. The library's own statement: set.mm or Mathlib states the fact, and the
   build cites it.
2. A Parley proof of the corpus's own, read, checked and built like any
   other from what the library already has.
3. A bridge: a short proof written in the library's own language,
   `corpus/metamath-bridges/` for set.mm and `corpus/lean-bridges/` for
   Mathlib. It is the last resort, since nothing on the page states or
   explains it, and the corpus has been removing them. Geometry is the
   exception: set.mm has no Euclidean geometry, only the complex plane, so
   the postulates and what reaches the plane's facts from them are Metamath
   bridges, and are expected to stay.

A proof on the page may not reach its own record, whether directly or round
a cycle of other records' proofs, since a proof that rests on its own claim
proves nothing.

The other fields say which build or library they are for, and what they
give: `metamath-builds` and `lean-builds` the template each build writes a
notation, or a library function applied, with. A notation's
`metamath-syntax` names the set.mm construct it is, `wceq` for `=`, and the
checker sorts notations by it; only a notation carries it. Any notation may
carry `lean-builds`, one Lean template for each pattern; an item's
`lean-proof` gives one Lean proof for each sentence it concludes; and a
function's definition may carry `lean-builds`, what it is in Lean, beside
`metamath-builds` (`LEAN.md`).

A theorem of `proofs/` that this corpus proves has no
record: it is its proof, and its statement is the head of the proof file, so
that it has one home and cannot drift. This is the rule that the collisions
below were caused by breaking. A theorem of the standard library proved in
`corpus/stdlib/<subject>.proof` has a record, which is the library's
statement of it, and the checker refuses the proof unless it proves the
record as written, so the two cannot drift either. A proof file is written to stand alone, so a
fact proofs reach for as known is a library item even where one proof file
proves it as its own exercise: odd + odd is even is
`mun:stdlib/divisibility/odd-plus-odd`, and `proofs/setmm/parity.proof`
proves it for its own sake. The proof keeps its theorem and does not cite
the record; every other proof cites the record. The two are one fact in two
roles, each checked on its own: the record against its set.mm lemma, the
theorem by its proof. A note a record would carry beside the statement, the
proof says in a `note` line under its `theorem` line.

A definition's `metamath-proof` says which set.mm theorem unfolds it, or,
for one stated as an equation, one theorem per clause:
`def:stdlib/numbers/abs` names `absid, absnid`, and which clause a step uses is decided by
which one's conclusion is what the step claims. It names the theorem that
unfolds the word to what the page says, not set.mm's own definition of it:
`def:stdlib/divisibility/divides` is set.mm's ∥, and its
`metamath-proof` is `divides`, which unfolds it to the existential the
`then` line states. Where the theorem writes its equation the other way
round from the `then` line, as `divides` does, its
`metamath-reads` says `turned` (below). `corpus/db/notation.records`
documents the notation side, `metamath-builds`.

A `metamath-proof` may end `with v := t, …`, saying what the lemma's variables stand
for where the claim does not fix them: `divalg with N := n, D := d`. A name
there that is none of the lemmas' variables is the claim's own binder, and
what it is given is the witness: `axi:stdlib/calculus/completeness`'s `metamath-proof` is `suprcl,
suprub, suprleub with c := sup S`, and the least upper bound it promises is
the supremum, which each of the three lemmas says one thing about.

**How the lemma meets the item.** A lemma states what its item states, but
may state it otherwise, and two fields say how, so that no build has to find
it out. Each is left out where the lemma and the item agree, as they do for
most items.

`metamath-reads` says, for each `then` sentence in order, what part of its
lemma's conclusion the sentence is:

- `as stated`: the lemma's conclusion;
- `right side` or `left side`: that side of the lemma's `↔`, whose other
  side the item's hypotheses give. `square-zero` assumes x² = 0 and concludes
  x = 0, and `sqeq0` states x² = 0 ↔ x = 0, so its entry is `right side`;
- `part N`: part N, counted from 1, of the lemma's "and". `gcd-integer`'s
  three sentences are `gcdcl`'s conclusion and the two parts of `gcddvds`'s,
  `as stated, part 1, part 2`. A side and a part may be said together:
  `subset-of-difference` concludes a ∉ Y, the second part of `ssdifsn`'s
  right side, `right side part 2`;
- `witness`: the item's one sentence is a "there is" whose witness the
  `with` names, and the lemmas give, in the order `metamath-proof` names
  them, the witness's membership of the "there is"'s set and then each part
  of what the sentence says of the witness, from the left.
  `completeness` names suprcl, suprub and suprleub `with c := sup S`: sup S
  is real, nothing in S is above it, and it is at most anything nothing in
  S is above. A build that finds more or fewer parts than lemmas refuses the
  record.
- `turned`: the lemma writes the equation, or a definition's `↔`, the other
  way round from the `then` line;
- `factors swapped`: the lemma writes each product of two factors in its
  sentence the other way round from the `then` line, k·d where the page
  writes d·k, and the build puts each back, each factor a number by the one
  membership rule. It may follow `turned`: `def:stdlib/divisibility/divides`
  says "there is k ∈ ℤ with n = d·k", and set.mm's `divides` says k·d = n,
  so its entry is `turned factors swapped`;
  `mun:stdlib/divisibility/divides-combination` says e divides a·x + b·y,
  and `dvds2ln` writes x·a + y·b, so its entry is `factors swapped`.

Each sentence takes the next lemma `metamath-proof` names, but a `part N`
that follows `part N − 1` of the same side is a further part of the lemma
before it, and takes none of its own: `gcd-integer`'s `as stated, part 1,
part 2` reads `gcdcl`, then `gcddvds` twice. The checker refuses readings
that take more or fewer lemmas than the record names.

`metamath-hypotheses` says, for each hypothesis the lemma asks, in the order
it asks them, which of the item's hypotheses it stands for. Each `$e`
hypothesis counts as one, and so does each hypothesis an antecedent joins:
`fco`'s one antecedent joins g's type and f's. An antecedent that is one
hypothesis as set.mm spells it counts once, however many facts set.mm writes
it as: `gbetne0`'s "R is between S and T" is three facts joined, and one
hypothesis. An entry names one item hypothesis by label, or several joined,
`H1 H2 H3`, or is `none` or `premise`, and entries are separated by commas:
`sum-extended`'s `fsump1` is `H1 H2 H3, H4, none`. A record whose
`metamath-proof` names several lemmas heads each list with its lemma, the
lists separated by semicolons, and a lemma not named asks the item's
hypotheses one for one: `gcd`'s is `gcddvds: H1 H2; dvdslegcd: premise, H1,
H2, none`. A record naming one lemma writes its list alone.

- Several joined are one hypothesis as set.mm spells it: `fsump1` asks a, n
  and n ≥ a as N ∈ ℤ≥M.
- A lemma hypothesis may say its item hypothesis otherwise: read at the
  lemma's own letter, as `fsump1` asks t(k) ∈ ℂ for each k in the range
  where H4 says t : {a, …, n + 1} → ℝ, or in a wider number system, ℂ where
  the item says ℝ. The build carries the item's to set.mm's wording by one
  fixed lemma for each change (`METAMATH.md`).
- `none` is a hypothesis set.mm asks of its own that no item hypothesis
  stands for: `fsump1`'s substitution `k = N + 1 → A = B`, a class being a
  set, a point being in ℂ. The build supplies it.
- `premise` is the cited sentence's own condition or letter, not a
  hypothesis of the item: `C`'s `bcval2` asks k ∈ {0, …, n}, the "if" of
  its second sentence, and is `H1, premise`; `gcd`'s `dvdslegcd` asks
  e ∈ ℤ, the letter of its last. It is proved from what the checker records
  as supplying the sentence's condition (`Cited::firsts`), by the same
  changes as an item hypothesis.

`composition-function`'s `fco` asks g's type before f's: `H2, H1`. Where each
lemma hypothesis stands for one item hypothesis, in the item's order, the
field is left out.

The gate's restatement stage cites each item from its own hypotheses, read
through both fields. A field that misstates its lemma fails there, at the
record.

**A word a method decides says so in its record.** A definition may carry a
`decided` field naming the methods that decide its word where every term it
is said of is a closed numeral expression: `def:stdlib/divisibility/divides` carries
`decided arithmetic, inspection`, so `requires 3 divides 9: arithmetic`
stands without a line saying 9 = 3·3. A define says the same with a
`decided` line (`SYNTAX.md`): even's and odd's do, so an `inspection` that
works deg(A) out to 5 settles "is odd" without a line saying 5 = 2·2 + 1. A method decides such a word only where its record names
it: support added to a method is declared on the record of the word it
supports, where a reader of the library sees it, and not in the method's code
alone. The checker refuses a word whose record does not name the method,
except where `inspection` reads the word off a line the step cites. The
elaborator reads the field too, but to it "divides", "is even" and "is odd"
are one relation, set.mm's ∥, so it refuses only a divisibility no such
record names the method for; the word is told apart by the checker. The
words carrying it are `divides`, `even` and `odd`, for both methods, and
`congruent-mod`, for `arithmetic`; what each method does with them is in
`METHODS.md`.

An operation is annotated the same way, on its notation record: `mod` and
the factorial carry `decided arithmetic`, so `arithmetic` works out
10^0 mod 3 and (1 + 1)!. The pair carries `decided arithmetic, real
arithmetic`, and the two work it out as its coordinates (`METHODS.md`,
Pairs). The operations
`arithmetic` works out by its nature, +, −, ·, /, powers and a product over a
range, carry none, as the relations it decides by its nature do not; any
other is worked out only where its record says so, and both tools refuse a
closed fact holding one that does not. `real arithmetic` reads the same
field for what it adds, on three kinds of record: the notations of the
operations `square-root` and `degrees`, of the constants `pi` and `euler`,
and the function definitions `ln` and `exp` (`stdlib/logarithms`) and `sin`
and `cos` (`stdlib/trigonometry`). So it works out √8, π, e, 180°, ln 8,
exp(ln 5) and cos(π/3). A function record carries the field only for
`real arithmetic`; `gcd` carries none, so `real arithmetic` refuses
gcd(4, 6). No word names `real arithmetic`.

**An operation with a value only for some inputs says which, on its
record.** A notation or function definition whose operation has a value
only where a fact about its inputs holds carries a `condition` field: the
fact, a formula over its holes, one per pattern. `/` asks `_2 ≠ 0`, √
asks `_1 ≥ 0`, ln asks `_1 > 0`, and a power asks `_2 ∈ ℕ₀ or _1 ≠ 0`.
A set of matrices, the identity, the zero matrix and the zero vector ask
their sizes in ℕ, `_1 ∈ ℕ and _2 ∈ ℕ`. A minor asks `@rows1 ≥ 2 and @cols1
≥ 2`: a least size of the matrix in hole 1.
A library record's statement is held to the same conditions
(`shapes::check_record_sizes`). Each size it writes is shown by one of:
its `assume` lines; the "if" a line opens; numerals; a term in ℕ. So
`minor-of-a-combination` assumes n ≥ 2.
The checker asks it at every application in what a proof claims or
defines, and takes it as shown by the short list (`SYNTAX.md`) or by a
line the step or define names, never by working it out further. An
operation with a value everywhere, +, sin or exp, carries none. set.mm and
Lean both give the others a value off their condition, x/0 among them, so
neither backend would refuse a proof that leaves one unshown.

**A `metamath-proof` that never fires is an error, not a shrug.** An item with no
`metamath-proof` builds nothing, and a step citing it stops the build, except a
definition read off a line the step cites that already says the claim. An
item that has one and whose every clause misses the claim is a different
thing: the field says where the claim lands and it does not land there. The
elaborator names the item, the labels it tried and the step, and stops, so a
wrong metamath-proof cannot sit in this file unnoticed.

**Nothing compares an item's hypotheses with its metamath-proof's.** A citation is
built from the set.mm theorem the metamath-proof names, with that theorem's own
hypotheses, so a record whose `let` lines say less than the theorem asks
still builds and every proof citing it verifies: `mun:stdlib/counting/card-nonempty`
with `let k ∈ ℤ` in place of `let k ∈ ℕ₀`, where `hashgt0elex` asks k ∈ ℕ₀,
passes every stage of the gate. The proofs are sound and the record misstates
the lemma. The checker reports a name the item says nothing of where a number goes
(`check_unsorted`), not a name it says too little of. Closing this means
reading each metamath-proof's hypotheses from set.mm and requiring the item's to
imply them.

Every pointer from a proof resolves, every `def:` or `thm:` prefix matches the
kind of the item it names, and every proof file imports exactly the files it
cites, the definitions it uses from other proof files and the library
functions it applies; `parley check` checks all three.

A notation record declares how its notation parses: the mixfix pattern with `_`
for each hole, the sort each hole takes and the sort the pattern produces
(`sort`, `α, set of α → formula` for membership), its precedence level, its
associativity where one is needed, and whether one of its patterns is the
negation of another. There are two
shapes only, a mixfix pattern and juxtaposition, and a binder is a mixfix with
a hole marked as binding. `corpus/db/notation.records` describes the fields, and one
`precedence` record declares the order between levels as a partial order, so a
formula mixing two levels that convention does not relate is rejected rather
than guessed at.

`maps hole 2 over hole 1 in ℕ`: the formula in hole 2 is read as the function
sending each n ∈ ℕ to it, n being the letter in hole 1. The record a sequence
limit's define makes has this field. `maps hole 3 over hole 1 from hole 2`,
which a series' define makes, takes the whole numbers from the one in hole 2
on, in place of ℕ. `maps hole 3 over hole 4 between holes 1 and 2`, which an
integral's define makes, takes the closed interval between the numbers in the
two holes.

Three things about a notation are then mechanical and the checker enforces all
three: that every record says its `sort`, readable; that it gives one sort
per hole its patterns have; and that a pattern declares an associativity
exactly when it can nest in itself, meaning both edges are holes and what it
produces fits those holes.

## The character set

The files are UTF-8 in Normalisation Form C. **An implementation works in
Unicode scalar values. UTF-16 is not used anywhere in this project**, neither
as a file encoding nor as the internal string representation of a tool that
reads these files. Three facts about what the corpus actually contains explain
the rule and constrain what else a reader must do, and the checker enforces all
three rather than trusting them.

- **One character lies outside the Basic Multilingual Plane.** The script
  capital P of the power set notation, 44 uses. In UTF-16 it is two code units,
  so lengths, column positions and any character-by-character scan go wrong
  silently on exactly the notation the set-theoretic proofs are written in.
  That is the reason for the rule above, and it rules out the languages whose
  strings are UTF-16, Java, JavaScript and C# among them.
- **Two characters have decomposed forms.** Not-an-element and not-equal can
  each be written as a base character plus a combining slash. An editor that
  normalises differently would change the archive without anyone editing it.
  Input is normalised on read and anything not already in Form C is rejected.
- **Four look-alike pairs are in use.** The minus sign appears 141 times, the
  prime 53, the middle dot 88 and the set-minus 18. Each has an ASCII twin that
  renders almost identically. The notation database lists every symbol a claim
  may use, so it doubles as a whitelist, and a character outside it is an error
  wherever it appears.

## What the merge decided

**`mun:stdlib/functions/function` was two items under one name.** The Cantor pilot stated it as a
biconditional defining `f : A → B`; the intermediate value pilot stated it as
the derived fact that a function's values land in its codomain, and cited it
three times for exactly that. The fact is now `mun:stdlib/functions/function-value` and those
three citations are renamed. A function's type is now cited for its values
(`READERS.md`), so `function-value` is cited only where the value is a step
of the argument, Schröder–Bernstein's f(s) ∈ B. The definition is not an
item: no proof cites it, and `f : A → B` means what its notation's `metamath-builds`,
`wf`, says. Written as an item it would be set.mm's `ffnfv`, f : A → B when
f is a function on A and every f(x) lies in B, which a restatement cannot
yet introduce f for, since `let f be an element` does not declare a
function.

**`mun:stdlib/numbers/real-closure` had two statements.** The triangle inequality pilot gave
addition, the intermediate value pilot gave addition and subtraction. Merged to
both sentences, which is the shape `mun:stdlib/numbers/int-closure` and `mun:stdlib/numbers/nat-closure`
already have. Neither proof changes.

**Five statements were cross-references.** `def:stdlib/sets/set-builder` and
`mun:stdlib/sets/set-builder-subset` read "as in the Bezout pilot" and are now written out
once. `thm:proofs/wiedijk/triangle-inequality/abs-bounds` read "from the triangle inequality pilot" and is now
proved in that file.

**No theorem rests on itself.** A pointer resolves to a theorem that does
not cite its way back, as `READERS.md` requires. Only the √2 file needed reordering: it now
runs odd-square, even-square, sqrt2-irrational, where the pilot put the main
theorem first. Nothing else moved.

**Six items had no row anywhere.** `thm:proofs/wiedijk/sqrt2-irrational/sqrt2-irrational` was the only pilot's
main theorem missing from its own table. `def:stdlib/functions/set-image` is named in `SYNTAX.md`
and was in no table. `def:stdlib/geometry/angle` appears only in the isosceles findings, though
the ∠ notation needs it. Notation for ℕ₀, for the general power `^` and for
binary − was used by five pilots and declared by none.

**`def:` says what an item is to Reader A, not what set.mm calls it.** Several
definitions name a word for a construct set.mm already has: even is divisibility
by two, irrational is membership of the reals minus the rationals, and absolute
value elaborates to a pair of theorems rather than a definition. The triangle
inequality pilot already settled the naming. What is not settled is decision 12
of `GOALS.md`, which wants a definitional axiom checked for introducing one new
symbol and being eliminable. These items introduce no symbol, so that check does
not apply to them as written, and what it should say instead is open.

## What the merge found and left alone

These are for the checker to flag or for a later decision. None was silently
repaired.

- **Three notations collide on the vertical bar.** `|x|` is absolute value,
  `|A|` is cardinality and `|PQ|` is distance. Settled since: each is its own
  notation record and they are told apart by the sort of the hole, which
  `GRAMMAR.md` describes. It is the only overloaded pattern of the 63 declared.
- **Recursive definitions do not fit the theorem form.** `def:stdlib/counting/factorial` has a
  base sentence with no hypothesis and a step sentence with one, and the form
  puts all hypotheses before all conclusions. It is written with two `then`
  groups, which no other record uses. The sum of the first m numbers and the
  sum of the first powers of a were written that way too, as S and G with a
  notation each; they are functions their proofs define now (`let S(m) =
  …, for m ∈ ℕ`), which took two global letters out of the notation file.
- **`axi:stdlib/geometry/side-angle-side` and its one citation disagree on variable names.** The
  statement uses P, Q, R, P′, Q′, R′ and the isosceles proof instantiates A, B,
  C, A′, B′, C′. One of the two must change. Settled since: the proof changed,
  because every other geometry item names its points P, Q and R.
- **`thm:triangle-permute`'s conclusion was not a formula.** "Any ordering of P,
  Q, R forms a triangle" is no item: the `forms-a-triangle` notation says
  `commutes any order`, so a triangle is one claim in any order of its points, and
  the elaborator reaches each order by the lemmas `gtriswap` and `gtrirotate`
  (`GEOMETRY.md`).
- **Set-existence hypotheses are inconsistent.** `axi:stdlib/numbers/well-ordering` and
  `axi:stdlib/calculus/completeness` are stated with `assume S ⊆ ℕ` and no `let S be a set`,
  because that is what the pilot tables said and what the proofs discharge.
  Whether the set-existence hypothesis belongs there is open.
  `mun:stdlib/counting/card-bijection` and `mun:stdlib/counting/card-disjoint-union` were the same and now
  carry the `let` lines, because without them their statements could not be
  read: `|Y| = m` fits both cardinality and absolute value.
- **The isosceles proof had one step that broke the calculation rule.** A chain
  line cited a theorem where the rule allows only a cited line. It was the
  checker's first true positive and is repaired: the theorem is now step 2 and
  the chain cites that number.
- **`scripts/precommit.sh` is what must be green before a commit.** It runs
  `cargo fmt --check`, clippy, `cargo test`, `parley build all` and `parley
  gate`. `cargo test` is whether the tool is right: the planted defects the
  checker must catch, the planted defects the elaborator must report, the
  planted defects each of the gate's other stages must catch, and that a
  compressed proof is the proof it was made from. `parley gate` is whether the
  corpus is right, in nine stages: the checker over the corpus; every artifact
  built afresh and compared with the file in the tree, so that a broken
  elaborator with its old files left in place fails here; every set.mm label
  the database names; that every library item is cited by a proof or has a
  test; that no elaborated proof takes a step as stated that `METAMATH.md` does
  not record; a verifier not written for this project, `metamath-rs`, over
  every proof the elaborator has written; and every library item with a
  metamath-proof restated by a theorem citing it, built and verified; every
  Lean file built afresh and compared with the file in the tree; and Lean
  accepting every file, each statement read back for the types it computes in
  and the axioms it rests on (`LEAN.md`, "The gate"). The precommit runs it as
  `parley gate built`, straight after `parley build all`, which leaves out the
  three stages that build has just done: the checker over the corpus, and
  each backend's files built afresh; where the build failed, it runs all nine.
  set.mm belongs to metamath and is not vendored: it is found by
  `SET_MM` or by a copy or link at the root, and without it the gate fails and
  says how to supply it, because a gate that skipped a stage would be saying
  green about something it had not looked at.
- **`scripts/precommit.sh --branch` is what must be green before a commit to
  a branch.** It runs the same with `parley check` in place of the gate and
  without the slowest tests: invariance's sweep (its sampled mixes stay),
  planted_elaborate, planted_gate, coverage, build_failures, and the test that
  checks every planted case twice, against the clean corpus read once and
  read afresh (`scripts/precommit.sh` names them). It took about 11.5 minutes
  when last measured. Every artifact is
  still built, kernel-checked as it is built, and committed. What it leaves
  out the full run holds, so a branch is run without `--branch` before it is
  merged to main.
- **The hypotheses of `algebra` and `inequalities` are written.** Each method
  record carries a `hypotheses` field — `algebra`'s reads "every atom is a real
  number, and every denominator is nonzero" — and `SYNTAX.md` has moved the
  question off its unsettled list: a membership is said once, where a letter
  is introduced, or written as a `requires` line where the page does not say
  it once.
- **Every formula in the corpus parses, and none is ambiguous.** That is 313
  sentences in the ten proofs and 131 statements and assumptions here, and the
  checker parses all of them on every run. Getting there took six notations
  nobody had declared, eight records that never said what their names were, and
  three defects in the parser itself.
- **Every citation's claim is what the item it cites concludes.** All 109 of
  them, under the moves `SYNTAX.md` states: a sentence claimed as it stands, a
  biconditional read in either direction when a fact gives the other side, a
  conditional giving its consequent, a claim taking one conjunct, and a "there
  is" supplied by a fact giving an instance. The set-builder needed one more
  rule, which is that a property is worked out from the occurrence inside the
  braces, where the answer is forced, and only checked outside.
- **Every citation supplies the hypotheses of what it cites.** All 106 of them,
  checked by matching the item as a pattern against the facts the step names,
  so the 37 citations that write no instantiation are read like the 69 that do.
  Eleven citations were short of a hypothesis when the check first ran: six
  interval citations missing a bound, two recursive definitions missing the
  line that types their parameter, Bezout's step 14 missing two integer
  memberships, a disjunctive syllogism whose two spellings of one negation did
  not match, and a bijection that adds an element without saying it was absent.
  The last needed a new item, `mun:stdlib/sets/not-in-difference`.

## Four open items

`def:stdlib/geometry/collinear`, `def:stdlib/geometry/parallel`,
`def:stdlib/geometry/between`, `def:stdlib/geometry/same-side`.

All four are geometry, which is what the isosceles pilot predicted: the proof
is trivial and the database is not. None is cited, and a claim of any of
them elaborates by its notation's `metamath-builds`; what is open is the readable
statement of the equivalence.

`def:stdlib/geometry/congruent` and `def:stdlib/geometry/point` are `biid`:
each notation's `metamath-builds` is the formula its definition's other side builds,
the six equations for a congruence and A ∈ ℂ for "A is a point", so the
definition says one formula twice. `def:stdlib/geometry/triangle` says three
inequalities and the collinearity denied, and its `metamath-builds` denies only the
quotient being real, since the points are already distinct; `gtridef`
carries one to the other. A step takes a
conjunct of one from a line that says it, as it does of a definition with
no metamath-proof (`METAMATH.md`). The counting lemmas the subsets pilot
leaned on are theorems of its proof file, and
`mun:stdlib/functions/function`, which no proof cited, is not an item. Six
more were open and are not. `thm:proofs/wiedijk/intermediate-value/point-right`
existed only because the language had no `min`; with the `min` notation the
proof defines x₁ := min(b, c + δ/2) as a textbook does, and the lemma is gone. `mun:stdlib/geometry/angle-symmetric` and `axi:stdlib/geometry/side-angle-side` are proved in
`corpus/elaboration/stdlib/proved.mm`, which is a third way to supply an item: neither a
set.mm label nor a proof file in the readable layer, but a Metamath proof
below it, for what set.mm does not state and the readable layer cannot.
`def:stdlib/geometry/angle` closed differently — it carries a `symbol` and a `defines` now,
and is the one definition in this corpus that introduces a constant.

**That third way is a last resort, and a new one needs a reason of the same
kind.** An item proved there is an item a reader cannot read: the proof is
cited from the readable layer and answered in Metamath, which is the split
this corpus exists to close. The four that take it earn it on their content —
saying what they say means dividing one point by another and naming the branch
cut of the complex logarithm, and `GEOMETRY.md` chose the ℂ encoding on the
understanding that those would reach the reader as dull facts rather than as
case splits inside an argument. An item whose content a reader would follow
does not earn it, however awkward the elaborator finds it. Where the obstacle
is that the readable layer cannot yet *say* something, the thing to weigh is
teaching it to say that, or teaching the elaborator to work it out, and a
hand proof is what is left when neither is worth its price.

The geometry postulates take it by design: a reader's axiom that ℂ makes a
theorem is proved there, so the page can rest on it and the kernel assumes
nothing.

The four are open for a reason rather than for want of work. Incidence is a
primitive, and `def:stdlib/geometry/collinear` says so: in
the plane collinearity is P = Q, or (R − P)/(Q − P) being real, and subtraction takes
numbers while P, Q and R are points, so the sorts that stop |CA| reading as a
product stop this too. The notation carries a `metamath-builds`, so a claim of
collinearity elaborates; what has no readable statement is the equivalence.

**Vectors would let the page state all four.** A sort `vector`, with a point
minus a point a vector, a number times a vector a vector, and a point plus a
vector a point, lets a reader take differences of points without points
becoming numbers: nothing divides one vector by another or multiplies two
points, so |CA| still cannot read as a product. Each definition is then
the textbook's:

- collinear: P = Q, or there is t ∈ ℝ with R − P = t·(Q − P);
- parallel: there is t ∈ ℝ with S − R = t·(Q − P);
- between: there is t with 0 < t < 1 and R − S = t·(T − S);
- same side: no point X + t·(Y − X) with 0 ≤ t ≤ 1 is collinear with P and
  Q, Hilbert's segment that does not cross the line.

Each needs a bridge in `proved.mm` from its readable form to its notation's
`metamath-builds`, and that is not the last resort above: the reader reads the
statement, and the Metamath proof only joins two spellings of it, as
`gbijonto` does for a bijection. For the first three the bridge is short,
since t is the quotient the `metamath-builds` says is real. For the fourth it is a real
proof: the `metamath-builds` compares the signs of two imaginary parts, and that the
segment between two points of opposite sign meets the line is the
intermediate value theorem along it. None of the four is cited, so the work
waits for the first proof that needs one.

## Record kinds

`GRAMMAR.md`, "Names" and "Database records", gives the imports, citations
and record grammar that go with this section.

**A record answers two questions, and its header says both.** What the item
is: an `axiom`, given and not proved; a `theorem` or a `lemma`, proved; or a
`definition`, where a word or a symbol gets its meaning. And, for a theorem
or a lemma, whether it is
there for the theorem prover, one no textbook would cite: if it is, the header
opens with `mundane`.

```
theorem pascal
mundane theorem int-closure
axiom completeness
definition C
```

| header | items |
|---|---|
| `axiom` | 38 |
| `theorem` | 114 |
| `mundane theorem` | 519 |
| `lemma` | 0 |
| `mundane lemma` | 0 |
| `definition` | 81 |

The definitions count the two defines of a phrase in
`corpus/stdlib/calculus.proof`.

**Only a theorem or a lemma is mundane.** An axiom or a definition gives something its
meaning, and a pedantic textbook cites it: "by trichotomy", "by the definition
of an even number". A method is named on the line that uses it. `mundane` is
not a kind. A bare `mundane int-closure` is a defect, and so is `mundane`
before `axiom`, `definition`, `method`, `notation` or `precedence`, or before
a `define`. The mark decides the prefix a citation writes, `mun:`, and an
import repeats the header, `import mundane theorem
stdlib/numbers/int-closure`; it changes nothing else.

Every item says in `metamath-proof` how the Metamath build proves it, and
the thirty-eight axioms are proved the way every other item is: by a lemma
set.mm proves, or by a bridge `corpus/elaboration/stdlib/proved.mm` proves.
So an axiom's kind is the reader's view of it and not the kernel's. Notation
and methods keep their own records in `corpus/db/`.

The axioms of set theory are in `stdlib/sets`, as a reader of Halmos meets
them. Each that makes a collection says it exists, `𝒫X exists`, and assumes
the collection it is made from exists, so a proof citing them chains them,
as `proofs/halmos/union-exists` goes from pairing to unions. "Exists" is set
theory's word for a collection it allows, as against one too big to be a
set, such as the collection of all sets; the page's "set" is any collection
(`let X be a set`), so the one word is not asked to mean both. Foundation is
not stated: it speaks of a set's members as sets of the set's own sort,
which the sorts forbid, as they forbid x ∈ x, so the paradoxes it rules out
cannot be written. A proof that cites none of them never writes that a
collection it builds exists; the build shows it (`READERS.md`).

**A definition is where a word or symbol gets its meaning,** which is what
Reader A means by "by definition". It is not a statement whose two sides may
be put for each other. It may be an iff, `n is even ↔ there is k ∈ ℤ with n =
2k`; an equation; a set of cases, as `abs` and `C` are; or a description, as
`sqrt` is, the number that is at least 0 and whose square is x. A statement is
a clause of a definition when the definition could have said otherwise.
C(n, k) = 0 for n < k is a convention a writer chooses, so it is a clause of
C's definition. 𝒫∅ = {∅} is forced once 𝒫 is defined, so it is a theorem,
though it takes one step.

**Clauses with different conditions are cases of one sentence.** A `then`
group takes every hypothesis written above it, which is what `int-closure`'s
second group needs of its first integer. So C states its value at −1 as a
group of its own, and its value inside 0 … n and its zero above n as cases
under `let k ∈ ℤ`, as `abs` states its two:

```
definition C
  let n ∈ ℕ₀                                                          (H1)
  then        C(n, −1) = 0
  let k ∈ ℤ                                                           (H2)
  then        if k ∈ {0, …, n} then C(n, k) = n!/((n − k)!·k!).
              if n < k then C(n, k) = 0.
```

A step citing it gives the line that says which case it is in, as the binomial
proof's step 6 cites `m < m + 1`. The formula's (n − k)! is said only where
k ∈ {0, …, n}, so it is never said where it has no value.

**A function is a definition with a `sort` line.** The four are `gcd`, `C`,
`min` and `max`. They take `sort`, `metamath-builds` and `reads` beside the fields
every definition takes, and a `then` line is optional: `min` and `max` have
none, and what a proof needs of them is in items of their own. There is no
field for the applied form. The name is the record's and the number of holes
is the number of places `sort` gives before its arrow, so `definition gcd` with
`sort number, number → number` is applied as `gcd(_, _)`, and such a
definition's name is therefore one a formula can write. A function's syntax is
in its record and a notation's is in `corpus/db/notation.records`. That is why
a proof imports one and not the other: a function's name is a letter or word a
proof might give something of its own, and a notation's tokens are not.
Whether a name reaches a formula through a definition or through a notation is
the parser's concern, and a reader sees a definition either way.

**The kind and the mark are told apart by how a human proof treats the
item.**

- An **axiom** is what Reader A (`READERS.md`) takes as given rather than
  proved. Several laws of logic can be proved from one another, so one is
  chosen: excluded middle is the axiom, as textbooks present it, and the laws
  proved from it are theorems.
- A **theorem** is a result proved from the axioms and definitions.
- A **lemma** is a theorem the author labels as a step toward another
  result. It is everything a theorem is, and only its label differs.
- A **definition** is where a word or a symbol gets its meaning, as above.
- **Mundane** marks a theorem that is there for the theorem prover, one a
  textbook would not cite. That covers membership and closure, symmetry, the
  bookkeeping of sets and of logic, rearranging a sum, counting by a bijection
  or by disjoint parts. What a human proof states is the fact such a theorem
  is applied to, the bijection or the disjointness, and not the theorem. An
  axiom or a definition is never mundane: a pedantic textbook cites it, "since
  p is prime, p > 1, by the definition of a prime".

A record proved by a Parley proof and that proof's header say the same
words, `mundane` included.

**Mundane is the dull-fact idea of `READERS.md` applied to a theorem.** Both
pick out what a human proof leaves unsaid. The dull-fact test does it by a
step's role in one proof, and decides whether the step is written as a
`requires` line. The mark does it by the theorem, once for every proof that
cites it, and says whether a reader needs to see the step. `READERS.md`, after
its paragraphs on dull facts, says how the two relate and where they differ: a
requires line may cite a definition, and a numbered step that cites a mundane
theorem may be one the argument uses, which no dull fact is.

**Every symbol a proof writes is primitive or has one definition.** The
primitive symbols are the logical words (not, and, or, if … then, ↔, for all,
there is), = and ∈, ℝ with + − · / < ≤, and the numerals. ℝ has no definition:
its axioms, completeness and trichotomy with the field and order laws
`algebra` and `inequalities` apply, are what a textbook defines it by. Every
other symbol has exactly one definition, and where the library states its
meaning more than once, one statement is chosen and the others are theorems.
A notation record says how a symbol is written and what set.mm term it
builds; its meaning is in the definition. The symbols that have none yet are
the first follow-up below.

**The named theorems, checked against the proofs.** Each was read at every
step that cites it, asking whether a textbook names it there. Every theorem
not in this table is mundane; every axiom and definition is named.

| item | header | where it is named |
|---|---|---|
| parallel-through | `theorem` | "draw the line through R parallel to PQ", angle-sum step 1; proved on the page from the parallel postulate |
| pascal, division-algorithm, prime-factor, gcd-mod, divides-gcd, group-cancel, archimedean, sum-telescopes | `theorem` | "by Pascal's rule", "by the division algorithm" |
| sigma-multiplicative, sigma-prime, sigma-prime-power | `theorem` | "σ is multiplicative", "the divisor sum of a prime", euclid-perfect steps 6, 7 and 9 |
| cos-add, sin-add | `theorem` | "by the angle-addition formulas", de-moivre steps 2.5 and 2.6 |
| rolle | `theorem` | "by Rolle's theorem", mean-value step 22 |
| remainder | `theorem` | "by the remainder theorem", factor step 1 |
| convergent-bounded, archimedean-natural | `theorem` | "a convergent sequence is bounded", harmonic step 1.2; "by the Archimedean property, choose N > 2M", harmonic-unbounded step 3 |
| prime-powers-unique | `theorem` | "by unique factorisation", rationals-countable step 7.6 |
| pigeonhole | `theorem` | "by the pigeonhole principle", erdos-szekeres step 1.17 |
| continuous-sum, continuous-linear, derivative-sum, derivative-linear | `theorem` | "a sum of continuous functions is continuous", "the derivative of a sum is the sum of the derivatives", mean-value steps 11 to 16 |
| congruent-cancel, product-reorder, product-congruent, product-factor, product-coprime, coprime-divides | `theorem` | "cancel a, which is coprime to n", "the same remainders in another order", "congruences multiply", "a comes out once per factor", "a product of numbers coprime to n is coprime to n", "n divides the product and is coprime to one factor", euler steps 7.7, 10, 12, 14, 18 and 21 |
| triangle-inequality | `theorem` | "by the triangle inequality", distance-triangle step 1; `proofs/wiedijk/triangle-inequality.proof` proves it as its own theorem |
| alternate-angles, angles-on-a-line | `theorem` | "alternate angles are equal", "the angles on a line make 180°", angle-sum steps 2 and 4 |
| altitude-foot, law-of-sines | `theorem` | "drop the altitude from the right angle to the hypotenuse", "by the law of sines", pythagoras step 1, thirty-sixty-ninety step 1 |
| coprime-square | `theorem` | "coprime numbers whose product is a square are squares", primitive-triple step 45 |
| continuous-difference, derivative-difference | `theorem` | "a difference of continuous functions is continuous", "and of differentiable ones differentiable", equal-slopes-inside step 5.5 |
| count-functions, count-one-to-one | `theorem` | "there are \|Y\|^\|X\| functions from X to Y", "and \|Y\|(\|Y\| − 1)⋯ of them are one-to-one", birthday steps 5 and 10 |
| area-by-sine, law-of-cosines | `theorem` | "the area is half the product of two sides and the sine of the angle between them", "by the law of cosines", heron steps 1 and 2; `proofs/wiedijk/law-of-cosines.proof` proves law-of-cosines as its own theorem |
| bernoulli-difference, sum-telescopes-up | `theorem` | "B(n, x + 1) − B(n, x) = n·x^(n − 1)", "the sum telescopes", sum-of-powers steps 1.1 and 2 |
| absorption | `theorem` | "by the absorption identity", ballot-recurrence step 22 |
| bernoulli-inequality | `theorem` | "by Bernoulli's inequality", am-gm-power step 1.2.14.3 |
| phi-prime, product-congruent-termwise, prime-divides-product | `theorem` | "φ(p) = p − 1 for a prime p", "multiply the congruences factor by factor", "by Euclid's lemma", wilson step 5.7.2, paired-product step 19, wilson step 5.14.1.4 |
| heron | `theorem` | "by Heron's formula", heron-formula step 1; `proofs/wiedijk/heron.proof` proves it as its own theorem |
| chord-midpoint-right-angle, intersecting-chords | `theorem` | "the line from the centre to the midpoint of a chord is perpendicular to it", "by the intersecting chords theorem", chord-bisector step 4, chords-through-circle step 1; `proofs/wiedijk/chords.proof` proves intersecting-chords as its own theorem |
| perpendicular-foot | `theorem` | "drop the perpendicular from P to line QR", law-of-cosines step 1 |
| triangle-inequality-points, triangle-inequality-strict, triangle-equality-between | `theorem` | "by the triangle inequality", "strictly, unless Q lies between P and R", "equality puts Q between them", difference-of-sides step 1, greater-side-greater-angle step 10, triangle-equality-case step 1 |
| rolle-on-part, cauchy-mean-value, continuous-extension | `theorem` | "by Rolle's theorem", "by Cauchy's mean value theorem", "extended by its limit, f is continuous at c", cauchy-quotient steps 3.1 and 4, quotient-between step 14 |
| continuous-constant, continuous-power, continuous-scaled, continuous-quotient, derivative-power, derivative-scaled | `theorem` | "a constant, a power, a multiple and a quotient of continuous functions are continuous", "the power rule", integrand-continuous steps 2, 3 and 10, remainder-functions step 9.13.2 |
| derivative-finite-sum | `theorem` | "differentiate the polynomial term by term": stated of a polynomial, Σ(k = 0 to n + 1) a(k)·xᵏ, not of any finite sum of functions, power-sum-on-the-reals step 2.2, taylor-polynomial-derivative step 15.4 |
| division-exists, shorter-division, integral-unique, integral-value | `theorem` | "[a, b] is cut into pieces shorter than δ", "the integral is one number", integral-order steps 11 to 13, integral-value step 1.1, fundamental-calculus steps 7.9 and 17.4 |
| integral-order, integral-of-an-equal-function | `theorem` | "a smaller integrand gives a smaller integral", "functions equal on [a, b] have one integral", remainder-between-bounds steps 27 and 28, integral-within-a-domain step 21 |
| uniformly-continuous, continuous-composite, continuous-sqrt | `theorem` | "f is uniformly continuous on [a, b]", "a composite of continuous functions is continuous", "and so is the square root", integral-from-antiderivative step 8.2, chord-continuous steps 16 and 20 |
| chain-rule, zero-derivative-ends | `theorem` | "by the chain rule", "a function whose derivative is 0 takes one value at both ends", circle-area steps 35.8 and 37 |
| derivative-arctan | `theorem` | "the derivative of arctan is 1/(1 + x²)", taken from the backends as sin-below-angle is, remainder-after-one-term step 6 |
| derivative-sin, derivative-cos | `theorem` | "the derivative of sin is cos", "and of cos is −sin", angle-less-product steps 8 and 9, chord-moving step 4 |
| continuous-bounded, integer-polynomial-at-a-fraction, roots-isolated, polynomial-on-the-reals | `theorem` | "a continuous function on [a, b] is bounded", "q^N·F(p/q) is an integer", "the roots of a polynomial are isolated", "a polynomial is continuous and differentiable", liouville steps 4, 7 and 14, value-at-a-fraction step 1 |
| monotone-limit, limit-at-most, limit-at-least, algebraic-root | `theorem` | "an increasing sequence bounded above converges", "a bound the terms keep, the limit keeps", "an algebraic number is a root of a polynomial with integer coefficients", liouville-number steps 9, 10.1, 10.16 and 10.20 |
| continuous-square, derivative-square, convergent-abs-bounded | `theorem` | "x² is continuous", "and differentiable", "a convergent sequence is bounded in size": not cited by a proof, only by the tests (`tests/notations/integrals.proof`, `tests/notations/calculus.proof`, `tests/stdlib/sequences.proof`) |
| signed-angle-sum | `theorem` | "the angles of a triangle add up to π", in signed form, angle-at-centre steps 7 and 8 |
| pythagoras, bezout, least-combination-divides, power-of-a-point | `theorem` | "by Pythagoras", "by Bézout's lemma", "the least positive combination divides both", "the power of P", power-of-a-point steps 8.10 and 8.12.15, coprime-divides step 1, bezout step 10, intersecting-chords step 1; pythagoras and bezout are the library's copies of the Wiedijk proofs of those names, which keep their own |
| angle-sum | `theorem` | "the angles of a triangle make 180°": not cited by a proof; the library's copy of `proofs/wiedijk/angle-sum.proof` |
| angle-at-centre, same-arc-angles | `theorem` | "the angle at the centre is twice the angle at the circle" (Euclid III.20), "angles on the same arc are equal" (III.21), same-arc-angles steps 7 and 8, intersecting-chords-by-angles step 30 |
| prime-divides-power | `theorem` | "by Euclid's lemma, for a power": not cited by a proof; `proofs/setmm/prime-divides-power.proof` proves it as its own theorem |

Some mundane theorems are worth a word, since a reader might expect otherwise:

| item | header | why |
|---|---|---|
| powerset-empty, or-left, or-right | `mundane theorem` | the definition applied, not the definition |
| derivative-real | `mundane theorem` | a real function's derivative is real, which no textbook says aloud: a requires line of mean-value step 29 |
| three-rays, isosceles-signed-angles, same-side-turns-alike, signed-angle-zero, pi-positive | `mundane theorem` | what the circle theorems see in the figure: turning from one ray to a second and on to a third turns from the first to the third, up to whole turns; the base angles of an isosceles triangle turn alike; two points on one side of a line see a segment of it turned alike. Each is a lemma of `corpus/metamath-bridges/circles.bridge`, about arguments of complex numbers, angle-at-centre and same-arc-angles |

`divides-gcd` is a theorem because the definition of gcd says a common divisor
is at most the gcd, and that it divides the gcd takes Bézout's identity or
Euclid's algorithm to show. `well-ordering` and `side-angle-side` are proved in
some presentations, and are axioms here because Reader A meets them as the
Well-Ordering Principle and the SAS postulate.

Counted this way, of the 4,208 numbered steps in `proofs/` whose reason cites
a library item, 2,465 cite a mundane theorem, 219 a named theorem, 203 an
axiom and 1,321 a definition. Of the 659 requires lines that cite a library
item, 633 cite a mundane theorem and 26 a definition.

### Follow-ups

1. **Symbols with no definition are to get one where a proof needs it:** ∅,
   {x}, |X|, "is finite", ℕ, ℤ and ℂ. No proof unfolds
   any of them: a proof about ℕ argues by `induction`, which set.mm proves from ℕ's definition
   below the readable layer, and a proof about ℂ asks of it only that i·i =
   −1 and that ℝ lies inside it. Their honest definitions are harder than
   what Reader A brings. |X| = n means there is a bijection from X to
   {1, …, n}. set.mm's ℕ (`dfnn3`) is the intersection of every set of reals
   that holds 1 and is closed under adding 1, which needs a notation for the
   intersection of a set of sets, and ℤ (`elz`) is defined from ℕ.
2. **`bijection` states one direction of its meaning.**
   `bijection` says a map that is one-to-one and onto gives a bijection, and
   `notation bijection` reads "there is a bijection from X to Y" as set.mm's
   equinumerosity. The way back is the theorem `bijection-onto`, which says
   only what a proof has needed of it: there is f : X → Y onto Y. A
   definition saying there is a bijection from X to Y exactly when some f :
   X → Y is one-to-one and onto could be written, since the formula language
   says "there is f : X → Y with …" and `f : X → Y is one-to-one and onto`,
   and would replace both.
3. **Matrices, for Cramer's rule and Cayley–Hamilton.** A new file,
   `corpus/stdlib/matrices.records`, holds:
   - the permutations of a set and the sign of a permutation, which det
     needs;
   - det, by the sum over permutations: det(A) = Σ over the permutations σ
     of {1, …, n} of sgn(σ)·A(1, σ(1))·…·A(n, σ(n)). This is set.mm's
     `df-mdet` and `mdetleib`, and Mathlib's `Matrix.det`, with no bridge;
   - adj, by cases: the 1 × 1 identity at n = 1, and by cofactors at n ≥
     2, adj(A)(i, j) = (−1)^(i+j)·det(A with row j and column i removed).
     set.mm's `subMat1` and `madjusmdet` (Arnoux's mathbox, which the
     library already cites for `elq2`, `bcneg1` and `reopn`) give the
     cofactors. Mathlib's `adjugate_fin_succ_eq_det_submatrix` gives them
     for 0-based rows, so Lean needs a bridge (`adjugate`, and `adjugate_1`
     at n = 1). det is defined at every n ∈ ℕ;
   - the theorems the two proofs cite: det is linear in one column, and is
     0 with two equal columns (`mdetrlin`, `mdetralt`, turned to columns by
     `mdettpos`), and A·adj(A) = det(A)·I (`madurid`).

   adj is defined by cofactors even though defining it by replacing a
   column with a unit vector is closer to both backends. A library
   definition is the textbook's, and the backends bridge to it.
   The column form can be a theorem.
