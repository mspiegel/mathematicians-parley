# Elaborating the corpus

A readable proof becomes a proof each backend's verifier accepts: a
Metamath proof over set.mm (`METAMATH.md`) and a Lean proof over Mathlib
(`LEAN.md`). This document holds what is common to both: how a build runs,
what it takes from the checker, and the rules every proof a backend writes
is held to.

```
parley build metamath [<name>]
```

run from the working tree, writes every generated file, or the one named,
and says which changed; set.mm is where `SET_MM` says, or `./set.mm`.
`parley build lean` writes the same proofs over Mathlib (`LEAN.md`). Each
build begins with the check (`checker::front`) and prints what `parley
check` prints. A problem outside every theorem ends the build there.
Otherwise every failure, a theorem the checker refuses or a file the build
cannot make, is reported; what cites it is not built, and is reported as not
built because of it; everything else is built; and the build exits 1. The
old file of anything not built is removed, so that what is on disk is what
the run made. The files of one wave, none of which reads another, are made
side by side on `PARLEY_THREADS` threads, and the memory limit and the
largest peak are each file's own, counted on its thread. A theorem is named in
full, by its proof file and its own name:
`proofs/wiedijk/sqrt2-irrational/odd-square`. `parley gate` checks what was
built, and builds everything afresh in memory to compare it with the files in
the tree, so an elaborator broken while the built files are left alone fails
the gate. `parley evaluate metamath [<name> …]` runs the verifier
alone, over every Metamath file in the tree, or the named theorems' and those
they include, in one run. It reads the files as they are and writes nothing.
`parley evaluate lean [<name> …]` asks Lean the same (`LEAN.md`).

The elaborator and the Lean writer use one strategy wherever their targets
allow it (`GOALS.md` decision 20). Where the Lean writer needs a fact the
elaborator proves for itself, such as a membership said once, 2^(p − 1) ∈
ℕ₀ from the requires line p − 1 ∈ ℕ₀, the fact belongs in the checker's
record. Neither backend re-derives it. A change to how the elaborator reads
or proves a kind of term is a change to the Lean writer's too, or a
difference `LEAN.md` explains.

## The checker reads the page, and each backend builds what it read

`parley build metamath` and `parley build lean` each run the checker first
(`checker::checked`). `parley build all` runs it once and builds both from
its record. The checker reads the corpus once and decides every question
about the page: which sentence a citation takes and under what binding,
which memberships the page says once, what each part of a block owes, and
whether a step uses what it names. It hands the build a `CheckedCorpus`,
and a build refuses a theorem the checker reports anything in, with the
checker's own message (`GOALS.md` decision 19). Every sentence the checker
read is in the record (`CheckedTheorem::page`, `items`), and a backend
takes each from there and parses nothing. A step the checker accepts and a
backend cannot prove is a fault in that backend. It is reported as one and
fixed there.

## Side conditions

A `requires` line has two halves — the claim, and the reason the page gives for
it. `GOALS.md` decision 9 says the readable text is canonical and the kernel
proof is derived from it, so **both halves are used**: the fact a line asks for
is proved by the reason that line gives, or the backend says it cannot.

### Facts the text never writes

What no `requires` line spells out comes from the checker's record or the
shared rules, and neither backend searches for it:

- a membership, by the one membership rule (`citing::reason`; "A membership
  said once", below);
- a sum's index into its range;
- a define's argument into its domain, as the record places it;
- a function's type, from the record's `typed`.

A fact the record and the rules do not give is a gap in the backend, never
a search. How each backend words such a fact for its library is its own
(`METAMATH.md`, `LEAN.md`).

#### One formula in several spellings

Two trees that differ by a spelling (`SYNTAX.md`, Spellings of one
formula) or by an identity element (`SYNTAX.md`) are one formula. The
checker puts each tree in one standard form, worked out once and kept on
the node (`matching::standardized`), and compares two trees once, by
their standard forms, with no second try. The standard form is made by
declared rewrites, each noted with its place in the tree (`Rewritten`):

- a spelling put in its notation's standard order, `x > 0` as `0 < x`,
  and one holding another in a hole read as a third, a product over
  {a, …, b} as the product from a to b, both taken from the notations'
  `metamath-builds` lines;
- a fact in its standard form, `X ⊆ A` as `X ∈ 𝒫A` and `P is on line AB`
  as `P ∈ line AB`, by the rows of `rules::OTHER_FORMS`, each with the
  lemma that crosses between the two;
- an identity element dropped, L(p + 0) as L(p), where each operation's
  notation record says which element is an identity, and in which hole
  (`identity`).

A meeting records, for each tree, the rewrites that take it to the
standard form (`Meeting::first`, `second`), beside the turns, flips and
defines read out that the comparison makes. A backend crosses from one
tree to the other by them. It replays the first tree's rewrites in turn,
then makes the meeting's turns and flips, then replays the second tree's
rewrites back. A spelling that builds one term in the backend needs
nothing. An identity element dropped, or a fact crossed to its other
form, takes the rewrite's lemma, and what the lemma asks of its terms is
settled as a membership is.

#### A membership said once

`READERS.md` has a membership in a number system said once, where a letter
is introduced. Whether a membership is said once, and why, is one rule
both tools read, `citing::reason`. Which system a letter is in is the
checker's (`CheckedTheorem::introduced`), and so are the sums said once by
their terms (`CheckedTheorem::said_sums`). A backend proves the reason the
rule gives and decides nothing of its own.

## What a backend takes from the checker

For each step the checker records the page facts it settled, and a backend
reads those it needs and does not find them again. `CHECKER.md` says what the
record is and how to decide whether a fact belongs in it, and each field is
described in `src/checker/record.rs`.

One rule governs what a backend may do with a define. Two claims are carried
one to the other with a define read at its argument only where the record
says the checker read it, and only in the claim it says:

- where a line meets what cites it, the defines the meeting read out, each in
  the tree it names;
- at a step by a define, or a link citing one, each define the step cites,
  wherever it stands;
- in the hypothesis that names them, the defines the statement writes out;
- inside a calculating reason, the defines it was read with.

A map the page writes is read at its rule wherever it is applied. An
argument's membership is proved from the entry for the function applied, and
never from another function's entry for the same argument.

## ℝ inside ℂ: one law, each backend in its own way

**A law is stated once, over ℂ, and a real term cites it as written.** A
real number is a complex number and a real matrix is a complex matrix, so
`sum-add` or `trace-of-a-product` over ℂ holds of reals as it stands. A
record has a copy over ℝ only where the two say different things: an order,
which ℂ does not have, or a conclusion that something is real, as
`determinant-of-a-linear-matrix` gives real coefficients for real matrices.
Such a copy is named plainly, and the one over ℂ `<name>-complex`
(`DATABASE.md`). A copy made only so that real terms can cite a law is a
second record of one fact, and every copy is one more place for the two
backends to differ.

The two backends meet the citation differently, because their targets hold
ℝ and ℂ differently:

- **Metamath widens to ℂ.** In set.mm ℝ is a subset of ℂ, so a real number
  needs no conversion and a law over ℂ applies to it by its membership.
  Every matrix operation is written over `CCfld`, whatever its entries. A
  real matrix is taken into the complex ones by `gmrcmapss`, `( RR ^m A )
  C_ ( CC ^m A )`. Where a result must stay real, the operation is written
  over ℝ, held there by the real closure law, and carried to its form over
  ℂ by that operation's rule in `rules::STANDARD`, one rule per operation
  (`METAMATH.md`).
- **Lean follows the type system.** In Lean ℝ and ℂ are two types, and a
  real is not a complex number without a cast. So a law is written over
  any ring or field of its kind wherever Mathlib's form allows: `{K :
  Type*} [Field K]` for matrices, a commutative ring, a field or an ordered
  field for numbers (`items::general_kind`). A citation takes K at the type
  of the values it gives: ℝ for real ones, with no cast. Only a law that
  cannot be general, because its proof is a Parley proof over ℂ or it names
  ℂ itself, is cited raised: `(x : ℂ)` for a number, `complexOf A` for a
  matrix. `exact_mod_cast` then reads the result back in ℝ, through the
  cast lemmas each raising has (`LEAN.md`).

Neither backend works out for itself that a term is real. Each takes it
from the record (decision 20). What differs is only what its own target
needs to hold a real term where a complex one is stated.

## Nothing a file says is assumed

A line no route builds stops that theorem's build with a defect naming it,
and nothing is taken as stated in its place. In the Metamath build that
ends the build there (`METAMATH.md`). In Lean the theorem is reported as
one the Lean build cannot write, and so is everything that cites it
(`LEAN.md`).

An item is only as true as what it says, and a name it leaves open is read
as anything at all. `mun:stdlib/counting/card-nonempty` said `assume |X| = k + 1`
without saying what k was, and at k = −1 and X = ∅ it was false. So `parley
check` refuses a name of no known sort standing where a notation wants a
number, in any item's assumptions and any theorem's conclusion; a bound name
is spoken for, and so is the name a definition defines over.

## Provenance: what each proof rests on

`GOALS.md` decision 9 says a proof is derived from the readable text, so
every proof a backend writes carries what on the page it rests on. Three
rules follow, each a defect naming the line. What each step, block and
requires line may rest on is the checker's record
(`CheckedTheorem::rests_on`), and both backends check their proofs against
it: Metamath where each proof is sealed (`METAMATH.md`, "Provenance"), and
Lean after each theorem is written (`src/lean/theorem/rests.rs`).

- **R1 — a step rests only on what it names**: the lines it cites, its own
  requires lines, the requires lines of each let it reads, the sorts in
  scope and the memberships the page says once; a block also on its own
  steps, what it assumes, and what a `join` closing it names.
- **R2 — a requires line rests only on its reason**: the lines its reason
  cites, and none of the step's other requires lines (`SYNTAX.md`). A
  calculation or substitute row rests on all of its step's
  (`Step::requires_under`).
- **R3 — everything a step names does work.** The checker judges it, in two
  parts:
  - **A requires line says what the step's other lines do not.** What the
    step has without the line is the lines it cites, the requires lines above
    it, the lines below it whose reason is a bare `from`, and what each of
    those implies (`READERS.md`, what a membership says). So `requires A ∈ ℂ:
    membership` under `requires A ∈ ℝ` is refused, and a letter's or a
    numeral's membership is not written at all. A line below with any other
    reason may rest on this one, as `2^p − 1 ∈ ℕ: mun:prime-nat` rests on
    `2^p − 1 ∈ ℤ` above it. A requires line below does not see the step's own
    citations (R2), so a line saying only what those give is refused only
    where no line below needs it.
  - **Each line a reason names, and each requires line, is needed.** Each is
    taken away in turn and the step checked again as a theorem of that one
    step. One whose absence leaves nothing newly wrong does no work. Two lines
    are not asked: the one line a reason cannot be written without, and one
    that shows the reader an exhibit's value. A line saying a defined
    function's argument is in its domain is asked like any other: the checker
    asks for the membership itself, and takes it from the `let` line that
    introduces the letter, so a line saying it again does no work.

### What a step needs

A line does work where the step needs what it says, and what a step needs is
set by what it does:

- **A step citing an item** needs what the item's statement asks. An `obtain`
  needs the item to give a "there is" from what the step names. Where an item
  takes a sum's terms as a function, `let t : {a, …, b} → ℝ`, the hypothesis
  says every term is real, which the page does not write. What it needs is
  then the memberships the term is built from, or, where the term holds no
  name to ask one of, 1/T(k) with T a defined function, the hypothesis said
  whole: "for all k ∈ ℕ, 1/T(k) ∈ ℝ".
- **A step that exhibits, instantiates or unfolds a define** needs each thing
  it puts somewhere shown to belong there. An `exhibit` of "there is d ∈ ℤ
  with d > 1" at d := 2 needs 2 > 1 written, while 2 ∈ ℤ is said once. An
  equation whose sides are one term at the value needs nothing. An
  `instantiate v := t` needs t in what v ranges over. A define needs each
  argument in its domain, and a recursion its step's index: a(k + 1) needs
  k ∈ ℕ₀, and a(0) nothing. An argument holding a sum's index is not asked,
  since it is a term of the sum.

What a line implies besides what it says is one set of tables both tools
read, in `src/rules.rs`. A line putting a letter in a range puts it in the
range's number system too: ℤ, and ℕ for a range from 1 and ℕ₀ for one from 0. One
putting it in a listed set puts it in the least number system holding each
thing listed (`citing::listed_system`), which each backend proves of each.

Terms are compared in the standard order above, and an equation or its denial
either way round. A divisibility of a difference is a congruence in the
kernel too, and `|P − Q|` a distance, but the page says each as its own
claim, and they are compared as written. `tests/invariance.rs` rewrites the
proofs in ways that keep what they say, and asks that the checker and both
backends still accept them.

A numbered line whose every use is by requires lines, or by the hypotheses of
items other steps cite, is a dull fact by `READERS.md`'s definition and is
written as requires lines at each use. Nothing reports one. The corpus keeps
only the kind `READERS.md` names as the exception, a fact said of every
member whose reason needs facts at the member.

## Lines taken away

What the page needs is the checker's to say. A line the checker does without
and the build does not is a fault in the build, and is fixed there.

Two lines of one step can stand in for each other, each needless while the
other is there and one of them needed. So where a step does without several
lines one at a time, the checker also takes them all away at once, and where
that fails it says that they say one thing twice and one is enough.
