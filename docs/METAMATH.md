# The Metamath backend

Metamath is a language for formal mathematics with almost nothing built
in. A database states axioms and definitions as strings of symbols, and a
theorem is proved by substitution alone: each step puts expressions in for
the variables of an axiom or an earlier theorem, and the verifier checks
that the strings match. With no tactics and no type theory, a verifier is
short enough to read, and several independent ones check the same proofs.

set.mm is the largest Metamath database. It builds ordinary mathematics
from classical logic and ZFC set theory, with tens of thousands of proved
theorems running from the real and complex numbers to analysis and number
theory. `parley build metamath` writes each proof of the corpus as a
Metamath proof citing set.mm's theorems, and the gate verifies them with
metamath-rs, the verifier of metamath-knife.

More: the Metamath home page, https://us.metamath.org/; the book
*Metamath: A Computer Language for Mathematical Proofs*,
https://us.metamath.org/downloads/metamath.pdf; set.mm in the Metamath
Proof Explorer, https://us.metamath.org/mpeuni/mmset.html, and its source,
https://github.com/metamath/set.mm; metamath-knife,
https://github.com/metamath/metamath-knife.

This document gives an overview of the elaborator, and then what its source
does not say plainly: the choices it rests on and why, what set.mm asks that
a reader would not expect, and what is left unchecked. How each piece is done
is in `src/metamath/`, whose module comments describe it. What both backends
share is in `ELABORATION.md`, what the checker records is in `CHECKER.md`,
and what each method decides is in `METHODS.md`.

## Overview

`parley build metamath` writes one file for each theorem, under
`corpus/elaboration/` at the path of its proof file, and two for the library
in `corpus/elaboration/stdlib/`:

- `definitions.mm`, the constants this corpus declares;
- `proved.mm`, what set.mm does not state and the readable layer cannot,
  written from the worksheets in `corpus/metamath-bridges/`. The worksheets
  are the only statement of what it proves (`proofs/worksheet.rs` gives their
  form).

Two things shape the whole design:

- **Deduction form.** Every line is an implication whose antecedent is the
  scope it sits in. So a step's expansion is a function of the step *and of
  the scopes it sits inside*. A step cannot be expanded in isolation and the
  results put end to end.
- **What the page leaves out.** The readable layer writes which side
  condition a step needs but never how to prove it. That comes from the
  checker's record and declared tables, never from a search.

The page's language is not the elaborator's to change. Every difference
between how the page says something and how set.mm says it is bridged on
set.mm's side, so that a proof reads as a mathematician writes it.

## How the elaborator is built

The elaborator is six parts, each an `impl` block on the one `Elaborator` in
`src/metamath/state.rs`:

| part | what it does | where |
|---|---|---|
| reading | a sentence the checker read, as set.mm terms | `reading.rs` |
| scopes | the context each line is proved under; closing a block into its claim | `scopes/` |
| the matcher | a lemma fitted to a claim, and what it asks discharged | `matcher/` |
| rule tables | which set.mm lemma does each job | `src/rules.rs`, read by `tables/` |
| the calculators | proofs for `algebra`, `inequalities`, `arithmetic` | `calculators/`, `normal/`, `real/` |
| the proof rules | refusing a proof that rests on what its step does not name | `provenance.rs`, `in_hand.rs` |

`elaborate/` is the step loop that drives them. `src/citing/` belongs to
neither tool: the checker and the elaborator both ask it what a cited item
wants and gives, so that they cannot differ.

**Growth goes into the tables first.** A pilot that meets a new difference
between the page and set.mm adds a rule or a table entry. A new part is for a
new kind of reasoning that no part covers. A special case written into a
part is what this shape exists to prevent.

**Two things written differently are one claim when they reach one standard
form.** The matcher compares through declared rules, each a set.mm theorem,
and each application is a step of the proof (`GOALS.md` decision 5):

- A one-way rule rewrites toward the side whose variables all appear on the
  other. This is what makes rewriting end and have one answer.
- A symmetric rule, a = b or a commuted sum, puts its sides in a fixed order,
  read with bound letters as blanks. An order relation is never one of these.
- A rule that asks something first is applied only where it closes a
  difference, with what it asks settled there.
- A name a define introduced is what it names, only where the proof being
  built may rest on the define. Read wherever the define is in scope, a name
  would be written out and folded back in a step that never uses it, and the
  step would rest on a define it has no reason to cite.
- A defined function applied to a value is its rule there.
- Claims that differ only in bound letters are one.

Spellings are read in one direction, of what a lemma says, and never of a
claim. Two crossings are kept out of the standard form, because they would
apply wherever two terms merely differ: an identity element dropped, and a
fact in its other form, X ⊆ A and X ∈ 𝒫A. Each is made only where the
checker's record notes it.

## The statement a theorem becomes

Hypotheses are conjoined into an antecedent.
`lem:proofs/wiedijk/sqrt2-irrational/odd-square`,

```
lemma odd-square
  let n ∈ ℤ                                                           (H1)
  assume n is odd                                                     (H2)
  then n² is odd
```

becomes

```
$p |- ( ( A e. ZZ /\ -. 2 || A ) -> -. 2 || ( A ^ 2 ) )
```

and not the obvious reading, with each hypothesis a `$e` statement of its
own. That form verifies but cannot be cited where it is needed: a Metamath
essential hypothesis has to be discharged by a proved statement, and a step
citing the theorem from inside a `contradiction`, `cases` or `obtain` block
has none, since every line there is an implication out of a supposition. So
the form is decided by where the theorem may be used, which the theorem
cannot know, and every theorem gets the same one.

**A group is a structure the page never writes.** `let G be a finite group
with operation · and identity e` is a class W with `W e. Grp`. G names
`( Base ` W )` and e names `( 0g ` W )`, and the notations that need the
group's operation, inverses or powers are filled from W, found by the group
the sort of the elements beside them carries. "For all groups K" and "there
is a group P" quantify a structure over `Grp` in the same way.

𝔽₂[G] is `( Base ` ( ( Z/nZ ` 2 ) MndRing W ) )`, set.mm's sums of elements
of a monoid. set.mm does not prove that this is a ring, and
`group-rings.bridge` does. An element g of G stands in it as its unit vector,
`( ( ( Z/nZ ` 2 ) unitVec ( Base ` W ) ) ` g )`, though the page writes g.

**A definition from outside the theorem** is written out in the statement and
is a name in the proof. The set.mm statement then never names it, and a
theorem citing it needs none of its file's defines.

## Scopes

Every block widens the antecedent by what it assumes and closes with one
lemma: `rexlimdva` for `obtain`, `pm2.65d` for `contradiction`, `ex` for
`proof`, `nnindd` or `nn0indd` for `induction`, `mpjaodan` for `cases` and
`impbida` for `both directions`. What is not plain from the lemmas:

- **An `obtain` is a scope and not a step.** There is no kernel move that
  hands you a name. Everything below is proved out of the obtained facts
  conjoined onto the antecedent, and the existential is discharged at the
  end. An `obtain` inside a case is discharged where that case ends, since
  the closing lemma wants each case over the scope the case opened.
- **A `define` is taken as an `obtain` is**: there is x with x = E, once E is
  a set. The variable is a spare and never the name's own letter, which keeps
  Cantor's defined B apart from the B its conclusion binds.
- **set.mm discharges one or two names at once and has no lemma for three.**
  An `obtain` of three or more takes them away one at a time until two are
  left. The page writes one line whatever the count.
- **An existential carries set.mm's bound letter**, so every obtain renames
  it. Two obtains from one definition in nested scopes make this compulsory:
  the second scope's antecedent already holds the first name free.
- **An induction's claim is taken apart.** Every other method consumes a
  claim whole. This one needs it as a function of the letter, at four
  instances: general, at the start, at the successor, and at the claim's own
  letter. The text writes the last alone as "for all".

**Where a step is proved is not always where the text puts it.** set.mm's
disjointness conditions (`$d`) can make a step illegal under the antecedent
the page states it under, while it is provable one scope out. `fsump1`
forbids its summation variable in the antecedent, and an induction hypothesis
that is an equation between sums holds that variable. The readable order is
still right, since the reader needs the step where it stands, so what moves is
the elaborator's order. A step is proved in the innermost scope the lemma's
conditions allow and carried back in.

A step proved further out is proved only from what is known there: a line
proved inside is a proof of another statement, which the verifier would
refuse. Two things therefore keep a lemma in the innermost scope where they
can. The claim's bound letters are renamed first, and the outer scope is
taken only if that fails. And an antecedent that only an inner assumption
gives is discharged after what is built so far has been carried in.

This is the only rule in the expansion about *where* a step may be emitted
rather than which lemma it emits.

## Names and bound letters

Which letter a statement binds is no part of what it says, but set.mm's
lemmas say which letters must be apart. So the letters are chosen by rule and
not searched for. Before proposing a lemma or a language rule to close a gap
about letters, look here:

- **A letter a lemma keeps apart from its scope, and the claim does not fix,
  is given one nothing in the proof holds.** This is done even where the
  lemma's own letter would serve, so that no step depends on which letter a
  cited line happened to bind.
- **A fact answers a claim that says the same over other bound letters**,
  whatever the binder and however deep it stands. Every letter is moved to
  one nothing holds and from there to the claim's, so that none is caught on
  the way.
- **A lemma may bind one letter at two binders where the claim spells two**,
  as `count-shift` binds i on both sides. The claim is respelt as the lemma
  has it before the fit, and the result carried back. The other way about, a
  lemma re-indexing a sum keeps two letters apart where the page writes k on
  both sides.
- **A value is put under a binder by one rule.** Each letter the binder binds
  that the value spells moves to a letter nothing holds, the same way across
  all the lemma's hypotheses, since a set variable is one variable throughout
  a theorem.
- **A map's rule is read in a second spelling fixed once for each map**, so
  that the map is one term wherever it stands. The lemmas for maps keep the
  bound letter apart from the domain, and Schröder–Bernstein's M read at C,
  itself built from M, would otherwise put a map over its own letter.
- **A change under a binder whose letter the scope spells** is made over a
  letter nothing holds and renamed back. A sum's or a "for all"'s member is
  brought into scope while its body is changed, as T(k) is T's rule only for
  k in T's domain.
- **A statement's binder is kept apart from the defines written out under
  it**, by the rule the checker uses (`matching::binder_apart`). With `let M =
  k + 1`, "there is k ∈ ℤ with k = M" is stated of a letter a with a = k + 1.

`tests/elaborator/bound-names.proof` holds a proof of most of these shapes,
and `proofs/wiedijk/schroeder-bernstein.proof` is the proof of the rest.

Two more facts about names:

- set.mm has 26 lettered set variables, and Lagrange's theorem alone needs
  more. Spares run on into set.mm's primed letters, which no reader writes.
- A binder's name may be one set.mm declares as a class, as Cantor's B is, and
  then no letter will do.

## Defines

**A defined function is a map.** `let S(m) = Σ(j = 1 to m) j, for m ∈ ℕ` is
the map sending each m ∈ ℕ to that sum, and the name with its equation, as
any define is. To the calculators `S(n)` is one atom. Elsewhere the standard
form reads it as the rule at n. set.mm's shortest lemma for that, `fvmptd`,
cannot be used, since it forbids the map's letter in the scope and the scope
holds the define's own equation. A function of two arguments is set.mm's
`cmpo`, and each argument beyond two adds a map inside it. A function on
pairs is the same `cmpo`, a function on `( X X. Y )`, applied to the pair by
`cfv` and not by `co`; `df-ov` makes the two one value.

**A function asked on a part of its domain is a map on the part.** Where a
citation gives a theorem's f : M → ℤ a function g : X → ℤ of the page, M ⊆ X,
Lean's g serves as it is, but set.mm's function has one domain. The build
gives f the map sending x ∈ M to g(x).

A define's body has to be a thing, a number, a set or a map, since there is
otherwise nothing for the name to be equal to. One whose body is a statement,
Q(x) = x < 1 included, is a defect where it is written.

**A phrase define is written out as its meaning wherever it stands.** set.mm
never sees the phrase. The meaning's bound letters are kept apart from those
of every phrase it writes, at any depth: the L of f′ fills a slot of "has
derivative", and one variable for both would put L under that phrase's own δ.

**A recursion is set.mm's well-founded recursion**, `frecs(T, D, G)`: D is
the set of points its arguments make, T the order a call is below its head
by, and G the operation giving the rules' values. This needs nothing assumed.
The order on each index is `<`, and a product of orders is compared in
bracket order. A call outside D is the empty set on both sides, so the define
makes no claim about where its values lie. That every a(k) is a whole number
is the proof's to show, and Euclid's shows it by induction
(`src/metamath/recursion.rs`).

A symbol defined by recursion whose values are functions, f⁽ᵏ⁾, is built the
same way with the slot's function as a parameter. Its function keeps its bound
letters where any other define's are moved, so that it is one term wherever it
stands.

**Functions combined at each point** are set.mm's `∘f`, and a number beside a
function is the constant function on that function's domain, not on all of ℝ.

## What each step becomes

- **A definition is a theorem, not a replacement.** Unfolding
  `def:stdlib/divisibility/divides` cites set.mm's `divides`, which costs a
  step and can fail. A definition is read whichever of three ways the claim
  asks: right to left from lines in hand, left to right and taken apart, or
  reaching an existence claim by a witness. What the lemma states and the step
  claims decide which, not how the page phrases it.
- **set.mm writes equations the other way round.** `divides` has `( k x. d ) =
  n` where the corpus writes `n = d·k`, so each use pays a flip and a
  commutation that appear nowhere on the page. The record's `metamath-reads`
  says `turned` (`DATABASE.md`).
- **A witness is taken from the record and never searched for.** Its
  membership is the side condition of set.mm's existential introduction,
  which is why the page writes it as a `requires` line.
- **`substitute` puts one side for the other at every place it stands or at
  some**, as a reader may. The line and the claim are walked together from the
  root, and the two trees decide where.
- **A chain's transitivity lemma is chosen at each join** by the two relations
  there, since a chain may fold equalities into a `≤`.
- **`join` pairs its lines by what they claim**, not in the order they are
  listed. The page lists them as they were derived, and the conclusion has
  the theorem's order.
- **A step `contradicting` a line is read by its block.** It closes a
  `contradiction` on the two lines, and ends a case with the formula the other
  cases claim, so an impossible case needs no step reaching that formula.
- **A `suffices` line is proved after the block it follows.** The kernel proof
  is the one a step 1 proving the goal and a step 2 citing it would give.

### What the methods build

`METHODS.md` says what each method decides, and the checker's record says how
a step follows: the multipliers, the combination, the disequality rescaled.
The elaborator writes that making and looks for no other.

- **`group algebra` takes each side to a word**, a product of powers `( n (
  .g ` G ) x )` bracketed to the left, a factor at a time, by the lemmas of
  `group-words.bridge`. Two sides that are one product end at one word. Where
  the record uses a cited equation, the equation multiplied by the record's
  multipliers stands between them (`calculators/groups.rs`).
- **`ring algebra` takes each side to a sum** `( A + ( B + 0 ) )`, its terms in
  one order and each once, by the lemmas of `ring-words.bridge`. Neighbouring
  elements of the group in a term are one element, whose word `group algebra`'s
  lemmas take apart. The moves the record names are made in that word, the
  leftmost first, as the checker made them (`calculators/rings.rs`).
- **`algebra` takes one order**: atoms into ℂ, the one structural lemma the
  shape calls for, then the numerals.
- **`inequalities` adds the cited facts**, each scaled by its recorded
  multiple. The claim is first multiplied through by a positive whole number,
  so that every multiple is whole. A disequality splits into its two sides,
  each the same claim one scope wider.
- **A divisor's `≠ 0` is asked of the divisor as the page writes it**, not of
  its canonical form. The page says `k ≠ 0` and `k + 1 ≠ 0` where it divides
  by k(k + 1), and says nothing of k² + k.
- **A divisor is taken by its parts** where each part is shown not zero, and
  otherwise whole. The checker and the elaborator take it in the same order.
- **Finite sums in one step are written over one letter nothing holds**, so
  that two sums over different letters are one atom.
- **`real arithmetic` brings each term to one canonical spelling** of its
  value, so two terms of one value meet by computing and not by a search
  (`src/metamath/real/mod.rs`).

**Algebra between matrices** goes in four parts: products are multiplied out
into sums of words, 1 × 1 pieces are taken out as numbers where the record
says, the claim is taken entry by entry, and the number engine proves what is
left. The representation behind it:

- Every matrix operation is written over ℂ (`CCfld`), whatever its entries, so
  that one record for each law serves real and complex matrices.
- A matrix whose result must stay real is held real by the law over ℝ, and
  carried over (`ELABORATION.md`, "ℝ inside ℂ").
- A vector is an n × 1 matrix. set.mm's Cramer lemmas are stated of maps on the
  rows, so bridges restate them at the page's vectors.
- set.mm has no trace, so tr(A) is the sum of the diagonal.
- A power is written as a product only where its exponent is a numeral.

### What algebra costs

| | | tokens | compressed |
| --- | --- | --- | --- |
| `salg2` | `( A · 2 )² = 4A²` | 167 | 229 B |
| `oalg1` | `( 2n + 1 )² = 4n² + 4n + 1` | 558 | 519 B |
| `oalg2` | `4n² + 4n + 1 = 2( 2n² + 2n ) + 1` | 613 | 454 B |
| `salg3` | from `2A² = 4B²`, that `A² = 2B²` | 855 | 417 B |
| `salg1` | from `( A / B )² = 2`, that `A² = 2B²` | 945 | 466 B |
| `balg1` | Bezout's three equations, coefficients −1, 1, −q | 19670 | 1564 B |

These six were written out by hand (`src/metamath/proofs/comparison/`).
**The price of an `algebra` step is set by how many atoms it has to place in
ℂ, not by how hard the identity is.** `balg1` was the case that would have
shown `algebra` to need a search, its coefficients not being constants, and
the order the smaller steps follow carries it unchanged. It looks twenty times
larger because its ten atoms' memberships stand in the antecedent of every
line, which the compressed column discounts.

## Side conditions

Both halves of a `requires` line are used: its fact is proved by the reason it
gives, or the build stops there (`ELABORATION.md`, "Side conditions"). Every
such line is proved once, when its step starts, and one the step's lemma does
not use is still proved and set aside, so that every line the page writes is
checked.

A requires line is read from the lines it cites before the scope is asked,
since the scope may hold the same claim for another reason. What it takes is
the fact as that line writes it, one of its sentences, or what a membership
in it implies: k ≠ 0 of a cited `let k ∈ ℕ`. An equation or inequation turned
round, or any other rewording, does not count. The page then names the line
that writes the fact, or gives the rewording a step of its own.

### Facts the text never writes

Memberships said once, a sum's index in its range, a define's argument in its
domain and a function's type come from the record or the shared rules
(`ELABORATION.md`). A fact they do not give is a gap in the build and never a
search. Behind that are three decisions:

- **A route is handed only what the proof being built may rest on.** Offered
  the whole scope, a side condition could be answered from a line the step
  does not cite, which R1 would refuse afterwards. Which lemma was reached
  first would then decide whether a correct page was reported.
- **A step's own line comes before a table or a rule**, so that a claim comes
  from the line the page wrote and not from whichever hypothesis fits.
- **That a term is a set is read off its structure** and never asked of the
  page. In set.mm everything is a set, numbers and points included. A reader
  told `let a ∈ X`, with X a set of numbers, does not think a is one, and
  `READERS.md` makes this apparatus.

**An identity element left out** is put back by the operation's law where the
record places the drop. The law asks that its operand be a number, so this is
no part of the standard form, which compares with no facts in hand. A lemma's
hole is read as the element only where the binding already fixes it so:
bound to make it so, `zaddcl` would read x ∈ ℤ as 0 + x ∈ ℤ.

**Terms the checker took as one**, sizes n + 1 − 1 and n, are written as one
in the claim and the cited lines, and the proof is carried back by the
equations between them.

### A cited item's hypotheses, as its lemma asks them

A step citing a library item applies the set.mm lemma its record names, and
the record's `metamath-hypotheses` pairs the item's hypotheses with the
lemma's (`DATABASE.md`). An item hypothesis reaches set.mm's wording by these
changes and nothing else:

- as it stands, or as the standard form spells it;
- one conjunct of it;
- in a wider number system, x ∈ ℝ for x ∈ ℂ;
- an equation or its denial turned round, which on the page only a `restate`
  row does;
- by a lemma `rules::PHRASINGS` names for the fact's shape, n ∈ ℤ≥a from a ∈
  ℤ, n ∈ ℤ and a ≤ n. A phrasing may be phrased again only while the facts do
  not grow and none comes twice;
- read under the lemma's own letter, or at a member of the lemma's set.

A hypothesis paired with `none` is set.mm's own, and the build proves it: a
substitution tie, a naming `F = F`, a class being a set, or, by the sort rule,
a thing being in the class its `let` line's sort names, a point in ℂ.
A set.mm wording new to the build goes in `PHRASINGS` once, and every record
reads it there. An entry these do not reach is a defect in the record.

The gate cites every item from its own hypotheses, so an entry is checked
whether or not a proof uses it. A record whose lemma that stage reaches
another way, `modus-ponens` or a count over a property, is checked only where
a proof cites it.

## The order things are tried in

Where more than one proof would do, the one written is the first reached, so
the order is part of what a proof comes out as, and a second elaborator has
to follow it. Five rules decide every order:

1. **What the step names comes before what the scope holds.** First the cited
   lines in the order the justification writes them, each whole and then its
   conjuncts from left to right. Then the `requires` lines as written, then
   the scope's facts in the order they were established.
2. **As written comes before read another way**: before the standard form,
   turned round, or read through the record's seed.
3. **The nearer reading comes before the deeper one.** A lemma's conclusion is
   fitted at each level before another antecedent is peeled. Where a claim fits
   both sides of a biconditional, the side whose pattern fixes more
   constructors is taken. Its `A <_ B` fits any inequality and says nothing.
4. **The cheaper route comes before the costlier**, in a fixed sequence, and
   the first that builds is the proof.
5. **A table is walked in the order it is written.** An entry of `src/rules.rs`
   is not moved without a reason. The number systems run from the narrowest,
   so the most precise fact is the one a membership rests on. An item's
   `metamath-proof` is tried in the order the record writes it, which is the
   database's to decide.

## Nothing a file says is assumed

A line no route builds stops the build there, with a defect naming it, and
nothing is taken as stated in its place. Stating one hid more than the gap: a
requires line above the stated one rested on nothing the kernel used, and so
looked surplus to the check that asks each line to do work.

`definitions.mm` has the only `$a` statements the build makes: `ang`, the
angle constant this corpus declares, and its definition.

Some items could not be matched to one set.mm lemma, and how they were settled
is not plain from their records:

- **Completeness** needs three lemmas. set.mm's `sup3` differs from
  `axi:stdlib/calculus/completeness` by a contrapositive and trichotomy, which
  is logic and not a spelling. So the record names the witness, `with c := sup
  S`, and one lemma each gives that it is real, an upper bound, and least.
- **Continuity** is `elcncf2`, which quantifies over ℝ⁺ where the page says ε ∈
  ℝ with ε > 0. The two reach one standard form.
- **A definition whose notation builds the same formula on both sides** is
  `biid`, or has no `metamath-proof`. There is nothing in the library to cite,
  so the unfolding is the cited line itself, or a conjunct of it: "A, B, C form
  a triangle" is four claims conjoined.

### Steps taken as stated

`GOALS.md` decision 17: what the elaborator cannot build is a defect, and
the build stops there ("Nothing a file says is assumed", above), so it
writes no statement for this list. The list guards the files themselves:
the gate's "taken as stated" stage (`src/tools/assumed.rs`) reads every elaborated proof
under `corpus/elaboration/proofs/`
and every library test under `corpus/elaboration/tests/`, and is red for any
statement one takes as stated that this list does not name, and for any this
list names that no file states any longer. A record is one entry:

    - `corpus/elaboration/proofs/<collection>/<theorem>/<file>.mm` `<label>`: why it is not built,
      and what would build it.

A theorem's label is its full name with a dot for each slash,
`proofs.wiedijk.sqrt2-irrational.even-square`, and no set.mm label begins `proofs.`
or `tests.`.

Definitions are not steps, and the constants and definitions
`corpus/elaboration/stdlib/definitions.mm` declares are decision 12's, not this
list's.

None: every step of every proof and every library test is built.

## Provenance

What a step, a block and a requires line may rest on is the checker's record,
and the rules R1 to R3 are in `ELABORATION.md`. Here every proof carries its
**origin**, the page items it rests on, and is checked and then sealed as the
item it proves. Four things about it are easy to get wrong:

- **A proof is not text.** It refuses to be formatted as a string, so that code
  handling one cannot quietly drop what it rests on.
- **Standing under the scope uses it.** A lemma whose antecedent *is* the
  scope looks no hypothesis up, so its proof rests on everything the scope
  says. A variable antecedent bound to the scope uses nothing.
- **A requires line never rests on one below it.** What the lines below made
  is kept from it.
- **R1 and R2 are enforced twice.** Routes are offered only what the step may
  use, and the proof is checked again where it is sealed. The second catches a
  route that reads the scope without asking. `tests/planted_elaborate.rs`
  plants cases with the search offered the whole scope, since otherwise only
  the first would be tested.

## The proofs it writes

**They are compressed, and never exist in normal format.** In deduction form
every line repeats the whole scope, so in normal format size grows with steps
times scope depth. A proof is built as shared steps, and what it costs follows
its distinct parts: when measured, the intermediate value theorem was 63
million labels written out and 3,030 distinct subproofs.

**Two elaborators need not agree byte for byte.** A person factors a proof
into lemmas and the program inlines, since it writes one `$p` for each theorem
and has no notion of a lemma worth extracting. Verifiability is what an
elaborator can be held to (`GOALS.md`, on byte-identity).

**It does not search.** When last measured, over the 23 theorems of 2026-09-25,
the proofs were almost all translation: under 2% of their logical steps
applied a lemma the page names, and 75% were working in deduction form.

## What the tools check

`cargo test` asks whether the tool is right, and `parley gate` whether the
corpus is (`DATABASE.md` lists its stages). What each is evidence of:

- **The verifier is the only stage that is evidence the elaborator is right**
  rather than consistent. The others read the corpus against itself or against
  a list of names, and a proof that assumes nothing and proves the wrong thing
  passes them all. That has happened: an `arithmetic` step emitted `1 = 1` for
  a claim about `( 1 x. ( 1 + 1 ) ) / 2`, and the assumption count reported a
  win.
- **It is not this project's code.** `metamath-rs` is the Metamath project's
  own. The files are verified joined, where each sees the others' labels, so
  that each reaches what it uses through its own inclusions is asked first.
- **The elaborator checks each line as a verifier would**, `$d` conditions
  included, since the verifier names only the theorem and this names the line.
  A step resting on a theorem cited from another file is not checked there.
- **`tests/mutation.rs` is run on its own**, not before every commit. It edits
  proofs to make them wrong and asks that nothing the checker and the
  elaborator accept be refused by the verifier.

set.mm belongs to metamath and is not committed. Say where it is with
`SET_MM`, or leave a copy or a link at the root of the working tree. A stage
that needs it and does not find it is red, since a stage that skipped would be
saying green about a thing it had not looked at.

### What they do not check

**That an element is a set.** The elaborator proves it from structure and never
asks the page for it ("Facts the text never writes", above). The checker's
reading of sorts reports a page that claims an element of a set of numbers is
a set.

**Library items no proof restates.** The last stage restates each library
item with a metamath-proof as a theorem of its own, and thirty-two it cannot, because a
letter in each stands for something a proof cannot introduce. Each is cited
by a proof or tested, at a formula of that proof's own, so what it says is
used and verified there; only the restatement is missing.

- A statement: `stdlib/reasoning/excluded-middle` (P or not P),
  `stdlib/reasoning/double-negation`,
  `stdlib/reasoning/disjunctive-syllogism`,
  `stdlib/reasoning/disjunctive-syllogism-left`, `stdlib/reasoning/or-left`,
  `stdlib/reasoning/or-right`, `stdlib/reasoning/or-swap`,
  `stdlib/reasoning/modus-ponens`,
  `stdlib/reasoning/not-either`, `stdlib/reasoning/iff-both-true`, `stdlib/reasoning/iff-both-false`,
  `stdlib/reasoning/iff-from-left`, `stdlib/reasoning/iff-from-right` and
  `stdlib/reasoning/iff-not-from-right`. A proof introduces things and never
  a statement, and has no `let` for one.
- A property: `stdlib/reasoning/the-one`, `stdlib/sets/set-builder`, `stdlib/sets/part-builder`,
  `stdlib/sets/part-builder-empty`, `stdlib/sets/set-builder-subset`,
  `stdlib/sets/set-builder-split`, `stdlib/sets/set-builder-split-disjoint`,
  `stdlib/sets/set-builder-empty`, `stdlib/sets/separation`,
  `stdlib/counting/count-nat0`,
  `stdlib/counting/count-empty-range`, `stdlib/counting/count-step-holds`,
  `stdlib/counting/count-step-fails`, `stdlib/counting/count-same`,
  `stdlib/counting/count-either`, `stdlib/counting/count-shift`,
  `stdlib/counting/count-first-fails` and
  `stdlib/counting/count-last-fails`. A library item may write `let P be
  a property of the elements of X`, and the elaborator cites these at a
  concrete property, as Cantor's proof and the Königsberg walk do. It cannot state a theorem over
  one: set.mm writes a property as a statement variable with its letter
  free, and each application elsewhere as a second one tied to it by an
  implicit-substitution hypothesis (`elrab.1`, `( x = A -> ( ph <-> ps ) )`),
  which a theorem of the corpus would carry as a `$e` the page never writes.
  So `SYNTAX.md` keeps the form to library items.

The stage lists what it skips against this paragraph, and an item skipped
for either reason that is not named here is a defect.

## Geometry

The readable layer writes `∠CAB = ∠CBA`, an equation between numbers, and no
Metamath library has a number to put there: set.mm's Euclidean geometry is
Tarski's axioms, whose angle congruence `cgrA` is a relation with nothing on
either side of an `=`, and its one numeric angle is in analysis, over ℂ, and
signed.

`GEOMETRY.md` weighs the seven candidates and takes the complex plane with the
angle read unsigned. What that costs is non-degeneracy: set.mm's angle lemmas
want points pairwise distinct, so `def:stdlib/geometry/triangle` elaborates to
a conjunction taken apart at nearly every step. Synthetic geometry says "A, B,
C form a triangle" once and is done.

## What the expansion language has to have

`GOALS.md` asks for an expansion language a second elaborator could be written
from. What the corpus has shown it needs:

1. Scopes, not just steps, and blocks that decide what a step inside them
   expands to.
2. A congruence directed by the path from the root to the occurrence.
3. A fold for chains, whose relation may change partway.
4. Witness introduction, with the witness's membership as its side condition.
5. A normal form for `algebra`, in a fixed order with no search.
6. A definition that is a theorem, read whichever of three ways the claim asks.
7. One statement form for every theorem, its hypotheses in an antecedent.
8. An orientation policy, since set.mm writes its equations the opposite way.
9. A fixed shape for a list of conjuncts: three may be one `w3a` or two nested
   `/\`, and nothing in the readable layer decides.
10. The claim read as a function of a variable, for `induction`.
11. A step hoisted out of its scope.
12. A name that is not the letter it is spelt with, and a name with an
    equation.
13. Carrying one fact between two formulas. A *rearrangement* permutes the same
    operators, and a notation record names it with `commutes`. A *named
    equivalence* is two constructs set.mm proves equal, and something has to
    point at the theorem. A *rebuilt quantifier* is neither and needs a proof.
    A *rescaled denial*, `1 − a ≠ 0` for `a ≠ 1`, is the normaliser's.
