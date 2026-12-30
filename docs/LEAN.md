# The Lean backend

Lean is a programming language and interactive theorem prover built on
dependent type theory. A proof is a term whose type is the statement it
proves, and a small kernel checks it. Most proofs are written with tactics,
programs that build the term step by step (`linarith`, `simp`, `ring`).
Unlike Metamath, Lean's kernel knows types, so ℕ, ℤ, ℚ and ℝ are different
types, joined by casts.

Mathlib is the community's library of mathematics for Lean, and the
largest in it, from algebra and number theory to analysis, measure theory
and geometry. The Lean backend states the corpus's theorems over Mathlib's
definitions and cites its lemmas.

More: the Lean home page, https://lean-lang.org/; *Theorem Proving in Lean
4*, https://lean-lang.org/theorem_proving_in_lean4/; the Mathlib community,
https://leanprover-community.github.io/; Mathlib's documentation,
https://leanprover-community.github.io/mathlib4_docs/, and its source,
https://github.com/leanprover-community/mathlib4.

This document gives an overview of the backend, and then what its source
does not say plainly: how the page's mathematics is represented in Lean and
why, what Lean and Mathlib do that the writer has to work around, and what
the checks leave unchecked. How each piece is done is in `src/lean/`, whose
module comments describe it. What both backends share is in
`ELABORATION.md`, and what the checker records is in `CHECKER.md`.

## Overview

`parley build lean [<name>]` writes the corpus as Lean files over Mathlib,
beside the Metamath files `parley build metamath` writes. Both start from
the checker's record of the page (`GOALS.md` decision 19), and neither reads
what the other wrote. Two backends proving one page against two libraries
check each other (`GOALS.md`, "Comparison with Lean 4").

A theorem goes through three stages:

1. **Record to tree.** The writer takes each sentence as the checker read
   it, and writes it as a Lean term in a document model (`src/lean/doc/`),
   where every term carries its type and every constant where it comes from.
   A file's imports, the form a count takes and whether two statements agree
   are all read from the tree.
2. **Steps to tactics.** Each step is a `have` whose type is its claim,
   proved by what its method is in Lean (`src/lean/theorem/`).
3. **Tree to text.** One printer makes all the text.

| where | what |
|---|---|
| `lean/Parley/<path>.lean` | each theorem, one file each |
| `lean/Parley/Items/<module>.lean` | the library items, one Lean theorem for each sentence an item concludes |
| `lean/Parley/Tests/CastTable.lean` | the writer's cast table, as examples Lean checks |
| `corpus/lean-bridges/` | written by hand, never by the build: what Mathlib does not state |
| `lean/` | the Lake project, which pins Lean and Mathlib |

Mathlib is not committed: `lake exe cache get` in `lean/` downloads it. The
build needs no Lean installed, except to ask which module a name new to
`lean/mathlib-modules.jsonl` comes from. The gate does.

Four rules hold everywhere:

- **Nothing is searched for.** A generated proof names the tactic that
  closes each step and tries no ways in turn. A step the writer could close
  several ways, with no fact to choose one by, is declined.
- **What a decline means.** Every theorem of the corpus is in the Lean
  build. One the writer declines is a gap: the build lists it with the
  reason and exits 1, and the gate is red.
- **Each term has one Lean form** in a theorem, on every line of it.
- **A fact about a term comes from the page or the record**, never from an
  inference of the writer's (`GOALS.md` decision 20). What stays the
  writer's is what only Lean asks: an untyped letter's type, where casts
  stand, and how a fact is written.

No theorem is given more than Lean's default budget of 200,000 heartbeats.

## Bridges

A bridge states its item exactly as the build writes it, with the item's
letters and hypotheses in the same order, so that a record can name it in
full: `lean-proof lean-bridges/counting/pascal`. A module is imported only
by the files that name something in it, since a change to a module rebuilds
every file that imports it.

## Templates in the records

A notation's `lean-builds` field has one entry for each of its patterns, set
apart by ` ; `: what each hole takes, what it yields, and the Lean text.

```
lean-builds α, α → α: _1 + _2 ; α, α → α: _1 - _2
lean-builds α, α → α: _1 * _2 ; α≥ℚ, α≥ℚ → α≥ℚ: _1 / _2
lean-builds ℤ, ℤ → Prop: _1 ∣ _2
```

`α` is the formula's type and `α≥ℚ` that type raised to ℚ at least. An entry
`-` is a pattern the parser folds into another. An entry may give a form for
each type its holes take, set apart by ` | `. The writer takes the form whose
holes are of the terms' own types, and failing that the first whose holes
hold them:

```
lean-builds ℤ, ℤ → ℤ: _1 % _2 | ℝ, ℝ → ℝ: LeanBridges.Divisibility.mod _1 _2
lean-builds α → α: abs _1 | ℂ → ℝ: ‖_1‖
```

A library function's definition has a `lean-builds` of the same form. An
item's `lean-proof` has one Lean proof for each sentence it concludes, or `on
the page` where a proof in `corpus/stdlib/` is to be written in Lean.

## Number types

On the page every number is a number. In Lean each has a type, and three
traps follow: subtraction in ℕ stops at 0, division in ℤ rounds down, and
Lean's ℕ starts at 0 where the page's starts at 1. So no formula is
computed in ℕ, and no quotient in ℤ.

- **A letter of ℕ or ℕ₀ is an integer with its fact.** `let n ∈ ℕ` is
  `(n : ℤ) (hH1 : 0 < n)`, as Metamath has n ∈ ℕ as a fact about a number. A
  letter in a range is an integer with its place in a `Finset.Icc`. Any other
  letter has its own type.
- **A formula is computed in the least of ℤ, ℚ, ℝ and ℂ** that holds every
  letter and operation in it. The two sides of a relation share one type, and
  a narrower letter is cast up.
- **A term too wide for a notation is not cast down.** `divides` and
  congruence are about ℤ. Where a line has said the term is an integer, `(N −
  1)/2 ∈ ℤ`, the integer that line gives is used. Otherwise the step
  declines.
- **`t ∈ ℤ` for a rational t is `∃ m : ℤ, (m : ℚ) = t`.** A membership the
  letter's type already gives says nothing and is left out.
- **The index of a sum and its ends are in ℤ**, so that a range means what
  the page says: 0 to n − 1 at n = 0 is empty.
- **`mod` is two operations.** set.mm's is of real numbers, a − b·⌊a/b⌋, and
  Mathlib's `%` is of integers. The bridges define the first, with a lemma
  that the two agree for a divisor that is not negative.
- **A real power or root of a base not shown at least 0 is complex**, the
  principal value, as set.mm's is. An order is a statement about real
  numbers, so a hypothesis that orders √A bounds A at 0 or above: Lean proves
  the complex root real exactly where A ≥ 0.

**Powers.** An exponent shown at least 0 by the statement, or by a line of
the outermost proof, gives the natural power, `2 ^ n.toNat`. Any other
integer exponent gives Lean's integer power, taken in ℚ at least. A line
inside a block does not choose the form, since one case of a proof may say m
∈ ℕ₀ where another says −m ∈ ℕ₀, and a term has one form on every line. A
step may still write a power one way while the item it cites writes it the
other, and it then converts, with the exponent's bound taken from the record.

**Items over any ring.** An item about ℂ or ℝ whose sentence uses only
arithmetic, order and connectives is stated over any commutative ring `K`: a
field where it divides, ordered where it orders. A citation applies it in
the citing claim's own type, with no cast (`ELABORATION.md`, "ℝ inside ℂ").

**A function's values** are in the type its rule computes in. A line saying
they lie in a narrower system, `for all x ∈ ℚ, g(x) ∈ ℕ` of a rule in ℚ,
replaces g from there to the end of its block by a function into ℤ, chosen
from the line's witnesses, under the same name.

## Sets and functions

A theorem's sets hold one type of things, `α`, as set.mm's sets all hold
sets. A set of numbers is a set of the type that holds them, so ℚ among the
reals is `{x : ℝ | ∃ m : ℚ, (m : ℝ) = x}`. Two sets have one type where
something the page says makes them one, `C ⊆ A`, and two types where nothing
does. So schroeder-bernstein is stated over `{α β : Type*}`, and a citation
may give it integers and take rationals.

**Each type variable is `[Nonempty α]`.** It stands for set.mm's universe of
sets, which holds ∅. Without it a function from A to B need not exist, and
g⁻¹ would have no value where g reaches nothing.

**A Lean function is total and a page's function is not.** Four choices
follow:

- `let f : A → B` is `f : α → β` with `Set.MapsTo f A B` beside it. The
  writer keeps f's domain, and an image or preimage is taken within it, `f ''
  (A ∩ Y)` and `A ∩ f ⁻¹' Z`, as set.mm takes them.
- f = g is `SameFunction f g A B`: the domains are equal and f and g agree
  there. Only where both domains are whole types is it plain `f = g`.
- `the functions from X to Y` is the set of functions that take X into Y and
  have one value everywhere off X. Each member is then one function of the
  page's, and the set has as many members as the page's. A page's function
  put where a member is wanted is `heldTo f X`. The equation `j s = heldTo σ
  X` gives j(s)(x) = σ(x) for x in X (`SameFunction.of_eq_heldTo`).
- The page's ℕ, standing as a set, is `{n : ℤ | 0 < n}`, so that a map from
  it into ℤ has one type in and out.

**Substituting equal functions.** `SameFunction f g A B` says nothing off A,
so `Eq.subst` cannot put g for f. Each phrase define that states something
of a function has a lemma beside its item saying it holds of f just where it
holds of g (`src/lean/congruence.rs`). Where f is applied outside every
phrase, the record says what puts the point in the domain. The step declines
where nothing does, where the point is a term holding a bound letter, `f(x +
1)`, where the letter runs over only a part of the domain or is a sum's
index, and where f is inside its own argument, `f(f(c))`.

**`X exists`** says X is one of ZF's sets, which in Lean is not true of every
collection a type can hold. `corpus/lean-bridges/ZF.lean` says which things
are sets by coding each as a Mathlib `ZFSet`. A statement that says a
collection exists takes that class, and each letter a hypothesis that it is
a set, as set.mm's reading of a `let` gives `X ∈ V`. Sets of reals and of
complex numbers have no code yet, so the writer declines a page that says one
exists.

**Values outside the page's domain are never read.** Mathlib gives `sSup` a
value on every set. Every statement that uses `sup S` says that S is
non-empty and bounded above, so that value does not matter. `⋂(x ∈ D) E` over
an empty D is all of the type, as set.mm's is.

### Counts: `ncard` and `encard`

Lean has two counts of a set. On an infinite set `ncard` is 0 and `encard`
is ∞, so `Y.ncard = 0` would hold of every infinite set. |A| is therefore
`A.ncard`, in ℕ, only where the lines in scope show A finite, and otherwise
`A.encard`, in ℕ∞, as set.mm's ♯ counts an infinite set as ∞. A set has one
count form in each theorem.

A line giving a count can itself show the set finite, and what the number
may be decides how that line is written:

- A number shown to be at least 1, |Y| = k + 1 of a k ∈ ℕ₀, makes Y finite
  in the line itself, which is written in ℕ. No infinite set satisfies
  `(Y.ncard : ℤ) = k + 1`, since its `ncard` is 0.
- A number that may be 0, |Y| = m, makes Y finite only for the lines after
  it. The line itself is written in ℕ∞.

An item states each count by what its own lines give. An item that does not
say X is finite asks `0 < X.encard` of a proof that holds `0 < X.ncard`, and
the citation converts it. A relation that computes with the count of a set
not shown finite is not written.

## Matrices

**A matrix is a Mathlib `Matrix` indexed by the page's own numbers,
`Finset.Icc 1 n` and `Finset.Icc 1 m`.** Two other representations were
rejected:

- `Fin n` would shift every row number by one. Mathlib's theorems over any
  finite index set apply as they stand. Only the cofactor formula, proved in
  Mathlib for `Fin`, needs a bridge.
- A function on all integers, as a list of numbers is, would make two
  matrices that agree on 1, …, n differ, and matrices are compared, as
  Cayley–Hamilton's `… = O` compares them.

An entry is the bridges' `entry A i j`, which is 0 out of range, so that it
is a number wherever it is written. A vector is an n × 1 matrix, so
everything said of matrices holds of vectors, and a 1 × 1 product xᵀ·y is
its entry at 1, 1.

**A real matrix among complex ones is raised entry by entry**, by the
bridges' `complexOf`. It is registered as a cast, so `exact_mod_cast` reads a
result back in ℝ. An item over matrices over ℂ is stated over any field K, so
most citations need no raising. A law whose Lean proof is a Parley proof over
ℂ stays over ℂ.

**Sizes are part of a matrix's type.** `Finset.Icc 1 (2 * n)` and
`Finset.Icc 1 (n + n)` are two types. Where two spellings of one size meet,
each side is moved by the bridges' `resized` to the spelling of fewer parts.
Which side a spelling stands on does not choose it, so that `B = M` and `M =
B` are one equation turned.

**An `algebra` step between matrices is one `linear_combination`**, with the
multipliers the checker recorded. A matrix multiplier is a `congrArg`, since
`linear_combination` does not multiply an equation by a matrix.
`noncomm_ring` is not used: it needs a ring, and an n × m matrix is in none. A
bridge tactic multiplies products out, and `module` or `ring1` closes what is
left. It cannot see that a 1 × 1 product equals its transpose, or that a
divisor is not zero, so both are handed to it as facts from the record.

## Graphs

A multigraph is a function `G : β → Sym2 α` sending each edge to its two
ends, as set.mm's iEdg is, with a class saying that the ends are among V and
that no edge is a loop. Mathlib's graph types are not used. Every notion
beyond "joins" and "is incident with" is written out as its definition says,
so the definitions are true by `Iff.rfl`.

## Groups

`let G be a group …` is a type with Mathlib's `Group`, its elements the whole
type and its powers `zpow`. `assume H is a subgroup of G` makes H a
`Subgroup G`; any other set shown to be a subgroup is a `Set G` with
`IsSubgroup`, and an item that takes a `Subgroup G` is given
`IsSubgroup.subgroup` of that fact.

"For all groups K" is `∀ K : Type u, ∀ _ : Group K, …`, and "there is a group
P" is `∃ P : Type u, ∃ _ : Group P, …`. A declaration that writes either puts
all its groups in that one universe, `foo.{u} {G : Type u} [Group G]`, since
G : Type* could not be given for K. A type variable is no larger than a type
of that universe, `{α : Type*} [Small.{u} α]`, so that an item about any set X
is cited for ℤ, which is in `Type`, beside a group in `Type u`. Where the proof writes
one and the statement has no group or type variable, Lean allows no u, and
the proof's groups are in `Type`. A citation of an item that writes either
names the universe, `item.{u}`: no argument would tell Lean which.

"H is a subgroup of G" is the type of a letter a line introduces so, `H :
Subgroup G`. Of any other set, as "for all H ⊆ G, if H is a subgroup of G"
binds one, it is the bridges' `IsSubgroup H`.

𝔽₂[G] is Mathlib's `MonoidAlgebra (ZMod 2) G`. An element g of G standing in
it is the bridges' `GroupRings.element g`, and "the coefficient of g in u" is
`GroupRings.coefficient g u`, an integer.

## Geometry

A point is a complex number, as in the Metamath kernel (`GEOMETRY.md`), and
|AB| and ∠PQR are Mathlib's `dist` and `EuclideanGeometry.angle`. Same side,
opposite sides, parallel and perpendicular are formulas in the real or
imaginary part of a quotient of differences. `line AA` is every point, since
`line AB` is the points collinear with A and B, but the page writes a line
only where A ≠ B is said.

Notations that stand in no order, |AB| and |BA| or a triangle named from any
corner, are one term on the page and two in Lean. The checker records each
place it met them in the other order, and Lean turns each by an exact
instance of the notation's swap lemma, never by a list for `simp` to search.

## Analysis

- lim and a series are written out as their defines say, with ε and N, and
  not as Mathlib's `Tendsto`.
- Floor takes ℝ, as set.mm's does, so a term the theorem takes the floor of
  is real wherever it is written.
- A sum over a set given by a condition is `∑ᶠ`, which Mathlib's cast tactics
  do not enter. Two bridges in `Sums.lean` take one from ℚ or ℤ to ℝ, and
  `norm_cast` uses them.
- The page's nth root is the bridges' `root n x`, set.mm's real root: x^(1/n)
  for x ≥ 0, and −(−x)^(1/n) below 0.

## Defines and recursions

- A define in a proof is a `set!`, which gives the name and its equation and
  changes nothing above it. Mathlib's usual `set` also puts the name for the
  value in every line above, so that after `let r = 1 + x` the equation of an
  earlier `m = x·(1 + x)` would say `m = x * r`, and a step that cites m alone
  would meet an r the page does not give it.
- A define the header gives is written out in the statement, where its name
  does not stand yet. Once `set!` has named it, the goal and each header line
  the page writes with the name are restated so, `change p * u = v at hH4`.
  One the statement writes in another type, `(2 * (N : ℚ) + 1)` of an integer
  M = 2N + 1, stays as it is, and the steps move the cast.
- A function the header gives is a letter with its definition as a
  hypothesis, so that a citation can give its own function and prove the
  equation by `rfl`. Where the citing header lets that function too, it is
  given by its name, with that header's hypothesis.
- A define whose value is a number system, `let W = ℤ`, is written out
  wherever it stands, since Lean holds ℤ as a type and not as a set.
- **A phrase define is written out as its meaning wherever it stands**, so
  its item is proved by `Iff.rfl` or `rfl`. Lean never sees the phrase.
- **A recursion a proof lets comes from one bridge**, `recursion_exists`,
  which gives a function over any well-founded order, and not from Lean's own
  recursive definitions.
- A symbol defined by recursion whose values are functions, f⁽ᵏ⁾, is one
  generated function giving at each index a pair, the function and its
  domain. A rule may speak of the domain of the symbol below it, so the two
  have to be given by one recursion.

## How a line proves a statement

How a cited line meets what it proves is the checker's record: as written,
turned round, or with identity elements dropped. Each meeting gives one
tactic. What the record cannot say is where Lean's casts stand, and the
writer closes that difference itself.

**A citation.** The item's sentence is stated at the citation's values as the
step would write it, proved from the item, and closes the claim as the
checker met the two. The item is stated once over any ring or set, so its
Lean statement may spell a fact otherwise than the step does: `∀ x ∈
Set.univ`, a numeral cast up, an integer said as `∃ m`. What Lean knows of
the two spellings carries one to the other (`src/lean/spelling.rs`).

**A substitution.** The record says at which places the equation is put in.
The writer makes a motive with one letter at those places, and uses `Eq.subst`
along it for a line, or `congrArg` of it for a side of the claim. The motive's
letter has to have the type its places are written in, and an equation in a
narrower type is first stated in the wider. The motive's letter is also told
what the lines say of both terms it stands for, so that `√t` is Lean's real
root where both are at least 0.

**Casts.** Where two statements are alike but for casts, the closer is chosen
from a table saying, for each operation and pair of number types, whether
`push_cast` and `norm_cast` move a cast through it (`src/lean/casts.rs`).
A Mathlib upgrade can change this, so the build writes the table out as
examples and `lake build` proves every entry.

## What each method becomes

Most methods are the tactic or lemma a reader would expect. These are the
choices that are not plain from the generated proof:

- **`algebra`** is `ring1`, or `linear_combination` with the checker's
  multipliers. `ring_nf` is used only where two terms read as one differ
  inside a function's argument or an exponent, which `ring1` holds as atoms.
- **`group algebra`** is the bridges' `group_words`, which flattens a product
  and merges its powers. Mathlib's `group` leaves b·a·a and (a·b)² as they
  are. Where the record uses a cited
  equation, it is `multiplied_equation` between the record's two multipliers.
- **`ring algebra`** is the bridges' `ring_words`. Each line the record says
  moves an element is first a fact `m1` of every power of the two elements
  (`commuting`, `inverting`, `leaving`), which the tactic rewrites by. The
  sums are compared by `match_scalars` over `ZMod 2`. An equation used once is
  `used_once` between the record's multipliers.
- **`inequalities`** is `linarith only` over the facts the record's
  combination uses. A disequality is split first, since `linarith` does not
  use one.
- **`real arithmetic`** proves each special value by its own law, from the
  value the checker's decider worked out, and leaves the main goal to
  `linear_combination` or `linarith`.
- **`arithmetic`** on a sum or product over a range of numerals is `decide`.
  A binomial coefficient of numerals declines.
- **`induction`** over ℕ or ℕ₀ is the bridges' `le_induction`, an induction
  on an integer from 1 or from 0, since a letter of ℕ is an integer here.
- **A `suffices` line** is not Lean's `suffices`. The step that justifies it
  is written after the block that proves the goal, as any step is.
- **A step said of every member** opens one binder and proves the body. Its
  requires lines are stated under that binder and are not kept, since a later
  step's letter is another letter.

## What Lean's tactics do that the writer works around

- **`simp only` that makes no progress is an error.** An identity law with
  nothing left to drop is therefore left out of the list.
- **`norm_cast` does not take an order of numerals from ℚ to ℝ**, and goes
  through ℕ at a power of a numeral. Such a fact is taken up by ℚ's own cast
  lemmas, `Rat.cast_le` and its like.
- **Lifting two statements where neither is in the narrower type** reads a
  division of casts one way on one side and another on the other. So each is
  normalised by `push_cast` instead.
- **`qify` and `rify` rewrite under a set-builder's binder.** A calculation
  that counts a set built by a condition is met with its claim by
  `exact_mod_cast`, so that the condition stays as written.
- **`simp` looks inside an `if` before it applies a lemma to it.** It would
  close a condition such as `m + 1 = m + 1` to `True`, and the lemma for the
  case would no longer match, so that lemma is given as `↓ite_eq_left`.
- **`simp` rewrites what it has just put in.** Where the equation of two
  domains puts in a set that contains the one it replaces, the rule is used
  backwards, or it would not end.
- **`field` writes factors in the order it first meets them.** The facts that
  divisors are not zero are written in that order, not the page's.
- **A numeral exponent needs a statement to default to ℕ in.** So a
  substitution's result is stated by a `have` before it closes the claim.
- **∅ has no type of its own.** It is told the type of its members where
  nothing beside it gives one.

## What a step rests on

A step's Lean proof rests only on what the checker lets the step rest on
(`ELABORATION.md`, "Provenance"). Lean itself does not hold this, since
tactics see every line above them. So once a proof is written, the writer
lists the lines in scope that the proof names, and each must be one the
record allows. A proof naming any other is a defect, and the theorem is not
built: *step 3's Lean proof rests on 1, which it does not name.*

The check reads names, and so has three limits. A hypothesis a tactic only
works at, `hyp` of `rw [e] at hyp`, counts only once a term names it. A tactic
that reads the whole context, `positivity` or `omega`, is not looked into.
Nor are a block's closing lines.

## The gate

The gate has two Lean stages.

- **As built.** Every Lean file is built afresh in memory and compared with
  the file in the tree. `parley gate built` leaves this out.
- **Accepted.** `lake build` runs in `lean/`, and each error is said against
  the theorem, the step and the line of the proof file. Lean accepting a file
  does not show that its statement says what the page says, so each statement
  is then read back through lean4export. It may do no subtraction in ℕ and no
  division in ℤ, and may rest on no axiom beyond Lean's own (`propext`,
  `Classical.choice`, `Quot.sound`), so a `sorry` is red. Without Mathlib
  downloaded the stage is red and says how to get it.

## Evaluating without the gate

`parley evaluate lean [<name> …]` asks Lean whether it accepts the files, or
the named theorems' and those they import, and writes no proof file. It joins
them into one text, because Lean loads Mathlib each time it starts. The
joined files share their imports, so a file that does not import what it uses
is accepted here, and only `lake build` catches it. The command does not read
statements back or ask which axioms a proof rests on, as the gate does.
