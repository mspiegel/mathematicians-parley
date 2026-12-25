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

`parley build lean` writes the corpus as Lean files over Mathlib, beside the
Metamath files `parley build metamath` writes. Both start from the checker's
record of the page (`GOALS.md` decision 19), and neither reads what the other
wrote. Two backends proving one page against two libraries check each other
(`GOALS.md`, "Comparison with Lean 4").

The writer follows the Metamath backend's strategy wherever Lean allows it
(`GOALS.md` decision 20). Each term has one Lean form. What the writer needs
to know about a term, that it is an integer or at least 0, it takes from the
page's lines and from the checker's record, never from a reading of its own.
Which line a step names puts a part in a number system, the letter a cited
"for all" is read at, what the lines in scope, a claim's other sentences,
the requires lines above and a step's own lines bound below and make
finite, and the page with outside defines written out are the record's
(`docs/CHECKER.md`). The writer keeps the choices that are Lean's own: the
Lean type of an item's untyped letter, and how a fact is written, a range
line's integer `∃ m : ℤ, ↑m = k ∧ m ∈ …` among them. What one formula's
earlier parts and its binders' sets bound, and what its parts make finite,
are the record's too (`part_bounds`, `joined_finite`). The writer writes the
trees the checker read (a cited item's part at the values, an instance, the
statement with its defines written out) and looks each fact up there. A
lookup the record holds nothing for declines the theorem (`docs/CHECKER.md`,
`bounds`).
Where Lean's types force a difference, this document says so where it
describes it: a rational's membership in ℤ as a witness, `∃ m : ℤ, (m : ℚ) =
t`, or a real power of a base not shown at least 0 as the complex principal
value.

```
parley build lean [<name>]
```

writes every file and says which changed. Mathlib itself is not committed:
`lean/` holds the Lake project, pinned by `lakefile.toml`, `lean-toolchain`
and `lake-manifest.json`, and `lake exe cache get` in `lean/` downloads
Mathlib into `lean/.lake/`, which git ignores. The build needs no Lean
installed; the gate does.

## What the build writes

- `lean/Parley/Items/<module>.lean`: each library item whose `lean-proof` is
  Mathlib's proof or a bridge, one Lean theorem for each sentence it concludes. The statement is printed
  from the record as the checker read it, and the proof is the `lean-proof` field's
  entry for that sentence. `def:divides` is
  `theorem def_divides (d n : ℤ) : d ∣ n ↔ ∃ k : ℤ, n = d * k := Iff.rfl`.
- `lean/Parley/<path>.lean`: each theorem the build covers, one file each,
  importing the items and theorems it cites.
- A lemma is declared with Mathlib's `lemma`, and its file imports
  `Mathlib.Tactic.Lemma`.
- `lean/Parley.lean`, which imports them all.

The Lean bridges are written by hand in `corpus/lean-bridges/`, a Lake
library of their own, and the build never touches them. The bridges
define no tactic: a generated proof calls Lean's and Mathlib's own, and
cites the bridges' definitions and one-fact lemmas (`PowerTactics`,
`Logarithms`, `Sums`, …). Each module is imported only by the files that
name one of its lemmas or definitions, since a change to a module rebuilds
every file that imports it. `Counting.lean` and `Sums.lean` hold the bridges. A bridge states its item
exactly as the build writes it, with the item's letters and hypotheses in
the same order, so a record names it in full, `lean-proof
lean-bridges/counting/pascal`, and the build writes
`LeanBridges.Counting.pascal n k`. A generated file the build no longer
makes is removed.

## How a file is made

Every term the writer builds is a tree (`doc::Term`) with no text in it. A
binder is a node that holds its letter, the letter's type, what it runs over
and its body: sums and products, `⋃`, set-builders, `∀ x ∈ S`,
`fun` and `if h :`. So are `⟨…⟩`, `{a, b}`, `show`, `''`, `⁻¹'`, `𝒫` and
`⁻¹`. Only the printer makes text. Substituting, renaming and comparing all go
through the nodes, so a letter a binder binds is never touched by a value put
in from outside.

The writer builds each file as a tree, not as text (`src/lean/doc/`). Every
term carries its Lean type, and every constant and tactic carries its source:
Mathlib, a bridge module or an item module. The printer is the one place text
is made. A file's imports are read from the tree: the bridge and item modules
it names, and for each constant, term and tactic it uses, the Mathlib modules
Lean gives. Lean is asked once per name, by `lean/scripts/ModulesOf.lean`. The
answers are kept in `lean/mathlib-modules.jsonl`, whose first line names the
Mathlib revision and the hash of the script they came from, and the build asks
again for any name that is missing or out of date. A letter's type is asked
with the letter named `x`, whatever the page names it, so renaming a letter
asks nothing new.

Where a citation's item, with its letters given, meets the line it proves, the
two trees are compared (`doc::forms`). Casts are first pushed down, as
`push_cast` pushes them, and a relation in a narrower type is cast up to the
other's, each part of an "and", "or", ↔ or → beside its own. A row of a
calculation is compared as the calculation states it. What is left is a form
the writer chose: a count in ℕ beside one in
ℕ∞, a `toNat` on one side, or a cast to another type. A count is converted as
described under "Sets and functions", and a power as described under "Number
types". Any other difference is closed only where a fact says how, the cast
table's or the checker's meeting (the closer, under "Casts" below); where
none does, the step declines, and the theorem is a failure of the build
(`Made::failures`). An item that Lean writes exactly as it writes the line
closes the step by `exact` alone.

How a line proves a statement elsewhere comes from the record. A block's last
step meets what it owes, a supposition what it denies, a contradicting step
its line, and an instance its claim, in the way the checker found them alike.
Each meeting gives one tactic: the line itself, its `.symm` or `Ne.symm`, or
`simpa only [add_zero, …] using` it; or, where the line writes a range as
`Finset.Icc` and the statement as `Set.Icc`, `simpa only [Finset.mem_Icc,
Set.mem_Icc] using` it. The writer decides only what comes from
its own choice of casts and `toNat`. Two statements apart only there close by
`exact_mod_cast`, or by `simpa using` where neither type is narrower.

A cited fact is found where the checker placed it (`FirstAt`). That place is a
sentence by its place on the page, a part of it, a "for all" read at the
block's letter, or what it implies, in a line the step cites or one of its
requires lines. A requires line's `have` is named by its step's line and
its place among the step's, from 1, `r42_1`; the writer keeps it under the
record's name for it, the requires line's own page line, `requires@43`, so
it is read as any line is. A let's requires line is a `have` above the let,
named by the let's own line, `r162_1`, and an `assume`'s is a `have` before
the first step, named by the hypothesis's line, `r8_1`. Neither is kept
for later steps. One that speaks of the letter its line says "for all" of
is stated under that line's binders, and a letter bound over ℕ is positive
by the guard Lean introduces with it, `h_n`. A
range's bound is
`(Finset.mem_Icc.mp h).1` or `.2`. `0 < n` of `n ∈ ℕ` is the hypothesis
itself, and `n ≠ 0` is its `.ne'`. `X ⊆ A` of `X ∈ 𝒫A` is the hypothesis as it
stands.
A claim the record reads without identity elements is taken there first,
`refine (show P ↔ P′ by simp only [laws]).mpr ?_`, and proved as read.
Both sides of that `↔` are written in the type the goal is stated in, so
a link of a calculation over ℝ is taken to its reading over ℝ. A line the
record holds a term by is read as the check read it. A range the record
names as the reason a term is in ℕ is that bound, its start read as the
check read it. A range line Lean states as a witness, `∃ m : ℤ, ↑m = f a ∧
m ∈ Finset.Icc 0 (p − 1)` of a real-valued f, gives no such bound: the
bound is the witness's, not the line's. A citation's identity laws are
those with an element left to drop in the item or the claim as Lean writes
them. A law with nothing left to drop is left out, because Lean rejects a
`simp only` that makes no progress. An identity law holds of every term of Lean's type, so a
drop's `shown` is not written in Lean.
The writer puts no tree in a standard form and compares none. It asks
the record of a term by the tree it writes, and the record keeps the
page's spellings of each part beside the one the check reads it in
(`HeldByLines::spelt`), so `3 · m²` finds the entry for `3 · m^2`.

A line in a narrower number type than the statement it supplies,
`10·N(k) ≤ N(k + 1)` in ℤ for a hypothesis in ℚ, is taken across by
`exact_mod_cast`, where the cast table says `norm_cast` moves a cast of the
two types through the relation, every cast of the statement moves, and the
two are alike once their casts are dropped. A line saying `>` where Lean
asks `<` is turned first (`gt_iff_lt`). ℚ's order is not taken to ℝ's,
which `norm_cast` does not do for a fact of numerals.

**A citation.** The writer writes the cited item's sentence at the
citation's values as it writes the step's own lines: the item's tree with the
values put in (`matching::substitute_apart`, a function or property given as
a value applied where the sentence applies it), written by the theorem's
writer. It states it as `have hI : … := by …` and closes the step's claim
from `hI` as the checker met the two (`exact`, `.symm`, or the identities
the meeting names). The item's Lean statement, written once over any ring
or set, or at ℝ where a notation reads a letter of it at ℝ or the item's own
statement puts one in ℝ, as irrational's meaning puts x, is read in that
spelling by what Lean knows of the two forms
(`spelling`): the item itself where Lean takes the two as one term;
`push_cast` first where the item, its functions applied, casts a numeral or
arithmetic to another type; `simp only` with the library's fact for each
form the item writes and the step does not (`∀ x ∈ Set.univ`, a set built
from `Set.univ`, an integer said as some `(m : K)` at ℤ, a range as a set,
the reals' `mod` beside `%`); and `exact_mod_cast` where the item is in a
wider type, after `rify` where it is in ℝ and the step in ℚ.

**A substitution.** Where the checker recorded how a `substitute` step or
calculation row makes its claim (`CheckedTheorem::substituted`), the writer
puts the equation in exactly there. It writes what the equation is put into
with each recorded place as one fresh letter, the motive, its letter of the
type its places are written in: the line's, for a term of the line's
arithmetic (a hole its template computes in the formula's type, or a
relation's side), and its own, for a hole of a fixed type, a function's
argument or an exponent (`Writer::in_formula_type`). Places
of different kinds written in one type take one motive. Put into a line,
`Eq.subst` along the
motive takes the line to the claim; put into a side of the claim `t = t′`,
`congrArg` of the motive is the claim, turned where the side is its right.
A side that is a matrix, t^k·E(k) with E(k) = I put in, has a motive whose
letter is a matrix of the side's type, written as that matrix.
Put into a claim side, the motive is written at least in the type the
claim's sides are computed in, which `congrArg` must make: with b ≥ 0 and
nothing said of a, a put for b in the real √b makes the complex √a, so the
motive is complex.
An equation in a narrower type than a claim side whose places are all of
its arithmetic is first stated in the wider, as a line's is, cast up with
`push_cast` and `linear_combination`, and the motive's letter is of the
wider. Each row of a `substitute` step is put into the row above the same
way, its change proved by its reason (`substituted_rows`). An equation no
line says is proved where it is put: by the tactic an `arithmetic` step's
claim takes (the method table) where the step works it out, by real arithmetic's proof (the method table) where real arithmetic does, and by the define's
hypothesis, turned where the step writes the
name on the right. Identity elements the record says the claim drops are
rewritten away by `push_cast` with their lemmas, `push_cast [one_mul] at h
⊢`.
A line that says something of the whole number a term is, `∃ m : ℤ, (m :
ℚ) = t ∧ Even m`, is put into with a motive of that same form. Where the
claim says it of the whole number the new term is, `Even (3 ^ q.toNat)`,
the result is said of that number by `parley_witness_at`, its equation by
`norm_cast`, or by the step's named numbers' equations. Where the record
takes the substitution sentence by sentence, each sentence is put into its
own (`substituted_sentences`). Places of two types, a function's argument
in the equation's type and a term of the line's wider arithmetic, take the
equation in two stages, as it is and then widened. An equation of natural
numbers put at exponents is stated in ℕ first (`e_nat`), the motive's
letter of ℕ. A range member Lean computes wider, made at the member alone,
is `⟨_, equation, line⟩`. A substitution the record makes into a line's
"for all" as a whole is written over the whole "for all", the claim not
peeled. A row's change goes in as stated where every recorded place is
written in its own type.
The equation's line is turned with `.symm` where the record puts its left
side for its right, read from the line as the page writes it, with its
defines kept (`FirstAt::written`). The result is the proof itself where the
motive states the claim as the step states it. Otherwise it is stated by a
`have`, so that a numeral exponent defaults to ℕ, and closed by `revert h;
norm_num` where the claim names no letter, else by `push_cast at h ⊢` and
`exact_mod_cast h`. At a place that is an exponent, the motive's letter is
written as Lean writes the exponents at both its values
(`Writer::natural_form`): as its `toNat` where both are written so, a
numeral put counting so; else an integer, its powers converted to the
claim's after, the exponent's fact from the record, as a citation's is (see
"Number types").
Where the record gives a substitution no way, it declines, as any step does.
The route also takes:
- a term that is no number, a set or a group's element: the motive's letter
  of its type, and a count of it in ℕ∞ met with the claim's natural counts
  (`counted_between`);
- a putting that meets the claim turned round, by turning the goal first
  (`symm`); respelled, `0 < x` of `x > 0`, as it stands; a listed set in
  another order, by `reordered`;
- a fact the line implies, `k ≤ n` of `k ∈ {1, …, n}`, proved from the line
  first (`line_says`);
- a line in a narrower type than the equation, stated in the equation's type
  first, an order of ℚ by ℚ's cast lemmas;
- a line of the whole number a term is, put into where the equation puts an
  integer: the line's m, which is that integer by the cast being one to one;
- a count or an exponent Lean writes as a natural number: the equation
  stated in ℕ (`e_nat`), by `omega` where a side is an integer the step's
  lines show at least 0;
- a natural number put for a letter written by its `toNat`, whose `toNat`
  of its cast is it (`Int.toNat_natCast`);
- a side holding a cast of a `toNat`: the casts back of the whole numbers
  the step names, `rw [Int.toNat_of_nonneg h]`, then the motive.

The motive's letter is told what the lines say of both terms it stands for:
finite where the set put for is, and at least the lesser of their bounds, so
`√t` is Lean's real root of t ≥ 0.

**Casts.** Where two statements are alike but for casts, the closer comes
from the cast table (`src/lean/casts.rs`). For each operation the writer
writes and each widening between ℕ, ℤ, ℚ, ℝ and ℂ, and from ℕ to ℕ∞ where a
calculation's rows take counts, the table says whether `push_cast` moves a
cast through the operation and whether `norm_cast` does. A cast inside an
argument of a function the table does not know stands under it alone, as
under a norm.
`parley build lean` writes `lean/Parley/Tests/CastTable.lean` from it, with
an example for each entry, so `lake build` holds every entry true. A
calculation's row is met with what it cites as the calculation states it,
its counts in the form the rows take them.

The closer is chosen as follows:
- `exact_mod_cast` where `norm_cast` moves every cast in both statements and
  they are stated in one type;
- `exact_mod_cast` where the two are stated in different types, the checker
  met them as written (`Cited::meetings`), no form stands apart, and
  `norm_cast` moves every cast of both; not of a fact of numerals alone,
  which `norm_cast` does not take across every order;
- `push_cast at h ⊢; exact h` where only `push_cast` moves them all and the
  line is in no narrower type;
- otherwise, each side rewritten by the `set` equations its letters name,
  `push_cast at h ⊢` and then `exact h`, or `exact_mod_cast h` where the
  line is in a narrower type; lifting where neither is would read a
  division of casts one way on one side and another on the other.

Before any of these, the step reads how the checker met the item with the
claim (`Cited::meetings`, `Cited::facings`):
- where the identity elements the checker dropped are all that stands
  apart, the conversion of those alone: `simp only [their rewrites] at h ⊢`,
  then `exact_mod_cast h`, or `h.symm` where the record has the item turned.
  A `0` or `1` Lean writes cast up, `((1 : ℤ) : ℚ)` where a function applied
  puts a numeral in for a letter it casts, is first taken to the numeral
  (`Int.cast_one`), so the rewrite meets it;
- where the checker paired the parts of a notation whose parts stand in any
  order out of their places (`permuted`), took nothing else, and the claim
  lists a set's members: the item taken in the claim's order. An equation of
  sets is taken member by member (`ext`, `Set.ext_iff`, then `tauto`); a
  membership or subset is read as the equations of members it says, then
  `tauto`;
- where the item is worked in a wider field than the claim's: read down to
  the claim's, from ℂ by each complex operation read as the real one cast
  (`Complex.ofReal_*`, a complex power's base shown not below 0 by
  `positivity`); an item in ℝ for a claim in ℚ is met by the step's other
  ways;
- where the step goes through named numbers its proof puts first, as the
  casts of those numbers (`Classical.choose_spec`), and the checker met the
  item as written: an equation or order is then the item's relation with
  each side cast up as a whole, `exact_mod_cast` of the item where the cast
  table says `norm_cast` moves a cast through that relation
  (`casts::norm_cast_lifts_relation`); a range member Lean writes as the
  integer that is it, `⟨_, rfl, item⟩`. A step that goes through named
  numbers puts each into the goal, and into each line it cites where Lean
  writes the number's term at the type the rewrite states it in, `rw [← …]
  at s3; norm_cast at s3`. A remainder whose parts are then named numbers
  or integer letters is taken as the integers' `%` (`mod_intCast`);
- where the claim is an "and" the checker met as written, part by part, the
  item named once, `have h := …`: "and" stands in no other order, so part j
  of the item is part j of the claim. A membership of ℕ or ℕ₀ Lean writes as
  an integer of a wider term, `∃ m : ℤ, 0 < m ∧ ↑m = t`, beside the item's
  `0 < v` is `⟨_, h.j, rfl⟩`; an equation or order whose casts `norm_cast`
  all moves is `by exact_mod_cast h.j`.

A step the writer could close several ways, with no fact to choose one by,
is declined with that reason; a generated proof tries no ways in turn.
`tests/lean_closers.rs` names a step where each rule decides.

## Every theorem is in

Every theorem of the corpus is in the Lean build, as every one is in the
Metamath build. A theorem the writer cannot write is a gap: `parley build
lean` lists it with the reason and exits 1, and the gate is red. That
includes a theorem that cites an item whose `lean-proof` is `not yet
implemented`, writes a notation with no `lean-builds` field, or writes a
letter Lean has no type for. A theorem the checker refuses, or a file Lean
does not read, is a failure: it is not built, nor is what cites it, every
such failure is reported in one run, and the build exits 1
(`ELABORATION.md`). The gate's planted cases hold both builds to this: a
record whose `metamath-proof` or `lean-proof` is taken away turns the gate
red.

## Number types

On the page every number is a number. In Lean each has a type, and three
traps follow: subtraction in ℕ stops at 0, division in ℤ rounds down, and
Lean's ℕ starts at 0 where the page's starts at 1.

- A letter of ℕ or ℕ₀ is an integer with its fact, as Metamath has n ∈ ℕ
  as a fact about a number: `let n ∈ ℕ` is `(n : ℤ) (hH1 : 0 < n)` and
  `let n ∈ ℕ₀` is `(n : ℤ) (hH1 : 0 ≤ n)`. Any other letter keeps its own
  type: `let a ∈ ℤ` is `(a : ℤ)`, and so for ℚ, ℝ, ℂ; `let k ∈ {1, …, n}`
  is `(k : ℤ) (hH1 : k ∈ Finset.Icc 1 n)`. A letter a
  library item puts in a range without letting it, the k of `range`'s "k ∈
  {1, …, n} ↔ k ∈ ℕ and k ≤ n", is `(k : ℤ)` too: of any other k both sides
  are false. Inside a proof, where the goal's "for all" puts the letter in a
  range, its bounds are named beside it, `have hK1_bounds :=
  Finset.mem_Icc.mp hK1`, for linear arithmetic.
- An exponent that a phrase define's meaning puts in ℕ, ℕ₀ or ℤ, the n of
  "z is an n-th root of w means n ∈ ℕ and z^n = w", is `(n : ℤ)` for the
  same reason: of any other n the meaning is false. A letter put in ℕ that
  is no exponent may be cited at a real, and keeps ℂ.
- A count is in ℤ, or in any wider number system, exactly where it is some
  natural number. So `|S| ∈ ℤ` is written as `|S| ∈ ℕ₀` is.
- Each formula is computed in the least of ℤ, ℚ, ℝ and ℂ that holds every
  letter and operation in it, never in ℕ. The two sides of a relation share
  one type, and a narrower letter is cast up. `7 divides 4a` is `7 ∣ 4 * a`;
  `f(n) = ((−1)^n·(2n − 1) + 1)/4` with n ∈ ℕ is written in ℚ.
- A power whose exponent is no natural number, `x^(−1)`, is Lean's integer
  power, taken in ℚ at least.
- A power whose exponent is at least 0 by the statement, or by a line of the
  outermost proof, is the natural power: `2^n` of n ∈ ℕ is `2 ^ n.toNat`, and
  in `derivative-power`, where line 9 says n − 1 ∈ ℕ₀, `x^(n − 1)` is
  `x ^ (n - 1).toNat`. A define in the statement is written so too, its
  letter at least 0 by the domain it gives. That form holds on every line of the theorem. A line
  inside a block does not choose it: a case of a proof by cases may say
  m ∈ ℕ₀ where another says −m ∈ ℕ₀. Any other integer exponent gives the
  integer power, so that every line writes one term one way.

  A step may write a power one way while what it reads writes it the other.
  What it reads is an item it cites as written or forward, a line it
  instantiates, or the line a calculation row is read off. A part an
  `obtain` takes from an item holds the part as the item's Lean statement
  gives it, paired with the page's sentence as the checker paired them
  (`CheckedTheorem::obtained_parts`), and a step citing that line reads that
  statement. The step then converts the power, as a count is converted:
  - each integer power `a ^ e` whose exponent is shown at least 0 is
    rewritten as `a ^ e.toNat` by `parley_zpow_toNat`;
  - an integer power of a natural number cast up, `a ^ (k : ℤ)`, is
    rewritten as `a ^ k` by `zpow_natCast`;
  - each identity element the checker dropped meeting the two
    (`Cited::meetings`) is rewritten away, `sub_zero` of x − 0, and a
    numeral's `toNat` is worked out (`Int.reduceToNat`);
  - then `exact_mod_cast` closes the step.

  A membership `t ∈ ℕ`, `ℕ₀` or `ℤ` of a t that Lean computes in ℚ only for
  its integer powers, `2^|numer(x)|·5^s(x) ∈ ℕ`, has t written in ℤ as its
  witness, each such power made natural: `2 ^ (abs (Rat.num x)).toNat * 5
  ^ (s x).toNat`. Each exponent's bound comes from the step's lines, and the
  witness's equation with t from `parley_zpow_toNat`.

  The proof of `0 ≤ e` is written from why the said-once walk puts e in ℕ₀
  (`citing::reason_within`), the reasons the Metamath build proves
  memberships from:
  - a part the walk does not take apart: from the line the checker found
    states it (`CheckedTheorem::held_by_lines`), taken at the place the
    record gives (`HeldByLines::stated_at`) and read at the claim's
    letters where Lean states the line under them, `r104_1 x`; or, where
    the check holds the part beside an equation, from the line that
    equation makes (`shown_beside`); or from the line the checker found
    the item's `m ∈ ℕ₀` supplied by, with `le_of_lt` for a line of ℕ;
  - a term a line in scope bounds below at 0 or above
    (`CheckedTheorem::bounds`): from that line, `0 < e` by `le_of_lt`;
  - a letter: from the line that introduces it, which is its `let`, an
    induction's step case, a define of a kind, or a range from a numeral;
  - a numeral, by `norm_num`; a factorial, by `Nat.cast_nonneg`;
  - a sum or product of such parts, by `add_nonneg` or `mul_nonneg`.

  A power under a sum whose exponent names the sum's letter, `y^((k − 1) +
  1)` over k from 1, is at least 0 only for k in the range. The step states
  the rewrite for each k in the range, from the range's lower bound, and
  `simp +contextual` takes it under the sum. An exponent shown in none of
  these ways fails the build.
- A claim of numerals alone reached from lines is written in the type of
  those lines, and a cited line of a narrower type than the claim is cast up
  to the claim's type before it is used.
- The index of a sum or product, and its ends, are in ℤ, so that a range
  means what the page says: 0 to n − 1 at n = 0 is empty.
- A notation of number theory takes the type it is about: `divides`, `mod`
  and congruence take ℤ, `prime` and factorial take ℕ. A term too wide for
  it is not cast down. Where a line has said the term is an integer, `(N −
  1)/2 ∈ ℤ`, the integer that line gives is used; otherwise the writer
  reports the term. How such a term is shown is the checker's
  (`places_shown`, `members_shown`), and the writer proves it that way: a
  term beside an equation is named by the other side's number, the equation
  turning one into the other.

  A function a define gives is built in the numbers its rule computes in, or
  in the widest numbers a line of the page gives it as its type, `f n = (n :
  ℚ)` of `let f(n) = n` beside `f : ℕ → ℚ` (`define_values`). A line saying
  its values are among narrower numbers than Lean computes them in, `for all
  x ∈ ℚ, g(x) ∈ ℕ` of a rule in ℚ, narrows it there: the function chosen
  from the line's witnesses takes the define's name from that line on,
  `obtain ⟨g, s5_pos, s5_eq⟩ : ∃ g' : ℚ → ℤ, (∀ x, 0 < g' x) ∧ ∀ x, ↑(g' x)
  = g x`, the bound the line says kept beside its equation, and the define's
  equation is said again of it, `hD3_g : ∀ x, ↑(g x) = v`, which a step
  citing the define reads. Every line from there writes the narrowed
  function. A line above it that names the function is read through the
  equation where a later step cites it, `simp only [← s5_eq] at h`, with
  `+contextual` where the equation holds on a set. Outside the block the
  narrowing stands in, the function is the define's again.
- `t ∈ ℤ` for a rational t is `∃ m : ℤ, (m : ℚ) = t`; a membership the
  letter's type already gives says nothing and is left out.

An item whose letters the record puts in ℂ or ℝ, and whose sentence uses
only arithmetic, order and connectives, is a theorem about any commutative
ring `K`: a field where it divides, ordered where it orders, as Mathlib
states such facts. A citation applies it in the citing claim's own type.

## Sets and functions

A theorem's sets hold one type of things, `α`, as set.mm's sets all hold
sets: `let A be a set` is `(A : Set α)`, `let x be an element` is `(x : α)`,
and 𝒫A's members are `Set α`. A set of numbers is a set of the type that holds
them, `{2n : n ∈ ℤ}` a `Set ℤ`, and ℚ among the reals is
`{x : ℝ | ∃ m : ℚ, (m : ℝ) = x}`. A set a line puts among numbers,
`let D ⊆ ℝ`, is a set of those numbers; a letter that is only an element,
`let A be an element`, takes the type of the sets later lines put it in.

`let f : A → B` is `(f : α → β)` with `Set.MapsTo f A B` beside it, and
between sets of numbers `(f : ℝ → ℝ)` with the same. A theorem's or an item's
sets hold things of one type where something it says makes them one, `C ⊆ A`,
`x ∈ A ∩ B`, f(x) ∈ B, and things of two types where nothing does: f takes
A's things to B's, so schroeder-bernstein is stated over `{α β : Type*}`, and
a citation may give it integers and take rationals. A product `X × Y` holds
pairs of X's things and Y's, `X ×ˢ Y : Set (α × β)`, and a pair `(a, b)` is of
a's type and b's. The two places are of two types where nothing joins them, as
a map's sides are, so pair-in-product and card-product are stated over `{α β :
Type*}`, and a set of pairs, S of `S ⊆ X × Y`, is a `Set (α × β)`. The checker records which
sets share a type (`thing_types`), and the type variables follow the order
the sets are let. Each type variable is `[Nonempty α]`: it stands for set.mm's
universe of sets, which holds ∅, so a function from A to B exists whatever A
and B are, and g⁻¹ has a value where g reaches nothing. One-to-one is
`Set.InjOn f A` and onto `Set.SurjOn f A B`. A map's domain is the set its line
gives it, or all of its type where it is given between number systems other
than ℕ and ℕ₀; its image and preimage are taken within that domain, `f '' (A ∩ Y)`
and `A ∩ f ⁻¹' Z`, as set.mm takes them, since Lean's `f` is total. f⁻¹(y) is
the bridges' inverse on the domain, Mathlib's `Function.invFunOn`, from B's
type back to A's. f is a function on A is `True` of a Lean
function of A's type. The page's ℕ and ℕ₀, standing as a set, are the integers
above and from 0, `{n : ℤ | 0 < n}` and `{n : ℤ | 0 ≤ n}`, so that a map from
them into ℤ, or a set of them an integer is said to be in, has one type in and
out; a letter of ℕ stays a natural number, cast up where it meets them.

A property, `let P be a property of the elements of X`, is
`(P : α → Prop)` and P(t) is `P t`; a citation gives it `fun t => …`. A group
is `{G : Type*} [Group G]`, its operation `*`, its identity `1`. A citation of
an item stated of a group G gives it the citing theorem's group, by the
value of the item's letter or else the theorem's own, in the item's types
as well as its terms: `g ∈ (H : Set P)` where the page lets P, not `(H : Set
G)` (`group_given`). "F is a polynomial"
is written out as its define, coefficients and all. The bridges'
`given_by_coefficients` says that is a function some Mathlib polynomial
gives, over ℂ or over ℤ. deg(F) is the bridges' `degree F`,
a natural number. It is the degree of the polynomial over ℂ that gives F
(there is only one, as ℂ is infinite), and 0 where no polynomial gives F, as
set.mm's deg is.

`for all sets X, P` is `∀ X : Set α, P`, X a set of the theorem's things. A
chain of equations, a = b = c, is the conjunction of its neighbouring
equations, `a = b ∧ b = c`. Where a step cites two terms of a chain that are
not neighbours, the checker records which links join them, and the build
proves the equation by `Eq.trans` of those links. A map given by its values,
`the map sending y ∈ A to E`, is `fun y : T => E`, T the type of A's members:
a function on all of T, as a map letter is. Applied, it is its rule at the
argument. A pair `(a, b)` is a member of Lean's product type,
`((1, 1) : ℤ × ℤ)`. Two pairs are equal by `Prod.ext` of their coordinates,
and unequal at the coordinate the checker records them apart at. The page's
nth root is the bridges' `root n x`, set.mm's real root read as written:
x^(1/n) for x ≥ 0, and −(−x)^(1/n) below 0. `⋂(x ∈ D) E` is `⋂ x ∈ D, E`,
which over an empty D is all of the type, as set.mm's is. `sup S` is
`sSup S`. Every statement that uses it says S is non-empty and bounded above,
so Mathlib's value elsewhere is never read.

`A × B` is Mathlib's `A ×ˢ B`, a set of Lean's pairs. A function whose values
are sets or pairs is a map into them: `let I(k) = {|x| : x ∈ 𝒫{1, …, k}}, for
k ∈ {1, …, N}` is `I : ℤ → Set ℤ`, and `let f(i) = (L(i), M(i))` is
`f : ℤ → ℤ × ℤ`, whichever the record's sort of the define says. `for X ⊆ A`
takes X over `Set α`. A set of functions between finite sets, and a product
of finite sets, is finite (`functions_from_finite`, `Set.Finite.prod`), so
their counts are natural numbers.

**A set of functions holds Lean functions on the whole type.**
`the functions from X to Y` is the bridges' `functions_from X Y`: the
functions that take X into Y and have one value everywhere off X. A page's
function has values on X alone, so each member is one function of the page's,
and the set has as many members as the page's. A page's function f that is
put where a member is wanted is `heldTo f X`, f on X and that one value
elsewhere. `heldTo_self` says a member is itself so held, and `heldTo_eq`
that two functions agreeing on X are held to one. Where a line and a claim
differ only in what is held, the bridge tactic `reads_held` reads each
`heldTo f X` as f. A "for all σ ∈ the functions from X to Y" of an item is
met with the page's "for all σ : X → Y" by `reads_functions`.

`X exists` is `LeanBridges.ZF.IsSet X`: X is one of ZF's sets
(`corpus/lean-bridges/ZF.lean`). The bridge's class `Sets α` says which
things of a type are sets, and which of Mathlib's `ZFSet`s each one is. Every
`ZFSet` is one. Every integer is one, coded by a set of its own, as set.mm
builds the numbers from sets. A set of things is one where all its members
are and their codes make a `ZFSet`. A statement that says a collection exists
takes `{α : Type*} [LeanBridges.ZF.Sets α]`. Each letter its `let` lines
introduce gets the hypothesis that it is a set, `hX_set`, as set.mm's reading
of a `let` gives `X ∈ V`. A citation meets that hypothesis with the citing
statement's own fact for the letter it gives. The axioms that say a
collection exists are proved once each in the bridge from Mathlib's ZF sets,
and `ℕ exists` is said of the page's ℕ, the positive integers. Sets of reals
and complex numbers are not yet among ZF's sets, so the writer declines a
page that says one exists, and the build fails on it.

f(x, y) of a function on pairs is `f (x, y)`, each coordinate at the type
f's domain gives it. Σ(d ∈ ℕ : d divides n) d is the sum over the set the
condition makes, `∑ᶠ d ∈ {d : ℤ | 0 < d ∧ d ∣ n}, d`.

### Counts: `ncard` and `encard`

Lean has two counts of a set, and the build writes |A| as one of them:

- `A.ncard`, a natural number, where the lines in scope show A finite;
- `A.encard`, in ℕ∞, otherwise, as set.mm's ♯ counts an infinite set as ∞.

The two differ on an infinite set: its `ncard` is 0 and its `encard` is ∞.
So `Y.ncard = 0` would hold of every infinite set, and a count is written in
ℕ only where nothing infinite could satisfy the line. A set has one count
form in each theorem.

**When a set is finite.** A set is finite where a hypothesis or a line in
scope says so in words (`A is finite`, `B ⊆ A` of a finite A). It is also
finite where it is ∅, listed, a range, or made by ∖, ∩, ∪, 𝒫, {x ∈ A : …} or
{E(s) : s ∈ A} from finite sets, or f[A] of a finite A. A line that gives a
set's count by the counts of finite sets, |X| = |Y|·m, makes X finite too. A count given as a number the page shows is
at least 1, |Y| = 2 or |Y| = k + 1 of a k ∈ ℕ₀, makes its set finite in its
own line and the lines after it. Such a line is written in ℕ,
`(Y.ncard : ℤ) = k + 1`, since no infinite set satisfies it. A count given as
a number that may be 0, |Y| = m, makes its set finite for the lines after it
only. The line itself is written in ℕ∞, `Y.encard = m`.

**Why the set is finite, as Lean proves it.** The proof is written from the
reason the checker records (`citing::finite::FiniteBy`):

- a line saying so, by its name;
- a part of a finite set, by `.subset`;
- a set made from finite ones, by Mathlib's lemma for how it is made;
- a count at least 1, by `Set.finite_of_ncard_ne_zero`, with the number above
  0 as the checker's bounds rule reads it (`citing::bounds::least`). Where the
  number is in ℕ, that is the membership rule. Otherwise it is `linarith
  only` over each letter's lower bound: `0 < k + 1` from `0 ≤ k`.

**Where the two forms meet.** An item states each count in the form its own
lines give: `mun:stdlib/counting/card-positive` says nothing of X being finite,
so it asks `0 < X.encard`. A proof that cites it for a set it has shown finite
holds `0 < X.ncard`. Each count in ℕ∞ of a finite set is taken to its count in
ℕ by `Set.Finite.cast_ncard_eq`, then `exact_mod_cast`. This applies to what a
citation concludes and to what it asks. A step that computes by a ring or an
order (`algebra`, `arithmetic`, `inequalities`) first takes each line it cites
that counts a finite set in ℕ∞ to the integers. The line is replaced by the
equation of integers, `A.encard = n` by `(A.ncard : ℤ) = n`, proved as a
citation's is, with the reason n is at least 0. A calculation worked in a wider
field than its claim, whose terms count a set built by a condition, is built as
written and met with the claim by `exact_mod_cast`, since `qify` and `rify`
would rewrite the condition under its binder. Where a set is not shown finite
by these, a relation that computes with its count is not written.

A calculation row whose counts are in ℕ∞, each of a finite set, is proved in
ℤ and taken up to ℕ∞. A substitution that puts a finite set's count into such
a line does the same with its equation. ∅ is told the type of its members
where nothing beside it gives one, and "∅ is finite" is `Set.finite_empty` at
whatever type it is read.

**Functions combined at each point are Mathlib's operations on functions.**
f + g, f − g and f·g are `f + g`, `f - g` and `f * g` on the whole type, and
a number beside a function is the constant function combined with it so:
c·f is `(fun _ : ℝ => (c : ℝ)) * f`. The value at x is then `f x + g x` by
definition. The domain is the common part of the two domains the writer
keeps for f and g, or f's own beside a number. A sentence that the
combination is a function on a set S is true where each function it
combines takes S.

A name for functions combined at each point, `let F = f + h`, is written as
the function of the types they take and give, defined where they all are.
Where Lean writes one set two ways, the domain of functions on one set as
`D ∩ D` beside an item's `D`, the step is closed by
`simpa only [Set.inter_self]`. Where one of the functions is on all of ℝ,
the domain is `D ∩ Set.univ`, and the lemma is `Set.inter_univ`, or
`Set.univ_inter` where that function comes first.

## Matrices

**A matrix is a Mathlib `Matrix` indexed by the page's own numbers,
`Finset.Icc 1 n` for its rows and `Finset.Icc 1 m` for its columns.** Row 2 on the page is row 2 in Lean.
An entry is `LeanBridges.Matrices.entry A i j`: A's entry where i and j
are in range and 0 elsewhere, so it is a number wherever it is written.
That i and j are in range is the entry's condition, which the checker asks
and records as it does a divisor's. A matrix is not
written as a function on all integers, as a list of numbers is (`a : ℤ →
ℝ`). Matrices are compared, as Cayley–Hamilton's `… = O` compares them, and
two such functions agreeing on 1, …, n would still differ, so the writer
declines an equation between them. Nor is it indexed by `Fin n`, which
would shift every row number by one. Mathlib's theorems over any finite
index set (`det`, `adjugate`, `mul_adjugate`, `cramer`, `updateCol`,
`aeval_self_charpoly`, `transpose`, `inv`, `trace`) apply as they stand.
Only the cofactor formula, proved in Mathlib for `Fin`, needs a bridge.

Aᵀ is `Matrix.transpose A`, A⁻¹ is Mathlib's `A⁻¹`, and tr(A) is
`Matrix.trace A`, a sum over the rows as a type. The trace definition's
bridge turns that sum into one over `Finset.Icc 1 n` of `entry A i i`.

**A vector is an n × 1 matrix.** `let x be a vector of n real numbers` is
`x : Matrix (Finset.Icc 1 n) (Finset.Icc 1 1) ℝ`, and x(i) is `entry x i
1`. A·x, xᵀ·A and u·uᵀ are Mathlib's `*`, and everything said of matrices
holds of vectors. A 1 × 1 product xᵀ·y is the number `entry
(Matrix.transpose x * y) 1 1`, and so is the dot product x·y, which is
xᵀ·y. −A is `-A`, A/c is `c⁻¹ • A`, and the zero vector is `0` at its type.
Cramer's `withColumn` takes the replacing column as an n × 1 matrix.

A matrix a define writes entry by entry, `let E(i, j) = e, for i ∈ {1, …,
n}, j ∈ {1, …, m}`, is `set E : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) K
:= LeanBridges.Matrices.ofEntries (fun i j => e)`. K is ℝ where e is built
from real numbers, as the checker records it (`Shapes::scalar_entries`),
and ℂ otherwise. Its equation is named by the define's label. A step citing
the define rewrites an entry by `entry_ofEntries`: where i and j are in
range, the entry is e. A matrix a theorem's header defines this way is
written out where it is cited. Given for an item's matrix, it is
`ofEntries (fun i j => e)`, and the item's statement about its entries
meets the line saying e by `simpa +contextual only [entry_ofEntries]`, i
and j in range by the "for all"s they are under.

**A real matrix where complex entries are wanted is raised entry by
entry.** In a sum, a difference, a product or a number times a matrix whose
entries the checker records as complex, a real part is written
`LeanBridges.Matrices.complexOf A`, which is `A.map (fun x => (x : ℂ))`.
An entry of it is rewritten by the simp fact `entry_complexOf` to
`((entry A i j : ℝ) : ℂ)`, which a step citing it takes as a fact. A real
determinant or entry where a complex number is wanted is cast the same
way, `((x : ℝ) : ℂ)`. Metamath does the same by building the real matrix
over ℂ.

**A matrix whose size is spelt two ways is moved to one.** Lean types a
matrix by its sizes, so `Finset.Icc 1 (2 * n)` and `Finset.Icc 1 (n + n)`
are two types. Where two spellings of one size meet, in a sum, a product or
an equation, each side is written at the spelling of fewer parts,
`(LeanBridges.Matrices.resized (by ring) (by ring) A : Matrix (Finset.Icc 1
n') (Finset.Icc 1 m') R)`, the new sizes said by the ascription alone, so
that the statement writes each size as often as the page does. Which side a
spelling stands on does not choose it, so `B = M` and `M = B` are one
equation turned. `matrix_expand` moves `resized` inside sums, multiples and
products (`resized_add`, `resized_sub`, `resized_smul`, `resized_mul`), and
drops it at a matrix's own sizes (`resized_self`).

**A matrix law is stated over any field.** As a number law is written over
any ring of its kind, an item over matrices over ℂ is written over `{K :
Type*} [Field K]`, with its matrices `Matrix … K`. A citation takes K at
the entries of the matrices it gives: ℝ for real matrices, and ℂ where any
is complex, a real one then raised by `complexOf`. A law whose Lean proof
is a Parley proof over ℂ stays over ℂ. A real matrix cites it raised, and
`exact_mod_cast` reads the result back in ℝ: `complexOf` is a cast
(`attribute [coe]`), with `@[norm_cast]` lemmas moving it through sums,
differences, real multiples, products, the trace and the determinant. A
size's order, the n ≥ 2 a minor asks, is an order of integers, since ℕ is
held as ℤ, and keeps the law over any field.

**An `algebra` step between matrices, vectors among them, is one
`linear_combination`.**

Each cited equation is written as the checker records it:
- times a number, `c • h`;
- multiplied on the left by a matrix, `congrArg (fun Y => M * Y) h`, or on
  the right, `congrArg (fun Y => Y * M) h`;
- a cited equation of numbers times a matrix, `h • M`.

A cited equation the checker read with a divisor cleared is multiplied by
its multiplier times that factor, over the claim's own factor
(`MatricesCombined::multiplier_as_written`). A claim of numbers with 1 × 1
products in it combines numbers as numbers, `c * h`, and a cited matrix
equation taken into a number as `congrArg (fun Y => entry (M * Y * N) 1 1)
h`, with `Matrix.transpose Y` where the record transposes it, a term of the
`linear_combination`.

The bridge's `matrix_normal` runs `simp only` with Mathlib's laws of the
matrix product. It:
- distributes over sums and differences, and moves numbers out;
- pushes transposes to the letters;
- takes a 1 × 1 factor out as the number it is (`mul_one_by_one`,
  `one_by_one_mul`), before the products inside it are associated;
- associates to the right, and handles the identity, the zero matrix, and
  `pow_succ` and `pow_zero` for a numeral power;
- takes `entry · 1 1` through sums and multiples (`entry_add`,
  `entry_smul`).

Then `module` settles matrices (`matrix_expand`) and `ring1` settles
numbers (`one_by_one_expand`). Rectangular products work as they stand.
`noncomm_ring` is not used, since it needs a ring and an n × m matrix is in
none.

The record supplies what the normal form cannot see. Each 1 × 1 product
met turned (`CheckedTheorem::one_by_one`) is a fact `ht`, proved by
`entry_transpose_one` and the transpose laws, and it rewrites the normal
form. Each part the step divides by (`cleared`) is a fact `hz`. The scalars
are then settled by `field`, or by `module_field` (`match_scalars <;>
field`) between matrices. A step that divides a matrix where the record
names no such fact is declined.

## Graphs

`let G be an undirected multigraph with vertices V and edges E` is three
letters and a class: `(V : Set α) (E : Set β) (G : β → Sym2 α)
[LeanBridges.Graphs.Multigraph V E G]`. G is the function sending each edge
to its two ends, as set.mm's iEdg is. The class says each edge's ends are
among V, and that no edge has one vertex for both ends. α and β are the
checker's thing types of V and E. A graph given in full also names each
vertex and edge, `(A : α)`, `(b₁ : β)`, and states what its line asserts:
`V = {A, B, C, D}`, the names different from each other, and `G b₁ =
Sym2.mk A B` for each edge.

"a joins u and w" is `G a = Sym2.mk u w`, and "x is incident with a" is
`x ∈ G a`. Every other notion of a graph (deg, walk, Euler path,
traversable) is written out as its definition says (`checker::written`).
deg(x) is the count `{a ∈ E | x ∈ G a}`, ncard where the lines show it
finite and encard where they don't, as every count is. The definitions are
then true as they stand, `Iff.rfl` and `rfl`. The small lemmas are bridges
in `corpus/lean-bridges/Graphs.lean`.

A set every member of which is e(i) for some i in a range of integers, "for
all a ∈ E, there is i ∈ {1, …, n} with a = e(i)", is finite
(`LeanBridges.Sets.finite_of_covered_by_range`). The edges of an Euler path
are such a set.

`inspection` over a graph given in full is handed the line's facts: its
sets' equations, the joins, and each "different" fact both ways round. A set
taken by a property from a listed set is written member by member, as the
checker recorded which members are kept (`Inspection::Taken { kept }`). Each
member gets `LeanBridges.Sets.sep_insert_of` or `sep_insert_of_not`, with
its property stated of that member and proved from the facts. A count of the
members kept is then worked out by `norm_num`.

## Geometry

A point is a complex number, `(A : ℂ)`, as in the Metamath kernel. Each
geometry notation's `lean-builds` names Mathlib's term: |AB| is `dist A B`,
∠PQR is `EuclideanGeometry.angle P Q R`, ∡PQR is
`Complex.arg ((R - Q) / (P - Q))`, "Q is between P and R" is `Sbtw ℝ P Q R`,
and collinear is `Collinear ℝ {A, B, C}`. A triangle is
`LeanBridges.Geometry.Triangle P Q R`: its points apart and not collinear.
Same side, opposite sides, parallel and perpendicular are the page's
formulas in the imaginary or real part of a quotient of differences.
`line AB` and `ray AB` are sets in `corpus/lean-bridges/Geometry.lean`.
`line AB` is the points collinear with A and B, so a point on line AB is
a member of it by definition; the page writes a line only where A ≠ B is
said, so what `line AA` is is never asked. `ray AB` is empty when A = B. x° is
`x * Real.pi / 180`.

The notations that stand in no order (|AB| and |BA|, a triangle or a
collinearity named in any order) are one term on the page and two in Lean.
The checker records each place it met them in the other order
(`Meeting::flips`, `place_flips`, `equation_flips`, `commuted_by_lines`).
Lean turns a line at each by an exact instance of the notation's swap
lemma, `rw [dist_comm C A] at h` or
`LeanBridges.Geometry.triangle_rot_231 A B C`, never a list for `simp` to
search. A phrase define with a `commutes` line has no swap lemma of its
own. Lean turns it by how the checker met its meaning with the two slots
swapped (`LibraryReading::commuting`), at what fills the slots: `and_congr`,
`or_congr` and the like at each connective, each part's own swap lemma
where it flips, and `eq_comm` where an equation turns, each part's proof
stating what it proves. An algebra, inequalities or transitivity reason, which reads |AB|
and |BA| as one term, first takes every line it cites and its goal to one
order that way.

The geometry library's axioms and theorems are proved from Mathlib, by
short proofs in their records or by bridges in `Geometry.lean`.

## Defines and recursions

A define in a proof is Lean's `set`: `let m = (a + b)/2` is
`set m : ℚ := … with D1`, and a function of one argument,
`let q(j) = F(j)², for j ∈ ℕ₀`, is `set q : ℤ → ℤ := fun j => …`. A function
of several arguments a proof lets is a `set` of a curried function, `fun a b
c => …`. A function
on ℕ, ℕ₀ or a range takes integers, as the build's sequences do, so that q(j)
of a sum's index is written as it stands. A define of a kind of number,
`let e = p/d, a positive integer`, names a number of that kind from the kind's
fact, whatever the type of its value, as `let m ∈ ℕ` does.

A function the header lets is read as the page reads a let: a letter, with
its definition as a hypothesis. `let f(x) = 2x + 1, for x ∈ ℝ` is
`(f : ℝ → ℝ) (hD1 : ∀ x : ℝ, f x = 2 * x + 1)`, guarded by the domain where
that is a set, which is then its domain. A step that applies such a function
puts in its equation at the argument, `hD1 _ h`, h what the record found puts
the argument in the domain (`applied_domains`). A function on the whole of
its type has an equation that asks nothing of the argument, `hD1 _`. A step
said of every member, "for all i ∈ {1, …, n}", gives the equation that
member's own fact, `hD1 i h_i`. A theorem citing one whose header lets a
function, where the citation gives the function as a rule, gives the rule
itself, `fun m => ∑ j ∈ Finset.Icc 1 m, j`, and its equation true by
computing it, `fun _ _ => rfl`. An order step adds it as a
fact, a citation of an item or an algebra rewrites the goal by it, and at a
sum's index it is used term by term,
`Finset.sum_congr rfl (by intro k h; exact hD1 k (…))`, the index's fact read
off the range. A limit of such a function is taken across from where the
domain starts, `h.congr' (Filter.eventually_atTop.mpr ⟨1, …⟩)`.

A function the header lets of several arguments is a letter too, taking
them one at a time, `let W(a, b, c) = a·b + c, for a ∈ ℝ, b ∈ ℝ, c ∈ ℝ` as
`(W : ℝ → ℝ → ℝ → ℝ) (hD1 : ∀ a : ℝ, ∀ b : ℝ, ∀ c : ℝ, W a b c = a * b +
c)`. A step applies it as `hD1 _ h₁ _ h₂ …`, with one domain proof for each
argument (`domains_read`).

A recursion the header lets is its functions as letters, each taking an
integer at each index and its domain's number at each parameter, with one
equation per rule, said for every letter its head writes and for an index
from where its domain starts. Pascal's rule is `(B : ℤ → ℤ → ℤ)` with `hD1 :
(∀ n, 0 ≤ n → B n 0 = 1) ∧ (∀ k, 0 ≤ k → B 0 (k + 1) = 0) ∧ (∀ n, 0 ≤ n →
∀ k, 0 ≤ k → B (n + 1) (k + 1) = B n k + B n (k + 1))`. A step citing the
define, or a calculation row citing it, takes the rule the checker recorded
at the values it took. A theorem that cites another theorem over the same
recursion gives it its own functions.

A recursion a proof lets is obtained from one bridge, `recursion_exists` in
`Functions.lean`, which gives a function over any well-founded order on an
index of its arguments. The order is `Below` on the integers from 0 and its
lexicographic products. Each function's value is given by the first rule
whose condition holds. Each call is below its head by `omega`, from the call
the checker records (`recursion_calls`). Each rule's equation is read out of
that step with `dite_eq_left` and `dite_eq_right`.

## Phrase defines and the terms of analysis

A phrase define is written out as its meaning wherever it stands, a phrase
naming a value as well as a statement: `f′` and `the average of a and b`
are their meanings in place, as `n is even` is. Its item states the phrase
and its meaning, one formula on both sides, proved by `Iff.rfl` for a
statement and `by rfl` for a value. The `rfl` tactic also takes an equation
of functions on sets, by `SameFunction.refl`, so a value that is a function
is proved the same way.

An item types each slot from what its record says of it (`slot_binder`).
`f a function from reals to reals` is `(f : ℝ → ℝ)`, and one from numbers to
numbers is of ℝ where the item orders numbers and of ℂ where it does not. A
number its `for` part puts in ℤ, ℚ, ℝ or ℂ is of that type
(`LibraryReading::slot_sets`). One put in ℕ or ℕ₀ is an integer with its
`0 < n` or `0 ≤ n` beside it, as a theorem's `let n ∈ ℕ₀` is. A function
slot whose domain the item names has a set beside it,
`(f : ℝ → ℝ) (D_f : Set ℝ)`. This arises only in a define's own item, since
at a use f has a type.

The domain of f is the set its type names: the domain the writer keeps for
`f : I → ℝ`, a map's own set, `Set.univ` for a function on the whole of its
type, and `D_f` in a define's item. So `function-domain` is `rfl`.

`the x ∈ A such that P` is `LeanBridges.Reasoning.the A (fun x => P)`:
Hilbert's choice of a member of A with P, of the type of A's members.
`the-one` is `LeanBridges.Reasoning.the_one`. Neither is calculus: they are
logic, in `corpus/lean-bridges/Reasoning.lean`.

f = g between two functions is `LeanBridges.Functions.SameFunction f g A B`,
with A and B their domains: `A = B ∧ Set.EqOn f g A`, since a Lean function
is total. It is one predicate with its own `.symm`, `.trans` and `.refl`, so
the writer turns and chains it as it does any equation. Where both domains
are whole types it is plain `f = g`.

`SameFunction f g A B` says only that f and g agree on A. Put into a line,
it is taken by a motive only where A or B is the whole type; otherwise, and
in a side of the claim that is a function, `substitute f = g` goes by lemmas
(`src/lean/congruence.rs`). Each phrase define that states something of a
function whose domain its item names has one beside its item:
`def_has_derivative_congr_f` says that, given `SameFunction f f' D_f D_f'`,
f has derivative L at c just where f' does. The bridge tactic
`respects_function` proves each. A phrase naming a value has no lemma of its
own: f′ is written out as the L such that f has derivative L at c, on the set
where f is differentiable, and the lemmas for those two phrases reach f
there. A step cites the lemmas of the phrases f stands in on the page,
`simpa only [↓def_has_derivative_congr_f (h' := e)] using l` into a line l,
and `simp only […]; rfl` into a side of the claim. `↓` takes a phrase before
what is inside it.

Where f is applied outside every phrase, `f(c) = 2`, the rule beside those
lemmas is the equation at the point, `e.value hc : f c = g c`, and hc, that c
is in the domain, is what the checker's record says places it there
(`functions_put`). Where the point is a letter a "for all" or a "there is"
over the whole domain gives, the step is `refine Iff.mp ?_ l;
agrees_at_members e.value`: the bridge tactic walks the line and the claim
together to each point, and meets x ∈ D on the way. `the domain of f` is
rewritten by the equation's first half, `e.1`, and `f : D → ℝ` by
`e.mapsTo`, or `e.hasType` where g's definition gives its own domain. Where
the set `e.1` replaces stands inside the set put for it, as D does in Lean's
domain of f⁽⁰⁾, the rule is `← e.1`: `simp` would otherwise rewrite the D it
had just put, without end. The line and the claim are both rewritten, so
either way makes them one. The tactic is given the rule it rewrites by: `e.value`, or `e.value_right` where
the line speaks of f's domain, since the letter then runs over g's. The step
declines where nothing
places the point in the domain, where the letter runs over a part of the
domain or is bound inside a term (a sum's index), where the point is a term
holding a bound letter, `f(x + 1)`, and where f is applied inside its own
argument, `f(f(c))`.

A define giving a symbol by recursion whose values are functions,
`f⁽⁰⁾ = f, f⁽ᵏ⁺¹⁾ = (f⁽ᵏ⁾)′`, is one generated function in its file's items
module. At each index it gives the pair of the function the symbol is there
and that function's domain:
`nthDerivative (f : ℝ → ℝ) (D_f : Set ℝ) : ℤ → (ℝ → ℝ) × Set ℝ`. A rule may
speak of the domain of the symbol below it, so the domain is given by the
same recursion. The function is `Classical.choose` of `nthDerivative_exists`,
proved by `recursion_exists` over the pair type, with one lemma per rule,
`nthDerivative_rule_i`, stating the pair equation. Each rule's value gives
both halves: a map gives its own set, and the slot's letter gives the slot's
domain. On a page, f⁽ᵏ⁾ is `(nthDerivative f D k).1` and the domain of f⁽ᵏ⁾
is `(nthDerivative f D k).2`, at any index, with D the slot's domain where
the symbol is written. A step citing a rule states an equation of functions,
`SameFunction`: its domains are equal by the lemma's second halves, and its
functions agree at each point by its first halves,
`⟨congrArg Prod.snd h, fun t _ => congrFun (congrArg Prod.fst h) t⟩`. A file
that writes the symbol imports its items module.

## Analysis

√x, π, ln, exp, sin and cos are Mathlib's `Real.sqrt`, `Real.pi`, `Real.log`,
`Real.exp`, `Real.sin` and `Real.cos`, and e is `Real.exp 1`; √x is
`Real.sqrt x` where the record bounds x at least 0, and otherwise the
complex power `(x : ℂ) ^ (1 / 2 : ℂ)`. A hypothesis that orders √A, or says
it is a side of an order, bounds A so (`statement_roots`), since only a real
number is ordered: Lean proves the complex root real exactly where A ≥ 0,
and then equal to `Real.sqrt A`. Their
arithmetic, √8 = 2√2 or sin(9π/4) = √2/2, is proved value by value as the
method table says, and an item
stated over ℂ cited at reals is read back in ℝ (each complex operation read
as the real one cast, as a citation is).
lim(n → ∞) x(n) = L is written out as its define says it, for all ε > 0 an N
past which |x(n) − L| < ε, and a series as the L its partial sums tend to;
[a, b] is `Set.Icc a b`.
Floor takes ℝ, as set.mm's does, and a term the theorem takes
the floor of is a real wherever it is written. A claim about natural numbers
inside a limit's proof is written in ℝ from the start.

A sum over a set given by a condition, Σ(p ∈ S) 1/p, is Mathlib's `∑ᶠ`, which
its cast tactics do not enter. `LeanBridges.Sums.rat_cast_finsum` and
`int_cast_finsum` take such a sum from ℚ or ℤ to ℝ, and `norm_cast` uses
them.

A line restated with a define's name written out, `W ≥ 0` from `Σ|a(k)| ≥ 0`
of W = Σ|a(k)|, has the name's equation put in the line and in the claim, and
the casts pushed in, so the two meet in the wider type.

## Fields

A notation's `lean-builds` field has one entry for each of its patterns, set
apart by ` ; `: what each hole takes, what it yields, and the Lean text.

```
lean-builds α, α → α: _1 + _2 ; α, α → α: _1 - _2
lean-builds α, α → α: _1 * _2 ; α≥ℚ, α≥ℚ → α≥ℚ: _1 / _2
lean-builds ℤ, ℤ → Prop: _1 ∣ _2
```

An entry may give the pattern a form for each type its holes take, set apart
by ` | `. The writer takes the form whose holes are of the terms' own types,
and failing that the first whose holes hold them, a number held in a fixed
hole of a wider type:

```
lean-builds ℤ, ℤ → ℤ: _1 % _2 | ℝ, ℝ → ℝ: LeanBridges.Divisibility.mod _1 _2
lean-builds α → α: abs _1 | ℂ → ℝ: ‖_1‖
lean-builds ℕ → Prop: Nat.Prime _1 | ℤ → Prop: Nat.Prime _1.toNat
```

set.mm's mod is of real numbers, a − b·⌊a/b⌋; Mathlib's `%` is of integers,
and the bridges define the other as set.mm does, with a lemma that the two
agree for a divisor not negative. |x| of a complex number is its norm. A
prime of the integers is a natural prime, as set.mm's ℙ is.

`α` is the formula's type and `α≥ℚ` that type raised to ℚ at least. An entry
`-` is a pattern the parser folds into another. An item's `lean-proof` field
has one Lean proof for each sentence it concludes, a term or `by …`. A record
the standard library proves on the page, in `corpus/stdlib/<subject>.proof`,
gives either a Mathlib proof, as any item does, or `on the page`, which
writes the page's proof in Lean, as `metamath-proof` does for the Metamath build. A library
function's definition says what the function is in Lean with `lean-builds`,
a template of the same form, beside `metamath-builds`:
`lean-builds ℤ, ℤ → ℕ: Int.gcd _1 _2`.

## What each method is

Each step is a `have` whose type is its claim. Tactics see every line above
them, as Mathlib's own proofs do.

No theorem is given more than Lean's default budget of 200,000 heartbeats.
A step proves what it can from the record, so a search is left only where
no line states the fact.

Where the record gives a step no way, the writer declines, and the theorem
is a gap: `parley build lean` lists it with the reason, and the build fails.
No proof is left to a general search tactic.

| method | Lean |
|---|---|
| a citation | the item's theorem at the citation's values, each hypothesis by the line the checker found it supplied by (`Cited::supplied`), the number-system fact of an item letter's binder among them, the line's fact met as Lean states it: casts taken across (ℚ to ℝ by ℚ's cast lemmas, a negated equation by `Rat.cast_inj.not`), a listed set's membership read as its equations, a number a step names put back by its own equation, a range crossing between `Finset` and `Set` by `Finset.mem_Icc`; a hypothesis whose set the citation gives as all of ℝ or a range is taken from its line all the same; `.mp` from the line the reading starts from, `.mpr` with the right side built from its parts (`Cited::unfolded`): each witness, and each fact by the line that states it, as Lean states the part; a define the step cites written out in the goal only where the checker read it out in the claim to meet the item (`Meeting::unfolded`), so a value that names it keeps it, `(s := s)`; a hypothesis met through a define as an identity, `rw [hD1, dist_comm C A]`, its equation and then each flip |
| obtain | `obtain ⟨k, …⟩ :=` the item's or the line's "there is"; a part the checker met otherwise than as written, or that Lean casts otherwise, is obtained under a name of its own and stated after as the page says it |
| exhibit | `⟨w, h⟩`, each fact of the values by the line the checker found it stated by (`Exhibit::shown`) |
| instantiate | the sentence the checker instantiated, at the values given, a letter given none at the block's letter, each guard and condition by the line the checker found it supplied by (`Instantiated::guards`, `Instantiated::conditions`); closed by the instance's meeting with the claim, or, where Lean states the two otherwise, by `linear_combination`, `linarith` or `exact` |
| algebra | `ring1`, or `ring_nf` where the checker read two terms as one that differ inside a function's argument or an exponent; each pair of values the record says the step took as one and its lines write apart is rewritten first, `rw [show f (n + 1 - 1) = f n by ring_nf]`, as the first step of `linear_combination`'s `norm`, or before `ring1` for an identity (`CheckedTheorem::equal_by_algebra`); a step joining finite sums gathers each side into one sum (`Finset.mul_sum`, `Finset.sum_add_distrib`, …) and compares them term by term; from cited lines, `linear_combination` with the multipliers the checker recorded (`CheckedTheorem::combinations`), each a page term written as Lean writes it; a disequality, by the rescaling recorded; a multiplier's divisor written as the product of the parts the step divides by; where the step divides by a term, `field`, after a fact `hz` for each part it divides by, proved from the line the checker found (`CheckedTheorem::cleared`), taken apart into its factors, a positive integer of letters alone by `positivity`; each fact written with its factors in the order `field` writes them back, which numbers the goal's parts as it first meets them, and turned from the page's order by `ring` where the two differ; every define the record lists for the reason written out (`defines_read`), one of a wider-typed value after `qify` or `rify` at its places, and only at the lines it cites and at its goal (`Proof::rewritten_at`), so a line it does not cite keeps its letters; at each place, only the defines its statement names or a define written out there brings in, then `push_cast` at each place that holds a cast or is given one by a define's value |
| arithmetic | by what the claim holds: `norm_num`; a factorial, `norm_num [Nat.factorial]`; a sum or product over a range of numerals, `decide`, or `field_simp; norm_cast` where it divides; a fraction denied to be a whole number, `rintro ⟨m, _, h⟩; field_simp at h; norm_cast at h; omega`; a binomial coefficient of numerals declines |
| real arithmetic | as the Metamath elaborator proves it (`reals`): each special value a `have` proved by its law, from the value the checker's decider works out (`methods::reals`, `methods::surds`): a root of a rational, its square part taken off (`Real.sqrt_mul`, `Real.sqrt_sq`); a quotient by a root, its divisor not 0 by its cofactor and the divisor times the value compared (`div_eq_iff`); a logarithm of q·eᵏ, its primes' (`Real.log_div`, `Real.log_mul`, `Real.log_pow`); an exponential of k + Σ nₚ·ln p (`Real.exp_add`, `Real.exp_nat_mul`, `Real.exp_log`); a sine or cosine of q·π, its whole turns, π and π/2 taken off and then the value Mathlib names; a power below 0, its value times the power above 0 being 1. An equation is then `linear_combination` of those facts and the multiples of (√p)² = p the sides differ by; a disequality, the difference times its cofactor a rational not 0, or of logarithms n times it ln r for r not 1; an order, `linarith only` over the difference's value and its sign as the decider shows it: a rational, ln r above 1 (`Real.log_pos`), or the bounds of its roots, π, e and logarithms (`Logarithms.log_above`, `Logarithms.log_below`) and of their products; a membership, the whole number; a link with letters, each part holding a letter an atom both sides share; a link of a chain in ℂ shown in ℝ and taken up by `exact_mod_cast` |
| transitivity | the links the checker placed (`CheckedTheorem::links`), each read the way the chain goes and from the side Lean states it, `.symm` of an equation it reads turned, joined by the lemma for each pair of relations (`le_trans`, `lt_of_le_of_lt`, `Eq.trans_le`, …), a chain going down taken up from its last link, a chain of equations the claim turns taken `.symm`; a chain of equations of things other than numbers, sets `A = B = C`, composed as it stands; a link in a narrower type taken up by `show … by exact_mod_cast`; `exact`, or `exact_mod_cast` where the claim is in another type; `linarith only` over the links where the checker met them only with identities dropped; a chain's link citing a define whose meeting the record says drops identity elements, the link's equation, shown from the define's by `simpa only` with each drop's identity law; a link citing a define the other way round from its equation, as the checker records (`ChainLink::define_facing`), proved from the define's equation by `.symm`, inside the `simpa` where it drops identity elements; a link of ℚ taken to ℝ as an order step's fact is |
| inequalities, rows | `linarith only` over the facts recorded in `orders`, or plain `linarith` where they are none; a disequality taken both ways split first by `Ne.lt_or_gt`; a `≠` a fact says, that fact (or `fun h => fact (by linarith only [h])` where Lean writes the two otherwise); one a `weakening` makes, `ne_of_lt`/`ne_of_gt`; a fact in a narrower type taken up by `show … by exact_mod_cast`, a claim in a narrower one proved in the wider and taken down; from ℚ to ℝ by the relation's lemma (`Rat.cast_le`, `Rat.cast_lt`, `Rat.cast_inj`) and `simp only` with ℚ's cast lemmas, which never goes through ℕ as `exact_mod_cast` does with a power of a numeral; `div_eq_mul_one_div` beside quotients the checker reads as one atom; a line stated under the claim's binders is read at them, `r1 x h_x`, and a bound the member implies is its guard; a define's equation in a wider type than every other fact is left out |
| antisymmetry | `le_antisymm` of the two lines in `antisymmetric` |
| restate | the line the checker found the claim in (`CheckedTheorem::restated`), a "for all" read at a block's letter with its `let` line as the guard (`ReadAt::opened_by`) |
| join | each part of the claim the line the checker found it in (`joined`), in `⟨…⟩` as the sentence joins them; a part Lean's types make true, `trivial`; a line Lean states under the claim's binders read at them |
| membership | a membership Lean's types give, `trivial`; one of ℕ₀ or ℕ, its bound by the said-once walk's reason, or beside a cited equation, the other side's bound carried along it (`le_of_le_of_eq`); a define's value, `rw [hD1]` and the value's bound; a function's value, its type applied to the point's membership; the other side of an equation put in ℕ₀ by the closure table, `Int.emod_nonneg` or `Nat.cast_nonneg`; an integer the cited lines give, as a witness |
| inspection | by the case recorded (`inspected`): one of a range, read from where the record places the membership (`OneOf::at`), its bounds worked out (`norm_num … at h; norm_cast at h; omega`); one of a listed set, its members' equations and `tauto`; nothing in ∅, `Set.notMem_empty`; a listed set's membership or size, `simp`; a set taken by a property from a listed set, `ext x; simp only […]; omega`, and its size, `rw [Set.ncard_eq_toFinset_card']; decide`; a set of things taken by a property from a listed set, member by member, as recorded, with `sep_insert_of` and `sep_insert_of_not`; a prime, `norm_num` |
| substitute | `Eq.subst` along the motive the checker's record gives, or `congrArg` of it for a side of the claim (**A substitution**); `exact` of the line where the record puts the equation at no place; rows one at a time |
| calculation | `calc`, each link by its reason; a link citing a line met as a cited hypothesis is (`said_proof`): turned, across casts, a congruence with its modulus; sides Lean writes alike, `rfl`; numerals alone, the line put in the goal and worked out; a chain worked in a wider type than its claim moves the goal there first, `qify` or `rify`, unless the claim is stated there already or the chain's counts are taken to integers after it |
| proof | `intro` |
| contradiction | `by_contra hS` where the supposition is the claim negated, `intro hS` where the claim is the supposition negated, the supposition ascribed or turned where Lean writes it otherwise |
| cases | `rcases` on the line that says "or"; on several lines, `rcases h1, h2 with ⟨_ \| _, _ \| _⟩`, whose goals come in the page's order, each case naming its assumptions by its own labels with `rename_i` |
| both directions | `constructor` |
| induction | from 0 over ℕ₀, Lean's induction; from 1 over ℕ, `Nat.le_induction`; on the parts of a finite set from ∅, `LeanBridges.Sets.subset_induction` |

A requires line is a `have` proved by its own reason, and a define is
`set m : ℝ := … with D1`. A define the statement is read with is written out
in Lean's statement and named again by `set` at the head of the proof.
A define whose value, with its defined names read out, is a number system,
`let W = ℤ` or `let W = V` for such a V, is written out wherever it stands
and named by no `set`: Lean holds ℤ as a type and not as a set, and a number
system has one Lean form. A value that is any other set, `{n ∈ ℤ : n > 0}`,
is a set as written.
A step the checker read at a member (`at_member`) opens the claim's one
binder, `intro k h_k`, and proves the body at k. Any other step claiming a
"for all" proves it whole: a `join` or `restate` by the line itself, `:= s1`.
An instantiation leaving a letter open gives it the claim's letter
(`Instantiated::at_claim`), and its guard is `h_k`.

A requires line of a step that says "for all x" is stated under the claim's
binders, `have r102_3 : ∀ x : ℚ, 0 ≤ s x`. Inside its step it is the fact
at the step's x, `r102_3 x`. It says nothing of a later step's x, which is
another letter.

A step or a calculation row a define proves is `simp only [hD]`, with
`push_cast; norm_num` after it where the checker met the two sides otherwise
than as written, or where Lean casts a set's letter and the sides are not
alike once it is read as its value. A function the header lets is put in
the same way, by its hypothesis, and in a claim "for all" by `intro j h_j;
simp only [hD1 j h]`, h as the record says (`define_domains`). A
define by cases is put at the case the checker took (`define_cases`):
`simp only [hD, ↓ite_eq_left h₁, ↓ite_eq_right h₂]`, each condition by the
line that says it, and used at the `if` before simp looks inside it, since
simp would otherwise close a condition such as `m + 1 = m + 1` to `True` and
the lemma would no longer meet it. `push_cast; norm_num` follows where the
case's value meets the other side otherwise than as written. A function the header lets by cases
on a domain is put at the argument the record places in the domain
(`define_domains`), `simp only [hD1 _ h, if_pos h₁]`. A condition a line
states in a narrower type than the claim's is restated in it: by
`exact_mod_cast` of the line, or, of numerals alone, by `norm_num`. A
definition read backwards is `(…).mpr w` alone where Lean states its left
side as it writes the claim. The comparison reads an integer's `toNat` of
naturals cast up as that natural; inside a witness's `refine` the claim is
the goal left open. A natural-number witness leaves that number in ℕ in the
goal, where the step's proof says it of its integer form: the proof is of
the claim at the named numbers, `named_claim`, and the goal follows by
`exact_mod_cast named_claim`.

## What a step rests on

A step's Lean proof rests only on what the checker lets the step rest on
(`rests_on`, `docs/CHECKER.md`), as its Metamath proof does
(`ELABORATION.md`, R1 and R2). Once the writer has written the proof of a
claim's sentence, of a requires line or of an obtain's source, it lists the
lines in scope the proof names: a hypothesis by its name, `s1_3a` or `hH4`,
or a sentence by its projection, `hA1.2`. Each must be a line the step or
the requires line names, the step's own line, one of the theorem's sorts,
or a line the record lists as rested on unnamed. A proof naming any other
line is a defect, and the theorem is not built: *step 3's Lean proof rests
on 1, which it does not name.*

The check reads the names the proof writes. A hypothesis a tactic only
works at, `h` of `rw [e] at h`, is used only once a term names it. A tactic
that reads the whole context, `positivity` or `omega`, is not looked into,
nor are a block's closing lines.

## How a block ends

A block, a part of one, or the theorem ends on its last step. Under a
`suffices` line that step is the line's justification, written as a step is
after the block that proves the goal. Lean's `suffices` tactic is not used.
Where that step
says what is owed as Lean writes both, its proof is the goal's: its `have`
goes, a term proves the goal by `exact`, and a block's tactics stand in its
place. Where the checker met them otherwise than as written (`ends_met`),
the step's name closes it by the one tactic that meeting gives, `⟨a, b⟩` for what is owed as an
"and" of its sentences and `trivial` for a part Lean's types make true. What a
block owes is the record's (`Owed::written`). An induction's part owes the
motive Lean makes at the start or at k + 1, the cast of the letter a cast of
that value, `↑(k + 1)`, with the binders its own lines introduce taken off.

A step written `contradicting N` closes on the two lines: the one that says
the other negated, applied to it, `exact h₁ h₂`, where the goal is False, and
`exact absurd h₂ h₁` in a case or a proof block whose assumption cannot hold.
A step shown impossible closes its block itself. A case that says it is the
claim closes by its assumption.

## The gate

- The eighth stage builds every Lean file afresh in memory and compares it
  with the file in the tree. `parley gate built`, which
  `scripts/precommit.sh` runs straight after `parley build all`, leaves it
  out, as that build has just written every file.
- The ninth runs `lake build` in `lean/` and says each error against the
  theorem, the step and the line of the proof file it was written for. It
  then reads back each statement Lean accepted, through lean4export: the
  statement does no arithmetic in a type that computes otherwise than the
  page does, a subtraction in ℕ or a division in ℤ, and it rests on no axiom
  beyond Lean's own (`propext`, `Classical.choice`, `Quot.sound`), so a `sorry` is
  red. Without Mathlib downloaded the stage is red and says how to get it.

## Evaluating without the gate

```
parley evaluate lean [<name> …]
```

asks Lean whether it accepts every file the build writes, or the named
theorems' and those they import, read in one run. It writes no proof file. It says each refusal
against the theorem, the step and the line of the proof file, and each
failure of the build (`Made::failures`): what the writer cannot write of a
theorem the checker accepts, and what is not built because of another
failure. It exits 1 where there is either. A file
in the tree that is not what a build makes ends it before Lean is run.

The bridges are compiled first. The files are then joined into one text, each
after those it imports, and one run of Lean reads it (`lean_joined`), because
Lean loads Mathlib each time it starts. A file that imports the whole of
Mathlib is read in a run of its own. The joined files share their imports, so
one that does not import what it uses is accepted here, and `lake build`
catches it. The command reads no statement back and does not ask what axioms
a proof rests on, as the ninth stage does.

`tests/invariance.rs` reads Lean the same way
(`a_proof_means_what_it_says_however_it_spells_it`): for each way of
rewriting the proofs that keeps what they say, it checks the corpus once,
builds both backends' files from that check, and asks that the Lean build
fail on nothing (`Made::failures`) and that Lean accept every file written
otherwise than the corpus's. It does this for the theorems the rewriting
reaches: those whose own lines it changed, or a line of their file outside
every theorem, and those that cite one. What such a file writes that
`lean/mathlib-modules.jsonl` does not have is asked of Lean once, and the
answer kept in `lean/.lake/modules-of/kept.jsonl`, which is not committed.
