# Elaborating the corpus

A readable proof becomes a Metamath proof that verifies. That is what the
elaborator in `src/elab/` does, and everything in this repository rests on it
working.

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
largest peak are each file's own, counted on its thread. What the checker decides of a
proof's shape, the block each step stands in and where each define is in
scope, the build is handed rather than working out again
(`checker::record::CheckedTheorem`). A
theorem is named in full, by its proof file and its own name:
`proofs/wiedijk/sqrt2-irrational/odd-square`. `parley gate` checks what was built, and
its second stage builds everything afresh in memory and compares it with the
files in the tree, so an elaborator broken while the built files are left
alone fails the gate. `parley evaluate metamath [<name>]` runs the verifier
alone, over every Metamath file in the tree, or the named theorem's and those
it includes. It reads the files as they are and writes nothing.
`parley evaluate lean [<name>]` asks Lean the same (`LEAN.md`).

The elaborator and the Lean writer use one strategy wherever their targets
allow it (`GOALS.md` decision 20). Where the Lean writer needs a fact the
elaborator proves for itself, such as a membership said once, 2^(p − 1) ∈
ℕ₀ from the requires line p − 1 ∈ ℕ₀, the fact belongs in the checker's
record. Neither backend re-derives it. A change to how the elaborator reads
or proves a kind of term is a change to the Lean writer's too, or a
difference `LEAN.md` explains.

Every theorem in `proofs/` elaborates, and `parley build metamath` writes one artifact
for each, one for the definitions, one for the library's own proofs, and one
for each proof worked out by hand: 99 in all. Nothing lists them: the build
reads the theorems off the proof files, and a file's path under
`corpus/elaboration/` is its name. `corpus/elaboration/proofs/wiedijk/bezout/bezout.mm` is the
theorem `proofs/wiedijk/bezout/bezout`, and a file citing it includes it by that path.
`corpus/elaboration/stdlib/` holds the library's side: `definitions.mm`, which the
elaborator writes, and `proved.mm`, written from `corpus/metamath-bridges/`, one text
file per group of proofs (`geometry.bridge`), and the only statement of what
it proves. Each lemma there is a proof worksheet: a step a line, naming the
lemma it applies, the steps it takes and the formula it proves, and what the
step substitutes is read off by matching, so a step is checked as it is read
and the proof is compressed only when `proved.mm` is written
(`src/proofs/worksheet.rs`). `src/proofs/comparison/` holds the hand elaborations kept for
comparison, each written to `corpus/elaboration/<name>.mm`.

Two things shape the whole design. A step is elaborated in deduction form, so
every line is an implication whose antecedent is the scope it sits in, and a
step's expansion is a function of the step *and of the scopes it sits inside*
rather than of the step alone. And the readable layer writes which side
condition a step needs but never how to prove it, so what the text leaves out
is settled from a declared list of library lemmas.

## How the elaborator is built

The elaborator is six parts, each given one thing and producing one thing.
The page's language is not one of the things any part may change: every
difference between how the page says something and how set.mm says it is
bridged on set.mm's side, and a proof reads as a mathematician writes it.

1. **Reading.** Given a line of the page and the notation records, it produces
   kernel terms, with each name the page uses standing for a kernel variable.
   The sections on names and on the statement a theorem becomes describe it.
2. **Scopes.** Given the blocks, hypotheses, cases and naming lines, it
   produces the context each line is proved under, carries a fact into an
   inner scope, and closes a block into the claim it owns. This is working in
   deduction form, and the section on scopes describes it.
3. **The matcher.** Given a lemma's statement, a claim, and the facts a step
   names, it produces what the lemma's variables stand for and the antecedents
   left to discharge. It matches modulo declared rules, each a set.mm
   theorem, as decision 5 of `GOALS.md` asks, and each application a step of
   the proof. Two things written differently are the same claim when they
   reach one standard form (`same` in `src/elab/matcher/`):
   - a one-way rule (`rules::STANDARD`) rewrites toward the side whose
     variables all appear on the other, which is what makes rewriting end
     and have one answer: `df-3or`, `df-ne`, the ℝ⁺ spellings, `rextru`;
   - a symmetric one (`rules.SYMMETRIC`: `eqcom`, and the commuting pairs)
     puts its two sides in a fixed order, read with the letters the
     statement binds as blanks;
   The facts at a scope are kept by that standard form too (`Facts`,
   `fact_key`), so `0 ≠ k`, `k ≠ 0` and `¬ k = 0` are one fact: every route
   asks `held`, which takes the fact with the wanted claim's standard form
   proved last and carries it to the spelling wanted by `same`, built at a
   frame of the fact's own scope. The key reads only the declared rules and
   the fixed order, not a defined name or a map at a value, which depend on
   the step;
   - a rule that asks something first (`exp0`, `nn0absid`, `rexss`) holds
     only where that is so, and is applied only where it closes a difference,
     with what it asks settled there;
   - a name a `define` introduced is what it names (`named_body`), where the
     proof being built may rest on the define, the one rule that is not a
     set.mm lemma: the define's own equation proves it;
   - a map applied to a value is its rule at that value (`applied_body`,
     `fvmptd3`), so a function a `define` introduced is evaluated where it
     is applied;
   - letters bound under other names are one claim by a renaming, and one
     class by `rules.CLASS_BOUND` (`cbvmptv`, `cbvrabv`, `cbvsumv`,
     `cbvprodv`).

   The walk proves it at the smallest places the two differ. A lemma whose
   conclusion, or the near side of a biconditional it states, does not match
   the claim as written is read through the same rules to fix its variables,
   proved at that, and carried to the claim; so is a definition unfolded, an
   `instantiate` and a corpus theorem cited (`fits_as`). As written is always
   tried first. The lemma's letters are read off the claim up to a renaming
   of its bound letters (`fit_read`, `respelt_as`): where the lemma binds one
   letter at two binders, as `count-shift` binds i on both sides, and the
   claim spells the two apart, the second is respelt as the first before the
   fit. Only a letter that appears nowhere in the binder's part is put there,
   so the respelt claim says what the claim says, and `same` carries the
   instance back to it.
4. **Rule tables.** Data, not code: which lemma lifts an equation through each
   constructor; which lemma carries a membership from one number system to
   another, or through an operation; what a closed numeral is; and the
   spellings, such as ε ∈ ℝ⁺ read as ε ∈ ℝ with ε > 0.
5. **The calculators.** `algebra`, `inequalities` and `arithmetic`: given a
   claim and the lines a step cites, each decides whether the claim follows
   and produces its proof. `METHODS.md` specifies each.
6. **The proof rules.** Given a finished step's proof and what the step names,
   it refuses a proof that rests on anything the step does not name, and a
   `requires` line whose proof does not come from its reason. Whether the
   step uses everything it names is the checker's to say. The section on
   provenance states the rules.

**The checker reads the page, and the elaborator builds what it read.**
`parley build metamath` runs the checker first (`checker::checked`). It reads the
corpus once and decides every question about the page: which sentence a
citation takes and under what binding, which memberships the page says
once, what each part of a block owes, and whether a step uses what it
names. It hands the build a `CheckedCorpus`: the corpus as read, the
grammar it read with, and a `CheckedTheorem` for each theorem. The build
refuses a theorem the checker reports anything in, with the checker's own
message, and otherwise elaborates it from the record (`GOALS.md` decision
19). What `src/elab/` keeps is set.mm's side: proving memberships and
sethood, standard-form lemma chains, the commuting set.mm's spellings need,
and a lemma's own bound letters. A step the checker accepts and the build
cannot prove is a fault in the build. It is reported as one ("the build
cannot yet prove this, which the checker accepts") and fixed in the build.
No theorem of the corpus is one.

The record holds the trees as well as the decisions. Every sentence of a
theorem's page the checker read is in `CheckedTheorem::page`, by line and
text, and every sentence of every item a citation may name is in
`CheckedTheorem::items`, read once with the item's own sorts. The build
takes each sentence from there and parses nothing; one the checker did not
read is a fault of the build. The checker also hands it, with the corpus,
every item's groups, the records' sorts and each proved theorem's statement
as a citation reads it (`LibraryReading`), and with each theorem the
definitions from outside it and those its statement is read with. Clippy
denies the parser's entry points, and the sort and library readers built on
them, inside `src/elab` (`clippy.toml`).

**Growth goes into the tables first.** A pilot that meets a new difference
between the page and set.mm adds a rule or a table entry. A new part is for a
new kind of reasoning that no part covers, and a special case written into a
part is what this shape exists to prevent.

**The families are what the corpus has needed, not a complete list.**
Twenty-three proofs are too few to know how many kinds of translation there
are. Each family is one table, so the next one is added in one place, and each
pilot is the test of whether the list still holds.

**What is true of the code today.** Each part is a module, and each is an
`impl` block on the one `Elaborator` in `src/elab/state.rs` (727 lines),
which holds the state they share:

| part | module | lines |
|---|---|---|
| the checker | `src/checker/` | 13,086 |
| the methods' procedures, which the checker runs | `src/methods/`, deciding in `field.rs`, `linear.rs` | 3,953 |
| reading | `src/elab/reading.rs` | 1,009 |
| scopes | `src/elab/scopes/` | 4,075 |
| the matcher | `src/elab/matcher/` | 9,289 |
| rule tables, as data | `src/rules.rs` | 1,230 |
| rule tables, read | `src/elab/tables/` | 3,239 |
| the calculators | `src/elab/calculators/`, `normal/` | 9,760 |
| the proof rules | `src/elab/provenance.rs` | 889 |
| what a cited item asks and gives, shared with the checker | `src/citing/` | 3,126 |

`src/citing/` depends on neither tool: the checker and the elaborator each
read a citation from the page and hand it the nodes, and it answers which
group of the item the citation takes, under what binding, and what the item
then asks (`asked`) or says there is (`obtained`).

What `src/elab/elaborate/` keeps (7,784 lines) is the step loop, the handler
for each kind of step, citing an item or a corpus theorem, the definition
readings, and writing the file. Each part changes the shared state only
through its own methods: the frames through the scopes (`frames_kept`,
`open_outermost`), what names stand for through reading (`names_kept`), what
a step's lines wrote through the tables (`writing`), and a step's proof
through the proof rules (`check_step`). Every table is in `src/rules.rs`.

The matcher compares through one standard form (above). What it keeps as
named operations, because none is a rewrite of one statement into another,
is ∃-introduction and elimination (`witnessed_at`, `introduced`,
`through_existential`, `by_lemmas`), a lemma's implicit substitution
(`instanced`, `substituted_slot`, `as_class`), taking one half of a
conjunction (`as_conjunct`), a lemma said of every such name
(`as_generalised`), a lemma at its own value (`at_its_own_value`), and
re-indexing a sum (`letters_apart`). `settle` searches no list of lemmas for
a side condition ("Facts the text never writes", below).

Measured on 2026-09-25, on the Python implementation the Rust one was ported
from line for line, every proof, the definitions and the planted cases
between them ran 1,271 of the 1,445 executable lines of its calculators. What none runs is a route declining, a refusal no
planted case reaches, and a case of a method no proof has needed yet
(`3 ≤ 3`).

### What the corpus asks of it

Measured again on 2026-09-25, after the refactor, over the 23 theorems and
the 37 planted elaborator cases, by recording each line of the eight modules
of the Python implementation as it first runs, what each route returns, and
every lemma in the expanded proofs. What the proofs are made of is a property
of the output, which the Rust implementation matched byte for byte; the line
counts are the Python modules'.

**The proofs are almost all translation.** The 23 proofs expand to 958,486
logical steps. 17,133 of them, under 2%, apply a lemma the page names. The
rest come from 244 set.mm lemmas in nine families (the one lemma added,
`bicomd`, turns `rexss` round in the infinitely-many-primes proof):

| family | share of those steps | lemmas |
|---|---|---|
| working in deduction form | 75.2% | 30 |
| rewriting equals inside a term | 8.7% | 49 |
| membership of a number system or of the sets | 7.7% | 38 |
| facts about particular numerals | 5.3% | 31 |
| the `algebra` calculator | 2.6% | 38 |
| the `inequalities` calculator | 0.3% | 23 |
| using and proving "for all" and "there is" | 0.2% | 10 |
| induction and cases | under 0.1% | 9 |
| spellings between set.mm and the page | under 0.1% | 14 |

**The code is load-bearing.** Of the 5,625 executable lines of the eight
modules, 87% run in some proof, 3% only in the planted cases, and 10% in
nothing, in scattered branches rather than whole functions:

| module | run in a proof | only in planted cases | in nothing |
|---|---|---|---|
| `reading.py` | 92.7% | 2.0% | 5.2% |
| `scopes.py` | 90.5% | 0.0% | 9.5% |
| `matcher.py` | 90.5% | 1.3% | 8.2% |
| `rules.py` | 100.0% | 0.0% | 0.0% |
| `tables.py` | 91.6% | 1.3% | 7.0% |
| `calculators.py` | 87.1% | 0.9% | 12.0% |
| `provenance.py` | 82.1% | 5.8% | 12.0% |
| `elaborate.py` | 78.5% | 7.7% | 13.8% |

**It does not search.** A side condition `settle` answers is a fact in hand,
one structure gives (a conjunction split, a membership carried between number
systems or through an operation, a digit, sethood), one the checker's record
places, or one set.mm words otherwise, by the one lemma `rules::PHRASINGS`
names for that wording. Of the
items whose metamath-proof names several lemmas, only `def:stdlib/sets/set-builder`
names two, and `elrab` fitted all ten times.

**What comparing through one standard form changed.** Four of the thirty
elaborated files: the ten-power congruence, √2's irrationality and the
intermediate value theorem take the same lemmas in another order, and the
infinitely-many-primes proof applies `rexss` where the two statements differ
rather than searching the declared equivalences for it. The largest grew by
0.7%; every one verifies, and none states an axiom.

## The statement a theorem becomes

Hypotheses are conjoined into an antecedent. `thm:proofs/wiedijk/sqrt2-irrational/odd-square` —

```
theorem odd-square
  let n ∈ ℤ                                                           (H1)
  assume n is odd                                                     (H2)
  then n² is odd
```

becomes

```
$p |- ( ( A e. ZZ /\ -. 2 || A ) -> -. 2 || ( A ^ 2 ) )
```

and not the obvious reading, with each hypothesis a `$e` statement of its own
and the conclusion standing alone. That form verifies but cannot be cited: a
Metamath essential hypothesis has to be discharged by a proved statement, and
a step citing the theorem from inside a `contradiction`, `cases` or `obtain`
block has nothing proved to discharge it with — every line there is an
implication out of a supposition.

So the form is decided by where the theorem may be used, which the theorem
itself cannot know. Every theorem gets the same one.

A step citing a theorem this corpus proves conjoins what the step supplies for
its hypotheses and applies it with `syl` to its whole conclusion. A step may
claim one sentence of a conclusion that says several — `intermediate-value`
cites `thm:proofs/wiedijk/triangle-inequality/abs-bounds` for `x ≤ |x|` alone — and that sentence is taken out of
the whole. The conclusion is read in the sorts the cited theorem's own
hypotheses state, since `|x|` is absolute value only where x is a number.
What the cited label proves is its conclusion over its own bound letters,
and a claim that says it over others is reached by renaming the two apart
(`renaming_apart`), never by taking the claim for the conclusion: the
harmonic series cites `harmonic-unbounded` for "there is N ∈ ℕ with
Σ(k = 1 to N) 1/k > B", whose letters the citing proof may spell
differently.

**A group is a structure the page never writes.** `let G be a finite group
with operation · and identity e` is set.mm's `W e. Grp` for a class W, with
`( Base ` W ) e. Fin` conjoined where the group is finite. G names
`( Base ` W )` and e names `( 0g ` W )`. The notations that need the group's
operation, inverse, subgroups or cosets write `@op`, `@inv`, `@subgroups` and
`@lsm` in their metamath-proofs, and `Reading.pattern` fills them from the names the
`let` line gave, so `a·b` is `( a ( +g ` W ) b )` and `gH` is
`( { g } ( LSSum ` W ) H )`. A notation that needs a group where no `let`
line gives one is a defect at the line writing it. `assume H is a subgroup
of G` introduces H as a `let` would, with a class variable of its own, and
is a sort: a step may rest on it uncited, as a lemma asking that H be a set
does.

## Scopes

All the block forms widen the antecedent by what they assume and close with
one lemma:

| block | closes with |
|---|---|
| `obtain` | `rexlimdva`, indexed by how many names it introduces |
| `contradiction` | `pm2.65d` |
| `proof` | `ex` |
| `induction` | `nnindd` or `nn0indd`, then `ralrimiva` |
| `cases` | `mpjaodan` |
| `both directions` | `impbida` |

`both directions` is a `cases` of two parts that close differently: each
direction is entered and left as a case is, over its assumption, the first
giving ( ( scope ∧ A ) → B ) and the second ( ( scope ∧ B ) → A ), and
`impbida` joins them into A ↔ B.

`cases` differs in one way: it opens a scope for each of its parts rather than
one for all its children, so the scope changes between siblings and not only
on the way in and out. An `obtain` inside a case is discharged where that case
ends, since `mpjaodan` wants each case over the scope the case opened: the
first case of `intermediate-value` obtains δ and then x₁. More than two cases
follow the disjunction the block cites, which is built from the left:
`jaodan` makes one case of the first two, over their disjunction, and
`mpjaodan` closes on the last. The cases must be that disjunction's, in its
order.

An `obtain` of two names at once is `rexlimdvva` — one lemma, not two nested
discharges. set.mm has no such lemma for three, so an `obtain` of three names
or more holds their memberships joined from the left, ((x ∈ A ∧ y ∈ B) ∧
z ∈ C), and discharges the last name at a time, regrouped by `anassrs` and
taken away by `rexlimdva`, until two are left for `rexlimdvva`; the page
writes `obtain k, m, n` in one line whatever the count. The existential the kernel supplies carries the kernel's own bound
variable, so every obtain alpha-converts it with `cbvrexv` to the name the text
uses. Two obtains from one definition in nested scopes make that compulsory
rather than cosmetic: the second scope's antecedent already carries the first
name free.

An `obtain` that renames — `even` says there is k, the proof obtains r —
gives the name a letter of its own rather than the one the existential binds,
by the same respelling: holding k's letter, r would be captured by a later
"there is k". And a step claiming a definition's "there is" itself, from a
line saying its left side, unfolds that line (`unfolded`) as the obtain would;
a definition reaches a claim by a witness (`conclude`) only where the claim is
its left side, which is never a "there is".

An obtained name may stand for the very letter the goal binds. `obtain N:
thm:archimedean x := ε/2` at step 3.1 of the triangular reciprocals takes N as
the letter the item's "there is N" binds, inside a block claiming "there exists
N ∈ ℕ such that …", and
`rexlimdva` keeps the obtained letter out of the goal. The goal is renamed
apart for the discharge and renamed back afterwards, which says nothing new:
the two are one claim with different bound letters.

A `proof` block gives back everything it took — `ex` for what it supposed,
then one `ralrimiva` per name it fixed, innermost first; one that lets no
name gives back only the `ex`.

A step the checker read at a member (`CheckedTheorem::at_member`; `SYNTAX.md`,
a step said of every member) is the one-step block it abbreviates, built
without one (`by_method_written`): the member is fixed in a frame of its
own (`for_every`), the page's letter bound to it while the step and its
requires lines are proved, and the claim generalised. The member takes the
claim's own letter where neither the scope nor a name holds it, and a spare
otherwise, renamed back after. Either is `reserved`, so no later step is handed
it as a letter nothing holds. An instantiation leaving a letter open gives it
the member (`Instantiated::at_claim`). A definition the step cites unfolds the member's
membership as it would a cited line (`member`), and so does one a requires
line cites: a requires line naming a definition stated as a biconditional is
read as a step citing it is (`reading`, `trying`), from the lines the
requires line cites rather than the step's.

**Where a step is proved is not always where the text puts it.** A kernel
disjointness condition can make a step's expansion illegal under the antecedent
the readable proof states it under while the same step is provable one scope
out. `fsump1` forbids its summation variable in the antecedent, and
`sum-formula`'s induction hypothesis is an equation between sums, so it holds
that variable; step 1.3 is written in the step part, under the hypothesis,
and cannot be proved there.

`allowed` picks the innermost frame the lemma's disjointness conditions permit,
before anything is built, and `carry` brings the result back in with `adantr`.
Each frame keeps the facts known at it — what had been proved under it when
an inner frame opened, the lines written since it opened included — because
a hoisted step is proved from those rather than from the innermost ones, and
that holds for the lines the step cites as well: a line proved inside the
frame is not offered to a lemma proved outside it (`with_cited`). Its proof
states it under the inner scope, and handed to the lemma it is a proof of
another statement, which the verifier would refuse.

An outer frame knows less than the step does, so two things keep a lemma in
the innermost frame where they can:

- where an inner scope spells the claim's own bound letter, the lemma is
  first proved in the innermost frame over a letter nothing holds and renamed
  back (`over_other_letters`), and the outer frame is taken only if that does
  not reach the claim. Cauchy–Schwarz's Σ(k = 1 to n) a(k)·b(k) = Σ(k = 1 to
  n) 0, under the case Σ(k = 1 to n) a(k)² = 0, is `sumeq2dv` over another
  letter and `cbvsumv`;
- an antecedent the outer frame cannot settle may be one an inner assumption
  gives, as that case gives `fsum00` its sum equal to 0: what is built so far
  is carried in, and that antecedent and the rest are discharged in the
  innermost frame (`apply_lemma`).

The binomial theorem's induction step states its sum algebra as a theorem of
its own, `binomial-step`, where no hypothesis in scope names the sum's index.
The readable order is still
correct — the reader needs the step where it stands — so what moves is the
elaborator's order and not the author's.

Which letter a statement binds is no part of what it says, and a lemma's
disjointness conditions are about letters, so the letters a lemma keeps apart
from its scope are chosen by one rule rather than searched for. A hypothesis
saying Σ(k = 1 to n) … → 1 as n → ∞ binds k and n in the theorem's own scope,
and `sersumlim`, which `def:stdlib/calculus/series-sum`'s metamath-proof names, keeps both
apart from any scope it is used under; `gpartsfin`, which
`mun:stdlib/counting/parts-finite`'s metamath-proof names, keeps its y apart from a scope
that may itself say "for all Y ∈ K", binding the same letter. So:

- every letter the lemma binds and keeps apart from its scope, or from
  another of its letters the claim has fixed, and the claim does not fix, is
  given one nothing in the proof holds, whether or not a frame spells the
  lemma's own, and never the one a cited line happens to bind
  (`letters_unheld`). A lemma about a product may keep its hypothesis's x
  apart from the product's k; a step that fixes k as r, citing a line "for
  all r ∈ S", would otherwise hand x the same r. What the lemma's other variables stand for is
  still read off the lines, fitted with the fresh letters left open
  (`fit_respelt`). The rule applies where it is redundant too: a lemma whose
  own letter nothing spells still takes a fresh one, so no step depends on
  which letter a line happened to bind;
- a fact answers a claim that says the same over other bound letters,
  whatever the binder — a "for all", a "there is", a union, a map, a
  set-builder or a sum — and however deep it stands. Every letter the fact
  binds is moved to one nothing holds, and renamed from there to the
  claim's (`renaming_apart`), so no letter is caught on the way; a renamed
  part is carried up through each constructor above it by the closed lemma
  for that place (`rules::RENAMED`, `rules::PREDICATE_LIFT`), and a class
  renamed by the lemma for its binder (`rules::CLASS_BOUND`);
- the claim's own bound letters are moved to such letters, the claim proved
  over them, and `respelt` carries it back (`over_other_letters`);
- a definition's lemma in deduction form is unfolded at the innermost scope
  its disjointness conditions allow (`allowed`, as for any lemma applied)
  and carried in; where none does, the letters it keeps apart from its scope
  and the scope spells are moved to letters nothing holds, the lemma applied
  over them, and the side the step holds renamed to them, closed
  (`unfolding`);
- a change carried under a binder whose letter the scope spells — a "for
  every", a "there is", a set-builder or a sum — is carried over a letter
  nothing holds: both sides' letter is moved there, closed, the change
  carried, and the result moved back (`over_spare_letter`), since the lemma
  that carries it keeps its letter apart from the scope;
- a "for all" the elaborator generalises itself is proved over a spare
  letter where the scope spells its own, and `cbvralvw` renames it back
  (`for_every`);
- the hypothesis the lemma then asks for, spelt over the new letters, is the
  scope's own spelt over the old, and where one binder sits inside another,
  as a sum inside a sequence, the inner is renamed first and carried up
  through the outer (`class_renamed_within`);
- a value is put under a lemma's binder by one rule (`put_apart`): each
  letter a binder binds that a value spells, or that the lemma keeps apart,
  moves to a letter nothing holds, the same way across the lemma's
  hypotheses and statement, as a set variable is one variable throughout a
  theorem, and the values go in at once, so a value's own letter does not
  move. A definition's lemma unfolded, a cited theorem read again with its
  values as classes, a fill's own letters and a map's rule each take it;
- a map's rule read at a value that spells the rule's own bound letters,
  bound there or not, is read in a second spelling of them, fixed once per
  map, every letter but the map's own moved apart (`rule_apart`,
  `put_apart`), and the value taken from the map over that spelling,
  shown the same map closed (`class_alpha`, `mpteq12i`). Schröder–Bernstein
  reads M at C, and C written out is a union over sets whose condition is
  M's rule, so a map over its own letter would stand in the proof, which no
  lemma for maps may rewrite: they keep the letter apart from the domain;
- a value a reading wrote out, where written out it would sit under a
  binder of one of its own letters, is put back as the line writes it
  (`refolded`), so `A ∖ M(C) ∈ D` is taken into D's condition with M(C)
  folded;
- a "for all" whose body changes only for a member of its domain, as
  h(e) is h's rule only for e ∈ A, is carried with the member in scope
  (`ralbidva`), over a spare where the scope spells its letter
  (`under_member`).

`tests/elaborator/bound-names.proof` holds a proof of each shape but the
last three, which `proofs/wiedijk/schroeder-bernstein.proof` is the proof of.

This is the only rule anywhere in the expansion that is about *where* a step
may be emitted rather than about which lemma it emits.

**What a scope owns, in the code.** `src/elab/scopes/` keeps the frames, and
nothing outside it pushes or drops one: a route that widens the scope for a
moment — a binder's membership while `settle` proves a universal, each side of
an `inequalities` split — opens it inside `frames_kept`, which gives the frames
back when the route ends. An `obtain` is a scope too, of another shape: it
pushes no block, and hands the step loop a closer, a function that discharges
its existential around whatever proof it is given. The closers form a stack
beside the blocks, and a block spends the ones raised inside it when it
closes.

A block gives back its frames, the names it bound and the letters they took.
It does not give back `sets`, what each name was let into: a name fixed or
obtained inside a block keeps its set after the block closes. No proof reads
one there, because the name is no longer bound, and this is recorded as found
rather than relied on.

## What each step becomes

**`obtain`** is not a step. There is no kernel move that hands you a name.
Everything below is proved out of the obtained facts conjoined onto the
antecedent, and the existential is discharged at the end. The obtained claim
is taken apart as deep as the sentences its line writes, as any line saying
several things is, so each sentence is a fact a later step cites on its own:
the angle sum's parallel says eight. A point obtained is a point as `let A be
a point` says it is: what it is in is a sort, which a step rests on without
citing the line, and the checker refuses a citation made only for it. So is
a function obtained, f from "there is f : X → Y with …", as `let f : X → Y`
says it: it is held as a member of the functions from X to Y, and a step
asking f : X → Y has it by `elmapi`. A number obtained in a number system
has its membership said once, by the obtain (`READERS.md`), and a step uses
it without citing the obtain for it. So one readable step
changes which lemma every step after it uses, and an elaborator cannot expand
a step in isolation and concatenate the results.

An `obtain` from a library item reads the item's existential in the item's
own names, and says it at the step by what the step's lines fix of them
(`item_sentence_here`): each letter the citation writes or a hypothesis
matched against a cited line binds is what it stands for, and a function
letter is its rule where the item applies it. `convergent-bounded` cited
from a line saying the partial sums of 1/k tend to L obtains B with every
partial sum at most B (the harmonic series, step 1.2).

An `obtain` from a definition obtains the existence its claim states
(`existence_claimed`): `a ∈ G. Y = aH.` obtaining a is there is a ∈ G with
Y = aH, each membership sentence giving a name's domain, over letters
nothing else holds. That is reached as a step claiming it would reach it
(`one_unfolded`): the definition is read from the lines the step cites, a
define's name read as what it names, whether the definition's right side is
the "there is", as `even`'s is, or holds it inside, as `part-builder`'s P(u)
does. Where nothing reaches it the step is a defect naming the existence. A
lemma binding its letter on both sides, as `eliun` does in the union and in
the existence, keeps the letter the step's term fixes, and `bridging`
carries the existence to the obtain's own.

**`substitute`** walks the line it rewrites and the claim together from the
root (`congruence`, over the cited equation and nothing else) and emits one
congruence lemma for each operation where the two differ beneath it. The
base of a power is the first argument of `^`, so `oveq1`; the exponent would
be `oveq2`, and inside a function application `fveq2`. Where a part of one is
a side of the equation and the other has the other side there, the equation
is the proof of that part. So the claim may put one side for the other at
every place it stands or at some, as a reader may: `substitute p = p + 0
(line 6.1.1) into line 6.1.3` takes a(p) ≤ a(p) to a(p) ≤ a(p + 0). Nothing
is searched for; the trees decide. The sentence the walk starts from, and
what it makes, the claim, turned or in its other form, are the checker's
(`CheckedTheorem::substituted`); a place where the two differ is the
equation put there, or a distance with its points the other way round, as
the record also places them (`Substituted::put`, `place_flips`). A
substitute's rows are walked each against the row above, both written on
the page. It takes a target — `into line 1`
replaces a subterm of a cited line rather than of the step's own claim, and
the claim is the default rather than the only choice; with no target, the
claim's two sides are the two walked.

**`substitute line L`**, with no equation written, takes the equation from
line L. Where the line says several equations, the one used is the one the
checker recorded (`Substituted::from`), where the line says it. It is then
walked as above.

A claim may hold its variable in several places at once, so the congruence
machinery changes more than one operand at a time: `eqeq12d` and `oveq12d`
where `eqeq1d` and `oveq1d` change one. A quantifier's domain and body may
change together, as `for all x ∈ aH, xH ⊆ aH` does at a := b, and
`raleqbidv` carries both.

**`calculation`** folds a chain of n relations into n−1 transitivity steps.
The lemma is chosen by the pair of relations either side of each join rather
than fixed for the chain, since a chain may fold equalities into a `≤`. In
deduction form each is the `d`-suffixed variant. Two order links in a row
fold by `letrd`, `lttrd`, `ltletrd` or `lelttrd` (`rules::ORDER_FOLDING`),
which ask that the three terms be real, settled as any membership a step
needs.

**A chain line with its own reason** is proved as the step it stands for.
The elaborator builds the one-line step "the term above relates to this
term", with that reason and the calculation's requires lines (`as_a_step`),
and its proof is the link (`link_held`). On a chain going down, an equation
the step proves the other way round is turned by `eqcomd`.

**`substitute` with rows** proves its first row from the line it cites
(`said_by`). Each row after it is reached in three moves
(`substitute_by_rows`):

- the row's reason proves "was = now" as a one-line step;
- `congruence` walks the row above and this row together, as a one-line
  `substitute` does, putting the equation in at each place they differ;
- `mpbid` carries the row above to this one.

The last row is the claim, and `same` carries it to the claim as written.

**`join`** is `jca`, and it pairs its cited lines by what they claim rather
than by the order the line lists them, because the readable order is the order
they were derived and the conclusion's order is the theorem's.

**A chain of equations** is its links joined from the left, the claim
`a = b. b = c.`, and a line claiming one is taken apart as deep as its
links, each counted as a sentence (`written_parts`). The equation between
terms that are not neighbours is proved from the line's own proof: `simpld`
and `simprd` take out the links and `eqtrd` joins them (`know_chains`). So a
step citing the line for a = c rests on that line and not on the lines that
gave its links.

**A step `contradicting` a line** is what closes a `contradiction`:
`pm2.21dd` takes the step's line and the line it names to the block's claim,
and `pm2.65d` drops the supposition. Ending a case, it takes the two to the
formula every case claims, so a case that cannot occur needs no step of its
own to reach that formula. A join of one line is that line, and the line must
be what the step claims. A case whose assumption line says `, which is the
claim` has no steps; what it gives the block is its assumption, under the
case's own scope, and the elaborator requires that to be the block's claim.

**`exhibit`, and a definition used to conclude an existence claim,** are
`rspcev`: restricted existential introduction. The witness comes either from a
cited line, which determines it, or from the `requires` lines that name it.
The membership those lines carry is exactly `rspcev`'s side condition.
`rspcev` keeps its bound letter out of the witness, and a witness obtained
from a line binding the same name is that letter; the claim is then exhibited
over a letter nothing holds and renamed to the claim's own.

The witnesses for both are the values the checker's reading of the step gave
the letters the claim binds (`CheckedTheorem::exhibited` for an exhibit,
`Cited::bound` for a definition concluded or a "there is" a cited item asks),
however many the claim quantifies over; the build searches for none. A
definition concluded is its right side proved as `exhibit` proves one and
folded, its bound names given letters nothing holds and the subject does not
spell (`unheld`) before it is read.
The introduction is built from the innermost quantifier out. The witness is read against the whole of what the
claim asks of it, the body and then that it is in the domain, with a defined
function applied read as its rule on both sides alike, so a line saying
either names it: `there is a ∈ G with gH = aH` takes g from g ∈ G, and its
body at g, a term equal to itself, is `settle`'s by `eqidd`. The body is
read first within each line, since `k ∈ ℕ` fits any line saying some term is
a natural number: `a/k ∈ ℕ`, cited for `there is k ∈ ℕ with a/k ∈ ℕ, …`,
names k by the body, never a/k by the domain. An equation
names its witness read either way round, as `g·e = g` does for g = g·h. A witness is taken from the lines a step cites and
never searched for among the facts in scope, so this runs only where a step is
there to have cited one. The one exception is an equation of the body one side
of which names no witness, which names them itself: it is the same on both
sides once they are read off the other, and needs no line (`An identity
element left out`, below).

**`induction`** is one lemma whose two hypotheses are the two parts the text
writes. The `base` part stands under the block's scope. The `step` part opens
a scope of its own, as a `case` does (`enter_induction_part`): its `let`
fixes the claim's letter as a `proof` block does, and its induction hypothesis is the
claim's statement at that letter, so its last step is proved under `((ph ∧ k
∈ X) ∧ P(k))`, which is the antecedent `nn0indd` asks its step under, and
nothing is turned round. `INDUCTION` chooses `nnindd` or `nn0indd` by the set
the claim says "for all k ∈ X" of. Each part ends on its instance, which the
page may write over other bound letters or without an identity element it has
(`reached`).

The claim's statement has to be abstracted over the letter, which the text
never does: the lemma wants it general, at the base, at the step part's
letter, at its successor, and at the claim's own letter. The elaborator reads
the statement with the letter rebound to a variable of the kernel and ties
each instance to the general one by congruence. It reads the statement once
when the block opens and the block keeps the letters that reading bound, so
the hypothesis the step part lays down and the instance the close asks for
are one formula. The lemma is applied at the claim's own letter, which
`nn0indd` keeps apart only from its x, and `ralrimiva` gives "for all k ∈ X"
as the claim writes it. Every other method consumes a claim whole; this one
takes one apart and rebuilds it.

**A naming line**, a theorem's `let x₁ = …` or a file's `define T(k) := …`,
introduces a name and the equation saying what it is, as a textbook's "let
x₁ = min(b, c + δ/2)" does; the two words are elaborated alike, and differ
only in where the name may be used (`SYNTAX.md`). The steps after it are about
the name. It is taken the way an `obtain` is: `elisset` gives `∃x x = E` once E
is a set (`rules.SETHOOD`), the scope is widened by `x = E`, and `exlimdv`
discharges it where the scope ends (`scopes.define`). The variable is a spare,
never the name's own letter, which keeps Cantor's defined B apart from the B
its conclusion binds. A body naming an earlier define is held as written, so
a step citing the later define rests on the earlier one only where it reads
that name too: F(a) = f(a) + g(a), by the define of F, needs nothing of what g
is.

A let that says its name is a kind of number, `let m = gcd(s, w), a natural
number (D1)`, has its reason proved as the requires line `gcd(s, w) ∈ ℕ` of
the step below it would be (`as_a_step`), under the scope the let has just
widened; where the let's body was read with its bound letters apart, `same`
carries the reason's fact to it. `eqeltrd` turns that and the equation into
`m ∈ ℕ` (`scopes.kind_shown`), sealed as the let's label. The name then joins
`sets` as a letter `let m ∈ ℕ` puts there, so `introduced_membership` offers
it to every step below without a citation; and the let's line becomes the
equation and the membership joined by `jca`, held as a fact so that each
scope opened below carries it, so a step citing the let reads the membership
as it reads the equation, written out where it writes the name out.

A lemma speaks of the body and a line of the name, and the standard form
reads the name as the body wherever two things are compared (`named_body`),
so the matcher meets the two as it meets `k · 2` and `2 · k`: every route
that fits a lemma matches as written and then in standard form, and `same`
carries the lemma's instance to the line through the equation. Nothing
rewrites a claim itself, so a calculator still sees x₁ as a name.

A define's body binds letters of its own, spare ones (`apart`), so a claim
that names it and a lemma that writes it out spell one set over two letters:
`d := |{i ∈ {1, …, n} : x = v(i − 1)}|` is held over q. Two things make the
two meet. The lemma's letters are read off the claim up to that renaming
(`fit_read`, above). And `same` counts as bound every letter the two sides
bind with their defined names written out (`read_out`), not only the letters
they write: the standard form orders an equation with its bound letters read
as blanks, so a body's letter read as a name would put `x = v(q − 1)` in a
different order from the page's `x = v(i − 1)`, and the two would differ by
more than their letters.

A define names a thing: a number, a set or a map. One whose body is a
statement is a defect where it is written, since there is nothing for the
name to be equal to. A function's define does too: each of its values is a
thing, so Q(x) = x < 1 is the same defect.

A define of a phrase is the one whose meaning is a statement, and it names
no thing: wherever its phrase stands the build reads the meaning, each slot
put in its place, and the meaning's own bound letters kept apart from what
is put there and from every name the proof holds, as the s of upper bound
is where the file defines s(a) (`Elaborator::phrase_written_out`). So set.mm
never sees the phrase. A message saying a term back says the phrase where
the term is its meaning (`phrase_targets`). Its definition item's lemma is
`biid`, as the database's definitions whose notation is the formula they
define are.

A define is not a sort: a step that uses what it says cites it (`SYNTAX.md`),
and R1 refuses one that rests on a define it does not cite. The standard form
reads a name as its body only where the proof being built may rest on the
define (`may_read`), the same limit the search's facts are under
(`resting`). Read wherever the define is in scope, a name would be written out
and folded back in a step that never uses what it names, and the step would
rest on a define it has no reason to cite: x₁ ∈ S, from the define of S, would
rest on the define of x₁ through x₁ ∈ [a, b] written out and back. A define
inside a block is the block's own, as its openers are (`named`).

A step may also cite a define as its head, `D2, from 4.1` (`by_define`). One
side of its equation is read once as the define says, by the define's own
equation or `fvmptd3`, as the standard form reads it. Where that is a rule by
cases, each case is taken by `iftrue` where `settle` finds its condition among
what the step names, or by `iffalse` where it finds the negation. `same`
carries what is left to the other side, and `eqtrd` joins them.

**A definition is a theorem, not a replacement.** `def:stdlib/divisibility/odd`'s metamath-proof gives `2 ∥ n`
negated, so unfolding it is citing a set.mm theorem — it costs a step and it
can fail, where a definitional replacement could not.

A definition is read whichever of three ways the claim asks for: it may reach
an existence claim by supplying a witness, be read right to left from lines the
step already holds, or be unfolded left to right and taken apart. Which one
applies is settled by what the lemma states and what the step claims, not by
how the readable right side is phrased. A definition reaching its left side
from a line that states the existence itself — `g ∈ ⋃(Y ∈ K) Y` from
`there is Y ∈ K with g ∈ Y` — is read right to left as any other is, and
one reached from lines naming the witness takes the witness route; which of
the two is decided once, by whether a cited line states the existence
(`reading`). A definition stated in clauses names one theorem per clause, as
`def:stdlib/numbers/abs` names `absid, absnid`.

**The kernel writes equations the other way round.** `odd2np1` writes
`( 2 x. n ) + 1 = N` where the corpus writes `n = 2k + 1`, and `divides` does
the same. Each use pays a flip and a commutation — `eqcomd` and `mulcomd` —
that appear nowhere in the readable proof. Its record's `metamath-reads` says
`turned` (`DATABASE.md`).

## Names

A name a proof introduces becomes a variable of the kernel, and it cannot be
one a notation's own metamath-builds binds, nor a letter the proof writes as a name: a
binder takes its own letter where it can, so the binomial proof's
`Σ(k = 0 to m)` is over k, and a spare handed out as k before that sum is read
would be one variable for two things.

The kernel has to see two names where the text writes one — `prime-above`
obtains a p and concludes that there is a p. Three places choose a variable and
all three must agree: what an `obtain` introduces, what a `proof` block fixes, and what
a claim quantifies over. A binder's name may also be one set.mm declares as a
class, as Cantor's `B` is, and then no letter will do.

set.mm has 26 lettered setvars, and a letter the proof writes is never handed
out as a spare. Lagrange's theorem writes fifteen, fixes some twenty names in
its blocks, and takes one more for each `obtain` from an item, so
`SPARE_VARS` goes on into set.mm's primed and double-primed setvars, a′, a″
and the rest, which no reader writes. They come after every letter, so a
proof that does not use up the letters never reaches them.

Block scope is a snapshot. A block records the names before it opens anything
and gives them back where it gives back its frames — in `close_block`, and in
`enter_case`, which resets a `cases` block between its parts. A `define` is
read where it stands rather than all of them at the top, which is what lets
`subsets` write `let U = 𝒫(X ∖ {a})` eighteen columns in, with `X` from a
`proof` block and `a` from an `obtain`. A define written in a case is read once the
case is entered, under its assumption, so the case owns it and the next case
starts without it: Cauchy–Schwarz names A, B and C only in its third case,
where Σ(k = 1 to n) a(k)² > 0.

**A defined function is a map and its equation.** `let S(m) = Σ(j = 1 to
m) j, for m ∈ ℕ` is read as the map sending each m ∈ ℕ to that sum, which
is what set.mm has a function be, and the line gives it a name and an equation
as it gives any define. `S(n)` is the map applied to n: the calculators see it
as one atom, and the standard form reads it as the rule at n wherever two
things are compared (`applied_body`), proved by `fvmptd3` once the name is
carried to its map by `fveq1d`. `fvmptd` would take the define's equation at
once, but it forbids the map's letter in the scope, and the scope holds that
very equation. What the rule asks, that n is in the domain, is the step's to
supply in a `requires` line.

A define of two arguments, `define G(a, n) := Σ(j = 0 to n) a^j, for a ∈ ℝ, n ∈
ℕ₀`, is the map of two, set.mm's `( x ∈ A, y ∈ B ↦ C )` (`cmpo`, the notation
`map-of-two`), and G(a, n) is set.mm's `( a G n )`. The standard form reads
it as the rule at a and n (`applied_body_of_two`), and `ovmpoga` proves that,
for the same reason `fvmptd3` is used and not `fvmptd`: it asks nothing of
the scope, which holds the define's own equation. Its tie, the rule at the
two letters equal to the rule at the two values, is proved one letter at a
time and joined by `sylan9eq`. A value that spells a letter the rule binds is
not read, since it would be captured. The map is a set by `mpoexga`.

A define with a parameter also says what its function is on: `let t(c) =
g·c, for c ∈ H` cited for `t is a function on H` is read as the map being a
function on its domain, which it is where each value its rule gives is a set
(`mptfng`), settled as any sethood is, and carried from the map to the name
by the define's equation (`fneq1d`). A `requires` line resting `from` the
define alone is proved the same way (`define_on`). The domain is the one the
define gives. A claim naming it by another define, as Euler's f is on S, is
that set written out in standard form, and `same` carries the map's domain
to the name (`fneq2d`); a claim naming another set is not what the define
says.

**A definition from outside the theorem is written out in the statement and
a name in the proof.** What a theorem sees from outside it, a define its
file writes above it or one its file imports (`parse.FileScope`), is read in
the file that wrote it and written out there (`sorts.file_definitions`).
The statement is read with those written out (`from_outside`), so its set.mm
form never names them and a theorem citing it needs none of them. The proof
introduces them at its first step, as any define above the first step is,
and its steps are about the names; the last step's claim is carried to the
written-out statement by `same`. A cited theorem's own lines are read in its
own file's definitions (`in_its_names`), so its T is its file's T whatever
the citing proof calls T; an `obtain` from one parses its conclusion the same
way, with the theorem's sorts, so a letter its `let` lines give, such as a
function d, reads as it does there.

A theorem of the same file stated over the file's own defines speaks of them
by name, as the citing step does: the uncountability proof's `digit-step` is
stated of s, and the step citing it claims s(D(f(n), n)) ≠ D(f(n), n). Its statement
is written out and the step's claim is not, so the two meet only with s read
as its rule, and the step may read it so without citing the define, as the
checker reads it (`stated_over`, which `cite_corpus` lets the comparison
read and R1's `named` counts as rested on). A theorem of another file gives
no such leave: its defines reach the step only through an import, which a
step cites.

A lemma's instance is fitted to the claim as the standard form reads it,
with every define the step may rest on read out, and is met with the claim
through that reading, its bound letters spelt as the instance spells them
(`same_through_names`), by one route whether or not the claim names a
define.

**Sequences defined by recursion are one recursion over a state.** Euclid's
`let a(0) = M, b(0) = N, a(k + 1) = …, b(k + 1) = …, for k ∈ ℕ₀`
gives two sequences, and set.mm has one way to define by recursion: `seq`,
stepping one value. So the n values at k are held as one state, the value
itself for one sequence and a pair for two (for more, a pair whose second is
the rest), and `recursion_terms` writes out three things once per define:

- the step E, the map from `_V` sending a state to the tuple of the rules
  at k + 1, each rule read with a name at k as its part of the state:
  `(m ∈ _V ↦ ⟨if(2nd(m) = 0, 1st(m), 2nd(m)), if(2nd(m) = 0, 0, 1st(m) mod
  2nd(m))⟩)`;
- the recursion R, `seq 0 ((E ∘ 1st), (ℕ₀ × {⟨M, N⟩}))`, which is set.mm's
  own form for an algorithm (`eucalg` states Euclid's this way);
- each name, the map from ℕ₀ sending k to its part of R(k).

The names share the one R, written with spare letters once and never
renamed apart, since two spellings of R would be two recursions. A
recursion in the statement is written out there, as a definition from
outside the theorem is; the proof names the maps as any define's.

A step citing the define is read as a define by cases is (`define_value`),
with one more link where the value is a part of R at 0 or at J + 1
(`recursion_value`): at 0, `algr0` says R(0) is the start; at J + 1,
`algrp1` says R(J + 1) is E(R(J)), which needs J ∈ ℕ₀ from the step's lines
and E : _V ⟶ _V, which holds because each state E gives is a set with
nothing assumed (`closed_set`): a pair always, a single value by what it is
built from; `fvmptd3` takes E at R(J), over E respelt with a letter of its own
(`cbvmptv`), because R(J) holds E and with it E's letter, which `fvmptd3`
keeps apart from where the map is taken. `op1stg` and `op2ndg` take the part
out, each component shown a set by `settle`. What is left is the rule at J
written over 1st(R(J)) and 2nd(R(J)), and the case the step's lines say and
`same` finish as for any define: a(J) reads as 1st(R(J)) in standard form,
so the rule's parts and the page's names meet there.

The state space is `_V` and not ℕ₀ × ℕ₀, so a define carries no claim about
where its values lie: that every a(k) is a whole number is the proof's to
show, and Euclid's shows it by induction.

**A rule may name k itself**, as the uncountability proof's do: `a(k + 1) :=
… if f(k + 1) < (a(k) + b(k))/2`. E sees only the state, so such a
recursion hands each step its index as well, and nothing about the index
has to be proved. `recursion_terms` reads the rules once with k standing for
a mark no term holds, and where the mark comes back writes:

- the input G, `(i ∈ ℕ₀ ↦ ⟨i, start⟩)`;
- the step F, the map of two `(z ∈ _V, w ∈ _V ↦ ⟨1st(w), rules⟩)`, each
  rule read with a name at k as its part of 2nd(z) and k as 1st(w) − 1;
- the recursion R, `seq 0 (F, G)`, so that R(n) is ⟨n, the values at n⟩;
- each name, the map from ℕ₀ sending k to its part of 2nd(R(k)).

A rule that does not name k is written as above, so Euclid's recursion is
set.mm's algorithm form still. `recursion_value` takes the indexed one
apart in its own way (`indexed_value`): at 0, `seq1` says R(0) is G(0),
which `fvmptd3` makes ⟨0, start⟩; at J + 1, `seqp1d` says R(J + 1) is
F(R(J), G(J + 1)), G(J + 1) is ⟨J + 1, start⟩ by `fvmptd3`, and `ovmpog`
takes F there over letters of its own (`cbvmpov`), since R(J) holds F and
with it F's letters. What F gives names the index as 1st(⟨J + 1, start⟩) and
k as that less one; `op1stg` makes the first J + 1 and `pncand` the second J,
and `congruence` puts them in, so the step's rule is read at J as the page
writes it. The part asked for is then taken out of 2nd(R(J + 1)) as for any
recursion (`part_of_state`).

## The closure methods

`METHODS.md` specifies these; what follows is how each is expanded.

**`arithmetic` decides closed numeral facts** — claims with no atom in them.
Two shapes, and both are tried before anything generic:

- *A relation between two numerals.* Each side must **be** its numeral, not
  merely come to it; a side that works out to one is a computation and belongs
  to the other half. Saying it rests on one number being below another, which
  set.mm names for every pair of digits and `numerals::below` builds for longer
  numerals from their digits (`declt`, `decltc`, `declti`), and everything
  else is that weakened or turned — `ltle` for *at most*, `ltne` for *not
  equal*, `leid` and `eqid` where the two are the same.
- *A numeral in a number system.* `2 ∈ ℤ`, `1 ∈ ℕ`, `0 ∈ ℝ`. set.mm names the
  fact for each digit and system and the label is the digit and a suffix
  throughout — `2z`, `1nn`, `0re` — with `ax-1cn` the one place it spells such
  a label otherwise. Where the library names none, the fact is one it does not
  state: `0 ∈ ℕ` is false and `2 ∈ ℚ` unwritten, and both decline.

A closed value is an identity of the field with no atoms in it, so it goes
where identities go rather than wanting a procedure of its own.

The page names `arithmetic` where a closed fact is used, not only as a step,
and each place is expanded by one routine, `closed_fact`: work the claim out
(`worked_out`, which refuses a false one), then prove it as above. A
`substitute` whose source is `(arithmetic)` proves its equation in place
instead of looking for a line that states it; a chain line whose reason is
`arithmetic` proves its link in place — where its terms have letters in them
and only pieces of numerals alone change, each piece is proved so and carried
up to the term it stands in by `congruence`, as `2/1 − 2/(n + 1) = 2 −
2/(n + 1)` is from `2/1 = 2`; and a requires line reading
`arithmetic` supplies what an item's hypothesis asks, including the line a
definition like `divides` reads its witness from. The kernel proofs are the
ones the separate steps built: when the corpus's eight such steps were
folded into their uses, every elaborated file came out byte for byte the
same.

**`algebra` has a normal form and a fixed order**: carry the atoms into ℂ,
apply the one structural lemma the shape calls for, then reduce the numerals.
Nothing is searched. `field.rs` decides a step and `normal.rs` proves it, and
a numeral exponent is expanded while any other leaves the whole power an atom.

What the method may do with a disequality is one thing: a *rescaled denial*.
`1 − a ≠ 0` and `a ≠ 1` deny the same number, because what one says does not
vanish is −1 times what the other does. The polynomials decide that, nothing
declares it, and the proof is `subeq0` either side of an identity the
normaliser already builds.

Which cited equations an `algebra` claim is the sum of, and by what
multipliers, which disequality it rescales, or which pairs it compares, is
the checker's (`CheckedTheorem::combinations`). The build writes that making
(`algebra_made`) and searches for no other, and one it cannot write is a
defect.

**`inequalities` decides linear arithmetic over an ordered field.** Which
cited facts a plain step's claim is built from, and in what multiple, is the
checker's (`CheckedTheorem::orders`, `OrderPart::combination`), from the
Farkas certificate it reads off Fourier–Motzkin. The build writes that
combination and finds none of its own (`recorded_order`). A negation is a
fact rather than a special case: `not ( d ≤ r )` is `r < d`. A disequality
splits, since `a ≠ b` is `a < b or b < a`, and the record holds the
combination of each side, each the same claim one scope wider. An equation
claim is its two bounds, b ≤ a where the claim denied reads a < b, and
a ≤ b where it reads b < a, joined by `letri3`. A disequality between other
terms with the same difference, `a − b ≠ 0` of `a ≠ b`, is that fact taken
both ways. A step with rows is proved a row at a time (`rows_proved`), each
row from the row above by the manipulation its reason names: `adding t` at
1, `multiplying by c` at c (its size for an order), `algebra` with the
equation of each side it rewrites, `restate` turning a relation round, and
`weakening` by `ltled`, `eqled`, `ltned` or `gtned`. A requires line naming
one manipulation is that one row (`manipulated`). An `antisymmetry` step
joins the two bounds the checker recorded (`antisymmetric`) by `letri3`.

The method also needs to rewrite by a cited equation, because a step may
conclude something about `|x|` from a line saying what `|x|` equals, and
forward chaining from facts reaches neither side. That is `from_equation` —
the equality-aware rewriting `substitute` has, pointed at a relation.

A claim built from bounds is built by adding them, as the certificate below
says. A number is at most itself by `leidd`, citing nothing. A cited bound
stated as a denial is turned round first: `not A < B` is `B ≤ A` by `lenlt`,
and `not A ≤ B` is `B < A` by `ltnle`.

A claim about a quotient is built the same way: the normaliser brings a sum,
a difference or a product of quotients to one numerator over one denominator
(`divadddiv`, `divsubdiv`, `divmuldiv`), so the intermediate value proof's
`c < c + δ/2` comes from `δ/2 > 0` like any other bound. In a product of
quotients, a whole number common to one numerator and the other denominator
is cancelled first (`gdivcanx`, `gdivcanx2` in `proved.mm`), as on paper:
the birthday problem's 2·365^23 times a quotient over 2·365^23 is the
numerator alone, and no product of 119 digits is worked out to be divided
away again.

**`membership`** is the membership lookup `algebra` and `inequalities`
already make for every atom (`part`), made a step's claim. The claim is read
with its defined names and maps read as what they stand for, so T(k) is
k(k + 1)/2, and nothing else changed (`read_out`): its other parts are the
terms the page wrote, which the facts saying them are found by, and not a
standard form's respelling, ⌊c·10ⁿ⌋ for ⌊10ⁿ·c⌋, that only the parts' own
memberships could carry back. That is built from its parts by the
closure table, each atom's membership from a line the step cites or writes,
carried by one lemma (`bridged`), or by the derivation the checker recorded
for the reason (`CheckedTheorem::held_by_lines`, `derived_membership`): a
cited equation with the atom on one side, carried across by `eqeltrd`, a
closure row, a function's value by its type; and `same` carries it back to
the claim as written. A divisor is not
zero by the one order below (a divisor's `≠ 0`). A requires line may name it too, and
is proved the same way from the lines it cites (`member_of`). A claim said of
every member is proved of one fixed by `widen`, with what its membership says
laid beside it (`fixed`), and closed by `ralrimiva`; a sum over a range is
`fsumrecl` or `fsumcl` over its term, proved with the index fixed in the
range the same way (`summed`), and `fzfid` says the range is finite. Both
lemmas keep their index out of the scope and the range, and where either
spells it, as an induction hypothesis about a sum over the same letter does,
the sum is shown over a letter nothing holds and renamed back
(`renaming_apart`, through `cbvsumv`), as a lemma citation moves to other
letters (`tests/elaborator/sum-letter-in-scope.proof`).

The normaliser reads only the arithmetic it normalises, and a division
inside anything else — the summand of Σ(k = 1 to n) 1/T(k) — belongs to that
atom and is no denominator of the term the atom stands in.

A quotient by anything that divides once normalised, `a / R` with R = P/Q,
is `a / (P/Q)` (`oveq2d`), which is `(a·Q) / P` by `divdiv2`, and that is
normalised as any quotient is: `1/(1/j)²`, `1/(2·(1/j))` and `x/(−(x/2))`
alike. The law asks that P is not zero, and that comes from R, asked as the
page writes it and not of its canonical form, carried across R = P/Q
(`divne0bd`). The triangular reciprocals divide 1 by `k(k + 1)/2` and say
`k ≠ 0` and `k + 1 ≠ 0`; the canonical form of `k(k + 1)` is `k² + k`, of
which the page says nothing.

A divisor's `≠ 0` is taken in one order wherever it is asked
(`divisor_apart`): of R above, of a divisor written as a product, a
negation or a power in the claim or a line the step cites, of a
denominator's atoms, of a quotient a membership is built for, and of what
`not_zero` is asked.

1. A term of numerals alone whose value is not zero, worked out as
   `arithmetic` works one out, or a positive integer the membership rule
   puts in ℕ (`SYNTAX.md`), which rests on no line.
2. A line the step may rest on saying so: as `≠`, either way round, as the
   denial of an equation, as the divisor above zero or below it
   (`gt0ne0d`, `lt0ne0d`), or as a membership that says so (`let k ∈ ℕ`).
3. Its parts: a product, a quotient, a negation, or a power to a numeral,
   0 among them, is not zero when its parts are not (`mulne0d`, `divne0d`,
   `negne0d`, `expne0d`), each part by this same order.
4. A closed value not zero, worked out as `arithmetic` works one out.
5. A line in scope the step does not name, which the step then rests on.
6. The search, which offers only what the step may rest on.

The divisors of an `algebra` reason are not walked through this order. The
checker's record says why each is not zero (`CheckedTheorem::divided_by`),
in one order of its own (`citing::nonzero_parts`). A product, a quotient,
a negation or a power to a numeral is taken by its parts where each part is
shown not zero, each by this same order. Otherwise the divisor is taken
whole: numerals as in 1, a positive integer from the derivation recorded
(`recorded_positive`), or a stated line from that sentence alone. So
(a − b)!·b! is (a − b)! and b!, each a positive integer, and a step citing
2·t ≠ 0 and 0 < t rests on 2 and 0 < t.

Where it is asked decides how far the order goes. A quotient a membership is
built for stops at 3 (`divisor_written`), since its divisor's `≠ 0` is the
step's to name; a method's normaliser goes to 5, and to 6 where it is given
a way to search; `not_zero` takes every stage but 5. A line saying the
whole comes before its parts, and the parts before a line the step does not
name: a step whose requires line says t² ≠ 0 rests on that line and not on
a t ≠ 0 above it that it does not name; one saying each factor is not zero
rests on those lines and not on one above saying the product is; and one
naming x > 0 rests on that and not on an uncited x ≠ 0. The checker's yes
or no for a divisor (`nonzero_by_parts`) walks its record's order, parts
before the whole. Either order gives the same answer, so the two tools
agree on which lines a step need not write.

A finite sum the step reads as linear (`METHODS.md`) is written out by the
oracle the normaliser asks (`linear_sum`), and the parts' sums it gives are
atoms. Every sum in the step is written over one letter nothing holds and
that neither the claim, the scope nor a cited line spells (`sum_letter`), so
that two sums over different letters are one atom and the sum lemmas, which
keep their letter apart from the scope and the range, apply. The sum is
renamed to that letter (`class_alpha`); its summand is shown, at a member, to
be the parts added (`sumeq2dv`), by the normaliser over the member's scope,
where what the member's membership says is the step's to use; the sum is
split a part at a time (`fsumadd`), each free factor taken out
(`fsummulc2`), and each part's sum shown a number from its terms
(`fsumcl`), kept for when the normaliser asks of it as an atom
(`sums_in_cc`). Deciding reads the sums the same way (`field::read`, with
the letter a placeholder), and a step whose sums are atoms reads them as
written, as before. A multiplier `algebra` spells from the decision is
written over the step's letter. A binomial coefficient of a whole number and
an integer is a whole number (`bccl`), and so is an integer modulo a natural
number (`zmodcl`); the membership lookup builds each as it builds a sum,
from the table `WHOLE`, and a bridge carries it from ℕ₀ to the system asked. A sum is a number by its terms wherever a membership is
asked — the lookup, the `membership` method's parts, and `settle` (`summed`)
— and a divisor is not zero by a line placing it above zero or below it.

`inequalities` in a step that writes a defined name and what it names takes
the claim and each cited line with the defined names it cites written out and every sum
written over one letter nothing holds (`names_written_out`), each cited line
carried across by `same`, and the claim carried back by it.

A negated quotient, −(a/b), is `(−a) / b` by `divnegd`, and −a is negated
as a term that divides nothing is; Cauchy–Schwarz puts t = −B/A into its
quadratic. A power's exponent k is in ℤ for `expne0d` by `nnzi` from set.mm's
`kn`, since set.mm names k ∈ ℤ only up to 3 and a denominator multiplied out
without cancelling reaches A⁷.

The combination is written as it stands: any number of cited facts, each
scaled by the multiple the record gives it, and a number left over. The weights are brought to whole numbers by
multiplying the claim through by a positive whole number `W`. Each fact is
said as its difference against zero and scaled by `lemul2`, or by `ltmul2`
for a strict one, which keeps it strict. The number left over is one more
fact, `−n < 0` from `0 < n` (`lt0neg2d`), a closed numeral fact the step does
not cite, as `METHODS.md` allows. The facts are added two at a time by
`le2add`, `ltleadd`, `leltadd` or `lt2add`. The normaliser says the sum is `W`
times the claim's difference, and `W > 0` gives back the claim.
`n ≥ 1` gives `0 < n + 1` so, with 2 left over, and the triangular
reciprocals' `2 − ε < 2 − 2/(n + 1)` takes two bounds each scaled by 2.

A disequality `a ≠ b` that is not one strict bound turned round is proved as
the strict bound between the two that the cited facts give, `b < a` or
`a < b`, and turned into the disequality by `gtned` or `ltned`: `k ≥ 1` gives
`k ≠ 0` by way of `0 < k`. A claim of two sentences joined by "and" is each
of them proved in turn and joined by `jca`.

### What algebra costs

| | | tokens | compressed |
| --- | --- | --- | --- |
| `salg2` | `( A · 2 )² = 4A²` | 167 | 229 B |
| `oalg1` | `( 2n + 1 )² = 4n² + 4n + 1` | 558 | 519 B |
| `oalg2` | `4n² + 4n + 1 = 2( 2n² + 2n ) + 1` | 613 | 454 B |
| `salg3` | from `2A² = 4B²`, that `A² = 2B²` | 855 | 417 B |
| `salg1` | from `( A / B )² = 2`, that `A² = 2B²` | 945 | 466 B |
| `balg1` | Bezout's three equations, coefficients −1, 1, −q | 19670 | 1564 B |

One readable word costs a few hundred to a couple of thousand kernel tokens,
and the split is the one the method's specification predicts. The first three
are normalisations with no cited equation. The next two each take a cited
equation and multiply through by a coefficient — ideal membership with a single
generator — and cost about half as much again, most of it in carrying atoms
into ℂ.

`balg1` is the only step in the corpus whose coefficients are not constants,
and it is the case that would have decided whether `algebra` needs a search. It
does not: the order the five smaller steps follow carries it unchanged, with
`mul12` and `addsub4` rearranging and `subdi` read backwards factoring. Its
token count looks like a different animal and the compressed column says it is
not — ten atoms all of which go into ℂ, and normal format writes that
ten-conjunct antecedent into every line.

**The price of an `algebra` step is set by how many atoms it has to place in
ℂ, not by how hard the identity is.**

## Side conditions

A `requires` line has two halves — the claim, and the reason the page gives for
it. `GOALS.md` decision 9 says the readable text is canonical and the kernel
proof is derived from it, so **both halves are used**: the fact a line asks for
is proved by the reason that line gives, or the elaborator says it cannot.

`side` is where one line is discharged, and it tries, in order:

1. the lines the page cites, taken apart, where the reason is those lines — a
   `from H1`, or a definition with no `metamath-proof`. Such a definition is one the
   notation folds away, so there is nothing in the library to cite and the
   unfolding is the cited line itself: `A, B, C form a triangle` is four claims
   conjoined, and a line asking for one of them is asking for a conjunct of the
   line it names. This comes before the scope, because the scope may hold the
   same claim for another reason;
2. the facts already in scope;
3. the method the line names, both halves of it, where it names a method;
4. the item the line names, where the item has a `metamath-proof` — the same citation a
   step naming it makes.

A line the page cites says what it states and what a membership among its
sentences implies (`SYNTAX.md`): `let k ∈ ℕ` gives `k ∈ ℝ` by `nnre`,
`k ≥ 1` by `nnge1`, `k > 0` by `nngt0` and `k ≠ 0` by `nnne0`, from the table in `rules.rs`
(`implied`). An `obtain`'s names count as their line's: the scope holds
`N ∈ ℕ` with line 3.1 as its origin, and `requires N ≠ 0: from 3.1` reads it
there (`stated_by`). The checker's combination for `inequalities` takes the
bounds a membership implies, with the facts as written, and not its
disequalities: `k ≠ 0` would split every combination it stood in.

Nothing generic stands after those. A claim that none of them supplies is
either a method stated at the head of the file as unexpanded, or an error
naming the line:

```
proofs/wiedijk/isosceles.proof:47  def:triangle does not reach -. C = A,
                          which this line claims it supplies
```

A step citing a record is held to the same reading after its proof is built:
the citation's parts are read as the checker reads them, a claim "for all k ∈
X, P" at a member, a function's type from the line introducing it, and a
define from outside the theorem the citation names among them
(`citing::at_a_member`, `citing::typed_seed`, `sorts::OutsideDefines`), and
where no clause of the
record concludes the claim from them (`citing::taken`) the step is refused,
whatever settled the hypothesis. `mun:abs-real x := ⌊A⌋ − A, from 1`, where
line 1 says ⌊A⌋ ∈ ℤ, is refused by both tools: the difference's membership is
a closure no line the step names states. A requires line citing a record is
held to it as well, over what the checker reads such a line with: what its
reason names, the requires lines above it, and the member its step's claim
is said of, the record applied once, as a step's citation is
(`citing::taken`): a line that needs it applied again writes each use as its
own line. `requires C(N, k) ∈ ℕ₀: mun:binomial-nat0`, where H2
lets k ∈ {0, …, N}, is taken by both with nothing cited: a letter introduced
in a range is an integer said once (`SYNTAX.md`), as one introduced in ℤ is,
and one introduced in an interval, with or without points taken out, a real
number, as one introduced in ℝ is. The interval lemma asks its ends real
(`geliccre`), and the build proves them by the derivation the checker
recorded (`CheckedTheorem::interval_ends`).

An item's hypothesis that is an equation whose two sides are one under the
citation, |X| = m at m := |A|, needs no line (`SYNTAX.md`, "An identity element
goes without saying"), and is put among the facts proved by `eqidd`, so that
a hypothesis of the lemma that reads a size off such an equation is settled
from it as from a line.

The item branch is guarded on the `metamath-proof` because citing an item without one
runs `assume_item`, which would turn proved facts into assumed ones. The name
ends at the first space, since what follows it is the instantiation:
`mun:abs-real x := a, from H1` names `abs-real`.

A lemma may ask its side conditions as one conjunction where the text writes a
line each — `divides` is `( ( M e. ZZ /\ N e. ZZ ) -> ... )` — so a conjunction
the lines name between them is answered a part at a time. `SPLIT` says how a
fact one holds comes apart, `JOIN` how a goal one wants goes together, and
`conjoined` is the three moves both callers share.

The variables of a cited item are fixed by the lemma the metamath-proof names rather
than by the item's own letters, which is why a `requires` line needs no
`v := t` of its own, though a few write one.

A naming hypothesis fixes its variable from either side. `ralrnmpt` names a
map and the claim fixes the map, so the map's parts are read out of it;
`grplcan` names its operation, `.+ = ( +g ` G )`, and writes it only in the
side of its biconditional the step supplies, so once G is fixed the
hypothesis says what `.+` is (`read_off`). An antecedent's conjuncts are
matched against the step's lines one at a time, and a bare `Z e. B` whose Z
nothing has fixed is matched after the rest: any line putting anything in B
answers it, and `grplcan`'s `( Z .+ X ) = ( Z .+ Y )` is what says which
member Z is. A deduction's hypotheses may bind letters its conclusion never
names, each hypothesis its own — `gpartcnt` binds one letter in the union it
is told of and another in the sizes — and each is the letter the line cited
for that hypothesis binds.

**Every `requires` line is proved from its reason, once, when its step
starts.** `step` proves them all before the step's method runs and offers them
to the whole of the step as `written`, so a membership wanted while turning
`def:stdlib/divisibility/divides`' equation round is the step's as much as one its lemma asks for.
Where the step opens a narrower scope inside itself, a line is carried in by
`lifted_to` — one `simpl` and `syl` per assumption, the way `widen` carries
every fact. `supplied` runs more than once for a step and passes on what each
pass proves; a claim already held is taken as it stands only where the proof
held is this line's own, which its origin says, and otherwise the line is
proved again from its reason. `run` ends by asking which lines were never
proved from their reasons, and one that was not is a defect.

### Facts the text never writes

What no `requires` line spells out comes from the checker's record or the
shared rules, and none of it is searched for:

- a membership by the one membership rule, carried to a wider number system
  by the lemmas `rules::CARRIERS` names (`bridged`: `recn` takes k ∈ ℝ to
  k ∈ ℂ);
- a sum's index into its range, from the sum's frame;
- a define's argument into its domain, as the record places it
  (`domains_read`);
- a function's type, from the record's `typed`.

Where set.mm words a fact otherwise than the page, `rules::PHRASINGS` names
the one lemma that turns the fact into set.mm's wording. Its rows are keyed
by the fact's head, its set, its argument and its member: ℤ≥M by `eluz2`,
ℝ⁺ by `elrp`, a disequality by `df-ne`, a finite range by `fzfi`. A fact the
record and the rules do not give is a gap in the build, never a search.

What says one thing two ways, set.mm's form and the page's, is a
rule of the standard form (`rules.STANDARD`), and the matcher compares
through it (`same`).

#### An identity element left out

An identity element goes without saying wherever it stands (`SYNTAX.md`):
L(p) ≤ L(p) for L(p) ≤ L(p + 0), Σ(k = 1 to m + 1) for Σ(k = 0 + 1 to m +
1), p(x) = (x − a)·q(x) for what substituting p(a) = 0 makes. Which element
is an identity, and in which hole, is each operation's notation record's
(`identity`, read by `targets::identities`), and the laws that drop one are
`rules.IDENTITY`: `addrid`, `addlid`, `subid1`, `mulrid`, `mullid`, `div1`,
`exp1` (`identity_law`). Each asks that the operand be a number, settled as
any side condition is, from the scope's facts and the step's requires lines.

The laws are a row of the congruence walk of their own (`Row::Identity`):
two terms are one where they agree once their identity elements are
dropped, and each is carried to that bare form (`bared`), its parts first and
then its head, so a^(0 + 1) becomes a^1 and then a. A fact is filed under
its form with its identity elements dropped (`written_form`), so a line
saying x + 0 = y is found where x = y is asked, and `held` carries the one to
the other by that row. They are not a rule of the standard form `same`
compares by: a comparison made with no facts, as `respelt`'s is, could not
show the operand a number, and would lose the plain route, k = k + 0 turned
round, that it takes now. The places that compare a claim with what it must
be use the row:

- **A part of a block** ends on the instance its owner wants (`reached`): an
  induction's base on P at the start, its step part on P at the successor.
  A claim written as its instance is taken as it is. Otherwise the page's
  claim is bared, renamed to the instance's bound letters, and carried to
  the instance as it stands. What a drop asks is answered from what the
  part's own lines say, whole and in parts, and nothing else in scope
  (`resting_on`), so Euclid's base takes b(0) ∈ ℕ₀ from its 5.1 and not from
  the same line in step 3.
- **A lemma's conclusion** reaches a claim written without an element it has
  (`as_tidied`), tried only where every other route of `apply_lemma` has
  declined. The conclusion is fitted reading x + 0 as x where the claim has
  x (`fit_tidied`); a variable a hypothesis decides is taken at that value;
  the lemma is proved there and carried to the claim. The element must be
  one the instance has: a hole is read as the element only where the binding
  already fixes it so, and never bound to make it so, or `zaddcl` would
  read x ∈ ℤ as 0 + x ∈ ℤ. A lemma proved at its own value, as `fsum1` is at
  its summand at k := 0, is carried the same way where nothing settles the
  claim from it (`at_its_own_value`).
- **A witness** need not be named by a line where the body's equation has a
  side that names none: t = a·m + b·n at t := a·x + b·y is
  a·x + b·y = a·x + b·y once m and n are read off the other side. The
  checker records it as an identity (`SuppliedBy::Identity`), and
  `eqidd` proves it (`identity_proof`).
- **A substitution** whose line leaves out an element it makes
  (`substituted_tidied`, `replaced_tidied`): the equation is put in at every
  place, either way round, that line is reached by the equation alone as any
  substitution is, and it is carried to the claim by the row. Only where the
  plain substitution misses.
- **A calculation's link** citing a line that says it with an element the
  link leaves out, or the other way about (`link_held`).

The checker reads them all the same way, in every match and comparison it
makes (`Context::identities`): a pattern's operation may stand with its
identity in a hole the binding already fixes as it, a ground's operation
with its identity written in a hole stands for its other hole, and two
terms are alike once an element is dropped from either; and a "there is"
whose body is such an equation supplies itself (`self_evident`). Reading every
comparison this way costs the checker about a third more time, most of it
in Bezout, whose a·1 is now a wherever a line is compared.

#### A membership said once

`READERS.md` has a membership in a number system said once, where a letter is
introduced, and the step writes nothing for a numeral, a closed term with a
square root `real arithmetic` works out, in ℝ or ℂ, a letter, a distance
between two points, or a term
built from them by +, −, ·, negation, a power to a numeral or to a letter
introduced in ℕ or ℕ₀, and /, or a sum whose term is such a number at
every index (`SYNTAX.md`). Whether a membership is said once, and why, is
one rule both tools read, `citing::reason`, over a view each gives of a
term (`OnceAsk`): the checker of the page's sentences, the build of its
kernel terms, including terms the page never writes, as a lemma's own side
conditions. The build proves the reason the rule gives and decides nothing
of its own (`introduced_membership` in `src/elab/tables/`), and searches
nothing:

- a term a line the step names puts in a number system is a number there,
  carried up `rules.WITHIN` (`stated_within`), which proves a term no
  record names, a sum's term at its index;
- a numeral is worked out, as `settle` works one out (`numeral_within`);
- the range's end less a letter that runs over it, N − k for
  k ∈ {M, …, N}, is in ℕ₀ by `fznn0sub` from the letter's place in the
  range, which the letter's line, or a sum's index fixed in its range,
  holds;
- a square root of a rational of at least 0 is in ℝ (`resqrtcld`) and ℂ
  (`sqrtcld`), π by `pire` and `picn`, e by `ere`, a logarithm of a
  positive rational by `relogcld`, and a sine or cosine of an angle the
  method takes by `resincld` or `recoscld` from the angle in ℝ, each from
  facts of numerals and of π (`real_within`); what the operations build
  from them is the compound case below;
- a letter is in the set its introducing line names, and in each number
  system containing that one, carried up `rules.WITHIN` a lemma at a time.
  Where a letter is let into a number system, by a `let` of the theorem, of
  a block or of an induction's step part, or by an `obtain`, its membership
  as the scope there holds it is kept with that scope (`note_introduced`),
  and carried to any scope inside it (`lifted_to`). A letter introduced
  twice, as a δ obtained in each of two cases, keeps both, and the one whose
  scope holds where the step is is taken. Which system a letter is in is the
  checker's (`CheckedTheorem::introduced`, read by `recorded_letter`); the
  build keeps only the proof of the line that says it, under the scope that
  line opens. A letter the term being built binds itself, a sum's index or
  the member a claim's "for all" is read at, is in the set its binder gives
  it, which the term's own shape says and no page line decides;
- a distance |PQ| between two letters introduced as points is in ℝ: each
  point is in ℂ by its sort, their difference too (`subcld`), and its
  absolute value is real (`abscld`); a real one is complex (`recnd`,
  `distance_within`);
- a compound is built by the closure table, as `built` builds one, its parts
  by the same walk and its divisor's `≠ 0` from what the step names
  (`divisor_written`); where the record names a part of the reason, by the
  derivation it records (`derived_membership`); a remainder and a binomial
  coefficient by the table `WHOLE`, and a function's value by its cited
  type;
- a sum the checker found said once by its terms (`CheckedTheorem::said_sums`,
  kept for the step as kernel terms by `note_said_sums`) is in ℝ or ℂ by
  `fsumrecl` or `fsumcl`, its terms read from the scope at each index
  (`summed`). The build takes which sums those are from the record and
  does not decide it. A sum whose derivation the record names
  (`Shown::Summed`) is shown the same way, each term at its index as that
  derivation says: the line it names, `for all k ∈ D, t ∈ S` with D holding
  the range, read at the index (`rspcv`), or else the term's own
  derivation, the sum's letter read as its index. The build looks for no
  line of its own.

The proof of a letter's membership is sealed as `membership@<letter>`, an
origin a proof may rest on without the step naming it, as it rests on a sort
(R1, below), and a step citing a line only for such a membership cites it
for nothing and is reported. `part` takes the walk after the step's own
requires lines and before a cited line, so that the citation is the one
reported. `settle` takes it after what is held, so that an item's hypothesis
and a witness's membership are answered the same way, and so does the
checker's reading of a citation, by the same function in `src/citing`
(`said_once`), so that the two tools agree on which lines a step need not
write.

Only a membership comes out of the walk, and a bound the page uses is still
the page's to cite. An item that asks k ≠ 0 or k ≥ 1 is answered, in the
checker, by the lines the step cites and writes, among which the memberships
said once are memberships and nothing more (`said_once`); `inequalities` and
a quotient's divisor read a bound only off a line the step names
(`divisor_written`, the method's facts in). What the kernel derives from a
membership on its own way, as 0 ≤ k to put k ∈ ℕ₀ into set.mm's ℤ≥0, is
apparatus, and takes the membership as it takes any fact it holds.

Which memberships the page writes is settled where the page is judged, not by
what the kernel can build. The checker reads an item's hypotheses with the
memberships said once and nothing more (`said_once`), and asks each atom a
method combines, a power to a letter or a function's value among them, to be
said once or on the page, the method's own membership check
(`methods::membership`). Inside, the elaborator builds a
compound as it always has, from its parts however each is given, so a letter
said once is a part as a letter written was: x^(m − k) is built from x ∈ ℝ.
The one search that could reach past the page is `not_zero`'s for a
divisor's `≠ 0`, which a method asks and no check judges; while it runs, no
membership said once is offered (`beyond_once`), so `k + 1 ≠ 0` needs the
line the page writes for it.

A membership a step needs is looked for in a fixed order, which `part` holds:
the step's own line for exactly that claim; the walk above; that line carried to another
number system by one of the fourteen lemmas `rules::CARRIERS` names
(`bridged` — `recn` takes `k ∈ ℝ` to `k ∈ ℂ`); a compound built from its parts
by the closure lemma for its operator (`built` — `readdcld` from `a ∈ ℝ` and
`b ∈ ℝ`); a numeral from the library; the scope's own copy of the claim; and
last, a function's value at a point of its domain, from the function's type
(`function_value` — `ffvelcdm` from `a : {1, …, n} → ℝ` and `k ∈ {1, …, n}`,
carried to another system by a bridge where asked). The page names both
lines, the type and the point's domain (`READERS.md`, a function's type
cited for its values). A type is a sort, which a step rests on unnamed, so
`function_value` reads a value from one only where what is being proved
cites it, which is all it is handed (`in_hand`). R1 and R3
hold the proof to them: a requires line
`from H2, K4` is proved by the same `function_value` once no single line it
names says the fact (`unfolded_at`), and one citing H2 alone rests on K4,
which it does not name, and is reported. Only then is it searched for, with
the step's lines laid over the scope's copies of the same claims.

`membership` reads a defined name whose define the step cites as its body,
the standard form's reading,
so a membership the facts hold of a defined name is read the same way: each
fact `part` builds from, a membership in a number system or a term's not
being 0, is laid down beside itself in standard form, the two shown one
claim by `same` (`read_memberships`). Cauchy–Schwarz's −B/A ∈ ℝ, with A and
B defined sums, is the sums' quotient read from B ∈ ℝ, A ∈ ℝ and A ≠ 0.
`same` reads its facts the same way wherever a define is in force, since
what it asks of a part it asks of the part written out: commuting
(−B/A)²·A asks A in ℂ as the sum A stands for.

A sum the `membership` method claims is built as the checker derived it
(`Shown::Summed`): its terms at every index by the line the record names as
saying them, read at the sum's letter, or by the term's own derivation.
Nothing searches the facts for a line said of every member.

The order is the point. Searched for first, `settle` tries its lemmas in the
order the list gives them, and `zcn` stands before `recn` and before `mulcl`, so
a claim came from whichever hypothesis happened to fit rather than from the
line the page wrote. The search is not widened by this: `written` adds almost
nothing to what it looks at.

What a route is handed is only what the proof being built may rest on:
inside a step, what R1 allows it; while a requires line, a chain line or a
row is proved, what R2 allows the line. `in_hand` (`src/elab/in_hand.rs`)
makes that table once, where the proof starts: a step's method, a requires
line (`side`), a chain line or row (`as_a_step`), an obtain, a block
reaching its parts, and an outer frame (`frames_facts`). No route narrows for
itself. Each line keeps its own proof as carried into the scope, so a line a
requires line cites is read as it stands there. A requires line or a chain
line is narrowed from the whole scope with what its step's table adds, since
its reason may name a line its step does not. The scope holds more, and a
side condition answered from a line the step does not cite is one R1 would
refuse afterwards — so offered it, which route the lemma list reached first
decided whether a correct page was reported. Step 1.2.8 of the subsets proof
cites that T has 2^k elements; a shallower search found T finite through the
bijection of line 1.2.4 instead. Filtered, it cannot: the search finds a
route through what the step names, or says that nothing the step names
reaches the claim.

The narrowed table keeps a link to the whole scope it was cut from. Only
`in_hand.rs` reads the link, with one function for each reason the page
gives for using a line unnamed:

- `points_apart`: an angle's points differ, said anywhere in scope
  (`angle_within`);
- `define_equation`: a define's own line, for its function's type
  (`map_into`);
- `said_by_lets`: a function's type and a set's parts, from `let` lines only
  (`declared_type`), as the checker reads them.

A letter's membership said once comes from its own store (`introduced`), and
sorts and sethood are in every allowed set, so neither needs the link.

That a term is a set, in set.mm's sense, is not searched for: `made_a_set`
reads it off the constructor at the term's head — `pwexg` for a power set,
`difexg` for a difference, `rnexg` for a range, and so on (`SETHOOD`) — and
asks the same of the parts, down to a kernel variable (`vex`) or a class the
statement introduced. Each `let` line's class is a set by a fact `run` seals
as a sort (`sethood@H2`): `let a ∈ X` by `elex`, `let a ∉ X` and `let x be an
element` by the conjunct `hypothesis_node` adds. A step rests on it without
naming it, as on `let X be a set`, since `READERS.md` makes it apparatus.

A number's membership of a number system is worked out, not searched for,
and spends none of the depth. A digit's is set.mm's label for it (`9cn`, or
`9nn0` carried by `nn0zi` where set.mm puts no `9z`). A numeral of several
digits is set.mm's decimal, `; 1 0` for 10, and is put in ℕ₀ by `deccl` from
its digits' own labels and carried to ℤ, ℝ or ℂ by `nn0zi`, `nn0rei` or
`nn0cni` (`decimal_within`) — never by the search, because `deccl` asks its
parts as closed facts and the search proves everything under a scope. A term
built from numerals alone, `10^0 − 1`, is settled from the closure lemmas
with the numerals inside it looked up, and what it comes to is kept for the
file when it rests on nothing on the page. One the closure lemmas cannot
place — `0 − 0 ∈ ℕ₀`, since a difference of whole numbers need not be whole —
is placed through the digit it works out to: the equation is proved as
`arithmetic` proves one, and `eqeltrd` carries the digit's membership across
it (`by_value`).

A compound's membership of a number system is read off its operation the
same way, and spends none of the depth: a product of reals is real by
`remulcld` from its factors, each settled in turn with the depth the whole
was given (`closed_under`, from the `CLOSED` table `part` also uses). The
binomial theorem's summand C(m, k)·x^(m − k)·y^k is two products, a power and
a coefficient complex through ℕ₀, and searched for, each product was a lemma
spent before the atoms were reached.

A membership of ℝ⁺, which set.mm's laws of the logarithm ask of each
argument (`relogmul`, `logltb`), is set.mm's wording of x ∈ ℝ and x > 0,
and `rules::PHRASINGS` names `elrp` for it: read from right to left it asks
the term in ℝ
and above 0, each settled in turn. The page says x ∈ ℝ and x > 0, as
`mun:stdlib/logarithms/ln-product` does, and never ℝ⁺ itself.

A sum's lemmas ask things of each index: `fsumdvds` that N divide the term
for k in the range it sums over, `fsumzcl` that the term be an integer. The
first is a line the step cites read at the index (`at_the_index`, by
`rspcv`), since the page says it of every k ∈ ℕ₀ and k is in ℕ₀ by `elfznn0`.
The second is settled one level deeper than elsewhere, because it is asked
through the range: `d(k)·10^k − d(k) ∈ ℤ` is `zsubcl`, `zmulcl`, `ffvelcdm`,
then `elfznn0`. `ffvelcdm` asks `F : A --> B` and `C e. A` as one
antecedent, and only a line saying what F maps between says what A is, so an
antecedent no fact matches whole is matched a conjunct at a time — after
every antecedent has been matched whole, and after what a lemma's naming
hypothesis decides, since a conjunct matched alone can otherwise bind a class
another antecedent or the naming fixes (`f1mpt`'s map, `hashvnfin`'s size).

A lemma that re-indexes a sum binds two letters and keeps them apart:
`fsumshft` writes j on one side and k on the other. The page writes k on
both, as a reader does, since what a sum binds is no part of what it is. So
where two letters a lemma keeps apart are bound to one, the sum on the right
of the claim is renamed to a letter nothing holds, the lemma proves that, and
`cbvsumv` says the two sums are one (`letters_apart`). An induction over a
claim holding a sum rewrites its variable in the summand as well as the
limit, which `sumeq2sdv` does from an equation with no index in it and only
where the scope does not mention the index, as the induction's `x = y` does
not (`summand_changed`). And a rewrite walking into a sum reads the summand
with the sum's own letter in hand, as reading a claim does.

A rewrite that changes only a sum's summand is carried under the sum's range
by `sumeq2dv`, with the index's membership of the range added to the scope,
as `rexbidva` carries one under a restricted "there is". The triangular
reciprocals need it at the last step: the proof's sum holds T(k), the
statement writes T's rule, and T(k) is its rule only for k in T's domain,
which the range is what says.

A lemma may name its summand only in its hypotheses. `telfsum` concludes
about B, C, D and E, the summand read at j, at j + 1 and at the two ends, and
names the summand A and its letter k only in the hypotheses tying them
together. A hypothesis `k = j -> A = B` read the usual way says what B is from
A; here the claim has fixed B, so it is read the other way: A is B with the
claim's index moved to a letter nothing holds, which the lemma keeps apart
from j (`instanced`). The other three are then read the usual way and must
agree with the claim.

The line may be said of a larger set than the range, as `SYNTAX.md` allows:
the triangular reciprocals' `sum-termwise` step cites line 1, said of every
k ∈ ℕ, for a hypothesis over {1, …, n}, and the index is in ℕ by `elfznn`
once it is in the range. The checker reads the same inclusion from the
table in `rules.rs` (`set_within`).

A line said of every index answers a lemma's hypothesis about each index
whether the step cites it or writes it as a requires line: `climnnre` asks
each partial sum to be real, and the triangular reciprocals write "for all
n ∈ ℕ, Σ(k = 1 to n) 1/T(k) ∈ ℝ" on the step. Where the line binds the
index's own letter, its body at the index is its body, and `rsp` reads it
there; `rspcv` would keep the letter apart from what it substitutes.

#### A cited item's hypotheses, as its lemma asks them

A step citing a library item applies the set.mm lemma its record names. The
lemma's hypotheses are proved from the item's, which the checker records as
supplied (`Cited::supplied`). The record's `metamath-hypotheses` pairs them
(`DATABASE.md`), each `$e` hypothesis and each hypothesis an antecedent
joins, in the lemma's order. A record without the field pairs them one for
one, in the item's order.

An item hypothesis reaches set.mm's wording by the build's own tables, and
nothing else:

- as it stands, or as the build spells it: a defined name written out, a
  plain rule of `rules::STANDARD`, such as `A ≠ B` as `¬ A = B` (`df-ne`);
- a part of it: one conjunct of what the item hypothesis says, where the
  lemma asks only that part (`simpl`, `simpr`): "A is odd" written out is
  A ∈ ℤ ∧ ¬ 2 ∥ A, and `gomeo` asks ¬ 2 ∥ A from it;
- in a wider number system: x ∈ ℝ for x ∈ ℂ, one lemma a step by
  `rules::WITHIN`;
- its sides turned: an equation a = b, or its denial a ≠ b, as set.mm's
  b = a or b ≠ a, by `eqcom` (`rules::SYMMETRIC`; `necom` under ≠).
  `angle-symmetric`'s H4 gives Q ≠ R, and `gangsym3` asks ¬ R = Q. This
  holds in the backend only; on the page, only a `restate` row turns a
  relation;
- as set.mm phrases it: by a lemma `rules::PHRASINGS` names for the asked
  fact's shape, its rows in the table's order, the first whose other side
  the entry's item hypotheses reach: n ∈ ℤ≥1 is `eluz2` from n ∈ ℤ and
  1 ≤ n, or `elnnuz` from n ∈ ℕ. The other side is taken from the entry's
  item hypotheses in order, except a membership the page says once, which comes from the
  membership rule as any step's does (`READERS.md`, membership said once);
  nothing else is settled. So n ∈ ℤ≥a is a ∈ ℤ, n ∈ ℤ and a ≤ n (`eluz2`),
  and `sum-telescopes`' (b + 1) ∈ ℤ≥a takes a ∈ ℤ and a ≤ b + 1 from its
  items and b + 1 ∈ ℤ from the rule; x ∈ ℝ⁺ is x ∈ ℝ and 0 < x (`elrp`).
  A row's lemma that implies in two steps, P → (Q → W), is read as
  (P ∧ Q) → W (`imp`). A class letter its other side leaves open is fixed
  by the entry's items in order, and a class it asks only to hold a set is
  V, its part given by the sethood rule: `card-disjoint-union`'s `hashun`
  asks X ∈ Fin, which `hashvnfin` gives from X ∈ V (X's sethood), m ∈ ℕ₀
  and |X| = m, so its entry is `H3 H5`.
  The other side may itself be phrased again, so long as each step's other
  side is no larger than the fact before it and no fact comes twice in the
  chain: `gcd`'s ¬(a = 0 ∧ b = 0) is ¬ a = 0 (`intnanrt`), a ≠ 0 (`df-ne`),
  and a ∈ ℕ (`nnne0`), its H1. A conjunction the lemma asks takes the
  entry's items part by part (`rules::JOIN`);
- read under the lemma's own letter, or at a member: a "for all" over the
  lemma's set (`r19.21bi`, its letter renamed to the lemma's first where
  they differ), or over a set the lemma's is a part of, read at the member
  by `rspcv`, its place as for a function's type below: `sum-divisible`'s
  H4 is for all k ∈ ℕ₀, and `fsumdvds` asks it for j ∈ {0, …, n}, in ℕ₀ by
  `elfznn0`; or a function's type read at the lemma's letter or at a
  value (`ffvelcdmd`, `ffvelcdmda`). Where the lemma's set is a part of the
  function's domain, the member's place in the domain comes from
  `RANGE_WITHIN` or `WITHIN`, or from the membership rule: k ∈ {0, …, A} is
  in ℕ₀ by `elfznn0`, for `B : ℕ₀ → ℤ`. A page function the citation asks
  on a part of its domain is that type, as the page gives it, from where
  the checker records it stands (`OnAPart`): `sum-extended`'s H4 at
  t := B over {1, …, p} is the page's `B : ℕ → ℝ`, read at k, in ℕ by
  `elfznn`. A defined function whose values a line says on the set,
  `for all i ∈ {1, …, m + 1}, q(i) ∈ ℝ`, is that line's "for all", read as
  any "for all" is (`DefinedValues`). A value's place in the domain
  comes from the membership rule, or else from the entry's other item
  hypotheses by the changes above: `sum-single`'s `fsum1` asks t(a) ∈ ℂ,
  where H2 says t : {a, …, a} → ℝ, and a ∈ {a, …, a} is H1's a ∈ ℤ by
  `elfz3`, so its entry is `H1 H2`. Then any change above.

An entry naming an item hypothesis the step supplies no fact for is a defect
in the record, not settled from what the step holds.

`fsump1.2`, from `sum-extended`'s `t : {a, …, n + 1} → ℝ`, is the function's
type read at k, then ℝ widened to ℂ. A set.mm phrasing new to the build goes
in `PHRASINGS` once, and every record reads it there.

A hypothesis the record pairs with `none` is set.mm's own:

- a substitution tie, `( k = N + 1 → A = B )`, which `Row::Assumed` proves;
- a naming, `F = F`, which is `eqid`;
- a class being a set, by its sethood lemma;
- a point in ℂ, a group in Grp, a graph in UMGraph: a thing in the class its
  sort names, by its `let`, as the step holds it;
- a numeral being prime, as the build decides it (`prime_decided`):
  `euclemma`'s 2 ∈ ℙ.

One of these may also reach set.mm's wording by one `PHRASINGS` row, its
other side given by the rule, or with no other side where the row's lemma
asks nothing: ({a, …, b}) ∈ Fin is `fzfi`. `in-union-singleton`'s `elun2`
asks a ∈ {a}, which `snidg` gives from a ∈ V, a's sethood. A sethood under a "for all",
∀s ∈ Y (s ∪ {a}) ∈ V, is the sethood rule at each s, carried in by `adantr`
and closed by `ralrimiva`. `ralrimiva` keeps its letter out of the scope,
bound places too, so where the scope spells it, as the item's own "for all
s ∈ Y, s ∪ {a} ∉ Z" does, the claim is shown over a letter nothing holds and
renamed back, as a sum is.

The entries pair with the hypotheses the lemma asks as the item states it:
its essentials, then each antecedent it implies from, counted as
`DATABASE.md` counts them. Where a citation reads its sentence through its
↔ or its "if", the side it reads from stands as one more antecedent; that
is the sentence's premise, with no entry of its own unless the record says
`premise` there. A letter of the lemma that no part of its statement names,
nor its `with`, is fixed by the item hypothesis its entry names:
`iff-not-from-right`'s `mtbird` asks ¬ch, and ch is what H2 denies, not
some other denial the step holds.

No lemma hypothesis is searched for. One the tables don't reach from the
item hypotheses its entry names is a defect in the record. A cited
function's type where the step writes the function as a formula,
`sum-extended`'s `t : {a, …, n + 1} → ℝ` at t := b ↦ 1/2^(b!), is the rule
as a map, `(b ∈ {a, …, n + 1} ↦ 1/2^(b!)) : {a, …, n + 1} → ℝ`, by `fmpt`
from its term's membership at every b. Each one is built from the
derivation the checker records (`Pointwise`), with b in its range's
system. Over a set that is no range, the letter is in the number system a
line the step names says the set lies inside, `U ⊆ ℤ`, by `sselda` from
that line and the letter's place in the set (`Pointwise::within`). A page
function's type asked with a wider codomain than its `let` line gives it
is proved from where the record places that line (`WiderCodomain`), not
looked for among the facts in hand.

The restatement stage cites every item from its own hypotheses (`parley
gate`), so an entry is built and checked whether or not a proof cites it.
A record whose lemma the stage reaches another way, `modus-ponens` or a
count over a property, is checked only where a proof cites it.

A side condition's quotient is placed in ℂ or ℝ by `divcld` or `redivcld`
from its parts and its divisor not being zero, which is settled like any
side condition: `telfsum` asks each 2/k to be complex for k from 1 to n + 1,
and k ≠ 0 there because k ∈ ℕ (`elfznn`, `nnne0`). A quotient a method reads
is built the same way from what the step writes (`part`), and its divisor
not being zero is the step's to write too, except where the divisor is a
numeral other than zero, which says so itself (`2ne0`, or for a longer one
`nnne0i` from its digits): the intermediate value
proof's `δ/2` is real because `δ` is, with no line saying so.

The rest of the search is bounded by how many lemmas one chain applies on top
of one another, and three is the deepest chain the corpus needs: step 1.1 of
the geometric series needs `A^0 ∈ ℂ`, by `recn` from `A^0 ∈ ℝ`, by `reexpcl`
asking `0 ∈ ℕ₀`, by `0nn0`. Splitting a conjunction applies no lemma and
spends none of it; nor does going under a "for all". What a lemma asks of
a sum's index is the one place a chain of four is allowed, as above.

## What the elaborator takes from the checker

The checker records, for each step, the page facts it settled
(`docs/CHECKER.md`). The elaborator reads them and does not find them again:

- an `instantiate` step's "for all": the sentence, the part of one, or the
  reading at a block's letter (`instantiated`);
- the place in a line a calculation link reads (`link_places`), a chain's
  pair included;
- for an exhibit, the line supplying each fact its "there is" asks
  (`Exhibit::shown`);
- for an obtain, which part of the body each part of each sentence is
  (`obtained_parts`);
- for an obtain from a line, where on it the "there is" stands
  (`obtained_from`);
- of a definition read backwards, how its right side was shown and at which
  witnesses (`unfolding`, `Unfolded::Witness`), and how the line it is
  unfolded from met it (`firsts_meetings`);
- for a cited record, the lemma the record pairs with each concluded
  sentence, applied at the record's reading of that sentence in the item's
  letters and carried to the claim as the record says the two face and meet
  (`concluded`, `facings`, `meetings`); and the line supplying each
  hypothesis, with how it met and over which set (`Cited::supplied`,
  `Supplied::meeting`, `narrowed`);
- for a cited corpus theorem, its letters (`Cited::written`, then `binding`),
  the line supplying each hypothesis (`supplied`), and for each part of the
  claim, the sentence or part of one that gives it, which way it is read and
  how the two meet (`concluded`, `meetings`); for an obtain from one, the
  sentence it obtains from (`obtained`);
- how a calculation link meets the line it cites (`link_meetings`) and which
  way it faces it (`link_facings`), read with the chain's direction: a chain
  going down is built going up (`Chain::falls`);
- of a step citing a define, which side has the define at its head
  (`define_sides`), which way a link, step or chain link faces the define's
  equation (`define_facings`), and, for a define by cases or by recursion,
  whether each condition passed holds or fails (`define_cases`), where a
  `substitute` step takes its equation from a define by cases as well;
- of a `substitute` step, which way the equation faces the line it is taken
  from (`line_facing`) or the define (`define_facing`), what it is put into
  (`start`, `into`), which way round it is put (`put.turned`), whether an
  identity element is dropped (`meeting`), and whether it makes the claim's
  other form (`made_other_form`); of one with rows, where the first row
  stands and how the last meets the claim (`substitute_ends`);
- of an `instantiate` step, each condition taken off and each value's
  domain membership, by the line that supplies it
  (`Instantiated::conditions`, `guards`), and how the instance meets the
  claim (`meeting`);
- of a `transitivity` step, the chain as the checker read it: each link's
  facing, the joints, the ends and whether it goes down (`links`);
- of a `join` or `restate`, where each part of the claim stands, which runs
  a line states whole and each part as written (`joined`, `joined_wholes`,
  `joined_claim`, `restated`);
- of a requires line reasoned from lines, how the lines give it
  (`restated`);
- of a plain `inequalities` step, or a requires line it checks, which
  written parts of the cited lines its combination adds, takes both ways
  or restates (`orders`), the rest being left out of its proof;
- of a cited "for all", the block letter it is read at (`read_at`).

A recorded fact is read where it stands (`FirstAt::written`) and matched to
what the line says in set.mm up to a renamed bound variable. Where the record
says identity elements were dropped but not where, both sides are taken
without them, meet by `same`, and `tidied` puts back what the claim keeps
(`met_as`). A fact said once, or written by no line, is settled as before. Four things stay with the
elaborator. `congruence` walks the term a substitution puts the equation
into against the aim, which the record fixes, and builds the proof at each
place they differ. `define_makes` carries a define's equation, the facts
resting on that define alone, by `held` where the record gives a facing,
which finds a fact over other bound letters by its standard form and
renames them, because the elaborator's stored equation may bind a letter
the page spells otherwise. `by_antisymmetry` looks up its two bounds, `a ≤ b` and
`b ≤ a`, among the facts by their statement; the record names the lines
but adds nothing the lookup does not find. And the membership of an applied function's argument in its
domain is proved from the record's entry for it (`domains_read`), for each
argument of a define of two as for one: the line, `let` or requires line it
names, a binder's member, a sum's range, a limit's index, or the membership
rule's derivation. A function's value through its type and its point's
membership (`SuppliedBy::Through`) is `ffvelcdm` at the two proofs the record
names. An argument the record has no entry for is declined, never searched
for: a hypothesis whose argument only a step's line places is read with the
name at that step. A function's value is proved from its type, taken from
the record's function types for the reason (`function_types`), and its
point's place in the domain, the point held, placed by the record, or said
once.

Two claims are carried one to the other with a define read at its argument
only where the record says the checker read it, and only in the claim it
says (`Reads`):

- a meeting's read-outs, each in the tree it names (`Meeting::unfolded`);
  a line is the second tree wherever the record places a term in a line;
- each define the step cites, wherever it stands, for a step by a define
  or a link citing one, which the checker met with those defines written
  out (`define_links`);
- the defines the statement writes out, in the hypothesis that names them
  (`statement_definitions`);
- inside a reason with `defines_read`, those defines, in the claim that
  names them, the caller having written the other out.

A map the page writes is read at its rule wherever it is applied. An
argument's membership is proved from the entry for the function applied
(`Applies`), never from another function's entry for the same argument.

What stays the elaborator's is every question about set.mm terms: which lemma
carries one statement to another, how a lemma's antecedents pair with the
page's hypotheses, and what set.mm asks that the page never writes, such as a
class being a set. The record says nothing of set.mm.

## Nothing a file says is assumed

A line no route builds stops the build there, with a defect naming it, and
nothing is taken as stated in its place:

- a method step `algebra` or `inequalities` decides and cannot write: "step 4
  is an identity, and algebra cannot write its proof: …";
- a requires line its method does not reach: "inequalities does not reach
  …, which this line claims it supplies";
- a step citing an item the database gives no metamath-proof for.

A gap in a method is so found at the line that has it, and not later by the
gate. Stating one in its place hid more than the gap: a requires line above
the stated one rested on nothing the kernel used, and so looked surplus to
the check that asks each line to do work.

`arithmetic` works each closed claim out exactly before proving it
(`field.decide_closed`), and what it cannot prove is reported — false,
dividing by zero, too large to work out, not rational, or true and past what
it can show, which is cited instead.

A definition with no metamath-proof, or whose metamath-proof is `biid` because its
notations make its two sides one formula, is read off a line the step cites
that already says the claim, by one rule: the line, or one of its conjuncts,
is the claim or is one with it as `same` reads two claims. That takes in a
conjunct, which `def:stdlib/geometry/congruent` and
`def:stdlib/geometry/triangle` rely on; another letter bound, since the
notation reads "b is an upper bound of S" as every s in S being at most b and
the block that proved that fixed a variable of its own; and a defined name
read as what it names where the step cites the define: `3 divides b`, with b
defined as Σ(k = 0 to n) d(k)·10^k − Σ(k = 0 to n) d(k), is the congruence of
the two sums mod 3. Otherwise the step stops: "def:perfect has no metamath-proof,
and nothing step 10 cites says …".

A lemma may conclude a three-way disjunction with one constructor, `w3o`,
where the readable "a or b or c" is built from the left: `lttri4` is
trichotomy, and `df-3or` carries it across.

An item is only as true as what it says, and a name it leaves open is read
as anything at all. `mun:stdlib/counting/card-nonempty` said `assume |X| = k + 1`
without saying what k was, and at k = −1 and X = ∅ it was false. So `parley
check` refuses a name of no known sort standing where a notation wants a
number, in any item's assumptions and any theorem's conclusion; a bound name
is spoken for, and so is the name a definition defines over.

Every written file but one assumes nothing. What is left:

| file | `$a` | what |
|---|---|---|
| `definitions.mm` | 2 | `ang`, the angle constant this corpus declares |

Completeness is not one lemma away. set.mm's `sup3` says its witness is
never exceeded and that anything below it is exceeded, where
`axi:stdlib/calculus/completeness` says its witness is an upper bound and at most every
other; between the two is a contrapositive and trichotomy, which is logic
and not a spelling. set.mm also names the witness, the supremum, and says
each thing the page asks of it in a lemma of its own: `suprcl` that it is
real, `suprub` that each member of S is at most it, `suprleub` that it is at
most any B exactly when every member is. So the metamath-proof names the witness,
`with c := sup S`: a `with` name that is none of the lemmas' variables can
only be the claim's own binder. The supremum is put in for c, each part of
what the claim then says is proved by the first of the three that reaches
it — the two said of one member or one bound at a time are said of every
one by fixing it — and the claim is introduced at the supremum. What the
three lemmas ask, S ⊆ ℝ, S ≠ ∅ and S bounded above, the step cites: the
last is "b is an upper bound of S", which names the bound, so a "there is"
a lemma asks may be answered from the step's own lines.

Continuity is `elcncf2`, which says what the readable definition says in
other words: it quantifies over ℝ⁺ where the page says ε ∈ ℝ with ε > 0, and
it puts f : D → ℝ on its right side where the page puts it in the
hypothesis. `ralrp` and `rexrp` are set.mm saying that a quantifier over
ℝ⁺ is one over ℝ with the positivity inside, and both are rules of the
standard form (`rules.STANDARD`), so what `elcncf2` unfolds to and what the
page says reach one statement, and the walk rewrites each quantifier where it
stands, under every binder around it. The typing conjunct is one of the parts unfolding
takes apart and is left there. What `elcncf2` asks first, that [a, b] and ℝ
lie in ℂ, the line saying f is continuous says as well, by `cncfrss` and
`cncfrss2`. The letters set.mm binds are the step's last: its x outside
and w inside are the page's c′ and x, so they are moved to letters neither
holds before they are given the page's, or the page's x would be caught.
Spellings are read in one direction, of what a lemma says, and never of a
claim.

The limit of a sequence is `climnnre`, which this corpus proves in
`corpus/elaboration/stdlib/proved.mm`, because set.mm's `clim2` names its index apart
from the map it reads, and a sequence the page writes as a rule in n is a map
binding n. `climnnre` states the limit as the page does — for all ε ∈ ℝ with
ε > 0 a natural number N past which every term is within ε — from
`rlimclim`, `rlim2`, `ralrp` and `rexuzre`. The value of a series is
`sersumlim`, proved there from `isumclim3` and `climuni`. Both are in
deduction form, as set.mm's series lemmas are, and a definition lemma in
deduction form assumes a formula it says nothing else about: that formula is
the step's scope, and the lemma's hypotheses are asked under it.

**What a requires line takes from the line it cites** is the fact as that
line writes it, one of its sentences or what the line unfolds to where its
reason is a definition the notation folds away (`unfolded_at`). Such a
definition may also be unfolded at a requires line written above, which
the line rests on as it rests on a cited one (R2): `requires C ≠ A:
def:triangle` under `requires B, C, A form a triangle: …`. A reason that is
only `from` is read from the lines it names. The checker counts a line
above as asked for when a `membership` line below builds on it, as
`requires |PQ| ∈ ℝ` is under `requires |PQ|·|P′R′| ∈ ℝ: membership`
(`built_on`). Five things count as the line writing it besides:

- what a line said of every member of a set says at a member the step has,
  taken apart as the line is (`part_at_a_member`, `rspcv`):
  `requires s(x) ∈ ℕ₀: from 4`, where line 4 says for all x ∈ ℚ, s(x) ∈ ℕ₀
  and more, in a step said of every x ∈ ℚ (rationals-countable, step 5);
  the member is in the line's set as a fact writes it, or by the table or
  by closure (`within`), found by matching the line's body against the
  requires line: `requires F(m + 1) ∈ ℝ: from 2`, where 2 says for all
  k ∈ ℕ₀, F(k) ∈ ℝ, and m ∈ ℕ;

- the kernel's sethood of what a let introduces: `let x be an element` and
  `let a ∉ X` give that the thing is a set, which `READERS.md` keeps off the
  page;
- what a membership implies by one lemma: a cited `let k ∈ ℕ` gives k ≠ 0;
- a membership the page says once, of a numeral, a letter or a term built
  from them (`introduced_membership`, above): `let k ∈ ℕ` gives k ∈ ℝ with
  no line saying so;
- the same claim over other bound letters: a `proof` block elsewhere took n, so the
  line saying every partial sum is real binds another letter, and the
  requires line citing it writes n. The two are one claim, and `same` says
  so (the renaming rule);
- a part: `let X ⊆ A` is read as X ∈ 𝒫A, since set.mm quantifies over the
  set of parts, and the page writes it X ⊆ A, so a requires line writing
  X ⊆ A takes it from that let.

Anything else the line gives only in other words does not count: an
equation or an inequation with its sides turned round, ℝ⁺ for "ℝ with
0 <", and every other rewording the standard form makes. The requires line
names the line that writes the fact, or a step of its own writes the
rewording. Isosceles's requires lines write the triangle in two orders,
A, C, B and B, C, A, and step 8's requires line for A ≠ B rests on the line
above it saying A, C, B form a triangle, which writes it, not on B, C, A,
which writes B ≠ A.

`mun:stdlib/counting/card-remove` is `hashdifsnp1`, which states it whole: the size is given
as k + 1, so nothing asks that X be finite. `mun:stdlib/counting/card-nonempty` is
`hashgt0elex`, which asks that the size be positive. The page never says so,
and it follows from the line the step cites, `|X| = k + 1`: `settle` reads
`0 < |X|` through that equation as `0 < k + 1`, which `nn0p1gt0` gives from
k ∈ ℕ₀, and the congruence carries it back. Only an equation the step cites
is read this way, and only a term built from others is replaced, never a
name, whose value a `substitute` line puts in its place where a reader can
see it.

`thm:proofs/wiedijk/subsets/powerset-split` has no set.mm label, and is proved in
`proofs/wiedijk/subsets.proof` the way a reader proves two sets equal: each inside
the other. A subset of X either leaves a out, and is a subset of X ∖ {a},
or holds a, and is a subset of X ∖ {a} with a put back; each subset of
X ∖ {a}, with or without a, is a subset of X. Every step cites an item one
set.mm lemma states. Putting a subset with a put back into the image is
`elrnmpt1s`, which names its map and what it reads the map at only in its
hypotheses, so the map is read back out of the naming, and where it is read
comes from the line the step cites.

`thm:proofs/wiedijk/subsets/powerset-split-disjoint` is proved in `proofs/wiedijk/subsets.proof`. Its step
`a ∈ S ∪ {a}` rests, in the kernel, on a being a set, and a is a set there only
because it is an element of X: in set.mm everything is a set, numbers and
points included, so `elex` gives it from `a ∈ X`. A reader told `let a ∈ X`,
with X a set of numbers, does not think a is a set, and `READERS.md` says the
kernel's use of it is apparatus: `run` seals a's sethood as a sort, and the
step names nothing for it.

A method that cannot write a step stops the build at that step, so what a
file holds is what was built.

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

## The order things are tried in

Where more than one proof would do, the one written is the first a search
reaches, so the order of each search is part of what a proof comes out as.
The orders follow five rules, and each search below is one of them applied.

1. **What the step names comes before what the scope holds.** The facts a
   lemma is answered from (`with_cited`) are, in order: each line the step
   cites, in the order the justification writes them, whole and then its
   conjuncts, left to right; then each `requires` line in the order written;
   then the scope's facts in the order they were established. A theorem's
   hypotheses come in statement order, and then the conjuncts of each; a
   block's opener comes after what held outside it; a proved step comes
   after everything before it. A lemma's open antecedent takes the first
   fact that fits. A witness, and every fact a cited item asks, is
   taken from where the checker recorded it (`Cited::supplied`,
   `Cited::firsts`, `Cited::unfolded`), never searched for among the lines
   or the scope. An inequality's combination is the checker's
   (`CheckedTheorem::orders`). Its certificate eliminates atoms in the
   order the cited facts first name them, and of the combinations that contradict
   takes the one resting on the most cited lines, since every line a step
   cites must do work (R3), then the first of those.
2. **As written comes before read another way.** A line is matched as it
   stands before as the standard form reads it (`opened`,
   `unfolds_from`); an equation facing the way it is written before turned
   round (`substitute`); a seed as the metamath-proof writes it before
   read through (`in_other_words`).
3. **The nearer reading comes before the deeper one.** `apply_lemma` fits
   the claim to a lemma's conclusion at each level before peeling another
   antecedent, so a match at an outer level beats one further in. At one
   level, where the claim fits both sides of a biconditional, it is read as
   the side whose pattern fixes more constructors: `lemul2`'s `( C x. A ) <_
   ( C x. B )` before its `A <_ B`, which fits any inequality, and
   `ralrnmpt`'s "for all y ∈ ran F" before its "for all x ∈ A". On a tie the
   near side is read, turned.
   `allowed` takes the innermost scope a lemma's disjointness conditions
   permit.
4. **The cheaper route comes before the costlier.** Where the routes for a
   claim are alternatives, they are tried in a fixed sequence, and the first
   that builds is the proof:
   - `settle`: a fact exactly; an equation of a term with itself, or one held
     turned round; a numeral's membership worked out from its digits; a set
     from its structure; a membership a `requires` line wrote in another
     system (`bridged`); a compound's membership from its parts; the claim
     over other bound letters; and, with depth left, its conjuncts, a
     universal generalised, a function's type the record holds, the fact in
     a narrower system carried up, the one lemma `rules::PHRASINGS` names
     for set.mm's wording, and last a rewrite by an equation in hand.
   - `apply_lemma`, where the conclusion does not fit as written: through an
     existential, at the seed the metamath-proof gives, through a conjunct, a
     universal generalised, in other words, and last with an identity
     element left out (`as_tidied`). A cited record is applied at the
     record's reading of the sentence, in the item's letters, and carried to
     the claim as the record's meetings say (`recorded_library`):
     mod-remainder at r := 0 gives q·N + 0 = A, and the meeting drops the
     + 0 to give the claim q·N = A. An obtain is applied the same way, at
     the sentence it obtains from (`obtained_library`). What a citation asks
     is not searched for: each hypothesis of the cited item, the kind of
     each thing it names, a reading's premise and a folded definition's
     right side are proved from the record, and a record that does not
     give one is a gap in the build.
   - `prove_field`: the two sides as one polynomial, then a cited line
     scaled, crossed, or summed.
   - a `requires` line (`by_its_reason`): read from the lines it cites before
     the scope is asked, since the scope may hold the same claim for another
     reason.
5. **A table is walked in the order it is written.** `rules.rs` says so for
   every table (an entry is not moved without a reason), and where a table
   is walked the order decides: `rules::CARRIERS`, which runs from the
   narrowest system a thing is known in, ℕ ⊂ ℕ₀ ⊂ ℤ ⊂ ℚ ⊂ ℝ ⊂ ℂ, so the most
   precise fact is the one a membership rests on; `rules::PHRASINGS`, where
   the first row matching a fact's key is the one read; `rules::STANDARD` for the standard form (rules
   that ask nothing before rules that ask something), `WITHIN`, `SYSTEM_OF`,
   `IMPLIED`, `OTHER_FORMS` and `RANGE_WITHIN` for what a membership says. An item's
   `metamath-proof` is tried clause by clause in the order the record writes it
   (`targets::clauses`), which is the database's order to decide.

A lookup by key, an exact fact, and a loop that needs every candidate
depend on no order, and are not listed.

Proofs are written compressed. In deduction form every line is an implication
whose antecedent is the whole scope, and in normal format that antecedent is
written out in full at every use — three nested scopes make it about ninety
tokens, written perhaps two hundred times. So size is driven by copying the
context and grows with steps times scope depth, and the compressed format
disposes of it. The 27 elaborated proofs under `corpus/elaboration/proofs/` come to
371 KB and the largest,
`thm:proofs/wiedijk/triangular-reciprocals/triangular-reciprocals`, is 89 KB; in normal format each is larger by
orders of magnitude, since nothing about the proof changes and only the
repetition is written down differently.

The elaborator never writes normal format. A proof is built as steps
(`spell::Step`), each a label applied to the steps it takes and sharing them
rather than copying them, and the compressed file is written from those
(`compress::shapes_of`). So what a proof costs to build follows its distinct
parts: the intermediate value theorem is 63 million labels written out and
3,030 distinct subproofs, and `parley build metamath` makes it in 1.7 seconds and
0.5GB, reading set.mm included. As a
step is built, each part is checked against the kind its label takes, so a
proof handed where a class belongs fails at the call that made it rather
than in the verifier.

It verifies faster too, because a step that was kept is not checked again.
What makes it safe is that the proof written is the proof that was given:
`compress::expand` reads one back, and `tests/compress.rs` asks that of
every proof in the corpus.

It does not make the expansions smaller. There are still six hundred and
nineteen proofs of `1 e. NN0` in that one step; the file names the first and
points at it.

**Two elaborators need not agree byte for byte.** Hand and program
elaborations of the same theorem do not match, and the multiplier is a count
of closure-method steps rather than anything about the proofs. A hand proof
factors — odd-square's algebra is two lemmas proved beside it and cited — and
the program inlines, because it emits one `$p` per theorem and has no notion of
a lemma worth extracting. So the size is a property of a program that never
factors, measured against a person who always does, and verifiability is what
an elaborator can be held to.

## What the tools check

What checks the tool and what checks the corpus are kept apart. `cargo test`
is whether the tool is right: the planted defects the checker must catch
(`tests/planted_check/`), with every message the checker writes said by
one of them or listed there as one no edit can plant, the planted defects
the elaborator must report
(`tests/planted_elaborate.rs`), the planted defects each of the gate's other
stages must catch (`tests/planted_gate.rs`), that a compressed proof is the
proof it was made from (`tests/compress.rs`), and that the hand elaborations
write their files (`tests/comparison.rs`). `parley gate` is whether the corpus is right, in eight
stages: the checker over the whole corpus; every artifact built afresh and
compared with the file in the tree; every set.mm label the database names;
that every library item is cited by a proof or tested in `tests/stdlib/`
(`DATABASE.md`); that no elaborated proof or test takes a step as stated
unless "Steps taken as stated" above records it; a verifier over every
proof the elaborator has written, all of them joined, after asking that
each file reach every label it uses through its own inclusions, since
joined each sees the others' (`intermediate-value` used `proved.mm`'s
`gdivcanx` and included only `abs-bounds`); and that every library item with a metamath-proof
gives its metamath-proof what it asks, by a theorem restating the item and citing
it from its own lines, built and verified (`src/tools/restated.rs`); and
that every requires line is needed, and every pair naming a variable for
itself (`SYNTAX.md`, no pair says what goes without saying), each taken away
in turn and its theorem checked and elaborated without it
(`src/tools/needed.rs`, "Lines taken away" below). `scripts/precommit.sh` runs both.

`tests/mutation.rs` asks the tools of pages made wrong on purpose, and is
run on its own, not before every commit: about 8,600 mutants, each one
edit of a proof (a numeral one more, an order turned or made strict, a
number system narrowed, a cited line or item another or left out, a
hypothesis taken out, two values of a citation swapped). Each the checker
accepts is elaborated, and each the elaborator builds is verified with only
what its file includes. A mutant both accept that the verifier refuses, an
elaboration that panics, and a file that assumes anything are faults of the
tools, and fail it; the rest of what passed is listed for reading. It found
an `obtain` whose claim the elaborator set aside for the existence's body,
so a line claiming `d > 2` was built as `d > 1`; an `obtain` from a line
with no "there is" in it that panicked; the include above; and a checker
search that ran for hours where a step cited the wrong line. The search
takes up first the hypothesis the fewest facts fit (`src/citing/supply.rs`),
and how far one search goes is counted: `tests/search_size.rs` holds the
corpus under a limit, and this test holds the mutants under another.

A route gives back `Route::Declined` when it does not apply, and a caller that
used one as though it were what the route builds would have a proof that is
not one. The compiler is what refuses that, the way it refuses an `Option`
used as the value it may hold: a `Route` is not a term or a proof, and it is
`#[must_use]`. Running
out of kernel variables is a `Problem`, not a decline: it is the tool at its
limit, and never happens on a run where nothing is wrong.

The elaborator also checks what it builds as a verifier would, line by line
(`Builder::fault`): as each line's proof is kept, and the theorem's at the
end, every label in it must be handed, for each essential hypothesis, a
proof of that hypothesis with the label's variables filled in, and no two
variables the label keeps apart (`$d`) may be given terms sharing a
variable. A step that fails is a defect at the line that kept it, where the
verifier names only the theorem. What a step says is held as a print of its
tokens, not the tokens: the check adds about a quarter to the build's peak
memory, where held as tokens it more than doubled it. A step resting on a theorem of the corpus cited
from another file, whose statement the builder does not hold, is not checked
there; the verifier still is.

The verifier is the only stage that is evidence the elaborator is right rather
than consistent. The others read the corpus against itself or against a list of
names, and a proof that assumes nothing and proves the wrong thing passes all
of them — which has happened: an `arithmetic` step emitted `1 = 1` for a claim
about `( 1 x. ( 1 + 1 ) ) / 2`, and the assumption count reported it as a win.

`tests/planted_elaborate.rs` is there because nothing else watches what the
elaborator does with a defect. Taking a step as stated is right where it has no
method for it and wrong where the text is wrong, and the difference is what
`Problem` and `Route::Declined` are for: a defect is passed up and nothing
carries on past it, a route declining is returned and asked about. Each case
reads the corpus through an overlay, makes one edit, and requires that
elaborating fails with a message naming where. A case that elaborates cleanly is the failure it is looking for.

### Provenance: what each proof rests on

`GOALS.md` decision 9 says the kernel proof is derived from the readable text.
That is a property of every fact a proof uses, and the elaborator checks it
because every proof carries what on the page it rests on.

A proof is a `spell.Proof`: its text, and its **origin** — the things a reader
can point at that went into it: a hypothesis (`H1`), a block's assumption
(`S`, or `4 assumes` where the text gives it no label), a proved line (`3.1`),
a requires line (`requires@47`, the record's name for it, under which the
elaborator also keeps the line in scope once proved, where the record places
a fact in it). Library labels are never origins. A proof is
not text, and `str` and a format refuse it, so code that handled one as a
string cannot quietly drop what it rests on. `Builder.seq` builds terms and
proofs alike and tells them apart by the last token, which reverse Polish makes
decisive: a term ends in the constructor that builds it, a proof in the
assertion it applies. A proof put together from proofs rests on the union of
what they rest on.

An origin begins where a page item does. `seal` gives a proof the item it now
stands for, and from then on it rests on that item alone: the hypotheses in
`run`, a block's assumption where `widen` conjoins it, an obtain's source and
what it introduces, a step's result, a block's result, and a requires line
where it is proved. A conjunct taken out of a fact has that fact's origin. A
lemma whose antecedent *is* the scope — `readdcl` asks `( A ∈ ℝ ∧ B ∈ ℝ )`, and
the triangle inequality's scope is exactly that — uses the hypotheses by
standing under them and looks none up, so such a proof rests on everything the
scope says. A variable antecedent bound to the scope is the context a
deduction-form lemma is stated in, and uses nothing. Only a first antecedent
the lemma implies from stands in the scope's place, so that the lemma then
reads `scope → claim` as it stands; one it states a biconditional with, as
`elnnz` does with `( N ∈ ℤ ∧ 0 < N )`, or asks after another, is discharged
as any antecedent is, by `id`.

Three rules follow, each a defect naming the line. R1 and R2 are checked
where the proof is sealed, and R3 is the checker's. A step's proof, a
block's, and an obtain's source all pass through
one `check_step` in `src/elab/provenance.rs`, which applies R1 and then
seals; what it allows is `named`, the step's entry in the checker's record
of what each step, block and requires line may rest on
(`CheckedTheorem::rests_on`), with the sorts in scope; `in_hand` narrows the
step's table to the same set while it is built. A requires line is checked
by R2 where it is proved (`discharged_by`); what it allows is the requires
line's entry in the same record (`reason_allows`).

- **R1 — a step rests only on what it names**: the lines it cites, its own
  requires lines, the sorts in scope, and the memberships the page says once
  (`membership@`); a block also on its own steps, what it
  assumes, and what a `join` closing it names (requirement 8). *step 3 rests
  on 1, which it does not name.*
- **R2 — a requires line rests only on its reason**: the lines its reason
  cites, and the step's requires lines written above it, which `parley check`
  also lets one line discharge from another (`SYNTAX.md`). Both tools read
  which lines are above from one place, `Step::requires_above`. `supplied`
  proves a step's requires lines in the order written, each with those above
  it in hand; asked again while one is being proved, it answers with what
  that line was given, and what the lines below made in an earlier pass is
  kept from it, in its facts and in what is written (`written`), so a line
  never rests on one below. A line whose reason is a
  method or an item is proved as the step it would be (`requires_as_step`,
  `as_a_step`): its fact the claim, its reason the justification, the method
  chosen and run by the route a numbered step takes. Among the lines it cites
  are the requires lines above it, each known by the proof `supplied` sealed
  as that line, with what each says, as a cited line's is; two terms
  differing is taken only from a line the requires line cites (`METHODS.md`),
  so a disequality above is not among them. So `requires sin(∠PQR) ≠ 0:
  inequalities` stands on `requires sin(∠PQR) > 0` above it, and `requires
  m·n ≥ 0: inequalities` on `requires m·n ∈ ℕ`; `requires A > 0: inequalities, from D1,
  C3` reads the sum D1 names as a step does, and `requires 1 − a ≠ 0:
  algebra, from H2` rescales `a ≠ 1` as a step does. What that route reports
  of the line is said of the requires line. Only a reason with no step form
  is read apart: a bare `from`, a definition folded into the line, and a
  define giving its function. *the requires line rests on 1, which it does
  not name.*
- **R3 — everything a step names does work.** One part holds of every step,
  whatever its reason, and the checker judges it: a requires line says what
  the step's other lines do not (`check_repeated`). What the step has without
  the line is the lines it cites, the requires lines above it, the lines below
  it whose reason is a bare `from`, and what each of those implies (`READERS.md`,
  what a membership says); a line below with any other reason may rest on
  this one, as `2^p − 1 ∈ ℕ: mun:prime-nat` rests on `2^p − 1 ∈ ℤ` above it.
  So `requires A ∈ ℂ: membership` under `requires A ∈ ℝ` is refused, and so is
  `requires f(c) ∈ ℂ: from 14` on a step citing line 14, which says f(c) ∈ ℝ;
  a letter's or a numeral's membership is not written at all (`said_once`). What
  only the step's own citations give is not in hand on a requires line below,
  which sees its own reason and the lines above it (R2), so a line saying it
  is refused only where no line below needs it: none cites a record asking it
  (`citing::asked`), and none has a method asking it of the terms it names
  (`built_on`). The checker judges it of every step: checked as a theorem of
  that one step, the step finds something wrong without the line
  (`check_requires_work`). The rest is by what the step does:
  - the checker, on a step citing an item: the item's statement says what is
    needed. Each cited line and each requires line is taken away in turn and
    the step checked again, and one whose absence changes nothing is surplus.
    A requires line is also asked for where a requires line below it builds
    on what it says by a method that asks it: a membership or a term not
    zero, where the line below holds the term inside what it says and cites
    `membership`, `inequalities` or `algebra`, and an order, where the line
    below cites `inequalities` (`built_on`). A requires line citing an item
    is checked as a step citing it is, from the lines it cites and the
    requires lines above it, with the same facts read from them.
    A "there is" given by an instance needs the instance in the domain, so a
    witness's membership is at work. So does the membership of a name a
    summand is built from and its sum does not bind, where the item reads a
    function hypothesis, `let t : {a, …, b} → ℝ`, as that summand
    (`family_asks`): the hypothesis says every term is real, the page does
    not write that, and the elaborator builds it from those memberships as
    it builds a compound's from its atoms'. Where the value holds no name a
    membership could be asked of — 1/T(k), with T a defined function — the
    hypothesis is said whole, as a requires line "for all k ∈ ℕ, 1/T(k) ∈
    ℝ", and that line is at work when its body, with defined names written
    out, is the value read at the name it binds. An `obtain` citing an item is read the
    same way, except that what it claims is the body of the item's "there
    is", so in place of the conclusion the checker asks that the item give
    one from what the step names: `def:stdlib/divisibility/odd` gives one only from a line saying
    n is odd.
  - the checker, on a step that exhibits, instantiates or unfolds a define:
    what the step puts somewhere is shown to belong there, by a line it
    cites or requires, as an item's hypothesis is, a numeral's facts and a
    built-up term's included (`READERS.md`, dull facts).
    `exhibit` claims "there is d ∈ ℤ with d > 1, …", and its lines say
    each part of the body at one value, the value's domain among them:
    sqrt2-irrational's 2.16 writes `requires 2 > 1`, and 2 ∈ ℤ, a numeral's,
    is said once (`check_exhibited`). An equation whose sides are one term at the value
    is said by nothing and needs nothing, as `settle` proves a term equal to
    itself without a line: Lagrange's 11.2 exhibits a = g for gH = aH.
    `instantiate v := t in line L` asks t in what v ranges over (`SYNTAX.md`),
    as intermediate-value's 16.4 writes `requires −f(c) ∈ ℝ` for ε := −f(c)
    (`check_instantiated`). A step citing a define with parameters, itself
    or on a calculation line, asks each argument in its domain, as
    mean-value's 16 cites line 1, a ∈ [a, b], for F(a), where a numeral or
    a letter in a number system the domain holds is said once; a recursion's
    domain is its step's index, so a(k + 1) asks k ∈ ℕ₀ and a(0) asks
    nothing (`check_define_domains`, `step_index`). An argument holding a
    sum's index is not asked: it is a term of the sum, whose values are a
    family's, as a summand's are. The letter of a claim said of every member
    is asked like any argument, and the claim's binder says where it lies.
    Each says which fact is missing, printed from the tree the check built
    (`Grammar::print`): "step 2.16 exhibits d := 2, so it needs 2 > 1, and
    nothing it cites or requires says it". The printer writes each node by
    its notation's plain pattern and brackets a child at a pattern's edge by
    the parser's own precedence, and `tests/print.rs` reads every formula
    the corpus claims or requires, prints it and reads it again.
    The elaborator's messages say its kernel terms the same way (`spoken`):
    each notation's `metamath-builds` read backwards gives the pattern a term came
    from, the longest first, so ∠QPR is not read as an absolute value; a
    name is the one the page gave the term or bound the letter under, and a
    group's operation is read through the parts its `let` line names. A
    reading is used only where the page reads it back as itself, which is
    what tells |x − c| of two numbers from |PQ| of two points, and a term
    with no reading is said in set.mm's spelling whole. "nothing says ∠QPR
    ∈ ℝ, which this step needs" was said of
    `( abs ` ( ( B - A ) ang ( C - A ) ) )`. A citation no clause of an item
    reaches says why each clause stopped: "no clause of def:series-sum gives
    what step 5 claims: cannot settle 1 / T(k) ∈ ℝ". `tests/said_back.rs`
    elaborates every theorem with each sentence its steps claim said back
    and read again.
  - both, where both answer one question: what a line implies besides
    itself. Both read one set of tables
    in `rules`: what a membership in a number system says (`WITHIN`,
    `IMPLIED`), and that a part of a set and a member of its power set say
    each other, as a point on a line and a member of the line do
    (`OTHER_FORMS`), the checker reading each row's two forms and the
    elaborator its lemma: `gsspw` with the set proved a set (`made_a_set`),
    `glineon` and the others with the point proved a complex number. The
    kernel keeps no record of which notation wrote a term, and "P is on line
    AB" is "A, B, P are collinear" there, so the elaborator asks of every
    reading of the term.
    A line saying a letter is in a range says it is in the range's system
    as well (`SYNTAX.md`): ℤ, and ℕ for a range from 1 and ℕ₀ for one
    from 0, as a letter introduced in a range is an integer said once
    there (`RANGE_WITHIN`, read by the checker's `introduction` and the
    elaborator's `range_system`); and so is a sum's index, a whole number
    as the sum runs over its range, as a family's values are read
    (`in_family`).
  - both, where both ask one search: what a record a requires line cites
    asks of it, and what a record an obtain cites says there is. Both ask
    `src/citing/` (`asked`, `obtained`), and both have the page's trees from
    one front end (`GRAMMAR.md`, "One front end"), so what can differ is
    what each hands it: which lines a citation names, and which defines are
    written out, only those the citation cites (`SYNTAX.md`). The build takes
    the checker's answer (`CheckedTheorem::cited`, `cited_requires`).
    A definition that unfolds is not asked: the elaborator reaches the
    existence an obtain of one claims from the claim itself. Page trees are
    compared in one standard order (`matching::standard`), as the
    elaborator's terms are: a spelling whose metamath-builds is another's with the
    holes exchanged is read as that one, so `x > 0` is `0 < x`, taken from
    the notation's `metamath-builds` line and not named in the code. A spelling
    that, holding another in one hole, is a third's metamath-builds is read as the
    third, where the third binds a letter: `∏(k ∈ {a, …, b}) t` is
    `∏(k = a to b) t`, and `Σ(k ∈ {a, …, b}) t` is `Σ(k = a to b) t`, so an
    item stated either way is cited at either. A divisibility of a
    difference is a congruence in the kernel too, and `|P − Q|` a distance,
    but the page says each as its own claim, and they are compared as
    written. Only comparing
    reads it so; a tree prints as the page wrote it. An equation, or its
    denial, is searched either way round (`either_way`), since which way a
    pattern is read is decided by what is matched after it.
    `tests/invariance.rs` rewrites the proofs in ways that keep what they
    say — operators unspaced, an order or an
    equation turned round — and asks that both tools still accept them, and
    that Lean does (`LEAN.md`).

What a line is *used for* is known too, though nothing reports it: a numbered
line whose every use is by requires lines, or by the hypotheses of items
other steps cite, is a dull fact by `READERS.md`'s definition and is written
as requires lines at each use. The corpus keeps only the kind `READERS.md`
names as the exception, a fact said of every member whose reason needs facts
at the member.

`tests/planted_elaborate.rs` and `tests/planted_check/` plant one case of each rule, and each
is confirmed to have elaborated or checked cleanly before its rule existed.

R1 and R2 are enforced twice, and the planted cases above reach only the
first: `settle` is offered what the step names and nothing else, so a
plant that breaks either rule is caught by the search finding nothing. The
rule checked where the proof is sealed is what catches a route that reads
the scope without asking `settle`, and the nets in `tests/planted_elaborate.rs` plant
one case of each with the search offered the whole scope. Each builds
silently with its rule taken away as well, so the rule is the only thing
catching it.

### Lines taken away

The checker asks of a requires line whether its step needs it, checking the
step as a theorem of that one step (`check_requires_work`). The gate's last
stage asks the same of the whole theorem: it takes each requires line of
each proof away in turn and checks the theorem it sits in again, read from
the edited file against the corpus read once. A line the checker does not
complain of is reported. What the page needs is the checker's to say: a
line the checker does without and the build does not is a fault in the
build, and is fixed there.

Two lines of one step can stand in for each other, each surplus alone and
not both. Where a theorem has several surplus lines, each after the first is
asked again with those already found surplus taken away too, and reported
only if it can go with them.

A line needed only by a surplus line is needed while that line is there, so
it is reported once the surplus line is gone, in the next run.

The stage runs in ten seconds over eight workers, and reads no set.mm.

### What they do not check

**That an element is a set.** set.mm has everything a set, so `a ∈ X` makes a a
set by `elex`, and a name a step introduces is a set by `vex`, where a reader
told `let a ∈ X` with X a set of numbers does not think a is one. `READERS.md`
decides it — the kernel's sethood of an element is hidden apparatus — and
`let a ∉ X` and `let x be an element` are how a statement introduces such a
thing: `hypothesis_node` reads each as the thing being a set as well, which
the page never writes. The elaborator proves a term a set from its structure
and from those facts, and never asks the page for it; the checker's reading
of sorts reports a page that claims an element of a set of numbers is a set. See *What a
file states rather than proves* for the proof this let back into `proofs/`.

**Library items no proof restates.** The last stage restates each library
item with a metamath-proof as a theorem of its own, and thirty-one it cannot, because a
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
- A property: `stdlib/sets/set-builder`, `stdlib/sets/part-builder`,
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
angle read unsigned. The angle is a constant this corpus declares — `ang`, in
`definitions.mm` — and the items set.mm does not state are proved in
`corpus/elaboration/stdlib/proved.mm`: the four `isosceles` cites, the three of
the angle sum, and those of Pythagoras, each group in a block of its own. All
three proofs elaborate and assume nothing. The SMSG postulates the page reads
are proved there too, in `postulates.bridge`, with the order facts the page
proofs take for granted.

What that costs is non-degeneracy: `angval` wants both arguments non-zero and
`ang180` wants three points pairwise distinct, so `def:stdlib/geometry/triangle` elaborates to
a conjunction taken apart at nearly every step. Synthetic geometry says "A, B,
C form a triangle" once and is done.

## Keeping set.mm where the tools can see it

The gate's labels stage (`src/tools/labels.rs`) reads 609 labels — every token
of a `metamath-proof`, a `metamath-builds` or a `defines`, which are machine-read and so name nothing else,
plus what the rule tables in `src/rules.rs` list — and asks set.mm whether it
has them.

A notation's `metamath-syntax`, and a method's `metamath-proof`, is prose meant for a person and names its labels in a sentence, so
it is read only as far as it is certainly naming them: the leading entries that
are a single label-shaped word, stopping at the first that is not. That gives
`wrex` out of `wrex, and wrex under wn` and nothing out of `the cited item's
own label, with substitution`.

set.mm is 51 MB and belongs to metamath, so it is not committed: say where it
is with `SET_MM`, or leave a copy or a link at the root of the working tree.
Missing, the stages that need it say so and the gate is not green: a gate
that skipped them would be saying green about a thing it had not looked at.

What checks these proofs is not code this project wrote. The verify stage
(`src/tools/verify.rs`) runs `metamath-rs`, the verifier of metamath-knife,
which the Metamath project maintains, as a library inside `parley`. It is
handed set.mm and every built file in memory, each under the name the others
include it by, and verifies every proof — the elaborated theorems,
`proved.mm`'s lemmas, and the hand elaborations kept for comparison — in
about three seconds, most of it reading set.mm.
Which files the joined one includes is read off the `$[ ... $]` lines rather
than listed: a proof nothing else includes is a root. A list written down
would leave the gate green on the day a proof was added and not read.

## What the expansion language has to have

1. **Scopes, not just steps.** The expansion of a step is a function of the
   step and of the scopes it sits inside, not of the step alone.

2. **A path-directed congruence.** `substitute` needs the path from the root to
   the occurrence and one congruence lemma per step along it.

3. **A fold for chains.** `calculation` is a fold of transitivity lemmas chosen
   by the relations in the chain.

4. **Witness introduction.** Using a definition to conclude an existence claim
   is `rspcev`, and the membership the `requires` lines carry is its side
   condition.

5. **A normal form for `algebra`.** Atoms into ℂ, one structural lemma chosen
   by the shape, then the numerals — a fixed order, covering every shape the
   corpus contains, with no search.

6. **A `def:` may be a theorem.** Unfolding costs a step and can fail, where a
   definitional replacement could not.

7. **One statement form for every theorem.** Hypotheses conjoined into an
   antecedent, never made essential hypotheses.

8. **Some steps are read by their block.** A step `contradicting` a line
   closes a `contradiction` on the two, and ends a case with the formula the
   other cases claim. So the expansion of a block is not the concatenation
   of the expansions of its steps, and a method's specification has to say what
   it does in each block that can contain it.

9. **An obtain is indexed by how many names it introduces, and renames every
   one of them.**

10. **An orientation policy.** The kernel's definitions write their equations
    the opposite way from the corpus, so an elaborator has to turn an equation
    round and commute a product without either appearing in the text.

11. **`substitute` takes a target.** The claim is the default, not the only
    choice.

12. **A fixed shape for a comma list.** Three conjuncts may be one `w3a` or two
    nested `/\`; nothing in the readable layer decides, so the expansion
    language has to.

13. **The claim read as a function of a variable.** `induction` needs the claim
    at four instances of the variable, and the text writes none of them.

14. **A step may have to be hoisted out of its scope.**

15. **A definition is read whichever of three ways the claim asks for**, and
    its metamath-proof may name more than one lemma.

16. **A name introduced is not the letter it is spelt with.** The kernel has to
    see two names where the text writes one.

17. **A name and its equation.** `define` introduces a name, the proof is about
    the name, and the standard form reads the name as the thing where a lemma
    needs to see inside, by the equation.

18. **A chain may change relation partway.**

19. **A standalone `proof` block is a generalisation**, and which of the two it is is
    settled by whether the block is a part of something.

20. **The corpus and set.mm may state one fact as two formulas.** Four kinds. A
    *rearrangement* is the same operators permuted, and `corpus/db/notation.records`
    names it with `commutes`. A *named equivalence* is two constructs set.mm
    proves equal, and something has to point at the theorem that does. A
    *rebuilt quantifier* is neither and needs a proof, which is why
    `thm:stdlib/divisibility/prime-factor` is not a gap a table could close. A *rescaled denial* is
    the normaliser's, since the polynomials decide it.
