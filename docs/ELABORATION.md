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
largest peak are each file's own, counted on its thread. What the checker decides of a
proof's shape, the block each step stands in and where each define is in
scope, the build is handed rather than working out again
(`checker::record::CheckedTheorem`). A
theorem is named in full, by its proof file and its own name:
`proofs/wiedijk/sqrt2-irrational/odd-square`. `parley gate` checks what was built, and
its second stage builds everything afresh in memory and compares it with the
files in the tree, so an elaborator broken while the built files are left
alone fails the gate. `parley evaluate metamath [<name> …]` runs the verifier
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

The checker records, for each step, the page facts it settled
(`docs/CHECKER.md`). Each backend reads those it needs (`CHECKER.md` says
which) and does not find them again:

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
  (`start`, `into`), which way round it is put (`put.turned`), how
  what it makes meets the claim, with each tree's rewrites, an identity
  element dropped or a fact in its other form among them (`meeting`); of
  one with rows, where the first row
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

Two claims are carried one to the other with a define read at its argument
only where the record says the checker read it, and only in the claim it
says (`Reads`):

- a meeting's read-outs, each in the tree it names (`Meeting::unfolded`);
  a line is the second tree wherever the record places a term in a line;
- each define the step cites, wherever it stands, for a step by a define
  or a link citing one (`define_links`);
- the defines the statement writes out, in the hypothesis that names them
  (`statement_definitions`);
- inside a reason with `defines_read`, those defines, in the claim that
  names them, the caller having written the other out.

A map the page writes is read at its rule wherever it is applied. An
argument's membership is proved from the entry for the function applied
(`Applies`), never from another function's entry for the same argument.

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
  scope and the memberships the page says once; a block also on its own steps, what it assumes, and what a `join`
  closing it names.
- **R2 — a requires line rests only on its reason**: the lines its reason
  cites, and the step's requires lines written above it
  (`Step::requires_above`).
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
    one from what the step names: `mun:stdlib/divisibility/odd-form` gives one only from a line saying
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
  - both, where both answer one question: what a line implies besides
    itself. Both read one set of tables
    in `rules`: what a membership in a number system says (`WITHIN`,
    `IMPLIED`). A part of a set and a member of its power set, and a point
    on a line and a member of the line, are not implied: each pair is one
    formula, read in its standard form (One formula in several spellings).
    Metamath crosses between the two where a meeting notes the rewrite, by
    the row's lemma: `gsspw` with the set proved a set, `glineel` and the
    others with the point proved a complex number. Lean writes the two
    alike.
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

## Lines taken away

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
