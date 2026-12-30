# Syntax of the readable text

`READERS.md` fixes what a step must contain. This document fixes how it is
written down. It records only what has been settled by writing pilots; a
rule is added here when a pilot has needed it and the decision has been
taken, and changed when a later pilot shows it to be wrong. Anything not
here is still provisional and lives in the pilot that needs it.

Every example set apart in a block is one the tools accept. Its fence says
what it is: `proof` for text of a proof file, which is found line for line
in a proof the build checks and verifies, the theorem it is quoted from or
one of `tests/docs/` written for it; `records` for text of a records file;
`grammar` for productions. A line `...` stands for lines left out.
`tests/doc_examples.rs` fails on an example no proof says, and on a block
whose fence says none of the three, so an example is changed with the proof
that says it.

## The skeleton is the text

The stored text is the **skeleton**: every line of it is a field that the
elaborator reads, and it contains nothing else. It is also the text a
person reads. It must pass the acceptance test of `READERS.md` on paper,
without a viewer.

A viewer may show a **rendered view** of the skeleton: the fields read back
as sentences, the statement of each cited item pulled in from the database
at its pointer, and links on every pointer. The rendered view is a
convenience. It adds no information, it is never authored by hand, and
nothing may depend on it. Where the skeleton is hard to follow, the skeleton
is at fault, not the viewer.

The statement of a cited definition or theorem is a property of the
database item, not of the proof that cites it. It is not copied into the
skeleton, because a copy would drift from the item.

## Theorems

A theorem is a name, its hypotheses, and its conclusion. A theorem may be
headed `lemma` in place of `theorem`. It is then a lemma, proved the same
way and cited `lem:`.

```proof
theorem even-square
  let n ∈ ℤ                    (H1)
  assume n² is even            (H2)
  then n is even
```

- A `let` line introduces a variable and says what it is: `let n ∈ ℕ` for
  an element of a named set, `let a ∉ X` for a thing of the sort X holds
  that is not in X, `let x be an element` for a thing whose sort the text
  decides, `let A be a set` for an arbitrary set, `let
  A be a point` for a point of the plane, `let f be a function on A` for a
  function known by its domain alone, `let f : A → B` for a
  function with its domain and codomain, `let f : A → B be one-to-one`, `be
  onto`, `be one-to-one and onto` or `let p : ℂ → ℂ be a polynomial` for such
  a function with a property,
  `let A be an n × m matrix over ℝ` for a matrix, `let b be a vector of n
  real numbers` for a vector, and `let G be a group with
  operation · and identity e` for a group. A library item may also write `let P be a
  property of the elements of X`, for a property a statement can be
  written about; a theorem in a proof may not, because the elaborator
  cannot state a theorem over a property (`METAMATH.md`, "Library items
  no proof restates").
  Neither `∉` nor `be an element` claims the thing is a set, which `be a
  set` does (`READERS.md`, on sorts); the kernel still has it be one, and
  that is apparatus the page never writes.
  An `assume` line states a
  formula. These are the theorem's hypotheses, and they map onto
  Metamath's floating and essential hypotheses; `let A be a set` is
  set.mm's `A e. _V`. They are part of the statement, not of the proof.
  `let X ⊆ A` introduces a part of A, which is a member of 𝒫A, and so
  does `for all X ⊆ A`, `there is X ⊆ A with`, `{X ⊆ A : …}` and a
  define ending `for X ⊆ A`: each is the power-set form written in the
  words a school reader has, and builds the same formula.
  Those thirteen are all the forms a `let` line has. It carries an
  introduction, which names something and says what it is, and never a
  formula; `assume` is the line that asserts. The one thing a `let`
  asserts is what `be` says of a function, "be" being how English says
  "is" after "let": `let f : A → B be one-to-one` asserts that f is
  one-to-one, and `let p : ℂ → ℂ be a polynomial` that p is one, and a
  citation of an item written so must supply it. What follows `be` is any
  phrase said of the function alone, so a define of "p is a …" gives `let
  p : A → B be a …`.
  "There is f : X → Y with …" is the "there is" of the functions from X to
  Y, a set the page never writes (`GRAMMAR.md`, `joins`), and an
  obtain from it states f : X → Y as the membership of f.
  In the same way "for all f : X → Y, …" is the "for all" of the
  functions from X to Y. A proof of one is a block that opens with
  `let f : X → Y`, and a step citing one for a function g needs
  g : X → Y.
  A function stands as a term where a set of functions holds it: as a
  member of one, τ ∈ the permutations of X, or of a part of one, {a},
  Y ∪ {a} or S ∖ Y beside Y ⊆ S. It also stands on either side of `=`:
  `f = g` says the two have one domain and the same value at each point
  of it, as `let P be the Taylor polynomial of f of degree n at c` says
  of P. `{f, g}` is not read yet.
  A step that puts g for f in f(c) says that c is in the domain: X of a line
  `f : X → Y`, or X where f is one of the permutations of X, as σ of `let σ ∈
  the permutations of X` is, and j(s) of `j : S → the permutations of X` with
  s ∈ S.
  **A letter names one thing.** A `let` line or an `obtain` introduces a
  letter not in use where it stands: after `let n ∈ ℕ`, no `let n ∈ ℤ` and no
  `obtain n`, since what is said of the second n would read as said of the
  first. The letters in use are those the theorem introduces, those of the
  blocks around the line, and what the steps the line may cite obtained. A
  block that has closed, and another part of the same block, gives its
  letters back.
  `let G be a finite group with operation · and identity e` asserts that G
  is finite, and a step citing the line has that.
  A group's line names its set, its operation and its identity. G is the set
  of the group's elements, `a·b` is the operation, `a⁻¹` is the inverse,
  and `gH` is the coset of a set H of the group's elements by g, written as
  a school reader writes it: the two letters side by side, read so only
  where the first is a group's element and the second a set of them. `·` is
  the one symbol a group's operation has. `assume H is a subgroup of G`
  introduces H as a `let` would, and says what it is.
  A statement may let several groups. Each element is of one of them, and a
  product, an inverse or a power is its group's: with g ∈ G, k ∈ K and
  f : G → K, `f(g·g)` has G's product and `f(g)·k` has K's, while `g·k` and
  `e = i`, of the two identities, are refused.
  An item stated of a group is cited at a group a `let` line or an `obtain`
  in reach introduces, and at that line's identity, whatever letters the item writes
  for them: the law `a·e = a` says `k·i = k` at K. Where the lines let
  several groups, the one meant is the one the citation gives, `G := K`, or
  the one whose elements the claim is about. An item of two groups may claim
  something of one alone, and the lines cited then say which group stands
  for the other: with `let S be a group with operation · and identity i` and
  `assume t·t = i` in the item, `u·u = j` from a group with identity j
  supplies it. H, aH or any other set of the
  group's elements has the sort of G, and is not taken for it. A law at a
  coset says something false, a⁻¹ ∈ aH; one at a subgroup holds, and is
  cited by the subgroup records, `mun:subgroup-inverse` and the rest.
  `gⁿ` is a power of a group's element, n any integer: `a⁻²` is a^(−2). Its
  laws are records (`mun:power-one`, `thm:power-of-a-sum` and the rest), and
  no step takes g¹ for g, or g⁰ for e, without one.
  A group given by generators and relations is a phrase the page defines, which
  says that the generators generate it, that the relations hold, and that it
  goes to every group where they hold; `D1` of
  `proofs/annals/unit-conjecture.proof` is one.
  `𝔽₂[G]` is the ring of a group (below, "The ring of a group").
  A property line never names the thing the property holds of, because that
  name comes from the notation that binds it: in `{t ∈ X : P(t)}` the braces
  introduce `t`, and `t` does not exist on the line above. `P(t)` reads "the
  property P holds of t", which is substitution into a statement and not a
  function applied to an argument; the `holds-of` record says why.
  Three of the forms, `be an element`, `be a set` and `be a point`, are
  therefore not notations and never appear inside a formula. Quantifying over an arbitrary set
  inside a formula is the separate `for all sets X, ...`, a binder with no
  domain, which is to `let X be a set` what `for all n ∈ ℕ, ...` is to
  `let n ∈ ℕ`.
  The uniform alternative, `let A ∈ Set` with a named universe for
  everything, was rejected: it attaches a type to the thing, and names
  collections a school reader has never met.
- The `then` line is the conclusion.
- A `suffices` line after `then` names what the proof proves in the
  conclusion's place, and the citation that gives the conclusion from it
  (Blocks).
- Each hypothesis carries a label in parentheses. The proof cites it by
  label wherever it would cite a line number.
- The one-sentence form "for all integers n, if n² is even then n is even"
  is the same statement read aloud. No step converts one form into the
  other, and no method is involved in opening or closing the hypotheses.

## Steps

A proof is a numbered list of steps. Sub-steps are numbered under their
step: 2.1, 2.2, and 2.1.1 beneath 2.1. Each run of steps counts 1, 2, 3 in
the order it is written, with no gaps: a reader meeting 3 after 1 looks for
the 2 that is not there, and the checker reports it. A step is:

1. Its number and its **claim**: one or more sentences, each a formula.
   Several sentences mean their conjunction. A sentence may be a chain of
   equations, `|QA| = |QB| = |QC| = |QD|`, which says that all its terms
   are equal. A chain is a whole sentence: not part of another formula, as
   in `for all x, f(x) = g(x) = h(x)` or after `if`. Its relation is `=`.
   A claim may end on a full stop
   or not, alike. The sentences are cut once, by the rule in `GRAMMAR.md`
   ("One front end"), and every tool reads the same ones.
2. Its **justification**, on the next line: a method or a cited item, its
   instantiation, and the lines, hypotheses and suppositions it uses. The
   forms are listed below.
3. Zero or more **requires** lines, one per hypothesis of the cited item
   that is not the conclusion of a cited line nor a membership the page
   says once (below, what a membership line says), each with a justification
   of exactly one citation: a method that opens no block and introduces no
   letter, so not `obtain`, such as `arithmetic`, which decides the fact as
   it would decide the claim of a step citing what the line cites, under
   the step's number and speaking of its member, an item applied
   to lines already present, or a line that states the fact — or the lines
   that state it together, a function's type and a point of its domain,
   `requires a(k) ∈ ℝ: from H2, K4` (below) — or one manipulation of the
   one line it cites, named as a row of an `inequalities` step names its
   own: `requires q ≠ 0: weakening, from 2.1`, where 2.1 says `q > 0`
   (`METHODS.md`, inequalities, Rows). A side condition that needs more
   than one manipulation is a numbered step with rows. Requires
   lines do not nest. A fact that needs more than one citation is a
   numbered step before the step that needs it, cited in `from` like any
   line. The alternative, a tree of requires lines under a step, was
   allowed at first and rejected after one proof grew a tree three deep;
   the rule makes no difference to the kernel proof and only keeps the
   text flat. A requires line rests only on its own reason, never on the
   requires lines above or below it: a fact two requires lines need is a
   numbered step that both cite, as `requires |AB| ≥ 0: from 1` does in
   the naming let below. The fact ends at the first colon written against the word
   before it, `requires b ≤ b: inequalities`; a colon inside a fact stands
   apart, as in `requires g : [a, b] → ℝ: from 7`.

The last step of a proof is the theorem's conclusion, unless the theorem is
proved `by` a method (Blocks), whose block ends the proof as a step's block
ends the step; under a `suffices` line that block ends on the goal the line
names, and the line's own justification gives the conclusion. Every other step is there to be used: a later step, a requires line, a row or a let's reason
cites it, or it is the last step of its part of a block, which claims what
the part owes. A step nothing cites says something the proof never goes on
to use, and the checker reports it.

## Blocks

A step whose justification is a subproof states its claim and names its
method on the numbered line. The block is indented under it, opens with the
line that introduces the block's assumption, and its sub-steps are numbered
under the step. The claim always precedes the block. There is no closing
step: the block ends with the sub-step that the method requires it to end
with.

```proof
1.  n is not odd
    contradiction
    suppose n is odd                                  (S)

    1.1.  n² is odd
          lem:odd-square, from S

    1.2.  n² is not odd
          mun:not-both n := n², from H2, contradicting 1.1
```

A supposition carries a label, like a hypothesis, and is cited by it.

Some methods divide their block into named **parts**. A part marker is a
bare word on its own line, such as `base` or `step`, placed before the
sub-step that discharges that part of the rule. It is not a claim, a
justification, a requires line or a label; it names which part of the
cited rule the sub-step under it discharges, so that the block reads the
way a textbook proof does. The parts a method has, and their order, are
fixed by the method's definition. Induction has `base` and `step`:

```proof
1.  For all k ∈ ℕ, S(k) = k(k + 1)/2.
    induction on k starting at 1

    base
    1.1.  S(1) = 1(1 + 1)/2
          ...

    step
    let k ∈ ℕ                                                         (K)
    assume step 1 is true for k, the induction hypothesis             (IH)

    1.2.  ...
    1.3.  S(k + 1) = (k + 1)((k + 1) + 1)/2
          ...

2.  Σ(k = 1 to n) k = n(n + 1)/2
    calculation
      Σ(k = 1 to n) k = S(n)              D1
                      = n(n + 1)/2        instantiate k := n in line 1
```

**An induction proves a statement of every k, and its step part opens as a
textbook's does.** The claim is "for all k ∈ X, …"; the `base` part ends on
the statement at the start, and the `step` part opens with `let k ∈ X` and
`assume step N is true for k, the induction hypothesis` (or, where the
theorem is proved `by` the induction, `assume the theorem is true for k,
the induction hypothesis`), and ends on the statement at k + 1. The step part's letter is the claim's own, so the
hypothesis is the claim's words after the comma, read where they stand:
"step 1 is true for k" is S(k) = k(k + 1)/2, with nothing put in for
anything. A theorem about its own n, `let n ∈ ℕ`, inducts on another letter
and then instantiates, as step 2 does, since the step part cannot fix the
letter the theorem already holds. Alternatives considered: the claim about n
with the step part fixing k, which makes the reader put k for n in the
hypothesis; the hypothesis written out again on the `assume` line, which
repeats the claim word for word; and the step part as one step claiming "for
all k, if P(k) then P(k + 1)" proved by a `proof` block, which states the induction
rule over again and nests every step a level deeper.

Alternatives considered: no markers, with the parts identified by their
order and form; the parts named on the method line, as `base 1.1, step
1.2`; and induction cited as a theorem with two hypotheses, as it is in
set.mm. Markers on their own lines were chosen because they read like a
textbook.

**An induction over the parts of a finite set runs the same way, a member
at a time.** The claim is "for all Y ⊆ X, P(Y)", with X finite. It starts
at ∅, which it writes, `induction on Y starting at ∅`, and it says on a
requires line that X is finite, since the rule holds of a finite set only.
The `base` part ends on P(∅). The `step` part opens with `let Y ⊆ X`,
`assume step N is true for Y, the induction hypothesis` and `let a ∈ X ∖
Y`, and ends on P(Y ∪ {a}):

```proof
1.  For all Y ⊆ X, ∏(y ∈ Y) 1 = 1.
    induction on Y starting at ∅
    requires X is finite: from H2

    base
    1.1.  ∏(y ∈ ∅) 1 = 1
          mun:product-empty

    step
    let Y ⊆ X                                                         (K)
    assume step 1 is true for Y, the induction hypothesis             (IH)
    let a ∈ X ∖ Y                                                     (K1)
    ...
    1.5.  ∏(y ∈ Y ∪ {a}) 1 = 1
          transitivity, from 1.4, IH
```

A number induction's step names nothing new, since k + 1 is written from k.
This one names the member it adds, which the statement at Y ∪ {a} is about.
Alternatives considered: a claim about X alone, which leaves the hypothesis
nothing smaller to be about; and an induction on the number of members,
"for all k ∈ ℕ₀, for all Y ⊆ X with |Y| = k, …", which says the same thing
in a number's words.

A part may carry an assumption. An induction's `step` part opens with its
`let` and its induction hypothesis, as above. A `case` part of a `cases` block opens
with an `assume` line, labelled like a hypothesis, stating the disjunct
that the part handles:

```proof
2.  |a + b| ≤ |a| + |b|
    cases, from 1

    case
    assume a + b ≥ 0                                  (C1)
    2.1.  |a + b| ≤ |a| + |b|
          ...
    case
    assume a + b < 0                                  (C2)
    2.2.  |a + b| ≤ |a| + |b|
          ...
```

The disjunction being split is a cited line, here line 1, and the reader
checks that the case assumptions are its disjuncts in order. A case that
cannot occur ends on the step that reaches the opposite of an earlier line,
and says so after its reasons, as a textbook says "contradicting 8.1":

```proof
    8.3.  not b(N) + N ≤ N
          inequalities, from 8.2, contradicting 8.1
```

The step's claim is the line negated, or the line, or one sentence of it,
is the claim negated, and the step is the last of its case; the case then
gives the common formula, as every case does. Two alternatives were rejected for the
impossible-case problem: refuting each case in its own contradiction
block outside any cases block, which loses the case-split narrative, and
letting a cases step have no claim when each case ends in its own
contradiction, which breaks collapsing and citation for that step.

A `proof` block whose assumption cannot hold ends the same way. "For all x ∈ V,
if 0 ≤ n and x = v(0) and x ≠ v(0), then …" says nothing of any x, and a
textbook says so without supposing the opposite of what it claims:

```proof
          assume 0 ≤ n and x = v(0) and x ≠ v(0)                      (C1)

          1.1.1.  x = v(0)
                  restate C1

          1.1.2.  x ≠ v(0)
                  restate C1, contradicting 1.1.1
```

The block's last step reaches the opposite of an earlier line and names it,
and the block then gives what it claims of the name it fixes, as a case that
cannot occur gives the common formula. A contradiction block would suppose
the claim's denial and never use it.

A case whose assumption already is the block's claim has nothing to show,
and says so on its assumption line, as a textbook says "if a is even there is
nothing to prove":

```proof
    case
    assume a is even, which is the claim                              (C1)

    case
    assume a is odd                                                   (C2)

    2.1.  k ∈ ℤ. a = 2k + 1.
          ...
```

Such a case has no steps, and its assumption must be the claim of the step
above the block. Having no step to say which block it is in, it is in the
innermost `cases` block open at its line, so a case of an outer block that is
the claim is written before an inner block opens or after a step of its own
block. The marker
stays a bare word, and the assumption is a line of the same kind as
`assume` and `suppose`. Alternatives considered and rejected: the
disjunction repeated on the method line; the marker carrying the formula
and label, as `case a + b ≥ 0 (C1)`; and a `cases` step with no claim of
its own. Each case ends by claiming the formula of the step above the
block, as each part of an induction ends in a stated instance.

**A case split may cite several disjunctions.** `cases, from 4, 5` splits
on both lines at once: one case for each combination of a side of each
line, line 4's sides varying slowest. Each case opens with one `assume`
line per line cited, in the order the step cites them:

```proof
6.  1 is even
    cases, from 4, 5

    case
    assume p is even                                                  (C1)
    assume q is even                                                  (C2)
    …

    case
    assume p is even                                                  (C3)
    assume q is odd                                                   (C4)
    …

    case
    assume p is odd                                                   (C5)
    assume q is even                                                  (C6)
    …

    case
    assume p is odd                                                   (C7)
    assume q is odd                                                   (C8)
    …
```

It is how a textbook writes "Case 1: p and q are both even. Case 2: p is
even and q is odd." Each case's whole situation is at its head. A split
inside a case is kept for a question that depends on that case, or that
some case does not ask. A combination that cannot occur is written as a
case like any other and ends on a step that contradicts a line, as a case
that cannot occur does above. Any one of a case's `assume` lines may say
`, which is the claim`; the case then has no steps, and its other
assumptions go unused. A step two cases need is written in each.

There is no "similarly". An argument that a textbook makes once and
repeats by analogy is a theorem, stated with every hypothesis the argument
uses, and applied once for each case. The statement is often long, as in
the Bezout pilot's lemma with eleven hypotheses; that is the intended
form. A viewer may fold the second application to its claim, or render it
as "similarly", since "the same theorem applied again" is a mechanical
criterion.

A step whose claim is "for all x ∈ S, if A then B" is proved by a block
that opens with the claim's own `let` and `assume` lines, labelled, and ends
with B. The method is `proof`, as a textbook writes "Proof." under a claim
inside a larger argument: the word says only that the argument follows, and
the `let` and `assume` lines under it say what it takes on. A claim "if A
then B" with no "for all" opens with `assume A` alone, as "Suppose
k + 1 ≤ n. …" does. A claim that leads with several, "for all p ∈ ℤ, for
all q ∈ ℕ, …" or "if A then if B then …", opens with the lines of each in
turn, in one block. The hypotheses are therefore written twice,
once in the claim and once as lines, and the reader checks that they match.
This is the same rule by which a theorem's proof proves its statement: at
theorem level the `let` and `assume` lines are the statement, and a proof
that is one block names its method on a `by` line (below). The alternative,
letting a step's claim be written in the
`let`, `assume`, `then` form with no method, was considered and rejected
for being less explicit: the claim would no longer be a formula, and the
block would be the one form signalled only by its shape.

**A theorem whose proof is one block names its method under `then`.** A
proof that is a single block, both directions, a contradiction, a `proof`
block, an induction or cases, would otherwise open with a step repeating the
`then` line and hang the whole proof a level below it. The method is written
once instead, on a `by` line in the theorem's header, and its block opens at
the top level, its steps numbered 1, 2, 3 across its parts:

```proof
lemma three-divides-no-small
  note        A multiple of 3 that is a natural number is at least 3.
  let r ∈ ℕ                                                           (H1)
  assume r < 3                                                        (H2)
  then not (3 divides r)
  by          contradiction

suppose 3 divides r                                                   (S)

1.  3 ≤ r
    mun:divides-le e := 3, m := r, from S

2.  not 3 ≤ r
    inequalities, from H2, contradicting 1
```

The theorem is the step the method proves. Its claim is the `then` line, its
block holds every step of the proof, and each part owes what the method
says, as under a numbered step. A step outside the block, or under a method
with parts outside every part, is a defect. An induction's hypothesis names
the theorem, `assume the theorem is true for k, the induction hypothesis
(IH)`, or, under a `suffices` line, its label, and a message names it "the
theorem". `by` takes the methods that open a block: `both directions`,
`contradiction`, `proof`, `induction` and `cases`.

A requires line under the `by` line belongs to the theorem's step, as one
under a numbered step's method belongs to that step, and may cite the
block's steps as that one may:

```proof
theorem geometric-sum
  …
  then G(a, n) = (1 − aⁿ⁺¹)/(1 − a)
  suffices    for all k ∈ ℕ₀, G(a, k) = (1 − aᵏ⁺¹)/(1 − a)         (G)
              instantiate k := n in G
              requires 1 − a ≠ 0: algebra, from H2
  by          induction on k starting at 0
              requires 1 − a ≠ 0: algebra, from H2
```

**A theorem that follows from its proof's goal by one citation says so
under `then`.** A proof that unfolds "irrational" once at the end, or puts n
for k in what an induction proved of every k, would otherwise prove that
goal as a step 1 holding every other step, and close with a step 2 giving
the `then` line from it. The goal is written once instead, on a `suffices`
line between `then` and `by`, with a label, and the citation that gives the
`then` line from it is written under it, as a step's is:

```proof
theorem cubic-root-is-irrational
  …
  let x ∈ ℝ                                                           (H1)
  assume x³ + x + 3 = 0                                               (H2)
  then        x is irrational
  suffices    x ∉ ℚ                                                   (G)
              def:irrational, from G
  by          contradiction

suppose x ∈ ℚ                                                         (S)

1.  p ∈ ℤ. q ∈ ℤ. q > 0. x = p/q.
```

It reads "it suffices to show x ∉ ℚ, by the definition of irrational". The
line under the goal is a step's justification, with the step's requires
lines under it, and its claim is the `then` line: the reader checks it as
they would a step claiming that x is irrational. The block under `by` owes
the goal in place of the `then` line. Only that justification cites the
goal's label, since nothing in the block may rest on what the block proves.
An induction's hypothesis names it, `assume G is true for k, the induction
hypothesis (IH)`. A `suffices` line comes once and needs the `by` line after
it. Without one, the steps would end on the goal and gain nothing over a
last step citing them. The form is Lamport's SUFFICES, and a textbook's "it
suffices to show".

**A part of a block names the method of its own block the same way.** An
induction's part, a case, a direction or a `proof` block whose argument is a
`proof` block or a contradiction would otherwise hold one step repeating what
the part owes, only to open that block. The method is written instead on a
`by` line after the part's own openers; the block's openers follow it, and
its steps continue the part, numbered as the block's:

```proof
    step
    let m ∈ ℕ₀                                                        (K)
    assume step 3 is true for m, the induction hypothesis             (IH)
    by          proof
    assume P divides Qᵐ⁺¹                                             (C2)

    3.5.  Qᵐ⁺¹ = Qᵐ·Q
          mun:exponent-step a := Q
```

Under `by proof` the part's last step claims what the part owes with the
block's `let` and `assume` lines taken off. Under `by contradiction` the
part's next line supposes, and its last step contradicts a line. A part says
`by` once, after its openers and before its first step, and names `proof` or
`contradiction`, whose blocks open with lines: a `cases` block opens parts,
whose markers could not be told from the part's own. A `proof` block takes no
`by proof`, since its lines go on as one block's, and a contradiction block
takes no `by`, owing no claim.

This is the shape of Lamport's structured proofs, of Isar's
`have ... proof ... qed`, of Mizar's `proof ... end` and of Lean's
`have ... := by`. Prose textbooks use the same order once the claim they
state above a "Suppose ..." is noticed.

## Formulas

Formulas use the notation of `READERS.md`, with these rules for reading:

- "and", "or" and "not" are written as words, never as ∧ ∨ ¬. A "not" in front
  of a relation written as words takes brackets, as `not (n is odd)` does,
  because `not n is odd` reads as easily as "(not n) is odd". In front of a
  relation written as a symbol it takes none: `not p = 1`.
- "P is between A and B" writes an "and" of its own, so in a sentence joined
  by "and" or "or" it takes brackets: `P = A or (P is between A and B)`, and
  `there is X ∈ 𝔼² with (X is between A and B) and |AX| = r`. Alone, or as
  the whole of what follows "with" or "if", it takes none. A phrase a define
  gives whose own words write "and" or "or" is bracketed the same way.
- An angle `∠PQR` is written only where its three points are said to
  differ. A line that writes it needs that said by a line in scope above
  it, by a requires line of its own step, or earlier in its own sentence,
  as the condition of an "if" or a "with", or a conjunct before it. The
  ways to say it are `P, Q, R form a triangle`; `Q is between P and R`;
  `X and Y are on the same side of line AB` or `on opposite sides of line
  AB`, which says A ≠ B and that X and Y each differ from A and from B; or
  `P ≠ Q`, `Q ≠ R` and `P ≠ R`, each in either order. The points may lie
  on a line, so an angle may be 0° or 180°, but no two are the same point:
  `∠PQP` is never written. The rule holds wherever an angle is written: a
  theorem's statement says it among its hypotheses, and so does a library
  item's.
- A line `line AB`, and `P is on line AB` or `P is not on line AB`, is
  written only where A ≠ B is said, in the same places and the same ways
  as an angle's points: line AA is no line (`GEOMETRY.md`).
- Three notations write a negation inside themselves, `≠`, `∉` and "there
  is no … with …", and so does every phrase a define gives, as "is not odd"
  and "is not on line". Each record, the one a define makes included, says which of its patterns is the
  negation of which, so the folded spelling and the "not" spelling are one
  formula and the page writes whichever reads better.
- "there is x ∈ S with ..." is written for ∃, and "there is no x ∈ S with
  ..." for ¬∃, both in full: a phrase after "and" repeats the "there is"
  rather than eliding it. Inside such a phrase, clauses are joined with commas
  and a final "and". The comma list is the declared notation
  `comma-conjunction`, which is the same connective as "and" and builds the
  same tree, so the final "and" is layout and carries no meaning of its own.
- "there exists x ∈ S such that ..." is the same formula as "there is x ∈ S
  with ...", in the words a theorem is often stated in, and so is "there
  exists X ⊆ A such that ..." as "there is X ⊆ A with ...", and "there exists
  f : X → Y such that ..." as "there is f : X → Y with ...". Of a function
  either may say "a function", as a textbook does: "there exists a function
  f : X → Y such that ..." is the same formula again.
- "for all x, y ∈ S, ..." is "for all x ∈ S, for all y ∈ S, ...", two names
  over one set, as a textbook writes "for all a, b ∈ ℝ": the set is each
  name's. It is the same formula as the long form, so either may be written
  where the other is cited, and "for all X, Y ⊆ A" is its twin for parts.
- "there are x ∈ S and y ∈ T with ..." names two at once. Over one set it is
  written "there are x, y ∈ S with ...", or in a theorem's words "there exist
  x, y ∈ S such that ...", and all three build the same formula.
- "for all x ∈ S, ..." is written for ∀, and a side condition on the
  variable goes in a "with" clause: "for all ε ∈ ℝ with ε > 0, ...". The
  "with" means a conjunction after "there is" and an implication here, which
  is what the two phrases mean in English: "for all ε ∈ ℝ with ε > 0, P" is
  "for all ε ∈ ℝ, if ε > 0 then P", the same formula, so either may be
  written where the other is cited.
- A quantifier may run over groups, in the words of a group's `let` line:
  "for all groups K with operation · and identity i, ..." and "there is a
  group P with operation · and identity e with ...". It binds two letters,
  the group and its identity. The sentence a `let` line says of its group, `K
  is a group with operation · and identity i`, is what membership is of a
  set, and the three steps use it so. `instantiate K := G, i := e in H2, from
  H1` names both, H1 being G's `let` line. `obtain K, c from H1` names both,
  and its claim opens with `K is a group with operation · and identity c.`
  `exhibit, from H1, 2` cites the line that says the group is one:

```proof
1.  K is a group with operation · and identity c. for all g ∈ K, g² = c.
    obtain K, c from H1
```

- A bound may stand where the set would, as a textbook writes "for all
  ε > 0" and "there is δ > 0 with …", where the theorem's statement says
  what the letter ranges over, in a line beside its `let` and `assume`
  lines: `ε, δ range over ℝ`. "for all ε > 0, …" is then "for all ε ∈ ℝ
  with ε > 0, …", and "there is δ > 0 with …" is "there is δ ∈ ℝ with δ > 0
  and …", the same formulas, so either may be written where the other is
  cited. A define says it in its `where` part, `where ε, δ range over ℝ`,
  and the line covers that define's meaning: `define limit-at: f tends to L
  at c means for all ε > 0, there exists δ > 0 such that …, where ε, δ range
  over ℝ`. The bound is `>`, `≥`, `<`, `≤` or `≠` with the letter on its left.
  The line introduces nothing and cannot be cited: it covers the statement
  and every line of the proof, and no other theorem, since a statement is
  read wherever it is cited and carries everything it depends on. It is
  refused where no quantifier leaves the letter's set out, where it names a
  letter twice or something that is not a set, and where a `let` puts the
  letter in another set; a short form whose letter has no range line has no
  reading.
- A universal may also be written after what it says, as a textbook writes
  one inside "such that": "f(x) ≠ B for all x ∈ A" is "for all x ∈ A,
  f(x) ≠ B", and "there exists B ⊆ A such that f(x) ≠ B for all x ∈ A" reads
  as it would aloud. What it says is one relation, a word predicate or a
  negation of one: "f(x) ≠ B and g(x) = 0 for all x ∈ A" does not parse,
  since a reader cannot tell whether the "for all" covers both, and the page
  writes "(f(x) ≠ B and g(x) = 0) for all x ∈ A" or the prefix form.
  One statement takes one of them: "… for all x ∈ A for all y ∈ B" does not
  parse, and the page writes "for all x ∈ A, for all y ∈ B, …". The bound of a declared letter may stand for the set here too:
  "|x(n) − L| < ε for all n ≥ N" is "for all n ≥ N, |x(n) − L| < ε". And
  it may carry a condition, as a textbook writes continuity:
  "|f(x) − f(c)| < ε for all x ∈ D with |x − c| < δ" is "for all x ∈ D, if
  |x − c| < δ then |f(x) − f(c)| < ε". The condition is one relation too.
  `LINTER.md` says which of the two forms to write where.
- A "there is" may be written after what it says too: "f(g) = u for some
  g ∈ S" is "there is g ∈ S with f(g) = u", the same formula, and "there
  exists a function f : S → T such that f(g) = u for some g ∈ S" is how a
  textbook puts one "there is" inside another. What it says is one relation,
  as for the "for all" after it. "x < y for some x ∈ A for all y ∈ B" does
  not parse, since a reader cannot tell whether one x is less than every y or
  each y has an x of its own. The page writes "for all y ∈ B, x < y for some
  x ∈ A", or brackets.
- A claim that is a conjunction is written as separate sentences, so that a
  long "and" is never written: "p ∈ ℤ. q ∈ ℤ. q > 0."
- A "there is" may be followed by a sentence saying what else its letter is:
  "There is q : ℂ → ℂ with p(x) = (x − a)·q(x) for all x ∈ ℂ. q is also a
  polynomial." The two are one claim, "there is q : ℂ → ℂ with (q is a
  polynomial and p(x) = (x − a)·q(x) for all x ∈ ℂ)", and either spelling
  cites the other. The sentence is `<letter> is also …`, any phrase said of
  the letter after "is", `q is also a polynomial` or `P is also torsion-free`,
  and the letter is one the "there is" before it introduces, not one under a
  "not" or an "if". The "also" is needed: "q is a polynomial." is a claim of
  its own. A step cites the two together; to use one alone, `obtain q` first.
- Inequalities may be chained, as a textbook writes them: `0 < |x − a| < δ`
  is `0 < |x − a| and |x − a| < δ`, one formula, and `a ≤ x < b ≤ c` is the
  inequalities between neighbours, joined by "and" from the left. The signs
  go one way: `<` and `≤` together, or `>` and `≥` together. `a < b > c`,
  `a ≤ b = c` and `a < b ≠ c` are refused, since they say nothing of the
  first term against the last; equations chain with `=` alone (`GRAMMAR.md`,
  "A chain of equations"). A chain is its conjunction in brackets, wherever
  it stands: `x = 0 or 0 < x < 1` is `x = 0 or (0 < x and x < 1)`, and
  `P and 0 < x < 1` is `P and (0 < x and x < 1)`. Under "not" it takes
  brackets, `not (0 < x < 1)`.
- → and ↔ remain symbols. Where a defined word exists, such as "is even" or
  "divides", the word is used, **and it is written in full everywhere**. English
  drops the copula inside a "there is ... with ..." phrase, and the corpus did
  so three times, writing "there is p ∈ ℕ with p prime". It now writes "with p
  is prime", which reads worse and is the same formula in every position. The
  alternative was a second pattern for each word predicate, or a rule letting a
  binder body drop the "is", and both make one notation depend on where it
  stands. It also removed a real defect: step 8 of the prime proof exhibits from
  step 5, whose claim says "p is prime", so under the literal-instance rule the
  two did not match.
- Set-builder notation has two shapes, told apart by what precedes the
  colon. With a variable and its domain, {t ∈ X : P(t)}, membership is
  t ∈ X and P(t). With an expression, {E(s) : s ∈ Y}, membership of u is
  "there is s ∈ Y with u = E(s)". Each is a definition with a pointer,
  def:stdlib/sets/set-builder and def:stdlib/functions/set-image, used in both directions by the ↔
  convention. Both are kept because a school reader has met both.
- `(a, b)` is the pair of a and b, and `A × B` is the set of pairs whose
  first part is in A and whose second is in B. Where the place it fills
  wants a set (the right of ∈, the set a "for all" or "there is" ranges
  over, a function's domain or codomain, a side of ⊆, ∪, ∩ or ∖), the pair
  of ends names the open interval between them: `x ∈ (0, π)` and
  `f : (0, 1) → ℝ` are intervals, and `(a, b) = (c, d)` and `f((1, 2))` are
  pairs. The interval asks nothing of its ends: (3, 1) is the empty set, as
  set.mm has it. Where a point is wanted it names the point with those
  coordinates: `A = (1, 2)` with A a point, and `|(0, 0)(3, 4)|`.

## What a cited line says

A cited line says what it writes and what a reader takes from it on sight.
Every way a step cites a line reads all of it: an item's `from`, a method's
`from`, a requires line's `from`, a calculation's link, an inequalities
block's first row, `transitivity`, `substitute` (the equation taken and the
line put into), `contradicting`, `obtain`, `cases`, `instantiate` and a
definition unfolded. The one exception is `join`, which puts lines together,
and `restate`, the same for one line. They take only what the lines write:
their sentences, and the parts of a sentence joined by "and". Inside a
block, a "for all" line written outside it over the block's set is written
at the block's letter, as `cases` reads it, so they take that too. And
where the step cites a define, a name in a line and what it names are one
formula (below, "A defined name and the term it names"), so they take the
line with the name read either way. And `cases` takes the line as a whole: one of the
several things a line says is not the line's "or".

Besides what it writes, a cited line says:

- **each of its sentences**, and their conjunction: "A. B" and "A and B"
  are one claim (below, "Two conventions apply at every citation").
- **an equation either way round**: `a = b` says `b = a`.
- **every equation of a chain**: `a = b = c` says `a = c`.
- **a congruence either way round**: `b ≡ a (mod n)` says `a ≡ b (mod n)`
  (`congruent-mod`, `commutes any order of holes 1 and 2`).
- **what a membership in a number system implies**: `k ∈ ℕ` says k ∈ ℝ,
  k ≥ 1, k > 0 and k ≠ 0; `k ∈ ℕ₀` says k ≥ 0 (below, "A line saying a
  term is in a number system").
- **the bounds of a range**: `k ∈ {a, …, b}` says a ≤ k and k ≤ b.
- **the differences of a triangle**: `P, Q, R form a triangle` says P ≠ Q,
  Q ≠ R and P ≠ R.
- **every wider function type**: `h : X → ℕ` says `h : X → ℝ`.
- **a "for all" of every smaller set**: "for all k ∈ ℕ, P(k)" says it for
  all k ∈ {1, …, n}.
- **a subset as its members**: `A ⊆ B` says "for all x ∈ A, x ∈ B", with
  any letter the line does not use for x.
- **any spelling of what it writes**: `P is on line AB` says P ∈ line AB,
  and `X ⊆ A` says X ∈ 𝒫A, as each pair is one formula (below,
  "Spellings of one formula").
- **a "for all" at a let's letter**: a line saying "for all a ∈ X, P(a)"
  says P(x) where the header says `let x ∈ X`, and inside a block that
  opened with `let x ∈ X` below the line.
- **a defined name as what it names**, where the step cites the define
  (below, "A step may cite a define").

Nothing past these is read: that an integer above 0 is a natural number is
the item `pos-int-nat`, and a fact that takes reasoning from the line is a
step of its own.

## Justification forms

| form | meaning |
|---|---|
| `def:X v := t, from L` | apply definition X with its variable v set to t, using L for its hypotheses. X is the name the file imports the definition under, as `def:C` after `import definition stdlib/counting/C`. Every definition is cited so, `def:odd` among them: a definition is never mundane |
| `thm:X v := t, from L` | the same for a theorem, `lem:X` for a lemma, and `axi:X` for an axiom; `mun:X` for a theorem or a lemma a proof takes for granted. A theorem of this proof file is written by its name alone, `thm:sqrt2-irrational`, with no import; any other item is imported at the head of the file, one to a line after its record's header, `import mundane theorem stdlib/numbers/int-real`, and cited by its name, `mun:int-real`. `GRAMMAR.md` gives the rules under "Names" |
| `obtain a, b: item, from L` or `obtain a, b from line L` | the cited item, or with no item the named line, concludes an existence claim; of a line saying several things, it is the one "there is" among them, and a line saying none or several gives none; name its objects a and b; the claim is the body. The second form takes one line and carries no colon, because there is no item to separate the names from and no hypothesis list to introduce. **The claim states the membership of each name introduced**, as its own sentence, so that nothing has to read the cited item to learn what the name is. See `GRAMMAR.md` on sorts. **Use the first form where the existence comes from an item**, and the second, after a step stating the existence, where it comes from a line. In the first form the name arrives in a claim written above the justification that introduces it, and the claim says all there is of it, so the one line reads as "p = 2r for some integer r" or "choose N with …" does, whatever letter the item uses: the item's text is elsewhere, and its letters never reach the page. `LINTER.md` keeps the rule |
| `D, from L` | D is a define's label; the claim equates the name it gives, applied or not, with what it names, and for a define by cases L says which case |
| `exhibit, from L` | the claim is a bare "there is" sentence; the lines L state its body with some value in place of the bound variable, and the reader finds the value by comparing. The value is never written, since by the literal-instance rule the cited lines determine it. Where that body is a "there is" again, a line may state it whole, and no value of its letter is asked: "there is g ∈ S with j(g) = u" shows "there is f : S → T with there is g ∈ S with f(g) = u". Where the "there is" is a sentence of a cited definition, no keyword is used: `def:divides d := 2, n := p², from 2.3` proves "2 divides p²" from a line stating p² = 2k for some k, by the ↔ convention |
| `substitute e (line L1) into line L2` | replace by the equation e, which is part of line L1, inside line L2. A claim in one of two spellings is made by making the other (Spellings of one formula): with H12 `Q is not on line XY`, `substitute line HK = line XY (line 8) into H12` puts line HK into Q ∉ line XY to make `Q is not on line HK` |
| `substitute e (line L1)` | the claim is t = t′, where t′ is t with one side of e, which is part of line L1, replaced by the other |
| `substitute`, then rows | one substitution after another, a row to each. The first row is a line the step cites, written out, with its number or label as its reason. Each row after it is the row above with one term put for another, in as many places as the row shows. Its reason says why the two terms are equal: `algebra`, `group algebra`, `ring algebra`, `arithmetic`, `substitute line L`, or a theorem or definition. The last row is the claim, or the claim in its other form |
| `instantiate v := t in line L, from L2` | line L claims "for all v ∈ X, B"; the claim is B with t in place of v, and L2 supplies t ∈ X, or says what t is built from as a cited item's lines do: L2 saying q ∈ ℕ₀ supplies 3q + 1 ∈ ℕ₀, though a `let` put q in ℤ (below, "A term that a line the step names"). Several variables may be given at once. L may also be a hypothesis or supposition label. L is never an item: a definition whose sentence is a "for all" is first claimed by a numbered step citing it, and that number is instantiated. This is the rule that keeps an item out of `from` applied to the other slot that says where a fact comes from, and for the same reason, that a reader can look at everything a step names |
| `algebra, from L` | ring and field identities, starting from the equations in L |
| `group algebra, from L` | an equation between two elements of a group: the two sides are one product once brackets, the identity and g·g⁻¹ are gone and powers of one element are put together, or are made so by one equation of L, multiplied on the left and the right. Nothing commutes unless that equation says so (`METHODS.md`) |
| `ring algebra, from L` | an equation between two elements of 𝔽₂[G]: products are multiplied out, and one that comes up twice is gone, since 1 + 1 = 0. A line g·h = k·g of L moves g past h, which leaves k, as often as the step needs; one other equation of L is used once, multiplied on the left and the right (`METHODS.md`) |
| `arithmetic` | a fact about closed numerals: value, order, or membership in ℕ ℤ ℚ ℝ |
| `real arithmetic` | a fact about closed terms with square roots of rationals, π, e, logarithms and exponentials of rationals, and sines and cosines of multiples of π/4 and π/6: value, disequality and order where `METHODS.md` says they are decided, membership in ℝ, and membership in ℕ ℤ ℚ where the value is rational |
| `inequalities, from L` | the lines L added side by side, as they stand, with the bounds a membership gives, closed numeral facts, a disequality taken both ways and a negation turned round taken without being written (`METHODS.md`, inequalities); with nothing in L to add, those alone |
| `inequalities`, then rows | the manipulations of one line written out, a row to each. The first row is a line the step cites, written out, with its label as reason; each row after it is the row above with the manipulation its reason names, `adding t`, `multiplying by c`, `restate`, `weakening` or `algebra` (`METHODS.md`); the last row is the claim |
| `transitivity, from L` | the lines L, in the order cited, make a chain: where one line ends the next begins, the term they share written the same way in both, each line read from whichever side meets the one before; the claim relates the chain's first term to its last, by the relation a calculation's chain would have |
| `antisymmetry, from L` | L is two lines, `a ≤ b` and `b ≤ a`; the claim is `a = b` |
| `join L1, L2, …` | the claim is the sentences of two or more cited lines put together; a chain of equations is the equations between its neighbouring terms. It infers nothing, and takes what the lines write and nothing else a line says (What a cited line says), but for an equation or a congruence either way round, which is the same claim, a "for all" line cited inside a block, read at the block's letter, and a name read as what it names where the step cites its define, which is the same formula. A propositional law that does infer something, such as eliminating a double negation, is a cited theorem instead |
| `restate L` | as `join`, for one cited line: the claim is that line, or what `join` would take from it, such as one of its parts. A define the step cites to read a name is not a line: `restate D1, 1`. A `join` of one line, or a `restate` of several, is refused, and told the word to use |
| `contradiction`, then `suppose B (S)` | C is the step's claim; the block supposes B, labelled S, and its last step reaches the opposite of an earlier line and names it after its reasons, `inequalities, from 3.1, contradicting 3.4`, or reaches a closed fact that `arithmetic`, or `real arithmetic` where it holds a square root, π, e or a logarithm, finds false and says so after its claim, `2 ≤ 1, which is impossible`. Some step of the block cites S. B is either "not C", which is reductio, or the thing C negates, which is how a negation is proved directly; no formula is its own double negation, so which one it is never has to be guessed. Any rewriting of B, such as p ≤ n for "not p > n", is a step inside the block. `METHODS.md` says what each shape expands to and which of them needs the classical step |
| `proof`, then `let x ∈ S (K)` and `assume A (H)` | the claim is "for all x ∈ S, if A then B", or "if A then B" where the block opens with `assume` alone; a claim "for all groups K with operation · and identity i, B" is opened by `let K be a group with operation · and identity i (K)`; the block opens with the claim's `let` and `assume` lines, each labelled, and its last step is B, or, where A cannot hold, a step reaching the opposite of an earlier line that names it after its reasons, as a case that cannot occur does. The claim is one sentence: the block proves one statement, and each other sentence is a step of its own |
| `induction on k starting at m`, with parts `base` and `step` | the claim is "for all k ∈ X, P(k)", X being ℕ or ℕ₀ and m its first element; the `base` part's last step claims P(m); the `step` part opens with `let k ∈ X (K)` and `assume step N is true for k, the induction hypothesis (IH)` (or, where the theorem is proved `by` the induction, `assume the theorem is true for k, the induction hypothesis (IH)`, or `assume G is true for k, …` where a `suffices` line labelled G names what the induction proves), those two lines in that order and no other before any `by` line (Blocks), N being the induction's number, and its last step claims P(k + 1), with P read off the claim. A claim about only some k, "for all k ∈ ℕ₀ with k ≤ n, S", is the formula "for all k ∈ ℕ₀, if k ≤ n then S", so P(k) is "if k ≤ n then S": the base claims "if 0 ≤ n then …", and each part proves its "if" by a `proof` block opening `assume`. The starting point is written even when the set fixes it, so that every induction reads the same way and inductions from 2 or 4 need no new form. k is a letter of the induction's own: one the theorem or a block around the induction has already introduced would be two things at once, and a reader could not tell which a line means. P(k) mentions k: a statement that does not is no induction, and is a step of its own. The claim is one sentence. Over the parts of a finite set, the claim is "for all Y ⊆ X, P(Y)" and the start ∅, and a requires line says X is finite. The `step` part opens with `let Y ⊆ X (K)`, the induction hypothesis and `let a ∈ X ∖ Y`, those three lines in that order, and its last step claims P(Y ∪ {a}) |
| `cases, from L`, with one `case` part per disjunct, two or more: one case is no case split, and is a plain step; or `cases, from L1, …, Lk`, with one `case` part per combination of a disjunct of each line | L claims "P or Q": the line as a whole is the "or", as written or, for a "for all" line cited inside a block, read at the block's letter (What a cited line says); a line saying the "or" and something besides is not it; each part opens with `assume` of its disjunct, labelled, in the order of L (under several lines, one `assume` per line, of that line's disjunct, in the order the step cites the lines, the combinations in order with the first line's disjuncts varying slowest; each line claims its own disjuncts joined by "or"), and its last step claims the same formula as the step above the block |
| `both directions`, with two `direction` parts | the claim is "A ↔ B"; the first part opens with `assume A`, labelled, and its last step claims B; the second opens with `assume B` and its last step claims A. It is how a textbook proves "if and only if", a direction at a time |
| `calculation`, then a chain | each line of the chain is `rel t  reason`, where rel is =, ≤, <, ≥ or >, or `≡ t (mod n)`, and the reason is one of these: a line number or label whose claim is exactly the previous term rel t; `arithmetic` or `real arithmetic`, where the previous term and t differ only in pieces with no letter in them, each piece worked out, or where the line is a congruence of numerals alone; or any other reason a step claiming "previous term rel t" could give: `algebra` or `algebra, from L`, `group algebra` and `ring algebra` in the same way, `substitute line L`, `instantiate v := t in line L`, a theorem or definition cited as a step cites it, or a define's label alone, with no `from`: a define that needs lines to apply is cited by a step of its own, which a chain line then cites by number. Their requires lines go under the calculation step. The chain goes one way, its orders all ≤ and < or all ≥ and >; the claim is first term rel last term, with rel being = if every line is =, ≤ if every line is = or ≤, < if any line is <, ≥ and > the same way going down, and ≡ (mod n) if any line is ≡, every ≡ line saying the same n, none mixed with an order, and every line after the first ≡ a ≡ too (`GRAMMAR.md`). A calculation opens no block: its chain is all of it. A chain that says ≡ relates integers: each term is one, said once, by a line a link cites, or beside one in an equation such a line says |

`L` is a list of line numbers, hypothesis labels and supposition labels,
and nothing else: an item's sentence that a step needs as a fact is first
written as a step citing the item, and then cited by number. Citing an
item inside `from`, and leaving the reader to instantiate it, was tried
and rejected. Where a line number is written on its own after a verb, as
in `into line 2.3` and `in line 4`, it carries the word "line"; in a
`from` list, after `join`, and on a calculation line it is bare. Labels
never carry the word.

**A line is cited once.** A cited line fills every hypothesis of the cited
item that it says, so a list names each line one time however many it fills:
`mun:coprime-product x := a, y := a, n := gcd(b, c), from 1, 11`, where
line 11 says gcd(a, gcd(b, c)) = 1 and fills both hypotheses that x and y
are prime to n. The checker reports a line named twice in one list. The
links of a calculation are each cited on their own, and two links may cite
one line.

**A combined function's type is said.** A citation that fills an item's
function letter with a function made of others, `f + h`, `c·f` or `g ∘ f`,
needs that function's type said by a line the step names or by a requires
line: a `let` types only a name. A define of one argument by its rule,
`let h(x) = 2·x + 0, for x ∈ [a, b]`, compared with a map, is read as the
map `x ∈ [a, b] ↦ 2·x + 0`.

**A cited function is on the set the item asks.** An item stating
`let f : D → ℝ` is cited for a function on D. One on a larger set, f : ℝ → ℝ
where the item is cited at `D := [0, 1]`, serves only where the item speaks
of nothing but the function's values at points of D, as a sum
`Σ(k ∈ D) f(k)` does. An item saying something of the function itself, that
it is continuous or has a limit, a derivative or an integral, may turn on
the domain: f(x) = x has derivative 1 at 0 as a function on ℝ, and none as a
function on [0, 1]. Such an item is cited for a define of the function on
the smaller set, `let g(x) = f(x), for x ∈ [0, 1]`. A function on a smaller
set than the one asked never serves. Its values are in the set the item asks,
or in one inside it: a line saying `g : D → ℤ` gives `g : D → ℝ`, and one
saying `g : D → ℂ` does not.

**A list is in order.** Labels come first, sorted by their letters and
then their number, and then lines, sorted by step number:
`from A1, C2, D1, H1, H2, H10, K1, S, 2, 3.1, 3.2, 10`. A label with no
number comes before the same letters with one, and `3.2` comes before
`10`. The order says nothing about which hypothesis a line fills, so a
reader looking for a line knows where in the list to find it. The checker
reports a list out of order and gives it in order. A `transitivity` step's
list is the one exception: its order is the chain's, which the reader
follows as it is written (`METHODS.md`, transitivity).

**A line said of every member of a set says it of every member of a set
inside that one.** A hypothesis asking "for all k ∈ {1, …, n}, P(k)" is
answered by a cited line "for all k ∈ ℕ, P(k)", since every k from 1 to n
is a natural number. Which sets lie inside which is a declared table, not a
search: ℕ ⊆ ℕ₀ ⊆ ℤ ⊆ ℚ ⊆ ℝ, {1, …, b} ⊆ ℕ, {0, …, b} ⊆ ℕ₀ and {a, …, b} ⊆ ℤ,
each by the set.mm lemma that says so of a member. The table is in
`src/rules.rs`, and the checker and the elaborator read the same one.

**A line saying a term is in a number system says what that implies.**
`let k ∈ ℕ (K1)` also says k ∈ ℕ₀, k ∈ ℤ, k ∈ ℚ and k ∈ ℝ, by the table
above, and k ≥ 1, k > 0 and k ≠ 0; a line saying k ∈ ℕ₀ also says k ≥ 0. A
step citing the line reads these as well (What a cited line says): a method
(`inequalities, from K1` has k ≥ 1), a requires line (`requires k ≠ 0: from
K1`), and an item's hypothesis (an item asking x ≥ 1, answered by K1). Each is one set.mm lemma
from the line, so the fact still comes from a line the step names, and one
written line counts for what it plainly says. Nothing past the table is
read: that an integer above 0 is a natural number is the item `pos-int-nat`.

**A line saying a term is in a range says its bounds.** `let k ∈ {a, …, b}
(K1)` also says a ≤ k and k ≤ b, and a line saying `f(x) ∈ {0, …, n − 1}`
says 0 ≤ f(x) and f(x) ≤ n − 1. A step citing the line reads them, as it
reads k ≥ 1 in `k ∈ ℕ` (What a cited line says). For example, `inequalities, from K1` has both
bounds, and an item asking k ≤ b is answered by K1. No line restates them
first.

**A line giving a function's type gives every wider one.** A line saying
`h : X → ℕ` also says `h : X → ℤ` and `h : X → ℝ`: every codomain the table
above puts its own inside, as `k ∈ ℕ` says `k ∈ ℝ`. For example, where line 5
says `h : {1, …, n} → ℕ`, a step citing an item that asks
`t : {1, …, n} → ℝ` has it with `requires h : {1, …, n} → ℝ: from 5`, and no
line proves the wider type first.

**A membership in a number system is said once, where a letter is
introduced** (`READERS.md`). A step neither writes nor cites the membership
of
- a numeral, or a term of numerals alone that `arithmetic` works out, in
  each number system its value is in: `3 ∈ ℤ`, `10 − 1 ∈ ℕ`, `0! ∈ ℕ`,
  `7 mod 3 ∈ ℕ₀`;
- a square root, π, e, a logarithm, a sine or a cosine that
  `real arithmetic` works out, in ℝ and ℂ, and what the operations below
  build from them: `√2 ∈ ℝ`, `sin(π/6) ∈ ℝ`,
  `1 + √2 ∈ ℝ`, `π + ln 2 ∈ ℝ`. Its membership of ℕ, ℕ₀, ℤ or ℚ is not said
  once, even where its value is rational: `√4 ∈ ℕ` is a requires line
  `real arithmetic` justifies;
- a letter, in the set the line introducing it names and every number system
  containing that one: a `let` of the theorem or of a block around the
  step, an induction's `let k ∈ X`, or an `obtain`'s sentence `p ∈ ℤ`, which
  every obtain states of each name it introduces;
- a letter introduced in a range, `let k ∈ {a, …, b}`: k ∈ ℤ, and k ∈ ℕ
  where a is 1 and k ∈ ℕ₀ where a is 0, as a sum's index is, with every
  number system containing that one. What else the range says, a ≤ k and
  k ≤ b, is cited, by the line that says the range;
- a letter introduced in a listed set, `let m ∈ {0, 1}`: in every number
  system that all the listed things are in by this same rule, read with the
  letters in scope where the set is written. m ∈ {0, 1} is in ℕ₀, ℤ, ℚ, ℝ
  and ℂ; m ∈ {−1, 1/2} is in ℚ, ℝ and ℂ; and x ∈ {u, v} is in ℤ where u
  and v are, and in no number system where they are elements of a group.
  Points taken out change nothing. That m is one of the things listed is
  cited, by the line that says the set;
- a letter introduced in an interval, `let x ∈ (a, b)` or `let x ∈ [a, b]`,
  or in one with points taken out, `let x ∈ (a, b) ∖ {c}`: x ∈ ℝ and x ∈ ℂ,
  by the interval's shape. A closed interval's ends must be real numbers by
  the membership rule, read where the interval is written with the letters
  and function types in scope, and the checker reports one whose end is
  not: "the `let` line lets a letter range over [a, b], and nothing in scope
  says b ∈ ℝ: an interval's ends are numbers". What
  else the interval says, a < x and x < b, or a ≤ x and x ≤ b, is cited, by
  the line that says the interval;
- a term built from those by +, −, ·, unary −, a power whose exponent is a
  numeral or a letter introduced in ℕ or ℕ₀, and /, in each number system
  closed under what builds it (the table of closure
  lemmas in `src/rules.rs`): a·x + b·y ∈ ℤ where a, b, x and y are integers.

  An operation with a value only for some inputs asks a condition of them,
  which its record states (`DATABASE.md`). A quotient's divisor is not
  zero. A square root's radicand is at least 0. A logarithm's argument is
  above 0. A power's base is not zero unless its exponent is said in ℕ₀.

  The condition is the step's to write or cite wherever the operation is
  written: in a claim, a requires line, a calculation row, a let's rule or a
  define's.
  It goes unwritten only where the page says it once:
    - of a term of numerals alone in plain arithmetic, numerals joined by
      +, −, ·, / and whole powers, that `arithmetic` decides: `3`, `1 − 2`
      and `10^0` are not zero. A term with a square root, a root, π, e, i,
      degrees or a named function is not one, and its condition is a
      line: `requires ln(2) ≠ 0: real arithmetic`;
    - of a positive integer, a term the membership rule puts in ℕ, which
      is above 0 and not zero. k, k + 1, j·(j + 1) and 2^n are, where k,
      j ∈ ℕ and n ∈ ℕ₀, and so is f(k) where the step cites `f : ℕ → ℕ`;
    - of a term the rule puts in ℕ₀, which is at least 0;
    - of a product, a quotient or a power to a numeral, 0 included, whose
      parts are each shown by this same rule, and for "not zero" a
      negation too. `x·2`, `−x` and `x⁰` are not zero where a line says
      `x ≠ 0` or `x > 0`;
    - of t where a line says `0 < |t|` or `|t| > 0`, and of |t| where a
      line says `t ≠ 0` or `t > 0`, since |t| > 0 exactly when t ≠ 0. In
      "if 0 < |x − c| < δ then |(f(x) − f(c))/(x − c) − L| < ε" the
      condition shows x − c ≠ 0.

  Nothing else is worked out: `1 + x² > 0` and `(a − c)² + (b − d)² ≥ 0`
  are each a line. A theorem's own hypotheses and its `then` line are not
  asked. Nor are limits, infinite sums, derivatives and integrals, since
  whether one exists is a theorem about a whole function.

  What a cited item asks is met the same way. A hypothesis that numerals
  settle in plain arithmetic, `0 < 1/3` at y := 1/3, has no line, and a
  line saying it does no work, which the checker reports. An "or" is met
  by either of its sides, by such numerals or by a line saying that side:
  `0 < x or 0 < 1/3` by its second.

  A sum's term that divides by something holding the
  sum's own letter, `1/T(k)` in `Σ(k = 1 to n)`, or `1/k` in `Σ(k = 0 to
  n)`, has a divisor no line outside the sum can speak of, so the citation
  names a line saying the term at every point of a set holding the range,
  `for all k ∈ ℕ, 1/T(k) ∈ ℝ`, proved as a step of its own;
- a sum in ℝ or ℂ whose term is a number at every index by these rules and
  the function types in scope: the index is in the system its range starts
  in, and a function's value is one where its type's domain is the sum's
  range or a number system holding the index, `Σ(k = 1 to n) a(k)²` where
  `let a : {1, …, n} → ℝ`. A term dividing by anything but a positive
  integer, as above, is not said once this way.

A sum's term that is a matrix is met the same way. Where a cited item asks
for a function into a set of matrices, and the citation's values give that
function as a rule, as `M := t·I − A` gives `k ↦ (t·I − A)·(t^k·F(k))` in
`mun:matrix-sum-left-product`, the term is in the set at every point of the
domain by the membership rule for matrices (`METHODS.md`, Sets of
matrices). The rule works from the lines the step names: `from 7`, where 7
says `for all k ∈ ℤ, F(k) ∈ the n × n matrices over ℂ`. No line says the
term at every point. A function the page names, `G` of `let G(k) = …`, is
not a rule: its values are said by a line, as any function's are.

`let k ∈ ℕ` is still cited for k ≥ 1 and k ≠ 0, which the line says beyond
the membership. A citation made only for one of these memberships is a line
doing no work, in a step's citation and in a requires line's reason alike,
and the checker reports both. A step uses each line it cites in the same
sense, whatever its reason: taken away, the reason no longer gives the
claim, or leaves something it asks unsaid (`checker::work::check_work`).
An item cited for a step
does work the same way: a step whose claim a line it cites already makes,
`t ⊆ A  def:subset, from 3.4` where 3.4 says t ⊆ A, is refused, and
`restate` is the word for it. Only the one statement is meant: n ≥ n is
n ≤ n, but t ∈ 𝒫A from a line saying t ⊆ A, or R between T and S from R
between S and T, is the item at work.

**A notation's places are in the systems its definition lets them in.** A
step writing a notation whose definition lets a place in ℕ, ℕ₀ or ℤ (d and n
of "d divides n", p of "p is prime", a, b and n of a ≡ b (mod n)) shows each
term it puts there is in that system: said once, by a line it names, or
beside a term that is, in an equation such a line says. A defined name is
its value there; one whose define says a kind is in that kind's system, as a
letter is. A step citing an item claims what the item concludes, whose `let`
lines ask it, and a step that only reads its lines again (`instantiate`,
`restate`, `join`, `obtain`, or a block or cases) puts no new term anywhere.
So a^(p − 1) ≡ 1 (mod p), with a ∈ ℤ and p ∈ ℕ, reached by substitution,
names a line saying p − 1 ∈ ℕ₀.

A term that a line the step names puts in a number system is a part as a
letter is, for a method's atoms and a cited item's hypotheses alike: where
a requires line says `N(n) ∈ ℝ`, `N(n) + 1`, `2·N(n)` and `N(n)²` are real
too, and a line saying so does no work. A letter is such a term as well: a
line the step names saying q ∈ ℕ₀ puts q there though a `let` or an
`obtain` put it in ℤ, the narrower system standing. A line putting a letter
in a range puts it in ℤ, as a `let` does, and in ℕ where the range starts
at 1 and ℕ₀ where it starts at 0: r ∈ {0, …, n − 1} says r ∈ ℕ₀, and its
bounds, 0 ≤ r and r ≤ n − 1, are what else it says. A line putting a term in a
listed set, f(x) ∈ {0, 1}, puts it in the systems holding each thing listed,
as a `let` does. A step said of every
member of a range, "for all j ∈ {1, …, m}, …" justified as at a member,
introduces j as its block's `let` would. Everything else a step needs to be
a number is written as before: a defined name, a function's value outside a
sum, a sum the rule above does not reach, a power whose exponent is not
said once in ℕ₀, 2^k with k ∈ ℤ, and anything a library item builds beyond
the kinds `READERS.md` lists.

**A function's type and a point of its domain say the value is in the
codomain.** `let a : {1, …, n} → ℝ (H2)` and `let k ∈ {1, …, n} (K4)`, cited
together, say a(k) ∈ ℝ, and what that membership implies by the table:
`requires a(k) ∈ ℝ: from H2, K4`, or an item asking x ∈ ℝ at x := a(k),
answered by H2 and K4. The domain is the one the type writes. This is the one
place a sort is cited (`READERS.md`).

**A step said of every member.** A step claiming "for all k ∈ X, P" may be
justified as P would be, read at a member k of X, with no `proof` block:

    2.  For all k ∈ {1, …, n}, a(k)² ≥ 0.
        mun:square-nonneg x := a(k), from H2

is the block `proof`, `let k ∈ {1, …, n} (K)`, and one step proving a(k)² ≥ 0
from H2 and K. The membership k ∈ X is what the claim's own "for all" gives,
so no line is cited for it, and a requires line speaks of the member by the
claim's letter and has its membership as the step does:

    9.  For all x ∈ [a, b], F(x) ∈ ℝ.
        membership, from D1, D2
        requires f(x) ∈ ℝ: from H4
        requires b − a ≠ 0: weakening, from 1
        requires (f(a) − f(b))/(b − a) ∈ ℝ: membership, from H1, H2, H4, 2, 3

reads f(x) ∈ ℝ off H4 at the member x, as the block's line `from H4, K`
would. "for all X ⊆ A" is read at a part of A. Which reading a
citation takes is read off what it cites, never tried one way and then the
other: an item whose conclusions say "for all" anywhere is read as written,
as `sum-zero-terms` gives one and `upper-bound` unfolds to one, and an item
whose conclusions do not is applied at a member; a define, which says one
equation, is read at a member, and so are `membership`, `algebra` and
`inequalities`, which each prove one fact. An `instantiate` that gives no
value to a letter of its line ranging over the claim's set reads that letter
at the claim's own, and is read at a member too: `instantiate N := n in line
1`, where line 1 says "for all N ∈ ℕ, for all m ∈ {2, …, N}, m is a product
of primes", claims "for all m ∈ {2, …, n}, m is a product of primes" of each
m. Only the claim's outer "for all" is taken off. Any other step claiming a
"for all" proves it whole, as `join`, `restate`, `substitute`,
`transitivity` and an instantiation leaving no letter open do. A step whose
body needs more than one step is still a block.

The claim's letter is the member's alone. Where a line above introduces
another x, `let x ∈ ℝ`, a step claiming "for all x ∈ S, x·x ∈ ℝ" does not have
x ∈ ℝ from it. A step read at a member may not cite a line that speaks of that
other x, nor may a requires line that speaks of the member: `assume x = 1` says
nothing of every x. Another letter in the claim says which is meant.

A naming line gives an object a name. In a theorem it opens with `let` and
`=`, is labelled rather than numbered, and stands where the name is first
needed:

```proof
let m = gcd(s, w), a positive integer                               (D1)
    def:gcd a := s, b := w, from 4, 32
    reads the number whose square is s

46. s = m²
    calculation
      s = gcd(s, w)²    45
        = m²            D1
```

It introduces m and states that m is gcd(s, w), as a textbook's "let x₁ =
min(b, c + δ/2)" does, and a step that needs what m stands for cites it by
its label. After a comma it may say which numbers m is among, in the words
the number system's notation record gives (`member`): a natural number or a
positive integer, a natural number or 0 or a nonnegative integer, an
integer, a rational number, a real number, a complex number. The record
gives a set more than one wording where textbooks use more than one, and
each is the same set: `a positive integer` says ℕ. A sign is no part of a
kind beyond those, since that a number is positive is a fact that can fail,
and a step that needs it cites the line saying it. So the let above says
gcd(s, w) ∈ ℕ, and the line under it gives the reason, written as a
requires line's reason is: a method or an item, and what it cites, all of it
above the let.

Where the item asks for a fact nothing above the let says, a requires line
under the reason gives it, as one under a step does.

A requires line rests only on its own reason, so the |AB| ≥ 0 that the
second one needs comes from line 1, not from the requires line above it:

```proof
1.  |AB| ≥ 0
    mun:distance-nonneg P := A, Q := B

let r = √(√|AB|), a real number                                       (D1)
    def:sqrt x := √|AB|
    requires |AB| ≥ 0: from 1
    requires √|AB| ∈ ℝ and √|AB| ≥ 0: def:sqrt x := |AB|, from 1
    reads the square root of the square root of the distance from A to B
```

The equation is what the name means
and needs no reason. The membership m ∈ ℕ is then said there once, as an
`obtain`'s membership sentence is: no later step writes it, and a step that
cites the let has it as a line the let says, as `inequalities, from D1`
reads m ≥ 1 off it (`READERS.md`). A naming line that says no kind of number
has no reason line.

A function's define says no kind of number. Its values are among the
numbers its rule gives them, and a line below it says any other numbers they
are among, wider or narrower, as a step with its own reason:

```proof
    let f(a) = (aᵖ⁻²) mod p, for a ∈ {2, …, p − 2}                    (D1)
          requires p − 2 ∈ ℕ: from 5.3
          reads the inverse of a modulo p
```

Wilson's theorem then says `For all a ∈ {2, …, p − 2}, f(a) ∈ ℤ` at line
5.6, by a block of its own. A line saying the values are among narrower numbers, `for all a ∈ {2, …,
p − 2}, f(a) ∈ ℤ` or `g : ℚ → ℕ`, is a fact from that line on, and a step
that needs a value's membership cites that line, as it cites a function's
type (`READERS.md`, a function's type is cited for its values). A line giving
the function a type into wider numbers, `f : ℕ → ℚ` of `let f(n) = n, for n
∈ ℕ`, makes it a function into those, as Schröder–Bernstein needs it to be,
though each f(n) is a natural number. A line saying only that each value is
in wider numbers, `L(k) ∈ ℝ` of rational values, is a fact of the values and
gives the function no type.

A line saying the values on the define's own domain gives the function its
type there only beside the define: `for all x ∈ ℝ, f(x) ∈ ℝ` says what f
gives on ℝ, and `let f(x) = F(x), for x ∈ ℝ (D1)` that f is a function on ℝ,
with no input outside it. A step citing an item that asks `f : ℝ → ℝ` cites
both, `from D1, 2`. On a part of the domain, `q : {1, …, m} → ℝ` of a q
defined on ℕ, the type stands for the values there, and the line saying them
is enough.

The numbers here are the integers, the rationals, the reals and the complex
numbers; ℕ and ℕ₀ are sets of integers. The same holds of a map a define
names, `let f = (x ∈ ℝ ↦ F(x))`. The checker reads every line of the page and
records what each says of a define's numbers (`CheckedTheorem::define_values`),
so the define is written as a textbook writes it, and each fact is said where
the proof needs it.

A naming line in a theorem's statement, between its hypotheses and `then`,
says no kind of number: the statement is what the theorem assumes, and a
reason is a step of its proof.

What follows the name tells a naming line from the `let` that takes any
member: `let x ∈ ℝ` lets x be anything in ℝ, and `let m = gcd(s, w)` names
this one number. The name is new, so the line is never read as assuming
something of a letter already in use.

A value a define names in words may be named in words: `let P be the Taylor
polynomial of f of degree n at c` is `let P = the Taylor polynomial of f of
degree n at c`, one line written two ways. `be the` names one object, where
`be a` or `be an`, as in `let A be an n × m matrix over ℝ`, lets the letter
be any member of a kind.

Above a file's first theorem a name belongs to the whole file, and another
file may import it (`import definition`). There it is a `define`, with `:=`:
`define T(k) := k(k + 1)/2, for k ∈ ℕ (D1)`. The word says where the name
lives: a `define` is the file's and may travel, a naming `let` is one
theorem's and goes no further. A `define` inside a theorem, and a naming
`let` above one, are reported. Each is cited by its label, each carries a
`reads` line, and what this document says of a define says it of either.

**A defined name and the term it names are one formula in a step that cites
the define.** A define states that the name is the term and nothing more, so
where a step cites it the name is expanded before two formulas are compared: a
step claiming `𝒫X = U ∪ T`, citing the defines of U and T, and a theorem
concluding the same thing with both sets written out say the same thing, and
the citation is checked as such. Expansion repeats, since a define may be
written in terms of an earlier one, and the step cites each define it passes
through: F(x) ∈ ℝ, where F(x) = f(x) + g(x), cites the defines of F and g.
A defined function applied is its rule at the argument, and standing alone it
is the rule itself, so `f : S → S` and a line saying every f(r) lies in S are
about one function however each is written (Euler's theorem, steps 8 to 10).

One exception: a step citing a theorem of its own file that is stated in
terms of that file's defines needs not cite those defines. The theorem and the
step speak of the same name, so nothing is expanded on the page:
`s(D(f(n), n)) ≠ D(f(n), n)` cites `lem:digit-step`, which is stated of s,
and not the define of s. A domain the define gives still has to hold:
where the step and the theorem meet only with s read out at a term, as
`s(s(D(f(n), n))) ≠ D(f(n), n)` meets `digit-step-twice` cited at D(f(n), n)
by reading s out at s(D(f(n), n)), s(D(f(n), n)) must be in ℤ. A line the
step cites may say so, or the membership rule may build it with s written
out, (D(f(n), n) + 1) mod 10 from line 1's D(f(n), n) ∈ ℤ. A theorem of
another file reaches the step's names only
through an import, which the step cites.

**A define read out is read in its domain.** Wherever the checker reads a
define out to meet what a step cites, its rule holds only at an argument in
the define's domain, and the step owes that membership. That covers the
step's claim against the item's conclusion, a cited line against one of the
item's hypotheses, and a value the step gives the item, e := t(k) of a
theorem whose e appears in its hypotheses alone. A line the step cites says
it, or one of its requires lines, the `let` introducing the argument, or a
membership said once. An argument holding a letter the formula binds is
asked where the formula is written (below). A `let` with a reason is
read as a step: its reason cites a define or a theorem as a step does, owes
the same memberships, and cites no line it does not need.

**A define written is written in its domain.** A step that writes a define
applied, g(a), without citing the define, still claims g has a value at a.
So a is in g's domain, said as it would be where the step cites the define.
It is said by:

- a line the step cites or requires;
- the `let` or `obtain` introducing a;
- the claim's own sentences;
- the membership rule, or numerals that place a in the domain, 3 ∈ {2, …,
  p − 2} where p ≥ 5.

A letter the formula binds needs nothing standing alone, since its binder
says where it lies. A term built of one, R(K + j) under "for all j ∈ ℕ₀", is
asked as a statement's is, whether or not the step cites the define: the
binders and the membership rule say it, or any line in scope, `for all j ∈
ℕ₀, K + j ∈ ℕ`, which the step need not cite. A recursion written and not read
out asks its whole argument. A `join` or a `restate` writes nothing new, and
asks nothing.

**A step that does not cite a define keeps the name as a name.** `x₁ ∈ S`,
from the define of S and lines saying x₁ ∈ [a, b] and f(x₁) < 0, uses what S
is and nothing of what x₁ is, and cites the one define
(intermediate-value, step 16.19). A reader asking where x₁ came from follows
the lines it cites back to the steps that cite the define of x₁.

**A name for a number system is the system.** `let W = ℤ` names a number
system, and so does `let W = V` where `let V = ℤ`. W is then ℤ wherever it
is written: `x ∈ W` says x ∈ ℤ, `let m ∈ W` puts m in ℤ, and no step cites
the define to read it so. The value is read with its defined names written
out and nothing more: `let P = {n ∈ ℤ : n > 0}` names a set that is no
number system, and P is kept as a name as above.

**A define may name a function.** `let S(m) = Σ(j = 1 to m) j, for m ∈ ℕ
(D1)` is "let S(m) = 1 + 2 + … + m", with the domain said beside the rule.
`S(n)` is then S applied to n, and a step that needs what that is writes it
and cites the define: `S(k + 1) = Σ(j = 1 to k + 1) j` is a link cited `D1`,
with a `requires` line saying k + 1 is in the domain. A define may stand
where the proof first needs it, as the sum formula's S does, or in the
theorem's header, between its `let` and `assume` lines and `then`, as a
textbook says "let M, N ∈ ℕ₀ and define …; then …". A define in the header
is in the context of the theorem and its names: it may use any name the
`let` lines above it introduce, the statement may use it, and so may every
step. Euclid's algorithm is stated of the sequences it defines there, and a
walk's parity can be stated of `c(k, x)`, the count of its first k edges at
x, which names the walk's edges e (`tests/elaborator/induction-under-a-condition.proof`).
The statement means its define written out: the
kernel states it so, and a theorem citing it compares its own lines with
the rule, never with the name, which the citing proof does not have. So a
step citing such a theorem meets its hypotheses and conclusion only where
each argument the statement applies the define to is in the define's
domain, and it asks that, as a step citing the define does: a step citing
ballot-recurrence at m, whose hypothesis is the formula at G(m − 1, n),
cites or requires a line saying m − 1 ∈ ℕ₀, unless what it cites makes the
membership by `membership`. A
function only one proof needs is defined there and nowhere else: it takes
no letter from any other proof.

**A let's rule shows its conditions.** A rule that divides, or takes a
root or a logarithm, shows the condition each operation asks as a step's
claim does, a function's at every member of its domain: the page says it
once, or a requires line under the let says it. The requires lines stand
right under the let, or under its reason where it says a kind of number,
and cite nothing below it; a function's speak of its argument, a member of
its domain. So a let stands below the lines its conditions rest on:

```proof
7.5.  2·t ≠ 0
      ...

let m = min(1, ε/(2·t)), a real number                                (D3)
       mun:min-real x := 1, y := ε/(2·t)
       requires 2·t ≠ 0: from 7.5
       reads the smaller of 1 and ε/(2·t)
```

**The statement's lines show their conditions.** An `assume` line, and a
let in the statement, asks what a step's claim asks: a divisor that is not
zero, a root of a number that is not negative. The page says it once, or a
requires line under the line says it. Such a requires line rests only on
the statement's lines above it, and one that speaks of the letter the line
says "for all" of speaks of a member:

```proof
  assume for all x ∈ ℝ ∖ {2}, f(x) = (5x + 1)/(x − 2)                (H2)
         requires x ≠ 2: mun:remove-member u := x, Y := ℝ, a := 2
```

**A statement speaks only of values its defines give.** Each argument the
theorem's hypotheses or its conclusion give a function a define gives is in
the define's domain, and something before the sentence says so: its own
binders, a `let` line, the membership rule (a letter a binder runs over a
range is in the system the range starts in, k of `Σ(k = 1 to n)` in ℕ), a
hypothesis above it, or a line of the proof outside a block. For a
hypothesis, that line must rest only on the hypotheses above it. A "for
all" line is read at a binder's letter: `fibonacci-odd-sum`'s
`Σ(k = 1 to n) F(2k − 1)`, with F on ℕ₀, is said by its step 3, `For all
k ∈ ℕ, 2k − 1 ∈ ℕ`. `ballot-recurrence`'s H4, at G(m − 1, n), is said by
its step 1, `m − 1 ∈ ℕ₀`, which rests on H1 alone. A statement applying F
at k − 2 with k from 1 is refused: it speaks of F(−1), which no define
gives.

**A define may name a function of several arguments**, each with its domain,
in order: `define G(a, n) := Σ(j = 0 to n) a^j, for a ∈ ℝ, n ∈ ℕ₀ (D1)` is "the
geometric series G(a, n) = 1 + a + … + aⁿ". G(a, k) is G applied to both, and
a step that needs what that is cites the define with a `requires` line for
each argument's domain the step does not otherwise have. A define takes as
many arguments as its brackets name, `define V(a, b, c) := a·b + c, for a ∈
ℝ, b ∈ ℝ, c ∈ ℝ`, and `V(x, 2, 1)` applies it to all three. Written above a
theorem, it lets the statement be about the object, as the geometric series
is stated `then G(a, n) = (1 − a^(n + 1))/(1 − a)`: the theorem is a fact about
G, and the reader meets G before the fact. A define over the theorem's own
`let` names, which do not exist above the theorem, goes in its header.

**A define applied at a sum's index, or a sequence's, is applied at every
number the index runs over.** `Σ(k = 1 to n) t(k)` of `let t(j) = j + 1, for
j ∈ ℕ` applies t at 1, …, n, each in ℕ, and asks no requires line: the sum's
range says it. `Σ(k = 0 to n) t(k)` applies t at 0, which its rule says
nothing of, and is refused. The index of a limit, n of `lim(n → ∞) S(n) = K`,
runs over ℕ, so a define on ℕ, ℕ₀ or ℤ may be applied there.

**A map is a function without a name.** `the map sending x ∈ A to e` is read
as a define's function is. Applied to a value it is e at that value: `(the
map sending y ∈ ℝ to y + 1)(x)` is x + 1, and a step reading it so says x ∈ A
where the page does not say it once. It is a function on A, which the page
says once. It may be given for an item's function letter, `thm:mean-value f
:= (the map sending x ∈ [a, b] to F(x))`, and what the item says of f(x) is
then said of F(x). A map of several arguments, `the map sending i ∈ I, j ∈
J, k ∈ K to e`, is read the same way at as many values. Written short, it
lists them before the arrow, `i ∈ I, j ∈ J ↦ e`, the same map.

**A function may be named by its rule**, as a textbook does: `the function P
on A with P(x) = e` is the map sending x ∈ A to e, one formula with it. P is a
letter of the phrase only, and names nothing outside it. A function of
several arguments lists them, `the function P on A, B with P(x, y) = e`.

**A value may be given by what it alone satisfies**: `the L ∈ ℝ such that f
has derivative L at c` is the one member of ℝ that the statement after `such
that` holds of. A step that says what it is cites
`thm:stdlib/reasoning/the-one` with two lines: one saying the statement holds
of a value v, and one saying it holds of no other member, `for all y ∈ ℝ, if
f has derivative y at c then y = v`. The step's claim is then `(the L ∈ ℝ
such that f has derivative L at c) = v`. Where nothing says there is exactly
one, the term names nothing a step can use.

**The domain of a function is written `the domain of f`**: the set f is
defined on. Where a line gives f's type, `f : A → B`, the step `the domain of
f = A` cites `mun:stdlib/functions/function-domain`.

**Functions combine at each point**, as a textbook adds them. `f + g`,
`f − g` and `f·g` are the functions whose value at x is f(x) + g(x),
f(x) − g(x) and f(x)·g(x), on the set where both are defined, `(the domain
of f) ∩ (the domain of g)`. A number beside a function acts at every point:
`c·f`, `f + C`, `C + f`, `f − C` and `C − f` are the functions with values
c·f(x), f(x) + C and so on, on the domain of f. Which is meant is read from
what the sides are, as for matrices: `f + g` adds functions where the lines
give f and g as functions, and numbers otherwise. A step that applies one at
x says that x is in the domain, as for any function: `(f + g)(x) = f(x) +
g(x)` cites `mun:stdlib/functions/function-sum-value`, and `the domain of
f + g` is given by `mun:stdlib/functions/function-sum-domain`. A power of a
function, `f^2`, is refused: in trigonometry it is f(x)², and where
functions are iterated it is f(f(x)), and a reader cannot tell which. The
square of the values is written `f·f`. A quotient of functions, `f/g`, is
refused until a theorem needs it.

**A matrix is declared with its size.** `let A be an n × m matrix over ℝ`
introduces A, with n rows and m columns, and `over ℂ` gives it complex
entries. Its entry in row i and column j is `A(i, j)`, for i in {1, …, n}
and j in {1, …, m}. That i and j are in range is the entry's condition,
asked as a quotient's divisor is. Numerals show it, as do a line saying it,
a sum whose index runs over the range, and the `let` line that put the
letter there, `let i ∈ {1, …, n}`, which is said once. An entry of a matrix
over ℝ is a real number, said once by the matrix's `let` line. So is det(A),
and the determinant of a matrix built from others, `det(A with column i
replaced by b)`, is in the system of their entries: real when all are real,
complex otherwise. A matrix is a function of two arguments, so a map of
two arguments written out, `the map sending i ∈ {1, …, n}, j ∈ {1, …, m} to
e`, is one. So is a define of two arguments on those ranges, `let E(i, j) =
e, for i ∈ {1, …, n}, j ∈ {1, …, m}`. A step saying E is a matrix cites the
define (`membership, from D1`), and E(i, j) is its entry, read by citing the
define as any value of a define is. `the n × m matrices over ℝ` is the set of them, written where a
set is wanted: a function's type, a define's domain, "for all" and "there
is". A real matrix is a complex one too, so it stands wherever a matrix
over ℂ is wanted: a law stated over ℂ is cited with real matrices as it is
written. The other way round, a complex matrix whose entries are all real
is a real matrix by `mun:matrix-with-real-entries`. For example, `B : {0, …, n − 1} → the n × n matrices over ℂ` is a list
of n matrices. A matrix is square when its two sizes are the same letter or
number, as in `n × n`.

**A vector is declared with its length.** `let x be a vector of n real
numbers` introduces x, with entries `x(i)` for i in {1, …, n}, and `of n
complex numbers` gives complex entries. A vector is a column, an n × 1
matrix, and `x(i)` is its entry in row i. So whatever is written of
matrices is written of vectors: `x + y`, `c·x`, `xᵀ`, `A·x`. It is declared
with a phrase and not as `x ∈ ℝⁿ`, because ℝ² would then be two sets: the
pairs of ℝ × ℝ and the vectors of two numbers, and `(3, 4) ∈ ℝ²` would be
false. A statement over vectors says so in words: `for all vectors x of n
real numbers, …` and `there is a vector x of n real numbers with …`.

**A 1 × 1 matrix is a number.** With x and y vectors of n numbers, `xᵀ·y`
is a 1 × n matrix times an n × 1 one, a 1 × 1 matrix, and the page takes it
as the number in it, as textbooks do: x = (1, 2) and y = (3, 4) give xᵀ·y =
1·3 + 2·4 = 11. So `(xᵀ·y)·z` is a number times a vector, and `x/(xᵀ·x)`
divides by a number. A 1 × 1 matrix, or a vector of one number, is never
declared: the page writes `let c ∈ ℝ`.

**A size is at least 1.** A matrix has at least one row and one column, and
a vector at least one entry, as in Lay. So `n × 0`, `1 × 1` and `of 1 real
numbers` are refused on a `let` line.

A size written as a letter is put in ℕ by its own `let` line, `let n ∈ ℕ`.
A letter in ℕ₀ is not a size. A size written as a term, in a claim, a
define or a set of matrices, asks to be in ℕ, and that is shown per line as
any condition is. The n − 1 of `the (n − 1) × (n − 1) matrices over ℝ`
needs a line saying n − 1 ∈ ℕ, or one it follows from.

A minor of an n × m matrix, A with row i and column j removed, is (n − 1) ×
(m − 1). So each line writing a minor shows n ≥ 2 and m ≥ 2, as it shows
its row and column in range.

**Every product is written with the dot, and what it joins says which
product it is:**

- `c·x`, `x·c`, `c·A` and `A·c`: a number times a vector or a matrix, each
  entry times c;
- `A·B`, `A·x`, `xᵀ·A` and `u·uᵀ`: the matrix product. A·B needs as many
  columns in A as rows in B, and has A's rows and B's columns;
- `x·y`, of two vectors of one length: the dot product, x(1)·y(1) + … +
  x(n)·y(n), which is `xᵀ·y`.

Some products could be read two ways, and the two always give one value.
`x·c` is a vector times a 1 × 1 matrix and a number times a vector, and both
multiply each entry by c. Of two vectors of one number, `x·y` is the dot
product and a product of 1 × 1 matrices, and both are x(1)·y(1). A textbook
passes between the readings without a word, as in (u·uᵀ)·v = u·(uᵀ·v) =
(uᵀ·v)·u. Parley does the same, and neither reading is preferred, because
they cannot differ. A product no reading fits is refused: `x·A`, with x a
vector of n numbers and A an n × n matrix. The textbook's xᵀA is written
`xᵀ·A`.

**The ring of a group.** `𝔽₂[G]`, G a group, holds the sums of elements of
G with coefficients 0 and 1, where 1 + 1 = 0. `u + v` and `u·v` are its sum
and product, and `let u ∈ 𝔽₂[G]` introduces an element of it. An element of G
stands in the ring as itself, and `1` and `0` are the ring's own beside one:
with x ∈ G, `(1 + x)·u` is an element of the ring. Inside the group the
identity is still e, and `1 = e` is `thm:ring-one`. x·y of two elements of G
is the group's product, which is the ring's of them.

- A sum of group elements, or of one and 1, is read so only where the page
  has named the ring, by writing `𝔽₂[G]` on that line or a line above it.
  Otherwise `1 + x` is refused, since nothing says which ring is meant.
  A theorem's statement names the ring itself: a line of the proof below it
  does not count, since a citation sees only the statement.
- `1 + 1 = 0` with nothing of the ring beside it is about numbers, and
  false. `1 + 1 + 0·u = 0` is about the ring.
- The ring has no other numerals, no minus, no division and no powers: `2·u`
  and `u − v` are refused.
- 1·u and u + 0 are not taken for u without a reason, as numbers' are ("An
  identity element goes without saying").
- `the coefficient of g in u` is a number: 1 where g is among the elements u
  adds, and 0 where it is not. So coefficients add modulo 2
  (`thm:coefficient-of-a-sum`).

**Why the dot.** A textbook writes the dot only for the dot product, and
every other product with the letters side by side: AB, Ax. Parley cannot.
Two letters side by side never multiply (`juxtaposition`), so `AB` is one
name, as ABC names a triangle. The other symbols are taken: `×` gives sizes
(`an n × m matrix`) and the product of sets (`ℝ × ℝ`), and readers expect it
for the cross product; `∘` composes functions; `*` is no textbook's. So the
dot means "multiply" wherever it stands, as it does for a group's
operation.

**The dot product is of real vectors.** For complex vectors, textbooks
conjugate one side so that x·x is the length squared: with x = (i, 1),
i·conj(i) + 1·conj(1) = 2, where the plain sum i·i + 1·1 is 0. They
disagree on which side. Mathematics books (Axler, Halmos, Hoffman–Kunze,
Friedberg–Insel–Spence, Horn–Johnson) conjugate the second vector, so
(c·x)·y = c·(x·y). Physics books and Strang (x̄ᵀy) conjugate the first. The
two answers are conjugates of each other. `x·y` of complex vectors is
refused until a theorem needs it, and the page will then likely take the
mathematics convention: it is the linear algebra textbooks' standard, and
set.mm's (`ax-his3`). Mathlib conjugates the first vector, so Lean would
bridge. Conjugated, the dot product of two vectors of one complex number
differs from their 1 × 1 product, so that case would be refused.

**Sums, minus, powers and division.** `A + B`, `A − B`, `−A` and `A^k` are
the sum, the difference, minus A and the power. `A/c` is (1/c)·A, and like
any quotient it shows c ≠ 0. Nothing is divided by a matrix or a vector,
and a number is not divided by one: the inverse is `A⁻¹`. A matrix product
is not commutative. `algebra` expands and collects matrices as it does
numbers, moving a number past a matrix but never one matrix past another,
so A·B = B·A is a claim to prove (`METHODS.md`). The sizes must fit: A + B
needs one size on both sides, and x·y vectors of one length. Two sizes are
one size where algebra shows them equal with nothing cited: an ((n + 1) −
1) × ((n + 1) − 1) matrix is an n × n one, and 2·n and n + n are one size,
as are n/2 + n/2 and n. Sizes equal only by a line, m of `assume m = n`,
are two sizes. A product or sum whose sizes do not fit is refused. So is
`=` or `≠` between matrices or vectors of two sizes, and a membership
putting a matrix in a set of matrices of another size.

**The identity, the zero matrix and the zero vector are named on the
page:** `let I = the n × n identity matrix`, `let O = the n × n zero
matrix` and `let z = the zero vector of n numbers`. No letter is kept for
them, and a page using I for something else names the identity
otherwise.

**A matrix with a column replaced, or a row and a column removed.** `A with
column i replaced by b` is A with b for its column i, as Cramer's rule
writes it: `x(i) = det(A with column i replaced by b)/det(A)`. `A with row i
and column j removed` is the matrix left, one row and one column smaller,
when they are struck out, renumbered so that its rows and columns run 1, …, n − 1. With
A the matrix whose rows are (1, 2, 3), (4, 5, 6) and (7, 8, 9), `A with row
2 and column 1 removed` is the matrix whose rows are (2, 3) and (8, 9): old
row 3 is now row 2.

**det, adj, tr and the inverse are written `det(A)`, `adj(A)`, `tr(A)` and
`A⁻¹`**, for A square, and the transpose `Aᵀ` for A of any size: an n × m
matrix gives an m × n one. An entry of the adjugate is `adj(A)(i, j)`, and
of the transpose `Aᵀ(i, j)`. What they mean is in their definitions
(`DATABASE.md`): det is the sum over permutations, adj is the transposed
matrix of cofactors, tr(A) is Σ(i = 1 to n) A(i, i), Aᵀ(i, j) is A(j, i),
and A⁻¹ is (1/det(A))·adj(A). A line writing A⁻¹ shows det(A) ≠ 0, as a
line writing a quotient shows its divisor is not 0. `A^(−1)` is not
written: a matrix power takes an exponent in ℕ₀.

**A polynomial says what it takes.** `let p : ℂ → ℂ be a polynomial` says
what p's argument ranges over, and so does a define: `let p(t) = det(t·I −
A), for t ∈ ℂ`. p is a polynomial when there are n ∈ ℕ₀ and c : {0, …, n} →
ℂ with p(t) = Σ(k = 0 to n) c(k)·t^k for every t ∈ ℂ. A step
citing the definition obtains the coefficients. p is applied only to
members of its domain, so p(A) of a matrix A is not written. The page
writes the sum with A, Σ(k = 0 to n) c(k)·A^k, which is how Cayley–Hamilton
is stated. A function that takes matrices is a define of its own: `let q(X)
= X·X + I, for X ∈ the n × n matrices over ℝ`.

**A function on pairs is defined by its two coordinates**, with the pair in
the `for` clause:

```proof
let v(x, y) = q·x − p·y, for (x, y) ∈ X × Y                   (D1)
    reads the height of a point above a line
```

v takes one argument, a point of X × Y, so it may be applied to a letter for
one, `{z ∈ X × Y : v(z) < 0}`, and v(a, b) is its value at the point (a, b).
A step citing D1 at (a, b) needs a ∈ X and b ∈ Y. At a point z the define says
nothing until a line names z's coordinates, z = (a, b)
(`thm:product-set-members`). `for x ∈ X, y ∈ Y` defines a function of two
arguments instead, which is not applied to one point.

**A function may be defined by cases**, one case to a line, as a textbook
prints it inside a brace:

```proof
let h(x) = f(x)      if x ∈ C
           g⁻¹(x)    otherwise,  for x ∈ A                    (D2)
```

Every line but the last gives a value and the condition it is taken under;
the last gives the value `otherwise`, which is what makes the cases cover
the domain and never overlap without anything having to say so. A define
continues until the line carrying its label. The lines are one term,
`f(x) if x ∈ C, g⁻¹(x) otherwise`, which may also be written on one line,
and three or more cases nest from the right: `a if P, b if Q, c otherwise`
on three lines is `a if P, (b if Q, c otherwise) otherwise`. A step that
needs a value writes it and cites the define, from the line saying which
case it is in: `h(t) = g⁻¹(t)`, justified `D2, from` a line saying t ∉ C.
The line gives a case's condition or its negation, and the value claimed
is the one that case gives. That t is in h's domain, A, comes from a line
the step cites or from a `requires` line, as for any defined function.

**Functions may be defined by recursion**, from their values at the start
and rules for the values after, and several together, as a textbook writes
an algorithm that keeps several numbers:

```proof
let a(0) = M,  b(0) = N,
    a(k + 1) = a(k)             if b(k) = 0
               b(k)             otherwise,
    b(k + 1) = 0                if b(k) = 0
               a(k) mod b(k)    otherwise,   for k ∈ ℕ₀                   (D1)
```

Each argument is given its domain after `for`, in bracket order. An argument
some rule's head writes as a numeral, or as its letter plus a numeral, `k +
1` or `k + 2`, is an index, and runs over ℕ₀ or ℕ. One every rule writes as
its bare letter is a parameter, and may run over any set. Pascal's rule
recurs on both its arguments, `let B(n, 0) = 1, B(0, k + 1) = 0, B(n + 1, k +
1) = B(n, k) + B(n, k + 1), for n ∈ ℕ₀, k ∈ ℕ₀`. The powers of x keep x as a
parameter, `let P(x, 0) = 1, P(x, k + 1) = P(x, k)·x, for x ∈ ℝ, k ∈ ℕ₀`.
The rules give each name exactly one value at each combination of index
values: a combination no rule covers, or one two rules cover, is a defect.
A rule may reach back further than one, `F(k + 2) = F(k + 1) + F(k)` beside
`F(0) = 0` and `F(1) = 1`. An index over ℕ starts at 1, as the harmonic
numbers do, `H(1) = 1, H(k + 1) = H(k) + 1/(k + 1), for k ∈ ℕ`.

A recursion may give functions, and may define a symbol:

```proof
define repeated-shift: f♯⁽⁰⁾ = f,
       f♯⁽ᵏ⁺¹⁾ = the function g on ℝ with g(x) = f♯⁽ᵏ⁾(x + 1),
       for f a function from reals to reals, k ∈ ℕ₀    (D1)
       reads f moved k to the left
```

Each rule's head is the symbol at its index: the raised run in brackets
stands where a bracketed argument would, after the mark where the symbol
has one, `f♯⁽ᵏ⁺¹⁾`, or straight after the slot where it has none. The k-th
derivative, `f⁽⁰⁾ = f, f⁽ᵏ⁺¹⁾ = (f⁽ᵏ⁾)′`, is written this way, and is refused
until the database's `nth-derivative`, which writes its pattern today, is
removed. f, written bare in every head, is a parameter. The values are
functions, and the rules are read as any recursion's are: one value at each
index, and each call below its head. A step that needs f♯⁽ᵏ⁺¹⁾ writes it and
cites the define. It is in scope as any symbol define is.

A rule says its value from values of this name or another the define gives,
from its own letters, and from what was named before the define. Each value
it calls is below its head. Comparing the indices in bracket order, the
call's are the head's up to one where it is smaller, and after that one it
may put any term. That is how Ackermann's `A(m + 1, n + 1) = A(m, A(m + 1,
n))` calls A(m, …). At a parameter a call may put any term, `Q(x, k + 1) =
Q(x², k)`. A call that is not below is a defect, and the page says nothing
more of why the recursion ends.

A rule may be by cases, written as above. The define states the functions
and nothing about them, so a name is never unfolded into its rule: a step
that needs a value writes it and cites the define. `a(0) = M` cites `D1`;
`b(k + 1) = a(k) mod b(k)` cites `D1, from` a line saying b(k) ≠ 0, the case
being taken as for a define by cases, with a `requires` line saying k ∈ ℕ₀.
What holds of every value is proved by induction, as anything true for all
k ∈ ℕ₀ is.

A theorem stated over a sequence it defines by recursion speaks of that
sequence, and a step citing it speaks of the citing proof's sequence of the
same name, defined in its statement or its proof. The citation holds where
the two are one recursion: the same names in the same order, the same
arguments with the same domains, and the same rules as written, apart from
the letters, with the cited theorem's letters given what the citation gives
them.
A rule written another way, `1 + F(k)` for `F(k) + 1`, or with an identity
element more, defines another sequence, as set.mm writes it.

**A step may cite a define** by its label alone, `D1`, or with the lines it
uses, `D1, from 3`. Its claim is an equation with the name on one side,
applied or not, and on the other what the define says the name is: `M(C) =
{g(y) : y ∈ B ∖ {f(x) : x ∈ C}}` cites `D1, from` a line saying C ∈ 𝒫A.
This is the reading a calculation link citing the define makes, as a step
of its own.

**A define with a parameter also states what its function is on**, since the
domain is written beside the rule: `let t(c) = g·c, for c ∈ H (D2)`
gives `t is a function on H`, cited `D2` as a step or `from D2` in a
`requires` line. It states nothing about where the values lie, save what
the page says once of its rule or its kind says, and a later line puts them
only in a set among those numbers: `t : H → gH`
is proved, from a line saying each value is in gH, as Lagrange's step 8.2
does. The domain may be a set another define names, as Euler's `let f(r) =
(r·a) mod n, for r ∈ S` is on S. A cited item whose `let g : D → ℝ` the citation fills with a defined
function, `g := g`, asks that type in a `requires` line citing the step that
proves it, as the mean value theorem's steps 10 to 15 do. The page says the
type once where the define's domain holds D and its rule, at a point of D,
is in ℝ by what the page says once: `t(j) = j + 1, for j ∈ ℕ` is a function
from ℕ into ℝ, and no line says so, while `t(j) = j/x` needs one. A citation
that writes the define out as its rule asks the same of it.

**A define outside a theorem belongs to the file.** Written above a theorem,
it may be used in that theorem's statement, as a textbook writes "let
Tₖ = k(k + 1)/2" once and then states results about Tₖ:

```proof
define T(k) := k(k + 1)/2, for k ∈ ℕ                     (D1)
       reads the k-th triangular number

theorem tri-one
  then T(1) = 1
```

Another file uses it by importing it, `import definition proofs/tri/T`, or
under a name of its own, `import definition proofs/tri/T as U`. Where a step
writes T out, the import gives a label and the step cites it,
`import definition proofs/tri/T (D1)`; an import gives no label that nothing
cites. Every define is imported as a `definition`, whether or not it takes an
argument. What the statement says in set.mm writes the rule out, so a
theorem citing `tri-one` needs nothing of T imported and its own T, if it has
one, is a different thing.

**A define may name a phrase**, a new way to say "A is a B", and give its
meaning:

```proof
define triangular-number: n is a triangular number means
       n ∈ ℕ and there is k ∈ ℕ with n = k(k + 1)/2                    (D1)
       reads n is k(k + 1)/2 for some natural number k
```

After `define` come the name the phrase is imported and cited by, a colon,
the phrase, `means`, and the meaning, which is a statement. The phrase opens
with a letter and then one of three things: `is a` or `is an` and a noun, as
`n is a triangular number`; `is` and another word, as `U is open` or `f is
continuous on D`; or a verb, as `f tends to L at c` or `f has derivative L at
c`; or, for a phrase that binds a letter, a word and a bracket, as
`lim(x → a) f(x) = L` (below). A letter in it is a slot, where a term
goes; a word of two letters or more is a word; and a letter joined to the
word after it by a hyphen is an attached slot, the p of `H is a Sylow
p-subgroup of G`, which takes one letter or one numeral and nothing longer.
A phrase has any number of slots, and a word stands between any two,
unless `«…»` marks letters as slots side by side: `M is the midpoint of
«AB»` has the slots M, A and B, and `△«PQR» is isosceles` has P, Q and R
after the △. A use writes them without the marks, `M is the midpoint of
AB`, as the pattern `_ is the midpoint of __` the define makes does. The marks hold
two letters or more and no other letter, and the word may write a symbol
before or after them. They are needed only where slots touch. Its slots are
the letters its meaning leaves free: a letter of the phrase the meaning does
not use, or one the meaning uses and the phrase does not write, is a defect.
What a slot takes is what the meaning says it is, and a meaning that leaves
a slot's sort open is a defect.

Being a B includes being what a B is: the meaning says `n ∈ ℕ` itself, so a
line saying n is a triangular number gives n ∈ ℕ to a step citing the
define. A phrase with nothing to belong to says nothing of it, as `u is an
upper bound of S means for all s ∈ S, s ≤ u` does.

**A `where` part says what a slot is** where the meaning alone does not.
`|W|` could be the size of a set or the absolute value of a number, and
`a(i)` a function's value, a property holding of i, or a times i, so a
meaning that writes only those leaves W and a open. The define says them
after its meaning:

```proof
define clique: W is a clique in E of size at least n means
       n ≤ |W| and for all Y ⊆ W, if |Y| = 2 then Y ∈ E, where W is a set   (D1)
       reads W has at least n points, and every pair of them is in E
```

Each piece after `where`, between commas, is `<slot> is a set`, `<slot> is
a point`, `<slot> is a number`, `<slot> is a function from <things> to
<things>`, things being numbers or points, or `<slot> is a group with
operation · and identity <name>`; or a list of slots, `M, A and B
are points` or `ξ, c and x are numbers`. `|AM|` is a
distance only of points, and otherwise the absolute value of a product, so
a meaning that writes it says what its letters are: `M is the midpoint of
«AB» means … |AM| = |MB|, where M, A and B are points`. A piece
says a kind and no fact. The meaning is what follows `means`, up to the
comma before `where`, and a fact the phrase should bring, such as `W is
finite`, is written in the meaning. A `where` part names only slots, each
once, and only a slot the meaning does not settle by itself; naming one it
settles already is a defect, except in a phrase another notation writes too
(below), which names them all. Slots the meaning relates share what it leaves
open: here W holds things of any sort, and E holds sets of those things. A
piece may also say what a letter its quantifiers bound ranges over, `ε, δ
range over ℝ`, so the meaning may write `for all ε > 0`.

A phrase about a group says so in the words of a group's `let` line. The
meaning may then write the group's operation, inverses and powers, and its
identity by the letter the piece names:

```proof
define torsion-free: P is torsion-free means
       for all g ∈ P, for all n ∈ ℕ, if gⁿ = e then g = e,
       where P is a group with operation · and identity e              (T1)
       reads only the identity of P has a power gⁿ, n ≥ 1, that is the identity
```

It is said only of a group a `let` line introduces, with that letter for its
identity: `H is torsion-free`, H a subgroup of G, is a defect.

**A long meaning may be followed by sentences** in place of a `where`
part, so that it is not one long sentence. The meaning ends with a full
stop, and each sentence after it says one thing:

- Any statement, `c ∈ S.`, is part of the meaning too: the phrase says each
  of them, joined by "and". A step that proves the phrase cites a line for
  each, and one that reads it out claims them, sentence by sentence.
- `ε, δ and x range over ℝ.` says what letters range over. For a letter a
  quantifier binds, it is the range a `where` part gives (`ε, δ range over
  ℝ`). A letter no quantifier binds is bound by it: "for all x ∈ ℝ" is put
  around the smallest statement holding every x. That is where a textbook
  means it in "if 0 < |x − a| < δ then |f(x) − L| < ε", which leaves it
  unwritten.
- `δ is also chosen with P.` adds P to what the `there exists` introducing
  δ asks of it: the meaning's `there exists δ > 0 such that Q` becomes
  `there exists δ > 0 such that P and Q`.
- `f is a function from numbers to numbers.`, `W is a set.`, and any other
  piece a `where` part may hold, each as a sentence.

```proof
define gathered: S is gathered at c means
       S ⊆ ℝ. c ∈ S.
       For all s ∈ S, s ≤ c.                                           (D1)
       reads S is a set of real numbers, c is one of them, and none is above c
```

The formula is the one the meaning written out in full gives, so a step
citing the define meets the same statement either way. A sentence naming a
letter the meaning does not write, a range for a letter given twice, or `is
also chosen` for a letter no `there exists` introduces is a defect.

Every phrase also gives its negation: `4 is not a triangular number` is
`not (4 is a triangular number)`, one formula written two ways, so the not
is the whole meaning's, and π is not a triangular number because π ∉ ℕ. A
phrase with a verb is negated with `does not` and the verb's plain form: `f
does not tend to L at c` is `not (f tends to L at c)`, and `f does not have
derivative L at c` is `not (f has derivative L at c)`. A
phrase whose own words write "and" or "or", `d is a common divisor of a and
b`, is bracketed beside "and" and "or" as betweenness is (Formulas).

**A phrase may be one another notation writes, of things of another sort.**
`P is between A and B` is said of points, and the library says it of numbers
too:

```proof
define between-numbers: ξ is between c and x means
       (c < ξ and ξ < x) or (x < ξ and ξ < c),
       where ξ, c and x are numbers                                    (D4)
       reads ξ lies strictly between c and x, whichever is the smaller
```

What stands in the slots says which is meant, as it says whether `|x|` is an
absolute value or a size. So the define says in its `where` part what every
slot is, the ones its meaning would settle among them: the sorts that tell
two meanings apart are on the page and not worked out. A notation record says
them in its `sort` field. Some slot must take a sort the other notation does
not take there. Two phrases of numbers may not be written alike, and leaving
a slot unsaid is a defect at the define too. Where a file has both, a
letter in one says what it is before it stands there, `let P be a point` or
`let ξ ∈ ℝ`. Two things are never shared: a symbol, `f′`, and `P is a point`,
which is how a line says what P is.

**A phrase may bind a letter**, as a limit binds x:

```proof
define limit: lim(x → a) f(x) = L means
       for all ε > 0, there exists δ > 0 such that if 0 < |x − a| < δ then |f(x) − L| < ε.
       ε, δ and x range over ℝ.
       δ is also chosen with (a − δ, a + δ) ∖ {a} ⊆ the domain of f.
       f is a function from numbers to numbers.                         (D1)
       reads f(x) is as close to L as wanted for every x ≠ a close enough to a
```

The letter written before the arrow is bound, not a slot. It is written
once more, as the argument of the slot after the bracket, and nowhere else,
as `the function P on A with P(x) = e` writes P twice. So `lim(t → c) g(t)
= M` is the same formula with t for x, and a use's letter never meets one
inside the meaning. The slots are a, f and L. In `lim(x → a)`, what follows the bracket is a
slot applied to the bound letter and nothing else: `lim(x → 2) (x² + 3x) =
10` does not read. The function is named first, `let g be the function on ℝ
with g(x) = x² + 3x`, and then `lim(x → 2) g(x) = 10`. The whole sentence is
the statement, and `lim(x → a) f(x)` alone is not a term. Its negation is
written with `≠`: `lim(x → a) f(x) ≠ L` is `not (lim(x → a) f(x) = L)`.
After "not" the phrase takes brackets, as a phrase in words does.

**A sequence's limit is a phrase of the same kind**, with ∞ where the point
stands:

```proof
define sequence-limit: lim(n → ∞) x(n) = L means
       for all ε > 0, there exists N ∈ ℕ such that |x(n) − L| < ε for all n ≥ N.
       n ranges over ℕ. ε ranges over ℝ.
       x is a function from numbers to numbers.                         (D1)
       reads x(n) is as close to L as wanted from some n on
```

The slots are x and L. What follows the bracket may be any formula in n:
`lim(n → ∞) 1/n = 0` is said of the sequence sending n ∈ ℕ to 1/n. The
formula's conditions are asked for every n ∈ ℕ. `lim(n → ∞) x(n) ≠ L` is its
negation.

**A symbol may bind a letter**, as a series does:

```proof
define series: Σ(k = m to ∞) t(k) is
       the L ∈ ℝ such that lim(n → ∞) Σ(k = m to n) t(k) = L,
       for m ∈ ℕ₀, t a function from numbers to reals                   (D2)
       reads the limit of the sums of the first terms
```

A series is a term. What follows the bracket may be any formula in k, and
its conditions are asked for every whole number k from m on. Where the sums
have no limit, the term names nothing a step can use.

An integral binds its letter after the `d`:

```proof
define integral: ∫(a to b) f(t) dt is
       the I ∈ ℝ such that f has integral I from a to b,
       for a ∈ ℝ, b ∈ ℝ, f a function from numbers to reals            (D3)
       reads the integral of f from a to b
```

What stands between the bracket and the `d` may be any formula in t, and its
conditions are asked for every t ∈ [a, b]. Where f has no integral from a to
b, as when b < a, the term names nothing a step can use.

A define of a phrase is an item of its file. A step uses what the phrase
means by citing it, by its label in its own file, `D1 n := 6, from 2`, and
in another file as a definition, `def:triangular-number n := 10, from 2`,
after `import definition proofs/tri/triangular-number`; the phrase and its
meaning are then one formula. A file writes a phrase only where it defines
it above the theorem or imports it. A define of a phrase is never mundane,
in the standard library or anywhere else: a proof imports the library's
`upper-bound` with `import definition stdlib/calculus/upper-bound` and cites
`def:upper-bound`. In set.mm a phrase is its meaning written out, so set.mm gets no symbol for
it.

The alternative was to make the name opaque and require a `substitute` step at
every crossing, which is what this document's rule about unfolding a definition
would ask for if a define were one. It is not: unfolding `even` or `divides`
tells a reader something, and unfolding a local name tells them nothing, while
costing fifteen bridging steps that each put back the long expression the name
was introduced to avoid.

**A define may name a value in words**, a noun phrase that opens with `the`,
and say what the value is:

```proof
define shift: the shift of f by h is the function g on ℝ with g(x) = f(x + h),
       for f a function from reals to reals, h ∈ ℝ    (D2)
       reads f moved h to the left
```

After the name and colon come the phrase, `is`, the value, which is a term,
and a `for` part. Slots are read as in a phrase that names a statement: a
letter is a slot, a longer run is a word, and two slots never stand side by
side. Every slot is a letter the value uses, and every letter the value
leaves free is a slot. The `for` part gives each slot, in order, what it must
be: in or inside a set, `n ∈ ℕ₀`, as a function define's arguments are, or a
function, `f a function from reals to reals`. A condition may speak of the
slots before it: the Taylor polynomial of f of degree n at c asks `c ∈ the
domain of f⁽ⁿ⁾`.

The phrase stands wherever a term may: `let s be the shift of f by h`, then
`s(x)`; or in place, `(the shift of f by h)(x)`. A step that needs the value
cites the define, `D2` in its own file or `def:shift` in another, with a `requires` line
for each `for` condition the page does not say once, as for a function
define's domain. In a step citing the define, the phrase and its value are
one formula. It is in scope as a phrase that names a statement is: in its own
file below the define, and in each file that imports it.

**A define may name a symbol.**

```proof
define difference: f† is the function g on ℝ with g(x) = f(x + 1) − f(x),
       for f a function from reals to reals    (D1)
       reads the forward difference of f
```

This gives `f†` its meaning as a noun-phrase define gives its words theirs.
The pattern is a slot with a mark after it, `f′`, `f*` or `f†`, perhaps
followed by an index raised in brackets, `f†⁽ᵏ⁾`, or a slot with the index
alone, `f⁽ᵏ⁾`. The `for` part says what each slot takes. A mark is one
character that is no letter, digit, bracket, or raised or lowered
character, and no token another notation writes, so a symbol reads one way
only. A symbol whose pattern another notation already writes is refused,
whatever its slots take: a define never overrides a meaning. The derivative, `define
derivative: f′ is …`, is refused until the library stage removes the database's `derivative`, which
writes `_′` today. A file writes the symbol only where it defines it above
or imports it, `import definition stdlib/calculus/derivative`. Elsewhere
`f′` is a name, as P′ is a point beside P. Within its scope `f′′` is the
symbol applied twice.

**A define is followed by a `reads` line** giving, in words, what the name
means: one line, directly under the define, required on every one. Because a
define states only what its name is, the acceptance test has nothing to check
about it, and
a reader can meet a construction with no idea why it is there. The subsets
proof is where this was noticed: it named one half of a split and wrote the
other half out in full, so the two halves did not look like two halves.

**A phrase define may carry a `decided` line** under its `reads` line,
naming the methods that decide the phrase where every term it is said of is
a closed numeral expression: `decided arithmetic, inspection` under `define
odd: n is odd means n ∈ ℤ and not (2 divides n)` lets `requires 5 is odd:
arithmetic` stand. It does for a define what the `decided` field does for a
record (`DATABASE.md`).

**A phrase define may carry a `commutes` line** under its `reads` line,
naming two of its slots whose order does not matter: `commutes A and B`
under `define midpoint: M is the midpoint of «AB» means M is between A and B
and |AM| = |MB|` makes "M is the midpoint of AB" and "M is the midpoint of
BA" one claim, matched in either order with no step, as a record's
`commutes` field does (`DATABASE.md`). The checker swaps the two slots in
the meaning and holds that the result is the same claim, by the swaps the
meaning's own notations allow and by turning equations: "M is between B and
A" is "M is between A and B", and |BM| = |MA| is |AM| = |MB| turned round. A
`commutes` line whose swap changes the meaning, as it would of `|AM| =
2|MB|`, is a defect, and so is one naming a letter that is no slot of the
phrase.

**A block opener may carry a `note` line** saying in one line what the block
is doing. That is the only prose in a proof that is not about a single named
thing, and it is allowed because some of what a reader needs is not a formula:
that a proof is splitting a set into two families is not something any step
claims. It is one line, it sits under the method, and it is optional, because
most blocks do not need one. A part of a block may carry one too, directly
under its marker: a proof by cases says what each case does where the case
begins, rather than both at once above them.

Neither line is read by the elaborator, and nothing can judge the words. What
is checked is that a define has a reading, and that a note belongs to a block.
Prose anywhere a step can go is deliberately not allowed: the pressure to name
things well and to split blocks legibly is what makes the formal text the
readable one, and a free comment takes that pressure off.

**A calculation shows its working.** Each line of the chain gives its own
reason, as a textbook calculation does:

```proof
2.  n² = 2(2k² + 2k) + 1
    calculation
      n² = (2k + 1)²           substitute line 1
         = 4k² + 4k + 1        algebra
         = 2(2k² + 2k) + 1     algebra
```

- A chain line's reason is checked as if the line were a step of its own,
  claiming "the term above relates to this term".
- On a chain line, `algebra, from L` uses the equations line L says, as
  a step would. A link that only puts one side of L's equation for the
  other is better written `substitute line L` (`LINTER.md`).
- The requires lines of every chain line go under the calculation step,
  each written once.
- A chain line has no number, so nothing can cite it. A fact another step
  needs stays a numbered step, and a chain line may cite it by number.
- A reason that opens a block or names something new, such as `obtain` or
  `cases`, is never a chain line's reason.
- A statement that is not a chain shows its working the same way, with
  `substitute` and rows:

```proof
2.  d divides 1
    substitute
      d divides (n + 1) − n      1
      d divides 1                algebra
```

- Whether a step that only one chain line uses should move onto that line
  is the linter's question (`LINTER.md`). The checker accepts both.

**Every fact with a letter in it is written where a reader checks it**: as
a numbered step, or as a chain line or a substitute row with its reason
beside it. An identity `algebra` proves, an exponent law, a function value:
each is written out, never left for the reader to supply.

**A fact about closed numerals is not.** `0 + 1 = 1` has no letter in it and
gives a reader nothing to check but working it out, so it names
`arithmetic` where it is used rather than standing as a step for one line
to cite: as the source of a substitution, `substitute 0 + 1 = 1
(arithmetic)`; as the reason on a chain line, `= 1(1 + 1)/2    arithmetic`;
and as a `requires` line an item's hypothesis reads, `requires 9 = 3·3:
arithmetic` under `3 divides 9`. The checker refuses `arithmetic` in any of
these places for a fact with a letter in it, and the elaborator works each
fact out before proving it, as it does a step's.

A closed fact that takes a square root, or writes π, e, `ln`, `exp`, `sin`,
`cos` or `°`,
names `real arithmetic` in the same
places, and for the same reason: `substitute √8 = 2·√2 (real arithmetic)`,
`= 2·√2    real arithmetic` on a chain line, `requires √2 − 1 ≠ 0: real
arithmetic`. What each of the two decides, and the line between them, is in
`METHODS.md`.

Where none of those places can carry it, the fact is a numbered step after
all, justified by `arithmetic`: where the proof's shape asks a line and not a
reason. An induction's base case of numerals alone is one, read by the
induction as its base, and so is a fact a method takes only from the lines it
cites, as `transitivity` takes the birthday problem's 23 ≤ 365. A step a
numeral fact could have been written beside
instead is still a line too many.

A chain line whose terms have a letter in them may still name `arithmetic`
where the only change between them is closed: `2/1 − 2/(n + 1)` to
`2 − 2/(n + 1)` uses the fact `2/1 = 2` and nothing else. The two terms are
compared where they differ, and every differing piece must have no letter in
it; each is worked out as a closed fact is. A change touching a letter,
`k(k + 1)/2 + (k + 1)` to `(k + 1)((k + 1) + 1)/2`, is still `algebra`'s.

`real arithmetic` is named the same way, where each piece that changes is
closed and real arithmetic works it out: `cos(x)·cos(π)` to `cos(x)·(−1)`
uses the fact `cos(π) = −1` and nothing else.

```proof
4.3.  −a + −b ≤ |a| + |b|
      inequalities, from 2, 3

4.4.  |a + b| ≤ |a| + |b|
      calculation
        |a + b| = −(a + b)              def:abs x := a + b, from C2
                = −a + −b               algebra
                ≤ |a| + |b|             4.3
```

**A substitution names its variable, and its place in the list says
nothing.** Each `v := t` gives the value of the variable v, found by its
name: `def:divides n := c, d := d` and `d := d, n := c`
are one citation, and so are `instantiate x := 1, y := 2` and
`instantiate y := 2, x := 1`. This holds wherever `:=` is written: citing a
definition or a theorem, obtaining from one, and `instantiate`.

**No pair says what goes without saying.** A theorem's or an axiom's
variable is found by matching its statement against what the step claims
and cites, and its pair is written only where that does not fix it: `thm:
triple-from-parameters, from 1.2`, not `a := a, b := b, …`. A definition
folded or obtained from is about one letter, its subject, and with no pair
for it the subject is the proof's letter of the same name: `mun:coset, from
K1, K2` is about the proof's u. Its pair is written where the subject is
anything else, `mun:coset u := x`. So a definition's pair never names its
subject for itself, and a theorem's, `n := n`, only where matching does not
find n; the gate reports one a step is checked and built without.

Wherever a step's claim must be an instance of a formula, such as P(k + 1)
in an induction step, the conclusion of a theorem applied with `n := p`, or
the body of a definition, the instance is literal: the formula with the
substitution made and nothing else changed. A tidier form is a separate
`algebra` step, before or after the literal instance, and is never written
in its place.

**Spellings of one formula are one formula, wherever they stand.** The
page may write one fact more than one way: `x > 0` and `0 < x`, `x²`
and `x^2`, `aᵏ⁺¹` and `a^(k + 1)`, a product over `k ∈ {1, …, n}` and from `k = 1 to n`,
`X ⊆ A` and `X ∈ 𝒫A`, `P is on line AB` and `P ∈ line AB`, and
`P is not on line AB` and `P ∉ line AB`. Each pair is one formula
wherever the tools compare two: a claim and the instance it must be, a
`substitute` and the line it makes, a calculation's links, a cited line
and what it answers, and a `restate`. So `X ⊆ A, restate H2` holds
where H2 says X ∈ 𝒫A, and nothing is cited for it. Each tree is read in
one spelling, the second of each pair above, and the two are compared
once. Which spellings build one formula is the notation records' to say.

**An identity element goes without saying, wherever it stands.** Two
formulas that are the same once their identity elements are dropped are one
formula, wherever the tools compare two: a claim and the instance it must
be, a `substitute` and the line it makes, a calculation's links, a cited
line and what it answers, and a citation's hypothesis at its values:
sum-last at n := 0 asks t on {0, …, 0 + 1}, the range ending at 1. P(n) saying L(p) ≤ L(p + n) has the base case
L(p) ≤ L(p), not L(p) ≤ L(p + 0); substituting p(a) = 0 into p(x) = (x −
a)·q(x) + p(a) gives p(x) = (x − a)·q(x); and no step says p = p + 0.
Nothing is cited for it. Which element is an identity, and on which side,
is the operation's notation record's to say (`identity`): 0 on either side
of +, and on the right of −; 1 on either side of ·, and on the right of /
and of a power. So x − 0 is x and 0 − x is not, x^1 is x and 1^x is not.
Nothing else is tidied: 0·x stays 0·x, since 0 is not an identity of the
product, terms are not reordered, and an element is never supposed where
none is written, to read x as x + 0. And an equation whose two sides are
then the same needs no line, as a set-builder's "t = a·m + b·n" at t :=
a·x + b·y with m := x and n := y.

**Two values of a function at arguments equal by algebra are one value in
`algebra`.** f(n + 1 − 1) and f(n) are one, and so are g(x/2 + x/2) and
g(x) and A(i + 0, j) and A(i, j). The arguments must be equal by algebra
with nothing cited, as sizes are. This holds for a function's value, a
define's value and a matrix's or vector's entry, and only inside an
`algebra` step. Of two such values the step is read with the one of fewer
parts, so f(n) ∈ ℝ is the membership it asks. A line that only changes
such an argument, cos((x − π/2) + π/2) = cos(x), is then not needed by an
`algebra` step that cites it.

An identity law here is a number's, so dropping an element asks that what is
left be one. The 1 and 0 of a group's ring, and g¹ and g⁰, are not dropped. That is said once where it is a letter's or a numeral's
(`READERS.md`), and is a `requires` line like any other membership where it
is not: x + 0 is x for a function's value only where the step says b(0) ∈ ℝ.
An `instantiate` or `restate` that meets its claim only by dropping an
element asks that what it leaves be a number, as any method does. A
`restate` carries no requires line, so it meets so only where that is said
once; where it is not, the step is an `algebra` step with its requires line.

"The substitution made" is made on the parsed formula, not on the characters.
Replacing the characters of n with those of k + 1 in n(n + 1)/2 would give
k + 1(k + 1 + 1)/2, and the sum formula writes (k + 1)((k + 1) + 1)/2. The
parentheses are whatever the text needs in order to parse to the right shape.
Three consequences:

- **Parentheses are not compared.** Two texts that parse the same are the same
  instance, so a redundant parenthesis changes nothing. "Nothing else changed"
  is therefore a statement about the parsed formula and not about the
  characters a reader sees.
- **A substitution may not capture.** If the term being substituted names a
  variable that is bound where it lands, the step is rejected rather than the
  variable quietly renamed, and the text carries the condition in words, as
  `READERS.md` allows: "x does not appear in the expression". Renaming in
  silence would make the machine do something the page does not show. No
  substitution in the corpus is near this. A citation is held to the same:
  what a letter of the cited item stands for, written as a pair or read off
  the lines, may not name a letter bound where it lands. An item concluding
  "there is j ∈ ℤ with p < j" gives "there is j ∈ ℤ with i < j" at p := i,
  and never "there is i ∈ ℤ with i < i".
- **An unwritten pattern abstracts every occurrence.** Where P is read off a
  claim rather than written, as in an induction, it is the claim with every
  occurrence of the variable abstracted. That is what turns n(n + 1)/2 into
  (k + 1)((k + 1) + 1)/2 and it needs no further choice.

Two conventions apply at every citation and are stated here so that they
are not hidden steps:

- Where a cited item's conclusion is several sentences, a step may claim
  any one of them.
- Where a cited **line** claims several sentences, it supplies each of them
  separately and the step may use any, and it supplies their conjunction,
  joined from the left as a claim of several sentences is: "A. B" and
  "A and B" are one claim, so a line written either way gives `or-right` the
  B that is "A and B". Supplying the conjunction as well as the sentences asks
  nothing of a method, since an extra true fact never changes whether a step
  elaborates (`METHODS.md`). Bezout's line 1 claims five sentences and is
  cited seven times, each time for a different part. The alternative, that a
  line names one formula and so supplies only the conjunction, was rejected:
  every method would need to take a conjunction apart before doing its own
  work, which is propositional reasoning inside methods that have no business
  doing any. At kernel level the line is a conjunction either way, and the
  projection out of it lives in the method's expansion. The cost is that a
  citation of a long line does not say which sentence is meant; the cure is to
  keep a line short when a later step will want only part of it, not to change
  this rule.
- Where a sentence of a cited item is "A ↔ B" and a line stating A is
  given in `from`, the step may claim B, and likewise from B to A. This is
  how a definition is unfolded and folded: the defined phrase is one side
  and its meaning is the other.
- Where a sentence of a cited item is conditional, "if A then B", and a
  line stating A is given in `from`, the step may claim B. This is how a
  definition by cases, such as |x|, is unfolded: the case assumption in
  `from` selects the branch. The alternative of naming the branch with a
  keyword on the citation was considered and rejected as saying what the
  reader can already see.
- A cited equation may be read from either side — in a calculation, a
  `substitute`, or as an item's hypothesis — and nothing is written to say
  which: an equation says the same thing both ways, and the reader sees
  which side the line uses.
- Where a cited line claims a chain of equations, it supplies the equation
  between any two of its terms, either way round: `|QA| = |QB| = |QC| =
  |QD|` gives `|QA| = |QD|` as well as `|QA| = |QB|`. A step claiming a
  chain shows each equation between neighbouring terms, and the rest follow
  from those. `join` gives the chain from lines saying the neighbouring
  equations, and infers nothing, as it never does. From lines saying other
  pairs, a neighbouring equation is a deduction, made by a method such as
  `algebra`:

  ```
  4.  |QA| = |QB| = |QC| = |QD|
      join 1, 2, 3
  ```

  where lines 1, 2 and 3 say `|QA| = |QB|`, `|QB| = |QC|` and
  `|QC| = |QD|`.
- Inside a block that opened with `let x ∈ X`, a cited line saying "for
  all a ∈ X, P(a)" supplies P(x). The block is already about every member
  of X, and x names the one it is about, so the line is read as the block
  reads it: `5.8. For all a ∈ {2, …, p − 2}, a·f(a) ≡ 1 (mod p)`, cited in
  a block opened by `let x ∈ {2, …, p − 2}`, supplies `x·f(x) ≡ 1
  (mod p)`. The letters need not agree; the sets are written the same.
  A `let x ∈ X` of the header is read the same way, at every step. Where
  a block's let and the header's both give a letter of X, the block's is
  meant, as an inner letter hides an outer one.
  Where blocks around the step open with two letters of X, the citation
  does not say which is meant, and the step is an `instantiate` instead.
  The line at any other term, such as f(x), is an `instantiate` too: the
  page says that the term is in X, which no `let` has said.

Each method is a database item with a specified expansion, as `READERS.md`
requires. The expansions are not yet written; the table above says what a
reader checks, which is what the acceptance test needs.

The working boundary between the closure methods, as the pilots practise
it and pending the methods' definitions: `arithmetic` settles facts about
closed numerals, such as 2 ≥ 0, 1 = 1(1 + 1)/2 or a^(0 + 1) = a;
`algebra` applies ring and field identities in the variables and in named
subterms treated as opaque, so it will turn (1 − a^(k + 1))/(1 − a) +
a^(k + 1) into (1 − a^(k + 1)·a)/(1 − a) but will not turn a^(k + 1)·a into
a^(k + 2); and anything about what a named subterm means, such as an
exponent law, a recursive definition or a function value, is a cited
theorem or definition in a step of its own.

## Not settled

- Settled, and no longer on this list: the hypotheses of `algebra` and
  `inequalities`. "p is a real number" is said once, where p is introduced,
  and a requires line where p is not a letter, a numeral or built from them
  (above, a membership is said once).
- Settled, and no longer on this list: whether "line 2.1" names one formula or
  each of its sentences. It supplies each of them, as the citation conventions
  above now say.
- Whether a proof consisting of a single block may omit the step that
  repeats the theorem's `then` line as its claim.
- Whether the statements of cited items, which `READERS.md` requires at the
  point of use, are satisfied by the pointer and the database table alone
  when reading on paper.
