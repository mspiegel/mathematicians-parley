# The two readers

Every readable proof in this project is written once, in one language, at
full expansion. Every step states a claim and names its justification. There
is no such thing as an obvious step, and no step is ever written without a
justification. What one reader finds obvious and another does not is never a
criterion anywhere in the system.

The language is Reader A's. Reader B reads the same text. The difference
between the two readers is only in how they use the viewer.

Nothing is assumed known. Every symbol, term, method and theorem used in a
step points explicitly to where it was defined or proved elsewhere in the
database, never by a chain of citations that leads back to the step's own
theorem. This holds for √, ∈, "even" and "prime" exactly as it holds for
limits or the axiom of choice. The pointer is always present; the reader
decides whether to follow it. A reader who does not know a term follows the
pointer and reads the definition, which is itself written in the same
language. This is what lets the acceptance test be about the text and not
about the reader's background.

## Reader A: school background

**Who.** Has completed high-school mathematics: algebra, functions, basic
geometry, perhaps an introduction to calculus. Has seen a handful of proofs,
such as the irrationality of √2 or the infinitude of primes, and possibly
induction. Has never studied logic or set theory as subjects.

**Brings nothing that is not in the database.** Reader A's school background
determines the language the text is written in, not a body of facts the text
may assume. Arithmetic, algebraic identities, the rules for inequalities,
"even", "prime", set membership, the number systems and function application
are all defined or proved in the database, in this language, and every use of
them in a step points to that place. What the school background buys is that
these pointers are ones Reader A will rarely need to follow.

**What one step may do.** Whatever the method it cites does. Every method,
including each quantifier move, each algebraic closure and each unfolding of
a definition, is a database item with a definition and is pointed to like any
other item. This document does not list permitted moves. Whether a method is
acceptable is decided by the acceptance test below, applied to each step that
uses it.

**Every step is written out.** In particular:

- Every case of a case analysis, each with its own conclusion, except a
  check of each element of a set listed in full, which is `inspection`
  (below).
- The induction hypothesis, stated in full, and both the base case and the
  step as separate parts. The statement is written once, in the claim the
  induction proves, "for all k ∈ ℕ₀, …"; the step part's `assume step 3 is
  true for k, the induction hypothesis` points to it, and with the claim's
  own letter the hypothesis is the claim's words as they stand, with nothing
  put in for anything. The statement at k + 1, the step part's goal, is
  written out, since the reader checks the step against it.
- Every unfolding of a definition, marked as such.
- Every use of an earlier result, with the statement of that result shown at
  the point of use, not only its name.
- The assumption in a proof by contradiction, and the contradiction reached.
- Any step that introduces a new object ("let d be the greatest common
  divisor of a and b"), including why the object exists.
- Any use of the axiom of choice or of a non-obvious existence principle.
- The exact witness in an existence proof.
- A variable condition when it matters, written in words such as "x does not
  appear in the expression", never as a Metamath disjointness clause.

**What is seen by inspection is not written case by case.** A textbook says
"by inspection, the edges at A are a, b, c, d and e" where its reader checks
each element of a small set listed in full against what the text has just
said of it. The cases of such a check are not an argument, and writing seven
of them for each of four vertices would bury the one that is. `inspection`
(`METHODS.md`) makes that check, and only that check: the set is one the
lines it cites list in full, each element is settled by what those lines say
of it and by their saying which names are distinct, and nothing is searched
for. A case analysis whose cases need reasons of their own is still written
out, each case with its conclusion. That a remainder on dividing by 3 is 0,
1 or 2, once a line has put it in {0, …, 3 − 1}, is seen the same way: a
small range of numerals is a list, `inspection` gives the line of "or"s it
lists, and `cases` takes them one at a time, each case written.

**That 5 is odd is seen, not argued.** A reader knows 5 is odd and 3 divides
9 at a glance, and a line writing 5 = 2·2 + 1 to unfold "odd" asks them to
check what they never doubted. So `arithmetic` decides such a word of
numerals, and `inspection` decides it of a value it works out, but only for a
word whose record says so (`DATABASE.md`, `decided`): the library is where a
reader learns which words a method takes as seen.

**Dull facts.** Some steps exist only to satisfy a hypothesis of a cited
definition, theorem or method: that a divisor is not zero, that a sine is
a real number, that 2 > 1. These are dull facts. The name describes
how they read, but they are classified by role, never by how obvious they
look: a step is a dull fact exactly when its only use is to discharge a
hypothesis of an item or a method cited by another step, directly or through
another dull fact, which the elaborator can determine mechanically.

Dull facts are written, because nothing is assumed, but they are not written
as standalone lines the reader meets before knowing their purpose. They are
attached to the step they serve, with the word "requires" and the reason they
hold: "By algebra from line 2.2. Requires q ≠ 0, which holds since q > 0 in
line 2.1." The word "requires" tells the reader the fact is there because the
cited item demands it, not because there is a subtlety to find. A step that
bundles a dull fact together with a claim used in the argument is split, so
that each line has one role.

A dull fact has no numbered line of its own, however many steps it serves.
Each step that needs it carries the requires line, word for word, and a dull
fact another one rests on is a requires line written above it on the same
step, which the line below rests on (`SYNTAX.md`: a requires line rests on its
reason and on the requires lines above it). In the intermediate value proof
x₁ ∈ ℝ is never a step: each step that uses it writes `requires x₁ ∈ ℝ`,
citing the lemma that a minimum of two reals is real. The repetition is the
price of each step saying everything it rests on where it is read. One kind of dull fact
stays a numbered step: a fact said of every member whose own reason needs
facts said at the member, as `For all x ∈ [a, b], g(x) ∈ ℝ` in the mean value
proof needs the slope's membership. A requires line has no requires
lines of its own, so such a fact is one line, `membership`, with its requires
lines under it (steps 7 and 9 of the mean value proof, step 5 of the proof
that ℚ is countable).

The viewer may collapse dull facts by default, since it can tell them apart
mechanically. That is a viewer setting and changes nothing in the text.

**Dull facts and mundane theorems are two tests of one idea: what a human
proof leaves unsaid.** The dull-fact test decides where a line is written. It
classifies a step by its role in the proof at hand, mechanically, and a step it
picks out goes in a `requires` line. The mundane mark (`DATABASE.md`, "Record
kinds") decides whether a reader needs to see a line. It marks a library
theorem, once for every proof that cites it, when the theorem is there for the
theorem prover and no textbook would cite it; that is a judgment made when the
theorem is reviewed, not something the elaborator works out. An axiom or a
definition is never marked: it gives something its meaning, and a pedantic
textbook cites it. A numbered step whose justification is a mundane theorem is
a mundane step, and what a proof leaves unsaid is its dull facts and its
mundane steps. The viewer may collapse mundane steps as it collapses dull
facts, since a step citing a mundane theorem writes `mun:` on the line.

The two tests mostly agree, and they differ in two places. A dull fact may rest
on no item at all, or on a definition: a requires line justified by
`arithmetic`, or by a line that already says the fact, is dull by its role
alone, and most requires lines are of this kind; and 26 of the 659 requires
lines in `proofs/` that cite a library item cite a definition, such as that P,
Q and R form a triangle, while the other 633 cite a mundane theorem. A mundane
step may be one the argument uses, which makes it no dull fact, so it stays a
numbered step and is still taken for granted. Of the 4,208 numbered steps in
`proofs/` that cite a library item, 2,465 cite a mundane theorem, 219 a named
theorem, 203 an axiom and 1,321 a definition.

Every unfolding of a definition is marked as such on its line, by `def:`.

**Membership in a number system is said once, where a letter is
introduced.** That p is a real number is a dull fact wherever a cited item or
method demands it, and it is written once: on the line that introduces p,
`let p ∈ ℝ`, the sentence `p ∈ ℤ` that an `obtain` states of each name it
introduces, or the kind of number a naming line says its name is, `let m =
gcd(s, w), a positive integer` (`SYNTAX.md`). A step does not write it again,
and does not cite that line for it. The same holds of thirteen kinds of term,
and of nothing else:

- **a numeral**, or a term of numerals alone that `arithmetic` works out,
  `3 ∈ ℤ`, `10 − 1 ∈ ℕ` or `0! ∈ ℕ`, which the page shows whole;
- **a square root, π, e, a logarithm, a sine or a cosine that
  `real arithmetic` works out**, in ℝ and ℂ: `√2 ∈ ℝ`, `π ∈ ℝ`,
  `ln 2 ∈ ℝ`, `sin(π/6) ∈ ℝ`, which the page shows whole as
  it shows a numeral, and so `1 + √2`, `√8/2` and `π + ln 2` by the rule for
  terms built from these, below;
- **a letter**, in the set its introducing line names and every number system
  containing that one, ℕ ⊆ ℕ₀ ⊆ ℤ ⊆ ℚ ⊆ ℝ ⊆ ℂ; a letter introduced in a
  range of integers, {a, …, b}, is an integer, and the range's end less
  it, b − k for such a letter k, is in ℕ₀, so that x^(m + 1 − k) is said
  once in ℝ where `let x ∈ ℝ` and k runs over {0, …, m + 1}; one introduced in an
  interval, (a, b), [a, b] or (a, b) ∖ {c}, a real number by the interval's
  shape; that a closed interval's ends are real numbers is checked once,
  where the line letting the letter range over it is written: `let x ∈ [0,
  f(1)]` under `let f : ℝ → ℝ` holds, and `let x ∈ [0, 1/n]` of an integer
  n is reported at its line; one introduced in
  a number system or a range with points taken out, as ℝ ∖ {0} or ℕ ∖ {1},
  is in that system, since a member of S ∖ {c} is a member of S. A letter a
  "for all" or "there is" binds is read the same way, and one bound over a
  set that a line the step names puts inside a number system, `x ∈ U`
  where the step cites `U ⊆ ℤ`, is in that system, so that `x ↦ x` over U
  needs no line saying `for all x ∈ U, x ∈ ℝ`;
- **a distance** |PQ| between two points, in ℝ and ℂ, said once where the
  points are introduced: `|AB| ∈ ℝ`, and so `|AB|·|AC|` and
  `|AB|² + |BC|²` by the rule for terms built from these, below;
- **an angle** ∠PQR, in ℝ and ℂ, said once where its three points are said
  to differ, which is wherever an angle may be written (`SYNTAX.md`,
  Formulas): `∠ABC ∈ ℝ`;
- **a sine, a cosine or an exponential of a real number** said once by these
  rules, in ℝ and ℂ: `cos(∠ABC) ∈ ℝ`, `sin(x) ∈ ℝ` where `let x ∈ ℝ`,
  `exp(2·t) ∈ ℝ` where `let t ∈ ℝ`;
- **a factorial** n! of a term said once in ℕ₀ by these rules, in ℕ and
  every system containing it: `k! ∈ ℕ` where `let k ∈ ℕ₀`, `(n + 1)! ∈ ℤ`
  where `let n ∈ ℕ`;
- **a binomial coefficient** C(n, k) of a term said once in ℕ₀ and one said
  once in ℤ, in ℕ₀ and every system containing it: `C(m, k) ∈ ℕ₀` where
  `let m ∈ ℕ₀` and `let k ∈ ℤ`;
- **an absolute value** |x| of a number said once in ℂ, in ℝ and ℂ, and in
  ℕ₀ and every system containing it where x is said once in ℤ:
  `|x − c| ∈ ℝ` where `let x, c ∈ ℝ`, `|a| ∈ ℕ₀` where `let a ∈ ℤ`. The size
  of a set is not one of these, since the set must be finite;
- **a greatest common divisor or least common multiple** of two terms said
  once in ℤ, in ℕ₀ and every system containing it: `gcd(a, b) ∈ ℝ` where
  `let a, b ∈ ℤ`;
- **a remainder** x mod n of x said once in ℤ and n in ℕ, in ℕ₀ and every
  system containing it: `x mod n ∈ ℕ₀` where `let x ∈ ℤ` and `let n ∈ ℕ`;
- **a term built from those** by +, −, ·, a power whose exponent is a term
  said once in ℕ₀ by these rules, `2^(j + 1)` and `5^(2m)` where
  `let j, m ∈ ℕ₀`, and /, in the smallest number
  system closed under what builds it: a·x + b·y is an integer when a, b, x
  and y are, and so is 2^j when j ∈ ℕ₀, a product of j copies of 2;
- **a sum whose term is a number at every index**, in ℝ or ℂ: the index is
  in the system its range starts in, and a function's value is one at a
  point of its domain by the function's type, `Σ(k = 1 to n) a(k)²` where
  `let a : {1, …, n} → ℝ`. A term that divides by anything the page does
  not say once is not zero (`SYNTAX.md`), or takes a value at a
  point the type does not cover, as `Σ(k = 0 to n) a(k)` does, is not said
  once this way.

Every context asks this one rule: a method's atoms, a cited item's
hypotheses, a notation's places, a divisor's `≠ 0`, an interval's ends and a
sum's term. Each takes what the page says once, then a line the step names,
then what the closure table builds from those (a remainder, a power to an
exponent in ℕ₀, a function's value by a cited type, a term by cases), then a
cited equation putting the term beside one that is. Where no line can
speak, at a sum's index, a define's parameter, or the ends of an interval a
`let` writes, the same rule is asked over no lines, with the function types
in scope.

This is the move a sort makes (below): the line that says it is in view in
the scope it opens, and the reader is no more asked to supply something the
page does not say than they are asked where X came from when `X ∖ {a}` is a
set. The test that applies to every other dull fact is whether a cited item
demands it, and it still applies; what changes is where the page says it.
Writing it at each use cost 990 of the corpus's 1,195 requires lines, eleven
on one step, and those lines buried the ones that can fail.

What a partial operation demands is still written: a divisor's `≠ 0`, a
radicand's `≥ 0`, a logarithm's `> 0`, each of which can fail, unless the
page says it once (`SYNTAX.md`): a term of numerals alone in plain
arithmetic whose value is not zero, as 2 and 1 − 3 are, but not √5 or
ln 2, whose condition is a line, or a positive integer, a term
the rule puts in ℕ, such as k, k + 1 or 2^n with k ∈ ℕ and n ∈ ℕ₀. So is every membership the kinds above do
not reach: a defined name whose naming line says no kind of number, a
function's value outside a sum, a sum whose term divides or leaves its
function's domain, the size of a set, a power whose exponent is not said
once in ℕ₀, 2^k with k ∈ ℤ or 2^(p − 1) with p ∈ ℤ, and any other term a library item builds, √x
and ln x among them, whose condition is written as above. These
rest on a lemma or a line a reader may want to see, and a requires line
points to it. Once one is written, what +, −, · and / build from it is not
written again: a line saying N(n) ∈ ℝ says N(n) + 1 is real as well.

What a written membership says beyond the membership is not carried this way.
`let k ∈ ℕ` also says that k ≥ 1 and k ≠ 0 (`SYNTAX.md`, what a membership line
says), and a step that uses either cites the line, as it cites any line it
uses. A divisor's `≠ 0` is the exception: where the divisor is a positive
integer by what the page says once, as k is, it goes without saying.

**A sort is stated once, and is not a dull fact.** `let X be a set`, `let
A be a point` and `let f : A → B` say what kind of thing a name is, the way a
declared type does in a program. That holds for every step in the scope the
line opens, and no step cites it to rely on it: once X is declared a set, a
step using that X is a set says nothing the page has not already said. So a
step does not cite a sort at all — a citation says the step uses what the
line says, and this one uses nothing the reader does not already have — and
the checker reports one that does, as it reports any cited line doing no
work. Nor does a step write that a set built from sets is a set: `X ∖ {a}`
is a set because X is, which is the sort again. `let n ∈ ℤ` is a formula
rather than an introduction, as `SYNTAX.md` tells the two apart by the form
of the line (`be a set`, `be a point` and a function's arrow are never
formulas), and what it says beyond n's membership is cited where it is used;
its membership is carried as a sort's is, by the paragraph above.

**A function's type is cited for its values.** `let a : {1, …, n} → ℝ` says
what a is, and it also says that a(k) is real for each k in {1, …, n}, as
`let k ∈ ℕ` says k is real. A step that needs a(k) ∈ ℝ cites the type with
the line putting k in the domain — `requires a(k) ∈ ℝ: from H2, K4`, or
`from 5.3.1, H2, K4` where a cited item asks it — and no numbered step
restates the value's membership. Both lines are named: the type gives the
codomain, and the other line is what makes a(k) a value of a at all. A step
using only that a is a function cites neither, as before. A value that is
part of the argument, `f(s) ∈ B` substituted into to give `h(s) ∈ B`, is
still a step.

**A set's sort says what it holds, and the page never writes it.** A reader
thinks of a set as holding one sort of thing. A set of numbers is not a set of
points, and a set of sets of numbers is neither. The sorts are numbers, points,
functions, and sets of any one sort, so sorts nest: `𝒫X` is a set of sets of
what X holds. *Number* is one sort, and ℕ ⊆ ℤ ⊆ ℝ is an inclusion rather than
a change of sort, since mathematics does not cast a natural number to an
integer. The one escape is a statement about every set, `let X be a set`,
which is about a set of some sort, one sort throughout. Mathematics does not
say which sets share a sort, and neither does the page: a sort is read off how
the text uses a name. `X ∪ Y` makes X and Y one sort, `a ∉ X` makes a the sort
of what X holds, `let s ∈ S` makes s the sort of what S holds, and what the
text does not link stays independent, so a bijection may relate a set of
numbers to a set of points. Whatever joins two sorts that differ is reported
where it is written, and so is a set that would hold two sorts at once:
`{3, P}`, for a number and a point, has no sort. `∅` has whichever sort its
place gives it. Inside a proof, "for all sets X" ranges over sets of the one
sort the proof is about; a theorem is general in its sorts when it is cited,
and a lemma needed at two sorts is stated as its own theorem.

A name is introduced without claiming a sort by what it is not in, `let a ∉
X`, which makes it the sort of what X holds, or by `let x be an element`,
which says nothing of its sort and leaves it to the text. `let x be a set`
claims more: it makes x a set, and so whatever holds x a set of sets.

**Justification vocabulary.** The initial list of methods a step may cite.
Each is defined in the database with a specified expansion, and each use
points to that definition.

- by arithmetic
- by algebra
- by the rules for inequalities
- by definition of ⟨word⟩
- by joining ⟨earlier line⟩ and ⟨earlier line⟩, which puts together what those
  lines already say and infers nothing. A propositional law that does infer
  something is a cited theorem instead: a move needs a pointer when it is a
  choice among logics, and not when it is the meaning of a connective. Joining
  two facts with "and" is what "and" means. Eliminating a double negation is
  the step intuitionistic logic refuses, so the text says which logic it is in
  by citing it.
- by restating ⟨earlier line⟩, which says again what that line says, or one
  part of it
- by ⟨theorem⟩, with its statement shown
- by cases on ⟨condition⟩
- by induction on ⟨variable⟩
- suppose, for contradiction, that ⟨claim⟩

**Notation.** Standard mathematical notation: + · = < ≤ fractions, exponents,
√, |x|, braces for sets, ∈ for membership, f(x) for application, the names
ℕ ℤ ℚ ℝ, and the logical symbols ∀ ∃ ¬ ∧ ∨ → ↔. Every symbol, these
included, is defined in the database and every use points to its definition.
New notation is defined in the database before its first use, in the same
way. This is the whole notation of the language. How the connectives and
quantifiers are written in the text, as words where words exist, is fixed
in `SYNTAX.md`.

**Hidden entirely.** Metamath labels, class variables, deduction-form
contexts, disjoint-variable conditions, the distinction between wff, class
and set variables, and every syntax step. A set-existence hypothesis is
not hidden but written as "Let A be a set", which is what it says.

Hidden with them is set.mm's own sense of "is a set": not a proper class. In
set.mm everything is a set, a number and a point included, and the kernel
uses that — `elex` has an element of a set be a set, and a name a step
introduces is a set variable and a set by `vex` — where a reader thinks an
element of a set of numbers is a number. On the page an element of a set is
a thing of the set's sort and nothing more is said of it; the kernel's use of
its sethood is apparatus, like a class variable, and is never written. This is
the move the sort paragraph above makes for a set built from sets, made for an
element: the kind again.

## Reader B: graduate degree in mathematics

**Who.** Holds a graduate degree in mathematics. Knows the standard results,
recognises routine arguments at a glance, and does not need them on screen.

**What Reader B gets.** The same text, and a viewer that can collapse any
step or block into its claim alone, hiding the justification and the
sub-steps beneath it. Collapsing is a presentation operation. It changes
nothing in the stored text, it carries no judgment about which steps are
routine, and the reader can reopen any collapsed step at any moment.

**What Reader B does not get.** A different text. No notation beyond
Reader A's. No justification vocabulary beyond Reader A's. No step written
with less justification because a knowledgeable reader would not need it.
Jargon, and steps justified by "clearly" or "so", are not permitted for any
reader, because they draw a line between what is obvious and what is only
obvious to some, and that line is gatekeeping.

## The acceptance test

There is one test, and it does not depend on who is reading. For every step:

1. Every symbol, term, method and theorem the step uses points to a
   definition or statement elsewhere in the database, never by a chain of
   citations that leads back to the step's own theorem.
2. Given those pointed-to items and the earlier lines the step cites, a reader
   with Reader A's background can check with pen and paper, and without
   running any tool, that the step follows.
3. A reader can say what each name the proof introduces stands for, from the
   line that introduces it and the lines above it.

The reader may follow pointers as far as they like. A step that fails the
test is either split into smaller steps or given a method from the
vocabulary that it does satisfy. A step that uses anything without a pointer
fails the test.

The first two are about a step. They are answered by reading that step and
what it points to, in any order, and a proof passes them one step at a time.
The third is about the proof, and is answered only by reading it from the top.
That is why it is the clause a correct and fully pointed proof can still fail:
a definition states only what its name is, so nothing in the first two rules
has anything to check about it, and a construction can arrive with no indication of what it
is for.

A step that fails the third test is repaired by naming, not by splitting. The
devices are the `reads` line under a define, which says what the name means;
the `note` line under a block opener, which says what the block is doing; and
naming both halves of a construction rather than one, so that two halves look
like two halves. `SYNTAX.md` describes all three.

No tool decides this. A checker can insist that a define carries a reading, and
does; it cannot tell whether the reading helps. The test is applied by a reader
in the same way as the first two.

## What every proof shares

- Every step states the claim it makes, in formula form. No step is a bare
  instruction.
- Every step names its justification, from the vocabulary above.
- Hypotheses are written as "Let x be a ..." and "Assume ...".
- The text has a kernel expansion, produced by the elaborator, never by hand.

## What is not decided here

- The concrete syntax of steps, blocks and methods. This document fixes what
  a step must contain, not how it is written down. What has been settled by
  the pilots is in `SYNTAX.md`.
- The exact boundary of "by algebra" and the other closure methods. Each
  method is itself defined in the database and pointed to like any other
  item; the boundary is set by what Reader A can check in one step, and the
  expansion that implements it is a later design question.
- How the viewer decides which steps to collapse by default, if any. That is
  a viewer setting and never a property of the text. Whatever the setting,
  its criterion is mechanical: by the method a step names, such as every
  `algebra` step; by a step's role, such as every requires line; or by
  repetition, such as the second application of a theorem the proof has
  already applied, which a textbook writes as "similarly". It is never a
  judgment about whether a step is obvious.
