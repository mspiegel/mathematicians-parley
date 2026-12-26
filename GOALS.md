# Goals

A proof system that keeps Metamath's kernel and archive format, and adds a
readable layer on top, so that the same proof text can be followed by a reader
with a high-school mathematics background or a graduate degree. The two ideas
being combined are Metamath and Guy Steele's "Growing a Language".

## What we keep from Metamath

- A very small kernel: string substitution with disjoint-variable constraints.
  No computation, no binders, no types beyond typecodes.
- No mathematical axioms in the kernel. The foundation is a library. set.mm,
  iset.mm, nf.mm and hol.mm all run on one kernel.
- Many independent verifier implementations that can be compared against each
  other, because the specification fits on a few pages.
- A standalone archive file that any verifier checks in seconds, independent of
  tool version.

## What we want to improve

Metamath is strong at archiving and verifying proofs and weak as a teaching
tool. The stored proof is a stream of lemma labels with the claims implicit, and
the granularity of a step does not match the granularity a mathematician thinks
in. We want text that a person can follow on paper, without running a tool.

We are not aiming at natural language. An LLM can translate between natural
language and whatever formal representation we choose.

## Which step count matters

Three counts are easy to confuse:

1. steps a human writes or reads
2. steps stored in the database, which are also the steps a verifier checks
3. steps a proof would have if every cited theorem were inlined down to the
   axioms

Only the first is the target. The stored steps can stay as large and unreadable
as they like.

The second and third are not two measurements of one thing. A verifier checks
the stored steps and nothing more. Its inner loop looks up a label's mandatory
hypotheses, pops that many results off a stack, unifies them to find a
substitution, checks the disjointness conditions, and pushes the conclusion
with the substitution applied. It does not care whether the label names an
axiom or a theorem proved earlier in the file, and both cost one unification.
To the kernel a proven theorem is indistinguishable from an axiom; the only
difference is that the theorem was itself checked, once, further up the file.
Soundness is an induction over the file rather than a property of an expanded
proof.

So the third count measures an object nothing constructs. It is worth knowing
only because it says what the readable layer must not do: a method's expansion
has to emit citations of library theorems, exactly as a stored proof does. An
expansion that inlined its way to the axioms would be unusable, and the figures
below are how unusable.

Measurements on the current set.mm (September 2026, 47,812 theorems analysed):

| | median theorem | 90th percentile | 99th percentile |
|---|---|---|---|
| stored steps | 90 | 494 | 1,657 |
| essential stored steps (result typecode `\|-`) | 15 | 97 | 370 |
| syntax stored steps (build the parse tree) | 74 | 397 | 1,304 |

About 80% of stored steps are syntax steps. The median theorem has fifteen
logical steps, so step count in the stored form is not the readability problem.

The third count, for three small theorems. Every cited theorem is inlined down
to the axioms, with repeated subproofs shared so that the figure is a count of
distinct subproofs rather than of tree nodes. No verifier does this:

| theorem | stored | essential stored | distinct subproofs after expansion |
|---|---|---|---|
| id | 12 | 3 | 11 |
| pm2.21 | 7 | 2 | 35 |
| 1p1e2 (1 + 1 = 2) | 7 | 2 | 7,148,462 |

Without sharing, as a tree, 2p2e4 expands to roughly 10^33 nodes.

Of about 1.37 million essential lemma applications in set.mm, 213 labels out of
41,504 account for half. The most used are plumbing, none of which belongs in
readable text:

| label family | what it does | share of essential steps |
|---|---|---|
| adantr, adantl, ad2antrr | add an unused hypothesis | ~5% |
| syl, syl2anc, syl3anc, a1i, ax-mp | chain inferences | ~7.5% |
| oveq1d, oveq2d, oveq12d, fveq2d, fveq2, oveq1, oveq2 | rewrite inside a term | ~4.5% |
| eqid, eqtrd | reflexivity and transitivity of = | ~3.5% |
| mpbid, mpbird, sylib, sylibr | rewrite with a biconditional | ~1.7% |

The mathematical content lives in the long tail. That is what a reader should see.

## Design decisions taken so far

1. **Growth lives above the kernel.** Every construct in the readable layer has
   a specified expansion into plain kernel steps. From the kernel's point of
   view, growth is invisible. This is Steele's test: a user-added feature is
   indistinguishable from a built-in one.

2. **Declarative, not procedural.** Every step states the claim being made, in
   formula form, and names its justification. A reader can follow it without
   executing anything. Isar and Mizar are the mature examples.

3. **Hierarchical, with drill-down.** A step's justification is either a leaf
   citing lemmas or a subproof at the next level down, in the same notation.
   There is one language, Reader A's (school background), and one text,
   written at full expansion with every step justified. Reader B (graduate
   degree) reads the same text and may collapse steps in the viewer;
   collapsing is presentation only and never a property of the text. There
   is no "obvious" step anywhere in the system. The kernel sees the bottom.
   This follows Lamport's structured proofs. See `READERS.md`.

4. **Justification methods are the growable vocabulary.** "By algebra", "by
   definition of ⊆", "by induction on n", "by the previous two lines" are named
   methods defined in the database, each with a specified expansion. Adding a
   method is a library act, not a kernel change. Syntax steps are inferred and
   never appear in the text.

5. **The expansion language is total.** Expansion must terminate so that
   verification with recomputation is guaranteed to terminate. A structurally
   recursive language over parse trees, or a rewriting language whose rules are
   themselves theorems, is preferred over a Turing-complete tactic language.

6. **Elaborators are comparable, like verifiers.** Several independent
   elaborator implementations should produce verifiable, ideally byte-identical,
   expansions for the same text.

7. **Calculation blocks are a first-class form.** Equational and inequality
   chains with one justification per line cover most school and undergraduate
   mathematics, and elaborate cleanly to transitivity lemmas.

8. **Readable statements, not only readable proofs.** Hypotheses are written as
   "Let x be a set", "Assume A ⊆ B", mapping onto floating and essential
   hypotheses.

9. **Both directions, but one source per theorem.** Down: author readable text,
   elaborate to kernel steps. Up: render an existing kernel proof as a
   mechanical readable view, then a human or LLM adds the hierarchy, groupings
   and the "why". Round-tripping is not a requirement. Once a theorem has been
   enriched, the readable text is canonical and the kernel proof is derived from
   it. Unenriched theorems remain views of their .mm proof, and both states
   coexist in one database.

10. **Added context must be checkable.** Whatever a human or LLM adds must
    elaborate back to kernel steps proving the original statement. A wrong
    proposal fails to elaborate rather than entering the archive. The original
    .mm proof is the fallback.

11. **Build the up direction first.** It needs a renderer and no methods, gives
    value on all existing theorems immediately, and shows empirically which
    vocabulary to grow. The down direction then implements that vocabulary.

12. **Definitions become a checked concept.** A definitional axiom should be
    syntactically checked to introduce one new symbol and be eliminable, so
    that "by definition of" is safe and the kernel's "no axioms" property is not
    on the honour system.

13. **The first checker is disposable, and its product is evidence.** It exists
    to say what is wrong with the corpus, which steps rest on the unchecked
    closure methods, and where `SYNTAX.md` is underspecified. Those answers
    outlive the program. It is written in Python for the shortest path from the
    written grammar to something running, and it is expected to be thrown away.
    The language of the implementation that lasts is deliberately not decided
    here. Decision 6 wants several elaborators compared against a
    specification, so the one that ships is one others read and reimplement,
    and it is written against a grammar document that does not yet exist. That
    choice waits until it does, with one constraint already fixed: the
    implementation works in Unicode scalar values and UTF-16 is not used, for
    the reason given in `DATABASE.md`.

    The Python program has been thrown away. `parley` is one Rust executable,
    in `src/`, whose output matched the Python's byte for byte before the
    Python was deleted.

14. **A tool says correct, or a defect, or a style difference, and nothing
    else.** The checker and the elaborator report something wrong and stop, or
    they report nothing. A style difference is a judgement about two correct
    ways of writing the same thing; it is written down in `LINTER.md` before
    any tool reports it, and it never fails the gate, which is the division
    that file already draws.

    There is no fourth thing. A count printed on a green run is a warning, and
    a warning is a measurement that has escaped into the tools: it is read
    once, then never again, and the run stays green whatever it says. A
    measurement belongs in a document, where it carries the date it was taken
    and the argument it was taken for, and where a reader can check it. What a
    tool may not do is carry a number nobody has to act on.

    The cost is that a thing known to be wrong and not yet fixable cannot be
    half-reported. It is a defect and the gate is red, or it is written up and
    the tools are silent about it. The second is usually the honest answer
    while the fix is out of reach, and `METAMATH.md` is where those live.

Decision 1 puts all growth above the kernel, so the elaborator is where the
system grows. The decisions above say what the elaborator must produce. The
three below say how it may grow.

15. **A rule is stated as mathematics before it is code.** A rule about what
    a step may conclude, and from what, is written in `METHODS.md`,
    `SYNTAX.md` or `ELABORATION.md` in terms of the shape of the claim and
    the lines, and never in terms of a particular proof or a particular
    backend. "`1 − a ≠ 0` and `a ≠ 1` deny the same number, so `algebra`
    takes either from the other" is a rule; "for this step, apply `subeq0`"
    is not. Decision 6 depends on this: the mathematics a second elaborator
    follows is in the documents. How a backend represents that mathematics in
    its library is not such a rule. `METAMATH.md` and `LEAN.md` each give an
    overview of their backend and what is not plain from its source, and the
    source says the rest.

16. **A rule comes with the proof that needed it.** A rule is added because
    a proof in the corpus reached a place the elaborator could not go, and
    that proof is its test. Adding it changes no existing elaborated file,
    unless each change is shown and explained. A rule no proof needs is not
    added, however general it looks.

17. **What the elaborator cannot build is a defect or written up, never
    assumed quietly.** A step taken as stated, rather than built, enters the
    archive as an axiom and weakens what the archive proves. Under decision
    14 it is one of two things. Either it is a defect and the gate is red, or
    `METAMATH.md` records it, with the step, the reason it is not built,
    and what would build it. A list in an elaborated file's header does not
    count as recording it.

The last two decisions are about how the tools read the page.

18. **One reader from page to formula.** Every formula a tool takes from
    text reaches a tree through one front end: a step's claim, a requires
    line, a hypothesis, a define's value, a chain's term, a record's
    statement. The skeleton reader of `GRAMMAR.md` cuts a line into its
    parts, one splitter cuts a formula part into sentences, and one parser
    reads each sentence. Nothing after that reads formula text again: a check
    that wants to know what a claim says asks the tree, and text a tool makes
    for itself is a tree it builds, not a string it parses. A reading that
    fails is a defect, reported once. Decision 6 depends on this: two tools
    that read the page two ways disagree about what it says before they
    disagree about anything else, and a sentence one reader drops is a check
    that silently never ran.

19. **One reading of the page, and a gap is the build's.** The checker
    decides what the page says and whether it is right, once, and hands
    what it decided to the build: the shape of the proof and the place of
    each step and define, the sort of each name, the reading of each
    citation, what each block owes, and the verdict on each closure step.
    The build proves what the checker accepted, and decides nothing about
    the page of its own. So there are two ways a theorem fails to build. A
    page the checker refuses has a defect, and the build refuses it in the
    checker's words. A page the checker accepts and the build cannot prove
    is a gap in the build, said as one ("the build cannot yet prove this,
    which the checker accepts") and the build's to close; the page is not
    changed to suit it. Decision 6 depends on this as it does on decision
    18: the checker and the build read one page one way. Decision 17 still
    holds of a gap: the gate is red, or `METAMATH.md` records it.

20. **One strategy for both backends, from everything the pipeline knows.**
    The Metamath and Lean backends read the page the same way and build
    the same way wherever their targets allow it. A term is written in one
    form in each. A property of a term (that it is an integer, a natural
    number, at least 0, finite) comes from a line of the page or from what
    the checker or another analysis has established. A backend never infers
    it for itself. Where the targets differ, a backend may need a fact the
    other does not: Metamath's elaborator proves 2^(p − 1) ∈ ℕ₀ inline from
    the requires line p − 1 ∈ ℕ₀, while the Lean writer needs that fact
    handed to it to put the term where Lean asks for a natural number. The
    pipeline supplies such a fact once, in the checker's record, as it does
    the sums the page says are numbers (`said_sums`), rather than the backend
    re-deriving it. A backend departs from the other's strategy only where
    its own target forces it, and its document says why. This is decision 19
    carried to both backends: the build decides nothing about the page of
    its own, and neither backend does either.

## First version

Three pieces, with the LLM outside all of them:

- a renderer for the mechanical readable view of an existing .mm proof
- an elaborator for a small initial vocabulary of justification methods
- a checker that a restructured proof still proves the original statement

## Comparison with Lean 4

Metamath is the first backend because it decides nothing for us: every step
the build writes is a step the kernel checks, and nothing between the page and
the kernel searches or chooses. That is a reason to start with it, not a
reason to have only it. A second backend is wanted for the reason decision 6
gives: two backends that prove the same page against two libraries check each
other. A Lean backend over Mathlib would take the page from the same checker,
and prove each step with Mathlib's lemmas and Lean's tactics. The two share
the reading of the page, so a misreading passes both; what they check
independently is that each library proves what the records say, and that each
proof holds in both.

How the two differ:

| | Lean 4 | this project |
|---|---|---|
| kernel | dependent type theory with reduction, thousands of lines | Metamath, hundreds of lines, no computation |
| foundation | baked into the kernel | a library |
| independent checkers | a few, against a large spec | dozens, against a short spec |
| elaboration | Turing-complete, heuristic, defined by its implementation | specified, total, reimplementable |
| archive | source plus version-bound binary; hours to recheck | standalone .mm; seconds to recheck |

Must be rebuilt: definitional unfolding (free in Lean, explicit steps here);
binders (native in Lean, disjointness conditions and substitution lemmas here);
automation (simp, ring, linarith, omega, decide); input notation with
precedence, coercions and implicit arguments; structured proof commands (calc,
have, obtain, cases).

Wanted here and absent in Lean: proofs readable at rest without the info view;
two audiences served by one hierarchical text; a separation between what humans
read and what machines archive; text that teaches by itself rather than through
an interactive loop.

To copy from Lean: its macro and syntax-extension system is the most complete
realisation of Steele's essay in any prover. Take the ergonomics, not the
unspecified semantics.

## Prior work to read

- Metamath Zero and mm1 (Carneiro): separates the checked specification from
  the tactic language; infers syntax steps. Closest existing system.
- Ghilbert (Levien): modules and interfaces over Metamath databases.
- Lamport, "How to Write a 21st Century Proof": hierarchical structured proofs.
- Wenzel, Isar: declarative proof text for Isabelle.
- Mizar: readable-by-design formal mathematics and its journal.
- Lean 4: calc blocks, structured tactics, macro system.
- Dedukti and Lambdapi: a logical framework checking proofs from many systems.
- Naproche: where readable formal text shades into controlled natural language.
  Marks the boundary we stay on the formal side of.
- mmj2 worksheets and the Metamath Proof Explorer pages: the nearest existing
  readable renderings of set.mm proofs.

## Example input artifacts

We want many examples of what the readable input will look like before any
tool can check it. The Metamath library supplies the kernel-level proofs but
not the teachable proofs. Sources, grouped by which layer of the target
artifact they exemplify:

Formal and readable at rest, models for the lower level of the text:

- Mizar Mathematical Library. Declarative language designed to read like
  mathematics; each article is also published in the Journal of Formalized
  Mathematics.
- Isabelle's Archive of Formal Proofs. Isar proofs with explicit claims and
  "by" justifications. Large, mixed quality, the good entries are the target
  style.
- TLAPS examples. Hierarchical Lamport-style proofs numbered by level. The
  best model for drill-down in a real document.
- Naproche's example library. Controlled natural language, over our
  natural-language line, but shows the extreme of readable formal text.

Formal proofs designed for teaching, closest to the high-school audience:

- Macbeth, "The Mechanics of Proof". An undergraduate textbook in Lean with a
  deliberately restricted vocabulary: calculation blocks and a few named
  methods such as "by algebra". The single most relevant artifact known.
- Massot, Verbose Lean. Controlled-vocabulary proof language used to teach
  first-year students, with course material in French and English.
- Waterproof (TU Eindhoven). Coq-based environment for undergraduate analysis
  with sentence-like steps and worked examples.
- Mathematics in Lean and the Natural Number Game, for the interactive teaching
  loop rather than for text readable at rest.

Informal but structured, models for the top level and for the acceptance test:

- ProofWiki. Each step cites a named result. Informal, but structurally close
  to the declarative format.
- Hammack, "Book of Proof" (free to download) and Velleman, "How to Prove It".
- Euclid's Elements, with formalisations by Avigad, Dean and Mumma and by
  Beeson, Narboux and Wiedijk to compare against.
- Olympiad solutions and their Lean formalisations in the compfiles project,
  for rigorous proofs at the high-school level.

Cross-system comparisons, so that set.mm's version and a readable version of
the same theorem can be put side by side:

- Wiedijk, "Formalizing 100 Theorems". An index with links to formalisations in
  Metamath, Mizar, Isabelle, Lean, HOL Light and Coq.
- Wiedijk, "The Seventeen Provers of the World". The irrationality of √2 in
  seventeen systems including Metamath, with commentary.

Plan: take ten theorems from the 100-theorems list that appear in Metamath, in
Mizar or Isabelle, and in Book of Proof or ProofWiki. Collect all three
versions of each. Write the target artifact for each by hand against those
three. This produces the example corpus and the acceptance test of open
question 2 at the same time. Licences vary across these sources; check them
before copying text into the repository rather than linking.

The ten are chosen by coverage, not fame. The list is a menu, and each of
the ten should stress one thing the readable layer has to handle:

- an equational calculation chain
- an induction
- a proof by cases
- a proof by contradiction
- an existence proof with a construction
- a definition that has to be unfolded, such as divisibility or the subset
  relation
- quantifier alternation, as in a limit or the intermediate value theorem
- a set-theoretic argument, such as Cantor's theorem
- a counting argument, such as the pigeonhole principle
- one geometry theorem, because set.mm's encoding of geometry is far from
  how a school reader thinks about it

Before a candidate is chosen, its set.mm proof is checked for what the up
direction will have to hide: deduction form, class variables, set-existence
hypotheses, disjointness conditions, and its essential step count. The
Metamath 100 page lists which of the hundred set.mm proves and under which
labels. The chosen ten, with the measurements and the alternatives
considered, are in `SELECTION.md`.

All ten are written. The proof skeletons are in `proofs/`, the definitions,
theorems, notation and methods they cite are in `corpus/db/`, and `DATABASE.md`
describes both formats and records what merging the ten pilots' item tables
decided. `docs/pilot/` keeps the design commentary for each, which is the record
of why each syntax decision was taken.

## Open questions

Settled: the target is the human-facing text; both directions are wanted; a
human or LLM supplies the context that rendering cannot.

Assumed: the bottom layer is compatible with plain Metamath or Metamath Zero,
so the library is reused from what those already have, meaning set.mm or its
Metamath Zero translation. Starting a fresh database is not planned. The cost
of this assumption is that set.mm's class/set distinction, `∈ V` hypotheses,
disjointness conditions and deduction-form conventions all have to be hidden
from the high-school reader by the readable layer. That is a requirement on the
layer, not an open question.

Not yet settled, in priority order. The ordering rule: a question comes
earlier if other questions cannot be answered without it, or if changing the
answer later would invalidate work already done.

1. **Kernel.** Plain Metamath, or Metamath Zero? This is the first decision
   because it fixes the archive format, the form of the reused library, where
   syntax elision lives, and which existing verifiers apply. Metamath Zero
   already infers syntax steps and has a translation of set.mm, which is a
   point in its favour; plain Metamath has more independent verifiers and no
   parser in the kernel, which is a point in its favour.

2. **What "readable" means operationally.** The two readers and their
   acceptance tests are defined in `READERS.md`. What remains is to write
   target proofs by hand, at both levels, for two or three theorems before any
   tool is built. A candidate set is 2 + 2 = 4, the irrationality of √2, and
   one theorem with an induction. This does not depend on question 1 and can be
   done in parallel with it. Every later question is judged against these
   samples. The section "Example input artifacts" lists where to find models
   to write them against.

3. **Reading only, or also authoring, for the high-school audience.** Reading
   needs a renderer. Writing needs error messages and an interactive loop, a
   much larger system. The answer fixes the scope of the first version.

4. **The expansion language.** Its concrete design, and whether byte-identical
   output across elaborators is required or only verifiability. Can wait until
   the up direction has shown which methods are needed, but must be settled
   before any enriched proof is written, since every enriched proof depends on
   it.

   The second half has an answer. `parley build metamath` elaborates
   `thm:proofs/wiedijk/sqrt2-irrational/odd-square` from the readable text, and its proof verifies and is not
   the one written by hand: 2,067 proof tokens against 1,617, differing in
   which facts it keeps rather than only in length. So two elaborators
   following these requirements agree on what verifies and not on what they
   write, and byte-identity would have to be bought by specifying far more
   than the requirements in `METAMATH.md` specify. Verifiability is what
   the language should require.

   The first half is still open. Writing the program found what the databases
   were missing — which theorem unfolds a definition, and which constructor a
   notation targets in a form a program can read — and both are now fields,
   `metamath-proof` for a definition and `metamath-builds` for a notation,
   checked by the gate.

5. **Notation at the input side.** Unicode or ASCII; how notation and precedence
   are declared; how a definition unfolds on demand. Needed in draft form for
   the target proofs in question 2, and finalised with question 4.

6. **Strength of the initial methods.** How much "by algebra" must do, and how
   large its expansions may be before verification time matters. The first half
   is answered. `METHODS.md` specifies the four closure methods from what the
   corpus asks of them: `inequalities` is linear arithmetic
   over an ordered field and carries the most; `algebra` is equality of
   rational expressions over a field; `arithmetic` is closed numeral facts and
   is where the dull-fact recursion stops; and `join` infers nothing at all,
   having shed its three real inferences to cited theorems. None of it needed
   the renderer.

   The second half now has a measurement. Six `algebra` steps are written out
   in `corpus/elaboration/` and verify, including step 3 of
   `thm:proofs/wiedijk/bezout/least-combination-divides`, which is the only step in the corpus whose
   coefficients are not constants and so the one that would have forced a
   search. It did not: all six follow one order, and `METAMATH.md` measures
   them at 229 to 1,564 bytes of compressed proof. Verification time is not the
   constraint at that size; set.mm's own 47,829 proofs verify in under eight
   seconds. What an expansion costs is set by how many atoms it must place in
   ℂ, not by how hard the identity is.

7. **Stability under library change.** A method's expansion refers to library
   lemmas. What happens when a lemma is renamed, generalised or removed. Must be
   settled before the enriched corpus grows, not before the first demonstration.

8. **Storage of levels.** Whether the enriched text stores every level of the
   hierarchy or lower levels are regenerated from the elaboration. An
   implementation choice that follows from questions 4 and 7.

9. **The LLM's exact role.** Which tasks it performs, how its output is
   checked, and whether the readable corpus is intended as training data. The
   architecture already keeps it outside the checked path, so the details can
   be decided last.
