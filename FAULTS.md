# Fault ledger

One line of evidence per fault: what found it, where, and what it touches.
The tool faults are numbered in order of severity; library gaps and the
trial's own setup problems are listed apart, since neither is a fault of the
tools.

## Trial 1 (2026-10-13): 25 short set.mm theorems, five Sonnet writers

Five Sonnet 5.5 writers at medium effort each proved five theorems from one
area, in their own worktree, with the release binary built at eea954e. An
Opus pass reproduced and sorted every refusal a writer believed wrong. Faults
1, 3 and 4 were reproduced again at eea954e in a fresh worktree.

- 24 of 25 theorems build and verify; one of them (gcdaddm) only for M ∈ ℕ.
  m1expeven was not finished. Both are library gaps (below).
- Writers' own mistakes: 38. Refusals recorded as wrong: 9, and 2 hangs.
- Tool faults below: 7 distinct, from 6 of those 11 records and one found
  while reproducing. About one refusal in four that writers met was a tool
  fault.
- By area: divisibility and parity 0; gcd, mod and floor 4; inequalities,
  absolute value and square root 2; powers, factorial and binomial 2;
  rationals and sets 1. Fault 7 was met in three areas.

### Tool faults

Status on branch `trial-1-faults` (uncommitted), each with a test proof or
case:

| # | status | test |
|---|---|---|
| 1 | fixed; the build's own kernel check now also reads cited corpus theorems | `tests/elaborator/requires-in-a-block.proof` |
| 2 | fixed: a reading in other words asks none inside it | `tests/elaborator/floor-in-a-bound.proof` |
| 3 | fixed | `tests/elaborator/order-chains.proof` |
| 4 | fixed at all four places | `tests/elaborator/identity-left-out.proof` |
| 5 | fixed | `tests/elaborator/unfolding-a-let.proof` |
| 6 | fixed: both tools read a citation's parts with the same shared pieces (`citing::at_a_member`, `citing::typed_seed`, `sorts::OutsideDefines`), and the build refuses a step the matcher refuses | `tests/planted_elaborate.rs`, "a hypothesis supplied only by a closure of what the step names" |
| 8 | fixed: found while fixing 6. The checker did not fold a definition's "there is f : X → Y" from the line obtaining f, which says f's type; SYNTAX.md allows it | `tests/elaborator/function-witness.proof` |
| 7 | fixed | `tests/planted_check.rs`, `a_hypothesis_not_supplied_is_named_alone` |

1. **A built proof the kernel rejects.** A `requires` line proved by a
   method (`requires |A| ≥ 0: inequalities, from 3`) inside a nested block
   (direction or contradiction) feeding mun:square-less. The proof of the
   requires fact is made in the theorem's outer context and not carried into
   the block. In one shape build refuses ("a step the kernel would refuse":
   mpbird is handed the outer-context proof); in another build reports
   `1 built` and the gate's kernel stage rejects the file with only
   `Wrong essential statement` at the theorem's `$p`, naming no step, so the
   build-time kernel check misses this path. `from 3` without a method
   works. Suspected: `src/elab/provenance.rs` `supplied`,
   `src/elab/matcher.rs` antecedent discharge (`Join::Turned`).
   Found by: trial 1, inequalities writer (proofs/bounded-by-square.proof).
2. **Build does not finish.** An `inequalities` step citing a line with
   |⌊A⌋| and a requires line from mun:abs-real runs at 100% CPU past 90 s;
   the same shape over a plain letter builds in 1 s. Hot frames:
   `read_through`, `settle`, `searched`, `held_reordered` in
   `src/elab/matcher.rs`. Found by: trial 1, gcd/mod/floor writer
   (rddif).
3. **A calculation of two order links is refused.** `a ≤ b ≤ c` (also
   `< ≤`, `≤ <`): check accepts, build says "no transitivity folds wbr into
   wbr". SYNTAX.md and GRAMMAR.md allow =, ≤ and < on every link; FOLDING
   in `src/rules.rs` has only the =/= , =/order and order/= pairs. Found by:
   trial 1, powers writer (expgt1).
4. **An identity element is not dropped when a claim is matched.** `q·N`
   against `q·N + 0`: SYNTAX.md says formulas differing only by an identity
   are one wherever the tools compare two, and check agrees, but build
   refuses at four places: an item's conclusion (`src/elab/matcher.rs`, near
   the "no clause of … reaches" message), an obtain (`src/elab/scopes.rs`),
   an exhibit's witness search (`src/elab/elaborate.rs`), and a cited
   existential for an item's existential hypothesis (`src/elab/matcher.rs`,
   `witnessed`). Found by: trial 1, gcd/mod/floor writer (difmod0).
5. **A `let A ∈ ℚ` letter cannot be unfolded by mun:rational.** Citing H1:
   check says mun:rational "asks for nothing it says". Not citing it: build
   says "no cited line is what elq unfolds". No spelling passes both. The
   checker follows SYNTAX.md (a let's membership is never cited); definition
   unfolding in `src/elab/elaborate.rs` reads only cited lines. Found by:
   trial 1, rationals writer (elpq).
6. **Build supplies a hypothesis check refuses.** mun:abs-real x := ⌊A⌋ − A,
   from a line saying ⌊A⌋ ∈ ℤ: check refuses (closure is `membership`'s
   job, per ELABORATION.md), build accepts. The same disagreement with
   mun:square-less, |A| ∈ ℝ not supplied. The text is wrong, so check is
   right; the elaborator closes a hypothesis the page never states. Cause
   not located. Found by: trial 1, triage of the gcd/mod/floor and
   inequalities writers.
7. **One missing hypothesis gives two wrong messages.** When one hypothesis
   of a cited item is unsupplied, check lists every hypothesis of the item
   as unsupplied, and adds "claims something that X does not conclude" when
   the claim is exactly X's conclusion. Build names the one missing fact.
   `src/check/citations.rs`, `check_hypotheses` and `check_conclusion`.
   Found by: trial 1, three writers independently (fladdz, lenegsq,
   facndiv, bernneq2).

### Library gaps

- gcd over ℤ: no gcd(a, b) ∣ a for integers, no gcd(−a, b) = gcd(a, b), and
  gcd-mod takes a natural divisor. gcdaddm was proved for M ∈ ℕ only.
- Integer exponents: every power item takes an exponent in ℕ₀; nothing for
  a^(−m) or a^(m + n) over ℤ. m1expeven was proved for n ∈ ℕ₀ only.

### Setup problems of the trial

- The worktrees started at 887fa37, two commits behind the binary, so every
  writer's gate failed at the checker stage on 204 problems in files it did
  not touch. Faults 1, 3 and 4 were reproduced at eea954e.
- The writers shared one scratchpad directory, and one wrapper script was
  overwritten by another writer's.

## Trial 2 (2026-10-13): 40 short set.mm theorems at 96c6d03

Five Sonnet writers, eight theorems each, every worktree checked out at
96c6d03 (verified), helper files kept in each worktree. Faults 9, 13 and 16
were reproduced again at 96c6d03.

- 38 of 40 build and verify; 1mod and modfrac were not attempted (library
  gap: no mod on the reals).
- Writers' own mistakes: 57. Tool faults: 10, none a repeat of trial 1's.
  0.25 faults per theorem, against 0.32 in trial 1.
- By area: mod and floor 0; floor, divisibility and parity 3 (9–11);
  inequalities 1 (12); powers 3 (13–15); binomial, factorial, rationals
  and sets 3 (16–18).

### Tool faults

All fixed on branch `trial-1-faults` (53f2358, 5a2f50a), each with a test
proof in `tests/elaborator/` or a planted case. Fault 12 no longer
reproduced once fault 14 was fixed, and a planted case holds the message.

9. **A conjunction cannot be an item's propositional letter.**
   `mun:iff-from-left Q := 0 ≤ x and x < 1` claiming that conjunction is
   refused by both tools: `citing::taken` splits every claim into conjuncts
   before matching, so neither conjunct matches Q. `src/citing/conclude.rs`.
10. **A citation of a later step is reported as one into a closed block.**
    `src/check/structure.rs`; the message should say the line comes later.
11. **Check accepts a definition fold whose subject letter is not the
    proof's.** `mun:odd, from H3` where the proof has N and odd is about n:
    build refuses as SYNTAX.md says ("No pair says what goes without
    saying"); the checker binds n := N by matching. `src/check/citations.rs`
    has no counterpart of `subject_given` (`src/elab/reading.rs`).
12. **inequalities asks an atom's membership in ℂ where it needs ℝ.** The
    message names √B ∈ ℂ; writing that line then gives "rests on 1, 2,
    which it does not name". `src/elab/calculators.rs`, `src/elab/tables.rs`.
13. **An item's hypothesis 1 ≤ n is not read off a cited n ∈ ℕ.** Check
    accepts, build says "cannot settle 1 ≤ n"; 0 ≤ n from ℕ₀ and n ≠ 0 from
    ℕ are read. `src/elab/matcher.rs` (settle), `src/elab/provenance.rs`.
14. **inequalities picks up an uncited line, then refuses the step for
    resting on it.** `a = b` from `b − a = 0` alone, with an uncited
    `a ≤ b` in scope: "step 1 rests on H3, which it does not name".
    `src/elab/calculators.rs`, refused in `src/elab/provenance.rs`.
15. **The checker does not compare a join's claim with what it cites.** A
    wrong join passes check; build refuses. `src/check/structure.rs`.
16. **A definition unfolded from a line of several sentences takes the
    first sentence that fits, not the one the pairs name.** `mun:subset
    X := A, Y := C, from H4` with H4 `A ⊆ B and A ⊆ C`: "cannot settle
    t ∈ C". `unfolds_from` fits from an empty binding, ignoring the seed.
    `src/elab/elaborate.rs`.
17. **algebra refuses two divided equations combined by 1 and −1.**
    A = p/q − r/s from A + B = p/q and B = r/s: each equation is read with
    its denominators multiplied across, so the multipliers become terms.
    `src/elab/calculators.rs` (`decide_field`), `src/elab/field.rs`.
18. **A chain link of numerals differing inside a factorial is refused.**
    `2! = (1 + 1)!` by `arithmetic`: "nothing says 2! ∈ ℂ"; the same link
    with a letter builds. `src/elab/calculators.rs` (`closed_fact`).

19. **The checker drops an identity element without asking that what is
    left be a number.** Found adding mod-value: `A mod 1 = A − ⌊A⌋` by
    mun:mod-value at b := 1 leaves ⌊A⌋ from 1·⌊A⌋, and SYNTAX.md says a
    requires line must say ⌊A⌋ is a number. The build asks for it; the
    checker accepts the step without it and calls the line surplus.
    `src/matching.rs` (`without_identity`, `identity_kept`),
    `src/check/citations.rs` (the surplus check).

### Library gaps

- No mod on the reals (modval, modid): 1mod and modfrac. Added as
  mod-value and mod-below (a2c57b8). The integer records mod-less and
  mod-multiple stay as they are: widened to the reals, they ask b > 0,
  and three corpus steps would each need a line for it
  (`euler.proof:86` citing H1, `reals-uncountable.proof:47` and `:651`
  each `requires 10 > 0: arithmetic`). Two of those are dull facts about a
  numeral, the kind READERS.md keeps off the page, and the gain was only
  two bridges in proved.mm, so the widening was tried and dropped
  (2026-10-13). What it needed of the rules is kept: a line saying k ∈ ℕ
  also says k > 0 (dfdcf96).
- No sign of a quotient (0 ≤ A/B from 0 ≤ A and B > 0), no non-strict
  square order (x ≤ y ↔ x² ≤ y²), no product of nonnegatives (mulge0), no
  x ≤ y giving x < y or x = y. Added as quotient-nonneg, square-le,
  product-nonneg and le-cases (e708026).
- No absolute value on ℂ: open, a question for the notation and
  DATABASE.md, to be taken up when a theorem needs it.
- factorial-nat only for n ∈ ℕ (not 0! ∈ ℕ via ℕ₀); arithmetic does not
  evaluate a factorial such as 2!.

## Trial 3 (2026-10-13): 41 short set.mm theorems in new areas at e708026

Areas not tried before: functions and images, one-to-one maps, sizes of
finite sets, sums and series, primes. Faults 20, 25 and 30 were reproduced
again at e708026. None repeats a fault of trials 1 and 2.

- 35 of 41 build and verify. Not written as stated: f0dom0, f00 and fun
  say F = ∅ or F ∪ G, and the language does not treat a function as a set
  (a limit of the language, not a fault); hashneq0 (no order on the sizes
  of infinite sets); sum0, fsumzcl2 and geoisum1 (library gaps).
- Writers' own mistakes: 88. Tool faults: 19 distinct. 0.46 per theorem,
  against 0.32 and 0.25: new areas, new faults.
- By area: functions 6, one-to-one and sets 4, sizes 2, sums 9, primes 3
  (some shared).

### Tool faults

Status on branch `trial-3-faults`, each with a test proof or case:

| # | status | test |
|---|---|---|
| 20 | fixed: a function no `let` types has the type an item asks of it from a cited line or a requires line, and the checker refuses a citation naming neither | `tests/elaborator/a-type-a-line-states.proof`; planted check |
| 21 | fixed: the subject is read as written, before the define is written out | `tests/elaborator/a-define-cited-as-a-step.proof` |
| 22 | fixed: the "there is" is the line's sentence that binds as many names | `tests/elaborator/an-obtain-from-two-sentences.proof` |
| 23 | fixed: the checker compares the claim with the substitution (`check_substitutes`) | planted check, two cases |
| 24 | fixed: "nothing says 2^n is not zero"; the untyped function is refused by the checker first, in the page's words (20) | `tests/elaborator/a-power-said-not-zero.proof`; planted elaborate |
| 25 | fixed: a `thm:` statement A ↔ B gives B from A and A from B, and "if A then B" gives B | `tests/elaborator/an-iff-of-this-corpus.proof` |
| 26 | fixed: a typing the step cites fixes the sets over the function's let | `tests/elaborator/a-cited-codomain.proof` |
| 27 | fixed: one message, at the case, saying it has no steps and is not the claim | planted check |
| 28 | fixed: exhibit takes each part of every line it cites | `tests/elaborator/an-exhibit-from-an-and.proof` |
| 29 | fixed in both tools, as SYNTAX.md says; `tests/notations/sets.proof` in-a-union lost its `3 = 3` line, which is now surplus | `tests/elaborator/an-equation-the-pairs-make-true.proof` |
| 30 | fixed: a Problem, not a panic | planted elaborate |
| 31 | fixed: a requires line's `in H2` names H2, and a "for all" line read at a let letter takes its membership as said once | `tests/elaborator/a-requires-line-read-at-a-member.proof` |
| 32 | fixed: the claim's "for all" gives the member's sort, and a requires line said of every member is read at the member | `tests/elaborator/an-item-at-a-member.proof` |
| 33 | fixed for substitute and for calculation links, in both tools (`citing::substitution_unsaid`, `citing::link_unsaid`) | `tests/elaborator/an-identity-a-substitution-makes.proof`, `an-identity-a-link-drops.proof`; planted both |
| 34 | fixed by 33: the missing membership is said first | as 33 |
| 35 | fixed: the build holds a requires line's record to the checker's reading, as a step's (`requires_taken`); the range form is refused by both | `tests/elaborator/a-range-member-is-cited.proof`; planted both |
| 36 | fixed: both tools refuse a link citing two lines, in one message | planted check |
| 37 | fixed: a requires line's membership brings what it implies, proved last | `tests/elaborator/an-identity-on-a-required-number.proof` |
| 38 | fixed: a hypothesis not supplied is said at what the claim fixes, `2 = P or Q` | planted check |

20. **A function type a line states cannot fill an item's `let f : D →
    E`.** With `assume F : A → B (H5)`, citing H5 the checker says the item
    asks nothing of it, not citing it the build cannot settle it, and a
    requires line for it is called surplus. No spelling passes both.
    Also for a `thm:` lemma whose let is a function type.
    `src/check/citations.rs`, `src/elab/matcher.rs`.
21. **The checker refuses `h is a function on A` by D1 for a define `h(x)
    = …, for x ∈ A`;** the build accepts it. `src/check/formulas.rs`.
22. **An obtain from a line of two sentences takes their conjunction** as
    the "there is"; check accepts. `src/elab/scopes.rs`.
23. **The checker does not compare a substitute step's claim with the
    substitution made:** `B ⊆ A` by `substitute B = ∅ (H3) into H4` passes
    check. The build refuses ("the substitution misses the claim").
24. **Messages in set.mm's spelling or letters:** "cannot settle B : A -->
    _V" (B is the target lemma's own letter) and "nothing says c2 cA cexp
    co is not zero". `src/elab/matcher.rs`, `src/elab/normal.rs`.
25. **A `thm:` citation of a corpus theorem concluding A ↔ B does not give
    B from A** (the ↔ convention): check accepts, build says it does not
    conclude the claim. The same step citing the library record builds.
    `src/elab/elaborate.rs` (`concluded`, `cite_corpus`).
26. **Unfolding mun:one-to-one takes the codomain from the function's let
    line, not the cited line:** F : A → {B} let, F : A → C cited, refused
    by both; the message names neither. `src/citing/parts.rs`
    (`typed_seed`).
27. **A last case with no steps and no "which is the claim" gives three
    messages at the wrong places.** `src/corpus/proof.rs`.
28. **exhibit does not take the parts of a line written `A and B`** as one
    sentence; written `A. B.` it builds. `src/elab/elaborate.rs`.
29. **An item hypothesis that becomes |A| = |A| under the pairs still
    needs a line** (low). `src/check/citations.rs`.
30. **The build panics on a step citing an item not imported**
    (`item_cited` in `src/elab/reading.rs`), on a file the checker refused.
31. **A requires line `instantiate m := n in H2` is refused for not naming
    H2;** and one `from H2` (H2 a "for all") is asked to cite n's let
    line. Check accepts both. `src/elab/provenance.rs`.
32. **The checker refuses "For all m ∈ ℕ, …" proved by an item at the
    member m** ("only the citation says m is a number"); build accepts.
    `src/check/formulas.rs`.
33. **An identity element dropped by `substitute` leaves a term no line
    says is a number, and both tools and the gate accept it** (b(0)·1^k =
    b(0); C(N, k) likewise): fault 19 reaches item citations, not
    substitute. `src/elab/elaborate.rs`, `src/check/`.
34. **"the substitution misses the claim" and "H3 does not say …" where
    the only defect is a missing membership.** `src/elab/elaborate.rs`.
35. **k ∈ ℤ read from `let k ∈ {0, …, N}`:** check refuses the citation,
    build accepts. `src/check/citations.rs`, `src/elab/matcher.rs`.
36. **A calculation link citing two lines passes check;** the build gives
    a parse error mixing the labels into the term. `src/check/structure.rs`.
37. **A dropped 1· takes x's membership from the line a requires line
    cites, and the step is then refused for resting on that line.**
    `src/elab/provenance.rs`, `src/elab/matcher.rs`.
38. **The checker names an unsupplied hypothesis in the item's letters**
    ("asks for P or Q"), where the proof has its own P.
    `src/check/citations.rs`.

### Library gaps

- Image and value items only for a typed function `f : X → W`, none for
  `f is a function on A`.
- No fact that a nonempty set has an element (n0); no A ∪ (B ∖ A) = A ∪ B
  (undif2); no union of two finite sets is finite (unfi); no order of
  sizes for infinite sets.
- No sum over the empty set, nor integer closure of a finite sum; no empty
  range sum; no 1^m = 1; no m ≤ 2^m; no complex series or limits.
- No elimination of the left disjunct, nor commutation of "or".
- Superscript ³ is not a notation.

## Trial 4 (2026-10-14): 41 short set.mm theorems in new areas at 2860517

Five Sonnet writers at medium effort, every worktree checked out at 2860517
(verified), release binary rebuilt there. Areas not tried before: groups
(two writers), propositional logic, trigonometry and polynomials, limits
and continuity. Faults 39, 40 and 41 were reproduced again at 2860517.
None repeats a fault of trials 1 to 3.

- 32 of 41 gate green, all of groups and of limits and continuity, and
  eight of nine in logic. facth builds; the gate was not run without the
  unbuilt sin2t beside it. impexp checks and does not build (fault 39).
  sin2t and six more trigonometry theorems are library gaps (below).
- Writers' own mistakes: 36. Tool faults: 7, three of them messages. 0.17
  per theorem, against 0.32, 0.25 and 0.46.
- By area: groups 2 (42, 43); logic 1 (39); trigonometry 0, being
  blocked by the library; limits and continuity 4 (40, 41, 44, 45).
- No proof cites the theorem it proves; every proof was audited honest.

### Tool faults

Status on branch `trial-4-faults`, each with a test proof or case. The
writer's impexp proof now builds.

| # | status | test |
|---|---|---|
| 39 | fixed: a lemma in deduction form is never fitted whole to the claim; its context is the scope | `tests/elaborator/an-if-an-item-concludes.proof` |
| 40 | fixed: a value spelling the bound letter is put in once the line is read over a letter nothing holds | `tests/elaborator/an-instance-spelling-the-bound-letter.proof` |
| 41 | fixed: sides alike but for spelling combine nothing, and their difference is zero | `tests/elaborator/sides-alike-but-for-spelling.proof` |
| 42 | fixed: both tools read a justification only in a form of the grammar (`corpus::proof::unproduced`) and refuse one in none in the same words | planted check; planted elaborate |
| 43 | fixed: each step keeps its own blocks, and a citation reads the step of that number written nearest above | planted check, `a_number_written_twice_is_reported_alone` |
| 44 | fixed: "nothing says 2 · d ≠ 0, which this step needs for ε / (2 · d)" | `tests/elaborator/a-quotient-divisor-said-not-zero.proof`; planted elaborate |
| 45 | fixed: the message says a line number after `in`/`into` carries "line", and a label never does | planted check |

39. **A cited item cannot conclude a claim that is itself an "if":**
    `If b = 0 then c = 0.` by `mun:modus-ponens, from H4, H5`, with H4
    `if a = 0 then (if b = 0 then c = 0)`. Check accepts, build says "no
    clause of mun:modus-ponens reaches what step 1 claims: cannot settle
    ps"; mun:iff-from-left likewise. Suspected: `apply_lemma` in
    `src/elab/matcher.rs` fits the deduction form's whole statement to the
    claim before taking off the scope antecedent. Found by: logic writer
    (impexp).
40. **`instantiate ε := ε/2 in line 1.2` inside the block that lets ε,
    where 1.2 binds ε, builds a step the kernel refuses** ("rspcv keeps A
    and x apart and is given j in both", in set.mm's letters). The same
    line read outside the block builds. `instantiate` in
    `src/elab/elaborate.rs` does not rename the bound letter apart before
    rspcv. Found by: limits writer (climuni).
41. **inequalities refuses a claim whose sides differ only in spelling:**
    `not (A < B + (A − B))` says "follows from what it cites, and
    inequalities cannot write its proof: nothing is combined"; check
    accepts. The combination writer in `src/elab/calculators.rs` handles
    an empty combination only where the sides are alike as written.
    Found by: limits writer (climuni).
42. **The build reads `substitute … into 1` as putting the equation into
    line 1 and then says "step 2 rests on 1, which it does not name";**
    check rightly says the justification matches no production (`into
    line 1`). `substituted_into` in `src/corpus/proof.rs` and the `INTO`
    reading of named lines read one slot two ways. Found by: groups
    writer (grpinvid1).
43. **A step number used twice gives two wrong messages beside the right
    one:** "step 1.5 cites D1, which is not in scope here" and a link of
    step 1.10 said not to state what the first 1.5 does state, besides
    "step 1.5 is numbered twice". `labels_in_scope` in
    `src/check/structure.rs` keys steps by number, so the later one
    replaces the earlier. Found by: groups writer (grplcan).
44. **A missing `2·d ≠ 0` for a quotient atom is reported as "nothing says
    ε / (2 · d) ∈ ℝ, which this step needs"**, though a line says it, and
    citing that line is then called unused. The divide path has the right
    message. `src/elab/tables.rs`. Found by: limits writer (divcnv).
45. **`in line H2` (the word "line" before a label) gives only
    "justification matches no production in GRAMMAR.md"** (low): SYNTAX.md
    says labels never carry the word, and the message does not say so.
    `src/check/structure.rs`. Met twice by the limits writer.

### Library gaps

- No sin(A) ∈ ℂ or cos(A) ∈ ℂ for A ∈ ℂ (sincl, coscl); no sin(−A) =
  −sin(A) or cos(−A) = cos(A); no sin(A)² + cos(A)² = 1. Without them only
  the factor theorem of that area could be written.
- No left identity or left inverse of a group; both were proved as lemmas,
  as the exercise intends.
- No |x| ≥ 0 for real x (absge0); no x/y > 0 from x, y > 0 (divgt0); no
  strict multiplication of an inequality by a positive number (ltmul1);
  no limit or continuity items beyond the definitions.
- No statement letters in a proof: the logic laws were stated over atoms
  a = 0, b = 0, c = 0 with a, b, c real (ELABORATION.md, "Library items no
  proof restates"). A limit of the language, not a gap; left as it is.

Closed on branch `library-gaps` (9ac7820), each record tested in
`tests/stdlib/`: sin-complex, cos-complex, sin-negative, cos-negative,
sin-cos-squares, quotient-positive, less-scaled, abs-nonneg, one-power,
union-difference, nonempty-member, union-finite and
disjunctive-syllogism-left, from this trial's gaps and trial 3's. ² and ³
are one `superscript` notation, `_ⁿ`, reading any raised numeral. A sum
over a range that ends before it starts is 0 (sum-empty-range, the lemma
`gfsum0` in `corpus/proved/ranges.proved`), and so is a sum over ∅
(sum-empty-set, `sum0`), the first proof writing Σ(k ∈ …). Still open: a
function as a set, orders of infinite sizes, complex series and limits.

The trigonometry area was written again at 9ac7820: all eight theorems
gate green, no refusals. Its triage found one message: a theorem citing
another of the corpus that has no built file was told "no file states X";
it is now told to build that theorem first. A target naming a lemma
`proved.mm` does not hold yet, one added to `corpus/proved/` before a
whole build, panicked a one-theorem build; it is now a message (planted
elaborate).

## Trial 5 (2026-10-14): 80 short set.mm theorems at c37511f

Five Sonnet writers, sixteen theorems each, every worktree checked out at
c37511f (verified). Areas: floor and mod; sets and power sets; functions,
images and inverses; binomials, factorials and parity; inequalities and
rationals. Faults 47 and 49 were reproduced again at c37511f.

- 74 of 80 gate green, 72 honestly: two function theorems (fvelimab,
  f1ocnvfv1) cite a library record that restates them, which the writer
  said and the audit marked. Selecting them was my slip: the check for a
  restated record looked at `target` fields and missed these two, whose
  labels stand in `metamath`. abstri is not attempted (no absolute value on
  ℂ), and four preimage theorems are library gaps (below).
- Writers' own mistakes: 69. Tool faults: 6, four of them messages. 0.075
  per theorem, against 0.32, 0.25, 0.46 and 0.17.
- By area: floor and mod 1 (46); sets 1 (47); functions 2 (47 again, 48);
  binomials and parity 2 (49, 50); inequalities 1 (51).

### Tool faults

Status on branch `trial-5-faults`, each with a test proof or case:

| # | status | test |
|---|---|---|
| 46 | fixed: lines spare alone that the step cannot do without together are said once, as one hypothesis given twice | planted check, `a_hypothesis_supplied_twice_is_said_once` |
| 47 | fixed: a cited corpus theorem's letters are what the shared matcher (`citing::taken`) fixes, as the checker reads them; the build's library now holds the corpus theorems a proof cites | `tests/elaborator/a-theorem-cited-at-other-letters.proof` |
| 48 | fixed: the hint covers an obtain naming no item | planted check |
| 49 | fixed: `algebra` writes defined names out where the step cites the define, as `inequalities` does (METHODS.md) | `tests/elaborator/a-named-term-is-a-number.proof` |
| 50 | fixed: each operation is named once a sentence | planted check, `an_operation_arithmetic_does_not_work_out_is_named_once` |
| 51 | fixed: a number asked in ℂ is named "∈ ℝ or ∈ ℂ", either of which says it | `tests/elaborator/a-root-said-real.proof`; planted elaborate |
| 52 | fixed: the sorts reader counts a binder's bound holes in the node it builds (`node_binds`), so "for all u ∈ A" binds u and not A | `tests/elaborator/a-for-all-relating-two-sets.proof` |
| 53 | fixed: the checker holds a `proof` block's `let` to the letter its claim binds | planted check |

Found while fixing, by the invariance test over the new test proofs:

52. **"for all u ∈ A, u ∈ B ∪ A" in a statement leaves A and B sets of two
    sorts,** so a step below saying `u ∈ B ∪ A` was refused ("A: a set of
    things of any sort (A) where … (B) is wanted"). The sorts reader took
    the bound holes of every pattern building a `for-all` node, and "for
    all a, b ∈ X" binds its second hole, which in `for-all` is the set; so
    A was read as bound inside the statement. `NotationSorts::read` in
    `src/sorts/infer.rs`.
53. **A `proof` block letting v for a claim about every u passed check**;
    the build refused it ("the block does not reach what it claims of the
    name it fixed"). SYNTAX.md: the block opens with the claim's `let`
    lines. `check_blocks` in `src/check/structure.rs`.

Library records added with tests: `functions/preimage` (gelpreima),
`functions/inverse-function` (gf1cnvf), `divisibility/mod-real` (gmodcl)
and `counting/factorial-nonzero` (facne0). Absolute value on ℂ and
extensionality are left. "Nothing is in ∅" is no gap: `x ∉ ∅` and
`not (u ∈ ∅)` check and build by `inspection` with nothing cited (tested at
9a28cf1), as METHODS.md says ("∅ lists none").

46. **A hypothesis two lines supply gets three wrong messages:** citing H2
    (M > 0) and also writing `requires 0 < M`, check says the item "asks
    for nothing" H2 says, and that the requires line is both unasked and
    already said. One line is surplus; the messages contradict each other.
    The surplus checks in `src/check/citations.rs` take each line away
    alone. Found by: floor and mod writer (mulmod0).
47. **A `thm:` citation binds the cited theorem's letters by name, not by
    matching:** `B ⊆ A ∪ B` by `thm:subset-of-union-right`, which states
    `A ⊆ B ∪ A`, passes check and the build says it "does not conclude
    what step 1 claims"; with a letter C in the citing proof, a cited C is
    taken as that C ("nothing supplies C ∈ B"). SYNTAX.md, "No pair says
    what goes without saying": a theorem's variables are found by matching.
    `cite_corpus` in `src/elab/elaborate.rs`. Found by: sets writer
    (uneqin) and functions writer (f1ocnvfv2).
48. **`obtain x from 2.1` gets no hint that the number wants "line"**, as
    `in` and `into` now do (45). `unproduced` in `src/corpus/proof.rs`.
    Found by: functions writer.
49. **A name a statement's naming line defines: the build asks its
    membership, the checker calls the line saying it surplus.** `let M =
    2N + 1 (D1)`, then `M − 1 = 2N` by `algebra, from D1`: check passes,
    build says "nothing says M ∈ ℂ"; with `requires M ∈ ℝ` the build
    passes and check calls the line already said. SYNTAX.md: a defined
    name and its term are one formula in a step citing the define, and
    2N + 1 is said once. `src/elab/tables.rs`, `src/check/citations.rs`.
    Found by: binomials and parity writer (sqoddm1div8).
50. **The refusal of `arithmetic` on a factorial prints once per factorial**
    in the sentence (`1! = 1!` twice), low. `src/check/formulas.rs`.
51. **An `inequalities` step citing an equation asks "√A ∈ ℂ"**, a line no
    item gives, where the line it needs is √A ∈ ℝ: fault 12's path when an
    equation is cited. `src/elab/calculators.rs`, `src/elab/tables.rs`.
    Found by: inequalities writer (amgm2).

### Library gaps

- No membership in a preimage F⁻¹[C], and no fact that the inverse of a
  one-to-one F with F[A] = B is a function on B: fimacnv, fvimacnv,
  f1imacnv, foimacnv and f1ocnv could not be written.
- No A mod B ∈ ℝ for real A and positive B (modcl); mod-multiple only over
  the integers (trial 2 kept it so). Both were proved by the writer.
- No absolute value on ℂ (trial 2's gap again), so abstri over ℂ.
- No n! ≠ 0 (facne0), and factorial-nat only on ℕ (trial 2's gap).
- No extensionality by members. (No record that nothing is in ∅ either, but
  none is needed: `inspection` decides it.)

## Found while adding composition, lcm and limits of functions (2026-10-14)

On branch `new-notations`, merged to main as 3b16ae5; each fixed with a test
unless said otherwise.

54. **Folding a definition back up fitted its right side to the cited line
    only as written:** the page's `x ≠ c` is "not (x = c)" where set.mm's
    lemma writes `=/=`, so a letter only the right side names (the set D of
    `limit-at`) was never bound ("cannot settle A C_ RR", in set.mm's
    letters). It is now fitted as written and then as the standard form
    reads it, as `apply_lemma` fits an antecedent. `unfolding` in
    `src/elab/elaborate.rs`. Test: `tests/notations/calculus.proof`,
    a-line-tends-to-its-value.
55. **Folding back asked the lemma's hypotheses of the scope's facts
    alone,** not of the step's requires lines ("cannot settle ℝ ⊆ ℝ" beside
    `requires ℝ ⊆ ℝ`). The same test.
56. **Folding back with the definition's other side as a hypothesis built a
    step the kernel refuses** ("glimcre keeps ph and x apart and is given x
    in both"): a letter the lemma binds that the fit left open stayed the
    lemma's own, which the hypothesis in scope also binds. It now takes a
    letter nothing holds. Test: the gate's restatement of `limit-at`.
57. **A worksheet comment outside ASCII went into proved.mm, and metamath-rs
    panicked on it** with no place named. The worksheet reader now refuses it
    (planted gate).
58. **An applied composite printed without its brackets,** `g ∘ f(a)` for
    `(g ∘ f)(a)`, which reads otherwise: a pattern of no level opened by a
    term now brackets a child ending in a hole (`src/formula/print.rs`;
    the print test over tests/stdlib/functions.proof).
59. `instantiate x := x in H2, from K2`, with K2 the `let x ∈ ℝ`,
    passed check, and the build says the step "cites K2 and uses nothing it
    says", since x ∈ ℝ is said once. Fixed on `trial-6-fixes` with its
    requires-line form (Trial 6, below).

## Trial 6 (2026-10-14): 40 exercises from Hammack's Book of Proof at 54a41a7

Five Sonnet writers, eight textbook exercises each (induction; divisibility
and congruence; contradiction and the reals; sets and functions; sequences
and series), every statement checked to read before the trial. Worktrees at
54a41a7 (verified).

- 40 of 40 gate green; every proof audited honest. Proofs are longer than
  in the set.mm trials: median 15 steps, most 84 (Σ k·C(n, k) = n·2ⁿ⁻¹).
- Writers' own mistakes: 146. Tool faults: 26 distinct, 6 of them
  messages. 0.65 per exercise, against 0.075 in trial 5: textbook
  exercises reach far more of the tools than one-lemma facts.
- By area: induction 9, divisibility 4, contradiction 2, sets 1, sequences
  10. 59 was met again (sequences).
- 82 and 83 are folding back a definition, likely the paths 55 and 56
  fixed on `new-notations` (not in 54a41a7); to be checked there first.

### Tool faults

Fixed on `trial-6-fixes` (0c08e54, 8c27b12, 39be859), every one with a test
proof or a planted case: 60, 61, 63, 66 to 79, 81. Already fixed before
that branch, by 55 and 56 or the descending chains (1b26f64): 62, 64, 80,
82, 83. 65 closed by the user's decision of 2026-10-14 to reverse 35: a
letter introduced in a range is an integer said once, in ℕ from 1 and ℕ₀
from 0 (e41d51b).

59 at a requires line: `requires d(n) ∈ ℤ: from H1, K6` in
reals-uncountable 16.7 cited K6, `let n ∈ ℕ`, for a membership said once,
and neither tool said so. Fixed: the build requires a bare `from` on a
requires line to use each line it names, and the checker reports a named
line the fact is read off without, and an instantiation's `from` line no
value needs (where the instantiated line has no condition to meet). Five
such citations of a let went from reals-uncountable and
divisibility-by-three, under the surplus rule. Planted in both tools.

Found with 65's rule: a range let cited by an item's requires line only
for the integrality the range now says once (`mun:binomial-nat0, from H2`
with H2 `let k ∈ {0, …, N}`) passed both tools, since the checker kept any
line putting a term in a set other than a number system. Fixed (4661733):
it keeps one only where a line in scope types a function over that set.
Planted in the checker.

A test proof for that rule (tests/elaborator/a-range-a-function-is-typed-over)
found the fault it stood in for: where a step cited a function's type
line, the checker left the item's sets open, so mun:function-value's `x ∈
D` was met by k ∈ ℤ, said once. `mun:function-value f := a, from H2`
passed check and failed the build ("cannot settle k ∈ {1, …, n}"), and
`from H2, H3` was called one hypothesis supplied twice. Fixed in
`citing::typed_seed` (5441411); the range rule was then redundant and is
gone. Planted in the checker.

84. Found by the invariance test on the trial's own
    geometric-series-converges (not in the repository): a rewrite
    renumbering steps left its induction hypothesis line naming the old
    step. Fixed (d90eab1).

Requires lines and ranges:

60. A requires line said of every member of {a, …, a} is not read at the
    numeral a, so sum-single on a body with n! cannot be built; the line the
    build wants, check calls surplus. `src/elab/matcher.rs`.
61. A requires line over a range, answered by a cited line over ℕ: check
    accepts, build says it does not reach. `src/elab/provenance.rs`.
62. A requires line whose "for all" letter is the sum's own index builds a
    step the kernel refuses (rspcv given j in both): 40's shape, another
    path. `src/elab/matcher.rs`.
63. A line over ℕ does not answer an item's hypothesis over {1, …, n}: the
    requires form passes check and fails the build, the `from` form the
    reverse. `src/elab/provenance.rs`, `src/citing/supply.rs`.
64. `def:tends-to` with `requires for all n ∈ ℕ, r^(n − 1) ∈ ℝ: from H4`
    fails the build, and citing H4 instead fails check.
65. The build reads k ∈ ℕ off a range let where the checker rightly refuses
    it (6 and 35's shape, another path).

Defined functions and corpus theorems:

66. A sum lemma over a defined function's values: check asks a function type
    the build cannot reach, and refuses the "for all" line the build takes.
    `src/check/citations.rs`.
67. A `thm:` citation filling `let f : ℕ → ℝ` with a defined function
    captures the cited theorem's bound letter. `cite_corpus`.
68. inequalities and algebra do not write out a defined function applied
    under Σ, though the step cites its define. `src/elab/calculators.rs`.
69. A `thm:` citation's hypothesis is taken from an uncited line in scope,
    and the step is then refused for resting on it (14's shape).
70. The same bound letter x in a set-builder D and a define g(x) for x ∈ D
    builds a step the kernel refuses (cbvmptv).
71. A define cannot be joined under "as n → ∞": `join D2, H3` passes check
    and fails the build. `src/elab/scopes.rs`.
72. Substituting back through a naming let's equation, read right to left,
    passes check and fails the build.

Obtain, join and identities:

73. An obtain through an item's "A ↔ there is …": check accepts, build says
    it is no "there is". `src/elab/scopes.rs`.
74. A join of a line differing from the claim by both a flip and a dropped
    identity: check accepts, build refuses (15's family).
75. algebra treats 2^(d·1) and 2^d as different atoms, though an identity
    goes without saying (4, 19, 33's family). Correct text refused.
76. set-image unfolded from a line of two sentences uses the first sentence
    even where the claim names the second (16's family). Correct text
    refused.
77. Folding `def:continuous-on` onto g without the pair f := g: check and
    build each want the opposite about g : D → ℝ (11 again).

Messages:

78. An identity 1 dropped from the middle of a product: check asks for no
    membership, and the build says only "the substitution misses the claim"
    (34 again, a shape its fix missed).
79. "nothing can say a denominator is not zero" names no denominator.
    `src/elab/normal.rs`.
80. "chain line carries no relation" for a chain line written with ≥, where
    the cause is that ≥ is not a chain relation. `check_chain`.
81. `(line C4)` before a substitute's source label gets no hint (45 and 48's
    family); an unsupplied hypothesis is shown without the citation's pairs
    (38's family); a requires line under a naming let is reported at the
    step above the let; a two-sentence membership step passes check and the
    build says it "says no term is in a number system".

Folding a definition back (check on `new-notations` first):

82. Folding `def:tends-to` on a sum toward a/r with r ≠ 0 cited builds a
    step the kernel refuses (climnnre, j).
83. Folding `def:continuous-on` with `requires D ⊆ ℝ: from H1` asks for
    D ⊆ ℂ and ℝ ⊆ ℂ, which no page text can state.

### Library gaps

- Products: x ≠ 0, y ≠ 0 gives x·y ≠ 0; x, y > 0 gives x·y > 0; c·x ≤ c·y
  for c ≥ 0; the zero-product rule.
- Powers: a^(m + n) = a^m·a^n, a^(m·n) = (a^m)^n, n < 2ⁿ, qⁿ → 0 for
  0 ≤ q < 1; 2^d − 1 divides 2^(d·e) − 1.
- Factorial recursion and n! ∈ ℕ only for n ∈ ℕ, not ℕ₀ (again).
- gcd over ℤ and Bezout over ℤ (again); a remainder below m is one of
  0, …, m − 1; 3 is prime.
- √x > 0 for x > 0; max of two naturals; Y ∩ Z ⊆ Y.

### Language gaps the writers met

- A calculation chain has no ≥ or > (only =, ≤, <, ≡).
- A naming let cannot carry a requires line.
- One step cannot conjoin several memberships under `membership`.

Reviewed 2026-10-19. The first is closed: a chain goes up or down, ≥ and >
among its relations (SYNTAX.md), and
`proofs/hammack/product-of-one-minus-halves.proof` writes one. The other
two are the language as decided, not gaps: a let's reason is one line,
citing what it needs from lines above the let (SYNTAX.md), and
`membership` proves one fact (METHODS.md). Their messages now say so: a
requires line under a let points to a step above it, and memberships
joined by "and" are refused as two sentences, once, as two written apart
are. Planted check, two cases.

## Trial 7 (2026-10-14): 40 more Book of Proof exercises at 5441411

Five Sonnet writers, eight exercises each (direct proof and cases;
congruence and gcd; contradiction and existence; induction; functions and
limits), none used in trial 6, every statement checked to read and none
stated by a record. Worktrees at 5441411 (verified), binary built there.

- 38 of 40 gate green; every proof audited honest. 5.29 and 7.32 do not
  check, for gcd over ℤ (a library gap, again). Median proof 10 steps, most
  25 (13.4.5, limits are unique).
- Writers' own mistakes: 45. Tool faults: 9 distinct and one doubtful,
  0.23 per exercise, against 0.65 in trial 6. Repeats of the ledger: 24
  (a message in set.mm's letters) and 48 (`obtain … from line`).
- No faults in congruence and gcd. Direct proof and induction, the areas
  trial 6 hardened most, gave one and three.

### Tool faults

Fixed on branch `onto` (c5b49d6), with tests or planted cases: 85 to 89,
92, 94; 93 went with listed sets of any size (03161a1). 90 fixed by the
user's rule of 2026-10-14 that a step is in scope in its own part of a
block only, as labels are (GRAMMAR.md; 162cd6f). 91 no longer
reproduces (2026-10-19): the checker asks each atom a method combines to be
said once or on the page (`methods::membership`), and refuses `x^n + x^n =
2·x^n` with "nothing says x^n ∈ ℝ or ∈ ℂ, which this step needs".

Checker and build disagreeing on correct text:

85. A contradiction block whose last step is a `cases` step: `cases, from
    1.2, contradicting 1.1` passes check and the build says "the block's
    last step contradicts no line". The checker takes the textually last
    descendant as the last step, and the build reads `contradicting` only
    on a step it takes, not on a step owning a block. Ending on `join 1.3,
    contradicting 1.1` passes. `src/check/formulas.rs`,
    `src/elab/elaborate.rs`.
86. An obtain through a definition, from a cited line of several
    sentences, unfolds the first sentence that fits and not the one the
    pairs name: check accepts, the build refuses. 16 and 76's family, on
    the obtain-through-an-item path (`Scopes::obtain` reaching
    `one_unfolded`, which reads the step's claim). `src/elab/scopes.rs`,
    `src/elab/elaborate.rs`.
87. Unfolding `def:limit-at` with D := ℝ, ℝ ⊆ ℝ said by a requires line,
    passes check and the build says "cannot settle A C_ RR" (24's spelling
    as well). 54 and 55 in the unfolding direction, which their fixes did
    not reach. `Elaborator::unfolding`.

A correct step refused:

88. `inequalities` refuses a step whose cited facts contradict each other
    without the denied claim ("the cited facts refute each other"), though
    METHODS.md's procedure (negate the claim, add it, show no solution)
    covers it, and check accepts. The message names no way to write it.
    `src/elab/calculators.rs`.

A wrong step accepted by check:

89. `substitute e (line L1)` where L1 does not state e: check never
    compares e with its source line, and the build says only to name
    another line. 15 and 23's family. `src/check/citations.rs`
    (`check_substitutes`).
90. A case part citing a step of an earlier sibling case: both tools take
    it (GRAMMAR.md scopes steps by number, and the parts share one
    numbering; a label is limited to its part, a step is not), and the
    kernel refuses what the build makes, in set.mm's letters.
    `src/check/structure.rs`, `src/elab/scopes.rs`, `docs/GRAMMAR.md`.
91. (Doubtful) An `algebra` or `inequalities` step combining an atom with
    no membership on the page passes check and only the build says so.
    The checker accepts closure-method steps without checking them, by
    design, so this may be no fault.

Messages:

92. `inequalities` names the whole product 2·√a as the missing membership;
    a requires line for it only brings a second ask, for √a. It should
    name the innermost term nothing supplies. 51's family.
    `src/elab/tables.rs` (`membership`).
95. (Found by the survey of decisions both tools make, not by a writer.) A
    define written inside one case of a block stays in scope for the
    checker in the next case and after the block, and the build drops it
    with the case: a step of case 2 citing case 1's D1 passes check and the
    build says "no kernel name for 'y'". `labels_in_scope` and
    `letters_in_scope` take every define above the step;
    `Scopes::define` makes it the case's. Fixed on `checker-front-end`
    (98e9590): both tools read a define's place from the checker's record.
93. A listed set of a size no record declares, {2, 3, …, 9}, gets a parse
    message about `_, _` wanting a statement, not that no listed set of
    that size is declared. `src/formula/page.rs`.
94. A step number with a letter, `1.6a.`, gets "unexpected line after a
    justification" without saying 1.6a is no step number.
    `src/corpus/proof.rs`.

### Library gaps

- gcd over ℤ (again): gcd(a, b) ∈ ℕ₀ and dividing a and b for integer
  arguments, gcd(−a, b) = gcd(a, b). Blocked 5.29 and 7.32.
- x ≠ 0 and y ≠ 0 give x·y ≠ 0; a^(m + n) = a^m·a^n (both again).
- |x| > 0 for x ≠ 0; De Morgan for not (P or Q).
- Primality of a numeral is not decided, and a bounded "there is" over a
  small range is not enumerated (7.17 found 97 another way).

Filled on branch `onto`: gcd over ℤ, x·y ≠ 0, a^(m + n), |x| > 0 and De
Morgan (cf034ec); primality below 841 by inspection (779b1a8). A small
range is still not enumerated.

### Language gaps the writers met

- Listed sets are declared one size to a record, and only sizes 1, 2, 3, 4
  and 7 exist, so {2, 3, …, 9} cannot be written. Fixed (03161a1): a
  notation's last hole may repeat, and `listed-four` takes any size from
  four.

## Trial 8 (2026-10-16): the held trial proofs rewritten at a90a4c3

Six Sonnet writers rewrote the 34 trial files the checker refused under
the rules of 2026-10-15 and 10-16 (inequality moves as rows, memberships
said once, every cited and requires line used), 74 theorems, from their
statements alone, without the earlier attempts. Worktrees at a90a4c3
(verified), the binary copied to the scratchpad.

- 34 of 34 gate green; every proof audited honest. Writers' own
  mistakes: 50.
- Tool faults: 8 (96 to 103), 0.24 per file. With the 13 files of earlier
  trials that already passed, 48 were brought in: 30 joined the corpus
  (d295b8f), and 18 wait on faults the invariance and said-back tests
  find in them once in the corpus.

### Tool faults

Fixed on `checker-front-end`, each with a planted case or a test proof:
96 (aede0ce), 97 (652e595), 98 to 100 (a41815d), 101 to 103 (264be37).

Checker accepting a false page:

96. A cited item's group identity e was a free letter of the citation,
    since a group's `let` asks for nothing: a hypothesis x·y = e was met
    by itself with e put for x·y. A citation of a lemma assuming
    x·y = e from no line saying it passed check, a false page the build
    refused, and the line that does say it was called unused.
    `src/citing/library.rs` (`Group::identities`).

Checker and build disagreeing on correct text:

97. An atom of an `algebra`, `inequalities` or `transitivity` step that a
    cited equation puts beside a number, f(c) from f(c) = 1, was refused
    for want of a membership line, which METHODS.md says it needs not;
    the build's own route left out an equation whose other side holds the
    term, x = (√x)². Writers wrote requires lines around it, which the
    fix made surplus: 69 in 35 corpus proofs went with it.
    `src/methods/membership.rs` (`atom_held`), `src/elab/tables.rs`
    (`equated_part`), `src/elab/provenance.rs`.
98. A divisor written as a product or a power whose factors are said not
    zero, (k + 1)² or m·(m + 1), among other denominators: the checker
    accepts it, and the build lost the factors once the denominators were
    multiplied out. `src/elab/normal.rs` (`page_apart`).
99. The same divisor below an uncited line saying k·(k + 1) ≠ 0: the
    build took that line from the scope first and then refused the step
    for resting on a line it does not name. `src/elab/normal.rs`
    (`denominator`'s order).
100. A calculation link naming `arithmetic` that works out a factorial,
    x = 1/(1 + 1)! = 1 − 1/(1 + 1)!: the checker never asked the link
    the `decided` question it asks a step, and the build could not prove
    it. `src/checker/formulas.rs` (`link_undecided`).

Messages:

101. A plain `inequalities` step whose claim follows only by a move other
    than adding its lines, P ≠ 1 from P > 1, was told the claim "does not
    follow". `src/methods/inequalities.rs` (`refusal`).
102. An obtain from an item whose membership hypothesis nothing says got
    two messages: every hypothesis of the item, the numeral's 2 ∈ ℤ
    among them, and a second that the item gives its "there is" only
    from something not cited, which the step does cite.
    `src/checker/citations.rs`.
103. `N·(N - 1)` with an ASCII hyphen was told a group's product does not
    take a number. `src/formula/grammar.rs` (`stray_hyphen`).

Found while fixing 97: the requires-lines-needed stage took a line away
and kept its item's import, which the build then refused, so a line only
the import kept looked needed (`src/tools/needed.rs`).

Found by the invariance and said-back tests in the 18 waiting files, all
fixed on `checker-front-end`, and the 18 joined the corpus:

- The rename rewrite wrote a definition's subject pair where the claim
  only held the letter inside a term (a test fault); and the checker took
  a cited item's function letter, filled by a rule, for the page's
  function of that name (a653200).
- A link citing an equation turned round was matched by dropping an
  identity element (a653200).
- The build fitted a lemma said in other words with an equation only as
  written; `fit_read` now meets one either way round (a653200).
- A term of numerals alone arithmetic works out, 0!, was not said once
  (847a5e5, by the user's rule of 2026-10-16).
- A contradiction of a line's sentences together, and of one part of an
  "and", was refused (da8481b, c93284e).
- A requires line did not fix a lemma's open letters as a cited line does
  (caa54c6).
- The printer read a bound letter's parts with no sort, so a group "there
  is" had no page reading; and two selections renamed inside and out were
  no renaming of each other to the build (1d96829).

### Library gaps

- x > 0 and y > 0 give x·y > 0; the value of a factorial at a numeral.
  Added: product-positive (mulgt0), 41d4bf9; and `arithmetic` works out
  n! of a whole number, the factorial notation `decided arithmetic`
  (c50eee8).

## Trial 9 (2026-10-17): 40 Book of Proof exercises at 3ac12a4

Five Sonnet writers, one an area (sets; images, preimages and inverses;
induction; limits and sequences; divisibility and gcd), 40 exercises from
their statements alone. Worktrees at 3ac12a4, the binary copied to the
scratchpad.

- 39 of 40 gate green; every proof audited honest. Writers' own
  mistakes: 69.
- Tool faults: 9 (104 to 112), 0.23 per exercise (trials 6, 7 and 8:
  0.65, 0.23, 0.24).

### Tool faults

Fixed on `checker-front-end`, each with a planted case or a test proof:
104 and 105 (93178ab), 106 (1076ef9), 107 (5cfc479, 98c068a), 108
(090c4d3), 109 and 110 (69368c6), 111 and 112 (27ace87).

Correct text refused:

104. An exhibit whose body at the witness is a trivial equation,
    p·q = p·q for n := q, had no accepted spelling: the line it cites
    was called unused, though the equation shows the witness.
    `src/checker/citations.rs` (`shows_value`).
105. mun:set-image could not be concluded from an equation line, only
    from a "there is" line. `src/citing/conclude.rs`,
    `src/citing/supply.rs`, `src/matching.rs` (`family`).

Checker and build disagreeing on correct text:

106. A both-directions part ending on a proof block was refused by the
    build. `src/elab/scopes.rs` (`close_both`).
107. algebra could not divide by a negated quotient −(x/2), alone or with
    cited equations. `src/elab/normal.rs` (`divided_by_negation`),
    `src/methods/algebra.rs` (`Factor::NegatedNumerator`).
108. A calculation of orders over k! asked k! ∈ ℝ, which the checker
    rightly does not ask of a calculation, and refuses as surplus when
    written. Its orders now fold over ℝ*. `src/elab/elaborate.rs`
    (`extended_ends`).
109. `requires (k + 1)! ∈ ℝ: from 1.4, 1.6` was accepted by the checker
    (`from_lines_give`) and refused by the build.
110. `requires c·gcd(a, b) ∈ ℤ: from 1`, the same route.
    `src/elab/provenance.rs` (`by_its_reason`).

Messages:

111. `contradicting C3` written below an inequalities step's rows was
    read as a row, and reported "starting at on".
112. A claim ending ", which contradicts k < p" was reported "starting at
    h". Both now name the word and say where `contradicting` goes.
    `src/formula/grammar.rs` (`word_at`).

Found while writing 10.22 after the trial:

113. A plain inequalities step adding two bounds below, x ≥ 4 and x ≥ 0
    to x + x ≥ 4, was refused: elimination pairs one bound above with one
    below and never found the sum. The facts each taken once are searched
    for directly (52dcf70). `src/methods/linear.rs`
    (`alike_combinations`), `src/methods/inequalities.rs` (`accepted`).

### Library gaps

Each confirmed by the triage. Added in 0ffcacb, a record for each; a | c
and b | d giving a·b | c·d has no set.mm lemma and stays the corpus
theorem divides-product.

- A set with an element is nonempty (set.mm ne0i).
- f⁻¹[Y] ⊆ A for f : A → B.
- The last factor split off a product over a range (fprodp1).
- A product over a one-element range, and over an empty one.
- A product of reals over a finite set is real.
- a^m > 0 for a > 0 (expgt0).
- x/y ≤ z/w in general (only divide-le and reciprocal-order exist).
- gcd(c·a, c·b) = |c|·gcd(a, b).
- gcd(x, y) ∈ ℕ for integers not both zero.
- x·y = 0 gives x = 0 or y = 0.
- a | c and b | d give a·b | c·d.

### Language gaps the writers met

None stood: the triage found each writable as the documents say.

## Trial 10 (2026-10-18): 40 Book of Proof exercises at 7a74bf0

Five Sonnet writers, one an area (algebra and inequalities; induction with
sums and recursions; divisibility, congruence and parity; functions;
contradiction, irrationality and limits), 40 exercises new to the trials.
Worktrees at 7a74bf0, after the elaborator moved to tokens; the binary
copied to the scratchpad.

- 39 of 40 gate green (12.5.3's one-to-one half is a library gap); every
  proof audited honest. Writers' own mistakes: 93.
- Tool faults: 15 (114 to 128), 0.38 per exercise. None came from the
  token change: the build's refusals were reproduced on the binaries at
  3ac12a4 and 5cfc479, or are in code the change left alone.
- By area: algebra 0, divisibility 1, functions 2, limits 3, induction 9.

### Tool faults

All fixed on branch `triage-10-fixes` (edbc421, f8b2927, e472da4, f0d7e82,
864c83f for the messages, and 4382df8 for a path of 114's rule that 99's
order had not reached), each with a test, and merged to main. Two questions of the language were decided in the triage:
a claim is arithmetic's where arithmetic works it out (METHODS.md,
arithmetic, Boundary), and a cited line narrows a letter's number system,
for `instantiate` too (SYNTAX.md).

| # | Status | Test |
|---|---|---|
| 114 | fixed: any divisor that normalises to P/Q is one rule, a/(P/Q) = (a·Q)/P, which replaces the cases for c/d and −(c/d) | `tests/elaborator/divide-by-a-compound-quotient.proof` |
| 115 | fixed: a divisor through a cited equation or the claim is split into its factors, and a line the step names saying the whole comes before them | `tests/elaborator/cited-equation-divisor-a-power.proof` |
| 116 | fixed: the member is found by matching the line against the requires line, and shown in the set by the table or closure | `tests/elaborator/a-requires-line-at-a-member-by-the-table.proof` |
| 117 | fixed: a sum's term applying an untyped sequence asks a line saying it at every point | `tests/elaborator/a-sum-over-a-compound-of-a-defined-function.proof`; planted check |
| 118 | fixed: a renaming moves only the letters the two statements bind differently | `tests/elaborator/a-recursion-renamed.proof` |
| 119 | fixed: the checker asks that the citing proof's sequence be the same recursion and says what differs; the build reads the cited sequence as the citing proof's | `tests/elaborator/citing-a-theorem-over-a-header-recursion.proof`; planted check, two cases |
| 120 | fixed: a claim is arithmetic's where arithmetic works it out; √2·√2 = 2 is algebra's, citing `mun:sqrt` | `tests/elaborator/a-square-root-by-algebra.proof`; planted check, three cases reworded |
| 121 | fixed: a group's bound letters that are free elsewhere in it are spelt apart | `tests/elaborator/a-cited-letter-bound-in-its-own-hypothesis.proof` |
| 122 | fixed: a recursion is a function on its index's set | `tests/elaborator/a-recursion-is-a-function-on.proof` |
| 123 | fixed: a line saying a sum's term at every index says it, whatever the term, in both tools | `tests/elaborator/a-sum-of-defined-values-said-pointwise.proof` |
| 124 | fixed: the member a step said of every member speaks of is introduced as its block's let would be; a cited range membership still says nothing past itself | `tests/elaborator/a-define-at-every-member-of-a-range.proof` |
| 125 | fixed: a cited line narrows a letter's number system, for `instantiate` too | `tests/elaborator/a-cited-line-narrows-a-letter.proof` |
| 126 | fixed: a block numbered as its owner's siblings is named first | planted check |
| 127 | fixed: the message names the part not said, or the divisor not said to be non-zero | planted check, two cases |
| 128 | fixed: the message names the requires line that says the type | planted check |

Found while reproducing: an `assume` under a recursion header now builds
(`tests/elaborator/a-recursion-header-and-an-assumption.proof`); a power to
a numeral and a cited statement are named in the page's notation in
messages. Open: `src/sorts/mod.rs` `written_definition` turns a rule that
does not read into no definition with `.ok()`, which CLAUDE.md forbids.
Definitions are read again wherever they are used, so a `Problem` there
threads through some 15 functions; reading each file's definitions once,
where the corpus is loaded, would make it one place.

Checker and build disagreeing on correct text:

114. algebra cannot divide by a compound whose normal form is a quotient:
    1/(1/j)² = j², and 2/(1/j)² = 2j² and 1/(2·(1/j)) = j/2 as well. The
    library gap "1/(1/x) = x" is this fault. `src/elab/normal.rs`
    (`quotient_of`, `divided_by_quotient`, which took only a divisor
    written c/d or −(c/d)).
115. algebra citing an equation with divisor t²: the build refuses both
    `requires t ≠ 0` and `requires t² ≠ 0`, the checker accepts. Two
    causes. Through a cited equation, `not_zero_named` never splits a power
    or product as `split_apart` does, so the 98 fix does not reach this
    path. And `split_apart` finds t ≠ 0 in an uncited line before t² ≠ 0
    from the requires line, so the step rests on a line it does not name
    (99's ordering again). `src/elab/calculators.rs` (`factors_apart`,
    `not_zero_named`), `src/elab/normal.rs` (`split_apart`).
116. A requires line reading a for-all line at a member the page puts in
    its set only by a table or a closure. `src/elab/provenance.rs`
    (`part_at_a_member`).
117. A sum lemma over a compound of an untyped function's values,
    Σ F(j)²: the checker's fault, not the build's. Nothing says F(1) is a
    number and the checker asks nothing, so the build is right to refuse.
    A line `For all k ∈ ℕ₀, F(k)² ∈ ℝ.` cited by the step passes both.
    `src/checker/citations.rs` (`terms_unsaid`, `defined_types_unsaid`).
118. A for-all over a recursion, proved by a `proof` block as the last
    step: "no renaming says the two are one". `src/elab/elaborate.rs`,
    `src/elab/matcher.rs`.
119. Citing a theorem stated over a recursion header from a theorem with
    the same header. Both tools are at fault, and **the checker accepts a
    false citation**: a theorem whose D1 adds 2, citing one whose D1 adds
    1, reports no problem. The build refuses, so no false proof reaches
    Metamath, but only because it cannot read the cited statement at all.
    `src/sorts/mod.rs` (`defines_into` drops header recursions),
    `src/elab/elaborate.rs` (`cite_corpus`), `src/citing/library.rs`
    (`read`).

Correct text refused:

120. A claim of √2 and numerals alone is refused by algebra, inequalities
    and arithmetic alike. `src/checker/formulas.rs`
    (`check_closed_by_arithmetic`).
121. A cited item whose free letter is also the bound letter of its own
    for-all hypothesis cannot have that hypothesis supplied ("does not
    supply it"). `src/checker/citations.rs` (`unsupplied`).
122. `F is a function on ℕ₀: from D1` for a define by recursion, refused
    with a reason that does not apply. `src/checker/citations.rs`
    (`function_on_unshown`).
123. `membership` of a sum of function values, from a line saying the
    term at every point of a set holding the range.
    `src/checker/formulas.rs` (`membership_holds`).
124. A step said of every member of a range, citing a define over ℕ,
    refused for the member's ℕ membership, which the equivalent block is
    given once. `src/checker/citations.rs`.
125. `instantiate k := 3q + 1 in line 2, from 5.15` (5.15 says q ∈ ℕ₀),
    refused for 3q + 1 ∈ ℕ₀. Low confidence. `src/checker/citations.rs`.

Messages:

126. Nested cases numbered at the outer level are reported through what
    they break, never as numbering. `src/checker/structure.rs`.
127. A requires line for a membership that lacks a needed fact gets one
    fixed message, naming neither the membership nor the nonzero
    denominator missing. A sibling of 79. `src/checker/formulas.rs`.
128. `mun:sum-single a := 1` over an untyped recursion asks for a type the
    page cannot prove, and does not point to the for-all requires line
    that works. `src/checker/citations.rs`.

### Library gaps

- Integer exponents: a^(m + n) = a^m·a^n over ℤ, a^(−m) = 1/a^m.
- Powers cancel and are strictly monotone: a^m = a^n gives m = n for
  a > 1.
- Equal cubes give equal reals.
- (−1)^(2k) = 1, (−1)^(2k + 1) = −1.
- The strict reciprocal order (set.mm ltrec), and strict
  cross-multiplication of quotients with positive denominators.
- k·C(n, k) = n·C(n − 1, k − 1).
- Parity arithmetic: odd + odd, even + odd, even times anything, an odd
  factor of an even product.
- A remainder below m is one of 0, …, m − 1.
- The factorial step for n ∈ ℕ₀.

Filled on `fixes-batch-2` (2026-10-19), each record tested in
`tests/stdlib/`, after the decision that a fact proofs reach for as known is
a library item even where a proof file proves it as its own exercise
(DATABASE.md): power-cancel (`expcan`) and power-order (`ltexp2`);
minus-one-even-power (`m1expeven`) and minus-one-odd-power (`m1expo`);
reciprocal-order-strict (`ltrec`) and cross-multiplied-order
(`lt2mul2div`); absorption (`bcp1nk`); odd-plus-odd, odd-minus-odd,
odd-plus-even and odd-minus-even (`opoe`, `omoe`, `opeo`, `omeo`);
even-product (`dvdsmultr1` at 2), even-product-factor (`euclemma` at 2),
odd-not-even, and prime-divides-product (`euclemma`), which
`prime-divides-power` and `prime-not-divides-factorial` now cite in place
of the exercise. An odd factor of an even product is three lines
(`tests/elaborator/an-odd-factor-of-an-even-product.proof`); the build
settles a numeral's primality as `inspection` does, which `euclemma` at 2
asks. The integer exponents, the remainder and the factorial were closed
in the batch before. Open: equal cubes give equal reals, which set.mm
states only for positive reals (`rpexpmord`); `prime-divides-binomial`
still cites the exercise `weighted-term`, whose form k·C(p, k) = p·C(p −
1, k − 1) absorption reaches only through more steps.

### Language gaps the writers met

One, a recursion that cannot be typed, which the triage traced to 122
rather than to the language.

## Found reading the ledger (2026-10-18)

The ledger read for what it predicts, on branch `fixes-batch-2` from main
at 4382df8: eight families of fault recur, and two of them were tried on
purpose with short proofs written to fail.

### Tool faults

| Family | Found | Fixed | Test |
|---|---|---|---|
| a recursion cited across theorems | the checker took two rules as one when they were equal after an identity element was dropped (`T(j) + (j + 1) + 0`), and the build refused it | the checker compares rules as written, as the build does; SYNTAX.md says a rule written another way is another sequence | `tests/elaborator/recursion-shapes-cited.proof`; planted check, three cases |
| order of evidence for a divisor's ≠ 0 | a step citing x > 0 with an uncited x ≠ 0 in scope: the checker accepted, the build rested on the uncited line and refused. 1/(−x) with x ≠ 0: both refused | one order wherever a divisor's ≠ 0 is asked (`divisor_apart`, ELABORATION.md): a line the step names, then the parts, then a line it does not name, then the search; a sign line says ≠ 0; a negation and a quotient are parts, and a power to 0 is one, in both tools | `tests/elaborator/divisor-order.proof`; planted check |

`scaled-small` (`proofs/setmm/limit-lemmas.proof`) lost a step the new
order makes surplus: ε/(2·d) ∈ ℝ, which its divisor's parts now give.

### Library gaps closed

- Integer exponents: `exponent-sum-integer` (a^(m + n) = a^m·a^n over ℤ,
  `expaddz`) and `exponent-negative` (a^(−m) = 1/a^m, `expnegz`).
- The factorial is defined from 0: `0! = 1`, `1! = 1`, and
  `(n + 1)! = n!·(n + 1)` for n ∈ ℕ₀, and `factorial-nat` takes n ∈ ℕ₀.
  The four theorems that said the same in the corpus are removed
  (`factorial-from-zero`, and `factorial-nat0` and `factorial-successor`
  in `binomial-basics`), and their citations cite the library.
- A remainder below m being one of 0, …, m − 1 is not a record: n < 2 and
  n < 3 are not mundane facts, and the case split is `inspection`'s.
  `inspection` reads a range `{a, …, b}` of at most 64 numerals as the
  list it is, and gives `t = s₁ or … or t = sₙ` from a cited `t ∈ S`, one
  equation for each element of S (METHODS.md). A range's ends are read
  by arithmetic in both tools: the checker's value of each end
  (`whole_value`) is the one the build proves (`closed_fact`), so
  `{1 − 2 + 1, …, 6/3}` checks and builds alike. A set of one element
  gives a line of one equation, `x = 3` from `x ∈ {3}`; an equation is
  read so wherever a cited line puts one of its sides in a listed set.
  `residue-mod-three`
  (`proofs/hammack/cube-congruent-mod-three.proof`) is two steps now.
  Test: `tests/elaborator/inspection-cases-of-a-range.proof`; planted
  check, three cases.

## Trial 11 (2026-10-19): 40 Book of Proof exercises at ce722f42

Five Sonnet writers, one an area (parity and identities; induction,
binomials and recursions; divisibility, congruence and primes; sets and
functions; contradiction and limits), 40 exercises new to the trials
(TRIAL11.md). Worktrees at ce722f42, which is 203058b, the head of
`fixes-batch-2`, with one change that touches no proof: `parley gate` and
`parley needed` keep to `PARLEY_THREADS`. At most four agents ran at once,
each tool run on one thread. The writers' proofs are in
`.claude/worktrees/wf_46abc80a-f03-1` to `-5`, uncommitted.

- 40 of 40 gate green; every proof audited honest. Writers' own mistakes:
  101.
- Tool faults: 16 (129 to 144), 0.40 per exercise. None came from the
  thread change.
- By area: parity 0, sets 2, contradiction and limits 3, divisibility 5,
  induction 6.

### Tool faults

Open.

| # | Status | Test |
|---|---|---|
| 129 | fixed: a cited theorem's hypothesis is settled with its identity elements dropped (`settle_or_bare`), as the checker reads it | `tests/elaborator/a-cited-hypothesis-an-identity.proof` |
| 130 | fixed: the `thm:` and definition paths lay in what a cited line implies (`with_implied`), as the library path does | `tests/elaborator/a-natural-is-at-least-one-cited.proof` |
| 131 | fixed: the member a step said of every member speaks of is introduced in its set, as its block's let would; a build message names the part not placed, not the whole term | `tests/elaborator/a-member-in-its-own-range.proof` |
| 132 | fixed: a fact a line gives twice is searched once, the denied claim is searched first so a sum nothing later cancels is given up at once, and the 14-fact cap is a bound on steps searched (`ALIKE_SEARCHED`); a search cut short is told so, not "a move other than adding" | `tests/elaborator/a-sum-of-many-lines-by-inequalities.proof` |
| 133 | fixed: the checker reads `algebra` and `inequalities` at a member, by `claimed_member` as a citation's claim is read, with what the member's membership implies; the build offers that membership to `inequalities` as a cited line | `tests/elaborator/algebra-and-inequalities-at-a-member.proof` |
| 134 | fixed: a function's value at a point the page puts in the function's number-system domain once is read from the type line alone, for an item's hypothesis and a requires line alike (`said_once`); a point in a range still needs its line | `tests/elaborator/a-value-at-a-point-said-once.proof`; planted check; `divisibility-by-three` 1.3 loses its surplus K |
| 135 | fixed: a letter an item binds is matched afresh in each hypothesis, the item's free letters alone kept from the claim (`take`), as `Taken::of` keeps them | `tests/elaborator/a-sum-lemma-over-another-bound-letter.proof` |
| 136 | fixed: `inspection` lists a range of integers, negative ends included, in both tools (`range_elements`); the build lists it by `fzsn`/`fzsuc`, its facts worked out as arithmetic works them; METHODS.md says integers | `tests/elaborator/inspection-of-a-range-below-zero.proof` |
| 137 | fixed: a range end that works out to no integer is refused with the reason, not as "does not decide what it claims" | planted check |
| 138 | fixed: the gate's stage says every requires line and every pair naming a variable for itself is needed | gate heading |
| 139 | fixed: a requires line saying a membership the page says once is told so, and where its letters are introduced (`member_in`) | planted check, three cases reworded |
| 140 | fixed: transitivity and antisymmetry say they take a membership from a requires line, and a cited line stating a membership not said once is named as one | planted check |
| 141 | fixed: a claim the item concludes from a "there is" whose witness nothing named puts in its set names that membership (`witnesses_unsaid`) | `tests/elaborator/a-divides-fold-with-its-witness.proof`; planted check |
| 142 | fixed: a line marked impossible is exempt from "a claim arithmetic can work out cites arithmetic"; METHODS.md says so | `tests/elaborator/an-impossible-line-by-algebra.proof`; planted check reworded |
| 143 | fixed: a membership a cited equation would carry names the first part of the other side nothing says (`unsaid_atom`) | `tests/elaborator/a-membership-carried-by-an-equation.proof`; planted check |
| 144 | fixed: the member's letter is a name the page introduces while the step is proved at it, so i is not the imaginary unit | `tests/elaborator/a-member-in-its-own-range.proof` (`a-member-named-i`) |

Checker and build disagreeing on correct text:

129. A cited theorem's hypothesis that is an identity once 0 is dropped:
    `thm:successor-sum i := 0, j := 1` over `assume j = i + 1`. The checker
    needs no line, since 1 = 0 + 1 is 1 = 1 (SYNTAX.md, an identity element
    goes without saying); the build asks for one ("nothing supplies 1 =
    0 + 1, which thm:successor-sum assumes"); and a `requires 1 = 0 + 1:
    arithmetic` line is refused as surplus. The step cannot be written. At
    i := 1, j := 2 both tools ask for 2 = 1 + 1. The identity family (4,
    19, 33, and the recursion entry of "Found reading the ledger") at a new
    site. `src/elab/elaborate.rs` (`cite_corpus`'s hypothesis loop),
    `src/checker/citations.rs`.
130. A cited `let k ∈ ℕ` does not give the build k ≥ 1 on the `thm:` and
    definition paths: `mun:range-between k := j, a := 1, …, from H2, H3`
    with H2 `let j ∈ ℕ` checks, and the build says "cannot settle 1 ≤ j";
    a theorem asking x ≥ 1, cited from the same let, likewise. SYNTAX.md
    and ELABORATION.md say the let says k ≥ 1 (`nnge1`), and the checker
    reads it. x > 0 and x ≥ 0 from ℕ and ℕ₀ build; a library theorem
    asking n ≥ 1 builds. `src/elab/elaborate.rs` (`cite_corpus` takes
    none of a cited let's `IMPLIED` facts), `src/rules.rs` (`MEMBERSHIP`
    has `nngt0`, `nnne0`, `nn0ge0`, not `nnge1`).
131. At a step said of every member, the build cannot prove the member's
    own membership: `For all k ∈ {1, …, n}, k ∈ ℝ.` by `membership`
    checks, and the build says "nothing written says k ∈ ℝ". Terms
    holding the bare member fail (k·2, k + n, C(n, k)·1^(n − k)·2^k);
    terms without it build; and it builds once an earlier block of the
    theorem has said `let k ∈ {1, …, n}`, so the build finds the
    membership through a page let of that letter, not through the member
    the for-all fixes. The sibling of 124, whose fix brought in the
    checker's side for a define. The message names the whole term, not
    the member it could not place. `src/elab/tables.rs` (`part`,
    `introduced_membership`), `src/elab/calculators.rs` (`member_of`,
    `by_membership`), `src/elab/elaborate.rs` (`at_a_member`).

Correct steps refused:

132. A plain `inequalities` step citing more than 14 facts finds no
    combination, and the message calls the sum of its lines "a move other
    than adding": seven `let` letters in ℕ, a + … + g > 0, is refused, six
    pass. `alike_combinations` gives up past `ALIKE_MOST` = 14 facts, and
    the facts are counted high: a line of several sentences adds its
    conjunction after its sentences (`Known::supplied`), and its parts and
    implied bounds are read from both. The cap came with 113's fix
    (52dcf70). The build calls the same certificate. `src/methods/linear.rs`,
    `src/checker/library.rs`, `src/methods/inequalities.rs`.
133. The checker does not read `algebra` or `inequalities` at a member
    for a step said of every member, which SYNTAX.md allows and the build
    does (`at_a_member`): `For all i ∈ ℕ, i + i = 2·i.` by `algebra`, and
    `For all i ∈ ℕ, i·i ≥ 0.` by `inequalities`, are refused as "does not
    decide what it claims". `membership` already takes the body at a
    member. `src/checker/formulas.rs` (`check_algebra_holds`,
    `algebra_holds`, the inequalities check).
134. A function's value at a `let` letter, a(n) with `let n ∈ ℕ`: an
    item's hypothesis x ∈ ℝ at x := a(n), cited from the type line alone,
    is refused ("does not supply it") and passes with n's line cited too;
    the requires-line form `requires a(n) ∈ ℝ: from H1` passes and calls
    n's line surplus; `requires a(n) − L ∈ ℝ` takes either. One membership
    question, three answers. 59's family: 59 made a said-once let's
    citation surplus on a requires line, and the item path was not
    brought in line. `src/checker/citations.rs` (`unsupplied`),
    `src/citing/parts.rs` (`typed_seed`).
135. A sum lemma citing a for-all line over another bound letter than the
    claim's index: `mun:sum-termwise` from `For all i ∈ {1, …, n}, i + i
    = 2·i.` for Σ(j = 1 to n) is refused, "claims something that
    mun:sum-termwise does not conclude"; with i in both it builds.
    ELABORATION.md: a fact answers a claim that says the same over other
    bound letters. `src/checker/citations.rs` (the item's conclusion fit).
136. `inspection` does not list a range with an end below 0: `n ∈ {−2, …,
    0}` gives no cases, though METHODS.md lists any range whose ends
    arithmetic works out to whole numbers. `whole_value` reads a whole
    number not below zero, in both tools. Either the code lists negative
    ends or METHODS.md says it does not. `src/methods/inspection.rs`,
    `src/elab/inspection.rs`.

Messages:

137. 136's refusal gives no reason, only "names inspection, which does not
    decide what it claims"; a range of more than 64 numerals is named.
    `src/methods/inspection.rs` (`elements` sets no reason for an end
    below 0).
138. The gate reports a pair naming a letter for itself (`A := A`) under
    the heading "every requires line is needed", which judges pairs too.
    `src/tools/gate.rs`.
139. A requires line saying a membership the page says once is called
    said by "the step's other lines" where the step has none: `requires
    9^k ∈ ℝ` with `let k ∈ ℕ₀`. `src/checker/citations.rs`
    (`check_repeated`).
140. "nothing says lcm(a, b) ∈ ℝ, which this step needs" for an
    `antisymmetry` step when a line in scope says lcm(a, b) ∈ ℕ₀; citing
    the line is refused as stating no relation, and only a requires line
    passes, which the message does not name. A sibling of 127 and 128.
    `src/checker/formulas.rs`.
141. `mun:divides` folded from an equation whose witness nothing puts in
    ℤ: "claims something that mun:divides does not conclude", where the
    claim is what it concludes and the witness's membership is what is
    missing. 7's message on the fold's path. `src/checker/citations.rs`
    (`check_conclusion`).
142. A contradiction's last line `5 = 0, which is impossible` by `algebra`
    is told to cite `arithmetic`, which then calls it false: the boundary
    message after 120's fix sends a false line reached from cited lines
    to a method that must refuse it. METHODS.md may need to say how such
    a line is reached. `src/checker/formulas.rs`.
143. A requires line's membership from a cited equation is refused by
    naming the claim's own term ("nothing says S(j + 1 + 1) ∈ ℝ"), not
    the other side's parts nothing says. A sibling of 127.
    `src/checker/formulas.rs` (`membership_holds`).
144. A build message prints the member i in set.mm's notation, `i e. RR`;
    k prints `k ∈ ℝ`. Likely i read as the imaginary unit by the
    renderer. The area of 864c83f. `src/elab/calculators.rs`.

### Library gaps

- aᵐ ∈ ℝ for a real base not 0 and m ∈ ℤ (set.mm `reexpclz`);
  `power-real` takes m ∈ ℕ₀.
- (aᵐ)ⁿ = a^(m·n) and (a·b)ᵐ = aᵐ·bᵐ, over ℕ₀ and ℤ (`expmul`, `mulexp`,
  `expmulz`, `mulexpz`).
- An integer is in ℕ₀ or its negative is (`elznn0`).
- A factor of a positive product is positive (`prodgt0`).
- A prime dividing nᵏ divides n (`prmdvdsexp`); the corpus has it for
  squares as `even-square` and `three-divides-square` in proof files.
- The triangle inequality |a + b| ≤ |a| + |b| (`abstri`), held only as
  `proofs/wiedijk/triangle-inequality`; and `convergent-bounded` bounds
  above only, not |x(m)|.
- C(n, 1) = n, C(n, n) = 1, C(n, 2), C(n, 3) (`bcn1`, `bcnn`, `bcn2`,
  `bcn3`); the first three are corpus theorems in
  `proofs/setmm/binomial-basics`.
- n − k ∈ ℕ₀ from k ≤ n (`nn0sub`).
- A member of {a, …, b} is a member of {a, …, b + 1} (`fzelp1`).
- The count of k-subsets is C(n, k) (`hashbc`), and the product rule
  (`hashxp`), for the counting proofs of Section 3.10.

Not recommended: the residue of a square mod 3, an exercise-level lemma
the textbook proves inline.

Closed: `power-real-integer`, `power-of-power` and `power-of-product`
with their `-integer` forms, `integer-sign` (the half of `elznn0`, in
`proved.mm` as `gznn0neg`), `factor-positive`, `difference-nat0`
(`nn0sub2`), `triangle-inequality` (the four proofs that cited the
wiedijk theorem cite the record; that proof keeps its theorem),
`prime-divides-power`, `range-extended`, and `binomial-one`,
`binomial-all`, `binomial-two` (`binomial-basics` keeps its theorems),
and `convergent-abs-bounded`, |x(m)| ≤ B (`climbdd` as `gclimbddabs`,
from which `gclimbdd` now follows by `leabs`). Each is cited in
`tests/stdlib/*.proof`. Open: C(n, 3) (set.mm has no `bcn3`); the count
of k-subsets (`hashbc`), since a letter bound by `{X ⊆ A : …}` takes no
sort from A and |X| reads as absolute value or size; the product rule
(`hashxp`), for want of a notation for A × B.

### Language gaps the writers met

None: the four the writers reported are library gaps above, or writable
as they stand.

## Trial 12 (2026-10-20): 32 exercises in four new areas at a2657df5

Four Sonnet writers, one an area (trigonometry; the natural logarithm and
the exponential; logarithms to a base, written ln(x)/ln(b); radicals),
eight statements each, some Book of Proof exercises and the rest standard
identities (TRIAL12.md). Worktrees at a2657df5, main after the merge of
`trial-11-fixes`, the first trial of `real arithmetic` and
`logarithms.records`. Four agents ran at once, each tool run on three
threads. The writers' proofs are in `.claude/worktrees/wf_3c524e38-37d-1`
to `-4`, uncommitted.

- 31 of 32 gate green; 6.13 not written, for want of a sign of sin
  (library gaps below). Every proof audited honest. Writers' own
  mistakes: 65.
- Tool faults: 6 (145 to 150), 0.19 per exercise.
- By area: radicals 3, trigonometry 2, ln and exp 1, logarithms to a
  base 0.

### Tool faults

Fixed on branches `trial-12-fixes`, `order-turn-rows` and `trials-10-to-12-join`.

| # | Status | Test |
|---|---|---|
| 145 | fixed: the checker records an exhibit's values (CheckedTheorem::exhibited) and the build exhibits them | `an-exhibit-from-an-and.proof` |
| 146 | fixed: a radicand is valued as any closed term (root_piece) | `real-arithmetic.proof` |
| 147 | fixed: notations with one target compare as one (matching::turned); messages print the standard spelling | `a-theorem-cited-at-a-raised-power.proof` |
| 148 | fixed: a manipulation's membership above it is needed; the message names the line below or the cure | planted check, `a-requires-weakening-with-its-membership.proof` |
| 149 | fixed: a manipulation's membership above it is needed; the message names the line below or the cure | planted check, `a-requires-weakening-with-its-membership.proof` |
| 150 | fixed: symmetry turns an order round, and in rows only symmetry turns a relation | planted check |
| 151 | fixed: arithmetic and real arithmetic prove each sentence of a claim | `large-arithmetic.proof`, `real-arithmetic-trigonometry.proof` |
| 152 | fixed: each case's end is carried to the claim (direction_reached) | `a-case-ending-on-its-claim-turned.proof` |
| 153 | fixed: a false closed claim is told it is false (check_closed_by) | planted check |
| 154 | fixed: a letter moved apart from the scope is bound as the old one (over_spare_letter) | `a-there-is-unfolded-where-the-scope-binds-its-letter.proof` |
| 155 | fixed: a plain inequalities proof adds the checker's combination (not_combined) | `a-requires-line-adding-what-the-checker-added.proof` |
| 156 | fixed: a substitution puts at a part before the whole (put_places) | `a-substitution-into-a-claim-turned-round.proof` |

Checker and build disagreeing on correct text:

145. An `exhibit` of two witnesses takes them from the equation inside
    the body's x ≠ y: `there are x, y ∈ ℝ with x ≠ y and x + 1 = y + 1 − 2`
    by `exhibit, from 1, 2`, with line 1 `0 + 1 = 2 + 1 − 2` and line 2
    `0 ≠ 2`, checks, and the build says "cannot settle 0 + 1 ≠ 2 + 1 − 2".
    The pattern x = y under the negation matches line 1's equation and
    binds x := 0 + 1, y := 2 + 1 − 2; line 2 is never read. Joining the
    lines as `0 ≠ 2. 0 + 1 = 2 + 1 − 2` and citing that builds; `from 2,
    1` is refused for the order. Not 28 (the parts of an `and` line) nor
    104. `src/elab/matcher.rs` (`witnessed`), `src/elab/elaborate.rs`
    (`witnesses_in`).
146. `real arithmetic` over a root whose radicand holds a root: `√(√4) =
    √2` checks, and the build says "real arithmetic asks √4 = 1² · 2,
    which is not a fact about numerals alone". Likewise √(√16) = 2,
    √((√2)²) = √2, √(1 + √9) = 2. METHODS.md refuses only a root of a
    number that is not rational, and these radicands are rational. The
    build takes the radicand's value from `surds::closed_value` but
    proves x = c²·p by `numeral_fact`, plain arithmetic. Found by the
    triage probing; no writer met it. `src/elab/real.rs` (`root_piece`).

Correct text refused:

147. A citation whose instance is xⁿ at a numeral n is refused when the
    page writes the power raised: `ln(s²) = 2·ln(s)` by `thm:ln-power
    x := s, n := 2, from H2` is told "claims something that thm:ln-power
    does not conclude"; `ln(s^2)` passes. The same with
    `mun:power-of-product n := 2`. GRAMMAR.md reads x² as a power with
    the numeral exponent 2, one notation spelt two ways. The citing
    matcher compares POWER and SUPERSCRIPT as different; `src/citing/once.rs`
    already treats them alike. `src/citing/supply.rs`,
    `src/checker/citations.rs`.

Messages:

148. A requires line that takes a membership from a requires line below
    it is told "nothing says sin(x) ∈ ℝ, which this step needs", when the
    next line says it. The text is wrong (SYNTAX.md: a line below is not
    yet established), and the message should say to move that line
    above. The family of 139 and 140. `src/checker/formulas.rs`.
149. A requires line `√(x + 1) + √x ≠ 0: weakening, from 8`, where line 2
    says √(x + 1) ∈ ℝ, is told "nothing says √(x + 1) ∈ ℝ"; adding
    `requires √(x + 1) ∈ ℝ: from 2` keeps that message and adds that the
    line is surplus, so the step is told both. The text is wrong (a
    requires line carries one citation; the weakening needs a numbered
    step), and neither message says so. A sibling of 140 at the
    requires-line weakening. `src/checker/formulas.rs` (`real_unsaid`),
    `src/checker/citations.rs`.
150. `symmetry` on an order row, `a ≥ 0` then `0 ≤ a  symmetry`, is told
    "is not the row above with its two sides swapped", which it is. The
    reason is that symmetry swaps an equation's sides (METHODS.md Rows)
    and an order turned round needs no row. The message is
    `RowReason::Symmetry`'s description. `src/checker/formulas.rs`.
151. Found fixing the library gap: a claim of several sentences by
    `arithmetic` or `real arithmetic` checks and does not build; the build
    asked the whole conjunction of the normaliser. `src/elab/calculators.rs`
    (`closed_fact`), `src/elab/real.rs` (`real_fact`).
152. Found by the invariance test while making rows strict: a case whose
    last line is the block's claim turned round, `x ≠ y` for `y ≠ x`,
    checks and does not build; the build handed the kernel the case's line
    where the claim was wanted. Present at a2657df5. `src/elab/scopes.rs`
    (`close_cases`).

Found joining trials 10 to 12 to the corpus, on `trials-10-to-12-join`;
the last three by the invariance test on the joined files, each present
before the join:

153. A closed claim arithmetic or real arithmetic works out false, given
    `algebra` and not marked impossible, `(√5)² = 0` under the
    supposition `√5 = 0`, is told to cite the method that would refuse
    it. Messages. `src/checker/formulas.rs` (`check_closed_by`).
154. A "there is" a definition unfolds to, compared with the page's under
    a scope that binds the same letter (`suppose not (there is s ∈ ℤ
    with p = 3s)`), checks and does not build: the letter is moved to a
    spare one, which the standard form read as free, so an equation's
    sides took another order. `src/elab/tables.rs`
    (`over_spare_letter`).
155. A plain `inequalities` requires line checks and does not build where
    a requires line above offers another combination: the checker adds
    `0 < m` from `m ∈ ℕ`, the build took `0 < 2/p` with `2/p < m`, which
    rests on more lines and asks p ≠ 0, said only below. The build now
    adds the checker's combination. `src/elab/calculators.rs`
    (`not_combined`).
156. A substitute into a claim turned round, `0 + 1 = 0 + G(0)` by
    `G(0) = 1`, is refused for a membership of G(0), where `0 + G(0) =
    0 + 1` is accepted: the whole `0 + 1` was read as 1 with its 0
    dropped before its part 1. `sine-of-half-pi-minus` loses a requires
    line only that reading asked for. `src/matching.rs` (`put_places`),
    `src/citing/conclude.rs` (`dropped_at_sites`).

### Library gaps

- The sign of sin and cos on an interval: 0 ≤ sin a for a ∈ [0, π]
  (`sinq12ge0`), cos a ≥ 0 on [−π/2, π/2] (`cosq14ge0`), cos a < 0 on
  (π/2, 3π/2) (`cosq23lt0`). `trigonometry.records` has no sign fact;
  `sinq12ge0` is only in `corpus/proved/triangles.proved`. 6.13 needs
  the first, with cos a = −sin(a − π/2).
- |sin a| ≤ 1 (`sinbnd`); one writer proved −1 ≤ sin x ≤ 1 from
  sin² + cos² = 1 in 19 steps.

Closed: `sin-nonneg`, `sin-positive`, `cos-nonneg`, `cos-positive`,
`sin-bounded`, `cos-bounded`; 6.13 is
`tests/elaborator/a-sine-less-a-cosine-in-the-second-quadrant.proof`.

### Language gaps the writers met

None. Logarithms to a base written ln(x)/ln(b) drew no complaint.

## Geometry constructs (2026-10-20), branch pairs

Found while adding midpoints, lines and perpendiculars, circles, the area
and the signed angle before trial 13. All fixed.

### Tool faults

157. Of two requires lines either of which would do, both were called
    surplus: each was asked about with the other still there. Lines are
    now asked about in turn, each without the ones already found
    surplus. Messages. `src/checker/mod.rs` (`check_requires_work`).
158. A set named by a `let` whose property holds |x|, `let C = {x ∈ ℝ :
    |x| = r}`, checks and does not build: fitting a membership read C's
    body, and the reading took |x| to x, so the property filled was not
    the one the define writes. The body is now put back as written.
    `src/elab/matcher.rs` (`refolded`).
159. `let A be a point` did not give A ∈ 𝔼² as said once, the way `let
    a ∈ ℝ` gives a ∈ ℝ, so a geometry step had to cite the let line.
    `src/checker/library.rs` (`points_introduced`),
    `src/citing/once.rs` (`said_once`, `points_in_plane`).
160. A step claiming one of several things a lemma concludes together,
    as a library record of several sentences allows, checks and does not
    build. The build now fits the claim to one conjunct of the lemma's
    conclusion and takes it apart. `src/elab/elaborate.rs`
    (`by_conjunct`).
161. An assume line of several sentences, `assume A ∈ ω. B ∈ ω.`, checks
    and does not build, and a proof block opening with one did not check
    either. Both now read it as `assume A ∈ ω and B ∈ ω`, as a step's
    claim of several sentences is read. `src/elab/reading.rs`
    (`conjunction_of`), `src/checker/formulas.rs` (`proof_owes`).

## One reading (2026-10-21), branch one-reading

Places where the checker and the build read the same text differently.
All fixed.

### Tool faults

162. A `let` line of several sentences: the checker accepted it, the build
    refused it.
163. `let x ∈ {a, b}` counted a and b as introduced.
164. A property `let` in a theorem got through the checker.
165. A requires fact of two sentences: the checker joined them, the build
    refused.
166. A substitute equation of two sentences: the checker took the two
    equations as one equation's two sides.
167. A cited theorem was read with its whole proof's sorts by the checker,
    and with its statement's by the build.
168. An `obtain` read only the cited item's first group, as one sentence.
169. A define a file writes outside its theorems, whose rule did not read,
    drew no problem: the checker read only a theorem's own defines, and the
    passes that gather definitions dropped it. `check_file_defines`.
170. The restatements passed over sentences that did not read. A
    two-sentence conclusion was asked for as one formula, and `let E be a
    function on X` was read as one formula, both hidden by `.ok()`.
    `src/tools/restated.rs`.

## Trial 13 (2026-10-21): 37 plane-geometry exercises at 5a0fa10e

Four Sonnet writers, one an area (points given by coordinates; triangles,
Euclid Book I; midpoints, medians and right triangles; named theorems),
from Euclid's Elements, Wiedijk's list and the school texts (TRIAL13.md).
Worktrees at 5a0fa10e, the head of `geometry-gaps`: the first trial of
the geometry library, of points written by their coordinates, and of the
records the review of this trial added. Four agents ran at once, each
tool run on one thread. The writers' proofs are in
`.claude/worktrees/wf_5cb61995-f86-1` to `-4`, uncommitted.

- 37 of 37 gate green. Every proof audited honest; I.20, III.3, Heron,
  intersecting chords and the equality case cite the record that states
  them, as the trial allowed. Writers' own mistakes: 63.
- Tool faults: 8 (171 to 178), 0.22 per exercise.
- By area: coordinates 3, Euclid Book I 3, named theorems 2, midpoints
  0 (its one fault is 174, met in Book I too).

### Tool faults

Fixed on branch `trial-13-fixes`.

| # | Status | Test |
|---|---|---|
| 171 | fixed: a half of what a lemma concludes is compared with the claim in the page's spelling of ≠ and carried to it (`as_conjunct`, not `by_conjunct` as found) | `one-sentence-of-a-disequality-record.proof` |
| 172 | fixed: a lemma's hypothesis, at its letters bound to an identity element, and each cited line are fitted with their identity elements dropped | `a-cancelled-factor-against-a-dropped-one.proof` |
| 173 | fixed: a requires line whose method does not decide its fact is refused, as a step is (`undecided_requires`) | planted check |
| 174 | fixed: x° is said once in ℝ or ℂ where x is (`Shape::Degrees`) | `degrees-said-once.proof` |
| 175 | fixed: arithmetic and real arithmetic take each sentence apart at its "and"s | `a-closed-conjunction-joined-by-and.proof` |
| 176 | fixed: a point among a method's atoms is told the step treats it as a number (`unsaid_number`) | planted check |
| 177 | fixed: `check_substitutes` asks only of a justification that reads | planted test |
| 178 | fixed: a step marked impossible whose reason is the method is told how an impossible line is reached | planted check |
| 179 | fixed: a cited line is taken apart with its chain's pairs (`unpack_line`) | `chains.proof` |
| 180 | fixed: the one that asserts is carried to its denial's order while the block's scope holds (`contradicted_at`) | `collinear-in-any-order.proof` |
| 181 | fixed: X implies the order held by the reorder lemmas, and `mtod` (`denial_reordered`) | `collinear-in-any-order.proof` |
| 182 | fixed: tidied to bare, turned by `same`, tidied back (`held_turned_inside`) | `an-equation-turned-inside.proof` |

Checker and build disagreeing on correct text:

171. A step claiming one sentence of `between-apart`, `T ≠ R` by
    `mun:between-apart, from H4`, checks, and the build says "gbetne0
    does not conclude the claim in any words the rules read". The
    whole two-sentence claim builds, and one sentence of angle-real
    builds. gbetne0 concludes `( S =/= R /\ T =/= R )` with wne, the
    page's ≠ elaborates as `-. T = R`, and `by_conjunct` (160) fits each
    conjunct without the two spellings of ≠. Present since 0ebc826c,
    the record's commit. `src/elab/elaborate.rs` (`by_conjunct`).
172. A citation that answers a hypothesis a·c = b·c with the 1 of b := 1
    dropped, `mun:multiply-cancel a := 2·k, b := 1, c := x` from
    `2·k·x = x`, checks, and the build says "cannot settle C ∈ ℂ" (in
    the writer's proof "cannot settle C ≠ 0", in set.mm's letters).
    SYNTAX.md: an identity element goes without saying. With b := 3 and
    `2·k·x = 3·x` it builds. The build's fit of a library hypothesis
    does not put the 1 back as the checker reads it.
    `src/elab/elaborate.rs` (`cite_library`), `src/elab/matcher.rs`.
173. A requires line for a membership given `algebra` as its reason,
    `requires s ∈ ℝ: algebra, from D1`, checks, and the build says
    "algebra cannot write its proof: the claim is not an equation". The
    same claim as a numbered step is refused by the checker, rightly
    (METHODS.md: memberships are `membership`'s). A requires line's
    reason is never asked whether its method decides that kind of
    claim. `src/checker/formulas.rs`.

Correct text refused:

174. A degree term is not said once in ℝ: `60° − x < 60°` by
    `inequalities` is told "nothing says 60° ∈ ℝ"; the same with 45°,
    90° and 180°, in `inequalities` and `algebra`. Written 60·π/180 it
    checks clean, and the same term in a cited line passes. x° is
    x·π/180 (notation.records, GEOMETRY.md), which π and numerals build
    by · and /, so SYNTAX.md says it once. One notation spelt two ways,
    the split 147 fixed for powers. `src/citing/once.rs`
    (`PageOnce::shape`).
175. `arithmetic` refuses `2·3 = 6 and 1 < 2` ("does not decide what it
    claims") and accepts `2·3 = 6. 1 < 2.`, which SYNTAX.md calls one
    claim. 151 made the methods prove each sentence; a conjunction
    written with "and" is still one sentence to them.
    `src/checker/formulas.rs` (`check_shown_by`).

Messages:

176. Points in an `inequalities` chain, `C ≠ A` then `A ≠ C  symmetry`,
    are told "nothing says A ∈ ℝ, which this step needs", and in
    `algebra` "∈ ℝ or ∈ ℂ"; no line can say either of a point. The text
    is wrong (METHODS.md Rows: each row's atoms are real; ≠ turns round
    without a word, GEOMETRY.md), and the message should say that a
    point is not a number. `src/checker/formulas.rs`.
177. A `substitute` justification that did not read (`… into H2, which
    is impossible`) is told, besides that it matches no production,
    "step 1.1 claims 0 > 1, which putting one side of x = 0 for the
    other does not make", which is false: the check ran on a partial
    reading. CLAUDE.md, Reading: a reading that fails is the only
    problem. `src/checker/citations.rs`.
178. A line marked impossible with `arithmetic` as its reason, `0 > 0,
    which is impossible / arithmetic`, is told only "claims 0 > 0, which
    is false". The text is wrong (SYNTAX.md contradiction: the impossible
    line is reached by its reasons from the lines they cite), and the
    message should say so. `src/checker/formulas.rs`.

Met rewriting the proofs into the corpus, 2026-10-22; checker and build
disagreeing on correct text:

179. A calculation line citing a chain for two terms that are not
    neighbours, `= |MB|  H7` from `|MA| = |MC| = |MB|`, checks, and the
    build says "H7 does not say |MA| = |MB|". Where a line was taken
    apart afresh, as for a calculation line, only the chain's links came
    out. `src/elab/scopes.rs`.
180. A contradiction closing on `C, A, B are collinear` and `not (A, B, C
    are collinear)` checks, and the build says "the last step and the
    line it contradicts are not a contradiction". Collinearity is one
    claim in any order (06ccc15b), and the pair was compared as written.
    `src/elab/scopes.rs` (`close_contradiction`).
181. `not (B, C, A are collinear)` claimed from `mun:triangle`, whose
    conclusion names A, B, C, checks, and the build says "gtridef does not
    say not (B, C, A are collinear)". The reorder lemmas carried a claim,
    never its denial. `src/elab/matcher.rs` (`held_reordered`).
182. Found by the invariance test on `right-triangle-three-four-five`:
    `mun:iff-not-from-right` from `P ↔ (3 − 0)·(4 − 0) = (0 − 0)·(0 − 0)`
    and its denial written the other way round checks, and the build says
    "cannot settle … ↔ 0 · 0 = 3 · 4". The checker reads an equation from
    either side wherever it stands, and with an identity element left
    out; the build did so only at the top of a fact.
    `src/elab/matcher.rs` (`settle`).

### Library gaps

- |PP| = 0, and |PQ| = 0 gives P = Q: the converse of distance-positive.
  Two writers; it blocked the A = M case of Apollonius, C = M in Thales
  and M = N in the midline, which assume the points apart instead.
- A point between two others is collinear with them.
- An angle with a value has distinct arms: ∠PQR = 90° gives P ≠ Q and
  R ≠ Q.
- The midpoint is unique.
- angle-symmetric asks for a triangle; distinct arms are enough.
- A point given by coordinates and its pair: A = (a, b), B = (c, d) gives
  A ≠ B ↔ (a, b) ≠ (c, d). collinear-by-coordinates and
  between-by-coordinates take the pair; a writer with A ≠ B cannot reach
  it, and proved it for numerals with pair-apart.
- Three points given by coordinates form a triangle when the cross
  product is not 0 (low).

Reviewed 2026-10-22. Closed: `distance-zero`, `between-collinear`,
`midpoint-unique`, `points-apart-by-coordinates`, and collinear and between
by coordinates without the points apart. Distinct arms from an angle's
value is the language as decided: a statement assumes the points form a
triangle, as Euclid states such results, which also answers
`angle-symmetric`. A triangle by the cross product is not added:
`collinear-by-coordinates` and the triangle definition give it.

### Language gaps the writers met

- Two points written as coordinates cannot be said to differ as points:
  `(0, 0) ≠ (3, 0)` reads as pairs.
- A formula with a comma cannot be a citation's value: in
  `P := A, B, C are collinear` the comma ends the value.
- |PQ| ∈ ℝ is not said once, so Heron's s, named in the header, needs a
  requires line and three distance-real steps.
- A chained equation |QA| = |QB| = |QC| = |QD| as one assume line: not
  tried; the trial asked for assume lines (low).

Reviewed 2026-10-22. All four closed: two points are told apart by their
coordinates, in any of four methods (`pairs-compared.proof`); a citation's
value runs to the comma that opens the next naming or the `from`
(`a-value-with-a-comma.proof`); a distance between two points is real,
said once (`READERS.md`); and a chain of equations is one sentence,
supplying the equation between any two of its terms (`chains.proof`).
