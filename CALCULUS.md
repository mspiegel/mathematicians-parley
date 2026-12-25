# Calculus built in Parley, then Taylor's theorem (Lagrange form)

## Context

Earlier attempts at Taylor (#35) took their calculus from the backends — set.mm's `D`, `Dn`, `Tayl`, `limCC`, `-cn->`; Mathlib's `deriv`, `iteratedDeriv`, `ContinuousOn`, `Tendsto` — with no list of what was assumed. The goal now: every calculus notion is a Parley define, written out as its meaning in both backends (as phrase defines already are), and every calculus fact is proved in Parley. Page decisions taken with the user on 2026-12-18:

1. Replace backend calculus everywhere, in stages; integrals last.
2. Taylor in Lagrange form first; Peano later.
3. "is" phrases may be defined: `f is continuous on D`, `f is differentiable at c`.
4. f′(c) is `the L such that f has derivative L at c`.
5. Recursion may give functions: `f⁽⁰⁾ = f, f⁽ᵏ⁺¹⁾ = (f⁽ᵏ⁾)′`.
6. Raised letters, signs, brackets in exponents; `^` kept; both one formula.
7. Noun-phrase defines naming a value, `the function P on ℝ with P(x) = …`, with a `for` part.
8. `let P be the …` names a value; `let P = the …` is the same line.
9. A define introduces a symbol itself (`f′`, `f⁽ⁿ⁾`); the set.mm/Mathlib-tied notation records go.

Work on a new branch `calculus` from main. Commits on the branch without asking; every .md edit, precommit run, push and merge asked first.

## Stage 0 — remaining page questions, then docs

Ask one at a time, each with an example and a recommendation:

1. **Verb phrases.** `f tends to L at c` and `f has derivative L at c` are neither "is a" nor "is" phrases. Recommend: a phrase may open with a slot and any word, not only `is`.
2. **f's domain inside a meaning.** "f has derivative L at c" quantifies over points of f's domain, which the phrase does not name. Recommend a term `the domain of f` (worded, no new letter).
3. **Function slots in `for`:** the wording `f a real function` (a function from a set of reals into ℝ).
4. **Description's range:** `the L such that P` or `the L ∈ ℝ such that P`. Recommend the latter (says the sort; Metamath's restricted form).
5. **Taylor's hypothesis:** Stewart's — f has n + 1 derivatives on an open interval I containing c and x.
6. **Sequence limits and series** (`x(n) → L as n → ∞`, Σ to ∞, bridged to set.mm `~~>` today): in scope as a later stage? Recommend yes, after Taylor and before integrals.
7. **`is defined at`:** drop (replaced by `f⁽ⁿ⁾ is differentiable at c` and the domain term), or keep as a Parley phrase.

Then show and apply doc text: SYNTAX.md (phrases with "is"/verbs, noun-phrase defines, `for` on them, `the function P on A with P(x) = e`, `the x ∈ A such that P`, `let P be the …`, function-valued recursion, symbol defines), GRAMMAR.md (`<raised>`, phrase grammar, description), DATABASE.md and CHECKER.md where records and facts change. Save the answers to memory.

## Stage 1 — language, front end

Each piece with a test file under `tests/elaborator/` and planted defects (`tests/planted_check/`); backends may decline until Stage 2.

- **Raised exponents.** `src/formula/token.rs` (`RAISED`, `raised_digit`, `tokenise`): map raised letters/signs/brackets to ordinary ones in a Raised run. `src/formula/grammar.rs` `match_pattern` (:2492) parses the lowered run as a term, not `Node::numeral`; `extend` (:2144) picks nth-derivative vs power by the stem's sort as `^(` does. `src/formula/print.rs:162`; allowlist `src/checker/mod.rs:2793`. Sameness with `^` through `src/matching.rs` `turned()` (same metamath target), as x²/x^2.
- **"is" and verb phrases.** `src/corpus/define.rs` `phrase_parts` (:1216), rule at :1239–1248; `negated_pattern` (:358) for "is not" / "does not"; bracketing beside and/or as betweenness.
- **Noun-phrase defines.** `define.rs` `phrase_head`/`phrase_parts`: a phrase opening with `the`, linked by `is`, meaning a term; `for` part read with the existing `for_clause`/`for_one`/`Param` (:504, :524, :37) plus function slots (`KindSaid::Function`, :281–311). `src/corpus/phrases.rs` `notation_record`/`definition_record` (:78, :103) give a term-sorted notation and a definition `phrase = meaning`. Sorts: `src/sorts/mod.rs` `settle_phrases` (:636). Domain checks reuse `src/checker/citations/defined.rs` `check_define_domains` (:2745), `requires_domains` (:2917).
- **`the function P on A with P(x) = e`.** A notation record with a `spells` line onto `map` (as `map-arrow` does, notation.records:1127), so it is one tree with the map.
- **`the x ∈ A such that P`.** A binder notation modelled on set-builder `{_ ∈ _ : _}` (notation.records:1032); binder tables in `src/rules.rs` (`CONGRUENCE`, `LETTER_PLACE`, `CLASS_BOUND`, `SETHOOD`) as `cdit` uses them. Its use is cited through one library item in `corpus/stdlib/reasoning.records`: from P(v) and "for all y ∈ A, P(y) → y = v", `(the x ∈ A such that P) = v`. No checker rule.
- **`let P be the …`.** `define.rs` `naming` (:764) / `let_names_a_term` (:692): `be the` read as `=`; `be a/an` stays a declaration (`src/sorts/introduction.rs`).
- **Symbol defines.** A phrase define whose pattern is a symbol (`f′`, `f⁽ᵏ⁾`) generates its notation record as words do. `Parser::derivative` (grammar.rs:2017) and `bound_sorts` (:1410) read the generated `_′` in scope instead of the fixed record.
- **Function-valued recursion.** `define.rs` `rule_head` (:590) accepts a pattern head (`f⁽⁰⁾`, `f⁽ᵏ⁺¹⁾`); `recursion_for` (:638) accepts a function slot from the `for` part; `covered_once` (:947) and `src/checker/formulas/closures.rs` `check_recursions` (:1777) unchanged in logic. `src/sorts/infer.rs` `recursion_sorts` (:1874) already leaves the value sort open.

## Stage 2 — backends for the new language

Ask the backend questions first (one at a time), then build:

1. Size: write `f′` out in full each time, or give the closed derivative operator a Parley-defined constant through the existing definition-record mechanism (`symbol`/`defines`, `src/metamath/definitions.rs:149`, used today only by `ang`). Lean: phrase expansion depth limit 8 (`src/checker/written.rs:829`).
2. Description: Metamath `crio`/`riotacl`/`riotaval` (set.mm logic, not calculus); Lean a bridge over `Classical.choose` in `corpus/lean-bridges/` (logic, not calculus).
3. Function-valued recursion: Metamath — `cmpt`→`mptex` into `rules::CLOSED_SETHOOD` (`src/rules.rs:1561`), application `( ( F ` k ) ` x )` in `src/elaborate/recursion.rs` `recursion_value` (:79). Lean — `src/lean/theorem/recursions.rs` `argument_types` (:40), `recursion_written` (:94), `rule_equation` (:163), `existence` (:499) with value type `ℝ → ℝ`; bridge `recursion_exists` is already generic.

Phrase expansion already exists for statement phrases (Metamath `src/metamath/reading.rs` `phrase_written_out` :357; Lean via `checker/written.rs` `phrases_written`); noun phrases add the term-level case beside it.

## Stage 3 — the library, in Parley

First, three readings (docs 7625d3c37): inequality chains `0 < |x − a| < δ`, `lim(x → a) f(x) = L` as a phrase define binding x, and functions combined at each point (`f + g`, `f − g`, `c·f`, `f·g`, `f ± C`, `C ± f`).

Then one file per subject, each item with its record `metamath-proof stdlib/<subject>/<name>`, `lean-proof stdlib/<subject>/<name>`:

- `limits`: the limit define; uniqueness, constant, identity, sum, difference, constant multiple, product, squeeze, locality, signs.
- `continuity`: continuous at a point (through `lim`) and on a set; constant, identity, linear, sum, difference, product, power, quotient, on a part; boundedness (from `completeness`); the extreme value theorem.
- `derivatives`: has derivative (ε-δ), differentiable, `f′`, `f⁽ⁿ⁾`; uniqueness, `derivative-as-limit`, `derivative-value`; constant, identity, sum, difference, scaled, product, power, finite Σ, locality; (f⁽ᵏ⁾)′ = f⁽ᵏ⁺¹⁾; differentiable ⇒ continuous; Fermat, Rolle, rolle-on-part, mean value, Cauchy mean value, continuous-extension.
- `calculus` keeps `open`, intervals, bounds and completeness, sequences and series.

The rules are stated at a point with the relation, `f + g has derivative L + M at c`. f′ is reached by citing `derivative-value`. The removals first listed for this stage were done in Stage 2.

**Done (2026-12-21).** Every item checks, builds and verifies in Metamath and Lean, and each is cited by a proof or a test. Three choices are worth knowing:
- `derivative-finite-sum` is stated for a polynomial, Σ(k = 0 to n + 1) a(k)·xᵏ, since a sum of functions has no reading yet.
- A set letter that only holds reals is written `let D ⊆ ℝ`, since complex limits are out of scope.
- A define needing `from` lines is a step of its own, which a calculation line then cites by number.

## Stage 4 — move the users

Re-prove on the new definitions: `proofs/wiedijk/mean-value`, `liouville`, `lhopital`, the 11 hammack function-limit proofs, setmm continuity proofs, `intermediate-value`; `polynomial-on-the-reals` (polynomials.records, its derivative claims); tests `tests/notations/{calculus,continuity}.proof`, `tests/stdlib/calculus.proof`, the elaborator tests and planted defects naming these records. FTC and Leibniz wait for Stage 7, still on the old integral; arctan with them.

## Stage 5 — Taylor's theorem

`between-numbers` is a define of `stdlib/calculus` (done, 923739f94): `ξ is between c and x means (c < ξ and ξ < x) or (x < ξ and ξ < c), where ξ, c and x are numbers`, told apart from the geometry's "between" by its slots' sorts. Nothing is taken from branch `taylor`. Library, in `stdlib/taylor`: `define taylor-polynomial: the Taylor polynomial of f of degree n at c is the function P on ℝ with P(x) = Σ(k = 0 to n) f⁽ᵏ⁾(c)/k!·(x − c)ᵏ, for …`; its derivative is the polynomial of f′ of degree n − 1 (done: `taylor-polynomial-derivative`, in both backends).

**Done (2026-12-23).** `proofs/wiedijk/taylor.proof`, in both backends. The proof is not the one first planned here, a chain of zeros of the derivatives of one φ. It is by induction on the degree, for all functions at once, and the step passes from f to f′. `docs/pilot/taylor.md` says why.

## Stage 6 — sequences and series

`lim(n → ∞) x(n) = L` and `Σ(k = m to ∞) t(k)` are defines of `stdlib/sequences`, with their rules proved in Parley. `stdlib/exponential` proves that exp is its own derivative, and `proofs/identities/exponential-series` that it is its own series.

**Done (2026-12-24).** Four theorems of Wiedijk's list, in both backends: `prime-reciprocals` (#81), `basel` (#14), `derangements` (#88) and `e-transcendental` (#67). Two facts were taken from the backends: 1 + x ≤ exp(x), and sin(x) < x with x·cos(x) < sin(x) for x between 0 and π/2.

## Stage 7 — the integral

`f has integral I from a to b` and `∫(a to b) f(t) dt` are defines of `stdlib/integrals`: the limit of the Riemann sums over all divisions of [a, b] into short pieces, with any point taken in each piece. The backends' integrals are gone. sin′ = cos, cos′ = −sin, the chain rule and the continuity of √ and of a composite are proved in Parley.

**Done (2026-12-25).** Three theorems of Wiedijk's list, in both backends: `fundamental-calculus` (#15, both parts), `leibniz` (#26) and `circle-area` (#9). One fact was taken from the backends: arctan′(x) = 1/(1 + x²).

## Verification

Per piece: `parley check <name>`, `parley build`, `parley evaluate metamath <name>` and `parley evaluate lean <name>` (changed Lean modules only, one Lean process at a time, never beside cargo; cargo -j 8). Each new rule has a test proof and a planted defect. After Stage 4: grep the corpus and `src/lean` for `cdv`, `cdvn`, `climc`, `ccncf`, `ctg`, `deriv`, `iteratedDeriv`, `ContinuousOn`, `nhdsWithin`, `derivDomain` — only Stage 6/7 users may remain. Branch precommit (`--branch`) per batch, asked; full precommit and merge asked.
