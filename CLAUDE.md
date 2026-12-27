# Working in this repository

## Errors

**An error may not be used as control flow.** A route that does not apply, a
lemma that does not fit, a pattern that does not match, a parse with no reading:
none of those is a failure. They are the ordinary course of a run where nothing
has gone wrong, and what they give back is a value.

Two types in `src/outcome.rs` carry the distinction, and their doc comments hold
the reasoning rather than this file.

- `Problem` means a defect somebody has to fix — the proof text says something
  wrong, or a database record does. It is the error of `Checked<T>`, which is
  `Result<T, Problem>`; it is passed up with `?`, and nothing carries on past it.
- `Route::Declined` means a route asked whether it applies and the answer was
  no. A route gives back `Checked<Route<T>>`, and a caller asks by matching on
  the `Route`, or with `take!` or `or_try`.

Matching on an `Err(Problem)` to try something else is accepting a proof with a
defect in it. If what you are reaching for is code that catches an error and
then tries another way, the thing you want is a `Route::Declined`. A decline
that is a defect where it arrives is made one by saying so, with
`Decline::into_problem`.

Do not say a route declined with `None` or an empty value. `Option` already
means "absent" across the elaborator, so one more meaning moves the double duty
rather than ends it; and `spell::seq` drops empty parts, so a decline arriving
there as an empty string would shorten a proof and say nothing whatever. A
`Route` is neither: it cannot be passed where a term or a proof is wanted, and
it is `#[must_use]`, so a caller who forgot to look does not compile.

The test is whether the error can happen on a run where nothing is wrong. If it
fires hundreds of times in a green build, it is branching and it is spelt wrong.

## Types

**A tuple that is passed around is a struct with named fields.** A struct is
the right type when a tuple has two fields of the same type, or is taken apart
by position in more than one place. Either way a swap compiles and says
nothing, and the reader has to remember which place is which. `(Term, Term,
Proof)` is `ChainLink { from, to, proof }`; `(Run, Option<Run>, Proof)` is
`Quotiented { over, under, proof }`. Each field says what it holds, in a doc
comment where its name and type do not.

A tuple stays a tuple where it is never taken apart by name: a key into a
cache (`PartsKey`), a pair of different types used in one place, or a value
returned and destructured once beside its definition. A `type` alias over a
tuple names the tuple and fixes none of this, so it is not a substitute for
the struct.

## Reading

**Formula text becomes a tree only through `src/formula/page.rs`**
(`GOALS.md` decision 18, `GRAMMAR.md` "One front end"). The skeleton reader
cuts a line into parts, the splitter cuts a formula part into sentences, and
the parser reads one sentence. Nothing else calls the parser, and the
compiler holds that: the parser is private to the module.

- A check asks the tree what a claim says. No regex, `split`, `contains` or
  `strip_suffix` over formula text.
- A formula a tool makes for itself is a tree it builds. No `format!` of
  formula text to parse.
- A reading that fails is a `Problem`. No `.ok()` on a reading, which turns a
  sentence that did not read into a check that never ran.

## Backends

**Both backends use one strategy, and the pipeline supplies what they
know** (`GOALS.md` decision 20). Before a backend works out a property of a
term for itself (that it is an integer, a natural number, at least 0,
finite), find where the other backend gets it. Take it from the page's
lines or the checker's record. If the record lacks it, propose adding it
there, and do not write the inference into the backend. A term has one
written form in each backend. A second form for some contexts is a sign the
fact belongs in the record.

**The checker reads the page; a backend writes what it read** (`GOALS.md`
decision 19). How a step meets what it cites (which way an equation faces,
the identities dropped, the order of a listed set, the case of a define
that applies) is the checker's to decide and record. A backend that
compares two of the page's statements to learn how they meet is doing the
checker's work again: read the record, and where the fact is missing,
propose adding it there. A backend works out for itself only what its own
target alone knows: how Lean types and prints a term, which casts its
tactics move.

## Equivalent changes

**A change meant to be equivalent stays equivalent.** When the work is
moving something into another form that means the same (a record to a
define, a refactor, a respelling), each item moved leaves every statement
meaning what it meant, and every proof checking and building as before.

- Before moving an item, check that the move is equivalent. "Changes no
  meaning" is a claim to verify against the record, not to assert. A
  condition, an `assume` line or a field a record carries is there for a
  reason; find it before calling it unneeded.
- An item that cannot move without a change in meaning (it drops a
  record's condition, changes what a negation says, or needs a rule the
  language lacks) stays as it is. Say so and go on with the rest. Do not
  propose a new rule to make it fit, in the middle of the move.
- A new rule, check or reading is proposed only where a proof is breaking
  or the user asks for one. The proposal says that it is optional and what
  it touches: records, citations, both backends.
- Before calling something a gap or a fault, read what the design
  documents and earlier decisions say about it. A gap nothing in the
  corpus hits is reported as one, with the rule that governs it, not as a
  fault to fix.

## Defects

**A defect is never worked around.** Parley is the front end a reader trusts
for what a proof says. "Good enough" is not a standard here, and every defect
is worth fixing, however small it looks.

- When a check, a test or a build fails, find the cause before changing
  anything. Do not reword a proof, drop a citation, loosen a test, raise a
  limit or add an exception so that the report goes away.
- Read the git history of the code before saying what is wrong with it or
  proposing a fix, and do not wait for the user to remember it. `git log -S`
  finds the commit that brought in a rule, an exception or a message, and
  `git log --format=%B` says why. Then read what changed after it: the reason
  may be gone. Say which commits you relied on. The history says what was
  meant, and a test says whether it holds.
- A valid proof that shows a defect stays as it is written. It is the
  evidence, and it passes unchanged once the defect is fixed.
- Before calling a test wrong, show that it is, with an example. A change to
  what a test accepts is the user's to approve before it is made.
- The checker refuses nonsense itself. A statement with no meaning, or a
  citation that does no work, is the checker's to report. That Metamath or
  Lean would refuse it later is no excuse for the checker passing it.
- Report a defect when it is found: what happens, what should happen, what is
  not known. Do not play it down because no false proof was accepted.
- Then stop, where the defect is in committed code, tests or proofs. The user
  chooses the fix. Approval to fix what a run finds is not approval to choose
  between fixes, or to change a test.
- A fix comes with a test that fails without it.

## The design documents

Read the one that governs a change before making it.

- `GOALS.md`: the project's decisions. Before changing how either backend
  reads the page or what the checker hands them (decisions 18–20).
- `docs/SYNTAX.md`, `docs/GRAMMAR.md`: how a proof is written and read.
  Before writing or changing a proof, a notation, or an import.
- `docs/DATABASE.md`: records, kinds and the mundane mark.
  Before adding or changing a library record.
- `docs/ELABORATION.md`: what is common to both backends: how a build runs,
  and the rules every proof it writes is held to (side conditions, facts left
  unwritten, R1–R3). Before changing what a backend reads from the record.
- `docs/METAMATH.md`: what the Metamath elaborator does, renaming of bound
  letters included. Before changing the elaborator, or proposing a lemma
  or rule to close a gap it may already close.
- `docs/LEAN.md`: what the Lean writer does. Before changing the writer, a
  template or a bridge in `corpus/lean-bridges/`.
- `docs/CHECKER.md`: how to decide whether a fact belongs in the checker's
  record, and which facts only one backend reads and why. Each field is
  described in `src/checker/record.rs`. Before adding a fact a backend needs
  (decision 20).
- `docs/METHODS.md`: what each method accepts, from which facts, and what it
  refuses. Before changing what a method decides.
- `docs/READERS.md`: who the text is for, dull facts and mundane steps.
  Before deciding whether something is named or mundane.
- `docs/pilot/`: how each pilot was done. Before starting a theorem. What a
  proof brings that no proof yet writes is tested first: each new notation,
  each library item it needs and each new shape of a method gets a short
  proof in `tests/stdlib/` or `tests/elaborator/`, which builds and verifies
  before the theorem's own proof is begun.
- `docs/GEOMETRY.md`, `docs/LINTER.md`: the geometry encoding and the linter.
- `docs/RUST_STYLE_GUIDE.md`: how Rust code is laid out and written.
  Before writing or changing Rust code.
