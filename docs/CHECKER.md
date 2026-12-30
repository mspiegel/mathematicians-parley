# What the checker records

`parley check` reads each theorem once and keeps what it read as a
`CheckedTheorem`. Both backends build from that record and not from the page
(`GOALS.md` decision 19).

Each fact in the record is described where it is declared, in
`src/checker/record.rs`: what it holds, with an example, what it is kept by,
and the function that makes it. This document does not list them again. It
says what holds of the record as a whole, how to decide whether a fact
belongs in it, which facts only one backend reads and why, and the choices
whose reason is not plain from one field.

## One run

`parley check` and both builds start with the same run of the checker
(`checker::front`). It reads the corpus, makes every check and makes the
record of every theorem. `parley check` prints what it reports; a build
prints the same and then builds from the record. So every reading a backend
uses runs under `parley check`, and a build refuses exactly what the check
refuses. A backend builds a theorem only where the checker reports nothing
in it.

A fact about a reason is kept by the line the reason is on: a step's, a
requires line's, or a calculation or substitute row's own. A list holds one
entry for each step, in the proof's order.

## Whether a fact belongs in the record

A backend that needs a fact about a term, that it is an integer or that a set
is finite, takes it from the page's lines or from the record, and never from
a reading of its own (`GOALS.md` decision 20). Before adding one:

- **Look for it.** Find where the other backend gets the fact. It is usually
  recorded, or given by a shared rule in `src/citing/` or `src/rules.rs` that
  both backends ask.
- **It is the checker's where it is about the page**: which line states a
  thing, how a line meets what cites it, which system a term is in and why.
- **It is the backend's where it is about the target**: which lemma or tactic
  carries a step, how a term is typed or printed, which casts are needed.
- **Record how, not only whether.** An entry says which line, which sentence
  and which part of it, and how that met what was asked: turned, permuted,
  renamed, or with an identity element dropped or a define read out, each
  with its place. With only a "yes", each backend would find the way again,
  and the two could find different ones.
- **A fact the checker cannot place is a problem it reports**, not an empty
  entry for a backend to fill by a search.
- **Say in the field's comment what a backend does with it**, and name the
  backend where only one reads it.

## The page's names are kept

The record holds a citation's lines as the page writes them: a value is `s`,
not what `s` names. The defines a step cites travel with its lines, and a
comparison reads one out only where the two trees differ and one asks for
what the other names. The meeting then says which define was read out, in
which tree and where. A backend reads a define out at those places and
nowhere else.

A calculating method is the exception. `algebra`, `group algebra`,
`ring algebra`, `inequalities`, `membership` and `inspection` calculate with a define's value and have no
second tree to compare, so they read each define the step cites out
everywhere: `d·|u|` of `let d = |C| + 1` is `(|C| + 1)·|u|`. The record names
the defines each such reason was read with (`defines_read`).

Lean has no name for a function the theorem's file defines outside it, so
where there is one the theorem is recorded a second time with it, and each
phrase, written out (`written`).

## What only one backend reads

Most of the record is read by both. A fact only one reads is there because
the two targets ask different things, and not because one backend works it
out for itself.

**Lean alone reads:**

- **the facts that give a term its type**: the systems of set letters,
  elements, functions and defines (`set_systems`, `element_systems`,
  `function_systems`, `define_values`) and which sets hold things of one type
  (`thing_types`). In set.mm every number is a member of ℂ and nothing has a
  type.
- **what the lines bound below** (`bounds` and its companions). Lean writes a
  square root or a real power of a base at least 0 as a real one, so it has
  to know the base is, wherever the term is written. Metamath writes √x one
  way whatever is known.
- **what the lines make finite** (`said_finite`, `finite_at` and the rest).
  Lean's count of a set in ℕ is 0 for an infinite set, so it writes a count
  by whether its set is finite.
- **where a substituted function is applied** (`functions_put`). A Lean
  function is defined off its domain too, so f = g gives f(c) = g(c) only for
  c in the domain. In set.mm the two are one function.
- **how a place a notation asks an integer or a natural number at is shown to
  be one** (`places_shown`), since Lean writes the term in that type.

**Metamath alone reads:**

- **what proves a membership Lean's types carry**: the sums said once to be
  numbers (`said_sums`), an interval's ends (`interval_ends`), the letters
  that are points (`points_at`), and of a citation, a function's type given
  as a rule or on a part of its domain.
- **what carries the last step to the statement with its defines written
  out** (`ends_written_out`, `conclusion_domains`), as set.mm states it. Lean
  states the conclusion with the defines' names.
- **which way a define's equation is faced and how its value met**
  (`define_facings`, `value_meetings`), which it proves by a lemma for that
  direction where Lean rewrites by the define.

## Choices with a reason

- **A fact said twice is placed on the first line of the page that says it.**
  A membership that a letter's introduction gives and a cited line gives as
  well is placed on whichever stands first. A wider system counts as given,
  x ∈ ℚ by `let x ∈ ℤ`. A bound a `let` implies, 1 ≤ k of `let k ∈ ℕ`, is not
  a membership said once, and stays on the line that is cited.
- **A reading that meets as written comes before one that meets turned.**
  "T ≠ R" from "R is between S and T" is `between-apart`'s T ≠ R, and not its
  S ≠ R at S := T, which asks R between T and S.
- **A hypothesis the citation's values make true is still placed where a line
  states it**, and is recorded as resting on no line only where none does.
- **Parts of an "and" are counted one way**: from 0, left to right, with
  every conjunction taken apart, and as the page writes them, so that an
  "and" inside a phrase's meaning is one part. Both backends take a part by
  this count.
- **A count that may be 0 cannot vouch for its own set.** `|W| = m` makes W
  finite for the lines after it and not for itself, since Lean's count in ℕ
  is 0 for an infinite set as well. A count at least 1 does vouch for its
  set.
- **A bound is kept for the whole page as well as for each step**
  (`page_bounds`). A term is written in one form throughout, and the
  statement may write it before the line that shows its base is at least 0.
- **A 1 × 1 product's orientation is recorded** (`one_by_one`). xᵀ·y and yᵀ·x
  are one number, and neither backend chooses which to turn.
- **A making is recorded with its multipliers as page terms**
  (`combinations`, `orders`), so that each backend writes the combination
  found and neither searches for one.
- **Equal sizes and equal arguments are recorded as pairs**
  (`equal_by_algebra`), (n + 1) − 1 with n. To set.mm and to Lean they are
  two terms until something proves them equal.
