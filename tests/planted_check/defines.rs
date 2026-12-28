//! The planted cases about defines: functions by a rule, by cases or by recursion, a define's kind and reason, its domain, and definitions written out.

use super::*;

/// The theorems citing the library's limit, a phrase binding a letter.
const LIMIT_FILE: &str = "tests/elaborator/limit-define.proof";

/// The library's limit define, its meaning followed by sentences.
const LIMIT_DEFINE: &str = "corpus/stdlib/limits.proof";

/// The theorems citing the library's sequence limit, a phrase whose slot a
/// use writes as a formula in the letter it binds.
const SEQUENCE_LIMIT_FILE: &str = "tests/elaborator/sequence-limit-define.proof";

/// The theorems on the library's series, a symbol that binds a letter, and
/// on a file's defines read under a limit.
const SERIES_FILE: &str = "tests/elaborator/series-define.proof";

/// The theorems on the library's integral, a symbol whose letter runs
/// between two of its slots.
const INTEGRAL_FILE: &str = "tests/elaborator/integral.proof";

/// The theorems whose header lets a function, cited.
const HEADER_DEFINES_FILE: &str = "tests/elaborator/header-defines-cited.proof";

// Each cites a theorem whose header defines something for a claim about
// something else (`matching::expand`, `check_recursions_cited`).
const CHAIN: &str = r#"theorem chain
  let b = 1                                                           (D1)
         reads number 1
  let c = b + 1                                                       (D2)
         reads number 2
  let d = c + 1                                                       (D3)
         reads number 3
  let f = d + 1                                                       (D4)
         reads number 4
  let g = f + 1                                                       (D5)
         reads number 5
  let m = g + 1                                                       (D6)
         reads number 6
  let n = m + 1                                                       (D7)
         reads number 7
  let p = n + 1                                                       (D8)
         reads number 8
  let q = p + 1                                                       (D9)
         reads number 9
  then q = 9

1.  q = 9
    calculation
      q = p + 1    D9
        = n + 1 + 1    substitute D8
        = m + 1 + 1 + 1    substitute D7
        = g + 1 + 1 + 1 + 1    substitute D6
        = f + 1 + 1 + 1 + 1 + 1    substitute D5
        = d + 1 + 1 + 1 + 1 + 1 + 1    substitute D4
        = c + 1 + 1 + 1 + 1 + 1 + 1 + 1    substitute D3
        = b + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1    substitute D2
        = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1    substitute D1
        = 9    arithmetic

theorem chain-wrong
  then 5 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 9

1.  5 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 9
    thm:chain
"#;

const STEPS: &str = r#"theorem by-fives
  let c = 5                                                           (D1)
         reads a step
  let a(0) = c,  a(k + 1) = a(k) + c,  for k ∈ ℕ₀                     (D2)
         reads a sequence
  then a(1) = 10

1.  a(0) = c
    D2

2.  a(0 + 1) = a(0) + c
    D2

3.  a(1) = 10
    calculation
      a(1) = a(0 + 1)     arithmetic
           = a(0) + c     2
           = c + c        substitute line 1
           = 5 + 5        D1
           = 10           arithmetic

theorem by-sevens
  let c = 7                                                           (D1)
         reads a step
  let a(0) = c,  a(k + 1) = a(k) + c,  for k ∈ ℕ₀                     (D2)
         reads a sequence
  then a(1) = 10

1.  a(1) = 10
    thm:by-fives

"#;

const CAUGHT: &str = r#"theorem next-one
  let k ∈ ℤ                                                           (H1)
  let M = k + 1                                                       (D1)
         reads the next
  then there is k ∈ ℤ with k = M

1.  k + 1 = M
    D1

2.  There is k ∈ ℤ with k = M.
    exhibit, from 1

theorem next-one-wrong
  let j ∈ ℤ                                                           (H1)
  then there is n ∈ ℤ with n = n + 1

1.  There is n ∈ ℤ with n = n + 1.
    thm:next-one k := j
"#;

const NARROWER: &str = r#"theorem on-integers
  let f(x) = 2·x, for x ∈ ℤ                                           (D1)
         reads twice x
  then f is a function on ℤ

1.  f is a function on ℤ
    D1

theorem on-two
  let g(x) = 2·x, for x ∈ {1, 2}                                      (D1)
         reads twice x
  then g is a function on ℤ

1.  g is a function on ℤ
    thm:on-integers, from D1
"#;

const NARROWER_PAIRS: &str = r#"theorem on-pairs
  let f(x, y) = 2·x, for (x, y) ∈ ℤ × ℤ                               (D1)
         reads twice x
  then f is a function on ℤ × ℤ

1.  f is a function on ℤ × ℤ
    D1

theorem on-two
  let g(x, y) = 2·x, for (x, y) ∈ {1, 2} × ℤ                          (D1)
         reads twice x
  then g is a function on ℤ × ℤ

1.  g is a function on ℤ × ℤ
    thm:on-pairs, from D1
"#;

const WIDER: &str = r#"theorem on-two
  let g(x) = 2·x, for x ∈ {1, 2}                                      (D1)
         reads twice x
  then g is a function on ℤ

1.  g is a function on ℤ
    D1
"#;

pub(super) fn cases() -> Vec<Case> {
    vec![
        // A phrase binding a letter writes the letter once more, as the
        // argument of the slot after the bracket, and nowhere else
        // (`SYNTAX.md`, "A phrase may bind a letter").
        case(
            "a limit define applying its function to another letter",
            vec![edit(
                LIMIT_DEFINE,
                Some("define limit: lim(x → a) f(x) = L means".to_string()),
                "define limit: lim(x → a) f(y) = L means".to_string(),
            )],
            "define limit: 'f(y)' applies f to y, and the letter its phrase binds is x: the letter is written once more, as the argument of the slot after the bracket",
        ),
        case(
            "a limit define binding a letter of its slots",
            vec![edit(
                LIMIT_DEFINE,
                Some("define limit: lim(x → a) f(x) = L means".to_string()),
                "define limit: lim(a → a) f(a) = L means".to_string(),
            )],
            "define limit: the letter a its phrase binds stands in a slot of it too",
        ),
        // The sentences after a long meaning name letters the meaning
        // writes, give each letter one range, and add a condition only to a
        // `there exists` (`SYNTAX.md`, "A long meaning may be followed by
        // sentences").
        case(
            "a sentence of a define's meaning that does not read",
            vec![edit(
                "tests/elaborator/a-meaning-of-several-sentences.proof",
                Some("S ⊆ ℝ. c ∈ S.".to_string()),
                "S ⊆ ℝ. c ∈ ∈ S.".to_string(),
            )],
            "define D1: its meaning does not read",
        ),
        case(
            "a later sentence of a define's meaning writing a letter its phrase does not",
            vec![edit(
                "tests/elaborator/a-meaning-of-several-sentences.proof",
                Some("For all s ∈ S, s ≤ c. ".to_string()),
                "For all s ∈ S, s ≤ d. ".to_string(),
            )],
            "define D1: its meaning writes d, which is no letter of its phrase and nothing in it binds",
        ),
        case(
            "a define's sentence ranging a letter its meaning does not write",
            vec![edit(
                LIMIT_DEFINE,
                Some("       ε, δ and x range over ℝ.".to_string()),
                "       ε, δ, x and y range over ℝ.".to_string(),
            )],
            "`ε, δ, x and y range over ℝ` names y, which the meaning does not write",
        ),
        case(
            "a define's sentences ranging one letter twice",
            vec![edit(
                LIMIT_DEFINE,
                Some("       ε, δ and x range over ℝ.".to_string()),
                "       ε, δ and x range over ℝ.\n       δ ranges over ℚ.".to_string(),
            )],
            "define limit says what δ ranges over twice",
        ),
        case(
            "a define's letter also chosen where no there exists introduces it",
            vec![edit(
                LIMIT_DEFINE,
                Some("       δ is also chosen with".to_string()),
                "       ε is also chosen with".to_string(),
            )],
            "`ε is also chosen with …` names ε, which no `there exists` of the meaning introduces",
        ),
        case(
            "a limit define written another way after its bracket",
            vec![edit(
                LIMIT_DEFINE,
                Some("define limit: lim(x → a) f(x) = L means".to_string()),
                "define limit: lim(x → a) f(x) is L means".to_string(),
            )],
            "define limit: a phrase binding a letter is written as `lim(x → a) f(x) = L`, a word, a bracket, the letter, `→` and a slot or ∞ closing the bracket, then a slot applied to the letter, `=` and a slot, and 'lim(x → a) f(x) is L' is not",
        ),
        // A use writes one letter in both places the phrase binds it.
        case(
            "a limit binding one letter and applying its function to another",
            vec![edit(
                LIMIT_FILE,
                Some("assume lim(t → c) g(t) = M".to_string()),
                "assume lim(t → c) g(x) = M".to_string(),
            )],
            "`lim(_ → _) _(_) = _` writes t and x where it names one letter twice",
        ),
        // What follows the bracket is a slot applied to the bound letter
        // and nothing else, and the whole sentence is the statement: the
        // limit alone is no term.
        case(
            "a limit of a term that is no function's letter",
            vec![edit(
                LIMIT_FILE,
                Some("assume lim(x → c) g(x) ≠ M".to_string()),
                "assume lim(x → 2) (x² + 3x) ≠ 10".to_string(),
            )],
            "'lim(x → 2) (x² + 3x) ≠ 10' ends early",
        ),
        case(
            "a limit standing as a term",
            vec![edit(
                LIMIT_FILE,
                Some("  then lim(s → c) g(s) = M".to_string()),
                "  then lim(s → c) g(s) < M".to_string(),
            )],
            "stdlib/limits/limit does not fit at '<' in 'lim(s → c) g(s) < M'",
        ),
        // After `lim(n → ∞)` a use writes any formula in the letter, which is
        // read as the sequence it gives; a function standing alone is no
        // formula in it, and the limit is no term either.
        case(
            "a sequence's limit of a function and not of its value",
            vec![edit(
                SEQUENCE_LIMIT_FILE,
                Some("assume lim(n → ∞) y(n) ≠ M".to_string()),
                "assume lim(n → ∞) y ≠ M".to_string(),
            )],
            "takes the value of a function at n, as in y(n)",
        ),
        case(
            "a sequence's limit standing as a term",
            vec![edit(
                SEQUENCE_LIMIT_FILE,
                Some("  then lim(k → ∞) y(k) = M".to_string()),
                "  then lim(k → ∞) y(k) < M".to_string(),
            )],
            "'lim(k → ∞) y(k) < M' ends early",
        ),
        // The formula's conditions are asked at every n ∈ ℕ.
        case(
            "a sequence's limit of a formula with no value at some n",
            vec![edit(
                SEQUENCE_LIMIT_FILE,
                Some("assume lim(n → ∞) 1/n = 0".to_string()),
                "assume lim(n → ∞) 1/(n − 3) = 0".to_string(),
            )],
            "n − 3 ≠ 0",
        ),
        // A step citing a theorem of its own file reads the defines that
        // theorem is stated over, those above it, and no other: D2 is
        // written below `above`, so `below` claims R(k) = k + 1 of a theorem
        // that says nothing of R, and does not cite D2.
        // A define naming a value gives its slots' conditions in the order
        // its phrase writes the slots.
        case(
            "a noun-phrase define whose for part is out of order",
            vec![edit(
                "tests/elaborator/noun-phrase-defines.proof",
                Some("is (a + b)/2, for a ∈ ℝ, b ∈ ℝ    (D1)".to_string()),
                "is (a + b)/2, for b ∈ ℝ, a ∈ ℝ    (D1)".to_string(),
            )],
            "define D1: 'b ∈ ℝ' in its `for` part does not put a in a set or inside one, as its place there asks: `a ∈ <set>` or `a ⊆ <set>`",
        ),
        // A noun phrase's slots stand apart, a word between any two, as a
        // statement phrase's do.
        case(
            "a noun phrase with two slots side by side",
            vec![edit(
                "tests/elaborator/noun-phrase-defines.proof",
                Some("define average: the average of a and b is".to_string()),
                "define average: the average of a b is".to_string(),
            )],
            "define average: two slots stand side by side in 'the average of a b', and a word goes between them",
        ),
        // `let m be the …` names the value a phrase in scope gives; a file
        // that neither defines nor imports the phrase cannot write it.
        case(
            "name the value of a phrase the file does not define or import",
            vec![edit(
                "tests/elaborator/no-average.proof",
                None,
                "theorem a-phrase-out-of-scope\n  let x ∈ ℝ    (H1)\n  let y ∈ ℝ    (H2)\n  let m be the average of x and y    (D1)\n         reads the midpoint\n  then m = m\n\n1.  m = m\n    restate D1\n".to_string(),
            )],
            "'the average of x and y' does not read past 'average', a word no notation in scope writes",
        ),
        // A bound standing where a quantifier's set would reads only where a
        // range line says the set: in a define, its `where` part.
        case(
            "a define writing a bound with no range in its where part",
            vec![edit(
                "tests/elaborator/define-ranges.proof",
                Some(", where ε ranges over ℝ    (D1)".to_string()),
                "    (D1)".to_string(),
            )],
            "nothing says what set ε belongs to: write `ε ∈` a set before the bound, or say what ε ranges over in the theorem's statement or the define's `where` part",
        ),
        // A range is of letters the meaning binds; a slot is bound by no
        // quantifier of it.
        case(
            "a define's where part giving a slot a range",
            vec![edit(
                "tests/elaborator/define-ranges.proof",
                Some(", where ε ranges over ℝ    (D1)".to_string()),
                ", where ε, x range over ℝ    (D1)".to_string(),
            )],
            "define arbitrarily-near: its `where` part says x ranges over a set, and x is a slot of its phrase, which a `for all` does not bind",
        ),
        // A `for` condition that is a formula puts its slot in a set, which
        // its tree says.
        case(
            "a for condition that is no membership",
            vec![edit(
                "tests/elaborator/noun-phrase-defines.proof",
                Some("is (a + b)/2, for a ∈ ℝ, b ∈ ℝ    (D1)".to_string()),
                "is (a + b)/2, for a ∈ ℝ, b ≤ 3    (D1)".to_string(),
            )],
            "define D1: 'b ≤ 3' in its `for` part does not put b in a set or inside one, as its place there asks: `b ∈ <set>` or `b ⊆ <set>`",
        ),
        // A symbol given by recursion has one value at each index, read
        // from the trees of its heads.
        case(
            "a symbol recursion with no rule at 0",
            vec![edit(
                "tests/elaborator/symbol-recursion.proof",
                Some("define repeated-shift: f♯⁽⁰⁾ = f,".to_string()),
                "define repeated-shift: f♯⁽¹⁾ = f,".to_string(),
            )],
            "define D1: f♯⁽ᵏ⁾ has no value at 0",
        ),
        // Each call of the symbol in a rule is below its head.
        case(
            "a symbol recursion calling its own head",
            vec![edit(
                "tests/elaborator/symbol-recursion.proof",
                Some("g(x) = f♯⁽ᵏ⁾(x + 1),".to_string()),
                "g(x) = f♯⁽ᵏ⁺¹⁾(x + 1),".to_string(),
            )],
            "define D1: f♯⁽ᵏ⁺¹⁾ calls the symbol at an index not below its head's",
        ),
        // The index runs over ℕ₀ or ℕ, which its condition's tree says.
        case(
            "a symbol recursion over the integers",
            vec![edit(
                "tests/elaborator/symbol-recursion.proof",
                Some("reals to reals, k ∈ ℕ₀    (D1)".to_string()),
                "reals to reals, k ∈ ℤ    (D1)".to_string(),
            )],
            "define D1: its index k runs over ℕ₀ or ℕ, which its `for` part says",
        ),
        // A symbol a define gives is read as that define, so citing another
        // define for it is refused.
        case(
            "a symbol cited by a define that does not give it",
            vec![edit(
                "tests/elaborator/symbol-defines.proof",
                Some("1.  f† = (the function g on ℝ with g(x) = f(x + 1) − f(x))\n    D1".to_string()),
                "1.  f† = (the function g on ℝ with g(x) = f(x + 1) − f(x))\n    D2".to_string(),
            )],
            "step 1 claims something that def:shift does not conclude",
        ),
        // A symbol's mark is a token of its own: two defines writing one
        // mark are refused, since the symbols would read two ways.
        case(
            "two symbols with one mark",
            vec![edit(
                "tests/elaborator/symbol-defines.proof",
                Some("define shift: f‡⁽ʰ⁾ is".to_string()),
                "define shift: f†⁽ʰ⁾ is".to_string(),
            )],
            "define D2: its mark † is a token of notation tests/elaborator/symbol-defines/difference, `_†`, so `f†⁽ʰ⁾` would read two ways",
        ),
        // A symbol a define gives a map, applied at a point, is the map's
        // rule there only where a line puts the point in the map's domain.
        case(
            "a define's map read at a point no cited line puts in its domain",
            vec![edit(
                "tests/elaborator/a-symbol-define-read-at-a-point.proof",
                Some("2.  f♭(c) = f(c)/2\n    D1, from 1".to_string()),
                "2.  f♭(c) = f(c)/2\n    D1".to_string(),
            )],
            "step 2 reads the map def:halved gives at a point, and nothing it cites says c ∈ {x ∈ ℝ : x > 0}",
        ),
        // A symbol a define gives may not take a symbol an imported define
        // already gives a meaning: a define never overrides another.
        case(
            "a symbol define writing the library's derivative",
            vec![edit(
                "tests/elaborator/a-derivative-typed.proof",
                Some("theorem a-derivative-typed\n".to_string()),
                "define difference: f′ is the function g on ℝ with g(x) = f(x + 1) − f(x),\n       for f a function from reals to reals    (D1)\n       reads the forward difference of f\n\ntheorem a-derivative-typed\n".to_string(),
            )],
            "define D1: its phrase is written `_′` as notation stdlib/derivatives/derivative is",
        ),
        // A use of a phrase naming a value has its `for` conditions said.
        case(
            "a noun phrase used where a for condition is not said",
            vec![edit(
                "tests/elaborator/noun-phrase-defines.proof",
                Some("  note        A value named in words is the value its define gives.\n  let x ∈ ℝ    (H1)".to_string()),
                "  note        A value named in words is the value its define gives.\n  let x ∈ ℂ    (H1)".to_string(),
            )],
            "nothing says x ∈ ℝ, which step 2 puts where its notation asks one",
        ),
        case(
            "read a define written below the theorem of the file a step cites",
            vec![edit(
                "proofs/wiedijk/stated-over.proof",
                None,
                "define S(k) := k + 1, for k ∈ ℕ                                      (D1)\n       reads one more than k\n\ntheorem above\n  let k ∈ ℕ                                                           (H1)\n  then S(k) = k + 1\n\n1.  S(k) = k + 1\n    D1\n\ndefine R(k) := k + 1, for k ∈ ℕ                                      (D2)\n       reads also one more than k\n\ntheorem below\n  let k ∈ ℕ                                                           (H1)\n  then R(k) = k + 1\n\n1.  R(k) = k + 1\n    thm:above\n".to_string(),
            )],
            "proofs/wiedijk/stated-over.proof:19  step 1 claims something that thm:above does not conclude",
        ),
        // A sum of squares of reals is not shown to be a natural number by
        // the let's reason. The checker does not judge a let's kind against
        // its reason; it reports what the planted kind makes surplus below.
        case(
            "a let saying a kind of number its reason does not show",
            vec![edit(
                "proofs/wiedijk/cauchy-schwarz.proof",
                Some("    let A = Σ(k = 1 to n) a(k)², a real number                        (D1)".to_string()),
                "    let A = Σ(k = 1 to n) a(k)², a natural number                     (D1)".to_string(),
            )],
            "the requires line of step 5.10 says A > 0, which the step's other lines already say",
        ),
        // A definition with no metamath-proof concludes only what its record
        // says, and a step claiming something else of it is refused.
        case(
            "unfold a definition with no metamath-proof into what it does not say",
            vec![edit(
                "proofs/wiedijk/reals-uncountable.proof",
                Some("14. For all y ∈ S, y ≤ c.".to_string()),
                "14. For all y ∈ S, y < c.".to_string(),
            )],
            "step 14 claims something that def:upper-bound does not conclude",
        ),
        // Continuity unfolds into what its definition says: with δ where ε
        // belongs, or with δ ≥ 0 where the definition says δ > 0, it is not
        // what the definition concludes.
        case(
            "unfold continuity into what it does not say",
            vec![edit(
                "proofs/wiedijk/intermediate-value.proof",
                Some("|f(x) − f(c′)| < ε for all x".to_string()),
                "|f(x) − f(c′)| < δ for all x".to_string(),
            )],
            "step 15 claims something that def:continuous-on does not conclude",
        ),
        case(
            "unfold continuity with a weaker bound than it gives",
            vec![edit(
                "proofs/wiedijk/intermediate-value.proof",
                Some("there exists δ > 0 such that".to_string()),
                "there exists δ ≥ 0 such that".to_string(),
            )],
            "step 15 claims something that def:continuous-on does not conclude",
        ),
        // b(i) is the rule at i only where i is in b's domain {1, …, N}.
        // That is no number system, so no introducing line says it once,
        // and line 4.3.1, which does, is not named.
        case(
            "read a defined function at a value nothing puts in its domain",
            vec![edit(
                "proofs/wiedijk/erdos-szekeres.proof",
                Some("D3, from 4.3.1\n".to_string()),
                "D3\n".to_string(),
            )],
            "step 4.3.3 cites D3 at i, so it needs i ∈ {1, …, N}, and nothing it cites or requires says it",
        ),
        // A define naming a value gives it only where its `for` part holds:
        // half of a is for a ∈ ℝ, and z is in ℂ.
        case(
            "read a define naming a value where its for part is unsaid",
            vec![edit(
                "proofs/zz/half-of-a-complex-number.proof",
                None,
                "define half: the half of a is a/2, for a ∈ ℝ                          (D1)\n       reads half of a number\n\ntheorem half-of-a-complex-number\n  let z ∈ ℂ                                                           (H1)\n  then the half of z = z/2\n\n1.  the half of z = z/2\n    D1\n".to_string(),
            )],
            "step 1 cites def:half, which asks for z ∈ ℝ, and what it cites does not supply it",
        ),
        // So of a condition speaking of the slots before it: the Taylor
        // polynomial of f of degree n at c is for c in the domain of f⁽ⁿ⁾,
        // and nothing puts c there.
        case(
            "read a define naming a value where a condition on two slots is unsaid",
            vec![edit(
                "proofs/zz/taylor-where-undefined.proof",
                None,
                "import definition         stdlib/derivatives/nth-derivative\nimport definition         stdlib/taylor/taylor-polynomial\n\ntheorem taylor-where-undefined\n  let f : ℝ → ℝ                                                       (H1)\n  let n ∈ ℕ₀                                                          (H2)\n  let c ∈ ℝ                                                           (H3)\n  then the Taylor polynomial of f of degree n at c = the function P on ℝ with P(x) = Σ(k = 0 to n) f⁽ᵏ⁾(c)/k!·(x − c)ᵏ\n\n1.  the Taylor polynomial of f of degree n at c = the function P on ℝ with P(x) = Σ(k = 0 to n) f⁽ᵏ⁾(c)/k!·(x − c)ᵏ\n    def:taylor-polynomial\n".to_string(),
            )],
            "step 1 cites def:taylor-polynomial, which asks for c ∈ the domain of f^(n), and what it cites does not supply it",
        ),
        // A cited line read through a define is the define's rule at the
        // argument the line writes, and holds only where that argument is in
        // the domain: u ∈ I(k) says u is a size of a run ending at k only
        // for k ∈ {1, …, N}, which K1 says.
        case(
            "read a defined function in a cited line at a value nothing puts in its domain",
            vec![edit(
                "proofs/wiedijk/erdos-szekeres.proof",
                Some("def:set-image, from D4, K1, K5\n".to_string()),
                "def:set-image, from D4, K5\n".to_string(),
            )],
            "step 1.10.1 cites D4 at k, so it needs k ∈ {1, …, N}, and nothing it cites or requires says it",
        ),
        // A step citing a theorem of its own file may read a define above it
        // out to meet the theorem, and the define's rule holds only in its
        // domain: t(k) − 1 = k meets (x + 1) − 1 = x at x := k by reading t
        // out at k, and t is on ℕ while k is in ℤ.
        case(
            "read a define out to meet a cited theorem at a value nothing puts in its domain",
            vec![edit(
                "proofs/zz/claim-read-out.proof",
                None,
                "define t(a) := a + 1, for a ∈ ℕ                                      (D1)\n       reads one more than a\n\ntheorem above\n  let x ∈ ℤ                                                           (H1)\n  then (x + 1) − 1 = x\n\n1.  (x + 1) − 1 = x\n    algebra\n\ntheorem below\n  let k ∈ ℤ                                                           (H1)\n  then t(k) − 1 = k\n\n1.  t(k) − 1 = k\n    thm:above x := k\n".to_string(),
            )],
            "proofs/zz/claim-read-out.proof:16  the step reads D1 out at k to meet what it cites, so it needs k ∈ ℕ, and nothing it cites, a let or a membership said once says it",
        ),
        // So of a hypothesis a line supplies: e := t(k) stands in no claim, no
        // cited line and no statement, only in the hypotheses e is in, which
        // the lines meet with t read out at k, and t is on ℕ while k is in ℤ.
        case(
            "read a define out to meet a cited item's hypothesis at a value nothing puts in its domain",
            vec![edit(
                "proofs/zz/read-out-hypothesis.proof",
                None,
                "import mundane theorem    stdlib/divisibility/divides-transitive\n\ndefine t(a) := 2·a, for a ∈ ℕ                                        (D1)\n       reads twice a\n\ntheorem read-out-hypothesis\n  let k ∈ ℤ                                                           (H1)\n  let n ∈ ℤ                                                           (H2)\n  assume 3 divides 2k                                                 (H3)\n  assume 2k divides n                                                 (H4)\n  then 3 divides n\n\n1.  3 divides n\n    mun:divides-transitive d := 3, e := t(k), from D1, H3, H4\n".to_string(),
            )],
            "proofs/zz/read-out-hypothesis.proof:14  the step reads D1 out at k to meet what it cites, so it needs k ∈ ℕ, and nothing it cites, a let or a membership said once says it",
        ),
        // A let's reason cites a define as a step does, and asks its
        // arguments' domains: t is on ℕ, and k is in ℤ.
        case(
            "cite a define under a let at a value nothing puts in its domain",
            vec![edit(
                "proofs/zz/let-read-out.proof",
                None,
                "import mundane theorem    stdlib/numbers/int-closure\n\ndefine t(a) := 2·a, for a ∈ ℕ                                        (D1)\n       reads twice a\n\ntheorem let-read-out\n  let k ∈ ℤ                                                           (H1)\n  then 4k² ∈ ℤ\n\nlet m = t(k)², an integer                                             (D2)\n    mun:int-closure a := t(k), from D1\n    reads the square of twice k\n\n1.  4k² ∈ ℤ\n    membership\n".to_string(),
            )],
            "proofs/zz/let-read-out.proof:11  the reason under let D2 cites D1 at k, so it needs k ∈ ℕ, and nothing it cites or the requires lines above it say it",
        ),
        // A let's reason citing a theorem stated over a define asks the
        // statement's arguments' domains as a step does: `above` applies g at
        // x − 1, so at x := k it asks k − 1 ∈ ℕ₀, which nothing says.
        case(
            "cite a theorem stated over a define under a let at a term nothing puts in its domain",
            vec![edit(
                "proofs/zz/let-stated-over.proof",
                None,
                "import mundane theorem    stdlib/numbers/nat-minus-one\n\ndefine g(a) := a + 1, for a ∈ ℕ₀                                     (D1)\n       reads one more than a\n\ntheorem above\n  let x ∈ ℕ                                                           (H1)\n  then g(x − 1) ∈ ℤ\n\n1.  x − 1 ∈ ℕ₀\n    mun:nat-minus-one n := x\n\n2.  g(x − 1) ∈ ℤ\n    membership, from D1, 1\n\ntheorem below\n  let k ∈ ℕ                                                           (H1)\n  then 2k ∈ ℤ\n\nlet m = g(k − 1), an integer                                          (D2)\n    thm:above x := k\n    reads one more than k − 1\n\n1.  2k ∈ ℤ\n    membership\n".to_string(),
            )],
            "proofs/zz/let-stated-over.proof:21  the reason under let D2 cites thm:above, whose statement applies the define D1 at k − 1 and is written out, so it needs k − 1 ∈ ℕ₀, and nothing it cites or requires says it",
        ),
        // L(k) ∈ S because S is the numbers of the form N(j)/10ʲ; the item
        // speaks of a set written by its condition, and without the define
        // S is only a name.
        case(
            "membership in a defined set without citing its define",
            vec![edit(
                "proofs/wiedijk/reals-uncountable.proof",
                Some("def:set-builder u := L(k), from D4, 8.1".to_string()),
                "def:set-builder u := L(k), from 8.1".to_string(),
            )],
            "step 8.2 claims something that def:set-builder does not conclude",
        ),
        // Outside the theorems no `let` introduces a letter, so a define
        // there writes only its arguments and what is given above it.
        case(
            "a file's define whose domain names a letter nothing gives",
            vec![edit(
                "tests/planted-file-define.proof",
                None,
                "define T(k) := k + 1, for k ∈ {1, …, N}                              (D1)\n       reads one more than k\n\ntheorem planted-file-define\n  then 1 = 1\n\n1.  1 = 1\n    arithmetic\n".to_string(),
            )],
            "define D1 writes N, which neither its arguments nor an import or a define above it gives",
        ),
        // What says f is continuous is H5. Without it cited, the step unfolds
        // a continuity nothing it names says.
        case(
            "unfold continuity without the line saying f is continuous",
            vec![edit(
                "proofs/wiedijk/intermediate-value.proof",
                Some("    def:continuous-on D := [a, b], from H5".to_string()),
                "    def:continuous-on D := [a, b]".to_string(),
            )],
            "step 15 claims something that def:continuous-on does not conclude",
        ),
        // A step citing a define by cases takes the case from a line it cites.
        // Here the only line cited says x ∈ A, which is h's domain and no case.
        case(
            "cite a define by cases from a line that does not say the case",
            vec![edit(
                "proofs/wiedijk/schroeder-bernstein.proof",
                Some("                  D2, from 8.2.1\n".to_string()),
                "                  D2, from 8.2.2\n".to_string(),
            )],
            "step 8.2.3 cites D2 and claims a value it does not give: no line it cites says whether a case's condition holds or fails",
        ),
        // Every name on the page is a letter, so a longer name is several.
        case(
            "define a function with a name of several letters",
            vec![
                edit("proofs/wiedijk/tri.proof", None, TRI.replacen("define T(k)", "define tri(k)", 1)),
            ],
            "a define names one letter, perhaps with a subscript or a prime, and 'tri' is not one",
        ),
        case(
            "define one name twice outside the theorems",
            vec![
                edit("proofs/wiedijk/tri.proof", None, format!("{TRI}{}", "\ndefine T(k) := k, for k ∈ ℕ                                          (D2)\n       reads k itself\n")),
            ],
            "T is already defined at line",
        ),
        case(
            "define a name the file also imports",
            vec![
                edit("proofs/wiedijk/tri.proof", None, TRI.to_string()),
                edit("proofs/wiedijk/tri-use.proof", None, "import theorem proofs/wiedijk/tri/tri-one\nimport definition proofs/wiedijk/tri/T (D2)\n\ndefine T(k) := k, for k ∈ ℕ                                          (D1)\n       reads k itself\n\ntheorem use-one\n  then T(1) = 1\n\n1.  T(1) = 1\n    thm:tri-one\n".to_string()),
            ],
            "T is already defined at line",
        ),
        // A name one theorem gives is a let, and a name the file gives, which
        // another file may import, is a define (`SYNTAX.md`): each word stands
        // only where its name lives.
        case(
            "write define for a name one theorem gives",
            vec![
                edit("proofs/wiedijk/cantor.proof", Some("let B = {x ∈ A : x ∉ f(x)}".to_string()), "define B := {x ∈ A : x ∉ f(x)}".to_string()),
            ],
            "a define inside a theorem",
        ),
        case(
            "write let for a name the file gives",
            vec![
                edit("proofs/wiedijk/tri.proof", None, TRI.replacen("define T(k) := ", "let T(k) = ", 1)),
            ],
            "a let names a thing within a theorem",
        ),
        case(
            "say a let's name is a kind of number no record names",
            vec![
                edit("proofs/wiedijk/pythagorean-triples.proof", Some("let m = gcd(s, w), a positive integer".to_string()), "let m = gcd(s, w), a whole number".to_string()),
            ],
            "and the kinds of number are",
        ),
        case(
            "say what kind of number a let's name is with no reason under it",
            vec![
                edit("proofs/wiedijk/pythagorean-triples.proof", Some("    def:gcd a := s, b := w, from 4, 32\n    reads the number whose square is s".to_string()), "    reads the number whose square is s".to_string()),
            ],
            "the line under it gives no reason",
        ),
        case(
            "give a let a reason that shows another term in the set",
            vec![
                edit("proofs/wiedijk/pythagorean-triples.proof", Some("    def:gcd a := t, b := w, from 4, 29".to_string()), "    def:gcd a := s, b := w, from 4, 32".to_string()),
            ],
            "the reason under let D2 needs gcd(t, w) ∈ ℕ",
        ),
        case(
            "cite in a let's reason a step below the let",
            vec![
                edit("proofs/wiedijk/pythagorean-triples.proof", Some("    def:gcd a := t, b := w, from 4, 29".to_string()), "    def:gcd a := t, b := w, from 29, 55".to_string()),
            ],
            "the reason under let D2 cites 55, which is not above the let",
        ),
        case(
            "say what kind of number a let in a theorem's statement names",
            vec![
                edit("proofs/wiedijk/birthday.proof", Some("  let S be the functions from {1, …, 23} to {1, …, 365}               (D1)\n".to_string()), "  let S = |{1, …, 23}|, a natural number                              (D1)\n    mun:range-size a := 1, b := 23\n".to_string()),
            ],
            "a let in a theorem's statement says no kind of number",
        ),
        case(
            "say what kind of number a define's name is",
            vec![
                edit("proofs/wiedijk/tri.proof", None, TRI.replacen("k(k + 1)/2, for k ∈ ℕ", "1, a natural number", 1).replacen("T(k) :=", "T :=", 1)),
            ],
            "a define says no kind of number",
        ),
        // A function's define says no kind: a line below it says which
        // numbers its values are among (`SYNTAX.md`).
        case(
            "say what kind of number a function's values are at its define",
            vec![
                edit("proofs/wiedijk/wilson.proof", Some("    let f(a) = (aᵖ⁻²) mod p, for a ∈ {2, …, p − 2}                    (D1)\n          requires".to_string()), "    let f(a) = (a^(p − 2)) mod p, an integer, for a ∈ {2, …, p − 2}   (D1)\n          membership\n          requires".to_string()),
            ],
            "let D1 says a kind of number of a function; a function's define says none",
        ),
        case(
            "give a let's name with :=",
            vec![
                edit("proofs/wiedijk/cantor.proof", Some("let B = {x ∈ A : x ∉ f(x)}".to_string()), "let B := {x ∈ A : x ∉ f(x)}".to_string()),
            ],
            "a let names with `=`",
        ),
        case(
            "define inside a proof a name the file defines outside it",
            vec![
                edit("proofs/wiedijk/cantor.proof", Some("theorem cantor\n".to_string()), "define B := {1}                                                    (D9)\n       reads the set holding 1\n\ntheorem cantor\n".to_string()),
            ],
            "B is already defined outside theorem cantor",
        ),
        case(
            "use a definition above the line that defines it",
            vec![
                edit("proofs/wiedijk/tri.proof", None, "define T(k) := k(k + 1)/2, for k ∈ ℕ                                  (D1)\n       reads the k-th triangular number\n\ntheorem tri-one\n  then T(1) = 1 + U(0)\n\n1.  T(1) = 1\n    calculation\n      T(1) = 1(1 + 1)/2        D1\n           = 1                 arithmetic\n\ndefine U(k) := k, for k ∈ ℕ                                          (D2)\n       reads k itself\n".to_string()),
            ],
            "U is defined at line 12, below theorem tri-one; a definition is used only below where it is written",
        ),
        // A plain name above its define parses, as a letter nobody introduced.
        case(
            "use a plain definition above the line that defines it",
            vec![
                edit("proofs/wiedijk/early.proof", None, "theorem early-use\n  then c = 5\n\n1.  c = 5\n    arithmetic\n\ndefine c := 5                                                         (D1)\n       reads five\n".to_string()),
            ],
            "c is defined at line 7, below theorem early-use",
        ),
        // A define of two arguments gives each one's domain in the order
        // the brackets name them (`SYNTAX.md`).
        case(
            "a define of two whose domains are out of order",
            vec![
                edit("proofs/wiedijk/geometric-series.proof", Some("for a ∈ ℝ, n ∈ ℕ₀".to_string()), "for n ∈ ℕ₀, a ∈ ℝ".to_string()),
            ],
            "define G(a, n) gives the domain of n",
        ),
        // A theorem whose header lets a function, and a set by it, is cited of
        // that function and no other, its set written out with the function in
        // it: of a function on pairs at a point z, as the map it is.
        case(
            "cite a theorem of a function on pairs for another function",
            vec![edit(
                HEADER_DEFINES_FILE,
                Some("let w(y, x) = 5·y − 3·x, for (y, x) ∈ ℤ × ℤ                           (D1)".to_string()),
                "let w(y, x) = 5·y − 2·x, for (y, x) ∈ ℤ × ℤ                           (D1)".to_string(),
            )],
            "claims something that thm:a-part-cut-by-a-function-on-pairs does not conclude",
        ),
        case(
            "cite a theorem of a function for another function",
            vec![edit(
                HEADER_DEFINES_FILE,
                Some("let w(y) = 5·y, for y ∈ Y                                             (D1)".to_string()),
                "let w(y) = 4·y, for y ∈ Y                                             (D1)".to_string(),
            )],
            "claims something that thm:a-part-cut-by-a-function does not conclude",
        ),
        case(
            "cite a theorem of a set a file's define cuts for any set",
            vec![edit("proofs/zz/file-define.proof", None, FILE_DEFINE.to_string())],
            "claims something that thm:cut-by-a-file-define does not conclude",
        ),
        case(
            "cite a theorem whose header defines nine names, each from the one before, for another first name",
            vec![edit("proofs/zz/chain.proof", None, CHAIN.to_string())],
            "step 1 claims something that thm:chain does not conclude",
        ),
        case(
            "cite a theorem of a recursion for one whose step is another number under the same name",
            vec![edit("proofs/zz/steps.proof", None, STEPS.to_string())],
            "there a(0) is 5, and D2 here makes it 7",
        ),
        case(
            "cite a theorem whose there-is binds the letter its define names as if they were one",
            vec![edit("proofs/zz/caught.proof", None, CAUGHT.to_string())],
            "step 1 claims something that thm:next-one does not conclude",
        ),
        case(
            "cite a theorem of a function for the same rule on a smaller domain",
            vec![edit("proofs/zz/narrower.proof", None, NARROWER.to_string())],
            "which is stated of f on ℤ, and g here is on {1, 2}",
        ),
        case(
            "cite a theorem of a function on pairs for the same rule on a smaller domain",
            vec![edit("proofs/zz/narrower-pairs.proof", None, NARROWER_PAIRS.to_string())],
            "step 1 claims something that thm:on-pairs does not conclude",
        ),
        case(
            "claim a function on a larger domain than the define cited gives",
            vec![edit("proofs/zz/wider.proof", None, WIDER.to_string())],
            "step 1 claims a function on another domain than its define gives: D1 gives g on {1, 2}",
        ),
        // A function on pairs (`SYNTAX.md`): its set a product, its two
        // coordinates named once each, and each value in its own set.
        case(
            "define a function on pairs over a set that is no product",
            vec![edit("proofs/zz/pair-define.proof", None, "theorem pair-define\n  let X ⊆ ℤ                                                           (H1)\n  let v(x, y) = 5·x − 3·y, for (x, y) ∈ X   (D1)\n         reads the height of a point above a line\n  then v(2, 1) = 7\n\n1.  v(2, 1) = 7\n    calculation\n      v(2, 1) = 5·2 − 3·1      D1\n              = 7              arithmetic\n".to_string())],
            "a pair runs over a product of two sets, X × Y, and X is none",
        ),
        case(
            "define a function on pairs naming both coordinates one letter",
            vec![edit("proofs/zz/pair-define.proof", None, "theorem pair-define\n  let X ⊆ ℤ                                                           (H1)\n  let v(x, x) = 5·x − 3·y, for (x, x) ∈ X × X   (D1)\n         reads the height of a point above a line\n  then v(2, 1) = 7\n\n1.  v(2, 1) = 7\n    calculation\n      v(2, 1) = 5·2 − 3·1      D1\n              = 7              arithmetic\n".to_string())],
            "names both coordinates x",
        ),
        case(
            "define a function on pairs naming the coordinates in another order",
            vec![edit("proofs/zz/pair-define.proof", None, "theorem pair-define\n  let X ⊆ ℤ                                                           (H1)\n  let v(x, y) = 5·x − 3·y, for (y, x) ∈ X × X   (D1)\n         reads the height of a point above a line\n  then v(2, 1) = 7\n\n1.  v(2, 1) = 7\n    calculation\n      v(2, 1) = 5·2 − 3·1      D1\n              = 7              arithmetic\n".to_string())],
            "gives the domain of (y, x)",
        ),
        case(
            "apply a function on pairs outside its set",
            vec![edit("proofs/zz/pair-define.proof", None, "theorem pair-define\n  let X ⊆ ℤ                                                           (H1)\n  let v(x, y) = 5·x − 3·y, for (x, y) ∈ X × ℤ   (D1)\n         reads the height of a point above a line\n  then v(2, 1) = 7\n\n1.  v(2, 1) = 7\n    calculation\n      v(2, 1) = 5·2 − 3·1      D1\n              = 7              arithmetic\n".to_string())],
            "cites D1 at 2, so it needs 2 ∈ X",
        ),
        case(
            "define a function whose values are statements",
            vec![edit(
                "proofs/zz/define-statement.proof",
                None,
                "theorem define-statement\n  let a ∈ ℝ                                                           (H1)\n  then a = a\n\n  let Q(x) = x < 1, for x ∈ ℝ                                         (D1)\n      reads a statement of x\n\n1.  a = a\n    algebra\n".to_string(),
            )],
            "define D1 says each value of Q is x < 1, a statement, and a define names a thing",
        ),
        case(
            "say a define gives its function on a domain it does not write",
            vec![edit(
                "proofs/zz/define-domain.proof",
                None,
                "import mundane theorem    stdlib/functions/function-into\n\ndefine f(n) := n, for n ∈ ℕ                                           (D1)\n       reads each natural number, as a rational\n\ntheorem define-domain\n  assume for all n ∈ ℤ, f(n) ∈ ℚ                                      (H1)\n  then f : ℤ → ℚ\n\n1.  f : ℤ → ℚ\n    mun:function-into, from H1\n    requires f is a function on ℤ: from D1\n".to_string(),
            )],
            "from D1 does not give f is a function on ℤ: D1 gives f on ℕ",
        ),
        case(
            "substitute from a define an equation it does not say",
            vec![edit(
                "proofs/zz/substitute-define.proof",
                None,
                "theorem substitute-define\n  let x ∈ ℝ                                                           (H1)\n  let y = x + 1                                                       (D1)\n      reads one more than x\n  assume x > 0                                                        (H2)\n  then y > 0\n\n1.  y > 0\n    substitute x = y (D1) into H2\n".to_string(),
            )],
            "step 1 takes x = y from D1, which does not say it",
        ),
        case(
            "let a kind be shown from a line that does not give it",
            vec![edit(
                "proofs/zz/let-from.proof",
                None,
                "theorem let-from\n  let N ∈ ℤ                                                           (H1)\n  assume N = 1                                                        (H2)\n  then N/2 ∈ ℤ\n\nlet k = N/2, an integer                                               (D1)\n    from H2\n    reads half of N\n\n1.  k = N/2\n    D1\n\n2.  k ∈ ℤ\n    join D1\n\n3.  N/2 ∈ ℤ\n    substitute k = N/2 (line 1) into line 2\n".to_string(),
            )],
            "from H2 does not reach N/2 ∈ ℤ, which this line claims it supplies",
        ),
        case(
            "let a kind be shown by arithmetic that finds it false",
            vec![edit(
                "proofs/zz/let-arithmetic.proof",
                None,
                "theorem let-arithmetic\n  then 3/2 ∈ ℤ\n\nlet k = 3/2, an integer                                               (D1)\n    arithmetic\n    reads three halves\n\n1.  k = 3/2\n    D1\n\n2.  k ∈ ℤ\n    join D1\n\n3.  3/2 ∈ ℤ\n    substitute k = 3/2 (line 1) into line 2\n".to_string(),
            )],
            "the reason under let D1 does not show 3/2 ∈ ℤ: let D1 claims 3/2 ∈ ℤ, which is false",
        ),
        // A let's reason naming any method is checked as the step it would
        // be, transitivity among them: N = 1 alone gives N = 1.
        case(
            "let a kind be shown by a chain that does not give it",
            vec![edit(
                "proofs/zz/let-transitivity.proof",
                None,
                "theorem let-transitivity\n  let N ∈ ℤ                                                           (H1)\n  assume N = 1                                                        (H2)\n  then N/2 ∈ ℤ\n\nlet k = N/2, an integer                                               (D1)\n    transitivity, from H2\n    reads half of N\n\n1.  k = N/2\n    D1\n\n2.  k ∈ ℤ\n    join D1\n\n3.  N/2 ∈ ℤ\n    substitute k = N/2 (line 1) into line 2\n".to_string(),
            )],
            "the reason under let D1 does not show N/2 ∈ ℤ: let D1 claims N/2 ∈ ℤ, and the chain it cites gives N = 1",
        ),
        // A let's reason is one line, which introduces no letter.
        case(
            "let a kind be shown by obtain",
            vec![edit(
                "proofs/zz/let-obtain.proof",
                None,
                "theorem let-obtain\n  let N ∈ ℤ                                                           (H1)\n  assume N = 1                                                        (H2)\n  then N/2 ∈ ℤ\n\nlet k = N/2, an integer                                               (D1)\n    obtain c from H2\n    reads half of N\n\n1.  k = N/2\n    D1\n\n2.  k ∈ ℤ\n    join D1\n\n3.  N/2 ∈ ℤ\n    substitute k = N/2 (line 1) into line 2\n".to_string(),
            )],
            "the reason under let D1 names obtain, which introduces letters, and one line introduces none; prove it as a step and cite it",
        ),
        // A let's rule shows each condition it asks, as a step's claim does,
        // over a function's domain.
        case(
            "a let's rule divides by what nothing says is not zero",
            vec![edit(
                "proofs/zz/let-divides.proof",
                None,
                "theorem let-divides\n  let n ∈ ℕ                                                           (H1)\n  then 1 ∈ ℝ\n\nlet g(x) = 1/(x − 1), for x ∈ ℝ                                      (D1)\n       reads the probe\n\n1.  1 ∈ ℝ\n    membership\n".to_string(),
            )],
            "let D1 writes 1 / (x − 1), which asks x − 1 ≠ 0, and nothing it cites or requires says so",
        ),
        case(
            "a step writing a define outside its domain, without citing it",
            vec![edit(
                "proofs/zz/writes-outside.proof",
                None,
                "theorem writes-outside\n  let n ∈ ℤ                                                           (H1)\n  then n = n\n\nlet g(k) = k + 1, for k ∈ ℕ                                          (D1)\n       reads one more than k\n\n1.  g(n) = g(n)\n    algebra\n\n2.  n = n\n    algebra\n".to_string(),
            )],
            "step 1 writes D1 at n, so it needs n ∈ ℕ, and nothing it cites or requires says it",
        ),
        // A term built of a letter the line binds is asked too: the binder
        // says where j lies, and nothing of K − j.
        case(
            "a step writing a define at a term of a letter it binds, outside its domain",
            vec![edit(
                "proofs/zz/writes-at-bound.proof",
                None,
                "theorem writes-at-bound\n  let K ∈ ℕ                                                           (H1)\n  then K = K\n\nlet g(k) = k + 1, for k ∈ ℕ                                          (D1)\n       reads one more than k\n\n1.  For all j ∈ ℕ₀, g(K − j) = g(K − j).\n    algebra\n\n2.  K = K\n    algebra\n".to_string(),
            )],
            "step 1 writes D1 at K − j, whose letter the line binds, so it needs K − j ∈ ℕ, and neither the binder nor a line in scope says it",
        ),
        case(
            "the line saying where a define is read at a bound letter's term, left out",
            vec![edit(
                "tests/elaborator/a-define-at-a-letter-the-claim-binds.proof",
                Some("    requires for all j ∈ ℕ₀, K + j ∈ ℕ: mun:nat-plus-nat0\n".to_string()),
                String::new(),
            )],
            "step 1 writes D1 at K + j, whose letter the line binds, so it needs K + j ∈ ℕ, and neither the binder nor a line in scope says it",
        ),
        // A substitute's rows are read as steps: a row writing g(n) asks
        // n of g's domain as a claim does.
        case(
            "a substitute row writing a define outside its domain",
            vec![edit(
                "proofs/zz/writes-in-a-row.proof",
                None,
                "theorem writes-in-a-row\n  let n ∈ ℤ                                                           (H1)\n  then n + 1 = n + 1\n\nlet g(k) = k + 1, for k ∈ ℕ                                          (D1)\n       reads one more than k\n\n1.  n + 1 = n + 1\n    algebra\n\n2.  n + 1 = n + 1\n    substitute\n      n + 1 = n + 1                      1\n      n + 1 = g(n) − g(n) + n + 1        algebra\n      n + 1 = n + 1                      algebra\n".to_string(),
            )],
            "step 2 writes D1 at n, so it needs n ∈ ℕ, and nothing it cites or requires says it",
        ),
        case(
            "a let's requires line no condition of its rule asks for",
            vec![edit(
                "proofs/zz/let-idle.proof",
                None,
                "theorem let-idle\n  let n ∈ ℕ                                                           (H1)\n  then 1 ∈ ℝ\n\n1.  n > 0\n    inequalities, from H1\n\nlet c = n + 1                                                         (D1)\n       requires n > 0: from 1\n       reads the probe\n\n2.  1 ∈ ℝ\n    membership\n".to_string(),
            )],
            "the requires line of let D1 says n > 0, and the let neither uses nor asks for it",
        ),
        // A define with an argument is a function, and a function is defined
        // somewhere: its rule alone says what it does and not where.
        case(
            "define a function and give no domain",
            vec![
                edit("proofs/wiedijk/cantor.proof", Some("let B = {x ∈ A : x ∉ f(x)}".to_string()), "let B(y) = {x ∈ A : x ∉ f(x)}".to_string()),
            ],
            "says no domain",
        ),
        case(
            "give a domain to a define that takes no argument",
            vec![
                edit("proofs/wiedijk/cantor.proof", Some("let B = {x ∈ A : x ∉ f(x)}".to_string()), "let B = {x ∈ A : x ∉ f(x)}, for y ∈ A".to_string()),
            ],
            "gives a domain and takes no argument",
        ),
        case(
            "define a name and never say what it means",
            vec![
                edit("proofs/wiedijk/cantor.proof", Some("       reads the members of A that their own image leaves out\n".to_string()), "".to_string()),
            ],
            "carries no `reads` line",
        ),
        // A requires line citing a define is the step it would be, and has
        // each argument in its domain as a step does: c(j, y) is defined for
        // y ∈ V, which 1.2.1 says.
        case(
            "cite a define in a requires line without its argument's domain",
            vec![
                edit("tests/elaborator/induction-under-a-condition.proof", Some("requires c(j, y) ∈ ℕ₀: mun:count-nat0 k := j, from D1, 1.2.1\n".to_string()), "requires c(j, y) ∈ ℕ₀: mun:count-nat0 k := j, from D1\n".to_string()),
            ],
            "cites D1 at y, so it needs y ∈ V, and nothing it cites or the requires lines above it say it",
        ),
        // A step citing a define by cases says which case it is in, by a line
        // giving the condition or its negation, and claims that case's value.
        case(
            "cite a define by cases for the other case's value",
            vec![
                edit("proofs/wiedijk/schroeder-bernstein.proof", Some("    3.6.  h(t) = g⁻¹(t)\n".to_string()), "    3.6.  h(t) = f(t)\n".to_string()),
            ],
            "step 3.6 cites D2 and claims a value it does not give",
        ),
        case(
            "cite a define by cases from no line saying the case",
            vec![
                edit("proofs/wiedijk/schroeder-bernstein.proof", Some("          D2, from 3.1\n".to_string()), "          D2, from K1\n".to_string()),
            ],
            "no line it cites says whether a case's condition holds",
        ),
        case(
            "cite a define for a claim that does not name it",
            vec![
                edit("proofs/wiedijk/schroeder-bernstein.proof", Some("    3.6.  h(t) = g⁻¹(t)\n".to_string()), "    3.6.  g⁻¹(t) = g⁻¹(t)\n".to_string()),
            ],
            "step 3.6 cites D2 and its claim never names h",
        ),
        // A defined name is the term it names only where the step cites the
        // define (`SYNTAX.md`). Without D2 cited, x₁ ∈ ℝ is said of x₁, and
        // min-real concludes it only of min(b, c + δ/2).
        case(
            "lean on a define the line does not cite",
            vec![
                edit("proofs/wiedijk/konigsberg.proof", Some("requires S ⊆ {1, …, n}: mun:set-builder-subset, from D1\n".to_string()), "requires S ⊆ {1, …, n}: mun:set-builder-subset\n".to_string()),
            ],
            "the requires line of step 9 needs something that mun:set-builder-subset does not conclude",
        ),
        // So is a define from outside the theorem, here one imported: C(1)
        // is C applied, and tri-one concludes it of T's rule only where the
        // step cites C's define.
        case(
            "lean on an imported define the step does not cite",
            vec![
                edit("proofs/wiedijk/tri.proof", None, TRI.to_string()),
                edit(
                    "proofs/wiedijk/tri-use.proof",
                    None,
                    "import theorem proofs/wiedijk/tri/tri-one\nimport definition proofs/wiedijk/tri/T as C (D1)\n\ntheorem use-one\n  then C(1) = 1\n\n1.  C(1) = 1\n    thm:tri-one\n".to_string(),
                ),
            ],
            "step 1 claims something that thm:tri-one does not conclude",
        ),
        // A define by recursion gives each name a value at 0 and a rule at the
        // step, the rule naming the sequences only at k, and a citation of it
        // says which case it is in and that the index is one the rule covers.
        case(
            "define a sequence with no value at 0",
            vec![
                edit("proofs/wiedijk/euclid.proof", Some("let a(0) = M,  b(0) = N,".to_string()), "let a(0) = M,".to_string()),
            ],
            "b has no value at 0",
        ),
        case(
            "give a sequence a second value at 1",
            vec![
                edit("proofs/wiedijk/euclid.proof", Some("let a(0) = M,  b(0) = N,".to_string()), "let a(0) = M,  b(0) = N,  b(1) = N,".to_string()),
            ],
            "b is given twice at 1, by b(1) and by b(k + 1)",
        ),
        case(
            "write a step rule that names the value it defines",
            vec![
                edit("proofs/wiedijk/euclid.proof", Some("  a(k + 1) = a(k)             if b(k) = 0".to_string()), "  a(k + 1) = a(k + 1)         if b(k) = 0".to_string()),
            ],
            "the rule for a(k + 1) names a(k + 1), which is not below a(k + 1)",
        ),
        // The rules of a recursion of several arguments: each head writes
        // a numeral, its letter plus a numeral, or its letter, in the
        // `for` clause's order; a parameter is one letter throughout; an
        // index runs over ℕ₀ or ℕ; and a call is below its head.
        case(
            "write a parameter as another letter in one rule",
            vec![
                edit("tests/elaborator/recursions-of-several-arguments.proof", Some("P(x, k + 1) = P(x, k)·x".to_string()), "P(z, k + 1) = P(z, k)·z".to_string()),
            ],
            "P(z, k + 1) writes z where the `for` clause names x",
        ),
        case(
            "take a recursion's rules by an index over the integers",
            vec![
                edit("tests/elaborator/recursions-of-several-arguments.proof", Some("F(k + 2) = F(k + 1) + F(k),  for k ∈ ℕ₀".to_string()), "F(k + 2) = F(k + 1) + F(k),  for k ∈ ℤ ".to_string()),
            ],
            "takes its rules by k, which runs over ℕ₀ or ℕ, and not over ℤ",
        ),
        case(
            "leave a combination of indices without a rule",
            vec![
                edit("tests/elaborator/recursions-of-several-arguments.proof", Some("B(n, 0) = 1,  B(0, k + 1) = 0,".to_string()), "B(n, 0) = 1,                ".to_string()),
            ],
            "B has no value at (0, k ≥ 1)",
        ),
        case(
            "give a recursion over ℕ a value at 0",
            vec![
                edit("tests/elaborator/recursions-of-several-arguments.proof", Some("let H(1) = 1,".to_string()), "let H(0) = 1,".to_string()),
            ],
            "H(0) is given where k is 0, which is not in ℕ",
        ),
        case(
            "write a rule's head at its letter less one",
            vec![
                edit("tests/elaborator/recursions-of-several-arguments.proof", Some("F(k + 2) = F(k + 1) + F(k),".to_string()), "F(k − 2) = F(k + 1) + F(k),".to_string()),
            ],
            "F(k − 2) writes k − 2, and a rule's head writes at each argument a numeral, its letter plus a numeral, or its letter alone",
        ),
        case(
            "write a rule's head with fewer arguments than the `for` clause",
            vec![
                edit("tests/elaborator/recursions-of-several-arguments.proof", Some("Q(x, k + 1) = Q(x², k)".to_string()), "Q(k + 1) = Q(x², k)".to_string()),
            ],
            "Q(k + 1) and the `for` clause give different numbers of arguments, 1 and 2",
        ),
        case(
            "call a recursion at an index not below the head's",
            vec![
                edit("tests/elaborator/recursions-of-several-arguments.proof", Some("A(m + 1, 0) = A(m, 1),".to_string()), "A(m + 1, 0) = A(m + 1, 1),".to_string()),
            ],
            "the rule for A(m + 1, 0) names A(m + 1, 1), which is not below A(m + 1, 0)",
        ),
        case(
            "take cases from a disjunction in the other order",
            vec![
                edit("proofs/wiedijk/euclid.proof", Some("    3.4.  b(k) = 0 or b(k) ≠ 0".to_string()), "    3.4.  b(k) ≠ 0 or b(k) = 0".to_string()),
            ],
            "step 3.5 takes its cases from 3.4, which does not claim their assumptions joined by \"or\", in the order the cases take them",
        ),
        // Cases on two lines are every combination of a side of each, the
        // first line's sides varying slowest, and each line claims its own
        // sides joined by "or" in that order.
        case(
            "split on two lines with one combination twice",
            vec![
                edit("proofs/hammack/sum-even-same-parity.proof", Some("    assume y is odd                                                   (C4)".to_string()), "    assume y is even                                                  (C4)".to_string()),
            ],
            "step 3 splits on 1, 2, and its cases do not each assume a side of each line in that order, every combination once, 1's sides varying slowest",
        ),
        case(
            "split on two lines with a case assuming one side",
            vec![
                edit("proofs/hammack/sum-even-same-parity.proof", Some("    assume y is even                                                  (C6)\n".to_string()), String::new()),
            ],
            "step 3 splits on 1, 2, and its cases do not each assume a side of each line in that order, every combination once, 1's sides varying slowest",
        ),
        case(
            "split on two lines, the second's sides in the other order",
            vec![
                edit("proofs/hammack/sum-even-same-parity.proof", Some("2.  y is even or y is odd".to_string()), "2.  y is odd or y is even".to_string()),
            ],
            "step 3 takes its cases from 2, which does not claim their assumptions joined by \"or\", in the order the cases take them",
        ),
        case(
            "give a first value in terms of the index",
            vec![
                edit("proofs/wiedijk/euclid.proof", Some("let a(0) = M,  b(0) = N,".to_string()), "let a(0) = k,  b(0) = N,".to_string()),
            ],
            "names k, which has no value at 0",
        ),
        case(
            "give a first value that does not read",
            vec![
                edit("proofs/wiedijk/euclid.proof", Some("let a(0) = M,  b(0) = N,".to_string()), "let a(0) = M,  b(0) = N +,".to_string()),
            ],
            "define D1: the rule for b(0) does not read: ",
        ),
        // A define's reason is the define's own, and the message names the
        // define, not the step below it.
        case(
            "leave out the line a define's reason builds its kind from",
            vec![
                edit("proofs/setmm/rounding-error.proof", Some("    membership, from 1\n    reads the error".to_string()), "    membership\n    reads the error".to_string()),
            ],
            "⌊A + 1/2⌋ − A ∈ ℝ is not built from what let D1 cites",
        ),
        case(
            "give a first value in terms of a sequence",
            vec![
                edit("proofs/wiedijk/euclid.proof", Some("let a(0) = M,  b(0) = N,".to_string()), "let a(0) = b(0),  b(0) = N,".to_string()),
            ],
            "the rule for a(0) names b(0), which is not below a(0)",
        ),
        // n − 1 for n ∈ ℕ is an integer by what the page says once, and in ℕ₀
        // only by a line saying so.
        case(
            "cite a step rule without saying the index is in ℕ₀",
            vec![
                edit("proofs/wiedijk/reals-uncountable.proof", Some("          D3\n          requires n − 1 ∈ ℕ₀: from 16.1\n".to_string()), "          D3\n".to_string()),
            ],
            "no line it cites says the index is in ℕ₀",
        ),
        case(
            "claim the value of the other case",
            vec![
                edit("proofs/wiedijk/euclid.proof", Some("3.5.1.  a(k + 1) = a(k)".to_string()), "3.5.1.  a(k + 1) = b(k)".to_string()),
            ],
            "step 3.5.1 cites D1 and claims a value it does not give",
        ),
        case(
            "cite a step rule by cases without saying which case",
            vec![
                edit("proofs/wiedijk/euclid.proof", Some("3.5.7.  b(k + 1) = a(k) mod b(k)\n                  D1, from C2".to_string()), "3.5.7.  b(k + 1) = a(k) mod b(k)\n                  D1".to_string()),
            ],
            "says whether a case's condition holds",
        ),
        case(
            "define a sequence by recursion outside any theorem",
            vec![
                edit("proofs/wiedijk/euclid.proof", Some("theorem euclid".to_string()), "define c(0) := 1, c(k + 1) := c(k), for k ∈ ℕ₀                     (D9)\n       reads a constant sequence\n\ntheorem euclid".to_string()),
            ],
            "is written in the theorem that uses it",
        ),
        // A define of a phrase: `define <name>: <phrase> means <meaning>`,
        // the phrase's letters the meaning's free letters, each slot's sort
        // settled by the meaning, written only where defined or imported.
        case(
            "write a phrase define without means",
            vec![
                edit("tests/elaborator/a-phrase-with-and.proof", Some("d is a common divisor of a and b means".to_string()), "d is a common divisor of a and b says".to_string()),
            ],
            "says no `means`",
        ),
        case(
            "open a phrase with no letter it is said of",
            vec![
                edit("tests/elaborator/a-phrase-with-and.proof", Some("d is a common divisor of a and b means".to_string()), "common divisors of a and b means".to_string()),
            ],
            "is not a phrase of the form `<letter> is a …`",
        ),
        case(
            "mark a phrase define mundane",
            vec![
                edit("tests/elaborator/a-phrase-with-and.proof", Some("define common-divisor:".to_string()), "mundane define common-divisor:".to_string()),
            ],
            "a define gives a name its meaning, and a pedantic textbook cites it, so it is never mundane",
        ),
        case(
            "give a phrase a slot its meaning does not use",
            vec![
                edit("tests/elaborator/a-phrase-with-and.proof", Some("       d ∈ ℤ and d divides a and d divides b".to_string()), "       d ∈ ℤ and d divides a".to_string()),
            ],
            "b stands in its phrase, and its meaning does not use it",
        ),
        case(
            "give a phrase a meaning with a letter no slot holds",
            vec![
                edit("tests/elaborator/a-phrase-with-and.proof", Some("       d ∈ ℤ and d divides a and d divides b".to_string()), "       d ∈ ℤ and d divides a and d divides b and d divides c".to_string()),
            ],
            "its meaning writes c, which is no letter of its phrase",
        ),
        case(
            "give a phrase a meaning that says no slot's sort",
            vec![
                edit("tests/elaborator/a-phrase-with-and.proof", Some("       d ∈ ℤ and d divides a and d divides b".to_string()), "       d = a and d = b".to_string()),
            ],
            "its meaning does not say what d is",
        ),
        case(
            "give a phrase define no reads line",
            vec![
                edit("tests/elaborator/a-phrase-with-and.proof", Some("       reads d divides both a and b\n".to_string()), String::new()),
            ],
            "carries no `reads` line",
        ),
        case(
            "write a phrase another notation already writes",
            vec![
                edit("tests/elaborator/a-phrase-with-and.proof", Some("d is a common divisor of a and b means".to_string()), "d is a point means".to_string()),
            ],
            "its phrase is written `_ is a point` as notation is-a-point is",
        ),
        // A phrase two notations write is told apart by what its define says
        // its slots are, so the define says it of each, and two defines of
        // numbers may not share one.
        case(
            "write a phrase another notation writes, not saying what its slots are",
            vec![
                edit("tests/elaborator/a-phrase-with-and.proof", Some("d is a common divisor of a and b means".to_string()), "d is between a and b means".to_string()),
            ],
            "its phrase is written `_ is between _ and _` as notation between is, and its `where` part does not say what d, a and b are",
        ),
        case(
            "write a phrase of numbers another define writes of numbers",
            vec![
                edit("tests/elaborator/a-phrase-with-and.proof", Some("d is a common divisor of a and b means".to_string()), "d is between a and b means".to_string()),
                edit("tests/elaborator/a-phrase-with-and.proof", Some("d divides b                           (D1)".to_string()), "d divides b, where d, a and b are numbers   (D1)".to_string()),
            ],
            "its phrase is written `_ is between _ and _` as notation stdlib/calculus/between-numbers is, and no slot's sort tells the two apart",
        ),
        case(
            "leave the where part off the library's between of numbers",
            vec![
                edit("corpus/stdlib/calculus.proof", Some("(x < ξ and ξ < c),\n       where ξ, c and x are numbers ".to_string()), "(x < ξ and ξ < c) ".to_string()),
            ],
            "define D4: its phrase is written `_ is between _ and _` as notation between is, and its `where` part does not say what ξ, c and x are",
        ),
        // A phrase about a group is said of a group a `let` line introduces,
        // and at the identity its meaning names.
        case(
            "say a phrase about a group of a subgroup",
            vec![
                edit("tests/elaborator/a-phrase-about-a-group.proof", Some("  assume for all g ∈ G, for all n ∈ ℕ, if gⁿ = e then g = e                (H2)\n  then G is torsion-free\n\n1.  G is torsion-free\n".to_string()), "  assume H is a subgroup of G                                         (H3)\n  assume for all g ∈ H, for all n ∈ ℕ, if gⁿ = e then g = e          (H2)\n  then H is torsion-free\n\n1.  H is torsion-free\n".to_string()),
            ],
            "H is torsion-free is said of a group with identity e, and no `let` line of the theorem introduces H as one",
        ),
        case(
            "say a phrase about a group whose identity has another letter",
            vec![
                edit("tests/elaborator/a-phrase-about-a-group.proof", Some("where P is a group with operation · and identity e".to_string()), "where P is a group with operation · and identity c".to_string()),
                edit("tests/elaborator/a-phrase-about-a-group.proof", Some("for all g ∈ P, for all n ∈ ℕ, if gⁿ = e then g = e".to_string()), "for all g ∈ P, for all n ∈ ℕ, if gⁿ = c then g = c".to_string()),
            ],
            "G is torsion-free is said of a group with identity c, and no `let` line of the theorem introduces G as one",
        ),
        case(
            "leave out the `where` part saying a phrase is about a group, so that it is about numbers",
            vec![
                edit("tests/elaborator/a-phrase-about-a-group.proof", Some(",\n       where P is a group with operation · and identity e              (T1)".to_string()), "              (T1)".to_string()),
            ],
            "G: a set of group elements of G where a set of numbers is wanted",
        ),
        // A phrase's `where` part says a slot is a set or a function, a kind
        // and no fact, for a slot its meaning leaves open.
        case(
            "leave out a where part the meaning needs",
            vec![
                edit("tests/elaborator/a-phrase-with-a-where-part.proof", Some(", where W is a set   (D1)".to_string()), "   (D1)".to_string()),
            ],
            "reads as absolute-value or as cardinality, and nothing says what W is",
        ),
        case(
            "name a letter in a where part that is no slot",
            vec![
                edit("tests/elaborator/a-phrase-with-a-where-part.proof", Some("where W is a set   (D1)".to_string()), "where X is a set   (D1)".to_string()),
            ],
            "its `where` part names X, which is no slot of its phrase",
        ),
        case(
            "say a kind a where part does not know",
            vec![
                edit("tests/elaborator/a-phrase-with-a-where-part.proof", Some("a is a function from numbers to numbers".to_string()), "a is a function from sets to numbers".to_string()),
            ],
            "'a is a function from sets to numbers' after `where` is neither",
        ),
        case(
            "name one slot twice in a where part",
            vec![
                edit("tests/elaborator/a-phrase-with-a-where-part.proof", Some("where W is a set   (D1)".to_string()), "where W is a set, W is a set   (D1)".to_string()),
            ],
            "its `where` part names W twice",
        ),
        // Letters side by side are a word unless `«…»` marks them as slots,
        // so the where part then names letters the phrase does not have.
        case(
            "write slots side by side without marking them",
            vec![
                edit("tests/elaborator/a-phrase-with-slots-side-by-side.proof", Some("from «AB» means".to_string()), "from AB means".to_string()),
            ],
            "define equidistant: its `where` part names A, which is no slot of its phrase",
        ),
        case(
            "mark one letter as slots side by side",
            vec![
                edit("tests/elaborator/a-phrase-with-slots-side-by-side.proof", Some("from «AB» means".to_string()), "from «A» means".to_string()),
            ],
            "define equidistant: '«A»' in its phrase is neither a word",
        ),
        case(
            "name one slot twice in a list of points",
            vec![
                edit("tests/elaborator/a-phrase-with-slots-side-by-side.proof", Some("where M, A and B are points".to_string()), "where M, A and M are points".to_string()),
            ],
            "define equidistant: its `where` part names M twice",
        ),
        // A `commutes` line is held to its meaning: |AM| = 2·|MB| with A and
        // B swapped says something else.
        case(
            "say two slots commute where the meaning swapped differs",
            vec![
                edit("tests/elaborator/a-phrase-whose-slots-commute.proof", Some("means |AM| = |BM|,".to_string()), "means |AM| = 2·|BM|,".to_string()),
            ],
            "define D2: its `commutes` line says A and B stand in no order, and its meaning with them swapped says something else",
        ),
        case(
            "name a letter that is no slot in a commutes line",
            vec![
                edit("tests/elaborator/a-phrase-whose-slots-commute.proof", Some("       reads M is as far from A as from B\n       commutes A and B".to_string()), "       reads M is as far from A as from B\n       commutes A and C".to_string()),
            ],
            "define D2: its `commutes` line says `A and C`, where it names two different slots of its phrase",
        ),
        // |AM| is a distance only of points, and the meaning says nothing
        // else of A and M.
        case(
            "leave out the where part saying the slots are points",
            vec![
                edit("tests/elaborator/a-phrase-with-slots-side-by-side.proof", Some("= |MB|,\n       where M, A and B are points".to_string()), "= |MB|".to_string()),
            ],
            "Nothing says what M, A and B are; a `where` part may say it",
        ),
        case(
            "say in a where part what the meaning already says",
            vec![
                edit("tests/elaborator/a-phrase-with-a-where-part.proof", Some("       n ≤ |W| and for all Y ⊆ W".to_string()), "       W ⊆ ℕ and n ≤ |W| and for all Y ⊆ W".to_string()),
            ],
            "its `where` part says what W is, which its meaning already says",
        ),
        // The type the citation binds is asked of a line, and one giving
        // another define's type, or another type, does not give it.
        case(
            "give the type of a define the citation does not bind",
            vec![
                edit("proofs/wiedijk/binomial.proof", Some("    mun:sum-real a := 0, b := m\n    requires t : {0, …, m} → ℝ: from 2\n".to_string()), "    mun:sum-real a := 0, b := m\n    requires p : {0, …, m + 1} → ℝ: from 4\n".to_string()),
            ],
            "cites mun:sum-real, which asks for t : {0, …, m} → ℝ, and nothing it cites or requires says it",
        ),
        case(
            "give a bound define a type other than the item asks",
            vec![
                edit("proofs/wiedijk/binomial.proof", Some("    mun:sum-real a := 0, b := m\n    requires t : {0, …, m} → ℝ: from 2\n".to_string()), "    mun:sum-real a := 0, b := m\n    requires t : ℕ → ℝ: from 2\n".to_string()),
            ],
            "from 2 does not reach t : ℕ → ℝ, which this line claims it supplies",
        ),
        // A define used for what it is has its argument in its domain: c(j, y)
        // is defined for y ∈ V, which no line introduces y in.
        case(
            "unfold c(0, y) without saying y ∈ V",
            vec![
                edit("tests/elaborator/induction-under-a-condition.proof", Some("                  D1\n                  requires y ∈ V: from 1.1.1\n".to_string()), "                  D1\n".to_string()),
            ],
            "step 1.1.2 cites D1 at y, so it needs y ∈ V, and nothing it cites or requires says it",
        ),
        // So has one a calculation applies between its ends alone: q(r² − t²)
        // of `= q(r² − t²)  D2`, for q on [0, r²].
        case(
            "evaluate q at a chain's middle term without saying r² − t² ∈ [0, r²]",
            vec![
                edit("proofs/wiedijk/circle-area.proof", Some("          requires r² − t² ∈ [0, r²]: lem:under-the-root, from K6\n".to_string()), "".to_string()),
            ],
            "step 21.2 cites D3 at r² − t², so it needs r² − t² ∈ [0, r²], and nothing it cites or requires says it",
        ),
        // A recursion's domain is its index: N((n − 1) + 1) asks n − 1.
        case(
            "unfold N((n − 1) + 1) without saying n − 1 ∈ ℕ₀",
            vec![
                edit("proofs/wiedijk/reals-uncountable.proof", Some("          D3\n          requires n − 1 ∈ ℕ₀: from 16.1\n".to_string()), "          D3\n".to_string()),
            ],
            "step 16.2 cites D3 at n − 1 + 1, so it needs n − 1 ∈ ℕ₀, and nothing it cites or requires says it",
        ),
        // A define's name is not a letter introduced in a number system:
        // that d is real rests on real-closure, and multiply-le asks it.
        case(
            "leave out a define's membership where an item asks it",
            vec![
                edit("proofs/setmm/limit-lemmas.proof", Some("let d = |C| + 1, a real number                                        (D1)\n    mun:real-closure x := |C|, y := 1\n".to_string()), "let d = |C| + 1                                                       (D1)\n".to_string()),
            ],
            "step 6 cites mun:multiply-le, which asks for",
        ),
        // A step citing a define is the define at its values: one equation,
        // or that its name is a function on a set.
        case(
            "a step citing a define for another function on a set",
            vec![
                edit("proofs/wiedijk/binomial.proof", Some("    9.1.  t(k) = C(m, k)·xᵐ⁻ᵏ·yᵏ\n          D1, from J".to_string()), "    9.1.  p is a function on {0, …, m}\n          D1, from J".to_string()),
            ],
            "and claims that something other than t is a function on a set",
        ),
        case(
            "a step citing a define for no equation",
            vec![
                edit("proofs/wiedijk/binomial.proof", Some("    9.1.  t(k) = C(m, k)·xᵐ⁻ᵏ·yᵏ\n          D1, from J".to_string()), "    9.1.  t(k) ≠ C(m, k)·x^(m − k)·y^k\n          D1, from J".to_string()),
            ],
            "step 9.1 cites D1 and claims no one equation",
        ),
        case(
            "a define with no reads line",
            vec![
                edit("proofs/wiedijk/geometric-series.proof", Some("       reads the geometric series: the powers of a, from a⁰ up to aⁿ\n".to_string()), String::new()),
            ],
            "carries no `reads` line",
        ),
        // A define names a thing, and a name the theorem has not given.
        case(
            "define a name as a statement",
            vec![edit(
                "proofs/wiedijk/planted.proof",
                None,
                "theorem planted\n  let x ∈ ℝ    (H1)\n  then x = x\n\nlet P = x > 0    (D1)\n    reads x is positive\n\n1.  x = x\n    algebra\n".to_string(),
            )],
            "define D1 says P is x > 0, a statement, and a define names a thing: a number, a set or a map",
        ),
        case(
            "define a letter the theorem already introduces",
            vec![edit(
                "proofs/wiedijk/planted.proof",
                None,
                "theorem planted\n  let x ∈ ℝ    (H1)\n  then x = x\n\nlet x = 1, a real number    (D1)\n    arithmetic\n    reads one\n\n1.  x = x\n    algebra\n".to_string(),
            )],
            "define D1 names x, which theorem planted already introduces",
        ),
        // A let's kind is shown by its reason, a method's as an item's.
        case(
            "a let whose method reason does not show its kind",
            vec![edit(
                "proofs/wiedijk/planted.proof",
                None,
                "theorem planted\n  let x ∈ ℝ    (H1)\n  then x = x\n\nlet m = 2·x, a natural number    (D1)\n    membership\n    reads twice x\n\n1.  x = x\n    algebra\n".to_string(),
            )],
            "the reason under let D1 does not show 2·x ∈ ℕ",
        ),
        // b(i) is real because of what b is, and a step that uses what a
        // define says cites it (`SYNTAX.md`). Without the define b stays a
        // name, and nothing the step cites says b(i) is real.
        case(
            "membership of a defined function's value without citing its define",
            vec![edit(
                "proofs/wiedijk/erdos-szekeres.proof",
                Some("    membership, from D3\n    requires a(i) ∈ ℝ: from H4\n".to_string()),
                "    membership\n    requires a(i) ∈ ℝ: from H4\n".to_string(),
            )],
            "is not built from what step 2 cites",
        ),
        // The statement is read before the proof, so a name only the proof
        // defines is no name there.
        case(
            "state a theorem of a name only its proof defines",
            vec![edit(
                "tests/elaborator/a-define-filling-a-cited-function.proof",
                Some("  let t(j) = j + 1, for j ∈ ℕ                                         (D1)\n         reads one more\n  then t(1) = 1 + 1\n".to_string()),
                "  then t(1) = 1 + 1\n\nlet t(j) = j + 1, for j ∈ ℕ                                           (D1)\n    reads one more\n".to_string(),
            )],
            "theorem a-define-filling-a-cited-function states t, which only its proof defines",
        ),
        // A theorem stated over a sequence by recursion is about that
        // sequence: a proof whose sequence of the name adds 2 does not have
        // what the cited theorem says of one that adds 1.
        case(
            "cite a theorem over another recursion of the same name",
            vec![edit(
                "tests/elaborator/citing-a-theorem-over-a-header-recursion.proof",
                Some("F(n + 1) = F(n) + 1,".to_string()),
                "F(n + 1) = F(n) + 2,".to_string(),
            )],
            "step 1 cites thm:counted-to-one, which is stated over F, defined by recursion there; there F(n + 1) is F(n) + 1, and D1 here says it is F(n) + 2",
        ),
        // The cited recursion with the citation's letters put in: M := N
        // makes its value at 0 N, and this proof's starts at N + 1.
        case(
            "cite a theorem over a recursion that starts elsewhere once its letters are put in",
            vec![edit(
                "tests/elaborator/citing-a-theorem-over-a-header-recursion.proof",
                Some("let F(0) = N,".to_string()),
                "let F(0) = N + 1,".to_string(),
            )],
            "there F(0) is N, and D1 here says it is N + 1",
        ),
        // Nothing says what a sequence by recursion's values are, so a sum of
        // their squares asks a line saying it at every point.
        case(
            "cite a sum's item over a compound of a recursion no line types",
            vec![edit(
                "tests/elaborator/a-sum-over-a-compound-of-a-defined-function.proof",
                Some("    mun:sum-single a := 1, from H1\n".to_string()),
                "    mun:sum-single a := 1\n".to_string(),
            )],
            "step 1 cites mun:sum-single, which asks that every term F(j)² is in ℝ, and it is no number by what the page says once",
        ),
        // The sequence itself, untyped, is told where its values are said.
        case(
            "cite a sum's item over a recursion no line types",
            vec![edit(
                "tests/elaborator/a-sum-over-a-compound-of-a-defined-function.proof",
                Some("    requires for all k ∈ {1, …, 1}, F(k) ∈ ℝ: from H1\n".to_string()),
                String::new(),
            )],
            "a requires line says it, as for all k ∈ {1, …, 1}, F(k) ∈ ℝ, from a line saying the values on a set holding {1, …, 1}",
        ),
        // On the define's own domain, a line saying the values gives the
        // type only with the define that makes b a function there: line 2
        // says b(i) ∈ ℝ on {1, …, N}, and D3 that b has no input outside it.
        case(
            "a defined function's type from its values without its define",
            vec![edit(
                "proofs/wiedijk/erdos-szekeres.proof",
                Some("obtain M: lem:longest-runs c := b, r := s, from 3, 4".to_string()),
                "obtain M: lem:longest-runs c := b, r := s, from 2, 4".to_string(),
            )],
            "step 6 cites lem:longest-runs, which asks for b : {1, …, N} → ℝ; a line saying the values gives it only with D3, which makes b a function on {1, …, N}, cited too",
        ),
        // A cited recursion is the citing proof's only with the same names in
        // the same order: the state is a pair in that order, and another
        // order is another term.
        case(
            "cite a theorem over two sequences named the other way round",
            vec![edit(
                "tests/elaborator/recursion-shapes-cited.proof",
                Some("  let F(0) = 0,  G(0) = 1,\n      F(n + 1) = G(n),  G(n + 1) = F(n) + G(n),  for n ∈ ℕ₀           (D1)\n".to_string()),
                "  let G(0) = 1,  F(0) = 0,\n      G(n + 1) = F(n) + G(n),  F(n + 1) = G(n),  for n ∈ ℕ₀           (D1)\n".to_string(),
            )],
            "D1 here gives G, F, and the theorem's define gives F, G",
        ),
        // A rule is the term it builds, as written: commuted, or with an
        // identity element added, it is another recursion.
        case(
            "cite a theorem over a recursion whose rule is written the other way",
            vec![edit(
                "tests/elaborator/recursion-shapes-cited.proof",
                Some("T(j + 1) = T(j) + (j + 1),".to_string()),
                "T(j + 1) = (j + 1) + T(j),".to_string(),
            )],
            "there T(j + 1) is T(j) + (j + 1), and D1 here says it is (j + 1) + T(j)",
        ),
        case(
            "cite a theorem over a recursion whose rule adds a zero",
            vec![edit(
                "tests/elaborator/recursion-shapes-cited.proof",
                Some("T(j + 1) = T(j) + (j + 1),".to_string()),
                "T(j + 1) = T(j) + (j + 1) + 0,".to_string(),
            )],
            "there T(j + 1) is T(j) + (j + 1), and D1 here says it is T(j) + (j + 1) + 0",
        ),
        // A requires line under a let's reason is checked as one under a
        // step: it does work for the reason, which the distance from A to C
        // does not.
        case(
            "a requires line under a let's reason that the reason does not use",
            vec![edit(
                "tests/elaborator/a-naming-let-with-a-requires-line.proof",
                Some("def:sqrt x := |AB|, from 1\n".to_string()),
                "def:sqrt x := |AB|, from 1\n    requires |AC| ≥ 0: mun:distance-nonneg P := A, Q := C\n".to_string(),
            )],
            "the requires line of let D1 says |AC| ≥ 0, and neither def:sqrt nor the let's other lines ask for it",
        ),
        case(
            "a let's reason without the requires lines its item asks for",
            vec![edit(
                "tests/elaborator/a-naming-let-with-a-requires-line.proof",
                Some("    requires √|AB| ∈ ℝ and √|AB| ≥ 0: def:sqrt x := |AB|, from 1\n".to_string()),
                String::new(),
            )],
            "the reason under let D1 cites def:sqrt, which asks for √|AB| ∈ ℝ; √|AB| ≥ 0, and what it cites does not supply them",
        ),
        // A let's requires line answers to the item it cites as a step's
        // does: the root of |AB| asks that |AB| is at least 0, which line 1
        // says.
        case(
            "a requires line under a let citing an item without a fact it asks for",
            vec![edit(
                "tests/elaborator/a-naming-let-with-a-requires-line.proof",
                Some("def:sqrt x := |AB|, from 1\n".to_string()),
                "def:sqrt x := |AB|\n".to_string(),
            )],
            "the requires line of let D1 cites def:sqrt, which asks for |AB| ≥ 0, and what it cites does not supply it",
        ),
        // The let's requires lines are its own, and rest on nothing below
        // it, the let included.
        case(
            "a requires line under a let citing the let",
            vec![edit(
                "tests/elaborator/a-naming-let-with-a-requires-line.proof",
                Some("    def:sqrt x := √|AB|\n".to_string()),
                "    def:sqrt x := √|AB|\n    requires r ∈ ℝ: from D1\n".to_string(),
            )],
            "the requires line under let D1 cites D1, which is not above the let",
        ),
        // A cited line that applies a defined function is read with the
        // function's rule where the step cites its define, and the rule
        // holds only inside the domain: T ∈ G(m − 1, n) unfolds only where
        // m − 1 ∈ ℕ₀, which line 1 says.
        case(
            "unfold a define applied in a cited line without its domain",
            vec![edit(
                "proofs/wiedijk/ballot.proof",
                Some("def:set-builder u := T, from D2, K3, 1\n".to_string()),
                "def:set-builder u := T, from D2, K3\n".to_string(),
            )],
            "cites D2 at m − 1, so it needs m − 1 ∈ ℕ₀, and nothing it cites or requires says it",
        ),
        // A hypothesis applying a define is written out in the statement,
        // and a step reading it reads the name as its rule, which holds only
        // inside the domain: K(m − 1, n) asks m − 1 ∈ ℕ₀ of the step.
        case(
            "substitute into a hypothesis applying a define without its domain",
            vec![edit(
                "tests/elaborator/a-define-applied-in-a-hypothesis.proof",
                Some("into H3\n    requires m − 1 ∈ ℕ₀: from 1\n".to_string()),
                "into H3\n".to_string(),
            )],
            "step 3 reads a hypothesis applying the define D1 at m − 1, which the statement writes out, so it needs m − 1 ∈ ℕ₀, and nothing it cites or requires says it",
        ),
        // The conclusion applying a define is written out, and the last
        // step's claim is carried to it with what the proof holds at its
        // outermost level: G(m − 1, n) asks a line saying m − 1 ∈ ℕ₀ there.
        case(
            "state a define at a term no line of the proof puts in its domain",
            vec![edit(
                "proofs/wiedijk/ballot.proof",
                Some("3.  m − 1 ∈ ℕ₀\n    mun:nat-minus-one n := m\n\n4.  There is a bijection from G(m − 1, n) to {T ∪ {m + n} : T ∈ G(m − 1, n)}.\n    mun:image-of-injection, from 2, 3\n".to_string()),
                "3.  There is a bijection from G(m − 1, n) to {T ∪ {m + n} : T ∈ G(m − 1, n)}.\n    mun:image-of-injection, from 2\n".to_string(),
            )],
            "the conclusion of add-last-place applies the define D2 at m − 1 and is written out, so it needs m − 1 ∈ ℕ₀, and neither a hypothesis nor a line of its proof outside a block says it",
        ),
        // A theorem stated over a define writes it out, so a step citing it
        // meets its hypotheses only where each argument is in the define's
        // domain: ballot-recurrence asks for the formula at G(m − 1, n), and
        // without the lines saying m − 1 and n − 1 are in ℕ₀ nothing does.
        case(
            "cite a theorem stated over a define at a term the step does not put in its domain",
            vec![edit(
                "proofs/wiedijk/ballot.proof",
                Some("from C3, 16.2, 16.4.5, 16.4.6, 16.4.7,\n                     16.4.11, 16.4.16".to_string()),
                "from C3, 16.2, 16.4.5, 16.4.11, 16.4.16".to_string(),
            )],
            "step 16.4.17 cites lem:ballot-recurrence, whose statement applies the define D2 at m − 1 and is written out, so it needs m − 1 ∈ ℕ₀, and nothing it cites or requires says it",
        ),
        // A define's values are among the numbers a line below it says,
        // where a step cites that line: wilson's f(a) is an integer by line
        // 5.6, and a citation asking it of f(a) without that line has
        // nothing saying it.
        case(
            "cite an item asking a define's value whole without the line that says it",
            vec![edit(
                "proofs/wiedijk/wilson.proof",
                Some("thm:congruent-times c := a, from 5.6, 5.7.7".to_string()),
                "thm:congruent-times c := a, from 5.7.7".to_string(),
            )],
            "step 5.7.8 cites thm:congruent-times, which asks for f(a) ∈ ℤ, and what it cites does not supply it",
        ),
        // A hypothesis applying a define speaks only of values the define
        // gives: F on ℕ₀ at k − 2, with k from 1, is F(−1), and a line
        // saying only k − 2 ∈ ℤ does not put it in ℕ₀.
        case(
            "assume a define at a term under a binder outside its domain",
            vec![edit(
                "proofs/zz/outside-domain.proof",
                None,
                OUTSIDE_DOMAIN.to_string(),
            )],
            "proofs/zz/outside-domain.proof:5  H2 applies the define D1 at k − 2, so it needs k − 2 ∈ ℕ₀, and neither its binders nor a line above it, nor a line of the proof resting only on those, says it",
        ),
        // The conclusion's applications under its binders are asked as any
        // other: Σ(k = 1 to n) F(k − 2) asks k − 2 ∈ ℕ₀ at each k.
        case(
            "conclude a define at a term under a binder outside its domain",
            vec![edit(
                "proofs/zz/outside-domain.proof",
                None,
                OUTSIDE_DOMAIN.to_string(),
            )],
            "the conclusion of outside-domain applies the define D1 at k − 2 and is written out, so it needs k − 2 ∈ ℕ₀, and neither a hypothesis nor a line of its proof outside a block says it",
        ),
        // A line of the proof says a hypothesis's domain only where it rests
        // on what stands above the hypothesis alone: one resting on H3
        // cannot vouch for H3.
        case(
            "say a hypothesis's domain by a line resting on that hypothesis",
            vec![edit(
                "tests/elaborator/a-define-applied-in-a-hypothesis.proof",
                Some("1.  m − 1 ∈ ℕ₀\n    mun:nat-minus-one n := m\n".to_string()),
                "1.  m − 1 ∈ ℕ₀\n    mun:nat-minus-one n := m, from H3\n".to_string(),
            )],
            "H3 applies the define D1 at m − 1, so it needs m − 1 ∈ ℕ₀, and neither its binders nor a line above it, nor a line of the proof resting only on those, says it",
        ),
        // An `assume` of the statement shows the conditions it asks as a
        // step's claim does: dividing by x − 2 with nothing saying x ≠ 2.
        case(
            "an assume dividing with no condition shown",
            vec![edit(
                "proofs/hammack/mobius-one-to-one.proof",
                Some("         requires x ≠ 2: mun:remove-member u := x, Y := ℝ, a := 2\n".to_string()),
                String::new(),
            )],
            "hypothesis H2 writes (5 · x + 1) / (x − 2), which asks x − 2 ≠ 0, and nothing it cites or requires says so",
        ),
        // A requires line under an `assume` is checked as a step's is: at
        // a := 3, remove-member says x ≠ 3, which the line does not get from
        // x ∈ ℝ ∖ {2}.
        case(
            "an assume's requires line citing an item at the wrong value",
            vec![edit(
                "proofs/hammack/mobius-one-to-one.proof",
                Some("         requires x ≠ 2: mun:remove-member u := x, Y := ℝ, a := 2\n".to_string()),
                "         requires x ≠ 3: mun:remove-member u := x, Y := ℝ, a := 3\n".to_string(),
            )],
            "the requires line of hypothesis H2 needs something that mun:remove-member does not conclude",
        ),
        // A lemma of the file is cited as a library item is: it gives
        // x² + 1 > 0, not x² + 1 > 1.
        case(
            "an assume's requires line claiming more than its lemma concludes",
            vec![edit(
                "proofs/hammack/compose-rational-and-line.proof",
                Some("requires x² + 1 > 0: lem:square-plus-one-positive".to_string()),
                "requires x² + 1 > 1: lem:square-plus-one-positive".to_string(),
            )],
            "the requires line of hypothesis H3 needs something that lem:square-plus-one-positive does not conclude",
        ),
        // A requires line under an `assume` whose reason is a method is
        // checked as the step it would be: `inequalities` from nothing does
        // not give 3n − 1 > 0.
        case(
            "an assume's requires line by a method that does not give it",
            vec![edit(
                "proofs/hammack/rational-sequence-limit.proof",
                Some("requires 3n − 1 > 0: lem:denominator-positive".to_string()),
                "requires 3n − 1 > 0: inequalities".to_string(),
            )],
            "the requires line 3n − 1 > 0 of hypothesis H2, read as a step citing what it cites: 3n − 1 > 0 does not follow from what hypothesis H2 cites",
        ),
        // A define of the file cited beside a line reads the names in it,
        // and what is claimed is still compared with the line.
        case(
            "a restate citing a file's define and claiming what no line says",
            vec![edit(
                SERIES_FILE,
                Some("1.  lim(n → ∞) Σ(k = 1 to n) 1/k = K\n    restate D0, H2".to_string()),
                "1.  lim(n → ∞) Σ(k = 1 to n) 1/k = K + 1\n    restate D0, H2".to_string(),
            )],
            "restates D0, H2 and claims lim(n → ∞) Σ(k = 1 to n) 1 / k = K + 1, which no line it restates says",
        ),
        // r is the sum from 1 whatever set it is defined on.
        case(
            "a limit restated with a sum the file's define does not give",
            vec![edit(
                SERIES_FILE,
                Some("1.  lim(n → ∞) Σ(k = 1 to n) 1/k = K\n    restate D1, H2".to_string()),
                "1.  lim(n → ∞) Σ(k = 2 to n) 1/k = K\n    restate D1, H2".to_string(),
            )],
            "restates D1, H2 and claims lim(n → ∞) Σ(k = 2 to n) 1 / k = K, which no line it restates says",
        ),
        case(
            "a series restated from another start",
            vec![edit(
                SERIES_FILE,
                Some("1.  Σ(j = 1 to ∞) 1/j = 2\n    restate H1".to_string()),
                "1.  Σ(j = 2 to ∞) 1/j = 2\n    restate H1".to_string(),
            )],
            "restates H1 and claims",
        ),
        // The series from 0 is no series from 1 of the same terms.
        case(
            "a series from 1 given the value of the sums from 0",
            vec![edit(
                SERIES_FILE,
                Some("1.  Σ(k = 0 to ∞) t(k) = L\n    thm:series-value-from-zero, from H3".to_string()),
                "1.  Σ(k = 0 to ∞) t(k) = L\n    thm:series-value, from H3".to_string(),
            )],
            "thm:series-value",
        ),
        case(
            "a series' value with nothing saying its terms are real",
            vec![edit(
                SERIES_FILE,
                Some("\n    requires (k ∈ ℕ₀ ↦ 1/2ᵏ) : ℕ₀ → ℝ: mun:function-into, from H3".to_string()),
                String::new(),
            )],
            "asks for (the map sending k ∈ ℕ₀ to 1 / 2^k) : ℕ₀ → ℝ",
        ),
        case(
            "a series whose define does not apply its terms to the letter it binds",
            vec![edit(
                "corpus/stdlib/sequences.proof",
                Some("define series: Σ(k = m to ∞) t(k) is".to_string()),
                "define series: Σ(k = m to ∞) t(j) is".to_string(),
            )],
            "define series",
        ),
        // An integrand's conditions are asked for every t between the ends.
        case(
            "an integral of 1/t with nothing saying t is not 0",
            vec![edit(
                INTEGRAL_FILE,
                Some("\n    D1\n    requires for all t ∈ [a, b], t ≠ 0: from H3".to_string()),
                "\n    D1".to_string(),
            )],
            "which asks",
        ),
        case(
            "a map put for a function at a point outside its domain",
            vec![edit(
                "tests/elaborator/a-function-put-inside-its-domain.proof",
                Some("  let x ∈ ℝ ∖ {0}  ".to_string()),
                "  let x ∈ ℝ        ".to_string(),
            )],
            "puts another function for f at x, so it needs x ∈ ℝ ∖ {0}, and nothing it cites or requires says it",
        ),
        // Nothing says f has a value at every t from a to b.
        case(
            "an integral of a function whose domain may not hold the interval",
            vec![edit(
                "tests/elaborator/riemann-integral.proof",
                Some(
                    "  assume for all ε > 0, there exists δ > 0 such that [a, b] ⊆ the domain of f and for all n".to_string(),
                ),
                "  assume for all ε > 0, there exists δ > 0 such that for all n".to_string(),
            )],
            "def:has-integral",
        ),
        case(
            "an integral restated with another end",
            vec![edit(
                INTEGRAL_FILE,
                Some("1.  G(c) = ∫(a to c) f(t) dt".to_string()),
                "1.  G(c) = ∫(c to a) f(t) dt".to_string(),
            )],
            "step 1",
        ),
        case(
            "an integral whose define closes on another letter",
            vec![edit(
                "corpus/stdlib/integrals.proof",
                Some("define integral: ∫(a to b) f(t) dt is".to_string()),
                "define integral: ∫(a to b) f(t) ds is".to_string(),
            )],
            "define integral: the symbol of an integral is written as",
        ),
    ]
}

/// A theorem applying F, defined on ℕ₀, at k − 2 under `Σ(k = 1 to n)`, in
/// a hypothesis and in its conclusion, with a line saying k − 2 ∈ ℤ only.
const OUTSIDE_DOMAIN: &str = "theorem outside-domain
  let n ∈ ℕ                                                           (H1)
  let F(0) = 0,  F(k + 1) = F(k) + 1,  for k ∈ ℕ₀                     (D1)
         reads the counting sequence from 0
  assume Σ(k = 1 to n) F(k − 2) = 5                                   (H2)
  then Σ(k = 1 to n) F(k − 2) = 5

1.  For all k ∈ ℕ, k − 2 ∈ ℤ.
    proof
    let k ∈ ℕ                                                         (K1)

    1.1.  k − 2 ∈ ℤ
          membership, from K1

2.  Σ(k = 1 to n) F(k − 2) = 5
    restate H2
";

/// A theorem of a set given by a function its file defines, and one citing
/// it for any set at all.
const FILE_DEFINE: &str = "import mundane theorem    stdlib/sets/set-builder-subset

define s(a) := 5·a, for a ∈ ℤ                                         (D0)
       reads five times the number

theorem cut-by-a-file-define
  let X ⊆ ℤ                                                           (H1)
  let L = {z ∈ X : s(z) < 0}                                          (D1)
         reads those that make it negative
  then L ⊆ X

1.  L ⊆ X
    mun:set-builder-subset, from D1

theorem any-set
  let X ⊆ ℤ                                                           (H1)
  let Y ⊆ ℤ                                                           (H2)
  then Y ⊆ X

1.  Y ⊆ X
    thm:cut-by-a-file-define, from H1, H2
";
