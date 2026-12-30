//! What a `define` line says.

use std::borrow::Cow;
use std::iter;
use std::mem;

use crate::formula::token::{lowered_run, raised_run};

use crate::rules::System;

use crate::formula::page::{Case, ChosenCondition, Defining, RangeLetters, Written};
use crate::formula::symbol::Symbol;
use crate::outcome::{Built, Declined, Route};
use crate::text::{repr, squash};

/// What a `define` line says: a name, and the term it stands for.
///
/// A name with a parameter is a function, as a reader writes
/// "S(m) = 1 + 2 + … + m": `define S(m) := Σ(j = 1 to m) j, for m ∈ ℕ`. Its
/// domain is said with it, because a rule without one says what S does and
/// not where S is defined. A function of several arguments says each one's
/// domain in order: `define G(a, n) := Σ(j = 0 to n) a^j, for a ∈ ℝ, n ∈
/// ℕ₀`, and `define V(a, b, c) := …, for a ∈ A, b ∈ B, c ∈ C` takes three.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Define {
    pub name: String,
    /// The name with its arguments in brackets, as written: `S(m)`, or the
    /// name alone where it takes none.
    pub head: String,
    pub body: RuleText,
    /// The arguments, in the order the name takes them; none for a name
    /// that stands for a term.
    pub params: Vec<Param>,
    /// The set of pairs a function on pairs takes, X × Y of `let v(x, y) =
    /// …, for (x, y) ∈ X × Y`: its `params` are then the pair's two
    /// coordinates, and v takes one argument. None for any other define.
    pub pairs: Option<String>,
    /// What kind of number a let says its name is, in a reader's words:
    /// `let m = gcd(s, w), a natural number`. The reason is the line under
    /// it (`DefineLine::reason`).
    pub kind: Option<String>,
}

/// One argument of a defined function, and the set it runs over.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    pub name: String,
    /// The set written after `∈` or `⊆`.
    pub domain: String,
    /// Whether the argument is a member of the set written, or one of its
    /// parts: `for X ⊆ A` runs X over 𝒫A.
    pub within: Within,
    /// The `for` piece as written, `X ⊆ A`.
    pub said: String,
}

/// How a define's argument runs over the set its `for` piece writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Within {
    /// `for x ∈ A`: over the members of A.
    Members,
    /// `for X ⊆ A`: over the parts of A, the members of 𝒫A.
    Parts,
    /// `for (x, y) ∈ X × Y`: x, over X, the first set of the product
    /// written.
    First,
    /// `for (x, y) ∈ X × Y`: y, over Y, the second.
    Second,
}

impl Param {
    /// The set written, where the argument runs over its members; None
    /// where it runs over its parts.
    pub fn member_of(&self) -> Option<&str> {
        (self.within == Within::Members).then_some(self.domain.as_str())
    }

    /// The set the argument runs over, as the formula it is, written at
    /// `line` of `path`: the set written, read where a set is wanted, or
    /// for `X ⊆ A` the parts of A, made from the tree of A.
    pub fn domain_written(&self, path: &str, line: usize) -> Written {
        let set = Written::set(Written::new(self.domain.as_str(), path, line));
        match self.within {
            Within::Members => set,
            Within::Parts => Written::parts(self.said.as_str(), set, path, line),
            Within::First => Written::factor(set, 0),
            Within::Second => Written::factor(set, 1),
        }
    }
}

/// A define's rule as written: one term, or a term by cases.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RuleText {
    /// One term, its lines joined where the comma rule wraps it.
    Term(String),
    /// A term by cases, one case to a line and the last taken `otherwise`
    /// (`SYNTAX.md`).
    Cases(Cases),
}

/// The lines of a define by cases.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cases {
    /// The cases on one line, `0 if t = c, f(t) otherwise`, for a message.
    pub written: String,
    /// Each case before the last, in order.
    pub cases: Vec<CaseText>,
    /// The value taken otherwise.
    pub otherwise: String,
}

/// One case of a define by cases, `value if condition`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaseText {
    pub value: String,
    pub condition: String,
}

impl RuleText {
    /// The rule as written, for a message.
    pub fn text(&self) -> &str {
        match self {
            RuleText::Term(t) => t,
            RuleText::Cases(c) => &c.written,
        }
    }

    /// The rule as the formula it is, written at `line` of `path`: a rule
    /// by cases is made from each case's value and condition.
    pub fn written(&self, path: &str, line: usize) -> Written {
        let at = |text: &str| Written::new(text, path, line);
        match self {
            RuleText::Term(t) => at(t),
            RuleText::Cases(c) => Written::cases(
                c.written.as_str(),
                c.cases
                    .iter()
                    .map(|case| Case {
                        value: at(&case.value),
                        condition: at(&case.condition),
                    })
                    .collect(),
                at(&c.otherwise),
                path,
                line,
            ),
        }
    }
}

/// What a `define` of functions by recursion says: rules, each giving one
/// name's value where its head's arguments say, in terms of values below.
///
/// `define a(0) := M, b(0) := N, a(k + 1) := b(k), b(k + 1) := a(k) mod
/// b(k), for k ∈ ℕ₀` defines two sequences together, as a textbook writes
/// Euclid's algorithm; one name alone is the same form with one sequence.
/// A name may take several arguments, `C(n, 0) := 1, C(0, k + 1) := 0,
/// C(n + 1, k + 1) := C(n, k) + C(n, k + 1), for n ∈ ℕ₀, k ∈ ℕ₀`, and a
/// rule may reach further back, `F(k + 2) := F(k + 1) + F(k)`.
///
/// The rules give each name exactly one value at each combination of its
/// indices, which `recursion_parts` holds. Every name takes the same
/// arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recursion {
    /// The names given, in the order their first rules are written.
    pub names: Vec<String>,
    /// Each argument, in bracket order, as the `for` clause gives it.
    pub arguments: Vec<RecursionArgument>,
    /// Each rule, in the order written.
    pub rules: Vec<RecursionRule>,
}

/// One argument of the functions a recursion gives: `k ∈ ℕ₀` of its `for`
/// clause, and whether the rules recur on it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecursionArgument {
    /// The letter every rule writes at this place, k.
    pub letter: String,
    /// The set the `for` clause says it runs over, ℕ₀.
    pub domain: String,
    pub role: ArgumentRole,
}

/// Whether the rules recur on an argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgumentRole {
    /// Some rule writes a numeral or `k + j` here: the rules are taken by
    /// its value, and a call is below its head by these arguments. Its
    /// domain is ℕ₀ or ℕ.
    Index,
    /// Every rule writes the same bare letter here, and a call may put any
    /// term at it: x of `P(x, k + 1) := P(x, k)·x`.
    Parameter,
}

/// One rule of a recursion, `C(n + 1, k + 1) := C(n, k) + C(n, k + 1)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecursionRule {
    /// The name whose value it gives, C.
    pub name: String,
    /// Each argument its head writes, in bracket order.
    pub head: Vec<HeadArgument>,
    /// The value, a term or by cases as a `Define`'s is.
    pub rule: RuleText,
}

/// One argument a rule's head writes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HeadArgument {
    /// A numeral, the 0 of `F(0)`: the rule gives the value there alone.
    Numeral(u32),
    /// The argument's letter plus a numeral at least 1, `k + 2` of `F(k +
    /// 2)`: the rule gives the value at each k of the domain plus `by`.
    Step { letter: String, by: u32 },
    /// The argument's letter alone, n of `C(n, 0)`: the rule gives the
    /// value at each n of the domain.
    Letter(String),
}

impl HeadArgument {
    /// The argument as the head writes it.
    pub fn written(&self) -> String {
        match self {
            HeadArgument::Numeral(c) => c.to_string(),
            HeadArgument::Step { letter, by } => format!("{letter} + {by}"),
            HeadArgument::Letter(letter) => letter.clone(),
        }
    }

    /// The letter the argument binds, where it writes one.
    pub fn letter(&self) -> Option<&str> {
        match self {
            HeadArgument::Numeral(_) => None,
            HeadArgument::Step { letter, .. } | HeadArgument::Letter(letter) => {
                Some(letter)
            }
        }
    }
}

impl RecursionRule {
    /// The head as written, `C(n + 1, k + 1)`.
    pub fn head_written(&self) -> String {
        let args: Vec<String> = self.head.iter().map(HeadArgument::written).collect();
        format!("{}({})", self.name, args.join(", "))
    }
}

impl Recursion {
    /// The rules giving `name`, in the order written.
    pub fn rules_of<'r>(
        &'r self,
        name: &'r str,
    ) -> impl Iterator<Item = &'r RecursionRule> {
        self.rules.iter().filter(move |r| r.name == name)
    }
}

impl RecursionArgument {
    /// The least value an index's domain holds: 0 for ℕ₀, 1 for ℕ.
    pub fn least(&self) -> u32 {
        u32::from(self.domain == "ℕ")
    }

    /// Whether the value a step gives the argument asks a membership of its
    /// domain: every index, and a parameter over ℕ or ℕ₀; a parameter over
    /// a whole number system asks nothing (`RecursionStep::indices`).
    pub fn asks_member(&self) -> bool {
        self.role == ArgumentRole::Index
            || matches!(System::of_sign(&self.domain), Some(System::N | System::N0))
    }
}

/// What a define of a phrase says: `define triangular-number: n is a
/// triangular number means n ∈ ℕ and there is k ∈ ℕ with n = k(k + 1)/2`.
/// The phrase is a new way to say something, and the meaning is what it
/// says (`SYNTAX.md`, "A define may name a phrase").
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Phrase {
    /// The name it is imported and cited by, `triangular-number`.
    pub name: String,
    /// The phrase as written, one piece to a word.
    pub pieces: Vec<Piece>,
    /// The meaning as written, its lines joined, without the `where` part
    /// and the sentences after its full stop.
    pub meaning: String,
    /// What the `where` part after the meaning says each slot it names is:
    /// `where W is a set`. It says a kind and no fact, for a slot nothing in
    /// the meaning settles, as `|W|` alone does not say whether W is a set
    /// or a number. A `for` part's `f a function from reals to reals` is
    /// one too.
    pub kinds: Vec<SlotKind>,
    /// Each sentence after the meaning that is a statement, as written: the
    /// phrase says it too, joined to the meaning by "and".
    pub statements: Vec<String>,
    /// Each piece of the `where` part, and each sentence after the meaning,
    /// saying what letters range over, `ε, δ range over ℝ`. For a letter
    /// the meaning's quantifiers bind it is a theorem's range line, so the
    /// meaning may write `for all ε > 0`; a letter nothing binds it binds
    /// (`Written::meaning`).
    pub ranges: Vec<RangeSaid>,
    /// Each sentence after the meaning adding a condition to what a `there
    /// exists` asks of its letter, `δ is also chosen with P`, in order.
    pub chosen: Vec<ChosenWith>,
    /// Whether the phrase says something or names a value.
    pub names: PhraseNames,
    /// The `for` part of a phrase naming a value, each condition that is a
    /// formula, `n ∈ ℕ₀`, as written. A condition saying a slot is a
    /// function is in `kinds`.
    pub conditions: Vec<ForCondition>,
    /// The rules of a symbol given by recursion, `f⁽⁰⁾ = f, f⁽ᵏ⁺¹⁾ =
    /// (f⁽ᵏ⁾)′`, in the order written; empty for any other phrase, whose
    /// value or meaning is `meaning`.
    pub rules: Vec<SymbolRule>,
}

/// One condition of a `for` part that is a formula: `n ∈ ℕ₀`, which the
/// checker reads as a tree and holds to put `slot` in or inside a set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForCondition {
    /// The slot its place in the `for` part gives it, n.
    pub slot: String,
    /// The condition as written.
    pub said: String,
}

/// What letters a phrase define says range over a set: `ε, δ range over ℝ`
/// of its `where` part, or `ε, δ and x range over ℝ.` after its meaning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RangeSaid {
    /// The letters, in the order written.
    pub letters: Vec<String>,
    /// The set as written.
    pub set: String,
    /// The piece or sentence as written.
    pub text: String,
}

/// A sentence after a phrase define's meaning adding a condition to what
/// the `there exists` introducing a letter asks of it: `δ is also chosen
/// with (a − δ, a + δ) ∖ {a} ⊆ the domain of f.`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChosenWith {
    /// The letter, δ.
    pub letter: String,
    /// The condition as written.
    pub with: String,
}

/// One rule of a symbol given by recursion: `f⁽ᵏ⁺¹⁾ = (f⁽ᵏ⁾)′`. Where its
/// head gives the value is read from the tree of its head.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolRule {
    /// Its head as written, `f⁽ᵏ⁺¹⁾`.
    pub head: String,
    /// The value as written, `(f⁽ᵏ⁾)′`.
    pub value: String,
}

/// What a phrase define gives: a way of saying something, `n is even`, read
/// as its meaning; or a way of naming a value, `the average of a and b`,
/// read as the term it is (`SYNTAX.md`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhraseNames {
    Statement,
    Value,
}

/// What a `where` part says one slot of a phrase is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotKind {
    pub slot: String,
    pub kind: KindSaid,
}

/// The kinds a `where` part may say.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KindSaid {
    /// `W is a set`: a set of things of any sort.
    Set,
    /// `a is a function from numbers to numbers`: the sorts of what it
    /// takes and gives, and no domain, which is a fact the meaning says
    /// where it needs one.
    Function { from: Thing, to: Thing },
    /// `M is a point`, or one of `M, A and B are points`.
    Point,
    /// `c is a number`, or one of `ξ, c and x are numbers`: a number of no
    /// system the phrase says.
    Number,
    /// `P is a group with operation · and identity e`: a group, as a `let`
    /// line says one, with the letter the meaning writes its identity by.
    Group { identity: String },
}

/// What a function a `where` part names takes or gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Thing {
    /// `numbers`: numbers of no system the phrase says.
    Numbers,
    /// `reals`: real numbers, which a backend's type of the function says.
    Reals,
    Points,
}

impl Thing {
    fn read(word: &str) -> Option<Thing> {
        match word {
            "numbers" => Some(Thing::Numbers),
            "reals" => Some(Thing::Reals),
            "points" => Some(Thing::Points),
            _ => None,
        }
    }
}

/// One piece of a phrase: a slot, a slot joined to the word after it by a
/// hyphen, or a word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Piece {
    /// A letter standing where a term stands: n in "n is a triangular
    /// number".
    Slot(String),
    /// A letter joined to the word after it, which takes only a letter or a
    /// numeral: p in "p-subgroup".
    Attached {
        slot: String,
        word: String,
    },
    Word(String),
    /// A slot with a mark after it, an index raised in brackets, or both,
    /// the whole of a symbol a define gives: `f′`, `f†`, `f⁽ᵏ⁾`, `f†⁽ᵏ⁾`.
    /// The index is a second slot.
    Marked {
        slot: String,
        mark: Option<char>,
        index: Option<String>,
    },
    /// Letters marked as slots by `«…»`, which stand side by side, with
    /// what the word writes before and after them: A and B of `«AB»`, and
    /// P, Q and R after the △ of `△«PQR»`.
    Run {
        before: String,
        slots: Vec<String>,
        after: String,
    },
    /// The opening of a phrase that binds a letter: a word, a bracket, the
    /// letter, an arrow and a slot closing the bracket, `lim(x → a)`. The
    /// letter is no slot: what the phrase says does not hold it. A
    /// sequence's limit writes ∞ where the slot stands, `lim(n → ∞)`.
    Binding {
        word: String,
        letter: String,
        slot: Option<String>,
    },
    /// A slot applied to the letter a phrase binds, `f(x)`.
    Applied {
        slot: String,
        letter: String,
    },
    /// The slot applied to the letter of `lim(n → ∞) x(n) = L`, in whose
    /// place a use writes any formula, read as the function sending each
    /// n ∈ ℕ to it.
    Mapped {
        slot: String,
        letter: String,
    },
    /// `Σ(k = m to ∞)`, the opening of a series: the letter it binds and
    /// the slot it runs from.
    Series {
        letter: String,
        from: String,
    },
    /// `∫(a to b)`, the opening of an integral: the slots its letter runs
    /// between.
    Integral {
        from: String,
        to: String,
    },
    /// `dt`, the close of an integral: the letter it binds.
    Differential {
        letter: String,
    },
}

/// What the letter of a formula read as a function runs over, each hole
/// counted from 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LetterRuns {
    /// ℕ, n of `lim(n → ∞) x(n) = L`.
    Naturals,
    /// The whole numbers from what a hole holds on, k of `Σ(k = m to ∞)
    /// t(k)`.
    From(usize),
    /// The closed interval between what two holes hold, t of `∫(a to b) f(t)
    /// dt`.
    Between { from: usize, to: usize },
}

/// The holes of a pattern read together as a function, counted from 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MappedHoles {
    /// The hole holding the function's value, a formula in the letter.
    pub formula: usize,
    /// The hole holding the letter.
    pub letter: usize,
    /// What the letter runs over.
    pub runs: LetterRuns,
}

/// One hole of a phrase's pattern, by the letter the define writes there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhraseHole<'p> {
    /// A slot, which the node the phrase builds holds.
    Slot(&'p str),
    /// The letter a phrase binds, which the node does not hold.
    Bound(&'p str),
    /// A slot holding a function, where the pattern takes the function's
    /// value at the bound letter.
    Mapped(&'p str),
}

impl<'p> PhraseHole<'p> {
    /// The letter the define writes in the hole.
    pub fn letter(self) -> &'p str {
        match self {
            PhraseHole::Slot(letter)
            | PhraseHole::Bound(letter)
            | PhraseHole::Mapped(letter) => letter,
        }
    }
}

impl Piece {
    /// Whether the piece holds a slot where a term stands, which a word
    /// keeps apart from the next.
    fn is_slot(&self) -> bool {
        matches!(self, Piece::Slot(_) | Piece::Run { .. })
    }

    /// The holes the piece writes, in the order it writes them.
    fn holes(&self) -> Vec<PhraseHole<'_>> {
        match self {
            Piece::Run { slots, .. } => {
                slots.iter().map(|s| PhraseHole::Slot(s.as_str())).collect()
            }
            Piece::Slot(s) | Piece::Attached { slot: s, .. } => {
                vec![PhraseHole::Slot(s.as_str())]
            }
            Piece::Marked { slot, index, .. } => iter::once(slot.as_str())
                .chain(index.as_deref())
                .map(PhraseHole::Slot)
                .collect(),
            Piece::Word(_) => Vec::new(),
            Piece::Binding { letter, slot, .. } => {
                iter::once(PhraseHole::Bound(letter))
                    .chain(slot.as_deref().map(PhraseHole::Slot))
                    .collect()
            }
            Piece::Applied { slot, letter } => {
                vec![PhraseHole::Slot(slot), PhraseHole::Bound(letter)]
            }
            Piece::Mapped { slot, .. } => vec![PhraseHole::Mapped(slot)],
            Piece::Series { letter, from } => {
                vec![PhraseHole::Bound(letter), PhraseHole::Slot(from)]
            }
            Piece::Integral { from, to } => {
                vec![PhraseHole::Slot(from), PhraseHole::Slot(to)]
            }
            Piece::Differential { letter } => vec![PhraseHole::Bound(letter)],
        }
    }

    /// The slots the piece holds, in the order it writes them.
    fn slots(&self) -> Vec<&str> {
        self.holes()
            .into_iter()
            .filter_map(|hole| match hole {
                PhraseHole::Slot(slot) | PhraseHole::Mapped(slot) => Some(slot),
                PhraseHole::Bound(_) => None,
            })
            .collect()
    }

    /// The piece as a notation record's pattern writes it, each hole `_`.
    fn pattern(&self) -> String {
        match self {
            Piece::Slot(_) => "_".to_string(),
            Piece::Run {
                before,
                slots,
                after,
            } => format!("{before}{}{after}", "_".repeat(slots.len())),
            Piece::Attached { word, .. } => format!("_-{word}"),
            Piece::Word(w) => w.clone(),
            Piece::Marked { mark, index, .. } => format!(
                "_{}{}",
                mark.map(String::from).unwrap_or_default(),
                if index.is_some() { "^(_)" } else { "" }
            ),
            Piece::Binding {
                word, slot: None, ..
            } => format!("{word}(_ → ∞)"),
            Piece::Binding { word, .. } => format!("{word}(_ → _)"),
            Piece::Applied { .. } => "_(_)".to_string(),
            Piece::Mapped { .. } => "_".to_string(),
            Piece::Series { .. } => "Σ(_ = _ to ∞)".to_string(),
            Piece::Integral { .. } => "∫(_ to _)".to_string(),
            Piece::Differential { .. } => "d_".to_string(),
        }
    }
}

/// The two slots a define's `commutes` line names, `A and B`, each by its
/// place among the phrase's slots counted from 0, which is its hole's place
/// in the phrase's pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommutingSlots {
    /// The slot named first.
    pub first: usize,
    /// The slot named second.
    pub second: usize,
}

impl Phrase {
    /// The meaning as the define at `line` of `path` states it: what it
    /// says, with what the sentences after it say put in, each range of
    /// letters and each condition a letter is also chosen with
    /// (`Written::meaning`).
    pub fn meaning_written(&self, path: &str, line: usize) -> Written {
        let ranges: Vec<RangeLetters> = self
            .ranges
            .iter()
            .map(|r| RangeLetters {
                letters: r.letters.iter().map(|l| Symbol::of(l)).collect(),
                set: Written::set(Written::new(&r.set, path, line)),
                said: r.text.clone(),
            })
            .collect();
        let chosen: Vec<ChosenCondition> = self
            .chosen
            .iter()
            .map(|c| ChosenCondition {
                letter: Symbol::of(&c.letter),
                with: Written::new(&c.with, path, line),
            })
            .collect();
        let said: Vec<Written> = iter::once(&self.meaning)
            .chain(&self.statements)
            .map(|s| Written::new(s, path, line))
            .collect();
        let sentences: Vec<String> = iter::once(self.meaning.clone())
            .chain(self.statements.iter().cloned())
            .chain(self.ranges.iter().map(|r| r.text.clone()))
            .chain(
                self.chosen
                    .iter()
                    .map(|c| format!("{} is also chosen with {}", c.letter, c.with)),
            )
            .collect();
        Written::meaning(
            sentences.join(". "),
            Written::all_said(said),
            ranges,
            chosen,
        )
    }

    /// What the define at `line` of `path` states: the phrase, related to
    /// its meaning by `↔`, or by `=` where it names a value
    /// (`Written::defines`).
    pub fn stated(&self, path: &str, line: usize) -> Written {
        let relation = match self.names {
            PhraseNames::Statement => Defining::Statement,
            PhraseNames::Value => Defining::Value,
        };
        Written::defines(
            Written::new(self.written(), path, line),
            relation,
            self.meaning_written(path, line),
        )
    }

    /// The slots in the order the phrase writes them.
    pub fn slots(&self) -> Vec<&str> {
        self.pieces.iter().flat_map(Piece::slots).collect()
    }

    /// The two slots a `commutes` line names, `A and B`; None where it
    /// names anything but two different slots of the phrase, which the
    /// checker reports at the line.
    pub fn commuting(&self, said: &str) -> Option<CommutingSlots> {
        let (first, second) = said.trim().split_once(" and ")?;
        let slots = self.slots();
        let at = |name: &str| slots.iter().position(|s| *s == name.trim());
        let (first, second) = (at(first)?, at(second)?);
        (first != second).then_some(CommutingSlots { first, second })
    }

    /// The holes of its pattern, in the order the pattern writes them: its
    /// slots, and the letter a phrase binds where it binds one.
    pub fn holes(&self) -> Vec<PhraseHole<'_>> {
        self.pieces.iter().flat_map(Piece::holes).collect()
    }

    /// Which holes of its pattern, counted from 1, the node it builds holds,
    /// in order, where it holds fewer than the pattern writes: `2 3 5` of
    /// `lim(_ → _) _(_) = _`, whose bound letter, written twice, drops out.
    /// None where the node holds every hole.
    pub fn places(&self) -> Option<Vec<usize>> {
        let holes = self.holes();
        let kept: Vec<usize> = holes
            .iter()
            .enumerate()
            .filter(|(_, hole)| !matches!(hole, PhraseHole::Bound(_)))
            .map(|(at, _)| at + 1)
            .collect();
        (kept.len() < holes.len()).then_some(kept)
    }

    /// The hole of its pattern a use fills with a formula in the bound
    /// letter, and the letter's hole, counted from 1: 2 and 1 of `lim(_ →
    /// ∞) _ = _`, 3 and 1 of `Σ(_ = _ to ∞) _`, whose letter runs from hole
    /// 2, and 3 and 4 of `∫(_ to _) _ d_`, whose letter runs between holes 1
    /// and 2. None for a phrase that takes no such formula.
    pub fn mapped(&self) -> Option<MappedHoles> {
        let holes = self.holes();
        let at = |wanted: fn(&PhraseHole<'_>) -> bool| {
            holes.iter().position(wanted).map(|at| at + 1)
        };
        Some(MappedHoles {
            formula: at(|h| matches!(h, PhraseHole::Mapped(_)))?,
            letter: at(|h| matches!(h, PhraseHole::Bound(_)))?,
            runs: match self.pieces.first() {
                Some(Piece::Series { .. }) => LetterRuns::From(2),
                Some(Piece::Integral { .. }) => LetterRuns::Between { from: 1, to: 2 },
                _ => LetterRuns::Naturals,
            },
        })
    }

    /// Whether it is the symbol of a series, `Σ(k = m to ∞) t(k)`.
    pub fn is_series(&self) -> bool {
        matches!(self.pieces.first(), Some(Piece::Series { .. }))
    }

    /// Whether the phrase binds a letter, as `lim(x → a) f(x) = L` does.
    fn binds_letter(&self) -> bool {
        matches!(self.pieces.first(), Some(Piece::Binding { .. }))
    }

    /// The pattern a notation record writes for it, `_ is a triangular
    /// number`, each slot a hole.
    pub fn pattern(&self) -> String {
        self.pieces
            .iter()
            .map(Piece::pattern)
            .collect::<Vec<_>>()
            .join(" ")
    }

    /// The pattern of its negation: "not" after a phrase's "is", `_ is not
    /// a triangular number`, or "does not" and the plain form in place of
    /// its verb, `_ does not tend to _ at _`; of a phrase binding a letter,
    /// `≠` in place of its `=`, `lim(_ → _) _(_) ≠ _`. None for a phrase
    /// naming a value, which nothing negates.
    pub fn negated_pattern(&self) -> Option<String> {
        if self.names == PhraseNames::Value {
            return None;
        }
        if self.binds_letter() {
            let denied: Vec<String> = self
                .pieces
                .iter()
                .map(|p| match p {
                    Piece::Word(w) if w == "=" => "≠".to_string(),
                    other => other.pattern(),
                })
                .collect();
            return Some(denied.join(" "));
        }
        let pattern = self.pattern();
        Some(match self.pieces.get(1) {
            Some(Piece::Word(verb)) if verb != "is" => pattern.replacen(
                &format!("_ {verb}"),
                &format!("_ does not {}", plain_form(verb)),
                1,
            ),
            _ => pattern.replacen(" is ", " is not ", 1),
        })
    }

    /// The patterns its notation writes: the phrase, and its negation where
    /// it has one.
    pub fn patterns(&self) -> Vec<String> {
        iter::once(self.pattern())
            .chain(self.negated_pattern())
            .collect()
    }

    /// The phrase as written, with its own letters in its slots.
    pub fn written(&self) -> String {
        self.pieces
            .iter()
            .map(|p| match p {
                Piece::Slot(s) => s.clone(),
                Piece::Run {
                    before,
                    slots,
                    after,
                } => format!("{before}{}{after}", slots.concat()),
                Piece::Attached { slot, word } => format!("{slot}-{word}"),
                Piece::Word(w) => w.clone(),
                Piece::Marked { slot, mark, index } => {
                    let mark = mark.map(String::from).unwrap_or_default();
                    let index = match index.as_deref().map(|i| (i, raised_run(i))) {
                        None => String::new(),
                        Some((_, Some(raised))) => format!("⁽{raised}⁾"),
                        Some((plain, None)) => format!("^({plain})"),
                    };
                    format!("{slot}{mark}{index}")
                }
                Piece::Binding { word, letter, slot } => {
                    let to = slot.as_deref().unwrap_or("∞");
                    format!("{word}({letter} → {to})")
                }
                Piece::Applied { slot, letter } | Piece::Mapped { slot, letter } => {
                    format!("{slot}({letter})")
                }
                Piece::Series { letter, from } => format!("Σ({letter} = {from} to ∞)"),
                Piece::Integral { from, to } => format!("∫({from} to {to})"),
                Piece::Differential { letter } => format!("d{letter}"),
            })
            .collect::<Vec<_>>()
            .join(" ")
    }

    /// The slots nothing after the meaning says the kind of. A phrase naming
    /// a value has none: its `for` part gives every slot its condition.
    pub fn unsaid_slots(&self) -> Vec<&str> {
        if self.names == PhraseNames::Value {
            return Vec::new();
        }
        let mut slots = self.slots();
        slots.retain(|slot| !self.kinds.iter().any(|k| k.slot == *slot));
        slots
    }

    /// The letters its `where` part names the identity of a group by, which
    /// its meaning writes and its phrase does not.
    pub fn group_identities(&self) -> Vec<&str> {
        self.kinds
            .iter()
            .filter_map(|k| match &k.kind {
                KindSaid::Group { identity } => Some(identity.as_str()),
                _ => None,
            })
            .collect()
    }

    /// Whether it is a symbol, `f′`, `f⁽ᵏ⁾`, `Σ(k = m to ∞) t(k)` or `∫(a to
    /// b) f(t) dt`, and not words.
    pub fn is_symbol(&self) -> bool {
        self.pieces.iter().any(|p| {
            matches!(
                p,
                Piece::Marked { .. } | Piece::Series { .. } | Piece::Integral { .. }
            )
        })
    }

    /// The words between its slots, for a message and for the reads line
    /// of its notation: `is a triangular number`.
    pub fn words(&self) -> Vec<&str> {
        self.pieces
            .iter()
            .filter_map(|p| match p {
                Piece::Word(w)
                | Piece::Attached { word: w, .. }
                | Piece::Binding { word: w, .. } => Some(w.as_str()),
                Piece::Slot(_)
                | Piece::Run { .. }
                | Piece::Marked { .. }
                | Piece::Applied { .. }
                | Piece::Mapped { .. }
                | Piece::Series { .. }
                | Piece::Integral { .. }
                | Piece::Differential { .. } => None,
            })
            .collect()
    }
}

/// A define read into its parts: one name, sequences by recursion, or a
/// phrase.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DefineParts {
    One(Define),
    Recursion(Recursion),
    Phrase(Phrase),
}

impl DefineParts {
    /// The names the define gives: a phrase gives none, since what it gives
    /// is a way of saying something.
    pub fn names(&self) -> Vec<String> {
        match self {
            DefineParts::One(d) => vec![d.name.clone()],
            DefineParts::Recursion(r) => r.names.clone(),
            DefineParts::Phrase(_) => Vec::new(),
        }
    }

    /// The one define, where this is not a recursion.
    pub fn one(&self) -> Option<&Define> {
        match self {
            DefineParts::One(d) => Some(d),
            DefineParts::Recursion(_) | DefineParts::Phrase(_) => None,
        }
    }

    pub fn recursion(&self) -> Option<&Recursion> {
        match self {
            DefineParts::Recursion(r) => Some(r),
            DefineParts::One(_) | DefineParts::Phrase(_) => None,
        }
    }

    pub fn phrase(&self) -> Option<&Phrase> {
        match self {
            DefineParts::Phrase(p) => Some(p),
            DefineParts::One(_) | DefineParts::Recursion(_) => None,
        }
    }

    /// The name, where there is one: a recursion has no one name, and none
    /// of its callers asks one of it.
    pub fn name(&self) -> Option<&str> {
        self.one().map(|d| d.name.as_str())
    }
}

/// A naming line cut into its parts: `define T(k) := k(k + 1)/2, for k ∈ ℕ`
/// names T, takes k, and says its rule and its domain.
struct NamingLine<'t> {
    name: &'t str,
    /// The name with its brackets, as written: `T(k)`.
    head: &'t str,
    /// What the brackets after the name hold, where it takes arguments.
    params: Option<&'t str>,
    /// The rule, up to the first `, for`.
    body: &'t str,
    /// What follows `, for`, where the line says a domain.
    fors: Option<&'t str>,
}

/// The line read as a naming line, `define` or `let` and a name, perhaps
/// applied, then `:=` or `=` and a rule; None for any other line. Which
/// sign it gives with is `define_parts`'s to ask of the whole line.
fn naming_line(text: &str) -> Option<NamingLine<'_>> {
    let rest = ["define", "let"].iter().find_map(|word| {
        text.strip_prefix(word)
            .filter(|r| r.starts_with(char::is_whitespace))
    })?;
    let rest = rest.trim_start();
    let opened = rest;
    let name_end = rest
        .find(|c: char| c.is_whitespace() || c == '(')
        .unwrap_or(rest.len());
    let (name, mut rest) = rest.split_at(name_end);
    let mut params = None;
    if let Some(inside) = rest.strip_prefix('(') {
        let close = inside.find([')', '('])?;
        if !inside[close..].starts_with(')') || close == 0 {
            return None;
        }
        params = Some(&inside[..close]);
        rest = &inside[close + 1..];
    }
    let head = str::trim(&opened[..opened.len() - rest.len()]);
    let rest = rest.trim_start();
    let gives = if rest.starts_with(":=") { ":=" } else { "=" };
    let rest = rest.strip_prefix(gives)?.trim_start();
    if name.is_empty() || rest.is_empty() {
        return None;
    }
    let (body, fors) = match for_clause(rest) {
        Some(ForClause { rule, fors }) => (rule, Some(fors)),
        None => (rest, None),
    };
    Some(NamingLine {
        name,
        head,
        params,
        body,
        fors,
    })
}

/// A rule cut at its `, for` clause.
struct ForClause<'t> {
    /// The rule before the comma.
    rule: &'t str,
    /// The clause after `for`.
    fors: &'t str,
}

/// Where a rule's `, for` clause begins: a comma, then the word `for` and
/// what follows it; the rule before it and the clause after `for`.
fn for_clause(text: &str) -> Option<ForClause<'_>> {
    text.match_indices(',').find_map(|(at, _)| {
        let after = text[at + 1..].trim_start().strip_prefix("for")?;
        let fors = after.strip_prefix(char::is_whitespace)?.trim_start();
        (at > 0 && !fors.is_empty()).then_some(ForClause {
            rule: &text[..at],
            fors,
        })
    })
}

/// One argument's domain in a define's `for` clause, `m ∈ ℕ₀` or `X ⊆ A`.
struct ForOne<'t> {
    over: &'t str,
    /// `∈` or `⊆`.
    how: char,
    domain: &'t str,
}

/// A `for` piece read as one argument's domain; None for any other piece.
fn for_one(piece: &str) -> Option<ForOne<'_>> {
    let at = piece.find(['∈', '⊆'])?;
    let how = piece[at..].chars().next()?;
    let over = piece[..at].trim();
    let domain = piece[at + how.len_utf8()..].trim();
    let one_word = !over.is_empty() && !over.contains(char::is_whitespace);
    (one_word && !domain.is_empty()).then_some(ForOne { over, how, domain })
}

/// A pair's domain in a define's `for` clause, `(x, y) ∈ X × Y`.
struct ForPair<'t> {
    first: &'t str,
    second: &'t str,
    domain: &'t str,
}

/// A `for` piece read as a pair's domain; None for any other piece.
fn for_pair(piece: &str) -> Option<ForPair<'_>> {
    let (inside, after) = piece.strip_prefix('(')?.split_once(')')?;
    let (first, second) = inside.split_once(',')?;
    let domain = after.trim_start().strip_prefix('∈')?.trim();
    (!domain.is_empty()).then_some(ForPair {
        first: first.trim(),
        second: second.trim(),
        domain,
    })
}

/// A case of a define by cases, `value if condition`.
struct CaseLine<'t> {
    value: &'t str,
    condition: &'t str,
}

/// A line read as a case, at its first word `if`; None for any other line.
fn case_of(line: &str) -> Option<CaseLine<'_>> {
    let word = line.split_whitespace().skip(1).find(|w| *w == "if")?;
    let at = word.as_ptr() as usize - line.as_ptr() as usize;
    let value = line[..at].trim_end();
    let condition = line[at + 2..].trim_start();
    (!value.is_empty() && !condition.is_empty())
        .then_some(CaseLine { value, condition })
}

/// The value of a define's last case, the one taken `otherwise`; None for
/// a line that does not end so.
fn otherwise_of(line: &str) -> Option<&str> {
    let value = line.strip_suffix("otherwise")?;
    let value = value.strip_suffix(char::is_whitespace)?.trim_end();
    (!value.is_empty()).then_some(value)
}

/// The head of one rule of a recursion, `a(k + 1) :=`: where it starts, at
/// the start of the rules or at the comma before it, where its rule starts,
/// the sequence's name, and the index it is said at.
struct RuleHead<'t> {
    start: usize,
    end: usize,
    name: &'t str,
    at: &'t str,
}

/// Every rule head a recursion's rules write, in order; a rule runs from
/// its head to the next.
fn rule_heads(body: &str) -> Vec<RuleHead<'_>> {
    let mut out: Vec<RuleHead> = Vec::new();
    let starts = iter::once(0).chain(body.match_indices(',').map(|(i, _)| i));
    for start in starts {
        if out.last().is_some_and(|h| start < h.end) {
            continue;
        }
        let from = if start == 0 && !body.starts_with(',') {
            0
        } else {
            start + 1
        };
        if let Some(head) = rule_head(body, start, from) {
            out.push(head);
        }
    }
    out
}

/// The rule head written at `from` in `body`, its match starting at
/// `start`; None where none is written there.
fn rule_head(body: &str, start: usize, from: usize) -> Option<RuleHead<'_>> {
    let text = &body[from..];
    let lead = text.len() - text.trim_start().len();
    let text = text.trim_start();
    let open = text.find('(')?;
    let name = &text[..open];
    if !super::skeleton::is_letter_name(name) {
        return None;
    }
    let inside = &text[open + 1..];
    let close = inside.find([')', '('])?;
    if !inside[close..].starts_with(')') {
        return None;
    }
    let after = &inside[close + 1..];
    let gap = after.len() - after.trim_start().len();
    let gives = after.trim_start();
    let gives_len = if gives.starts_with(":=") {
        2
    } else if gives.starts_with('=') {
        1
    } else {
        return None;
    };
    let end = from + lead + open + 1 + close + 1 + gap + gives_len;
    Some(RuleHead {
        start,
        end,
        name,
        at: &inside[..close],
    })
}

/// A recursion's closing `, for x ∈ ℝ, k ∈ ℕ₀`: where it starts, and each
/// argument's letter and domain in bracket order.
struct RecursionFor {
    start: usize,
    arguments: Vec<ForLetter>,
}

/// One `k ∈ ℕ₀` of a recursion's `for` clause.
struct ForLetter {
    letter: String,
    domain: String,
}

/// The closing `for` of a recursion's text; None where it ends otherwise,
/// or where a piece of it is not one letter in one set.
fn recursion_for(said: &str) -> Option<RecursionFor> {
    said.match_indices(',').find_map(|(start, _)| {
        let after = said[start + 1..].trim_start().strip_prefix("for")?;
        let after = after.strip_prefix(char::is_whitespace)?;
        let arguments = for_pieces(after)
            .iter()
            .map(|piece| {
                let one = for_one(piece).filter(|one| one.how == '∈')?;
                one_word(one.domain).then(|| ForLetter {
                    letter: one.over.to_string(),
                    domain: one.domain.to_string(),
                })
            })
            .collect::<Option<Vec<ForLetter>>>()?;
        Some(RecursionFor { start, arguments })
    })
}

/// An argument a rule's head writes, read: `0`, `k + 2` or `n`; None for
/// anything else.
fn head_argument(text: &str) -> Option<HeadArgument> {
    let text = squash(text);
    if let Ok(c) = text.parse::<u32>() {
        return Some(HeadArgument::Numeral(c));
    }
    if let Some((letter, by)) = text.split_once(" + ") {
        let by = by.parse::<u32>().ok().filter(|by| *by >= 1)?;
        return super::skeleton::is_letter_name(letter).then(|| HeadArgument::Step {
            letter: letter.to_string(),
            by,
        });
    }
    super::skeleton::is_letter_name(&text).then_some(HeadArgument::Letter(text))
}

/// Whether a rule's head says where it gives its value: some argument a
/// numeral or `k + j`, which a function's head never writes.
fn recurs(head: &RuleHead<'_>) -> bool {
    for_pieces(head.at).iter().any(|a| {
        matches!(
            head_argument(a),
            Some(HeadArgument::Numeral(_) | HeadArgument::Step { .. })
        )
    })
}

/// Whether `text` is one word.
fn one_word(text: &str) -> bool {
    !text.is_empty() && !text.contains(char::is_whitespace)
}

/// A `let` line naming a value in words, `let P be the …`, written as the
/// naming line it is, `let P = the …` (`SYNTAX.md`); any other line as it
/// stands. `be` becomes `= ` and not `=`, so every character after it keeps
/// its place in the line for a message to point at.
pub fn be_the_as_equals(text: &str) -> Cow<'_, str> {
    let Some(rest) = text
        .strip_prefix("let")
        .filter(|r| r.starts_with(char::is_whitespace))
    else {
        return Cow::Borrowed(text);
    };
    let rest = rest.trim_start();
    let Some(name_end) = rest.find(char::is_whitespace) else {
        return Cow::Borrowed(text);
    };
    let after = &rest[name_end..];
    let Some(the) = after.trim_start().strip_prefix("be the ") else {
        return Cow::Borrowed(text);
    };
    if !is_one_name(&rest[..name_end]) {
        return Cow::Borrowed(text);
    }
    let head = &text[..text.len() - after.len()];
    let gap = &after[..after.len() - after.trim_start().len()];
    Cow::Owned(format!("{head}{gap}=  the {the}"))
}

/// Whether a `let` line names: a name, perhaps applied, and `=`, or the
/// `:=` a let does not take, which `define_parts` then reports. Any other
/// `let` takes a member of a set, or a letter of a sort.
fn let_names_a_term(text: &str) -> bool {
    let Some(rest) = text
        .strip_prefix("let")
        .filter(|r| r.starts_with(char::is_whitespace))
    else {
        return false;
    };
    let rest = rest.trim_start();
    let name_end = rest
        .find(|c: char| c.is_whitespace() || "(=∈∉⊆:".contains(c))
        .unwrap_or(rest.len());
    if name_end == 0 {
        return false;
    }
    let mut rest = &rest[name_end..];
    if let Some(inside) = rest.strip_prefix('(') {
        let Some(close) = inside.find([')', '(']) else {
            return false;
        };
        if !inside[close..].starts_with(')') {
            return false;
        }
        rest = &inside[close + 1..];
    }
    let rest = rest.trim_start();
    let rest = rest.strip_prefix(':').unwrap_or(rest);
    rest.strip_prefix('=')
        .and_then(|after| after.chars().next())
        .is_some_and(|c| c != '=')
}

/// Whether a define opens a recursion: its first rule's head writes a
/// numeral or `k + j`, `define a(0) := …` or `define C(n, 0) := …`.
fn opens_recursion(said: &str) -> bool {
    let Some(rest) = ["define", "let"].iter().find_map(|word| {
        said.strip_prefix(word)
            .filter(|r| r.starts_with(char::is_whitespace))
    }) else {
        return false;
    };
    rule_head(rest, 0, 0).is_some_and(|head| recurs(&head))
}

/// Which word a naming line opens with (`SYNTAX.md`): `define`, for a name
/// the file gives and another may import, written outside every theorem; or
/// `let` followed by `=`, for a name one theorem gives, written inside it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Naming {
    Define,
    Let,
}

impl Naming {
    /// The word itself.
    pub fn word(self) -> &'static str {
        match self {
            Naming::Define => "define",
            Naming::Let => "let",
        }
    }

    /// What the word puts between a name and what it names.
    pub fn gives(self) -> &'static str {
        match self {
            Naming::Define => ":=",
            Naming::Let => "=",
        }
    }
}

/// The word a naming line opens with, or None for a line that names
/// nothing: `let x ∈ ℝ` takes any member and is no naming line.
pub fn naming(text: &str) -> Option<Naming> {
    if text.starts_with("define ") || text.starts_with("mundane define ") {
        return Some(Naming::Define);
    }
    let_names_a_term(text).then_some(Naming::Let)
}

/// A define's `for` clause split at the commas that separate its arguments,
/// and not at those inside a domain: `a ∈ ℝ, x ∈ [a, b]` is two pieces. An
/// application's arguments split the same way: `G(a, f(x, y))` takes two.
pub fn for_pieces(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut piece = String::new();
    for c in text.chars() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            _ => {}
        }
        if c == ',' && depth == 0 {
            out.push(str::trim(&piece).to_string());
            piece.clear();
        } else {
            piece.push(c);
        }
    }
    out.push(str::trim(&piece).to_string());
    out
}
/// The lines of a define by cases: each value and its condition, and the
/// value otherwise; or a decline saying which line is not a case.
fn by_cases(lines: &[&str]) -> Route<RuleText> {
    let Some(last) = otherwise_of(lines[lines.len() - 1]) else {
        return Route::no(
            "the last line of a define by cases is its value `otherwise`",
        );
    };
    let mut cases = Vec::new();
    for line in &lines[..lines.len() - 1] {
        let Some(case) = case_of(line) else {
            return Route::no(format!(
                "{} is not a case: write the value, then `if` and the condition it is taken under",
                repr(line)
            ));
        };
        cases.push(CaseText {
            value: case.value.to_string(),
            condition: case.condition.to_string(),
        });
    }
    // For a message, the cases on one line as a sentence writes them, `0 if
    // t = c, f(t) otherwise`, not the lines with their columns' spacing.
    let written = cases
        .iter()
        .map(|c| format!("{} if {}", c.value, c.condition))
        .chain(iter::once(format!("{last} otherwise")))
        .collect::<Vec<_>>()
        .join(", ");
    Built(RuleText::Cases(Cases {
        written,
        cases,
        otherwise: last.to_string(),
    }))
}

/// One rule as written: its lines joined, or by cases where its last line
/// is taken `otherwise`.
fn rule_term(text: &str) -> Route<RuleText> {
    let trimmed = str::trim(text).trim_end_matches(',');
    let pieces: Vec<&str> = trimmed.split('\n').map(str::trim).collect();
    if pieces.len() > 1 && otherwise_of(pieces[pieces.len() - 1]).is_some() {
        return by_cases(&pieces);
    }
    Built(RuleText::Term(pieces.join(" ")))
}

/// A define of functions by recursion, without its label, read into its
/// parts; or a decline saying what is wrong with it.
fn recursion_parts(said: &str) -> Route<DefineParts> {
    let Some(closing) = recursion_for(said) else {
        return Route::no(
            "a define by recursion ends `, for k ∈ ℕ₀`, naming each argument its rules are written in and the set it runs over",
        );
    };
    let word = naming(said).map_or("define", Naming::word);
    let body = &said[word.len()..closing.start];
    let heads = rule_heads(body);
    let mut names: Vec<String> = Vec::new();
    let mut rules: Vec<RecursionRule> = Vec::new();
    for (i, head) in heads.iter().enumerate() {
        let name = head.name.to_string();
        let end = heads.get(i + 1).map(|after| after.start);
        let from = head.end;
        let text = match end {
            Some(end) => &body[from..end],
            None => &body[from..],
        };
        let rule = match rule_term(text) {
            Built(rule) => rule,
            Declined(d) => return Declined(d),
        };
        let at = squash(head.at);
        let mut args: Vec<HeadArgument> = Vec::new();
        for written in for_pieces(head.at) {
            let Some(arg) = head_argument(&written) else {
                return Route::no(format!(
                    "{name}({at}) writes {}, and a rule's head writes at each argument a numeral, its letter plus a numeral, or its letter alone",
                    squash(&written)
                ));
            };
            args.push(arg);
        }
        if args.len() != closing.arguments.len() {
            return Route::no(format!(
                "{name}({at}) and the `for` clause give different numbers of arguments, {} and {}",
                args.len(),
                closing.arguments.len()
            ));
        }
        for (arg, given) in args.iter().zip(&closing.arguments) {
            match arg.letter() {
                Some(letter) if letter != given.letter => {
                    return Route::no(format!(
                        "{name}({at}) writes {letter} where the `for` clause names {}",
                        given.letter
                    ));
                }
                _ => {}
            }
        }
        if !names.contains(&name) {
            names.push(name.clone());
        }
        rules.push(RecursionRule {
            name,
            head: args,
            rule,
        });
    }
    let mut arguments: Vec<RecursionArgument> = Vec::new();
    for (at, given) in closing.arguments.iter().enumerate() {
        let recurs = rules
            .iter()
            .any(|r| !matches!(r.head[at], HeadArgument::Letter(_)));
        let role = match recurs {
            true => ArgumentRole::Index,
            false => ArgumentRole::Parameter,
        };
        if role == ArgumentRole::Index && !["ℕ₀", "ℕ"].contains(&given.domain.as_str())
        {
            return Route::no(format!(
                "a define by recursion takes its rules by {}, which runs over ℕ₀ or ℕ, and not over {}",
                given.letter, given.domain
            ));
        }
        arguments.push(RecursionArgument {
            letter: given.letter.clone(),
            domain: given.domain.clone(),
            role,
        });
    }
    let recursion = Recursion {
        names,
        arguments,
        rules,
    };
    for name in &recursion.names {
        if let Some(why) = covered_once(&recursion, name) {
            return Route::no(why);
        }
    }
    Built(DefineParts::Recursion(recursion))
}

/// What is wrong with how a recursion's rules cover `name`'s indices; None
/// where each combination of index values is given by exactly one rule.
///
/// The values of each index are cut where the heads differ: each value
/// below the highest any head names alone, `0` of F(0) or `2` of F(k + 2),
/// and every value from there on together. A head covers a cut wholly or
/// not at all, so counting the rules covering each combination of cuts
/// counts them at every combination of values.
pub fn covered_once(r: &Recursion, name: &str) -> Option<String> {
    let indices: Vec<(usize, &RecursionArgument)> = r
        .arguments
        .iter()
        .enumerate()
        .filter(|(_, a)| a.role == ArgumentRole::Index)
        .collect();
    let mut cuts: Vec<IndexCuts> = Vec::new();
    for &(at, argument) in &indices {
        let least = argument.least();
        let mut top = least;
        for rule in r.rules_of(name) {
            let reached = match &rule.head[at] {
                HeadArgument::Numeral(c) if *c < least => {
                    return Some(format!(
                        "{} is given where {} is {c}, which is not in {}",
                        rule.head_written(),
                        argument.letter,
                        argument.domain
                    ));
                }
                HeadArgument::Numeral(c) => c + 1,
                HeadArgument::Step { by, .. } => least + by,
                HeadArgument::Letter(_) => least,
            };
            top = top.max(reached);
        }
        cuts.push(IndexCuts { at, least, top });
    }
    let mut cell: Vec<u32> = cuts.iter().map(|c| c.least).collect();
    loop {
        let covering: Vec<&RecursionRule> = r
            .rules_of(name)
            .filter(|rule| covers(rule, &cuts, &cell))
            .collect();
        match covering.as_slice() {
            [] => {
                return Some(format!(
                    "{name} has no value at {}",
                    cell_written(r, &cuts, &cell)
                ))
            }
            [_] => {}
            [first, second, ..] => {
                return Some(format!(
                    "{name} is given twice at {}, by {} and by {}",
                    cell_written(r, &cuts, &cell),
                    first.head_written(),
                    second.head_written()
                ))
            }
        }
        // The next combination, the last index varying fastest; none after
        // the last.
        let place = (0..cell.len()).rev().find(|&i| cell[i] < cuts[i].top)?;
        cell[place] += 1;
        for later in place + 1..cell.len() {
            cell[later] = cuts[later].least;
        }
    }
}

/// How one index's values are cut (`covered_once`): each value from
/// `least` below `top` alone, and those from `top` on together.
struct IndexCuts {
    /// Where the index stands among the arguments.
    at: usize,
    least: u32,
    top: u32,
}

/// Whether `rule`'s head gives a value at the combination of cuts `cell`,
/// a value for each index: `top` stands for every value from it on.
fn covers(rule: &RecursionRule, cuts: &[IndexCuts], cell: &[u32]) -> bool {
    cuts.iter()
        .zip(cell)
        .all(|(cut, &value)| match &rule.head[cut.at] {
            HeadArgument::Numeral(c) => value == *c && value < cut.top,
            HeadArgument::Step { by, .. } => value >= cut.least + by,
            HeadArgument::Letter(_) => true,
        })
}

/// A combination of cuts as a message writes it: `0` for one index, `(0,
/// k ≥ 1)` for several, a parameter by its letter.
fn cell_written(r: &Recursion, cuts: &[IndexCuts], cell: &[u32]) -> String {
    let mut parts: Vec<String> = r.arguments.iter().map(|a| a.letter.clone()).collect();
    for (cut, &value) in cuts.iter().zip(cell) {
        let letter = &r.arguments[cut.at].letter;
        parts[cut.at] = if value < cut.top {
            value.to_string()
        } else if value == cut.least {
            letter.clone()
        } else {
            format!("{letter} ≥ {value}")
        };
    }
    match parts.as_slice() {
        [one] => one.clone(),
        _ => format!("({})", parts.join(", ")),
    }
}

// What a define may be called: one name as the lexer reads one, a letter
// with perhaps a subscript or a prime. A longer name is read as several.
/// Whether a define, or a definition imported under another name, may be
/// called this (`skeleton::is_letter_name`).
pub fn is_one_name(name: &str) -> bool {
    super::skeleton::is_letter_name(name)
}

/// A `define` line, without its label, read into its parts; or a decline
/// saying what is wrong with it. A define whose first rule is said at 0 is
/// a recursion; any other is one name.
pub fn define_parts(text: &str) -> Route<DefineParts> {
    let said = str::trim(super::skeleton::without_label(text));
    if let Some(head) = phrase_head(said) {
        return phrase_parts(head);
    }
    if said.starts_with("mundane ") {
        return Route::no(
            "a define gives a name its meaning, and a pedantic textbook cites it, so it is never mundane",
        );
    }
    // A define gives its name with `:=` and a let with `=`, as a textbook's
    // "let x₁ = …" does.
    match naming(said) {
        Some(Naming::Let) if said.contains(":=") => {
            return Route::no("a let names with `=`, and `:=` is a define's");
        }
        Some(Naming::Define) if !said.contains(":=") => {
            return Route::no("a define names with `:=`, and `=` is a let's");
        }
        _ => {}
    }
    if opens_recursion(said) {
        return recursion_parts(said);
    }
    let m = match naming_line(said) {
        Some(m) if !str::trim(m.body).is_empty() => m,
        _ => {
            return Route::no(
                "a naming line says `let <name> = <term>`, or `define <name> := <term>` outside the theorems",
            )
        }
    };
    let name = m.name.to_string();
    // Every name on the page is a letter, so `avg(x)` is three names and never
    // the function a define called `avg` would give.
    if !is_one_name(&name) {
        return Route::no(format!(
            "a define names one letter, perhaps with a subscript or a prime, and {} is not one",
            repr(&name)
        ));
    }
    let names: Vec<String> = m
        .params
        .map(|p| p.split(',').map(|n| str::trim(n).to_string()).collect())
        .unwrap_or_default();
    let fors: Vec<String> = m.fors.map(for_pieces).unwrap_or_default();
    let (body, kind) = match kind_said(str::trim(m.body)) {
        Some((body, kind)) => (body, Some(kind)),
        None => (str::trim(m.body), None),
    };
    if kind.is_some() && naming(said) == Some(Naming::Define) {
        return Route::no(
            "a define says no kind of number: a let says one, with its reason on the line under it",
        );
    }
    // A define over several lines is either one term wrapped by the comma
    // rule, or a function by cases, one case to a line.
    let pieces: Vec<&str> = body.split('\n').map(str::trim).collect();
    let body = if pieces.len() > 1 && otherwise_of(pieces[pieces.len() - 1]).is_some() {
        match by_cases(&pieces) {
            Built(rule) => rule,
            Declined(d) => return Declined(d),
        }
    } else {
        RuleText::Term(pieces.join(" "))
    };
    let said = names.join(", ");
    if let Some(bad) = names.iter().find(|n| !is_one_name(n)) {
        return Route::no(format!(
            "define {name}({said}) takes {}, which is not one letter",
            repr(bad)
        ));
    }
    if names.is_empty() && !fors.is_empty() {
        return Route::no(format!(
            "define {name} gives a domain and takes no argument"
        ));
    }
    if !names.is_empty() && fors.is_empty() {
        let first = &names[0];
        return Route::no(format!(
            "define {name}({said}) says no domain: write `, for {first} ∈ …` after its rule"
        ));
    }
    let mut params = Vec::new();
    let pair = match fors.as_slice() {
        [piece] => for_pair(piece),
        _ => None,
    };
    if let Some(pair) = &pair {
        if names != [pair.first, pair.second] {
            return Route::no(format!(
                "define {name}({said}) gives the domain of ({}, {})",
                pair.first, pair.second
            ));
        }
        if pair.first == pair.second {
            return Route::no(format!(
                "define {name}({said}) names both coordinates {}",
                pair.first
            ));
        }
        for (over, within) in
            [(pair.first, Within::First), (pair.second, Within::Second)]
        {
            params.push(Param {
                name: over.to_string(),
                domain: squash(pair.domain),
                within,
                said: fors[0].clone(),
            });
        }
    }
    let pairs = pair.map(|p| squash(p.domain));
    let each = if pairs.is_some() {
        &[]
    } else {
        fors.as_slice()
    };
    for (at, piece) in each.iter().enumerate() {
        let Some(f) = for_one(piece) else {
            return Route::no(format!(
                "define {name}({said}) says `for {piece}`, which is not `x ∈ D`"
            ));
        };
        if names.get(at).map(String::as_str) != Some(f.over) {
            return Route::no(format!(
                "define {name}({said}) gives the domain of {}",
                f.over
            ));
        }
        // `for X ⊆ A` is `for X ∈ 𝒫A`: X runs over the parts of A.
        let within = if f.how == '⊆' {
            Within::Parts
        } else {
            Within::Members
        };
        params.push(Param {
            name: f.over.to_string(),
            domain: squash(f.domain),
            within,
            said: piece.clone(),
        });
    }
    if params.len() != names.len() {
        return Route::no(format!(
            "define {name}({said}) says the domain of {} of its {} arguments",
            params.len(),
            names.len()
        ));
    }
    Built(DefineParts::One(Define {
        name,
        head: m.head.to_string(),
        body,
        params,
        pairs,
        kind,
    }))
}

/// The opening of a define of a phrase: its name, and what follows the
/// colon after the name.
struct PhraseHead<'t> {
    name: &'t str,
    rest: &'t str,
}

/// The line read as a define of a phrase, `define <name>: …`, where the
/// define's first word is a name closed by a colon; None for any other
/// line. A define of a term names a letter, which takes no colon.
fn phrase_head(said: &str) -> Option<PhraseHead<'_>> {
    let rest = said.strip_prefix("define")?;
    let rest = rest.strip_prefix(char::is_whitespace)?.trim_start();
    let first = rest.split_whitespace().next()?;
    let name = first.strip_suffix(':')?;
    super::skeleton::is_name(name).then_some(PhraseHead {
        name,
        rest: rest[first.len()..].trim_start(),
    })
}

/// A define of a phrase read into its parts; or a decline saying what is
/// wrong with it. The phrase opens with a slot, `is` and `a` or `an`, then a
/// word or an attached slot; a word of two letters or more is a word, a
/// letter a slot, and a letter joined to the word after it by a hyphen an
/// attached slot. Slots are never side by side, and there are as many as the
/// phrase writes, up to one for each sort variable. Which letters the
/// meaning uses is the checker's to compare, since only a reading of the
/// meaning says so.
fn phrase_parts(head: PhraseHead<'_>) -> Route<DefineParts> {
    let name = head.name;
    let words: Vec<&str> = head.rest.split_whitespace().collect();
    if words.first().and_then(|w| symbol_head(w)).is_some()
        && words.get(1) == Some(&"=")
    {
        return symbol_recursion_parts(name, &words);
    }
    let names_symbol =
        words.first().and_then(|w| marked(w)).is_some() && words.get(1) == Some(&"is");
    let binds_in_symbol = words
        .first()
        .is_some_and(|w| w.starts_with("Σ(") || w.starts_with("∫("));
    if words.first() == Some(&"the") || names_symbol || binds_in_symbol {
        return noun_phrase_parts(name, &words);
    }
    let Some(at) = words.iter().position(|w| *w == "means") else {
        return Route::no(format!(
            "define {name} says no `means`: a phrase define is `define {name}: <phrase> means <meaning>`"
        ));
    };
    // The meaning ends at a full stop, and each sentence after it says one
    // thing (`SYNTAX.md`, "A long meaning may be followed by sentences").
    let mut sentences = full_stops(&words[at + 1..]).into_iter();
    let after = sentences.next().unwrap_or_default();
    let after = after.as_slice();
    // The comma before `where` closes the meaning and is no part of it.
    let (meaning, kinds_said) = match where_at(after) {
        Some(cut) => {
            let meaning = after[..cut].join(" ");
            let meaning = meaning.strip_suffix(',').unwrap_or(&meaning).to_string();
            (meaning, Some(&after[cut + 1..]))
        }
        None => (after.join(" "), None),
    };
    let following: Vec<String> = sentences.map(|s| s.join(" ")).collect();
    if meaning.is_empty() {
        return Route::no(format!("define {name} says nothing after `means`"));
    }
    let said = &words[..at];
    let phrase = said.join(" ");
    let pieces = if said.first().and_then(|w| binding_opening(w)).is_some() {
        binding_pieces(name, &phrase, said)
    } else {
        worded_pieces(name, &phrase, said)
    };
    let pieces = match pieces {
        Built(pieces) => pieces,
        Declined(d) => return Declined(d),
    };
    let mut made = Phrase {
        name: name.to_string(),
        pieces,
        meaning,
        kinds: Vec::new(),
        statements: Vec::new(),
        ranges: Vec::new(),
        chosen: Vec::new(),
        names: PhraseNames::Statement,
        conditions: Vec::new(),
        rules: Vec::new(),
    };
    let slots = made.slots();
    let mut pieces: Vec<String> = Vec::new();
    if let Some(said) = kinds_said {
        let text = said.join(" ");
        if text.is_empty() {
            return Route::no(format!("define {name} says nothing after `where`"));
        }
        pieces.extend(range_pieces(&text));
    }
    let mut chosen: Vec<ChosenWith> = Vec::new();
    let mut statements: Vec<String> = Vec::new();
    for sentence in following {
        match chosen_with(&sentence) {
            Some(with) => chosen.push(with),
            None if is_where_piece(&sentence) => pieces.push(sentence),
            None => statements.push(sentence),
        }
    }
    let said = match slot_kinds(name, &pieces, &slots) {
        Built(said) => said,
        Declined(d) => return Declined(d),
    };
    made.chosen = chosen;
    made.statements = statements;
    made.kinds = said.kinds;
    made.ranges = said.ranges;
    Built(DefineParts::Phrase(made))
}

/// The words after a phrase define's `means`, cut into sentences at each
/// word closed by a full stop outside every bracket, the full stop dropped:
/// the meaning, then each sentence after it. Words after the last full stop
/// are a sentence of their own.
fn full_stops<'w>(words: &[&'w str]) -> Vec<Vec<&'w str>> {
    let mut out: Vec<Vec<&'w str>> = Vec::new();
    let mut sentence: Vec<&'w str> = Vec::new();
    let mut depth = 0i32;
    for w in words {
        for c in w.chars() {
            match c {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                _ => {}
            }
        }
        match w.strip_suffix('.').filter(|_| depth == 0) {
            Some(last) => {
                if !last.is_empty() {
                    sentence.push(last);
                }
                out.push(mem::take(&mut sentence));
            }
            None => sentence.push(w),
        }
    }
    if !sentence.is_empty() {
        out.push(sentence);
    }
    out
}

/// A sentence after a phrase define's meaning read as `<letter> is also
/// chosen with <condition>`; None for any other sentence.
fn chosen_with(sentence: &str) -> Option<ChosenWith> {
    let words: Vec<&str> = sentence.split_whitespace().collect();
    let [letter, "is", "also", "chosen", "with", ..] = words.as_slice() else {
        return None;
    };
    let with = words[5..].join(" ");
    (is_one_name(letter) && !with.is_empty()).then(|| ChosenWith {
        letter: letter.to_string(),
        with,
    })
}

/// The pieces of a phrase that opens with a letter, `said` its words before
/// `means`: the letter, then `is` and `a` or `an`, `is`, or a verb, then
/// words, slots and attached slots. Or a decline saying what is wrong with
/// it.
fn worded_pieces(name: &str, phrase: &str, said: &[&str]) -> Route<Vec<Piece>> {
    let Some(opening) = opening_of(said) else {
        return Route::no(format!(
            "define {name}: {} is not a phrase of the form `<letter> is a …`, `<letter> is …`, `<letter> <verb> …` or `<word>(<letter> → <slot>) …`",
            repr(phrase)
        ));
    };
    let mut pieces = vec![
        slot_run(said[0]).unwrap_or_else(|| Piece::Slot(said[0].to_string())),
        Piece::Word(said[1].to_string()),
    ];
    if opening == Opening::Article {
        pieces.push(Piece::Word(said[2].to_string()));
    }
    let first = pieces.len();
    for &w in &said[first..] {
        let Some(piece) = phrase_piece(w) else {
            return Route::no(format!(
                "define {name}: {} in its phrase is neither a word, a letter, nor a letter joined to a word by a hyphen",
                repr(w)
            ));
        };
        pieces.push(piece);
    }
    // After `is`, with or without its article, a word or an attached slot
    // comes before any slot: `n is a triangular number`, `U is open`. A verb
    // may take a slot at once, `d divides n`.
    if opening != Opening::Verb && pieces[first].is_slot() {
        return Route::no(format!(
            "define {name}: a word follows `{}` before any slot, as in `n is a triangular number` or `U is open`, or a slot joined to one, as in `z is an n-th root of w`",
            said[first - 1]
        ));
    }
    match slots_apart(name, phrase, &pieces) {
        Built(()) => Built(pieces),
        Declined(d) => Declined(d),
    }
}

/// The word and the letter a phrase binding a letter opens with, `lim` and
/// `x` of `lim(x`; None for any other word.
fn binding_opening(w: &str) -> Option<(&str, &str)> {
    let (word, letter) = w.split_once('(')?;
    (is_phrase_word(word) && is_one_name(letter)).then_some((word, letter))
}

/// The pieces of a phrase that binds a letter, `said` its words before
/// `means`: `lim(x → a) f(x) = L`, a word, a bracket, the letter, `→` and a
/// slot closing the bracket, then a slot applied to the letter, `=` and a
/// slot (`SYNTAX.md`, "A phrase may bind a letter"). The letter is written
/// twice, as the function's letter of `the function P on A with P(x) = e`
/// is, and is none of the slots. Or a decline saying what is wrong with it.
fn binding_pieces(name: &str, phrase: &str, said: &[&str]) -> Route<Vec<Piece>> {
    let shape = format!(
        "define {name}: a phrase binding a letter is written as `lim(x → a) f(x) = L`, a word, a bracket, the letter, `→` and a slot or ∞ closing the bracket, then a slot applied to the letter, `=` and a slot, and {} is not",
        repr(phrase)
    );
    let [opening, arrow, closing, applied, equals, value] = said else {
        return Route::no(shape);
    };
    let read = binding_opening(opening).and_then(|(word, letter)| {
        let point = closing.strip_suffix(')')?;
        let slot = match point {
            "∞" => None,
            _ => Some(point).filter(|s| is_one_name(s)),
        };
        let (function, argument) = applied.split_once('(')?;
        let argument = argument.strip_suffix(')')?;
        let fits = (slot.is_some() || point == "∞")
            && *arrow == "→"
            && *equals == "="
            && is_one_name(function)
            && is_one_name(argument)
            && is_one_name(value);
        fits.then_some((word, letter, slot, function, argument))
    });
    let Some((word, letter, slot, function, argument)) = read else {
        return Route::no(shape);
    };
    if argument != letter {
        return Route::no(format!(
            "define {name}: {} applies {function} to {argument}, and the letter its phrase binds is {letter}: the letter is written once more, as the argument of the slot after the bracket",
            repr(applied)
        ));
    }
    let (function, bound) = (function.to_string(), letter.to_string());
    let applied = match slot {
        Some(_) => Piece::Applied {
            slot: function,
            letter: bound,
        },
        None => Piece::Mapped {
            slot: function,
            letter: bound,
        },
    };
    let pieces = vec![
        Piece::Binding {
            word: word.to_string(),
            letter: letter.to_string(),
            slot: slot.map(String::from),
        },
        applied,
        Piece::Word("=".to_string()),
        Piece::Slot(value.to_string()),
    ];
    if pieces.iter().flat_map(Piece::slots).any(|s| s == letter) {
        return Route::no(format!(
            "define {name}: the letter {letter} its phrase binds stands in a slot of it too"
        ));
    }
    match slots_apart(name, phrase, &pieces) {
        Built(()) => Built(pieces),
        Declined(d) => Declined(d),
    }
}

/// The pieces of the symbol of a series, `said` its words before `is`:
/// `Σ(k = m to ∞) t(k)`, the letter, `=` and a slot, `to ∞` closing the
/// bracket, then a slot applied to the letter (`SYNTAX.md`, "A symbol may
/// bind a letter"). Or a decline saying what is wrong with it.
fn series_pieces(name: &str, phrase: &str, said: &[&str]) -> Route<Vec<Piece>> {
    let read = match said {
        [opening, "=", from, "to", "∞)", applied] => {
            opening.strip_prefix("Σ(").and_then(|letter| {
                let (function, argument) =
                    applied.strip_suffix(')')?.split_once('(')?;
                let names = [letter, *from, function, argument];
                (names.iter().all(|n| is_one_name(n)) && argument == letter)
                    .then_some((letter, *from, function))
            })
        }
        _ => None,
    };
    let Some((letter, from, function)) = read else {
        return Route::no(format!(
            "define {name}: the symbol of a series is written as `Σ(k = m to ∞) t(k)`, a letter, `=` and a slot, `to ∞` closing the bracket, then a slot applied to the letter, and {} is not",
            repr(phrase)
        ));
    };
    if letter == from || letter == function {
        return Route::no(format!(
            "define {name}: the letter {letter} its phrase binds stands in a slot of it too"
        ));
    }
    let pieces = vec![
        Piece::Series {
            letter: letter.to_string(),
            from: from.to_string(),
        },
        Piece::Mapped {
            slot: function.to_string(),
            letter: letter.to_string(),
        },
    ];
    match slots_apart(name, phrase, &pieces) {
        Built(()) => Built(pieces),
        Declined(d) => Declined(d),
    }
}

/// The pieces of the symbol of an integral, `said` its words before `is`:
/// `∫(a to b) f(t) dt`, the ends, a slot applied to the letter, and `d` with
/// the letter. Or a decline saying what is wrong with it.
fn integral_pieces(name: &str, phrase: &str, said: &[&str]) -> Route<Vec<Piece>> {
    let read = match said {
        [opening, "to", to, applied, closing] => opening
            .strip_prefix("∫(")
            .zip(to.strip_suffix(')'))
            .zip(closing.strip_prefix('d'))
            .and_then(|((from, to), letter)| {
                let (function, argument) =
                    applied.strip_suffix(')')?.split_once('(')?;
                let names = [from, to, function, letter];
                (names.iter().all(|n| is_one_name(n)) && argument == letter)
                    .then_some((from, to, function, letter))
            }),
        _ => None,
    };
    let Some((from, to, function, letter)) = read else {
        return Route::no(format!(
            "define {name}: the symbol of an integral is written as `∫(a to b) f(t) dt`, two slots in the bracket, a slot applied to a letter, then `d` and the letter, and {} is not",
            repr(phrase)
        ));
    };
    if [from, to, function].contains(&letter) {
        return Route::no(format!(
            "define {name}: the letter {letter} its phrase binds stands in a slot of it too"
        ));
    }
    let pieces = vec![
        Piece::Integral {
            from: from.to_string(),
            to: to.to_string(),
        },
        Piece::Mapped {
            slot: function.to_string(),
            letter: letter.to_string(),
        },
        Piece::Differential {
            letter: letter.to_string(),
        },
    ];
    match slots_apart(name, phrase, &pieces) {
        Built(()) => Built(pieces),
        Declined(d) => Declined(d),
    }
}

/// Whether a phrase's slots stand apart: a word between any two, or `«…»`
/// marking them as slots side by side, and no letter in two slots. A
/// decline says which is wrong.
fn slots_apart(name: &str, phrase: &str, pieces: &[Piece]) -> Route<()> {
    let adjacent = pieces
        .windows(2)
        .any(|w| w[0].is_slot() && !matches!(w[1], Piece::Word(_)));
    if adjacent {
        return Route::no(format!(
            "define {name}: two slots stand side by side in {}, and a word goes between them, or `«…»` marks them as slots side by side, as in `M is the midpoint of «AB»`",
            repr(phrase)
        ));
    }
    let slots: Vec<&str> = pieces.iter().flat_map(Piece::slots).collect();
    if let Some(twice) = slots
        .iter()
        .enumerate()
        .find(|(i, s)| slots[..*i].contains(s))
    {
        return Route::no(format!(
            "define {name}: the letter {} stands in two slots of its phrase",
            twice.1
        ));
    }
    Built(())
}

/// A define of a phrase naming a value read into its parts, `words` the
/// define's words after its name: `the`, the rest of the phrase, `is`, the
/// value, and a `for` part giving each slot, in the order the phrase writes
/// them, what it must be (`SYNTAX.md`, "A define may name a value in
/// words"). Or a decline saying what is wrong with it.
fn noun_phrase_parts(name: &str, words: &[&str]) -> Route<DefineParts> {
    let Some(at) = words.iter().position(|w| *w == "is") else {
        return Route::no(format!(
            "define {name} says no `is`: a define naming a value is `define {name}: the <phrase> is <term>, for <conditions>`"
        ));
    };
    let said = &words[..at];
    let phrase = said.join(" ");
    if let [symbol] = said {
        if let Some(piece) = marked(symbol) {
            return value_parts(name, vec![piece], &words[at + 1..]);
        }
    }
    let symbol = match said.first() {
        Some(w) if w.starts_with("Σ(") => Some(series_pieces(name, &phrase, said)),
        Some(w) if w.starts_with("∫(") => Some(integral_pieces(name, &phrase, said)),
        _ => None,
    };
    match symbol {
        Some(Built(pieces)) => return value_parts(name, pieces, &words[at + 1..]),
        Some(Declined(d)) => return Declined(d),
        None => {}
    }
    let mut pieces = vec![Piece::Word("the".to_string())];
    for &w in &said[1..] {
        let Some(piece) = phrase_piece(w) else {
            return Route::no(format!(
                "define {name}: {} in its phrase is neither a word, a letter, nor a letter joined to a word by a hyphen",
                repr(w)
            ));
        };
        pieces.push(piece);
    }
    if !matches!(pieces.get(1), Some(Piece::Word(_))) {
        return Route::no(format!(
            "define {name}: a word follows `the` before any slot, as in `the average of a and b`"
        ));
    }
    if let Declined(d) = slots_apart(name, &phrase, &pieces) {
        return Declined(d);
    }
    value_parts(name, pieces, &words[at + 1..])
}

/// A define naming a value read on from its phrase, `pieces`, and `after`,
/// the words after its `is`: the value, then a `for` part giving each slot,
/// in the order the phrase writes them, what it must be. Or a decline
/// saying what is wrong with it.
fn value_parts(name: &str, pieces: Vec<Piece>, after: &[&str]) -> Route<DefineParts> {
    let Some(cut) = for_part_at(after) else {
        return Route::no(format!(
            "define {name}: its value is followed by a `for` part giving each slot of its phrase what it must be, `, for n ∈ ℕ₀`"
        ));
    };
    let value = after[..cut].join(" ");
    let value = value.strip_suffix(',').unwrap_or(&value).to_string();
    if value.is_empty() {
        return Route::no(format!("define {name} says nothing after `is`"));
    }
    let mut made = Phrase {
        name: name.to_string(),
        pieces,
        meaning: value,
        kinds: Vec::new(),
        statements: Vec::new(),
        ranges: Vec::new(),
        chosen: Vec::new(),
        names: PhraseNames::Value,
        conditions: Vec::new(),
        rules: Vec::new(),
    };
    match for_part(name, &mut made, &after[cut + 1..].join(" ")) {
        Built(()) => Built(DefineParts::Phrase(made)),
        Declined(d) => Declined(d),
    }
}

/// A `for` part cut into `made`, one condition to each slot in the order
/// the phrase writes them: `f a function from reals to reals`, which is
/// words and says a kind, into its kinds; any other, a formula, into its
/// conditions as written, with the slot its place gives it, for the
/// checker to read (`structure::check_conditions`). A decline says what is
/// wrong with it.
fn for_part(name: &str, made: &mut Phrase, fors: &str) -> Route<()> {
    let slots: Vec<String> = made.slots().into_iter().map(String::from).collect();
    let pieces = for_pieces(fors);
    if pieces.len() != slots.len() {
        return Route::no(format!(
            "define {name}: its `for` part gives {} condition(s), and its phrase has {} slot(s), {}: one to each, in that order",
            pieces.len(),
            slots.len(),
            slots.join(", ")
        ));
    }
    for (piece, slot) in pieces.iter().zip(&slots) {
        match function_said(piece) {
            Some((said, kind)) if said == *slot => made.kinds.push(SlotKind {
                slot: slot.clone(),
                kind,
            }),
            Some((said, _)) => {
                return Route::no(format!(
                    "define {name}: its `for` part says {said} is a function where its phrase's slot is {slot}: one condition to each slot, in the order the phrase writes them"
                ))
            }
            None => made.conditions.push(ForCondition {
                slot: slot.clone(),
                said: piece.clone(),
            }),
        }
    }
    Built(())
}

/// A define giving a symbol by recursion read into its parts, `words` the
/// define's words after its name: rules `f⁽⁰⁾ = f, f⁽ᵏ⁺¹⁾ = (f⁽ᵏ⁾)′`, each
/// head the symbol at a numeral or at its index plus a numeral, then a
/// `for` part giving the function and then the index, whose letter is the
/// index's (`SYNTAX.md`). This cuts the define into its parts and no more:
/// where each head gives its value, the set the index runs over, whether
/// the rules give one value at each index and whether each call is below
/// its head are read from the trees (`structure::check_symbol_recursion`).
/// Or a decline saying what is wrong with it.
fn symbol_recursion_parts(name: &str, words: &[&str]) -> Route<DefineParts> {
    let Some(cut) = for_part_at(words) else {
        return Route::no(format!(
            "define {name}: its rules are followed by a `for` part giving the function and the index, `, for f a function from reals to reals, k ∈ ℕ₀`"
        ));
    };
    let said = words[..cut].join(" ");
    let said = said.strip_suffix(',').unwrap_or(&said);
    let mut rules: Vec<SymbolRule> = Vec::new();
    let mut stem: Option<SymbolWord> = None;
    for rule in for_pieces(said) {
        let read = rule.split_once(" = ").and_then(|(head, value)| {
            let symbol = symbol_head(str::trim(head))?;
            Some((head, symbol, value))
        });
        let Some((head, symbol, value)) = read else {
            return Route::no(format!(
                "define {name}: {} is no rule `f⁽⁰⁾ = …` or `f⁽ᵏ⁺¹⁾ = …`",
                repr(&rule)
            ));
        };
        if stem
            .as_ref()
            .is_some_and(|first| !first.same_symbol(&symbol))
        {
            return Route::no(format!(
                "define {name}: its rules' heads write more than one symbol"
            ));
        }
        stem.get_or_insert(symbol);
        rules.push(SymbolRule {
            head: str::trim(head).to_string(),
            value: str::trim(value).to_string(),
        });
    }
    let fors = words[cut + 1..].join(" ");
    let index = for_pieces(&fors)
        .get(1)
        .and_then(|p| p.split_whitespace().next().map(String::from));
    let (Some(SymbolWord { slot, mark, .. }), Some(index)) = (stem, index) else {
        return Route::no(format!(
            "define {name}: its `for` part gives the function and then the index, `, for f a function from reals to reals, k ∈ ℕ₀`"
        ));
    };
    let mut made = Phrase {
        name: name.to_string(),
        pieces: vec![Piece::Marked {
            slot,
            mark,
            index: Some(index),
        }],
        meaning: rules.last().map(|r| r.value.clone()).unwrap_or_default(),
        kinds: Vec::new(),
        statements: Vec::new(),
        ranges: Vec::new(),
        chosen: Vec::new(),
        names: PhraseNames::Value,
        conditions: Vec::new(),
        rules,
    };
    match for_part(name, &mut made, &fors) {
        Built(()) => Built(DefineParts::Phrase(made)),
        Declined(d) => Declined(d),
    }
}

/// A word cut as a symbol is written (`GRAMMAR.md`, `<symbol pattern>`): a
/// letter, then a mark, then an index raised in brackets, at least one of
/// the two after the letter.
struct SymbolWord {
    /// The letter, f.
    slot: String,
    /// The mark after it, ′ of `f′` or † of `f†⁽ᵏ⁾`.
    mark: Option<char>,
    /// The raised run in brackets written plainly, `k+1` of `f⁽ᵏ⁺¹⁾`, which
    /// is read as a tree where it is a formula.
    index: Option<String>,
}

/// `w` cut as a symbol; None for any other word.
fn symbol_word(w: &str) -> Option<SymbolWord> {
    let (before, index) = match w.split_once('⁽') {
        Some((before, raised)) => {
            (before, Some(lowered_run(raised.strip_suffix('⁾')?)?))
        }
        None => (w, None),
    };
    let last = before.chars().last()?;
    let (stem, mark) = if is_mark(last) {
        (&before[..before.len() - last.len_utf8()], Some(last))
    } else {
        (before, None)
    };
    if !is_one_name(stem) || stem.contains('′') || (mark.is_none() && index.is_none())
    {
        return None;
    }
    Some(SymbolWord {
        slot: stem.to_string(),
        mark,
        index,
    })
}

/// The characters the defines of a proof file's `text` write that no
/// notation record need: the marks of the symbols they give, † of `define
/// difference: f† is …`, and the `«` and `»` that mark slots side by side.
pub fn defined_marks(text: &str) -> Vec<char> {
    super::lines::read_lines(text)
        .iter()
        .filter(|line| line.text.starts_with("define "))
        .filter_map(|line| match define_parts(&line.text) {
            Built(DefineParts::Phrase(p)) => Some(p.pieces),
            _ => None,
        })
        .flatten()
        .flat_map(|piece| match piece {
            Piece::Marked { mark, .. } => mark.into_iter().collect(),
            Piece::Run { .. } => vec!['«', '»'],
            Piece::Binding { slot: None, .. } => vec!['→', '∞'],
            Piece::Series { .. } => vec!['Σ', '∞'],
            Piece::Integral { .. } => vec!['∫'],
            _ => Vec::new(),
        })
        .collect()
}

/// Whether `c` may mark a symbol: one character that is no letter, digit,
/// bracket, raised or lowered character, space or punctuation of the
/// line. Whether another notation writes it as a token is the checker's to
/// ask (`structure::check_phrases`).
fn is_mark(c: char) -> bool {
    !c.is_alphanumeric()
        && !c.is_whitespace()
        && !"()[]{}⟨⟩⁽⁾₍₎,.:;_-".contains(c)
        && lowered_run(&c.to_string()).is_none()
}

/// A rule's head cut as a symbol, f, † and k+1 of `f†⁽ᵏ⁺¹⁾`: a symbol with
/// an index, which is read as a tree with the rule. None for any other
/// word.
fn symbol_head(w: &str) -> Option<SymbolWord> {
    symbol_word(w).filter(|said| said.index.is_some())
}

impl SymbolWord {
    /// Whether two heads write one symbol, the same letter and mark, at
    /// whatever index.
    fn same_symbol(&self, other: &SymbolWord) -> bool {
        self.slot == other.slot && self.mark == other.mark
    }
}

/// A word read as a symbol a define may give, `f′`, `f†`, `f⁽ᵏ⁾` or
/// `f†⁽ᵏ⁾`, whose index, where it has one, is a letter. None for any other
/// word.
fn marked(w: &str) -> Option<Piece> {
    let said = symbol_word(w)?;
    if said
        .index
        .as_deref()
        .is_some_and(|i| !is_one_name(i) || i.contains('′'))
    {
        return None;
    }
    Some(Piece::Marked {
        slot: said.slot,
        mark: said.mark,
        index: said.index,
    })
}

/// A condition of a `for` part in words, `f a function from reals to
/// reals`: the letter it speaks of and the kind it says. None for any
/// other, which is a formula.
fn function_said(piece: &str) -> Option<(String, KindSaid)> {
    let words: Vec<&str> = piece.split_whitespace().collect();
    let [slot, "a", "function", "from", from, "to", to] = words.as_slice() else {
        return None;
    };
    let kind = KindSaid::Function {
        from: Thing::read(from)?,
        to: Thing::read(to)?,
    };
    Some((slot.to_string(), kind))
}

/// Where a value ends and its `for` part begins: the last word `for` after
/// a word closed by a comma, outside every bracket, counted from the first
/// word after `is`, the comma's word included before it. None where there
/// is no `for` part.
fn for_part_at(words: &[&str]) -> Option<usize> {
    let mut depth = 0i32;
    let mut cut = None;
    for (at, w) in words.iter().enumerate() {
        if *w == "for" && depth == 0 && at > 0 && words[at - 1].ends_with(',') {
            cut = Some(at);
        }
        for c in w.chars() {
            match c {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                _ => {}
            }
        }
    }
    cut
}

/// How a phrase opens after its first slot (`GRAMMAR.md`, `<phrase>`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Opening {
    /// `is a` or `is an` and a noun: `n is a triangular number`.
    Article,
    /// `is` and another word: `U is open`, `f is continuous on D`.
    Is,
    /// A verb: `f tends to L at c`, `f has derivative L at c`.
    Verb,
}

/// How the words before `means` open, or None where they open no phrase:
/// a letter, then `is a`/`is an` and a word, `is` and a word, or a verb.
fn opening_of(said: &[&str]) -> Option<Opening> {
    let [slot, linking, rest @ ..] = said else {
        return None;
    };
    if !is_one_name(slot) && slot_run(slot).is_none() {
        return None;
    }
    if *linking == "is" {
        return match rest {
            [article, _, ..] if *article == "a" || *article == "an" => {
                Some(Opening::Article)
            }
            [_, ..] => Some(Opening::Is),
            [] => None,
        };
    }
    is_verb(linking).then_some(Opening::Verb)
}

/// Whether `w` is a verb a phrase may open with: a word of letters other
/// than `is` that ends in `s`, as `tends`, `has` and `divides` do.
fn is_verb(w: &str) -> bool {
    w != "is"
        && w.chars().count() >= 2
        && w.chars().all(char::is_alphabetic)
        && w.ends_with('s')
}

/// A verb's plain form, which its negation writes after `does not`: the
/// final `s` dropped, or `es` after s, x, z, ch or sh, and `has` gives
/// `have` (`GRAMMAR.md`).
pub fn plain_form(verb: &str) -> String {
    if verb == "has" {
        return "have".to_string();
    }
    let Some(stem) = verb.strip_suffix('s') else {
        return verb.to_string();
    };
    match stem.strip_suffix('e') {
        Some(before)
            if ["s", "x", "z", "ch", "sh"]
                .iter()
                .any(|end| before.ends_with(end)) =>
        {
            before.to_string()
        }
        _ => stem.to_string(),
    }
}

/// Where a phrase's meaning ends and its `where` part begins: the word
/// `where` after a word closed by a comma, outside every bracket. None where
/// the define has no `where` part.
fn where_at(words: &[&str]) -> Option<usize> {
    let mut depth = 0i32;
    for (at, w) in words.iter().enumerate() {
        let opened = depth;
        for c in w.chars() {
            match c {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                _ => {}
            }
        }
        let closed_by_comma = at > 0 && words[at - 1].ends_with(',');
        if *w == "where" && opened == 0 && closed_by_comma {
            return Some(at);
        }
    }
    None
}

/// What a piece of a `where` part says its one slot is, a list of slots
/// apart (`listed_slots`); None for a piece that says no such thing.
fn slot_kind_said(piece: &str) -> Option<KindSaid> {
    let words: Vec<&str> = piece.split_whitespace().collect();
    match words.as_slice() {
        [_, "is", "a", "set"] => Some(KindSaid::Set),
        [_, "is", "a", "group", "with", "operation", _, "and", "identity", identity]
            if is_one_name(identity) =>
        {
            Some(KindSaid::Group {
                identity: identity.to_string(),
            })
        }
        [_, "is", "a", "function", "from", from, "to", to] => {
            match (Thing::read(from), Thing::read(to)) {
                (Some(from), Some(to)) => Some(KindSaid::Function { from, to }),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Whether a sentence after a phrase define's meaning is one a `where` part
/// could hold, saying what a slot is or what letters range over, and so no
/// statement.
fn is_where_piece(sentence: &str) -> bool {
    listed_slots(sentence).is_some()
        || range_said(sentence).is_some()
        || slot_kind_said(sentence).is_some()
}

/// What a phrase define's `where` part says: the kind of each slot it
/// names, and each range of letters its meaning's quantifiers bind.
struct WherePart {
    kinds: Vec<SlotKind>,
    ranges: Vec<RangeSaid>,
}

/// The pieces of a phrase's define that say what its slots are and what
/// letters range over: those of its `where` part, cut between commas, and
/// each sentence after its meaning. Read into what they say; or a decline
/// saying what is wrong. Each piece is `<slot> is a set`, `<slot> is a
/// point`, `<slot> is a number` or `<slot> is a function from <things> to
/// <things>`, things being numbers or points, and names a slot of the phrase
/// that no other piece names; or a list of slots, `M, A and B are points` or
/// `ξ, c and x are numbers`; or a range, `ε, δ range over ℝ`, whose letters
/// are no slots and are each given one range.
fn slot_kinds(name: &str, pieces: &[String], slots: &[&str]) -> Route<WherePart> {
    let mut out: Vec<SlotKind> = Vec::new();
    let mut ranges: Vec<RangeSaid> = Vec::new();
    for piece in pieces {
        if let Some(ListedSlots { slots: named, kind }) = listed_slots(piece) {
            for slot in named {
                if let Declined(d) = slot_named_once(name, slot, slots, &out) {
                    return Declined(d);
                }
                out.push(SlotKind {
                    slot: slot.to_string(),
                    kind: kind.clone(),
                });
            }
            continue;
        }
        if let Some(range) = range_said(piece) {
            if let Some(slot) =
                range.letters.iter().find(|l| slots.contains(&l.as_str()))
            {
                return Route::no(format!(
                    "define {name}: its `where` part says {slot} ranges over a set, and {slot} is a slot of its phrase, which a `for all` does not bind"
                ));
            }
            let given = |l: &String| ranges.iter().any(|r| r.letters.contains(l));
            if let Some(twice) = range.letters.iter().find(|l| given(l)) {
                return Route::no(format!(
                    "define {name} says what {twice} ranges over twice"
                ));
            }
            ranges.push(range);
            continue;
        }
        let slot = piece.split_whitespace().next();
        let kind = slot_kind_said(piece).filter(|kind| match kind {
            KindSaid::Group { identity } => !slots.contains(&identity.as_str()),
            _ => true,
        });
        let (Some(kind), Some(slot)) = (kind, slot) else {
            return Route::no(format!(
                "define {name}: {} after `where` is neither `<slot> is a set`, `<slots> are points`, `<slots> are numbers`, `<slot> is a group with operation · and identity <name>`, `<slot> is a function from <numbers or points> to <numbers or points>` nor `<letters> range over <set>`",
                repr(piece)
            ));
        };
        if let Declined(d) = slot_named_once(name, slot, slots, &out) {
            return Declined(d);
        }
        out.push(SlotKind {
            slot: slot.to_string(),
            kind,
        });
    }
    Built(WherePart { kinds: out, ranges })
}

/// Whether a `where` part may name `slot`: a slot of the phrase that none
/// of the kinds said before it names. A decline says which is wrong.
fn slot_named_once(
    name: &str,
    slot: &str,
    slots: &[&str],
    said: &[SlotKind],
) -> Route<()> {
    if !slots.contains(&slot) {
        return Route::no(format!(
            "define {name}: its `where` part names {slot}, which is no slot of its phrase"
        ));
    }
    if said.iter().any(|k| k.slot == slot) {
        return Route::no(format!(
            "define {name}: its `where` part names {slot} twice"
        ));
    }
    Built(())
}

/// The words a piece of a `where` part ends with that say one slot, or each
/// of the slots listed before them, is a point or a number.
struct ListedKind {
    one: &'static str,
    several: &'static str,
    kind: KindSaid,
}

const LISTED_KINDS: [ListedKind; 2] = [
    ListedKind {
        one: " is a point",
        several: " are points",
        kind: KindSaid::Point,
    },
    ListedKind {
        one: " is a number",
        several: " are numbers",
        kind: KindSaid::Number,
    },
];

/// The slots one piece of a `where` part names, and what it says each is.
struct ListedSlots<'p> {
    slots: Vec<&'p str>,
    kind: KindSaid,
}

/// The slots a piece of a `where` part says are points or numbers: M of `M
/// is a point`, and ξ, c and x of `ξ, c and x are numbers`. None for any
/// other piece.
fn listed_slots(piece: &str) -> Option<ListedSlots<'_>> {
    LISTED_KINDS.iter().find_map(|said| {
        let kind = said.kind.clone();
        if let Some(one) = piece.strip_suffix(said.one) {
            let slots = vec![one.trim()];
            return is_one_name(slots[0]).then_some(ListedSlots { slots, kind });
        }
        let slots: Vec<&str> = piece
            .strip_suffix(said.several)?
            .split(',')
            .flat_map(|part| part.split(" and "))
            .map(str::trim)
            .filter(|l| !l.is_empty())
            .collect();
        (slots.len() >= 2 && slots.iter().all(|l| is_one_name(l)))
            .then_some(ListedSlots { slots, kind })
    })
}

/// A piece read as a range, `ε, δ range over ℝ` or `ε, δ and x range over
/// ℝ`: letters listed with commas, the last perhaps after `and`, then
/// `range over` or `ranges over` and a set. None for any other piece.
fn range_said(piece: &str) -> Option<RangeSaid> {
    let words: Vec<&str> = piece.split_whitespace().collect();
    let at = words
        .windows(2)
        .position(|w| matches!(w[0], "range" | "ranges") && w[1] == "over")?;
    let listed = words[..at].join(" ");
    let letters: Vec<String> = listed
        .split(',')
        .flat_map(|part| part.split(" and "))
        .map(|l| l.trim().to_string())
        .collect();
    let set = words[at + 2..].join(" ");
    let named = !letters.is_empty() && letters.iter().all(|l| is_one_name(l));
    (named && !set.is_empty()).then(|| RangeSaid {
        letters,
        set,
        text: piece.to_string(),
    })
}

/// A `where` part cut into its pieces at commas, the letters listed before
/// a range or a list of points or numbers joined to it: `W is a set, ε, δ range over
/// ℝ` is `W is a set` and `ε, δ range over ℝ`, and `M, A, B are points` one
/// piece. A lone word that nothing such follows is a piece of its own.
fn range_pieces(text: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut listed: Vec<&str> = Vec::new();
    for piece in text.split(',').map(str::trim) {
        if piece.split_whitespace().count() == 1 {
            listed.push(piece);
            continue;
        }
        let lists = LISTED_KINDS.iter().any(|k| piece.ends_with(k.several));
        if range_said(piece).is_some() || lists {
            listed.push(piece);
            out.push(listed.join(", "));
        } else {
            out.extend(listed.iter().map(|l| l.to_string()));
            out.push(piece.to_string());
        }
        listed.clear();
    }
    out.extend(listed.iter().map(|l| l.to_string()));
    out
}

/// One word of a phrase after its article as the piece it is: a letter is a
/// slot, a letter joined to a word by a hyphen an attached slot, and a run
/// of letters a word (hyphens inside it, as in one-to-one, allowed); None
/// for anything else.
fn phrase_piece(w: &str) -> Option<Piece> {
    if is_one_name(w) {
        return Some(Piece::Slot(w.to_string()));
    }
    if let Some(run) = slot_run(w) {
        return Some(run);
    }
    if let Some((slot, word)) = w.split_once('-') {
        if is_one_name(slot) && is_phrase_word(word) {
            return Some(Piece::Attached {
                slot: slot.to_string(),
                word: word.to_string(),
            });
        }
    }
    is_phrase_word(w).then(|| Piece::Word(w.to_string()))
}

/// A word with letters marked as slots by `«…»`, two or more and each one
/// name, and no letter outside the marks: `«AB»`, `△«PQR»`. None for any
/// other word.
fn slot_run(w: &str) -> Option<Piece> {
    let (before, rest) = w.split_once('«')?;
    let (inside, after) = rest.split_once('»')?;
    let slots: Vec<String> = inside.chars().map(String::from).collect();
    let fixed = format!("{before}{after}");
    let apart = slots.len() >= 2
        && slots.iter().all(|s| is_one_name(s))
        && !fixed
            .chars()
            .any(|c| c.is_alphanumeric() || c == '«' || c == '»');
    apart.then(|| Piece::Run {
        before: before.to_string(),
        slots,
        after: after.to_string(),
    })
}

/// Whether `w` is a word a phrase may write: letters, two or more, with
/// hyphens only between letters.
fn is_phrase_word(w: &str) -> bool {
    w.chars().count() >= 2
        && w.split('-')
            .all(|part| !part.is_empty() && part.chars().all(char::is_alphabetic))
}

/// The term a let gives and the kind of number it says its name is, where
/// the last piece after a comma outside brackets opens with `a` or `an`: `let
/// m = gcd(s, w), a natural number`. None where the line says no kind.
fn kind_said(body: &str) -> Option<(&str, String)> {
    let mut depth = 0i32;
    let mut cut = None;
    for (at, c) in body.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => cut = Some(at),
            _ => {}
        }
    }
    let at = cut?;
    let kind = squash(&body[at + 1..]);
    (kind.starts_with("a ") || kind.starts_with("an "))
        .then(|| (str::trim(&body[..at]), kind))
}
