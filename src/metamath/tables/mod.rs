//! Reading the rule tables: a fact the page leaves out, built by table.
//!
//! The rule tables are the fourth of the elaborator's six parts
//! (`METAMATH.md`, "How the elaborator is built"), and `rules` holds them
//! as data. This is the code that reads them. Given what is wanted — an
//! equation lifted through a term, a term's membership of a number system, a
//! numeral's, a term's sethood — it looks up the lemma the table names for
//! that shape and builds the proof from it. Nothing here searches: what a
//! table has no entry for is declined, and left to what is tried after.

use std::collections::BTreeSet;

use indexmap::IndexMap;
use num_traits::{ToPrimitive, Zero};

use super::calculators::{Respelling, Revalued};
use super::field::{self, Value};
use super::matcher::ChainLink;
use super::provenance::{from_requires, rests_on_only, MEMBERSHIP};
use super::state::{fit, names_of, Binding, Elaborator};
use super::{linear, Facts, Lines, Written};
use crate::citing::{CodomainAsk, CodomainReason, OnceAsk, OnceReason, Shape};
use crate::corpus::Step;
use crate::formula::symbol::Symbol;
use crate::formula::Node;
use crate::metamath::spell::Proof;
use crate::methods::reals::Trig;
use crate::methods::{reals, surds};
use crate::outcome::{Built, Checked, Declined, Problem, Route};
use crate::rules::{self, lookup, numeral_label, System};
use crate::term::Rpn;
use crate::term::Term;
use crate::{binds, citing, pf, t, take};
pub(in crate::metamath) use introduced::{Holds, RecordedLetter, TypedAt};

mod implied;
mod introduced;
mod writing;

/// Why `built` takes a term no further: it is no operation the closure
/// tables walk, and so an atom of the walk.
const NOT_BUILT: &str =
    "not a sum, difference, product, power, negation or value by cases";

/// One kind of difference the walk in `congruence` closes where two terms
/// are both known and differ in places.
#[derive(Clone, Debug)]
pub enum Row {
    /// An equation in hand says the two are equal.
    Held,
    /// The equation a step cites, which rewrote the place: the line says
    /// `was = now`, or `now = was` where `flip`.
    Cited {
        was: Rpn,
        now: Rpn,
        said: Rpn,
        flip: bool,
    },
    /// The equation a lemma's own hypothesis assumes.
    Assumed { was: Rpn, now: Rpn, under: Rpn },
    /// The two have one standard form.
    Standard,
    /// A term carried to its standard form.
    Toward,
    /// The two are one once an identity element is dropped where it stands,
    /// x + 0 as x: a literal instance and how the page writes it
    /// (`SYNTAX.md`). Nothing else is rewritten.
    Identity,
    /// A term and the same term with its identity elements dropped, the
    /// parts of one carried to the other's (`Elaborator::bared`).
    Bare,
    /// The two are one term but for the order of holes a notation puts in
    /// no order, |AB| and |BA| (`Elaborator::pairs_in_order`). Nothing else
    /// is reordered.
    InNoOrder,
    /// The two are one term but for definitions written out where one
    /// names them: a defined name as its body, a map applied as its rule at
    /// the argument (`Elaborator::closed_written_out`). Nothing else is
    /// rewritten.
    WrittenOut,
    /// The two are one term but for how the build spells it: a defined name
    /// as its body, and a rule of `rules::STANDARD` that asks nothing or
    /// whose asks the record gives (`Elaborator::closed_plainly`). No define
    /// is read at an argument.
    Plainly,
    /// The two are one term but for the letters they bind
    /// (`Elaborator::closed_renamed`). Nothing else is rewritten.
    Renamed,
    /// A map applied read at its argument where the two differ, one side's
    /// rule there, read once or again inside, being the other side
    /// (`Elaborator::closed_read_out`): only the maps `MapsRead` lets each
    /// side read. Nothing else is rewritten.
    ReadOut(MapsRead),
    /// A fact and the same fact in its other form, by its family's lemma
    /// saying the two are one (`rules::OtherForms::both_ways`), where the
    /// checker recorded the two met so (`Rewrite::OtherForm`): X ⊆ B and
    /// X ∈ 𝒫B under "for all X ∈ 𝒫A". Nothing else is rewritten.
    OtherForm,
    /// An equation and the same equation turned round, by `eqcom`, where
    /// the checker recorded the two met turned (`Meeting::turned`).
    Turned,
    /// A product and the same product with its factors the other way, by
    /// `mulcomd`, where the item's record says set.mm writes them so
    /// (`metamath-reads factors swapped`).
    Swapped,
    /// Two values of a function the checker took as one, at a letter a term
    /// around them binds: u(k + 1 − 1) and u(k) inside Σ(k = 1 to n)
    /// (`Elaborator::closed_respelt`).
    Respelt(Vec<Respelling>),
}

/// The maps each of two terms a walk carries one to the other may read as
/// their rule at the argument (`Row::ReadOut`), as the build spells each
/// once its defined names are written out: `given` for the first term,
/// `want` for the second, as the record says each tree reads.
#[derive(Clone, Debug, Default)]
pub struct MapsRead {
    pub given: Vec<Rpn>,
    pub want: Vec<Rpn>,
    /// The other rows the record has the two met by, walked inside a rule
    /// once it is read: the + 0 of h(ξ) = ∏(ξ + 0 − i)ᵖ dropped
    /// (`Row::Identity`), or a set's other form (`Row::OtherForm`).
    pub met_by: Vec<Row>,
}

impl MapsRead {
    /// The two lists for the pair taken the other way round.
    pub fn turned(&self) -> MapsRead {
        MapsRead {
            given: self.want.clone(),
            want: self.given.clone(),
            met_by: self.met_by.clone(),
        }
    }

    /// Whether neither term may read a map.
    pub fn is_empty(&self) -> bool {
        self.given.is_empty() && self.want.is_empty()
    }
}

/// What the walk asks where two terms differ.
#[derive(Clone, Debug)]
pub enum Leaf {
    /// Each row in turn; the first that closes the difference gives the
    /// proof there, and where none does the walk goes a level in.
    Rows(Vec<Row>),
    /// A piece of numerals alone that changed, proved where it stands as a
    /// closed fact: a link of a calculation naming `arithmetic`.
    Arithmetic { what: String, step: Box<Step> },
    /// A closed piece that changed, worked out by real arithmetic where it
    /// stands: a link of a calculation naming `real arithmetic`.
    RealArithmetic { what: String },
}

/// Whether `small` is a set of real matrices and `big` the complex ones of
/// the same size, as `citing::codomain_reason` reads kernel codomains.
pub(in crate::metamath) fn real_in_complex(small: &Rpn, big: &Rpn) -> bool {
    (KernelCodomains { parts: &[] }).real_in_complex(small, big)
}

/// The build's codomains as `citing::codomain_reason` asks of them: kernel
/// terms, and the parts the facts in scope state.
struct KernelCodomains<'p> {
    parts: &'p [PartStated],
}

/// A part a fact in scope states, `X ⊆ Y` or `X ∈ 𝒫Y`, as kernel terms.
struct PartStated {
    /// X, the part.
    small: Rpn,
    /// Y, the set it is a part of.
    big: Rpn,
    /// The fact as the line states it, in whichever of the two spellings.
    said: Rpn,
}

impl CodomainAsk for KernelCodomains<'_> {
    type T = Rpn;

    fn alike(&self, a: &Rpn, b: &Rpn) -> bool {
        a == b
    }

    fn system(&self, set: &Rpn) -> Option<rules::System> {
        set.alone().and_then(rules::System::of_label)
    }

    fn part(&self, small: &Rpn, big: &Rpn) -> bool {
        self.parts
            .iter()
            .any(|p| p.small == *small && p.big == *big)
    }

    fn real_in_complex(&self, small: &Rpn, big: &Rpn) -> bool {
        let (s, b) = (small.tokens(), big.tokens());
        let [first, between @ .., map, co] = s else {
            return false;
        };
        first == "cr"
            && map == "cmap"
            && co == "co"
            && b.first().is_some_and(|x| x == "cc")
            && b[1..] == s[1..]
            && !between.is_empty()
    }
}

/// A chain of lemmas carrying a membership to what it also says: each
/// lemma, what it was bound to, and what it reaches.
#[derive(Clone)]
pub struct Link {
    pub lemma: String,
    pub binding: Option<Binding>,
    pub reached: Term,
    /// What the lemma asks besides the fact it carries: that a class is a
    /// set, as `gsspw` asks of the set a part is a part of (`made_a_set`),
    /// or that a point is a complex number, as `glineon` asks.
    pub sets: Vec<Term>,
}

/// How a caller proves one part of a compound in a number system.
pub type Parts<'p, 'a> =
    dyn FnMut(&mut Elaborator<'a>, &Rpn, &Rpn) -> Checked<Route<Proof>> + 'p;
/// How a caller proves a divisor is not zero.
pub type Nonzero<'p, 'a> =
    dyn FnMut(&mut Elaborator<'a>, &Rpn) -> Checked<Route<Proof>> + 'p;

/// The build's kernel terms as the said-once walk reads them
/// (`citing::OnceAsk`): letters by the lines introducing them, a divisor
/// not zero by what the step wrote (`divisor_written`), and a part stated
/// by a line the step names or a sum said once. A defect met on the way is
/// kept, and stops the step once the walk is done.
struct BuildOnce<'m, 'a> {
    me: &'m mut Elaborator<'a>,
    scope: &'m Rpn,
    facts: &'m Facts,
    /// Which of the record's entries a part the walk takes as it stands
    /// may be held by.
    holds: Holds,
    problem: Option<Problem>,
}

impl BuildOnce<'_, '_> {
    /// Whether a term is a letter the page gives the point sort, as
    /// `let A be a point` does.
    fn is_point(&self, term: &Term) -> bool {
        let said = self.me.rpn(term);
        self.me.names.iter().any(|(name, kernel)| {
            *kernel == said
                && self
                    .me
                    .sorts_now
                    .get(name.as_str())
                    .is_some_and(|sort| sort.is("point"))
        })
    }

    /// What `checked` holds, or None, keeping the first defect.
    fn keep<T>(&mut self, checked: Checked<T>) -> Option<T> {
        match checked {
            Ok(value) => Some(value),
            Err(problem) => {
                if self.problem.is_none() {
                    self.problem = Some(problem);
                }
                None
            }
        }
    }
}

impl OnceAsk for BuildOnce<'_, '_> {
    type T = Term;

    fn shape<'t>(&self, term: &'t Term) -> Shape<'t, Term> {
        if let Built(Value::Exact(v)) = field::closed_value(term) {
            return Shape::Value(v);
        }
        if term.variable().is_some()
            || self.me.introduced_in(&self.me.rpn(term)).is_some()
        {
            return Shape::Letter;
        }
        let kids = term.children();
        match (term.label(), kids.len()) {
            (Some("cneg"), 1) => Shape::Negated(&kids[0]),
            (Some("co"), 3) => {
                match self.me.rpn(&kids[2]).alone().unwrap_or_default() {
                    "caddc" => Shape::Operation("caddc", &kids[0], &kids[1]),
                    "cmin" => Shape::Operation("cmin", &kids[0], &kids[1]),
                    "cmul" => Shape::Operation("cmul", &kids[0], &kids[1]),
                    "cdiv" => Shape::Operation("cdiv", &kids[0], &kids[1]),
                    "cexp" => Shape::Power(&kids[0], &kids[1]),
                    "cbc" => Shape::Whole("cbc", &kids[0], &kids[1]),
                    "cgcd" => Shape::Whole("cgcd", &kids[0], &kids[1]),
                    "clcm" => Shape::Whole("clcm", &kids[0], &kids[1]),
                    _ => Shape::Other,
                }
            }
            (Some("cpi" | "ceu"), 0) => Shape::Real,
            (Some("cfv"), 2) if self.me.rpn(&kids[1]).alone() == Some("cabs") => {
                match kids[0].children() {
                    // The distance |PQ| is |P − Q| of two points; of two
                    // numbers it is an absolute value, |x − c|.
                    [p, q, op]
                        if kids[0].label() == Some("co")
                            && self.me.rpn(op).alone() == Some("cmin")
                            && self.is_point(p)
                            && self.is_point(q) =>
                    {
                        Shape::Distance(p, q)
                    }
                    // ∠PQR is | (P − Q) ang (R − Q) |.
                    [from, to, op]
                        if kids[0].label() == Some("co")
                            && self.me.rpn(op).alone() == Some("cang") =>
                    {
                        match (from.children(), to.children()) {
                            ([p, q, m1], [r, q2, m2])
                                if from.label() == Some("co")
                                    && to.label() == Some("co")
                                    && self.me.rpn(m1).alone() == Some("cmin")
                                    && self.me.rpn(m2).alone() == Some("cmin")
                                    && self.me.rpn(q) == self.me.rpn(q2) =>
                            {
                                Shape::Angle(p, q, r)
                            }
                            _ => Shape::Other,
                        }
                    }
                    _ => Shape::Absolute(&kids[0]),
                }
            }
            (Some("cfv"), 2) if self.me.rpn(&kids[1]).alone() == Some("ccj") => {
                Shape::Conjugate(&kids[0])
            }
            (Some("cfv"), 2) if self.me.rpn(&kids[1]).alone() == Some("cfa") => {
                Shape::Factorial(&kids[0])
            }
            _ if surds::is_root(term) => match field::closed_value(&kids[0]) {
                Built(Value::Exact(v)) if citing::root_taken(&v) => Shape::Real,
                _ => Shape::Other,
            },
            _ if Trig::of(term).is_some() => match reals::closed_value(term) {
                Built(reals::Value::Exact(_)) => Shape::Real,
                _ => Shape::Applied(&kids[0]),
            },
            _ if surds::applies(term, "ce") => Shape::Applied(&kids[0]),
            _ if reals::applies(term, "clog") => match field::closed_value(&kids[0]) {
                Built(Value::Exact(v)) if citing::log_taken(&v) => Shape::Real,
                _ => Shape::Other,
            },
            _ => Shape::Other,
        }
    }

    /// A page letter in scope is in the system the checker recorded it in,
    /// a point in ℂ; a letter the term binds itself, a sum's index, is in
    /// the system of the set its binder gives it, worked out where it was
    /// let in (`let_into`).
    fn letter(&mut self, term: &Term) -> Option<System> {
        let (letter, let_set) = self.me.introduced_in(&self.me.rpn(term))?;
        match self.me.recorded_letter(&letter) {
            Some(RecordedLetter::Number(system)) => Some(system),
            Some(RecordedLetter::Point) => Some(System::C),
            None => let_set.system,
        }
    }

    /// A letter the page gives the point sort, as `let A be a point` does.
    fn point(&mut self, term: &Term) -> bool {
        self.is_point(term)
    }

    fn nonzero(&mut self, divisor: &Term) -> bool {
        let said = self.me.rpn(divisor);
        let written = self.me.divisor_written(&said, self.scope, self.facts);
        self.keep(written)
            .is_some_and(|found| matches!(found, Built(_)))
    }

    /// Whether the reason's lines hold the part as the checker recorded it,
    /// a line stating it or a cited equation (`recorded_hold`); a sum said
    /// once otherwise. A letter its introduction puts in the system is read
    /// as a letter, as the checker reads it (`membership::shown`): a line
    /// saying so too does no work.
    fn said(&mut self, term: &Term, system: System) -> Option<OnceReason> {
        let said = self.me.rpn(term);
        let stated = match self.me.reads_record(term) {
            true => {
                let hold = self.me.recorded_hold(&said, system, self.holds);
                self.keep(hold).flatten().is_some()
            }
            false => {
                let stated = self.me.stated_within(
                    &said,
                    &t!(system.label()),
                    self.scope,
                    self.facts,
                );
                self.keep(stated).flatten().is_some()
            }
        };
        if stated {
            return Some(OnceReason::Stated);
        }
        self.me.said_sums.contains(&said).then_some(OnceReason::Sum)
    }

    /// Whether the subtrahend is a letter held in a range ending at the
    /// minuend (`Elaborator::range_member`), as a sum's index fixed in its
    /// range is.
    fn range_end_less(&mut self, minuend: &Term, subtrahend: &Term) -> bool {
        let (n, k) = (self.me.rpn(minuend), self.me.rpn(subtrahend));
        let member = self.me.range_member(&k, &n, self.scope, self.facts);
        self.keep(member).flatten().is_some()
    }
}

/// `term`, a binder, with the letter at `place` moved to `fresh` wherever
/// it binds. A "for all", a "there is" and a set-builder over a domain bind
/// their letter in their body and not in the domain, which keeps any letter
/// of its own spelt as it is; any other binder has the letter moved
/// throughout.
pub(in crate::metamath) fn moved_letter(
    term: &Term,
    place: usize,
    fresh: &Term,
) -> Option<Term> {
    let letter = term.children()[place].variable()?.to_string();
    // The parts a binder holds outside the letter's reach, its domain, a
    // sum's range, an integral's ends, keep their letters.
    let outside: &[usize] = match (term.label(), place) {
        (Some("wral" | "wrex" | "crab"), 1) => &[2],
        (Some("cmpt"), 0) => &[1],
        (Some("csu" | "cprod"), 2) => &[0],
        _ => &[],
    };
    let kids = term.children();
    let moved = kids
        .iter()
        .enumerate()
        .map(|(at, kid)| {
            if at == place {
                fresh.clone()
            } else if outside.contains(&at) {
                kid.clone()
            } else {
                free_moved(kid, &letter, fresh)
            }
        })
        .collect();
    Some(term.with_children(moved))
}

/// `term` with each free occurrence of `letter` made `fresh`. A part that
/// binds the letter itself, which set.mm writes with the letter as an
/// operand of its own and not under `cv`, keeps it: a map given for F that
/// binds n still binds n when an outer n is moved.
fn free_moved(term: &Term, letter: &str, fresh: &Term) -> Term {
    if let Some(v) = term.variable() {
        return if v == letter {
            fresh.clone()
        } else {
            term.clone()
        };
    }
    let binds_it = term.label() != Some("cv")
        && term.children().iter().any(|c| c.variable() == Some(letter));
    if binds_it {
        return term.clone();
    }
    term.with_children(
        term.children()
            .iter()
            .map(|c| free_moved(c, letter, fresh))
            .collect(),
    )
}
