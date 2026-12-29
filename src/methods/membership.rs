//! Whether a `membership` step holds (`METHODS.md`, membership): a term is
//! in a number system because its parts are. The term is walked as the
//! page says a membership once (`citing::within`: numerals, letters, and
//! what +, −, ·, unary −, a power to a numeral and / build from them), with
//! a quotient's divisor not zero by a line saying so, by being a numeral,
//! or by its parts (`nonzero`).
//! What that walk does not take apart is in a system where a fact says so,
//! where a cited equation puts it beside a term that is, or by the closure
//! table: an operation `rules::WHOLE` names by its target, and a sum over a
//! range by its term at every index.

use std::cell::RefCell;

use indexmap::IndexMap;

use super::terms::Targets;
use crate::checker::record::BoundInside;
use crate::checker::shapes::Shapes;
use crate::citing::{index_system, range_system, Introduced, NonzeroHow, OnceReason};
use crate::formula::symbol::Symbol;
use crate::formula::Node;
use crate::matching::{alike_how, substitute_apart, Binding, Context, DroppedAt};
use crate::notations::{
    ADDITIVE, APPLICATION, BY_CASES, DETERMINANT, DIVIDED, DOT_PRODUCT, EQUALITY,
    FOR_ALL, FUNCTION_TYPE, INTEGER_RANGE, JUXTAPOSITION, MATRIX_ENTRY, MEMBERSHIP,
    MULTIPLICATIVE, NUMBER_SYSTEMS, NUMERAL, ONE_BY_ONE_PRODUCT, POWER, POWERSET,
    PROPERTY_OF, SUBSET, SUM, TRACE, UNARY_MINUS, VECTOR_ENTRY, WITHOUT,
};
use crate::rules::{self, System};
use crate::sorts::introduction::Entries;
use crate::{citing, matching};

/// What a membership is decided from: the facts the step cites and its
/// requires lines above it say, each part of them and what each membership
/// among them implies; the letters the page puts in a number system once;
/// the function types in scope; and the targets that say what operation a
/// term applies.
pub struct Facts<'a> {
    pub facts: &'a [Node],
    pub letters: Introduced,
    /// The letters that run over a range {a, …, b}, a sum's index among
    /// them, with the range they run over.
    pub ranged: IndexMap<String, Range>,
    /// The function types the claim rests on, `f : D → E`, which say a
    /// value of f is in E at a point of D: a type is cited for its values
    /// (`READERS.md`).
    pub typed: &'a [Node],
    /// The function types in scope, which a sum's terms may use as well:
    /// what a type says of a sum's term at each index is no value the page
    /// writes, and the build reads it from the scope there (`in_family`).
    pub in_sums: &'a [Node],
    /// The shape of each matrix and vector the page names, whose entries
    /// are in the system its `let` line says, said once (`entry_shown`).
    pub shapes: &'a Shapes,
    /// The notations' and library functions' targets, which say what
    /// operation a term applies (`Targets::operation`).
    pub targets: &'a Targets,
    pub ctx: &'a Context,
}

/// The ends of a range {a, …, b} a letter runs over.
#[derive(Clone)]
pub struct Range {
    pub start: Node,
    pub end: Node,
}

/// Facts read with their identity elements dropped (`Facts::bared`): the
/// facts and the function types, as a membership is decided from them
/// where the term asked is read so (`shown`). A citation asks `t : {0, …,
/// 0 + 1} → ℝ` at n := 0 of `sum-last`, and k runs over the range ending at
/// 1, so 1 − k ∈ ℕ₀. An identity law holds of a number, so each fact a
/// derivation takes with an element dropped (`BaredFacts::used`) is handed
/// back to the one walk that asks what the element leaves to be one
/// (`checker::formulas::identities_read`). The ranges' ends are read so
/// too: a range is the claim's or a cited item's hypothesis's, whose
/// elements the walk asks of wherever a reason reads them.
pub struct BaredFacts<'a> {
    facts: Vec<Node>,
    letters: Introduced,
    ranged: IndexMap<String, Range>,
    typed: Vec<Node>,
    in_sums: Vec<Node>,
    /// Each fact and type that drops an element, as written and as read.
    dropping: Vec<BaredFact>,
    shapes: &'a Shapes,
    targets: &'a Targets,
    ctx: &'a Context,
}

/// A fact that drops an identity element, as the page writes it and as a
/// membership reads it.
struct BaredFact {
    written: Node,
    bared: Node,
    drops: Vec<DroppedAt>,
}

/// A fact a membership was shown from with identity elements dropped
/// (`BaredFacts::used`): the fact as the page writes it, and each element
/// dropped, placed in it.
#[derive(Clone, Debug)]
pub struct UsedBare {
    pub fact: Node,
    pub drops: Vec<DroppedAt>,
}

impl<'a> Facts<'a> {
    /// These facts with their identity elements dropped.
    pub fn bared(&self) -> BaredFacts<'a> {
        let mut dropping = Vec::new();
        let mut bare = |n: &Node| {
            let bared = matching::bared(n, self.ctx);
            if !bared.drops.is_empty()
                && !dropping
                    .iter()
                    .any(|d: &BaredFact| d.written.spelt_alike(n))
            {
                dropping.push(BaredFact {
                    written: n.clone(),
                    bared: bared.node.clone(),
                    drops: bared.drops,
                });
            }
            bared.node
        };
        let facts = self.facts.iter().map(&mut bare).collect();
        let typed = self.typed.iter().map(&mut bare).collect();
        let in_sums = self.in_sums.iter().map(&mut bare).collect();
        let ends = |n: &Node| matching::bare(n, self.ctx);
        let ranged = self
            .ranged
            .iter()
            .map(|(letter, r)| {
                let range = Range {
                    start: ends(&r.start),
                    end: ends(&r.end),
                };
                (letter.clone(), range)
            })
            .collect();
        BaredFacts {
            facts,
            letters: self.letters.clone(),
            ranged,
            typed,
            in_sums,
            dropping,
            shapes: self.shapes,
            targets: self.targets,
            ctx: self.ctx,
        }
    }
}

/// The number system each letter `formula` binds is in by its binder, as
/// what an identity element dropped inside the binder leaves is asked of:
/// of a "for all" or a "there is" over a set, the set's system, ℤ of k in
/// "for all k ∈ {a, …, b}"; of one over a bound, n of "for all n ≥ N", the
/// system `letters` holds the letter in, and otherwise ℝ, as only a real
/// number is ordered; and of the rule a function's type is written with,
/// the system of the type's domain, k of `(k ↦ k + 0) : {1, …, n} → ℝ`.
///
/// A "for all" or a "there is" over a set letter, x of "for all x ∈ D",
/// takes the system one of `facts` puts the letter's set inside, ℝ of
/// `D ⊆ ℝ`: the facts the reason rests on, which a backend proves the
/// letter's membership from under the binder.
pub fn bound_systems(
    formula: &Node,
    ctx: &Context,
    letters: &Introduced,
    facts: &[Node],
) -> Introduced {
    let mut out = Introduced::new();
    for node in formula.walk() {
        match (node.notation(), node.children()) {
            (FUNCTION_TYPE, [rule, domain, _]) if rule.notation() == PROPERTY_OF => {
                if let Some(system) = citing::set_system(domain, letters) {
                    out.insert(rule.text().to_string(), system);
                }
            }
            (n, [name, over, _])
                if name.is_name()
                    && (ctx.existences.contains(&n) || ctx.universals.contains(&n)) =>
            {
                let system = match over.sort().is("number") {
                    true => Some(
                        letters
                            .get(name.text().as_str())
                            .copied()
                            .unwrap_or(System::R),
                    ),
                    false => citing::set_system(over, letters)
                        .or_else(|| set_inside(over, facts, letters).map(|s| s.system)),
                };
                if let Some(system) = system {
                    out.insert(name.text().to_string(), system);
                }
            }
            _ => {}
        }
    }
    out
}

/// A set put inside a number system by a fact: `D ⊆ ℝ` of D, and ℝ.
struct SetInside<'f> {
    fact: &'f Node,
    system: System,
}

/// The fact among `facts` putting `set` inside a number system, `D ⊆ ℝ`
/// written so or as `D ∈ 𝒫ℝ`, with that system. None where no fact does.
fn set_inside<'f>(
    set: &Node,
    facts: &'f [Node],
    letters: &Introduced,
) -> Option<SetInside<'f>> {
    facts.iter().find_map(|f| {
        let (small, big) = match (f.notation(), f.children()) {
            (SUBSET, [small, big]) => (small, big),
            (MEMBERSHIP, [small, power]) if power.notation() == POWERSET => {
                (small, power.children().first()?)
            }
            _ => return None,
        };
        if !small.spelt_alike(set) {
            return None;
        }
        Some(SetInside {
            fact: f,
            system: citing::set_system(big, letters)?,
        })
    })
}

/// Each letter `left` names that a "for all" or a "there is" of `formula`
/// binds over a set letter put inside a number system by one of `facts`,
/// with that fact (`bound_systems`): x of "for all x ∈ D, …" with `D ⊆ ℝ`.
pub fn bound_inside(
    formula: &Node,
    left: &Node,
    ctx: &Context,
    letters: &Introduced,
    facts: &[Node],
) -> Vec<BoundInside> {
    let named: Vec<String> = left
        .walk()
        .iter()
        .filter(|n| n.is_name())
        .map(|n| n.text().to_string())
        .collect();
    let mut out: Vec<BoundInside> = Vec::new();
    for node in formula.walk() {
        let (n, [name, over, _]) = (node.notation(), node.children()) else {
            continue;
        };
        let binds = name.is_name()
            && (ctx.existences.contains(&n) || ctx.universals.contains(&n));
        if !binds
            || over.sort().is("number")
            || citing::set_system(over, letters).is_some()
        {
            continue;
        }
        let letter = name.text().to_string();
        if !named.contains(&letter) || out.iter().any(|b| b.letter == letter) {
            continue;
        }
        if let Some(inside) = set_inside(over, facts, letters) {
            out.push(BoundInside {
                letter,
                fact: inside.fact.clone(),
            });
        }
    }
    out
}

impl BaredFacts<'_> {
    /// The facts as the membership rules read them.
    pub fn read(&self) -> Facts<'_> {
        Facts {
            facts: &self.facts,
            letters: self.letters.clone(),
            ranged: self.ranged.clone(),
            typed: &self.typed,
            in_sums: &self.in_sums,
            shapes: self.shapes,
            targets: self.targets,
            ctx: self.ctx,
        }
    }

    /// Each fact `shown` takes with an element dropped: those whose reading
    /// the derivation names (`Shown::nodes_mut`).
    pub fn used(&self, shown: &Shown) -> Vec<UsedBare> {
        let mut named: Vec<Node> = Vec::new();
        shown.clone().nodes_mut(&mut |n| named.push(n.clone()));
        self.dropping
            .iter()
            .filter(|d| named.iter().any(|n| n.spelt_alike(&d.bared)))
            .map(|d| UsedBare {
                fact: d.written.clone(),
                drops: d.drops.clone(),
            })
            .collect()
    }

    /// `shown` of `term` in `system` from these facts, with each fact it
    /// takes with an element dropped (`used`).
    pub fn shown(&self, term: &Node, system: System) -> Option<ShownFrom> {
        let shown = shown(term, system, &self.read())?;
        let used = self.used(&shown);
        Some(ShownFrom { shown, used })
    }

    /// Where `decide` holds of these facts, each fact it takes with an
    /// element dropped, for a rule whose derivation names no fact (the
    /// matrix membership rule, `matrix_membership::holds_in`): those it no
    /// longer holds without, read as the page writes them. None where it
    /// does not hold.
    pub fn held(&self, decide: impl Fn(&Facts) -> bool) -> Option<Vec<UsedBare>> {
        if !decide(&self.read()) {
            return None;
        }
        let used = self
            .dropping
            .iter()
            .filter(|d| !decide(&self.without_drop(d).read()))
            .map(|d| UsedBare {
                fact: d.written.clone(),
                drops: d.drops.clone(),
            })
            .collect();
        Some(used)
    }

    /// These facts with `kept` read as the page writes it.
    fn without_drop(&self, kept: &BaredFact) -> BaredFacts<'_> {
        let restore = |list: &[Node]| -> Vec<Node> {
            list.iter()
                .map(|n| match n.spelt_alike(&kept.bared) {
                    true => kept.written.clone(),
                    false => n.clone(),
                })
                .collect()
        };
        BaredFacts {
            facts: restore(&self.facts),
            letters: self.letters.clone(),
            ranged: self.ranged.clone(),
            typed: restore(&self.typed),
            in_sums: restore(&self.in_sums),
            dropping: Vec::new(),
            shapes: self.shapes,
            targets: self.targets,
            ctx: self.ctx,
        }
    }
}

/// A membership shown, and the facts it was shown from with identity
/// elements dropped (`BaredFacts::shown`).
pub struct ShownFrom {
    pub shown: Shown,
    pub used: Vec<UsedBare>,
}

/// How deep a cited equation may carry a term to another, so that two lines
/// saying t = u and u = t end.
const CARRIED: usize = 3;

/// How the page says a term is in a number system (`shown`): the one rule
/// every context asks a membership by (`READERS.md`, membership said once;
/// `SYNTAX.md`), as a derivation a backend proves the membership by.
#[derive(Clone, Debug)]
pub enum Shown {
    /// By the said-once walk (`citing::reason`): what the page says once,
    /// and what +, −, ·, /, powers and the rest build from it. Each part the
    /// walk took as it stands, a `Stated` or `Sum` leaf of `reason`, is in
    /// `taken` with how it is shown, in the order the walk took them.
    Walked {
        reason: OnceReason,
        taken: Vec<ShownPart>,
    },
    /// A cited line states it, of a system inside the one asked.
    Stated { line: Node },
    /// An operation the closure table says gives a whole number
    /// (`rules::WHOLE`, by the term's target): x mod n in ℕ₀ of x ∈ ℤ and
    /// n ∈ ℕ, its two parts in the systems the row asks.
    Whole { op: String, parts: Vec<ShownPart> },
    /// A sum over a range in ℝ or ℂ: by a cited line saying its term at
    /// every point of a set holding the range, or by its term at the index,
    /// the index in the system its range lies in. `index` is the sum's
    /// letter, which `body`'s term holds free.
    Summed {
        index: Node,
        pointwise: Option<Node>,
        body: Option<Box<ShownPart>>,
    },
    /// A power a^e, a in the system and e in ℕ₀, where the walk does not
    /// take the exponent: 2^j ∈ ℤ where a cited line says j ∈ ℕ₀.
    Powered {
        base: Box<ShownPart>,
        exponent: Box<ShownPart>,
    },
    /// A function's value f(x), by the cited type `typed`, f : D → E, E in
    /// the system, and x in D.
    Valued { typed: Node, at: Box<InDomain> },
    /// An entry of `matrix`, a matrix or a vector whose `let` line puts
    /// its entries in `entries`, ℝ or ℂ, said once; its indices are in
    /// range by the entry's condition (`CheckedTheorem::conditions`). A
    /// 1 × 1 product, xᵀ·y or x·y, is the one entry of the product, and
    /// `matrix` is the product itself.
    Entry { matrix: Node, entries: System },
    /// det(`matrix`), in the system of the matrix's entries, ℝ or ℂ, said
    /// once as an entry is: by the `let` lines of the matrices it is built
    /// from.
    Determinant { matrix: Node, entries: System },
    /// tr(`matrix`), the sum of its diagonal entries, in the system of the
    /// matrix's entries, said once as det(`matrix`) is.
    Trace { matrix: Node, entries: System },
    /// A term by cases, each of its values in the system.
    Cased {
        value: Box<ShownPart>,
        otherwise: Box<ShownPart>,
    },
    /// A cited equation puts it beside `other`, which is in the system as
    /// `other_shown` says; `term_left` where the term is the left side.
    Beside {
        equation: Node,
        other: Node,
        term_left: bool,
        other_shown: Box<Shown>,
    },
}

/// A term with how the page says it is in `system`.
#[derive(Clone, Debug)]
pub struct ShownPart {
    pub term: Node,
    pub system: System,
    pub shown: Shown,
}

/// How a function's argument is in the domain its type writes
/// (`Shown::Valued`).
#[derive(Clone, Debug)]
pub enum InDomain {
    /// A domain that is a number system, the argument in it as shown.
    Within(Box<ShownPart>),
    /// The argument is a letter running over the range the domain writes:
    /// a sum's index, or a letter a range introduces.
    Ranged,
    /// A cited line says the argument is in the domain.
    Stated { line: Node },
}

/// How the page says `term` is in `system` by what `facts` give, the one
/// rule every context asks a membership by; None where it does not. The
/// term is read with its identity elements dropped (`SYNTAX.md`, an
/// identity element goes without saying), so 2^(d·1) is the power to the
/// letter d.
///
/// The said-once walk comes first, with only stated lines for the parts it
/// takes as they stand, since a line cited only for what is said once does
/// no work. Otherwise the walk takes each such part by any way the page
/// shows one (`otherwise`): a stated line, the closure, or an equation.
pub fn shown(term: &Node, system: System, facts: &Facts) -> Option<Shown> {
    let term = &matching::bare(term, facts.ctx);
    shown_at(term, system, facts, &Carry::from(CARRIED))
}

/// How far a cited equation may still carry a term on, and the terms the
/// equations so far carried it through, the first term first: a term is
/// not carried back to one of these, so x = y read the other way is not
/// taken for y.
#[derive(Clone)]
struct Carry {
    depth: usize,
    past: Vec<Node>,
}

impl Carry {
    /// At most `depth` equations, none passed through yet.
    fn from(depth: usize) -> Carry {
        Carry {
            depth,
            past: Vec::new(),
        }
    }
}

/// `shown`, as far as `carry` lets an equation carry a term on.
fn shown_at(
    term: &Node,
    system: System,
    facts: &Facts,
    carry: &Carry,
) -> Option<Shown> {
    walked(term, system, facts, carry, Leaves::Stated)
        .or_else(|| walked(term, system, facts, carry, Leaves::Any))
}

/// What the walk takes a part it does not take apart by (`walked`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Leaves {
    /// A cited line stating it.
    Stated,
    /// Any way the page shows a part (`otherwise`).
    Any,
}

/// `Shown::Walked` of `term`, each part the walk takes as it stands taken
/// as `leaves` says; None where the walk does not reach it.
fn walked(
    term: &Node,
    system: System,
    facts: &Facts,
    carry: &Carry,
    leaves: Leaves,
) -> Option<Shown> {
    let taken: RefCell<Vec<ShownPart>> = RefCell::new(Vec::new());
    let nonzero = |d: &Node| nonzero_at(d, facts, carry);
    let said = |t: &Node, s: System| -> Option<OnceReason> {
        // A letter its introduction puts in the system is said once; a
        // line saying so too does no work, and the walk reads the letter.
        if t.is_name()
            && facts
                .letters
                .get(t.text().as_str())
                .is_some_and(|l| l.within(s))
        {
            return None;
        }
        let shown = match leaves {
            Leaves::Stated => {
                stated_by(t, s, facts).map(|line| Shown::Stated { line: line.clone() })
            }
            Leaves::Any => otherwise(t, s, facts, carry),
        }?;
        let reason = shown.reason();
        taken.borrow_mut().push(ShownPart {
            term: t.clone(),
            system: s,
            shown,
        });
        Some(reason)
    };
    // N − k of a letter k running over a range ending at N (`READERS.md`, a
    // letter introduced in a range).
    let range_end_less = |minuend: &Node, subtrahend: &Node| {
        subtrahend.is_name()
            && facts
                .ranged
                .get(subtrahend.text().as_str())
                .is_some_and(|r| same(minuend, &r.end, facts.ctx))
    };
    let reason = citing::reason_within_ranges(
        term,
        system,
        &facts.letters,
        &nonzero,
        &said,
        &range_end_less,
    )?;
    Some(Shown::Walked {
        reason,
        taken: taken.into_inner(),
    })
}

/// How a part the walk does not take apart is in `system`: a cited line
/// states it; the closure puts it there, by an operation the closure table
/// names, a sum, a power, a function's value or a term by cases; or a cited
/// equation puts it beside a term that is. None where none does.
fn otherwise(
    term: &Node,
    system: System,
    facts: &Facts,
    carry: &Carry,
) -> Option<Shown> {
    if let Some(line) = stated_by(term, system, facts) {
        return Some(Shown::Stated { line: line.clone() });
    }
    closed(term, system, facts, carry).or_else(|| beside(term, system, facts, carry))
}

/// `term` in `system` by a row of the closure; None where none puts it
/// there.
fn closed(term: &Node, system: System, facts: &Facts, carry: &Carry) -> Option<Shown> {
    whole_shown(term, system, facts, carry)
        .or_else(|| summed_shown(term, system, facts, carry))
        .or_else(|| powered_shown(term, system, facts, carry))
        .or_else(|| valued_shown(term, system, facts, carry))
        .or_else(|| entry_shown(term, system, facts))
        .or_else(|| determinant_shown(term, system, facts))
        .or_else(|| trace_shown(term, system, facts))
        .or_else(|| cased_shown(term, system, facts, carry))
}

/// `term` in `system` beside the other side of the first cited equation
/// whose other side is, and is no term `carry` already passed through.
fn beside(term: &Node, system: System, facts: &Facts, carry: &Carry) -> Option<Shown> {
    let mut on = Carry {
        depth: carry.depth.checked_sub(1)?,
        past: carry.past.clone(),
    };
    on.past.push(term.clone());
    besides_by(term, facts).into_iter().find_map(|b| {
        if on.past.iter().any(|t| same(t, b.other, facts.ctx)) {
            return None;
        }
        let other_shown = shown_at(b.other, system, facts, &on)?;
        Some(Shown::Beside {
            equation: b.equation.clone(),
            other: b.other.clone(),
            term_left: b.term_left,
            other_shown: Box::new(other_shown),
        })
    })
}

/// `term` in `system` as a `ShownPart`; None where it is not.
fn part_shown(
    term: &Node,
    system: System,
    facts: &Facts,
    carry: &Carry,
) -> Option<ShownPart> {
    Some(ShownPart {
        term: term.clone(),
        system,
        shown: shown_at(term, system, facts, carry)?,
    })
}

/// A term whose operation the closure table says gives a whole number
/// (`rules::WHOLE`), in a system holding ℕ₀, its parts in what the table
/// asks. The operation is read off the term's target, a notation's or a
/// library function's (`Targets::operation`).
fn whole_shown(
    term: &Node,
    system: System,
    facts: &Facts,
    carry: &Carry,
) -> Option<Shown> {
    if !System::N0.within(system) {
        return None;
    }
    let op = facts.targets.operation(term)?;
    let w = rules::WHOLE.iter().find(|w| w.op == op.label)?;
    let ([left, right], Some(left_in), Some(right_in)) = (
        op.parts.as_slice(),
        System::of_label(w.left.system),
        System::of_label(w.right.system),
    ) else {
        return None;
    };
    Some(Shown::Whole {
        op: w.op.to_string(),
        parts: vec![
            part_shown(left, left_in, facts, carry)?,
            part_shown(right, right_in, facts, carry)?,
        ],
    })
}

/// A term by cases, what a define by cases writes out to, in a system
/// where each of its values is: s(x) ∈ ℕ₀ where s is 0 or 1.
fn cased_shown(
    term: &Node,
    system: System,
    facts: &Facts,
    carry: &Carry,
) -> Option<Shown> {
    let (BY_CASES, [value, _, otherwise]) = (term.notation(), term.children()) else {
        return None;
    };
    Some(Shown::Cased {
        value: Box::new(part_shown(value, system, facts, carry)?),
        otherwise: Box::new(part_shown(otherwise, system, facts, carry)?),
    })
}

/// A power a^e in a system the closure table closes under powers, a in it
/// and e in ℕ₀: 2^j ∈ ℤ where j ∈ ℕ₀.
fn powered_shown(
    term: &Node,
    system: System,
    facts: &Facts,
    carry: &Carry,
) -> Option<Shown> {
    let (POWER, [base, exponent]) = (term.notation(), term.children()) else {
        return None;
    };
    rules::closed("cexp", system.label())?;
    Some(Shown::Powered {
        exponent: Box::new(part_shown(exponent, System::N0, facts, carry)?),
        base: Box::new(part_shown(base, system, facts, carry)?),
    })
}

/// A function's value f(x) in a system holding E, where a cited type says
/// `f : D → E` and x is in D.
fn valued_shown(
    term: &Node,
    system: System,
    facts: &Facts,
    carry: &Carry,
) -> Option<Shown> {
    let (APPLICATION, [f, at]) = (term.notation(), term.children()) else {
        return None;
    };
    facts.typed.iter().find_map(|t| {
        let [g, domain, codomain] = t.children() else {
            return None;
        };
        if !same(g, f, facts.ctx)
            || !codomain_system(codomain).is_some_and(|s| s.within(system))
        {
            return None;
        }
        Some(Shown::Valued {
            typed: t.clone(),
            at: Box::new(in_domain_shown(at, domain, facts, carry)?),
        })
    })
}

/// An entry A(i, j) of a matrix, or b(i) of a vector, in a system holding
/// the system of its entries, which the matrix's `let` line or define
/// gives it, or the function whose value B(k) it is, said once
/// (`Shapes::entries_of`). That its indices are in range
/// is the entry's condition, asked where it is written
/// (`checker::formulas::partial`). A 1 × 1 product, xᵀ·y or x·y, is the
/// one entry of itself as a matrix, real where both its sides are.
fn entry_shown(term: &Node, system: System, facts: &Facts) -> Option<Shown> {
    let (matrix, entries) = match (term.notation(), term.children()) {
        (MATRIX_ENTRY | VECTOR_ENTRY, [matrix, ..]) => {
            (matrix, facts.shapes.entries_of(matrix)?)
        }
        (ONE_BY_ONE_PRODUCT | DOT_PRODUCT, [a, b]) => {
            let sides = [facts.shapes.entries_of(a)?, facts.shapes.entries_of(b)?];
            let entries = match sides {
                [Entries::Real, Entries::Real] => Entries::Real,
                _ => Entries::Complex,
            };
            (term, entries)
        }
        _ => return None,
    };
    let entries = match entries {
        Entries::Real => System::R,
        Entries::Complex => System::C,
    };
    entries.within(system).then(|| Shown::Entry {
        matrix: matrix.clone(),
        entries,
    })
}

/// det(M) in a system holding the system of M's entries, said once
/// (`Facts::shapes`): a matrix built from others has the wider of their
/// entries (`Shapes::entries_of`).
fn determinant_shown(term: &Node, system: System, facts: &Facts) -> Option<Shown> {
    let (DETERMINANT, [matrix]) = (term.notation(), term.children()) else {
        return None;
    };
    let entries = match facts.shapes.entries_of(matrix)? {
        Entries::Real => System::R,
        Entries::Complex => System::C,
    };
    entries.within(system).then(|| Shown::Determinant {
        matrix: matrix.clone(),
        entries,
    })
}

/// tr(M) in a system holding the system of M's entries, said once as
/// det(M) is (`determinant_shown`).
fn trace_shown(term: &Node, system: System, facts: &Facts) -> Option<Shown> {
    let (TRACE, [matrix]) = (term.notation(), term.children()) else {
        return None;
    };
    let entries = match facts.shapes.entries_of(matrix)? {
        Entries::Real => System::R,
        Entries::Complex => System::C,
    };
    entries.within(system).then(|| Shown::Trace {
        matrix: matrix.clone(),
        entries,
    })
}

/// Whether `x` is in the set `domain` a function is typed over, as
/// `in_domain_shown` finds it.
pub(super) fn in_domain(x: &Node, domain: &Node, facts: &Facts) -> bool {
    in_domain_shown(x, domain, facts, &Carry::from(CARRIED)).is_some()
}

/// How `x` is in the set `domain` a function is typed over: in a number
/// system as shown, by running over the range the domain writes, or by a
/// cited line saying so.
fn in_domain_shown(
    x: &Node,
    domain: &Node,
    facts: &Facts,
    carry: &Carry,
) -> Option<InDomain> {
    if domain.notation() == NUMBER_SYSTEMS {
        let s = System::of_sign(&domain.text())?;
        return Some(InDomain::Within(Box::new(part_shown(x, s, facts, carry)?)));
    }
    let runs_over = x.is_name()
        && facts.ranged.get(x.text().as_str()).is_some_and(|r| {
            matches!(domain.children(), [a, b]
                if domain.notation() == INTEGER_RANGE
                    && same(a, &r.start, facts.ctx)
                    && same(b, &r.end, facts.ctx))
        });
    if runs_over {
        return Some(InDomain::Ranged);
    }
    facts
        .facts
        .iter()
        .find(|f| {
            f.notation() == MEMBERSHIP
                && matches!(f.children(), [y, set]
                    if same(y, x, facts.ctx) && same(set, domain, facts.ctx))
        })
        .map(|line| InDomain::Stated { line: line.clone() })
}

/// A sum over a range in ℝ or ℂ, its term in that system at every index:
/// the index is in the system its range lies in (`rules::RANGE_WITHIN`), and
/// a term dividing by something that holds the index is one a fact says at
/// every point of a set holding the range (`SYNTAX.md`). The function types
/// in scope say what a type says of the term at each index.
fn summed_shown(
    term: &Node,
    system: System,
    facts: &Facts,
    carry: &Carry,
) -> Option<Shown> {
    let sum = Summed::of(term)?;
    if !matches!(system, System::R | System::C) {
        return None;
    }
    let index = term.children()[0].clone();
    // A line saying the term at every index of the sum says the sum is a
    // number, whatever the term is; a term dividing by the index is so only
    // by such a line, since nothing else says its divisor is not zero.
    if let Some(line) = facts
        .facts
        .iter()
        .find(|f| sum.said_at_every_index(f, system, facts.ctx))
    {
        return Some(Shown::Summed {
            index,
            pointwise: Some(line.clone()),
            body: None,
        });
    }
    let mut letters = facts.letters.clone();
    if let Some(inside) = index_system(sum.start) {
        letters.insert(sum.index.to_string(), inside);
    }
    let mut ranged = facts.ranged.clone();
    ranged.insert(
        sum.index.to_string(),
        Range {
            start: sum.start.clone(),
            end: sum.end.clone(),
        },
    );
    let typed: Vec<Node> = facts.typed.iter().chain(facts.in_sums).cloned().collect();
    let at = Facts {
        facts: facts.facts,
        letters,
        ranged,
        typed: &typed,
        in_sums: facts.in_sums,
        shapes: facts.shapes,
        targets: facts.targets,
        ctx: facts.ctx,
    };
    if divides_by(sum.body, sum.index, None, &at) {
        return None;
    }
    Some(Shown::Summed {
        index,
        pointwise: None,
        body: Some(Box::new(part_shown(sum.body, system, &at, carry)?)),
    })
}

/// Whether `term` is in `system` by what `facts` give (`shown`).
pub fn holds(term: &Node, system: System, facts: &Facts) -> bool {
    shown(term, system, facts).is_some()
}

/// Whether the page says `term` is in `system`, which a method's atoms ask
/// of it: the one rule (`shown`).
pub fn said(term: &Node, system: System, facts: &Facts) -> bool {
    holds(term, system, facts)
}

/// The fact stating `term` is in a number system inside `system`; None
/// where none does.
fn stated_by<'f>(term: &Node, system: System, facts: &'f Facts) -> Option<&'f Node> {
    facts.facts.iter().find(|f| {
        f.notation() == MEMBERSHIP
            && matches!(f.children(), [held, set]
                if same(held, term, facts.ctx)
                    && stated_system(set, &facts.letters)
                        .is_some_and(|k| k.within(system)))
    })
}

/// The number system a line saying a term is in `set` puts it in: the
/// system `set` is, or the least one a range lies in, ℕ₀ of {0, …, b}
/// (`citing::range_system`, `SYNTAX.md`) or that holds each element of a
/// listed set (`citing::listed_system`), and each with points taken out,
/// since a member of S ∖ {c} is a member of S (`citing::set_system`): ℝ of
/// x ∈ ℝ ∖ {0}. None for any other set.
fn stated_system(set: &Node, letters: &Introduced) -> Option<System> {
    if let ([from, _], true) = (set.children(), set.spelling() == WITHOUT) {
        return stated_system(from, letters);
    }
    match set.notation() {
        n if n == NUMBER_SYSTEMS => System::of_sign(&set.text()),
        n if n == INTEGER_RANGE => range_system(set),
        _ => citing::listed_system(set, letters),
    }
}

/// The terms the equations among the facts put `term` beside: b of a = b
/// where a is `term`, and a where b is.
fn besides<'f>(term: &Node, facts: &'f Facts) -> Vec<&'f Node> {
    besides_by(term, facts)
        .into_iter()
        .map(|b| b.other)
        .collect()
}

/// A term an equation among the facts puts beside another.
struct Beside<'f> {
    /// The equation, as the facts hold it.
    equation: &'f Node,
    /// Its other side.
    other: &'f Node,
    /// Whether the term is the equation's left side: `a·f(a)` of
    /// `a·f(a) = f(a)·a`.
    term_left: bool,
}

/// `besides`, each with the equation that puts the term there.
fn besides_by<'f>(term: &Node, facts: &'f Facts) -> Vec<Beside<'f>> {
    facts
        .facts
        .iter()
        .filter_map(|f| match (f.notation(), f.children()) {
            (EQUALITY, [a, b]) if same(a, term, facts.ctx) => Some(Beside {
                equation: f,
                other: b,
                term_left: true,
            }),
            (EQUALITY, [a, b]) if same(b, term, facts.ctx) => Some(Beside {
                equation: f,
                other: a,
                term_left: false,
            }),
            _ => None,
        })
        .collect()
}

/// Whether an atom of an `algebra` or `inequalities` step is in `system`
/// (`METHODS.md`, membership, Facts in: the test every method's side
/// conditions are asked by): the one rule (`shown`), as citing a(0) = 0
/// says a(0) is a number.
pub fn atom_held(term: &Node, system: System, facts: &Facts) -> bool {
    holds(term, system, facts)
}

impl Shown {
    /// The walk's reason for a term so shown (`citing::OnceReason`): the
    /// walk's own; a sum's; a whole number's row of the closure as its
    /// operation built from its parts, each by its own reason, as a backend
    /// reads a row (x mod n of x ∈ ℤ and n ∈ ℕ); and any other a part the
    /// walk takes as it stands.
    pub fn reason(&self) -> OnceReason {
        match self {
            Shown::Walked { reason, .. } => reason.clone(),
            Shown::Summed { .. } => OnceReason::Sum,
            Shown::Whole { parts, .. } => {
                OnceReason::Built(parts.iter().map(|p| p.shown.reason()).collect())
            }
            _ => OnceReason::Stated,
        }
    }

    /// How the term itself is held where the walk took it as it stands, its
    /// one part: a stated line, a row of the closure or a cited equation.
    /// The derivation itself where the walk took the term apart, or the
    /// derivation is no walk.
    pub fn as_held(&self) -> &Shown {
        match self {
            // The walk took the term itself where its reason is its one
            // part's own.
            Shown::Walked { reason, taken } => match taken.as_slice() {
                [part] if part.shown.reason() == *reason => &part.shown,
                _ => self,
            },
            _ => self,
        }
    }
}

/// Whether a bare `from` line reads `term ∈ system` off its facts
/// (`SYNTAX.md`): the one rule (`shown`).
pub fn read_off(term: &Node, system: System, facts: &Facts) -> bool {
    holds(term, system, facts)
}

fn member(term: &Node, system: System, facts: &Facts, depth: usize) -> bool {
    shown_at(term, system, facts, &Carry::from(depth)).is_some()
}

/// Whether two terms are one, as `Known::alike` reads them: x² is x^2,
/// whichever way a line was read. A meeting that drops an identity element
/// is none: the term and the facts are read with their identity elements
/// dropped before they are compared (`shown` reads the term, and a step
/// its lines, `ClosureRead::bare`), and what an element dropped there
/// leaves is asked to be a number where it is read
/// (`check_identities_numbered`), which a drop made here would pass over.
pub(super) fn same(a: &Node, b: &Node, ctx: &Context) -> bool {
    alike_how(a, b, ctx, &IndexMap::new(), &IndexMap::new())
        .is_some_and(|met| !met.drops_identity())
}

/// Whether a divisor is not zero: numerals alone whose value is not zero,
/// a positive integer, a term the one rule puts in ℕ (`shown`), a fact
/// saying it, as `d ≠ 0` either way round or as a sign, `0 < d` or `d < 0`,
/// or its parts: a product, a quotient, a negation or a power to a numeral
/// is not zero when its parts are (`METAMATH.md`, the divisor's order).
pub fn nonzero(divisor: &Node, facts: &Facts) -> bool {
    nonzero_at(divisor, facts, &Carry::from(CARRIED))
}

/// `nonzero`, as far as `carry` lets an equation carry a term on: a
/// divisor inside a term the walk takes apart is asked under the walk's own
/// carry, so that an equation carrying a term to one dividing by it ends.
fn nonzero_at(divisor: &Node, facts: &Facts, carry: &Carry) -> bool {
    citing::nonzero_by_parts(divisor, &|d| said_nonzero_how(d, facts, carry).is_some())
}

/// What `nonzero` reads a divisor as not zero by, with how: each part of a
/// product, a quotient, a negation or a power to a numeral where each is,
/// and otherwise the divisor whole, in the one order
/// (`citing::nonzero_parts`). None where neither holds.
pub fn nonzero_how<'f>(
    divisor: &Node,
    facts: &'f Facts,
) -> Option<Vec<(Node, NonzeroHow<'f>)>> {
    let carry = Carry::from(CARRIED);
    citing::nonzero_parts(divisor, &|d| said_nonzero_how(d, facts, &carry))
}

/// How a divisor is not zero (`SYNTAX.md`), in one fixed order: numerals
/// alone whose value is not zero; a positive integer, which the one rule
/// puts in ℕ (`shown`), so that a line saying it is not zero does no work;
/// one of the facts saying so; or a fact about an absolute value, `0 <
/// |d|`, or `d₀ ≠ 0` where d is |d₀| (`citing::stated_absolute`). None
/// where none does. A divisor of a
/// term at a bound letter, a sum's index or a rule's parameter, has no
/// fact of its own, since a line speaks of the proof's letters; such a
/// test passes no facts.
fn said_nonzero_how<'f>(
    divisor: &Node,
    facts: &'f Facts,
    carry: &Carry,
) -> Option<NonzeroHow<'f>> {
    if citing::closed_nonzero(divisor) {
        return Some(NonzeroHow::Numerals);
    }
    if let Some(shown) = shown_at(divisor, System::N, facts, carry) {
        return Some(NonzeroHow::Positive(shown));
    }
    citing::stated_nonzero(divisor, facts.facts, facts.ctx)
        .map(NonzeroHow::Stated)
        .or_else(|| citing::stated_absolute(divisor, facts.facts, facts.ctx))
}

/// The first part of `term` nothing in `facts` says is in `system`, as a
/// refusal names it: an atom of the term (`Parts`), or where a cited
/// equation puts that atom beside another term, the first part of that
/// term not said, which is why the equation did not carry it. None where
/// every atom holds.
pub fn unsaid_atom(term: &Node, system: System, facts: &Facts) -> Option<Node> {
    unsaid_carried(term, system, facts, CARRIED)
}

fn unsaid_carried(
    term: &Node,
    system: System,
    facts: &Facts,
    depth: usize,
) -> Option<Node> {
    let atom = Parts::of(term)
        .atoms
        .into_iter()
        .find(|a| !member(a, system, facts, depth))?;
    if depth > 0 {
        if let Some(inner) = besides(&atom, facts)
            .into_iter()
            .find_map(|other| unsaid_carried(other, system, facts, depth - 1))
        {
            return Some(inner);
        }
    }
    Some(atom)
}

/// The part of a divisor `nonzero` finds nothing saying is not zero: the
/// divisor itself, or where it is a product, a quotient, a negation or a
/// power to a numeral, the first of its parts that is not. None where it is
/// not zero.
pub fn unsaid_part(divisor: &Node, facts: &Facts) -> Option<Node> {
    if nonzero(divisor, facts) {
        return None;
    }
    let parts: Vec<&Node> =
        match (divisor.notation(), divisor.spelling(), divisor.children()) {
            (MULTIPLICATIVE | JUXTAPOSITION, _, [a, b]) | (_, DIVIDED, [a, b]) => {
                vec![a, b]
            }
            (UNARY_MINUS, _, [a]) => vec![a],
            (POWER, _, [a, e]) if e.notation() == NUMERAL => vec![a],
            _ => Vec::new(),
        };
    parts
        .iter()
        .find_map(|p| unsaid_part(p, facts))
        .or_else(|| Some(divisor.clone()))
}

/// How `facts` hold a part the walk takes as it stands in `system`, as
/// `shown` takes such a part (`otherwise`): a stated line, a row of the
/// closure, or a cited equation, each with how its own parts are shown.
/// None where none does.
pub fn held_shown(term: &Node, system: System, facts: &Facts) -> Option<Shown> {
    otherwise(term, system, facts, &Carry::from(CARRIED))
}

impl Shown {
    /// Each term and line the derivation writes, for `f` to rewrite in
    /// place: the written record writes out what the checked one reads.
    pub fn nodes_mut(&mut self, f: &mut dyn FnMut(&mut Node)) {
        match self {
            Shown::Walked { taken, .. } => {
                for part in taken {
                    part.nodes_mut(f);
                }
            }
            Shown::Stated { line } => f(line),
            Shown::Whole { parts, .. } => {
                for part in parts {
                    part.nodes_mut(f);
                }
            }
            Shown::Summed {
                index,
                pointwise,
                body,
            } => {
                f(index);
                if let Some(line) = pointwise {
                    f(line);
                }
                if let Some(body) = body {
                    body.nodes_mut(f);
                }
            }
            Shown::Powered { base, exponent } => {
                base.nodes_mut(f);
                exponent.nodes_mut(f);
            }
            Shown::Valued { typed, at } => {
                f(typed);
                match at.as_mut() {
                    InDomain::Within(part) => part.nodes_mut(f),
                    InDomain::Ranged => {}
                    InDomain::Stated { line } => f(line),
                }
            }
            Shown::Entry { matrix, .. }
            | Shown::Determinant { matrix, .. }
            | Shown::Trace { matrix, .. } => f(matrix),
            Shown::Cased { value, otherwise } => {
                value.nodes_mut(f);
                otherwise.nodes_mut(f);
            }
            Shown::Beside {
                equation,
                other,
                other_shown,
                ..
            } => {
                f(equation);
                f(other);
                other_shown.nodes_mut(f);
            }
        }
    }
}

impl ShownPart {
    /// `Shown::nodes_mut`, of the term too.
    pub fn nodes_mut(&mut self, f: &mut dyn FnMut(&mut Node)) {
        f(&mut self.term);
        self.shown.nodes_mut(f);
    }
}

/// The type among `facts`, `f : X → Y`, that puts `term`, a function's
/// value f(a) at a point of X, in `system`; None where none does.
pub fn value_typed_by<'f>(
    term: &Node,
    system: System,
    facts: &'f Facts,
) -> Option<&'f Node> {
    let (APPLICATION, [f, at]) = (term.notation(), term.children()) else {
        return None;
    };
    facts.typed.iter().find(|t| {
        let [g, domain, codomain] = t.children() else {
            return false;
        };
        same(g, f, facts.ctx)
            && codomain_system(codomain).is_some_and(|s| s.within(system))
            && in_domain_shown(at, domain, facts, &Carry::from(0)).is_some()
    })
}

/// The number system a function's codomain puts its values in: the system
/// itself, or the one a range lies in by the declared table, ℕ for
/// {1, …, b} (`range_system`).
fn codomain_system(codomain: &Node) -> Option<System> {
    match codomain.notation() {
        NUMBER_SYSTEMS => System::of_sign(&codomain.text()),
        INTEGER_RANGE => range_system(codomain),
        _ => None,
    }
}

/// The atoms of a term and the divisors it writes, as `algebra` reads it
/// (`METHODS.md`): it is taken apart where it is built by +, −, ·, unary −,
/// / and a power to a numeral, and every other part, a letter included, is
/// an atom. A numeral is neither.
pub struct Parts {
    pub atoms: Vec<Node>,
    pub divisors: Vec<Node>,
}

impl Parts {
    pub fn of(term: &Node) -> Parts {
        let mut out = Parts {
            atoms: Vec::new(),
            divisors: Vec::new(),
        };
        out.take(term);
        out
    }

    fn take(&mut self, term: &Node) {
        let numeral_exponent = |e: &Node| e.notation() == NUMERAL;
        match (term.notation(), term.spelling(), term.children()) {
            (NUMERAL, _, _) => {}
            (ADDITIVE | JUXTAPOSITION, _, [a, b]) => {
                self.take(a);
                self.take(b);
            }
            (_, DIVIDED, [a, b]) => {
                self.take(a);
                self.take(b);
                if b.notation() != NUMERAL {
                    self.divisors.push(b.clone());
                }
            }
            (MULTIPLICATIVE, _, [a, b]) => {
                self.take(a);
                self.take(b);
            }
            (UNARY_MINUS, _, [a]) => self.take(a),
            (POWER, _, [a, e]) if numeral_exponent(e) => self.take(a),
            _ => self.atoms.push(term.clone()),
        }
    }
}

/// Whether `term` divides by something holding the letter `index` that is
/// not zero by the one rule over no lines (`nonzero`): the index in
/// `inside`, the system its range or set puts it in, and the letters and
/// function types in scope as `at` holds them; 1/f(k) of `f : ℕ → ℕ` is a
/// positive integer at every k in ℕ. A line saying `b ≠ 0` speaks of the
/// proof's letters, not of every value of the index, so no fact is asked.
pub fn divides_by(
    term: &Node,
    index: &str,
    inside: Option<System>,
    at: &Facts,
) -> bool {
    let mut letters = at.letters.clone();
    if let Some(inside) = inside {
        letters.insert(index.to_string(), inside);
    }
    let unlined = Facts {
        facts: &[],
        letters,
        ranged: at.ranged.clone(),
        typed: at.in_sums,
        in_sums: at.in_sums,
        shapes: at.shapes,
        targets: at.targets,
        ctx: at.ctx,
    };
    term.walk().iter().any(|part| {
        part.spelling() == DIVIDED
            && part
                .children()
                .get(1)
                .is_some_and(|d| d.names().contains(index) && !nonzero(d, &unlined))
    })
}

/// A sum over a range, its parts by name.
pub struct Summed<'n> {
    pub index: &'n str,
    pub body: &'n Node,
    pub start: &'n Node,
    pub end: &'n Node,
}

impl<'n> Summed<'n> {
    /// `term` as a sum over a range, where it is one.
    pub fn of(term: &'n Node) -> Option<Summed<'n>> {
        let (SUM, [index, start, end, body]) = (term.notation(), term.children())
        else {
            return None;
        };
        index.is_name().then_some(Summed {
            index: index.text().as_str(),
            body,
            start,
            end,
        })
    }

    /// Whether `fact` says the sum's term is in a system within `system` at
    /// every index of its range (`said_pointwise`): `for all k ∈ ℕ, 1/k ∈ ℝ`
    /// for Σ(k = 1 to n) 1/k.
    pub fn said_at_every_index(
        &self,
        fact: &Node,
        system: System,
        ctx: &Context,
    ) -> bool {
        let points = Points::Range {
            start: self.start,
            end: self.end,
        };
        said_pointwise(
            fact,
            self.index,
            self.body,
            points,
            Landing::System(system),
            ctx,
        )
    }
}

/// The points a fact said at every point must cover: a sum's range, from
/// `start` to `end`, or the set a function type's domain names.
pub enum Points<'n> {
    Range { start: &'n Node, end: &'n Node },
    Set(&'n Node),
}

/// What a term said at every point must be in: a number system, or the
/// set a function type's codomain names.
pub enum Landing<'n> {
    System(System),
    Set(&'n Node),
}

/// Whether `fact` says, at every point of `points`, that `term`, a term in
/// `letter`, is in `landing`: `for all k ∈ ℕ, 1/k ∈ ℝ` for Σ(k = 1 to n)
/// 1/k, and `for all k ∈ ℕ, 1/T(k) ∈ ℝ` for `t : {1, …, n} → ℝ`.
///
/// The fact's set covers the points where it is them, read alike, or where
/// it is a number system holding the system the points are in, ℕ holding
/// every member of a range from 1. What it puts the term in is the set
/// asked, read alike, or a number system within the one asked. And its term
/// is `term` at its letter, as `same` reads them, an identity element
/// dropped in neither, since a + 0 is a number only where a is.
pub fn said_pointwise(
    fact: &Node,
    letter: &str,
    term: &Node,
    points: Points,
    landing: Landing,
    ctx: &Context,
) -> bool {
    let (FOR_ALL, [bound, set, body]) = (fact.notation(), fact.children()) else {
        return false;
    };
    let (MEMBERSHIP, [value, into]) = (body.notation(), body.children()) else {
        return false;
    };
    let system_of = |n: &Node| {
        (n.notation() == NUMBER_SYSTEMS)
            .then(|| System::of_sign(&n.text()))
            .flatten()
    };
    let (are_points, inside) = match points {
        Points::Range { start, end } => {
            let ends = matches!(
                (set.notation(), set.children()),
                (INTEGER_RANGE, [a, b]) if read_alike(a, start, ctx) && read_alike(b, end, ctx)
            );
            (ends, index_system(start))
        }
        Points::Set(domain) => (read_alike(set, domain, ctx), range_system(domain)),
    };
    let covers = are_points
        || inside.is_some_and(|i| system_of(set).is_some_and(|s| i.within(s)));
    let (is_landing, asked) = match landing {
        Landing::System(system) => (false, Some(system)),
        Landing::Set(codomain) => {
            (read_alike(into, codomain, ctx), system_of(codomain))
        }
    };
    let lands = is_landing
        || asked.is_some_and(|a| system_of(into).is_some_and(|s| s.within(a)));
    let at = Binding::from([(Symbol::of(letter), bound.clone())]);
    covers && lands && same(&substitute_apart(term, &at, ctx), value, ctx)
}

/// Whether two terms are one, an identity element dropped where it
/// stands (`Known::alike`, which reads
/// as this does with no define written out).
fn read_alike(a: &Node, b: &Node, ctx: &Context) -> bool {
    alike_how(a, b, ctx, &IndexMap::new(), &IndexMap::new()).is_some()
}
