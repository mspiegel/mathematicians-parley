//! Notation as data: patterns and precedence, read from the records.

use indexmap::{IndexMap, IndexSet};
use rustc_hash::FxBuildHasher;

use super::node::{Node, Whole};
use super::notation_id::{LiteralId, NotationId, Spelling, NO_LITERAL};
use super::symbol::Symbol;
use super::token::{is_letter, is_raised};
use crate::corpus::define::LetterRuns;
use crate::corpus::{Record, RecordKind};
use crate::notations::LOGICAL_NOT;
use crate::outcome::{Built, Checked, Problem};
use crate::sorts::infer;
use crate::{regex, text};
use std::sync::Arc;

/// What a pattern writes for a numeral written raised, as `_ⁿ` writes a
/// power: the n of xⁿ, standing for whatever raised digits follow.
pub const RAISED_HOLE: char = 'ⁿ';

/// One piece of a pattern: a hole a term fills, a numeral written raised,
/// or a literal token.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Part {
    Hole,
    /// A hole a raised numeral fills, which is one token and no term: `²`
    /// in `x²`.
    Raised,
    Lit(String),
}

impl Part {
    pub fn is_hole(&self) -> bool {
        matches!(self, Part::Hole)
    }

    /// Whether the node the pattern builds has a child here: a hole, or a
    /// raised numeral.
    pub fn fills(&self) -> bool {
        matches!(self, Part::Hole | Part::Raised)
    }

    pub fn literal(&self) -> Option<&str> {
        match self {
            Part::Lit(s) => Some(s),
            Part::Hole | Part::Raised => None,
        }
    }
}

/// How many children a pattern's node has: one for each `_` and each raised
/// numeral it writes.
pub fn holes_in(pattern: &str) -> usize {
    pattern
        .chars()
        .filter(|c| *c == '_' || *c == RAISED_HOLE)
        .count()
}

/// A notation's `wraps` line: the hole whose term the node puts inside
/// another notation, with that notation's name, literal and sort.
#[derive(Clone, Debug)]
pub struct Wrap {
    pub hole: usize,
    pub name: String,
    pub literal: String,
    pub yields: String,
    /// The notation and its literal, as ids: what the node it builds is.
    pub spelling: Spelling,
}

impl Wrap {
    /// The wrap of hole `hole` by the notation `name`, its literal and sort
    /// filled in once every notation is read (`fill_in`).
    fn new(hole: usize, name: &str) -> Wrap {
        Wrap {
            hole,
            name: name.to_string(),
            literal: String::new(),
            yields: String::new(),
            spelling: Spelling::new(NotationId::of(name), NO_LITERAL),
        }
    }

    /// The wrapping notation's literal and what it yields.
    fn fill_in(&mut self, literal: String, yields: String) {
        let notation = self.spelling.notation;
        self.spelling = Spelling::new(notation, LiteralId::of(notation, &literal));
        self.literal = literal;
        self.yields = yields;
    }
}

/// A notation's `bounds` line: a binder written with a bound where its set
/// stands, "for all ε > 0". The name in hole `name` belongs to the set its
/// theorem declares for it (`Sorts::ranges`), and holes `name` to `to`, with
/// the tokens between them, are read as the condition. The node has the
/// name, the set, and then the condition and the other holes in the order
/// written; with `join` the condition is instead put in front of that hole
/// by that notation, as "there is δ ∈ ℝ with δ > 0 and …" has it.
#[derive(Clone, Debug)]
pub struct Bounds {
    pub name: usize,
    pub to: usize,
    pub join: Option<Wrap>,
}

/// A notation's `joins` line: two of its holes that the node it builds holds
/// as one, joined by another notation, as "for all x ∈ S with A, B" holds A
/// and B as "if A then B". The joined node stands in the first hole's place,
/// and the second hole is gone from the node.
#[derive(Clone, Debug)]
pub struct Join {
    pub first: usize,
    pub then: usize,
    pub by: Wrap,
}

/// A notation's `maps` line, `hole 2 over hole 1 in ℕ`: a formula in the
/// letter another hole writes, which the node it builds holds as the function
/// sending each n ∈ ℕ to it. `lim(n → ∞) 1/n = 0` is said of `n ∈ ℕ ↦ 1/n`,
/// and `lim(n → ∞) x(n) = L` of x. A series' line, `hole 3 over hole 1 from
/// hole 2`, takes the whole numbers from what hole 2 holds on in place of ℕ,
/// and an integral's, `hole 3 over hole 4 between holes 1 and 2`, the closed
/// interval between what the two hold.
#[derive(Clone, Copy, Debug)]
pub struct Maps {
    /// The hole holding the formula, counted from 1.
    pub formula: usize,
    /// The hole holding the letter.
    pub letter: usize,
    /// What the letter runs over.
    pub runs: LetterRuns,
}

/// One binder of a pattern that spells a binder once for each of several
/// names (`nests`): its two holes, counted from 1.
#[derive(Clone, Debug)]
pub struct Nest {
    /// The hole holding the binder's name.
    pub name: usize,
    /// The hole holding the domain the name ranges over.
    pub domain: usize,
}

/// A notation's `binds` line: the holes naming what a binder introduces, and
/// the holes where those names are its own, counted from 0 as the pattern
/// writes them. A node of a binder whose holes repeat has more children
/// than the pattern writes holes, so where each hole stands in a node is
/// asked of the node's count (`held_in`, `body_in`): `the map sending x ∈
/// A, y ∈ B, z ∈ C to e` binds x, y and z over e.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binds {
    held: Vec<usize>,
    body: Vec<usize>,
    /// The holes that repeat, where some do (`Repeat`).
    run: Option<HoleRun>,
}

impl Binds {
    /// A binder of a pattern no hole of which repeats.
    pub fn new(held: Vec<usize>, body: Vec<usize>) -> Binds {
        Binds {
            held,
            body,
            run: None,
        }
    }

    /// What binds nothing.
    pub fn none() -> Binds {
        Binds::new(Vec::new(), Vec::new())
    }

    /// The children holding the letters bound, in a node of `count`
    /// children.
    pub fn held_in(&self, count: usize) -> Vec<usize> {
        self.placed(&self.held, count)
    }

    /// The children the letters are bound in, in a node of `count`
    /// children.
    pub fn body_in(&self, count: usize) -> Vec<usize> {
        self.placed(&self.body, count)
    }

    /// The holes holding the letters bound, as the pattern writes them: the
    /// children of a node of no more children than that.
    pub fn held_as_written(&self) -> &[usize] {
        &self.held
    }

    /// The children of `node` holding the letters bound.
    pub fn held_of(&self, node: &Node) -> Vec<usize> {
        self.held_in(node.children().len())
    }

    /// The children of `node` the letters are bound in.
    pub fn body_of(&self, node: &Node) -> Vec<usize> {
        self.body_in(node.children().len())
    }

    /// Whether child `at` of a node of `count` children holds a letter
    /// bound.
    pub fn holds(&self, at: usize, count: usize) -> bool {
        self.held_in(count).contains(&at)
    }

    /// Whether child `at` of a node of `count` children is where the
    /// letters are bound.
    pub fn is_body(&self, at: usize, count: usize) -> bool {
        self.body_in(count).contains(&at)
    }

    /// Whether the binder binds no letter.
    pub fn is_empty(&self) -> bool {
        self.held.is_empty()
    }

    fn placed(&self, holes: &[usize], count: usize) -> Vec<usize> {
        match &self.run {
            None => holes.to_vec(),
            Some(run) => holes
                .iter()
                .flat_map(|&h| run.children_of(h, count))
                .collect(),
        }
    }
}

/// The holes of a pattern that repeat as one run (`Repeat`), counted from
/// 0: `x ∈ A` of `the map sending _ ∈ _, _ ∈ _ to _`, holes 2 and 3 of 5.
/// A node of the pattern has the holes before the run, the run as many
/// times as the text writes it, and the holes after it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HoleRun {
    /// The run's first hole.
    pub first: usize,
    /// How many holes it has.
    pub size: usize,
    /// How many holes the pattern writes, the run once among them.
    pub written: usize,
}

impl HoleRun {
    /// One past the run's last hole as the pattern writes it.
    fn end(&self) -> usize {
        self.first + self.size
    }

    /// How many more children than holes the pattern writes a node of
    /// `count` children has; None for a count the run does not make.
    pub fn extra(&self, count: usize) -> Option<usize> {
        let extra = count.checked_sub(self.written)?;
        (extra % self.size == 0).then_some(extra)
    }

    /// The hole, as the pattern writes it, that child `child` of a node of
    /// `count` children fills: each child of a repeat fills the hole of the
    /// run it stands at.
    pub fn hole_of(&self, child: usize, count: usize) -> usize {
        let extra = count.saturating_sub(self.written);
        if child < self.end() {
            child
        } else if child < self.end() + extra {
            self.first + (child - self.end()) % self.size
        } else {
            child - extra
        }
    }

    /// The children of a node of `count` children that fill the pattern's
    /// hole `hole`: one for a hole outside the run, and one for each time
    /// the run is written for a hole in it.
    pub fn children_of(&self, hole: usize, count: usize) -> Vec<usize> {
        let extra = count.saturating_sub(self.written);
        if hole < self.first {
            return vec![hole];
        }
        if hole >= self.end() {
            return vec![hole + extra];
        }
        let times = 1 + extra / self.size;
        (0..times)
            .map(|k| {
                if k == 0 {
                    hole
                } else {
                    self.end() + (k - 1) * self.size + hole - self.first
                }
            })
            .collect()
    }
}

/// One pattern of a notation record, ready to be matched.
#[derive(Clone, Debug)]
pub struct Notation {
    /// The notation the node this pattern builds is of (`key`), as an id.
    pub key_id: NotationId,
    /// The record the pattern is declared in (`name`), as an id; it differs
    /// from `key_id` where the record spells another notation.
    pub record_id: NotationId,
    /// The pattern's literal among its key's literals (`literal`).
    pub literal_id: LiteralId,
    pub name: String,
    /// The pattern as its record writes it, `_ is a set`, for a message to
    /// quote.
    pub pattern: String,
    pub parts: Vec<Part>,
    /// The literals that follow each part, up to the next hole, by the
    /// part's place: `is between` after the first part of `_ is between _
    /// and _`, `and` after the second (`literals_after`). Made with `parts`,
    /// as the parser asks for them at every notation it tries, and
    /// interned, as the tokens they are compared with are.
    literals_after: Vec<Vec<Symbol>>,
    /// The category each hole takes (`categories`).
    pub holes: Vec<String>,
    pub yields: String,
    /// What it yields in full, as its `sort` field says after the arrow:
    /// `set of function from α to α` of `the permutations of _`, where the
    /// category is only `set`. None where the field does not read.
    pub yields_whole: Option<Arc<Whole>>,
    pub level: String,
    pub assoc: Option<String>,
    pub binds: Option<Binds>,
    /// The notation this pattern is the negation under.
    pub folds: Option<String>,
    /// The tokens the node it builds stands for.
    pub literal: String,
    /// The record's name, or another it spells.
    pub stands_under: String,
    /// The notation that wraps it and that notation's literal, as ids.
    pub fold: Option<Spelling>,
    /// Its `sort` field as written: the sort of each hole and of what it
    /// produces.
    pub sort: Option<String>,
    pub wrap: Option<Wrap>,
    /// For a pattern that spells another whose holes stand in another
    /// order, which of this pattern's holes, counted from 1, fills each hole
    /// of the node it builds (`places`).
    pub places: Option<Vec<usize>>,
    /// For a pattern that spells a binder once for each of several names,
    /// the name and domain holes of each binder, outermost first; the
    /// pattern's last hole is the innermost body (`nests`).
    pub nests: Option<Vec<Nest>>,
    pub bounds: Option<Bounds>,
    pub joins: Option<Join>,
    /// A hole read as a function of the letter another writes (`maps`).
    pub maps: Option<Maps>,
    /// A hole that may be followed by more of its kind (`repeats`).
    pub repeat: Option<Repeat>,
    /// Whether a name the text introduces with the same letter is read as
    /// that name instead (`shadowed`): i is the imaginary unit until a line
    /// introduces an i of its own.
    pub shadowed: bool,
    /// Whether its record is a phrase a define gives, written only where
    /// that define is in scope (`Grammar::phrases`). Read from the record
    /// once, as the parser asks it of every notation after every term.
    pub phrase: bool,
    /// The category a hole must want for this pattern to be read there
    /// (`wanted`): the open interval is a reading of `(a, b)` only where a
    /// set is wanted, and the pair everywhere else.
    pub wanted: Option<String>,
    /// Whose node its node stands in place of, and where (`instead`): a
    /// power's whose exponent is not whole, as the real power's does, or a
    /// product of matrices that is 1 × 1, as the number it is. Never read
    /// of its own: the node read is made this one (`powers::settled`,
    /// `Parser::one_by_one`).
    pub instead: Option<Instead>,
    /// The methods its `decided` field names, which work it out of
    /// numerals.
    pub decided: Vec<String>,
}

/// The methods a record's `decided` field names, in order.
pub fn decided_of(r: &Record) -> Vec<String> {
    r.field_or_empty("decided")
        .split(',')
        .map(str::trim)
        .filter(|m| !m.is_empty())
        .map(String::from)
        .collect()
}

/// Whether what a record says decides it is `real arithmetic` alone: a
/// value such as π, √2 or ln(3), which `arithmetic` does not work out
/// because no rational need be one. A power whose exponent holds one is not
/// a whole power (`grammar::real_powers`).
pub fn real_arithmetic_only(decided: &[String]) -> bool {
    decided.iter().any(|m| m == "real arithmetic")
        && !decided.iter().any(|m| m == "arithmetic")
}

/// Whose node a notation's node stands in place of, and where, as its
/// `instead` field says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Instead {
    /// A power's whose exponent is not whole: x^(1/3).
    RealPower,
    /// A product of matrices that is 1 × 1, which is a number: xᵀ·y.
    OneByOne,
}

/// What an `instead` field may say, and what each says. A power's exponent
/// is read after the sentence is (`powers::settled`), and a product's sides
/// as it is read (`Parser::one_by_one`), so these are the two things the
/// reader tells a reading apart by.
const INSTEADS: [(&str, Instead); 2] = [
    (
        "of power, where the exponent is not whole",
        Instead::RealPower,
    ),
    ("of matrix-product, where it is 1 × 1", Instead::OneByOne),
];

/// Whose node a record says its node stands in for, or the problem with
/// what its `instead` field says.
fn instead_of(r: &Record) -> Checked<Option<Instead>> {
    let Some(said) = r.field("instead") else {
        return Ok(None);
    };
    let said = str::trim(said);
    if let Some((_, instead)) = INSTEADS.iter().find(|(text, _)| *text == said) {
        return Ok(Some(*instead));
    }
    let allowed: Vec<String> =
        INSTEADS.iter().map(|(text, _)| text::repr(text)).collect();
    Err(Problem::new(
        &r.path,
        r.lines.get("instead").copied().unwrap_or(r.line),
        format!(
            "notation {}: `instead` says {}, and it may say only {}",
            r.name,
            text::repr(said),
            allowed.join(" or ")
        ),
    ))
}

impl Notation {
    /// The literals that follow the part at `place`, up to the next hole:
    /// what closes a hole there, or nothing where a hole follows or the
    /// pattern ends.
    pub fn literals_after(&self, place: usize) -> &[Symbol] {
        self.literals_after.get(place).map_or(&[], Vec::as_slice)
    }

    /// The hole, counted from 0 as the pattern writes it, that child
    /// `child` of a node of `count` children fills: itself, unless a run of
    /// holes repeats (`Repeat`).
    pub fn hole_of(&self, child: usize, count: usize) -> usize {
        match &self.repeat {
            Some(r) => r.run.hole_of(child, count),
            None => child,
        }
    }

    /// The category of the hole that child `child` of the node this pattern
    /// builds was read from: the hole `places` puts there, where the node
    /// lays its holes out otherwise or leaves some out, as `lim(_ → _) _(_)
    /// = _` holds holes 2, 3 and 5.
    pub fn node_hole(&self, child: usize) -> Option<&str> {
        let hole = match &self.places {
            Some(places) => places.get(child)?.checked_sub(1)?,
            None => child,
        };
        // A formula read as a function (`maps`) is one in the node.
        if self.maps.is_some_and(|m| m.formula == hole + 1) {
            return Some("function");
        }
        self.holes.get(hole).map(String::as_str)
    }

    /// The literals that follow the first part (`literals_after`): the
    /// words that show the text writes this notation.
    pub fn following(&self) -> &[Symbol] {
        self.literals_after(0)
    }

    /// What the node it builds binds, counted in that node's holes: a
    /// spelling that puts its holes in another notation's order (`places`)
    /// binds the same holes where they end up, so "x" in "f(x) ≠ B for all
    /// x ∈ A" is bound as it is in "for all x ∈ A, f(x) ≠ B".
    pub fn node_binds(&self) -> Option<Binds> {
        let binds = self.binds.as_ref()?;
        // Each node a nesting spelling builds has its name first, its
        // domain second and its body third, and binds the one over the other.
        if self.nests.is_some() {
            return Some(Binds::new(vec![0], vec![2]));
        }
        // A bounded spelling's node has its name, its set and then either the
        // condition and the body or the two joined, and binds the name over
        // what follows the set.
        if let Some(b) = &self.bounds {
            let after = match &b.join {
                Some(_) => 1,
                None => {
                    1 + self.parts.iter().filter(|p| p.is_hole()).count()
                        - (b.to - b.name + 1)
                }
            };
            return Some(Binds::new(vec![0], (2..2 + after).collect()));
        }
        if self.places.is_none() && self.joins.is_none() {
            return Some(Binds {
                run: self.repeat.as_ref().map(|r| r.run),
                ..binds.clone()
            });
        }
        // A joined pair is one hole, where the first of the two stood.
        let at = |own: &usize| {
            let own = match &self.joins {
                Some(j) if own + 1 == j.then => j.first - 1,
                _ => *own,
            };
            match (&self.places, &self.joins) {
                (Some(places), _) => {
                    places.iter().position(|p| *p == own + 1).unwrap_or(own)
                }
                (None, Some(j)) if own > j.then - 1 => own - 1,
                _ => own,
            }
        };
        let mapped = |holes: &[usize]| {
            let mut out: Vec<usize> = Vec::new();
            for h in holes.iter().map(at) {
                if !out.contains(&h) {
                    out.push(h);
                }
            }
            out
        };
        Some(Binds::new(mapped(&binds.held), mapped(&binds.body)))
    }

    /// The name the node it builds carries.
    pub fn key(&self) -> &str {
        if self.stands_under.is_empty() {
            &self.name
        } else {
            &self.stands_under
        }
    }

    /// The notation the node this pattern builds is of, and its literal.
    pub fn spelling(&self) -> Spelling {
        Spelling::new(self.key_id, self.literal_id)
    }

    /// Whether `node` is of this notation's record and has its literal. A
    /// record named for a node's notation spells no other, so the record's
    /// literals are that notation's.
    pub fn writes(&self, node: &Node) -> bool {
        self.record_id == node.notation() && self.spelling() == node.spelling()
    }
}

regex!(
    NEGATES,
    r"pattern\s+(\d+)\s+is\s+(\S+)\s+of\s+pattern\s+(\d+)"
);
regex!(SPELLS, r"^\s*(\S+)\s+(\S+)");
// `wraps hole 2 in powerset`: the node built puts that hole's term inside
// the named notation, so `for all X ⊆ A` is `for all X ∈ 𝒫A` exactly.
regex!(WRAPS, r"^\s*hole\s+(\d+)\s+in\s+(\S+)\s*$");
// `repeats hole 4 after , building _ csn cun`: the hole may be followed by
// more of its kind, each after the separator, and each adds that term,
// with `_` its own, to what the node stands for. `repeats holes 3 and 4
// after , building _ _ _… cmpt around hole 5` repeats the two holes as one
// run, and each run builds inside the term of hole 5.
regex!(
    REPEATS,
    r"^\s*holes?\s+(\d+)(?:\s+and\s+(\d+))?\s+after\s+(\S+)\s+building\s+(\S.*?)(?:\s+around\s+hole\s+(\d+))?\s*$"
);

/// What a repeat's `building` writes for the term it builds on: the term
/// built so far, or with `around`, the term of the hole it builds inside.
pub const BUILT_SO_FAR: &str = "_…";

/// A notation's `repeats` line: a hole, or a run of neighbouring holes,
/// that may be followed by any number more of its kind, as a listed set
/// holds as many elements as it lists and a map takes as many arguments as
/// it names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Repeat {
    /// The holes that repeat, counted from 0 as the pattern writes them;
    /// each child of a repeat takes the category and the sort of the hole
    /// it stands for.
    pub run: HoleRun,
    /// The token written before each further run.
    pub after: Symbol,
    /// What each further run adds to the term the node stands for: each `_`
    /// is the term of the run's next hole in order, `_′` the term of the
    /// hole before it, and `_…` the term it builds on (`BUILT_SO_FAR`).
    /// Without `_…` it is applied to what the holes before it built.
    pub building: String,
    /// The hole, counted from 1 as the pattern writes it, whose term each
    /// run builds inside (`around hole N`): `_…` is that hole's term, and
    /// what the run builds stands in its place, so that runs nest inward. A
    /// map of three is ( x, y ↦ ( z ↦ e ) ). None where each run builds on
    /// the whole term so far.
    pub around: Option<usize>,
}

impl Repeat {
    /// The hole that repeats, counted from 1, where one hole repeats alone.
    pub fn single(&self) -> Option<usize> {
        (self.run.size == 1).then_some(self.run.first + 1)
    }
}

/// A notation record's `repeats` line, read; None for a record with none.
/// `written` is how many holes its pattern writes.
pub fn repeat_of(r: &Record, written: usize) -> Checked<Option<Repeat>> {
    let Some(said) = r.field("repeats") else {
        return Ok(None);
    };
    let at = r.lines.get("repeats").copied().unwrap_or(r.line);
    let Some(m) = REPEATS.captures(said) else {
        return Err(Problem::new(
            &r.path,
            at,
            format!(
                "notation {}: `repeats {}` is not `hole N after <token> building <term>`, or `holes N and M after …`, perhaps ending `around hole K`",
                r.name,
                str::trim(said)
            ),
        ));
    };
    let first: usize = m[1].parse().unwrap();
    let last: usize = m.get(2).map_or(first, |l| l.as_str().parse().unwrap());
    let around: Option<usize> = m.get(5).map(|h| h.as_str().parse().unwrap());
    let building = m[4].to_string();
    let size = last.saturating_sub(first) + 1;
    let wrong = if first == 0 || last < first || last > written {
        Some(format!("names holes {first} to {last} of {written}"))
    } else if around.is_some_and(|h| h <= last || h > written) {
        Some(format!(
            "builds around hole {}, which is not a hole after the ones that repeat",
            around.unwrap_or_default()
        ))
    } else if building.split_whitespace().filter(|t| *t == "_").count() != size {
        Some(format!(
            "builds `{building}`, which writes `_` other than once for each of its {size} holes"
        ))
    } else {
        None
    };
    if let Some(wrong) = wrong {
        return Err(Problem::new(
            &r.path,
            at,
            format!("notation {}: `repeats` {wrong}", r.name),
        ));
    }
    Ok(Some(Repeat {
        run: HoleRun {
            first: first - 1,
            size,
            written,
        },
        after: Symbol::of(&m[3]),
        building,
        around,
    }))
}
// `joins hole 3 to hole 4 by conditional`: the node holds the two holes as
// one, that notation's node with them in its holes.
regex!(
    JOINS,
    r"^\s*hole\s+(\d+)\s+to\s+hole\s+(\d+)\s+by\s+(\S+)\s*$"
);
// `maps hole 2 over hole 1 in ℕ`, `maps hole 3 over hole 1 from hole 2`,
// `maps hole 3 over hole 4 between holes 1 and 2` (`Maps`).
regex!(
    MAPS,
    r"^\s*hole\s+(\d+)\s+over\s+hole\s+(\d+)\s+(?:in\s+ℕ|from\s+hole\s+(\d+)|between\s+holes\s+(\d+)\s+and\s+(\d+))\s*$"
);
// `bounds hole 1 by hole 2, joined to hole 3 by conjunction`: the name in
// hole 1 ranges over its declared set, holes 1 to 2 are the condition, and
// the condition goes in front of hole 3 by the named notation.
regex!(
    BOUNDS,
    r"^\s*hole\s+(\d+)\s+by\s+hole\s+(\d+)(?:,\s*joined\s+to\s+hole\s+(\d+)\s+by\s+(\S+))?\s*$"
);
// `binds holes 1 and 3 over hole 5`: the holes naming what a binder
// introduces, and the holes where those names are its own.
const HOLE_LIST: &str = r"holes?\s+\d+(?:\s+and\s+\d+)*";
regex!(
    BINDS,
    format!(r"^\s*({HOLE_LIST})\s+over\s+(nothing|{HOLE_LIST})\s*$")
);
regex!(DIGIT_RUN, r"\d+");
regex!(WIDE_SPACE, r"\s{2,}");
regex!(PIECE, r"_|[^_\s]+");
regex!(BIT, r"[A-Za-zα-ωΑ-Ω]+|[^A-Za-zα-ωΑ-Ω]");

/// A notation's `binds` line, or None for a notation that binds nothing.
///
/// `there is _ ∈ _`, the nonempty set, binds over nothing: its name is
/// introduced and nothing is said of it.
fn binding(r: &Record) -> Checked<Option<Binds>> {
    let Some(said) = r.field("binds") else {
        return Ok(None);
    };
    let Some(m) = BINDS.captures(said) else {
        return Err(Problem::new(
            &r.path,
            r.lines.get("binds").copied().unwrap_or(r.line),
            format!(
                "notation {}: `binds {}` is not `hole N over hole M` or `hole N over nothing`",
                r.name,
                str::trim(said)
            ),
        ));
    };
    let holes = |g: &str| -> Vec<usize> {
        DIGIT_RUN
            .find_iter(g)
            .map(|d| d.as_str().parse::<usize>().unwrap() - 1)
            .collect()
    };
    Ok(Some(Binds::new(holes(&m[1]), holes(&m[2]))))
}

/// What a notation record's holes take and what it yields, as the parser
/// reads them (`categories`). A `binds` line that does not read is a defect
/// the grammar reports when it is built; here it binds nothing.
pub fn categories_of(r: &Record) -> (Vec<String>, String) {
    let raw = str::trim(r.field_or_empty("pattern"));
    let binds = binding(r).ok().flatten();
    categories(r, raw, binds.as_ref())
}

/// The category each hole takes and the category the notation yields, read
/// off its `sort` field: the category of each sort (`Signature::categories`),
/// and `variable` for a hole its `binds` line says introduces a name.
///
/// A notation whose `sort` is missing or does not read is a defect
/// `check_notation` reports. Its holes, one per `_` of its first pattern,
/// then take any term and it yields any term, so that the rest of the
/// corpus is still read and every other defect still reported.
fn categories(r: &Record, raw: &str, binds: Option<&Binds>) -> (Vec<String>, String) {
    let said = r.field("sort").map(|k| infer::signature(str::trim(k)));
    let (mut holes, yields) = match said {
        Some(Built(sig)) => {
            let (holes, yields) = sig.categories();
            (
                holes.into_iter().map(String::from).collect::<Vec<_>>(),
                yields.to_string(),
            )
        }
        _ => {
            let count = patterns_of(raw).first().map_or(0, |p| holes_in(p));
            (vec!["any".to_string(); count], "any".to_string())
        }
    };
    if let Some(b) = binds {
        for &i in &b.held {
            if let Some(hole) = holes.get_mut(i) {
                *hole = "variable".to_string();
            }
        }
    }
    (holes, yields)
}

/// Split a pattern field into its patterns: two spaces or more between.
pub fn patterns_of(raw: &str) -> Vec<&str> {
    WIDE_SPACE.split(raw).collect()
}

/// The openings a "there is" or "there exists" pattern may have, each with
/// the words its negation opens with instead (`GRAMMAR.md`, "A folded
/// negation"). "There is a" comes before "there is", so that its "a" gives
/// way to the "no".
const NEGATED_OPENINGS: [Opening; 5] = [
    Opening {
        says: &["there", "is", "a"],
        denied: &["there", "is", "no"],
    },
    Opening {
        says: &["there", "is"],
        denied: &["there", "is", "no"],
    },
    Opening {
        says: &["there", "are"],
        denied: &["there", "are", "no"],
    },
    Opening {
        says: &["there", "exists"],
        denied: &["there", "does", "not", "exist"],
    },
    Opening {
        says: &["there", "exist"],
        denied: &["there", "do", "not", "exist"],
    },
];

/// The words a pattern opens with, and the words its negation opens with.
struct Opening {
    says: &'static [&'static str],
    denied: &'static [&'static str],
}

/// The literals that follow each of a pattern's parts, up to the next hole
/// (`Notation::literals_after`).
fn literals_after(parts: &[Part]) -> Vec<Vec<Symbol>> {
    (0..parts.len())
        .map(|k| {
            parts[k + 1..]
                .iter()
                .map_while(Part::literal)
                .map(Symbol::of)
                .collect()
        })
        .collect()
}

/// Whether a pattern opens with the words of `o` and says more after them.
fn opens_with(n: &Notation, o: &Opening) -> bool {
    n.parts.len() > o.says.len()
        && o.says
            .iter()
            .zip(&n.parts)
            .all(|(word, part)| part.literal() == Some(*word))
}

/// The negation of a pattern that opens with "there is", "there are",
/// "there exists" or "there exist": the same pattern with its opening
/// denied, building the same node wrapped in `not`. Every "there is" has
/// one by this rule, so no record writes it out.
fn there_is_none(n: &Notation) -> Option<Notation> {
    let o = NEGATED_OPENINGS.iter().find(|o| opens_with(n, o))?;
    let rest = n.pattern.strip_prefix(&o.says.join(" "))?;
    let mut parts: Vec<Part> =
        o.denied.iter().map(|w| Part::Lit(w.to_string())).collect();
    parts.extend(n.parts[o.says.len()..].iter().cloned());
    Some(Notation {
        pattern: format!("{}{rest}", o.denied.join(" ")),
        literals_after: literals_after(&parts),
        parts,
        folds: Some(LOGICAL_NOT.name().to_string()),
        ..n.clone()
    })
}

/// The notation records as the parser reads them (`compile_notations`).
pub struct Compiled {
    pub notations: Vec<Notation>,
    /// The words the patterns write.
    pub words: IndexSet<String>,
    /// Their symbols, longest first.
    pub symbols: Vec<String>,
    /// Each run of raised characters a pattern writes (`Vocabulary`).
    pub raised_symbols: IndexSet<String>,
}

/// Turn notation records into patterns the parser can match, with the
/// words and symbols they declare.
pub fn compile_notations(records: &[Record]) -> Checked<Compiled> {
    let mut out: Vec<Notation> = Vec::new();
    let mut words: IndexSet<String> = IndexSet::new();
    let mut symbols: IndexSet<String> = IndexSet::new();
    let mut raised_symbols: IndexSet<String> = IndexSet::new();
    for r in records {
        if r.kind != RecordKind::Notation {
            continue;
        }
        let raw = str::trim(r.field_or_empty("pattern"));
        if raw.is_empty() {
            continue;
        }
        let levels: Vec<&str> = r
            .field_or_empty("level")
            .split(',')
            .map(str::trim)
            .collect();
        let assocs: Vec<&str> = r
            .field_or_empty("assoc")
            .split(',')
            .map(str::trim)
            .collect();
        // A record may declare that one of its patterns is the negation of
        // another. Both then build the same tree, so "n is not odd" and
        // "not (n is odd)" are one formula wherever two are compared.
        let folded = NEGATES.captures(r.field_or_empty("negates"));
        let spells = SPELLS.captures(r.field_or_empty("spells"));
        let wraps = WRAPS.captures(r.field_or_empty("wraps"));
        let places: Option<Vec<usize>> = r.field("places").map(|p| {
            p.split_whitespace()
                .filter_map(|n| n.parse::<usize>().ok())
                .collect()
        });
        let nests: Option<Vec<Nest>> = r.field("nests").map(|p| {
            p.split(',')
                .filter_map(|level| {
                    let holes: Vec<usize> = level
                        .split_whitespace()
                        .filter_map(|n| n.parse::<usize>().ok())
                        .collect();
                    match holes.as_slice() {
                        [name, domain] => Some(Nest {
                            name: *name,
                            domain: *domain,
                        }),
                        _ => None,
                    }
                })
                .collect()
        });
        let bounds: Option<Bounds> = match r.field("bounds") {
            None => None,
            Some(said) => {
                let Some(m) = BOUNDS.captures(said) else {
                    return Err(Problem::new(
                        &r.path,
                        r.lines.get("bounds").copied().unwrap_or(r.line),
                        format!(
                            "notation {}: `bounds {}` is not `hole N by hole M`, with `, joined to hole K by <notation>` or without",
                            r.name,
                            str::trim(said)
                        ),
                    ));
                };
                Some(Bounds {
                    name: m[1].parse().unwrap(),
                    to: m[2].parse().unwrap(),
                    join: m
                        .get(3)
                        .map(|hole| Wrap::new(hole.as_str().parse().unwrap(), &m[4])),
                })
            }
        };
        let joins: Option<Join> = match r.field("joins") {
            None => None,
            Some(said) => {
                let Some(m) = JOINS.captures(said) else {
                    return Err(Problem::new(
                        &r.path,
                        r.lines.get("joins").copied().unwrap_or(r.line),
                        format!(
                            "notation {}: `joins {}` is not `hole N to hole M by <notation>`",
                            r.name,
                            str::trim(said)
                        ),
                    ));
                };
                Some(Join {
                    first: m[1].parse().unwrap(),
                    then: m[2].parse().unwrap(),
                    by: Wrap::new(m[1].parse().unwrap(), &m[3]),
                })
            }
        };
        let maps: Option<Maps> = match r.field("maps") {
            None => None,
            Some(said) => {
                let Some(m) = MAPS.captures(said) else {
                    return Err(Problem::new(
                        &r.path,
                        r.lines.get("maps").copied().unwrap_or(r.line),
                        format!(
                            "notation {}: `maps {}` is none of `hole N over hole M in ℕ`, `hole N over hole M from hole K` and `hole N over hole M between holes J and K`",
                            r.name,
                            str::trim(said)
                        ),
                    ));
                };
                Some(Maps {
                    formula: m[1].parse().unwrap(),
                    letter: m[2].parse().unwrap(),
                    runs: match (m.get(3), m.get(4), m.get(5)) {
                        (Some(from), _, _) => {
                            LetterRuns::From(from.as_str().parse().unwrap())
                        }
                        (None, Some(from), Some(to)) => LetterRuns::Between {
                            from: from.as_str().parse().unwrap(),
                            to: to.as_str().parse().unwrap(),
                        },
                        _ => LetterRuns::Naturals,
                    },
                })
            }
        };
        let binds = binding(r)?;
        let instead = instead_of(r)?;
        let (mut holes, yields) = categories(r, raw, binds.as_ref());
        // Its `sort` field says what the node holds, a function, where the
        // text writes the function's value.
        if let Some(hole) = maps.and_then(|m| holes.get_mut(m.formula - 1)) {
            *hole = "any".to_string();
        }
        let repeat = repeat_of(r, holes.len())?;
        let mut shapes: Vec<Vec<Part>> = Vec::new();
        for pat in patterns_of(raw) {
            raised_symbols.extend(
                pat.split(|c| !is_raised(c) || c == RAISED_HOLE)
                    .filter(|run| !run.is_empty())
                    .map(String::from),
            );
            let mut parts = Vec::new();
            for piece in PIECE.find_iter(pat) {
                let piece = piece.as_str();
                if piece == "_" {
                    parts.push(Part::Hole);
                    continue;
                }
                // A literal may run a word straight into a symbol, as `gcd(`
                // does. Split it, or the word is never declared and every use
                // of it falls back to single letters.
                for bit in BIT.find_iter(piece) {
                    let bit = bit.as_str();
                    if bit.chars().eq([RAISED_HOLE]) {
                        parts.push(Part::Raised);
                        continue;
                    }
                    parts.push(Part::Lit(bit.to_string()));
                    if bit.chars().all(is_letter) {
                        words.insert(bit.to_string());
                    } else if bit != "("
                        && bit != ")"
                        && !bit.chars().all(|c| c.is_ascii_digit())
                    {
                        symbols.insert(bit.to_string());
                    }
                }
            }
            shapes.push(parts);
        }
        // What a node is called and what stands in it: a record's name and the
        // literal of the pattern that matched. Both are needed, or `a < b` and
        // `a ≥ b` are one tree, since they are patterns of one record.
        //
        // A pattern that spells another builds the other's node, which is how
        // `2r` and `2·r` come out the same, and a pattern declared as the
        // negation of another carries that one's literal, so that the wrapping
        // in `not` is the only difference between the two spellings.
        // A raised numeral is written into the literal as the pattern
        // writes it, so `xⁿ` is a node of its own beside `x^n`.
        let literal_of = |parts: &[Part]| -> String {
            parts
                .iter()
                .filter_map(|p| match p {
                    Part::Raised => Some(RAISED_HOLE.to_string()),
                    other => other.literal().map(String::from),
                })
                .collect()
        };
        let yields_whole = r
            .field("sort")
            .and_then(|sort| sort.split_once('→'))
            .and_then(|(_, out)| Whole::read_open(out))
            .map(Arc::new);
        for (n, parts) in shapes.iter().enumerate() {
            let mut stands = literal_of(parts);
            let mut under = r.name.clone();
            let folds_here = folded
                .as_ref()
                .is_some_and(|f| f[1].parse::<usize>().ok() == Some(n + 1));
            if folds_here {
                let base: usize = folded.as_ref().unwrap()[3].parse().unwrap();
                stands = literal_of(&shapes[base - 1]);
            } else if let Some(sp) = &spells {
                under = sp[1].to_string();
                stands = sp[2].to_string();
            }
            let level = if n < levels.len() {
                levels[n]
            } else {
                levels[0]
            };
            let assoc = if n < assocs.len() {
                assocs[n]
            } else {
                assocs[0]
            };
            let key_id =
                NotationId::of(if under.is_empty() { &r.name } else { &under });
            let made = Notation {
                key_id,
                record_id: NotationId::of(&r.name),
                literal_id: LiteralId::of(key_id, &stands),
                literal: stands,
                stands_under: under,
                name: r.name.clone(),
                pattern: patterns_of(raw)[n].to_string(),
                parts: parts.clone(),
                literals_after: literals_after(parts),
                holes: holes.clone(),
                yields: yields.clone(),
                yields_whole: yields_whole.clone(),
                level: str::trim(level).to_string(),
                assoc: if assoc.is_empty() {
                    None
                } else {
                    Some(assoc.to_string())
                },
                binds: binds.clone(),
                folds: if folds_here {
                    Some(folded.as_ref().unwrap()[2].to_string())
                } else {
                    None
                },
                fold: None,
                sort: r.field("sort").map(String::from),
                wrap: wraps
                    .as_ref()
                    .map(|w| Wrap::new(w[1].parse().unwrap(), &w[2])),
                places: places.clone(),
                nests: nests.clone(),
                bounds: bounds.clone(),
                joins: joins.clone(),
                maps,
                repeat: repeat.clone(),
                shadowed: r.field("shadowed").is_some(),
                phrase: r.phrase.is_some(),
                wanted: r.field("wanted").map(|w| str::trim(w).to_string()),
                instead,
                decided: decided_of(r),
            };
            let negated = if folds_here {
                None
            } else {
                there_is_none(&made)
            };
            out.push(made);
            if let Some(negated) = negated {
                let opening = negated.parts.iter().filter_map(Part::literal);
                for word in opening.filter(|w| w.chars().all(is_letter)) {
                    words.insert(word.to_string());
                }
                out.push(negated);
            }
        }
    }
    // A folded pattern builds the notation that wraps it, so it needs that
    // notation's literal too: `n is not odd` has to come out the same as
    // `not (n is odd)`, down to what stands in the outer node.
    let mut literals: IndexMap<String, String> = IndexMap::new();
    let mut yields: IndexMap<String, String> = IndexMap::new();
    for n in &out {
        literals
            .entry(n.key().to_string())
            .or_insert_with(|| n.literal.clone());
        yields
            .entry(n.key().to_string())
            .or_insert_with(|| n.yields.clone());
    }
    for n in &mut out {
        if let Some(folds) = &n.folds {
            let literal = literals.get(folds).map_or("", String::as_str);
            let wrapping = NotationId::of(folds);
            n.fold = Some(Spelling::new(wrapping, LiteralId::of(wrapping, literal)));
        }
        // A wrapping notation's node carries its own literal and what it
        // yields, as it would parsed where it is written.
        if let Some(w) = &mut n.wrap {
            let literal = literals.get(&w.name).cloned().unwrap_or_default();
            let made = yields.get(&w.name).cloned().unwrap_or_default();
            w.fill_in(literal, made);
        }
        let joining = n.joins.as_mut().map(|j| &mut j.by);
        let bounding = n.bounds.as_mut().and_then(|b| b.join.as_mut());
        for w in joining.into_iter().chain(bounding) {
            let literal = literals.get(&w.name).cloned().unwrap_or_default();
            let made = yields.get(&w.name).cloned().unwrap_or_default();
            w.fill_in(literal, made);
        }
    }
    // A symbol may be a prefix of another, so try the longest first.
    let mut symbols: Vec<String> = symbols.into_iter().collect();
    symbols.sort_by(|a, b| {
        b.chars()
            .count()
            .cmp(&a.chars().count())
            .then_with(|| a.cmp(b))
    });
    Ok(Compiled {
        notations: out,
        words,
        symbols,
        raised_symbols,
    })
}

regex!(TIGHTER_THAN, r"^tighter than\s+(.*)");

/// The partial order. `tighter[a]` is everything a binds more tightly than,
/// closed under transitivity. Levels unrelated in either direction are
/// incomparable and an expression mixing them needs brackets.
pub fn compile_precedence(records: &[Record]) -> IndexMap<String, IndexSet<String>> {
    let mut direct: IndexMap<String, Vec<String>> = IndexMap::new();
    for r in records {
        if r.kind != RecordKind::Precedence {
            continue;
        }
        for (key, value) in &r.fields {
            if key == "note" {
                continue;
            }
            if let Some(m) = TIGHTER_THAN.captures(str::trim(value)) {
                direct.insert(
                    key.clone(),
                    m[1].split(',')
                        .map(|x| str::trim(x).trim_end_matches('.').to_string())
                        .collect(),
                );
            }
        }
    }
    let mut tighter = IndexMap::new();
    for start in direct.keys() {
        let mut seen: IndexSet<String> = IndexSet::new();
        let mut stack: Vec<String> = direct.get(start).cloned().unwrap_or_default();
        while let Some(lv) = stack.pop() {
            if seen.contains(&lv) {
                continue;
            }
            seen.insert(lv.clone());
            stack.extend(direct.get(&lv).cloned().unwrap_or_default());
        }
        tighter.insert(start.clone(), seen);
    }
    tighter
}

/// How two precedence levels stand to each other.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tighter {
    Yes,
    No,
    Incomparable,
}

/// Whether a nests inside b.
pub fn binds_tighter(
    tighter: &IndexMap<String, IndexSet<String>, FxBuildHasher>,
    a: &str,
    b: &str,
) -> Tighter {
    if a == b {
        return Tighter::Incomparable;
    }
    if tighter.get(a).is_some_and(|s| s.contains(b)) {
        return Tighter::Yes;
    }
    if tighter.get(b).is_some_and(|s| s.contains(a)) {
        return Tighter::No;
    }
    Tighter::Incomparable
}
