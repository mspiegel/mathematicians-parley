//! The one reading of a text's lines that says what sort each name is.
//!
//! `READERS.md` says a set's sort says what it holds and the page never
//! writes it, and `GRAMMAR.md` says how it is read: each notation's `sort`
//! field in `corpus/db/notation.records` relates the sorts of its holes, and
//! a name takes the most general sort the text allows. This module is that
//! reading: sort terms, the one field's syntax, unification, and inference
//! over a parse tree, a line at a time. The checker decides what to read and
//! reports what does not fit.
//!
//! A sort term is `number`, `point`, `formula`, `group-element`,
//! `ring-element`, `set of S`, `property of S`, `function from S to S`, or
//! a variable. A variable is *flexible* when the text may still say what it
//! is, and *rigid* when it stands for "any sort" a statement declared —
//! `let X be a set` makes X a set of a rigid sort, which its own statement and proof may not narrow,
//! since the statement is claimed of every sort. A cited statement's sorts
//! are copied flexible at each use, so each citing step takes the sort it
//! needs.
//!
//! Unifying two sorts that do not fit gives back a decline saying why. That
//! is a value: the checker reports it, and nothing tries another reading
//! after it.

use std::mem;
use std::sync::Arc;

use indexmap::{IndexMap, IndexSet};
use smallvec::SmallVec;

use crate::corpus::define::{KindSaid, SlotKind, Thing};
use crate::corpus::{
    define_parts, phrases, ArgumentRole, DefineParts, HeadArgument, Intro, ItemImport,
    Method, Range, Record, Recursion, Requires, ScopeId, Step, Theorem,
};
use crate::formula::interner::{Interner, Near};
use crate::formula::notation::HoleRun;
use crate::formula::notation_id::NotationId;
use crate::formula::page::Written;
use crate::formula::symbol::Symbol;
use crate::formula::{Binds, Grammar, Node, Side, Sort, Sorts, Whole};
use crate::matching::{self, Defined, FxIndexMap, FxIndexSet};
use crate::notations::{
    COMPLEX_MATRICES, EQUALITY, FOR_ALL, FOR_ALL_GROUPS, GROUP_RING, IDENTITY_MATRIX,
    IS_A_GROUP, NUMERAL, REAL_MATRICES, THERE_IS_GROUP, ZERO_MATRIX,
};
use crate::outcome::{At, Built, Declined, Route};
use crate::sorts::introduction::{Form, Introduction};
use crate::sorts::{define_sorts, file_definitions, unlabel, Env};
use crate::text::repr;
use crate::{corpus, regex, sorts};

/// A sort that is not a set, property or function of something, or a side
/// of a matrix (`Side`), which stands only inside a matrix's sort.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Atom {
    Number,
    Point,
    Formula,
    /// The group of this name, which stands only inside an element's sort.
    Group(Symbol),
    /// A matrix's side that is one: the page writes 1, or it is a
    /// vector's column.
    One,
    /// A matrix's side of any other size.
    Other,
}

impl Atom {
    fn parse(word: &str) -> Option<Atom> {
        Some(match word {
            "number" => Atom::Number,
            "point" => Atom::Point,
            "formula" => Atom::Formula,
            _ => return None,
        })
    }
}

pub type VarId = usize;

/// A sort as the reading holds it: an atom, a set, property or function of
/// sorts, or a variable the text may still settle.
///
/// Its parts are shared rather than owned: a sort is copied every time the
/// store follows a variable to it (`Store::find`), many times for each
/// name a line reads, and a copy of a shared part is a count.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SortTerm {
    Atom(Atom),
    Set(Arc<SortTerm>),
    Property(Arc<SortTerm>),
    Function(Arc<SortTerm>, Arc<SortTerm>),
    Pair(Arc<SortTerm>, Arc<SortTerm>),
    /// A matrix, of its rows and its columns, each `Atom::One`,
    /// `Atom::Other` or a variable.
    Matrix(Arc<SortTerm>, Arc<SortTerm>),
    /// An element of a group, `Atom::Group` or a variable.
    Element(Arc<SortTerm>),
    /// An element of the ring 𝔽₂[G] of a group, `Atom::Group` or a
    /// variable.
    RingElement(Arc<SortTerm>),
    Var(VarId),
}

impl SortTerm {
    fn matrix(rows: SortTerm, columns: SortTerm) -> SortTerm {
        SortTerm::Matrix(Arc::new(rows), Arc::new(columns))
    }

    /// A matrix of sides not yet known.
    fn any_matrix(store: &mut Store) -> SortTerm {
        let (rows, columns) = (store.var(), store.var());
        SortTerm::matrix(rows, columns)
    }

    /// An element of the group of this name.
    fn element_of(group: &str) -> SortTerm {
        SortTerm::Element(Arc::new(SortTerm::Atom(Atom::Group(Symbol::of(group)))))
    }

    fn set(k: SortTerm) -> SortTerm {
        SortTerm::Set(Arc::new(k))
    }

    fn property(k: SortTerm) -> SortTerm {
        SortTerm::Property(Arc::new(k))
    }

    fn function(from: SortTerm, to: SortTerm) -> SortTerm {
        SortTerm::Function(Arc::new(from), Arc::new(to))
    }

    fn pair(first: SortTerm, second: SortTerm) -> SortTerm {
        SortTerm::Pair(Arc::new(first), Arc::new(second))
    }
}

pub const NUMBER: SortTerm = SortTerm::Atom(Atom::Number);
pub const POINT: SortTerm = SortTerm::Atom(Atom::Point);
pub const FORMULA: SortTerm = SortTerm::Atom(Atom::Formula);
pub const ONE: SortTerm = SortTerm::Atom(Atom::One);
pub const OTHER: SortTerm = SortTerm::Atom(Atom::Other);

#[derive(Clone)]
struct VarData {
    bound: Option<SortTerm>,
    rigid: bool,
    said: String,
}

/// Every sort variable of a run, and what each has been fixed to.
///
/// One store serves every reader that may share variables: a cited
/// statement's sorts are copied into the reader of the proof citing it.
#[derive(Clone, Default)]
pub struct Store {
    /// Kept inline up to eight: a store is made for every signature tried
    /// against what fills its holes (`Signature::admits`), and holds the
    /// few variables of that signature.
    vars: SmallVec<[VarData; 8]>,
}

/// The fresh variables made for one copied statement (`Store::copy`).
#[derive(Default)]
pub struct Copied {
    /// By the variable each stands for.
    vars: IndexMap<VarId, SortTerm>,
    /// By the group each stands for.
    groups: IndexMap<Symbol, SortTerm>,
}

impl Store {
    /// A sort not yet known.
    pub fn var(&mut self) -> SortTerm {
        self.var_said(false, "")
    }

    fn var_said(&mut self, rigid: bool, said: &str) -> SortTerm {
        self.vars.push(VarData {
            bound: None,
            rigid,
            said: said.to_string(),
        });
        SortTerm::Var(self.vars.len() - 1)
    }

    /// The sort with every fixed variable at its head followed.
    pub fn find(&self, k: &SortTerm) -> SortTerm {
        let mut k = k.clone();
        while let SortTerm::Var(v) = k {
            match &self.vars[v].bound {
                Some(next) => k = next.clone(),
                None => break,
            }
        }
        k
    }

    /// A sort as a reader would say it.
    pub fn show(&self, k: &SortTerm) -> String {
        match self.find(k) {
            SortTerm::Var(v) => {
                let d = &self.vars[v];
                if d.rigid {
                    if d.said.is_empty() {
                        "any sort".to_string()
                    } else {
                        format!("any sort ({})", d.said)
                    }
                } else {
                    "a sort not yet settled".to_string()
                }
            }
            SortTerm::Atom(Atom::Number) => "a number".into(),
            SortTerm::Atom(Atom::Point) => "a point".into(),
            SortTerm::Atom(Atom::Formula) => "a statement".into(),
            SortTerm::Atom(Atom::Group(g)) => format!("the group {g}"),
            SortTerm::Element(g) => match self.find(&g) {
                SortTerm::Atom(Atom::Group(g)) => format!("a group element of {g}"),
                _ => "a group element".into(),
            },
            SortTerm::RingElement(g) => match self.find(&g) {
                SortTerm::Atom(Atom::Group(g)) => format!("a ring element of 𝔽₂[{g}]"),
                _ => "a ring element".into(),
            },
            SortTerm::Atom(Atom::One) => "a side of one".into(),
            SortTerm::Atom(Atom::Other) => "a side of more than one".into(),
            SortTerm::Matrix(rows, columns) => {
                match (self.find(&rows), self.find(&columns)) {
                    (SortTerm::Atom(Atom::Other), SortTerm::Atom(Atom::One)) => {
                        "a vector".into()
                    }
                    (SortTerm::Atom(Atom::One), SortTerm::Atom(Atom::Other)) => {
                        "a matrix of one row".into()
                    }
                    _ => "a matrix".into(),
                }
            }
            SortTerm::Set(k) => format!("a set of {}", self.plural(&k)),
            SortTerm::Property(k) => format!("a property of {}", self.plural(&k)),
            SortTerm::Function(a, b) => {
                format!("a function from {} to {}", self.plural(&a), self.plural(&b))
            }
            SortTerm::Pair(a, b) => {
                format!("a pair of {} and {}", self.show(&a), self.show(&b))
            }
        }
    }

    fn plural(&self, k: &SortTerm) -> String {
        let said = self.show(k);
        for (one, many) in [
            ("a number", "numbers"),
            ("a point", "points"),
            ("a group element", "group elements"),
            ("a ring element", "ring elements"),
            ("a matrix", "matrices"),
            ("a vector", "vectors"),
            ("a statement", "statements"),
            ("a set of", "sets of"),
            ("a property of", "properties of"),
            ("a function from", "functions from"),
            ("a pair of", "pairs of"),
        ] {
            if let Some(rest) = said.strip_prefix(one) {
                return format!("{many}{rest}");
            }
        }
        format!("things of {said}")
    }

    fn occurs(&self, v: VarId, k: &SortTerm) -> bool {
        match self.find(k) {
            SortTerm::Var(w) => w == v,
            SortTerm::Atom(_) => false,
            SortTerm::Set(c)
            | SortTerm::Property(c)
            | SortTerm::Element(c)
            | SortTerm::RingElement(c) => self.occurs(v, &c),
            SortTerm::Function(a, b)
            | SortTerm::Pair(a, b)
            | SortTerm::Matrix(a, b) => self.occurs(v, &a) || self.occurs(v, &b),
        }
    }

    /// Make the two sorts one, or decline where they cannot be.
    ///
    /// The decline does not say the sorts: most are asked only whether two
    /// sorts fit, and a caller that reports a clash says why with `apart`,
    /// called after the decline.
    pub fn unify(&mut self, a: &SortTerm, b: &SortTerm) -> Route<()> {
        let (a, b) = (self.find(a), self.find(b));
        if let (SortTerm::Var(x), SortTerm::Var(y)) = (&a, &b) {
            if x == y {
                return Built(());
            }
        }
        if let SortTerm::Var(v) = a {
            if !self.vars[v].rigid {
                if self.occurs(v, &b) {
                    return Route::no("a sort would have to hold itself");
                }
                self.vars[v].bound = Some(b);
                return Built(());
            }
        }
        if let SortTerm::Var(v) = b {
            if !self.vars[v].rigid {
                return self.unify(&b, &a);
            }
        }
        if matches!(a, SortTerm::Var(_)) || matches!(b, SortTerm::Var(_)) {
            return Route::no("a sort declared of any sort would have to be another");
        }
        let joined = match (&a, &b) {
            (SortTerm::Atom(x), SortTerm::Atom(y)) => x == y,
            (SortTerm::Set(x), SortTerm::Set(y))
            | (SortTerm::Element(x), SortTerm::Element(y))
            | (SortTerm::RingElement(x), SortTerm::RingElement(y))
            | (SortTerm::Property(x), SortTerm::Property(y)) => {
                !self.unify(x, y).is_declined()
            }
            (SortTerm::Function(x1, x2), SortTerm::Function(y1, y2))
            | (SortTerm::Pair(x1, x2), SortTerm::Pair(y1, y2))
            | (SortTerm::Matrix(x1, x2), SortTerm::Matrix(y1, y2)) => {
                !self.unify(x1, y1).is_declined() && !self.unify(x2, y2).is_declined()
            }
            _ => false,
        };
        if !joined {
            return Route::no("a sort where another is wanted");
        }
        Built(())
    }

    /// Why `unify` declined to make `a` one with `b`, as a reader would say
    /// it, asked after the decline: the sorts as the decline left them.
    pub fn apart(&self, a: &SortTerm, b: &SortTerm) -> String {
        let (a, b) = (self.find(a), self.find(b));
        if let SortTerm::Var(v) = a {
            if !self.vars[v].rigid {
                return format!("{} would have to hold itself", self.show(&b));
            }
        }
        if let SortTerm::Var(v) = b {
            if !self.vars[v].rigid {
                return self.apart(&b, &a);
            }
        }
        if matches!(a, SortTerm::Var(_)) || matches!(b, SortTerm::Var(_)) {
            let (rigid, other) = if matches!(a, SortTerm::Var(_)) {
                (&a, &b)
            } else {
                (&b, &a)
            };
            return format!(
                "{} is declared of any sort, and here it would have to be {}",
                self.show(rigid),
                self.show(other)
            );
        }
        format!("{} where {} is wanted", self.show(&a), self.show(&b))
    }

    /// A sort with its variables replaced by fresh flexible ones, and each
    /// group it names by one too: a cited statement's group is whichever the
    /// citation gives.
    ///
    /// The same fresh one stands wherever the same variable or group stood,
    /// so what a cited statement relates stays related in the copy.
    pub fn copy(&mut self, k: &SortTerm, seen: &mut Copied) -> SortTerm {
        match self.find(k) {
            SortTerm::Var(v) => {
                seen.vars.entry(v).or_insert_with(|| self.var()).clone()
            }
            SortTerm::Atom(Atom::Group(g)) => {
                seen.groups.entry(g).or_insert_with(|| self.var()).clone()
            }
            SortTerm::Atom(a) => SortTerm::Atom(a),
            SortTerm::Element(c) => SortTerm::Element(Arc::new(self.copy(&c, seen))),
            SortTerm::RingElement(c) => {
                SortTerm::RingElement(Arc::new(self.copy(&c, seen)))
            }
            SortTerm::Set(c) => SortTerm::set(self.copy(&c, seen)),
            SortTerm::Property(c) => SortTerm::property(self.copy(&c, seen)),
            SortTerm::Function(a, b) => {
                let a = self.copy(&a, seen);
                let b = self.copy(&b, seen);
                SortTerm::function(a, b)
            }
            SortTerm::Pair(a, b) => {
                let a = self.copy(&a, seen);
                let b = self.copy(&b, seen);
                SortTerm::pair(a, b)
            }
            SortTerm::Matrix(a, b) => {
                let a = self.copy(&a, seen);
                let b = self.copy(&b, seen);
                SortTerm::matrix(a, b)
            }
        }
    }

    fn make_rigid(&mut self, k: &SortTerm, name: &str) {
        match self.find(k) {
            SortTerm::Var(v) => {
                self.vars[v].rigid = true;
                if self.vars[v].said.is_empty() {
                    self.vars[v].said = name.to_string();
                }
            }
            SortTerm::Atom(_) => {}
            SortTerm::Set(c) | SortTerm::Property(c) => self.make_rigid(&c, name),
            SortTerm::Element(_) | SortTerm::RingElement(_) => {}
            SortTerm::Function(a, b)
            | SortTerm::Pair(a, b)
            | SortTerm::Matrix(a, b) => {
                self.make_rigid(&a, name);
                self.make_rigid(&b, name);
            }
        }
    }
}

/// A sort term as the sort it settles, in full, or None where it settles
/// none: a statement, or a sort left open.
pub fn sort(store: &Store, k: &SortTerm) -> Option<Sort> {
    Sort::of_whole(whole(store, k))
}

/// A sort term in full, each part of it shared (`shared`).
fn whole(store: &Store, k: &SortTerm) -> Arc<Whole> {
    let made = match store.find(k) {
        SortTerm::Var(_) => Whole::Open,
        SortTerm::Atom(Atom::Number) => Whole::Number,
        SortTerm::Atom(Atom::Point) => Whole::Point,
        SortTerm::Atom(Atom::Formula) => Whole::Formula,
        SortTerm::Element(g) => Whole::GroupElement(group_named(store, &g)),
        SortTerm::RingElement(g) => Whole::RingElement(group_named(store, &g)),
        SortTerm::Atom(Atom::Group(_)) => Whole::Open,
        // A side stands only inside a matrix's sort, where `side` reads it.
        SortTerm::Atom(Atom::One | Atom::Other) => Whole::Open,
        SortTerm::Matrix(rows, columns) => {
            Whole::Matrix(side(store, &rows), side(store, &columns))
        }
        SortTerm::Set(c) => Whole::Set(whole(store, &c)),
        SortTerm::Property(c) => Whole::Property(whole(store, &c)),
        SortTerm::Function(a, b) => Whole::Function(whole(store, &a), whole(store, &b)),
        SortTerm::Pair(a, b) => Whole::Pair(whole(store, &a), whole(store, &b)),
    };
    shared(made)
}

/// The name of the group a sort of its elements holds, where it is settled.
fn group_named(store: &Store, group: &SortTerm) -> Option<Symbol> {
    match store.find(group) {
        SortTerm::Atom(Atom::Group(g)) => Some(g),
        _ => None,
    }
}

/// A matrix's side as the sort in full says it.
fn side(store: &Store, k: &SortTerm) -> Side {
    match store.find(k) {
        SortTerm::Atom(Atom::One) => Side::One,
        SortTerm::Atom(Atom::Other) => Side::Other,
        _ => Side::Open,
    }
}

/// A matrix's side in full as a term, an open one a fresh variable.
fn side_term(side: Side, store: &mut Store) -> SortTerm {
    match side {
        Side::One => ONE,
        Side::Other => OTHER,
        Side::Open => store.var(),
    }
}

thread_local! {
    static NEAR_WHOLES: Near<Whole, Arc<Whole>> = Near::default();
}

/// Every sort in full made so far. A reading settles the sort of every
/// name again at every line it reads (`Reader::sorts`), and the sorts a
/// corpus writes are few, so each is made once.
static WHOLES: Interner<Whole, Arc<Whole>> = Interner::new(&NEAR_WHOLES);

/// The one copy of a sort in full (`WHOLES`).
fn shared(whole: Whole) -> Arc<Whole> {
    WHOLES.get(&whole, new_whole)
}

/// `whole`, made for the table of sorts in full, and its key.
fn new_whole(whole: &Whole) -> (Whole, Arc<Whole>) {
    (whole.clone(), Arc::new(whole.clone()))
}

// ------------------------------------------------------------ the field

/// A sort as a notation's `sort` field writes it, with its variables not
/// yet made.
#[derive(Clone, Debug, PartialEq)]
enum Template {
    Atom(Atom),
    Set(Box<Template>),
    Property(Box<Template>),
    Function(Box<Template>, Box<Template>),
    Pair(Box<Template>, Box<Template>),
    /// A matrix, of its rows and its columns: `matrix(α, β)`, `matrix(1,
    /// α)`, `vector` for `Matrix(Other, One)`, and `matrix` alone for one
    /// whose sides are each `Fresh`.
    Matrix(Box<Template>, Box<Template>),
    /// A matrix's side the field does not relate to any other: a fresh
    /// variable at each place it stands.
    Fresh,
    /// An element of a group, by the variable that stands for the group:
    /// every element one field writes is of one group (`with_one_group`).
    Element(usize),
    /// An element of the ring of a group, by the group's variable, which is
    /// the one the field's group elements have.
    RingElement(usize),
    /// A variable, by its letter's place in the Greek alphabet from α: a
    /// signature is made fresh at every node read with it (`instance`),
    /// and its variables are then looked up by place, not by name.
    Var(usize),
}

/// How many sort variables are single letters: α to ω.
const LETTERS: usize = 'ω' as usize - 'α' as usize + 1;

/// The sort variable at `place`, α at 0: a Greek letter to ω, and past it
/// α with the place written after it, α25 after ω.
pub fn sort_variable(place: usize) -> String {
    match u32::try_from(place)
        .ok()
        .filter(|_| place < LETTERS)
        .and_then(|p| char::from_u32('α' as u32 + p))
    {
        Some(letter) => letter.to_string(),
        None => format!("α{place}"),
    }
}

/// The place of the sort variable `text` writes (`sort_variable`); None
/// where it writes none.
pub fn sort_variable_place(text: &str) -> Option<usize> {
    let mut letters = text.chars();
    let first = letters.next().filter(|c| ('α'..='ω').contains(c))?;
    let rest = letters.as_str();
    if rest.is_empty() {
        return Some(first as usize - 'α' as usize);
    }
    let place: usize = rest.parse().ok().filter(|_| first == 'α')?;
    (place >= LETTERS && rest.chars().all(|c| c.is_ascii_digit())).then_some(place)
}

/// Whether `text` is one sort variable.
pub fn is_sort_variable(text: &str) -> bool {
    sort_variable_place(text).is_some()
}

/// The variable at `place` of `names`, made the first time it is asked.
fn named_at(
    names: &mut Vec<Option<SortTerm>>,
    place: usize,
    store: &mut Store,
) -> SortTerm {
    if names.len() <= place {
        names.resize(place + 1, None);
    }
    names[place].get_or_insert_with(|| store.var()).clone()
}

impl Template {
    /// The coarse class of a sort, as `Whole::category` gives it for a sort
    /// that is fixed, and `any` for one that is a variable.
    fn category(&self) -> &'static str {
        match self {
            Template::Atom(Atom::Number) => "number",
            Template::Atom(Atom::Point) => "point",
            Template::Atom(Atom::Formula) => "formula",
            Template::Element(_) => "group-element",
            Template::RingElement(_) => "ring-element",
            Template::Atom(Atom::Group(_)) => "any",
            Template::Matrix(..) => "matrix",
            // A side stands only inside a matrix, and is no hole's sort.
            Template::Atom(Atom::One | Atom::Other) | Template::Fresh => "any",
            Template::Set(inner) => match &**inner {
                Template::Element(_) => "group-set",
                Template::Set(_) => "set-of-sets",
                _ => "set",
            },
            Template::Property(_) => "property",
            Template::Function(..) => "function",
            Template::Pair(..) => "pair",
            Template::Var(_) => "any",
        }
    }
}

/// A `sort` field: the sort of each hole and of what the notation produces,
/// related by the variables they share.
#[derive(Clone, Debug)]
pub struct Signature {
    parts: Vec<Template>,
    result: Template,
    /// The sort each part and then the result always is, where it has no
    /// variable: made once and shared by every instance, which would
    /// otherwise build it again node by node.
    fixed: Vec<Option<SortTerm>>,
    /// The holes that repeat, where the notation's do (`Repeat`).
    run: Option<HoleRun>,
}

/// Fresh sorts for a node's holes (`Signature::instances`), kept inline
/// where they fit: every node read and every signature tried against what
/// fills its holes makes them, and most notations have four holes or fewer.
pub type HoleSorts = SmallVec<[SortTerm; 4]>;

/// The sort a template always is, where it has no variable.
fn fixed(t: &Template) -> Option<SortTerm> {
    Some(match t {
        Template::Atom(a) => SortTerm::Atom(*a),
        Template::Var(_)
        | Template::Fresh
        | Template::Element(_)
        | Template::RingElement(_) => return None,
        Template::Set(c) => SortTerm::set(fixed(c)?),
        Template::Property(c) => SortTerm::property(fixed(c)?),
        Template::Function(a, b) => SortTerm::function(fixed(a)?, fixed(b)?),
        Template::Pair(a, b) => SortTerm::pair(fixed(a)?, fixed(b)?),
        Template::Matrix(a, b) => SortTerm::matrix(fixed(a)?, fixed(b)?),
    })
}

/// Two holes of a signature, one a thing and the other a set holding
/// things of its sort (`Signature::members`), x and S of x ∈ S.
#[derive(Clone, Copy, Debug)]
pub struct MemberHoles {
    /// The hole of the thing, by its place among the holes.
    pub element: usize,
    /// The hole of the set, by its place among the holes.
    pub set: usize,
}

impl Signature {
    pub fn holes(&self) -> usize {
        self.parts.len()
    }

    /// The category of each hole and of the result: the coarse class the
    /// parser tells readings apart by.
    pub fn categories(&self) -> (Vec<&'static str>, &'static str) {
        let holes = self.parts.iter().map(Template::category).collect();
        (holes, self.result.category())
    }

    /// The category of one hole, as `categories` gives it.
    pub fn hole_category(&self, hole: usize) -> Option<&'static str> {
        self.parts.get(hole).map(Template::category)
    }

    /// Whether two holes are of one sort, as a part and the set it is a
    /// part of are in `for all _ ⊆ _, _`.
    pub fn same_sort(&self, a: usize, b: usize) -> bool {
        matches!((self.parts.get(a), self.parts.get(b)), (Some(x), Some(y)) if x == y)
    }

    /// Each pair of holes the signature relates as a thing and a set
    /// holding things of its sort: `α` and `set of α`, as a membership's
    /// are.
    pub fn members(&self) -> Vec<MemberHoles> {
        let mut out = Vec::new();
        for (i, a) in self.parts.iter().enumerate() {
            let Template::Var(x) = a else { continue };
            for (j, b) in self.parts.iter().enumerate() {
                if let Template::Set(inner) = b {
                    if matches!(&**inner, Template::Var(y) if y == x) {
                        out.push(MemberHoles { element: i, set: j });
                    }
                }
            }
        }
        out
    }

    /// Fresh hole sorts for a node of `count` children and its result sort,
    /// with fresh variables: the signature's own holes, and where a run of
    /// its holes repeats (`repeats`), each child of a repeat with the sort
    /// of the hole it repeats. A variable of the run that a function takes
    /// an argument of is fresh at each repeat, and the function takes one
    /// more argument for each: `f(a, b, c)` applies a function from α to a
    /// function from β to a function from δ to γ. Any other variable is
    /// shared, so every element of {a, b, c, d, e} is of one sort. None for
    /// a count the signature does not take.
    pub fn fresh_for(
        &self,
        store: &mut Store,
        count: usize,
    ) -> Option<(HoleSorts, SortTerm)> {
        if count == self.parts.len() {
            return Some(self.fresh(store));
        }
        let run = self.run?;
        let times = run.extra(count)? / run.size;
        Some(self.repeated(store, run, times))
    }

    /// Fresh hole sorts and result sort, with fresh variables.
    pub fn fresh(&self, store: &mut Store) -> (HoleSorts, SortTerm) {
        let mut names: Vec<Option<SortTerm>> = Vec::new();
        let mut holes = HoleSorts::new();
        for k in 0..self.parts.len() {
            holes.push(self.instance_of(k, &mut names, store));
        }
        let result = self.instance_of(self.parts.len(), &mut names, store);
        (holes, result)
    }

    fn new(parts: Vec<Template>, result: Template) -> Signature {
        let fixed = parts.iter().chain([&result]).map(fixed).collect();
        Signature {
            parts,
            result,
            fixed,
            run: None,
        }
    }

    /// Fresh sorts for a node of `count` children (`fresh_for`), or for the
    /// holes the signature writes where it takes no node of that count, of
    /// which the holes it has are compared and the rest are not.
    fn fresh_at(&self, store: &mut Store, count: usize) -> (HoleSorts, SortTerm) {
        match self.fresh_for(store, count) {
            Some(made) => made,
            None => self.fresh(store),
        }
    }

    /// The signature of a notation a run of whose holes repeats.
    pub fn repeating(self, run: Option<HoleRun>) -> Signature {
        Signature { run, ..self }
    }

    /// The signature of the node a pattern builds of its holes `places`,
    /// counted from 1, where it leaves others out: `lim(_ → _) _(_) = _`
    /// builds a node of holes 2, 3 and 5.
    pub fn placed(&self, places: &[usize]) -> Signature {
        let parts = places
            .iter()
            .filter_map(|p| self.parts.get(p.checked_sub(1)?).cloned())
            .collect();
        Signature::new(parts, self.result.clone())
    }

    /// The holes and the result of a node whose run is written `times`
    /// more times than the pattern writes it, instantiated together
    /// (`fresh_for`).
    fn repeated(
        &self,
        store: &mut Store,
        run: HoleRun,
        times: usize,
    ) -> (HoleSorts, SortTerm) {
        let in_run: Vec<usize> = (run.first..run.first + run.size)
            .filter_map(|h| self.parts.get(h))
            .flat_map(Template::variables)
            .collect();
        let taken: Vec<usize> = self
            .parts
            .iter()
            .chain([&self.result])
            .flat_map(Template::arguments)
            .collect();
        let mut made = RunInstances {
            names: Vec::new(),
            copies: vec![Vec::new(); times],
            curried: in_run.into_iter().filter(|v| taken.contains(v)).collect(),
        };
        let count = run.written + times * run.size;
        let repeats = run.first + run.size..run.first + run.size + times * run.size;
        let mut holes = HoleSorts::new();
        for child in 0..count {
            let hole = run.hole_of(child, count);
            let copy = repeats
                .contains(&child)
                .then(|| (child - repeats.start) / run.size);
            let sort = match self.parts.get(hole) {
                Some(part) => made.instance(part, copy, store),
                None => store.var(),
            };
            holes.push(sort);
        }
        let result = made.instance(&self.result, None, store);
        (holes, result)
    }

    /// Part `k` instantiated, the result where `k` is past the parts: the
    /// shared sort where it has no variable.
    fn instance_of(
        &self,
        k: usize,
        names: &mut Vec<Option<SortTerm>>,
        store: &mut Store,
    ) -> SortTerm {
        if let Some(sort) = &self.fixed[k] {
            return sort.clone();
        }
        instance(self.parts.get(k).unwrap_or(&self.result), names, store)
    }

    /// Whether what fills the holes, in the sorts the reading settled, fits
    /// the signature: `C(n, 1)` with C a function taking its arguments one
    /// at a time does not fit a function on pairs. A part of no settled sort
    /// fits.
    pub fn admits(&self, filled: &[&Sort]) -> bool {
        let mut store = Store::default();
        let (holes, _) = self.fresh_at(&mut store, filled.len());
        holes.iter().zip(filled).all(|(hole, sort)| {
            let Some(said) = term_of_sort(sort, &mut store) else {
                return true;
            };
            !store.unify(hole, &said).is_declined()
        })
    }

    /// Whether some hole takes a sort the same hole of `other` does not, so
    /// that what fills a pattern both write says which is meant. A hole
    /// either leaves open tells nothing apart.
    pub fn told_apart(&self, other: &Signature) -> bool {
        let mut store = Store::default();
        let (ours, _) = self.fresh(&mut store);
        let (theirs, _) = other.fresh(&mut store);
        ours.iter()
            .zip(&theirs)
            .any(|(a, b)| store.unify(a, b).is_declined())
    }

    /// What a node of this signature produces, where the sorts of what fills
    /// its holes settle a result the signature leaves to a variable:
    /// application's β, from the function in its first hole, so cos(x) is a
    /// number and |cos(x)| an absolute value. None where they do not, or
    /// where they disagree with the signature, which the hole check reports.
    pub fn settled(&self, filled: &[&Sort]) -> Option<Sort> {
        let mut store = Store::default();
        let (holes, result) = self.fresh_at(&mut store, filled.len());
        for (hole, sort) in holes.iter().zip(filled) {
            let Some(whole) = sort.full() else { continue };
            let said = term_of(whole, &mut store);
            if store.unify(hole, &said).is_declined() {
                return None;
            }
        }
        if matches!(store.find(&result), SortTerm::Var(_)) {
            return None;
        }
        sort(&store, &result)
    }
}

/// A sort as a term: in full where the reading settled it, and otherwise
/// the most a category says, `pair` a pair of things of any sort and `set`
/// a set of them; None for a category that says nothing.
fn term_of_sort(sort: &Sort, store: &mut Store) -> Option<SortTerm> {
    if let Some(whole) = sort.full() {
        return Some(term_of(whole, store));
    }
    Some(match sort.name()? {
        "number" => NUMBER,
        "point" => POINT,
        "group-element" => SortTerm::Element(Arc::new(store.var())),
        "ring-element" => SortTerm::RingElement(Arc::new(store.var())),
        "matrix" => SortTerm::any_matrix(store),
        "set" => SortTerm::set(store.var()),
        "pair" => SortTerm::pair(store.var(), store.var()),
        "function" => SortTerm::function(store.var(), store.var()),
        _ => return None,
    })
}

/// A sort in full as a term, its open parts fresh variables.
fn term_of(whole: &Whole, store: &mut Store) -> SortTerm {
    match whole {
        Whole::Number => NUMBER,
        Whole::Point => POINT,
        Whole::Formula => FORMULA,
        Whole::GroupElement(Some(g)) => {
            SortTerm::Element(Arc::new(SortTerm::Atom(Atom::Group(*g))))
        }
        Whole::GroupElement(None) => SortTerm::Element(Arc::new(store.var())),
        Whole::RingElement(Some(g)) => {
            SortTerm::RingElement(Arc::new(SortTerm::Atom(Atom::Group(*g))))
        }
        Whole::RingElement(None) => SortTerm::RingElement(Arc::new(store.var())),
        Whole::Matrix(rows, columns) => {
            let rows = side_term(*rows, store);
            let columns = side_term(*columns, store);
            SortTerm::matrix(rows, columns)
        }
        Whole::Set(c) => SortTerm::set(term_of(c, store)),
        Whole::Property(c) => SortTerm::property(term_of(c, store)),
        Whole::Function(a, b) => {
            let a = term_of(a, store);
            let b = term_of(b, store);
            SortTerm::function(a, b)
        }
        Whole::Pair(a, b) => {
            let a = term_of(a, store);
            let b = term_of(b, store);
            SortTerm::pair(a, b)
        }
        Whole::Open => store.var(),
    }
}

/// `t` with each variable made: a fresh one the first time its place is
/// met, and the same one after, which `names` holds by place.
fn instance(
    t: &Template,
    names: &mut Vec<Option<SortTerm>>,
    store: &mut Store,
) -> SortTerm {
    match t {
        Template::Atom(a) => SortTerm::Atom(*a),
        Template::Var(place) => named_at(names, *place, store),
        Template::Fresh => store.var(),
        Template::Matrix(a, b) => {
            let a = instance(a, names, store);
            let b = instance(b, names, store);
            SortTerm::matrix(a, b)
        }
        Template::Set(c) => SortTerm::set(instance(c, names, store)),
        Template::Element(group) => {
            SortTerm::Element(Arc::new(named_at(names, *group, store)))
        }
        Template::RingElement(group) => {
            SortTerm::RingElement(Arc::new(named_at(names, *group, store)))
        }
        Template::Property(c) => SortTerm::property(instance(c, names, store)),
        Template::Function(a, b) => {
            let a = instance(a, names, store);
            let b = instance(b, names, store);
            SortTerm::function(a, b)
        }
        Template::Pair(a, b) => {
            let a = instance(a, names, store);
            let b = instance(b, names, store);
            SortTerm::pair(a, b)
        }
    }
}

impl Template {
    /// Make `group` the variable of every group element in it.
    fn put_group(&mut self, group: usize) {
        match self {
            Template::Element(of) | Template::RingElement(of) => *of = group,
            Template::Var(_) | Template::Atom(_) | Template::Fresh => {}
            Template::Set(c) | Template::Property(c) => c.put_group(group),
            Template::Function(a, b)
            | Template::Pair(a, b)
            | Template::Matrix(a, b) => {
                a.put_group(group);
                b.put_group(group);
            }
        }
    }

    /// The variables it names, by place, each once in the order met.
    fn variables(&self) -> Vec<usize> {
        let mut out = Vec::new();
        self.each_variable(&mut out);
        out
    }

    fn each_variable(&self, out: &mut Vec<usize>) {
        match self {
            Template::Var(v) if !out.contains(v) => out.push(*v),
            Template::Var(_) | Template::Atom(_) | Template::Fresh => {}
            Template::Element(_) | Template::RingElement(_) => {}
            Template::Set(c) | Template::Property(c) => c.each_variable(out),
            Template::Function(a, b)
            | Template::Pair(a, b)
            | Template::Matrix(a, b) => {
                a.each_variable(out);
                b.each_variable(out);
            }
        }
    }

    /// The variables a function in it takes as its whole argument: β of
    /// `function from α to function from β to γ`.
    fn arguments(&self) -> Vec<usize> {
        match self {
            Template::Var(_) | Template::Atom(_) | Template::Fresh => Vec::new(),
            Template::Element(_) | Template::RingElement(_) => Vec::new(),
            Template::Set(c) | Template::Property(c) => c.arguments(),
            Template::Function(a, b) => {
                let mut out = a.arguments();
                if let Template::Var(v) = **a {
                    out.push(v);
                }
                out.extend(b.arguments());
                out
            }
            Template::Pair(a, b) | Template::Matrix(a, b) => {
                let mut out = a.arguments();
                out.extend(b.arguments());
                out
            }
        }
    }
}

/// The variables of a signature whose run of holes repeats, made for one
/// node (`Signature::repeated`).
struct RunInstances {
    /// Each variable by place, as `instance` makes them.
    names: Vec<Option<SortTerm>>,
    /// For each repeat of the run, its own copy of each curried variable.
    copies: Vec<Vec<Option<SortTerm>>>,
    /// The variables of the run a function takes as its argument: each
    /// repeat has its own, and the function takes one more argument for
    /// each repeat.
    curried: Vec<usize>,
}

impl RunInstances {
    /// `t` made with these variables: in the repeat `copy` of the run,
    /// where it is one, a curried variable is that repeat's own.
    fn instance(
        &mut self,
        t: &Template,
        copy: Option<usize>,
        store: &mut Store,
    ) -> SortTerm {
        match t {
            Template::Atom(a) => SortTerm::Atom(*a),
            Template::Var(v) => self.variable(*v, copy, store),
            Template::Fresh => store.var(),
            Template::Matrix(a, b) => {
                let a = self.instance(a, copy, store);
                let b = self.instance(b, copy, store);
                SortTerm::matrix(a, b)
            }
            Template::Set(c) => SortTerm::set(self.instance(c, copy, store)),
            Template::Element(group) => {
                SortTerm::Element(Arc::new(self.variable(*group, copy, store)))
            }
            Template::RingElement(group) => {
                SortTerm::RingElement(Arc::new(self.variable(*group, copy, store)))
            }
            Template::Property(c) => SortTerm::property(self.instance(c, copy, store)),
            Template::Function(a, b) => {
                let from = self.instance(a, copy, store);
                let mut to = self.instance(b, copy, store);
                // The function from the run's variable takes the repeats'
                // arguments after its own, the last innermost.
                if let (None, Template::Var(v)) = (copy, &**a) {
                    if self.curried.contains(v) {
                        for k in (0..self.copies.len()).rev() {
                            let argument = self.variable(*v, Some(k), store);
                            to = SortTerm::function(argument, to);
                        }
                    }
                }
                SortTerm::function(from, to)
            }
            Template::Pair(a, b) => {
                let a = self.instance(a, copy, store);
                let b = self.instance(b, copy, store);
                SortTerm::pair(a, b)
            }
        }
    }

    fn variable(
        &mut self,
        v: usize,
        copy: Option<usize>,
        store: &mut Store,
    ) -> SortTerm {
        let names = match copy {
            Some(k) if self.curried.contains(&v) => &mut self.copies[k],
            _ => &mut self.names,
        };
        named_at(names, v, store)
    }
}

regex!(
    TOKEN,
    r"group-element|ring-element|set of|property of|function from|pair of|to|and|number|point|formula|matrix|vector|α[0-9]+|[α-ω]|[(),]|1"
);

/// The holes of a `sort` field, between the commas outside every bracket:
/// `matrix(α, β), matrix(β, γ)` has two.
fn holes_of(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0;
    for (at, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(str::trim(&text[start..at]));
                start = at + c.len_utf8();
            }
            _ => {}
        }
    }
    out.push(str::trim(&text[start..]));
    out.retain(|h| !h.is_empty());
    out
}

/// A `sort` field, or a decline saying what in it does not read.
/// `check_notation` reports that; everything else skips a notation whose
/// field is one.
pub fn signature(text: &str) -> Route<Signature> {
    let Some((holes_text, result_text)) = text.split_once('→') else {
        return Route::no(format!("{} has no `→` before what it produces", repr(text)));
    };
    let holes = holes_of(holes_text);
    let mut templates = Vec::new();
    for h in holes.iter().copied().chain([str::trim(result_text)]) {
        match read_template(h) {
            Built(t) => templates.push(t),
            Declined(d) => return Declined(d),
        }
    }
    with_one_group(&mut templates);
    let result = templates.pop().unwrap();
    Built(Signature::new(templates, result))
}

/// Give every group element and ring element of a field one variable for its
/// group, at the first place past those the field's letters name: a·b is of
/// the group a and b are of, and g in u + v of the group whose ring holds u
/// and v.
fn with_one_group(templates: &mut [Template]) {
    let group = templates
        .iter()
        .flat_map(Template::variables)
        .max()
        .map_or(0, |last| last + 1);
    for t in templates {
        t.put_group(group);
    }
}

/// A library function's `sort` line, `number, number → number`, as the one
/// sort the reading gives a function: a function from its first argument to
/// a function from the next, and so on to its value, which is how the
/// application patterns take their arguments. It has no holes of its own.
pub fn function_signature(text: &str) -> Route<Signature> {
    let said = match signature(text) {
        Built(said) => said,
        Declined(d) => return Declined(d),
    };
    let result = said
        .parts
        .into_iter()
        .rev()
        .fold(said.result, |value, argument| {
            Template::Function(Box::new(argument), Box::new(value))
        });
    Built(Signature::new(Vec::new(), result))
}

/// The sort a library function's name has in a formula, read off its `sort`
/// line; None where the line does not read.
pub fn function_sort(text: &str) -> Option<Sort> {
    let Built(said) = function_signature(text) else {
        return None;
    };
    let mut store = Store::default();
    let (_, value) = said.fresh(&mut store);
    sort(&store, &value)
}

fn read_template(text: &str) -> Route<Template> {
    let tokens: Vec<&str> = TOKEN.find_iter(text).map(|m| m.as_str()).collect();
    if tokens.concat().replace(' ', "") != text.replace(' ', "") {
        return Route::no(format!("{} is not a sort", repr(text)));
    }
    let (tree, rest) = match term(&tokens) {
        Built(got) => got,
        Declined(d) => return Declined(d),
    };
    if !rest.is_empty() {
        return Route::no(format!(
            "{} has {} left over",
            repr(text),
            repr(&rest.join(" "))
        ));
    }
    Built(tree)
}

fn term<'t>(tokens: &'t [&'t str]) -> Route<(Template, &'t [&'t str])> {
    let Some((&head, rest)) = tokens.split_first() else {
        return Route::no("a sort is missing");
    };
    if let Some(atom) = Atom::parse(head) {
        return Built((Template::Atom(atom), rest));
    }
    // Its group's variable is given its place once the whole field is read
    // (`with_one_group`).
    if head == "group-element" {
        return Built((Template::Element(0), rest));
    }
    if head == "ring-element" {
        return Built((Template::RingElement(0), rest));
    }
    if head == "vector" {
        let vector = Template::Matrix(
            Box::new(Template::Atom(Atom::Other)),
            Box::new(Template::Atom(Atom::One)),
        );
        return Built((vector, rest));
    }
    if head == "matrix" {
        return matrix_sides(rest);
    }
    if head == "set of" || head == "property of" {
        let (inner, rest) = match term(rest) {
            Built(got) => got,
            Declined(d) => return Declined(d),
        };
        let made = if head == "set of" {
            Template::Set(Box::new(inner))
        } else {
            Template::Property(Box::new(inner))
        };
        return Built((made, rest));
    }
    if head == "function from" {
        let (a, rest) = match term(rest) {
            Built(got) => got,
            Declined(d) => return Declined(d),
        };
        if rest.first() != Some(&"to") {
            return Route::no("`function from` wants `to`");
        }
        let (b, rest) = match term(&rest[1..]) {
            Built(got) => got,
            Declined(d) => return Declined(d),
        };
        return Built((Template::Function(Box::new(a), Box::new(b)), rest));
    }
    if head == "pair of" {
        let (a, rest) = match term(rest) {
            Built(got) => got,
            Declined(d) => return Declined(d),
        };
        if rest.first() != Some(&"and") {
            return Route::no("`pair of` wants `and`");
        }
        let (b, rest) = match term(&rest[1..]) {
            Built(got) => got,
            Declined(d) => return Declined(d),
        };
        return Built((Template::Pair(Box::new(a), Box::new(b)), rest));
    }
    if head == "to" {
        return Route::no("`to` stands without `function from`");
    }
    if head == "and" {
        return Route::no("`and` stands without `pair of`");
    }
    match sort_variable_place(head) {
        Some(place) => Built((Template::Var(place), rest)),
        None => Route::no(format!("{} is not a sort", repr(head))),
    }
}

/// The sides of a matrix after `matrix`: `(α, β)` or `(1, α)`, each a
/// variable or 1; written without them, a matrix of any sides.
fn matrix_sides<'t>(tokens: &'t [&'t str]) -> Route<(Template, &'t [&'t str])> {
    let fresh = || Box::new(Template::Fresh);
    let ["(", rows, ",", columns, ")", rest @ ..] = tokens else {
        if tokens.first() == Some(&"(") {
            return Route::no("`matrix(` wants two sides and `)`: `matrix(α, β)`");
        }
        return Built((Template::Matrix(fresh(), fresh()), tokens));
    };
    let side = |said: &str| match said {
        "1" => Built(Template::Atom(Atom::One)),
        _ => match sort_variable_place(said) {
            Some(place) => Built(Template::Var(place)),
            None => Route::no(format!(
                "{} is no side of a matrix: a side is 1 or a sort variable",
                repr(said)
            )),
        },
    };
    let (rows, columns) = match (side(rows), side(columns)) {
        (Built(rows), Built(columns)) => (rows, columns),
        (Declined(d), _) | (_, Declined(d)) => return Declined(d),
    };
    Built((Template::Matrix(Box::new(rows), Box::new(columns)), rest))
}

// ------------------------------------------------------------ reading

/// What does not fit: where, what, and why.
#[derive(Clone, Debug)]
pub struct Clash {
    pub line: At,
    pub what: String,
    pub why: String,
}

/// The sorts of one statement or proof, read in the order it is written.
///
/// `env` maps a name to its sort; a `let` shadows what came before, since a
/// block may use a letter an earlier one did. What does not fit is kept in
/// `clashes`.
#[derive(Clone)]
pub struct Reader {
    /// The file whose lines are read.
    path: String,
    /// Names here and in the sets below are interned, as `Sorts`' are,
    /// which are settled from them at every line.
    pub env: IndexMap<Symbol, SortTerm>,
    pub clashes: Vec<Clash>,
    /// Names declared of any sort, not yet fixed.
    declared: Vec<String>,
    notations: Arc<NotationSorts>,
    /// What the statement's `ε, δ range over ℝ` lines say, which a line is
    /// parsed with as it is with the sorts.
    ///
    /// This and the sets below are shared with the sorts each line is
    /// parsed with (`sorts::settled`); one that changes after that is
    /// copied first.
    pub ranges: Arc<FxIndexMap<String, String>>,
    /// The library functions in scope: those the file imports, or every one
    /// in a library record.
    pub imported: Arc<FxIndexSet<Symbol>>,
    /// The phrases in scope (`Sorts::phrases`): None in a library record,
    /// which sees every one.
    pub phrases: Option<Arc<FxIndexSet<Symbol>>>,
    /// What the `let` and `assume` lines put among numbers that need not
    /// be whole (`Sorts::reals`).
    pub reals: Arc<FxIndexSet<Symbol>>,
    /// The groups whose ring a line read so far names (`Sorts::rings`).
    pub rings: Arc<FxIndexSet<Symbol>>,
}

/// The library functions in scope in a theorem: those its file imports.
fn imported_in(thm: &Theorem, env: Env) -> FxIndexSet<Symbol> {
    env.scopes
        .get(thm.scope)
        .map(|s| s.function_names().into_iter().collect())
        .unwrap_or_default()
}

/// The phrases in scope in a theorem (`phrases_at`).
fn phrases_in(thm: &Theorem, env: Env) -> FxIndexSet<Symbol> {
    phrases_at(thm.scope, thm.line, env)
}

/// The phrases in scope at `line` of a file, by their notations' names:
/// those the file defines above it, and those whose defines the file
/// imports.
pub fn phrases_at(src: ScopeId, line: usize, env: Env) -> FxIndexSet<Symbol> {
    let Some(scope) = env.scopes.get(src) else {
        return FxIndexSet::default();
    };
    let own = scope
        .phrases
        .iter()
        .filter(|d| d.line < line)
        .filter_map(|d| match corpus::define_parts(&d.text) {
            Built(DefineParts::Phrase(p)) => {
                Some(Symbol::of(&phrases::notation_name(d, &p)))
            }
            _ => None,
        });
    let imported = scope
        .items
        .iter()
        .map(ItemImport::full)
        .filter(|full| env.g.phrases.contains(full.as_str()));
    own.chain(imported).collect()
}

/// The library functions in scope in a library record: every one, since the
/// library sees itself.
fn every_function(env: Env) -> FxIndexSet<Symbol> {
    env.g
        .functions
        .keys()
        .map(|name| Symbol::of(name))
        .collect()
}

/// Each letter a statement's range lines name, with the set it belongs to.
pub fn ranges_of(ranges: &[Range]) -> FxIndexMap<String, String> {
    let mut out = FxIndexMap::default();
    for r in ranges {
        for name in &r.names {
            out.entry(name.clone()).or_insert_with(|| r.set.clone());
        }
    }
    out
}

/// What every notation says about sorts: the signature its `sort` field
/// declares, and which of its holes bind a variable.
///
/// It depends on the grammar alone, so it is read once per grammar
/// (`Grammar::notation_sorts`) and every reader shares it; each use of a
/// signature takes fresh variables of its own (`Signature::fresh`).
pub struct NotationSorts {
    signatures: FxIndexMap<NotationId, Arc<Signature>>,
    /// The holes of each notation's node that bind a variable, as the
    /// patterns building it say.
    bound: FxIndexMap<NotationId, Vec<Binds>>,
    /// The sort of each function the library declares, by its name.
    functions: IndexMap<String, Arc<Signature>>,
}

impl NotationSorts {
    pub fn read(g: &Grammar) -> NotationSorts {
        let mut signatures: FxIndexMap<NotationId, Arc<Signature>> =
            FxIndexMap::default();
        let mut bound: FxIndexMap<NotationId, Vec<Binds>> = FxIndexMap::default();
        for n in &g.notations {
            let key = n.key_id;
            let Some(said) = &n.sort else { continue };
            if said.is_empty() {
                continue;
            }
            let Built(made) = signature(said) else {
                continue;
            };
            let made = made.repeating(n.repeat.as_ref().map(|r| r.run));
            // A node is read by its notation's own field: a spelling that
            // lays the holes out otherwise, x·c of c·x, does not say it. A
            // pattern of its own notation that leaves holes out of its node,
            // the bound letter of `lim(x → a) f(x) = L`, says the sorts of
            // the holes the node holds.
            let made = match (&n.places, n.record_id == key) {
                (Some(places), true) => Arc::new(made.placed(places)),
                _ => Arc::new(made),
            };
            if n.record_id == key {
                signatures.insert(key, made.clone());
            } else {
                signatures.entry(key).or_insert_with(|| made.clone());
            }
            signatures.entry(n.record_id).or_insert(made);
            // Counted in the holes of the node the pattern builds, which a
            // spelling of another notation may lay out otherwise: "for all
            // a, b ∈ X" binds its second hole, which in the `for-all` node it
            // nests is the set.
            if !n.holes.is_empty() {
                let entry = bound.entry(key).or_default();
                if let Some(binds) = n.node_binds() {
                    entry.push(binds);
                }
            }
        }
        let mut functions: IndexMap<String, Arc<Signature>> = IndexMap::new();
        for (name, f) in &g.functions {
            if let Built(said) = function_signature(&f.sort) {
                functions.insert(name.clone(), Arc::new(said));
            }
        }
        NotationSorts {
            signatures,
            bound,
            functions,
        }
    }

    /// The signature a node of this notation reads by, where it has one.
    pub fn signature(&self, notation: NotationId) -> Option<&Signature> {
        self.signatures.get(&notation).map(|s| &**s)
    }
}

impl Reader {
    /// A reader of the lines of the file at `path`.
    pub fn new(env: Env, path: &str) -> Reader {
        Reader {
            path: path.to_string(),
            env: IndexMap::new(),
            clashes: Vec::new(),
            declared: Vec::new(),
            notations: env.g.notation_sorts(),
            ranges: Arc::default(),
            imported: Arc::default(),
            phrases: None,
            reals: Arc::default(),
            rings: Arc::default(),
        }
    }

    /// Put among the reals the names `node` says are numbers that need
    /// not be whole (`powers::said_of`). The set is shared with sorts
    /// already settled, so it is copied only when a name is new to it.
    fn put_among_reals(&mut self, node: &Node) {
        let mut said = IndexSet::new();
        super::powers::said_of(node, &mut said);
        if said.iter().any(|name| !self.reals.contains(name)) {
            Arc::make_mut(&mut self.reals).extend(said);
        }
    }

    /// The sort of every name the lines read so far settle: what the next
    /// line is parsed with.
    pub fn sorts(&self, store: &Store) -> Sorts {
        sorts::settled(self, store)
    }

    fn of_name(&mut self, name: &str, store: &mut Store) -> SortTerm {
        if let Some(k) = self.env.get(name) {
            return k.clone();
        }
        // A name the lines never gave a sort, which the library declares as a
        // function, has the library's sort, in a copy of its own as a
        // notation's signature is.
        let library = self
            .imported
            .contains(name)
            .then(|| self.notations.functions.get(name))
            .flatten();
        let k = match library {
            Some(said) => said.fresh(store).1,
            None => store.var(),
        };
        self.env.insert(Symbol::of(name), k.clone());
        k
    }

    fn clash(&mut self, line: At, what: impl Into<String>, why: String) {
        self.clashes.push(Clash {
            line,
            what: what.into(),
            why,
        });
    }

    /// The letter a claim "for all m ∈ X, P" binds, with what X holds, or
    /// the letter "for all Y ⊆ X" binds, with X's sort; empty where the
    /// claim is neither. A claim that does not read is `check_formulas`'s
    /// to report.
    pub fn member_sorts(
        &mut self,
        claimed: &str,
        line: usize,
        env: Env,
        store: &mut Store,
    ) -> IndexMap<String, SortTerm> {
        let mut out = IndexMap::new();
        let written = Written::new(claimed, &self.path, line);
        let sorts = self.sorts(store);
        let Ok(tree) = written.formula().and_then(|s| s.read(env.g, &sorts)) else {
            return out;
        };
        let [letter, domain, _] = tree.children() else {
            return out;
        };
        if !letter.is_name() {
            return out;
        }
        let over = self.sort_of(domain, line.into(), &IndexMap::new(), store);
        if tree.notation() == FOR_ALL {
            let one = store.var();
            if !store
                .unify(&over, &SortTerm::set(one.clone()))
                .is_declined()
            {
                out.insert(letter.text().to_string(), one);
            }
        }
        out
    }

    /// The sort of a parse tree, noting every clash inside it.
    pub fn sort_of(
        &mut self,
        node: &Node,
        line: At,
        local: &IndexMap<String, SortTerm>,
        store: &mut Store,
    ) -> SortTerm {
        if node.is_name() {
            if let Some(k) = local.get(node.text().as_str()) {
                return k.clone();
            }
            return self.of_name(&node.text(), store);
        }
        if node.notation() == NUMERAL {
            return NUMBER;
        }
        let notations = Arc::clone(&self.notations);
        let count = node.children().len();
        let made = notations
            .signatures
            .get(&node.notation())
            .and_then(|make| make.fresh_for(store, count));
        let (holes, out) = match made {
            Some(made) => made,
            // A notation whose `sort` is missing or does not read, which
            // `check_notation` reports: nothing is known of its holes.
            None => {
                let holes = node.children().iter().map(|_| store.var()).collect();
                (holes, store.var())
            }
        };
        let mut inner = local.clone();
        if let Some(binds) = notations.bound.get(&node.notation()) {
            let held: IndexSet<usize> =
                binds.iter().flat_map(|b| b.held_in(count)).collect();
            for i in held {
                if i < count && node.children()[i].is_name() {
                    let v = store.var();
                    inner.insert(node.children()[i].text().to_string(), v);
                }
            }
        }
        // The letters a group's binder binds are its own group's.
        if let (THERE_IS_GROUP | FOR_ALL_GROUPS, [group, identity, _]) =
            (node.notation(), node.children())
        {
            let element = SortTerm::element_of(group.text().as_str());
            inner.insert(identity.text().to_string(), element.clone());
            inner.insert(group.text().to_string(), SortTerm::set(element));
        }
        // "P is a group …" is said of a group by its own name, and so makes
        // the P an obtain names the set of its own elements.
        if let (IS_A_GROUP, [group, _]) = (node.notation(), node.children()) {
            let own = SortTerm::set(SortTerm::element_of(group.text().as_str()));
            let got = self.sort_of(group, line, &inner, store);
            if store.unify(&got, &own).is_declined() {
                let what = group.text().to_string();
                self.clash(line, what, store.apart(&got, &own));
            }
        }
        if let (GROUP_RING, [group]) = (node.notation(), node.children()) {
            self.name_ring(group, line, &inner, store);
        }
        for (child, want) in node.children().iter().zip(holes.iter()) {
            let got = self.sort_of(child, line, &inner, store);
            if store.unify(&got, want).is_declined() {
                let what = if child.text().is_empty() {
                    child.notation_name().to_string()
                } else {
                    child.text().to_string()
                };
                self.clash(line, what, store.apart(&got, want));
            }
        }
        if let Some(said) = sized_sides(node, store) {
            if store.unify(&out, &said).is_declined() {
                let what = node.notation_name().to_string();
                self.clash(line, what, store.apart(&out, &said));
            }
        }
        out
    }

    /// `𝔽₂[group]` is written: from here on a sum of elements of the group
    /// is read in its ring. The ring is a group's own, so a set of its
    /// elements, a subgroup or a coset, names none.
    fn name_ring(
        &mut self,
        group: &Node,
        line: At,
        local: &IndexMap<String, SortTerm>,
        store: &mut Store,
    ) {
        let own = SortTerm::set(SortTerm::element_of(group.text().as_str()));
        let got = self.sort_of(group, line, local, store);
        if !group.is_name() || store.unify(&got, &own).is_declined() {
            let what = match group.is_name() {
                true => format!("𝔽₂[{}]", group.text()),
                false => "𝔽₂[…]".to_string(),
            };
            let why = "what stands in the brackets is no group a `let` line or a binder introduces";
            self.clash(line, what, why.to_string());
            return;
        }
        if !self.rings.contains(&group.text()) {
            Arc::make_mut(&mut self.rings).insert(group.text());
        }
    }

    pub fn claim(&mut self, node: &Node, line: At, store: &mut Store) {
        let k = self.sort_of(node, line, &IndexMap::new(), store);
        if store.unify(&k, &FORMULA).is_declined() {
            self.clash(line, "the line", store.apart(&k, &FORMULA));
        }
    }

    /// Make what the declared names' sorts still leave open rigid.
    ///
    /// Called once the lines declaring them are read: the statement's
    /// hypotheses and conclusion, or a block's opening lines. What they
    /// related is related; what they left open is "any sort" from here on,
    /// and a proof that narrows it is proving less than it claims.
    pub fn fix_declared(&mut self, store: &mut Store) {
        for name in mem::take(&mut self.declared) {
            if let Some(k) = self.env.get(name.as_str()).cloned() {
                store.make_rigid(&k, &name);
            }
        }
    }
}

/// The notations whose first two holes are a matrix's numbers of rows and
/// columns, written on the page: `the n × m matrices over ℝ`, `the n × n
/// identity matrix`. A side is one where its size is the numeral 1
/// (`Side::of_size`), which a `sort` field cannot say.
const SIZED: [NotationId; 4] = [
    REAL_MATRICES,
    COMPLEX_MATRICES,
    IDENTITY_MATRIX,
    ZERO_MATRIX,
];

/// The matrix a node of a `SIZED` notation yields, or the set of matrices,
/// with its sides as its sizes say them; None for a node of another
/// notation.
fn sized_sides(node: &Node, store: &mut Store) -> Option<SortTerm> {
    let ([rows, columns, ..], true) =
        (node.children(), SIZED.contains(&node.notation()))
    else {
        return None;
    };
    let matrix = SortTerm::matrix(
        side_term(Side::of_size(rows), store),
        side_term(Side::of_size(columns), store),
    );
    Some(match node.notation() {
        REAL_MATRICES | COMPLEX_MATRICES => SortTerm::set(matrix),
        _ => matrix,
    })
}

/// What a `let` line says a name is, into the reader's sorts.
///
/// `be a set` and `be an element` declare a thing of any sort. The lines
/// declaring it may still relate it to another — `X ∖ {a}` makes a the sort
/// of what X holds — so the sort is left free here and noted in `declared`,
/// and `fix_declared` fixes it once the statement or the block's opening
/// lines are read. The rest name a thing whose sort the text fixes, and the
/// line is read as a claim.
pub fn introduce(
    reader: &mut Reader,
    body: &str,
    line: At,
    env: Env,
    store: &mut Store,
) {
    let introduced = Introduction::read(Written::new(
        str::trim(&unlabel(body)),
        &reader.path,
        line.line,
    ));
    // A graph, its vertices and its edges: three sets, of things of no sort
    // the line says. Vertices and edges are whatever names the theorem gives
    // them; a graph given in full names each of them, of the sort its set
    // holds.
    if let Form::Graph(line) | Form::GraphListed(line) = &introduced.form {
        let graph = store.var_said(false, &line.graph);
        reader
            .env
            .insert(Symbol::of(&line.graph), SortTerm::set(graph));
        reader.declared.push(line.graph.clone());
        for (set, listed) in [
            (&line.vertices, line.listed.as_ref().map(|l| &l.vertices)),
            (&line.edges, line.listed.as_ref().map(|l| &l.edges)),
        ] {
            let held = store.var_said(false, set);
            reader
                .env
                .insert(Symbol::of(set), SortTerm::set(held.clone()));
            reader.declared.push(set.clone());
            for name in listed.into_iter().flatten() {
                reader.env.insert(Symbol::of(name), held.clone());
                reader.declared.push(name.clone());
            }
        }
        return;
    }
    match &introduced.form {
        // A group is a set of group elements, and its identity is among
        // them.
        Form::Group {
            group, identity, ..
        } => {
            reader.env.insert(
                Symbol::of(group),
                SortTerm::set(SortTerm::element_of(group)),
            );
            if reader.rings.contains(group.as_str()) {
                Arc::make_mut(&mut reader.rings).shift_remove(group.as_str());
            }
            reader
                .env
                .insert(Symbol::of(identity), SortTerm::element_of(group));
            return;
        }
        Form::Set(name) => {
            let v = store.var_said(false, name);
            reader.env.insert(Symbol::of(name), SortTerm::set(v));
            reader.declared.push(name.clone());
            return;
        }
        Form::Point(name) => {
            reader.env.insert(Symbol::of(name), POINT);
            return;
        }
        Form::Element(name) => {
            let v = store.var_said(false, name);
            reader.env.insert(Symbol::of(name), v);
            reader.declared.push(name.clone());
            return;
        }
        Form::Property { name, domain } => {
            let of = store.var();
            reader
                .env
                .insert(Symbol::of(name), SortTerm::property(of.clone()));
            let domain_sort = reader.of_name(domain, store);
            let wanted = SortTerm::set(of);
            if store.unify(&domain_sort, &wanted).is_declined() {
                reader.clash(line, domain, store.apart(&domain_sort, &wanted));
            }
            return;
        }
        _ => {}
    }
    if let Some(name) = introduced.name() {
        let v = store.var();
        reader.env.insert(Symbol::of(name), v);
    }
    // What the line asserts is read as a claim; a part that does not read
    // is the elaborator's to report.
    if let Some(name) = introduced.name().filter(|n| reader.reals.contains(*n)) {
        Arc::make_mut(&mut reader.reals).shift_remove(name);
    }
    if let Ok(said) = introduced.asserted(env.g, &reader.sorts(store)) {
        for node in said {
            reader.claim(&node, line, store);
            reader.put_among_reals(&node);
        }
    }
}

/// An `assume` line or another line the statement or a block opens with,
/// read as a claim, with what it puts among numbers that need not be whole
/// (`Sorts::reals`). A step's claim, a requires line and a conclusion say
/// nothing of that: they are about what the opening lines gave.
pub fn assumed_text(
    reader: &mut Reader,
    text: &str,
    line: At,
    env: Env,
    store: &mut Store,
) {
    for sentence in Written::new(text, &reader.path, line.line).sentences() {
        let node = match sentence.read_so_far(env.g, &reader.sorts(store)) {
            Ok(Built(node)) => node,
            Ok(Declined(_)) => continue,
            Err(_) => continue,
        };
        reader.claim(&node, line, store);
        reader.put_among_reals(&node);
    }
}

/// Every sentence of a line, read as a claim.
///
/// One whose reading waits on a letter's sort says nothing yet, while the
/// sorts are still being found. One that does not parse is
/// `check_formulas`'s to report, and is passed over here.
pub fn claim_text(
    reader: &mut Reader,
    text: &str,
    line: At,
    env: Env,
    store: &mut Store,
) {
    let written = Written::new(text, &reader.path, line.line);
    claim_written(reader, &written, line, env, store);
}

/// `claim_text`, of a formula as the skeleton reader or a record holds it.
pub fn claim_written(
    reader: &mut Reader,
    written: &Written,
    line: At,
    env: Env,
    store: &mut Store,
) {
    for sentence in written.sentences() {
        let node = match sentence.read_so_far(env.g, &reader.sorts(store)) {
            Ok(Built(node)) => node,
            Ok(Declined(_)) => continue,
            Err(_) => continue,
        };
        reader.claim(&node, line, store);
    }
}

/// An item's sorts, read from its own lines in the order they are written.
///
/// A record keeps the keyword of a hypothesis in the field name where a
/// proof line keeps it in the text, and has no steps.
pub fn read_record(record: &Record, env: Env, store: &mut Store) -> Reader {
    let mut reader = Reader::new(env, &record.path);
    reader.ranges = Arc::new(ranges_of(&record.ranges));
    reader.imported = Arc::new(every_function(env));
    for said in &record.slot_kinds {
        slot_kind(&mut reader, said, store);
    }
    for h in &record.hypotheses {
        if h.kind == Intro::Let {
            introduce(&mut reader, &h.text, h.line.into(), env, store);
        } else {
            let text = str::trim(&unlabel(&h.text)).to_string();
            assumed_text(&mut reader, &text, h.line.into(), env, store);
        }
    }
    for stated in &record.conclusions {
        claim_written(&mut reader, stated, stated.line().into(), env, store);
    }
    reader
}

/// Each of `names`' sorts as a `sort` line writes it, as the reading of
/// `record` leaves them, in order. A part the reading leaves open is a sort
/// variable, and parts the reading relates share one: in a meaning saying
/// `Y ⊆ W` and `Y ∈ E`, W is `set of α` and E `set of set of α`. A name the
/// reading does not reach is a variable of its own.
pub fn sort_lines_of_record(record: &Record, env: Env, names: &[&str]) -> Vec<String> {
    let mut store = Store::default();
    let reader = read_record(record, env, &mut store);
    let mut named: IndexMap<VarId, String> = IndexMap::new();
    names
        .iter()
        .map(|name| match reader.env.get(*name) {
            Some(k) => written_with_variables(&store, k, &mut named),
            None => {
                let fresh = store.var();
                written_with_variables(&store, &fresh, &mut named)
            }
        })
        .collect()
}

/// The `sort` line of a phrase naming a value, `names` its slots: each
/// slot's sort and the value's, as the reading of `record`, whose statement
/// is the phrase `=` its value, leaves them. A part the reading leaves open
/// is a sort variable, shared where the reading relates two parts.
pub fn value_phrase_sort(record: &Record, env: Env, names: &[&str]) -> String {
    let mut store = Store::default();
    let mut reader = read_record(record, env, &mut store);
    let mut named: IndexMap<VarId, String> = IndexMap::new();
    let mut slots: Vec<String> = Vec::new();
    for name in names {
        let k = match reader.env.get(*name) {
            Some(k) => k.clone(),
            None => store.var(),
        };
        slots.push(written_with_variables(&store, &k, &mut named));
    }
    let mut value = store.var();
    for stated in &record.conclusions {
        for sentence in stated.sentences() {
            let sorts = reader.sorts(&store);
            // A sentence writing a phrase not settled yet may not read this
            // time round, `f′` before `_′` takes a function: it says nothing
            // of the value, and `settle_phrases` reads it again once the
            // phrases it writes are settled. What still does not read is
            // the define's check to report (`structure::check_phrases`).
            let Ok(Built(node)) = sentence.read_so_far(env.g, &sorts) else {
                continue;
            };
            if let (EQUALITY, [_, said]) = (node.notation(), node.children()) {
                let at = stated.line().into();
                value = reader.sort_of(said, at, &IndexMap::new(), &mut store);
            }
        }
    }
    let gives = written_with_variables(&store, &value, &mut named);
    format!("{} → {gives}", slots.join(", "))
}

/// A sort as a `sort` line writes it, each variable left open by the name
/// `named` gives it, a new one the first time it is met.
fn written_with_variables(
    store: &Store,
    k: &SortTerm,
    named: &mut IndexMap<VarId, String>,
) -> String {
    match store.find(k) {
        SortTerm::Var(v) => {
            let next = named.len();
            named
                .entry(v)
                .or_insert_with(|| sort_variable(next))
                .clone()
        }
        SortTerm::Atom(Atom::Number) => "number".to_string(),
        SortTerm::Atom(Atom::Point) => "point".to_string(),
        SortTerm::Atom(Atom::Formula) => "formula".to_string(),
        SortTerm::Element(_) | SortTerm::Atom(Atom::Group(_)) => {
            "group-element".to_string()
        }
        SortTerm::RingElement(_) => "ring-element".to_string(),
        SortTerm::Atom(Atom::One) => "1".to_string(),
        SortTerm::Atom(Atom::Other) => "matrix".to_string(),
        SortTerm::Matrix(rows, columns) => {
            match (store.find(&rows), store.find(&columns)) {
                (SortTerm::Atom(Atom::Other), SortTerm::Atom(Atom::One)) => {
                    "vector".to_string()
                }
                _ => "matrix".to_string(),
            }
        }
        SortTerm::Set(c) => {
            format!("set of {}", written_with_variables(store, &c, named))
        }
        SortTerm::Property(c) => {
            format!("property of {}", written_with_variables(store, &c, named))
        }
        SortTerm::Function(a, b) => {
            let a = written_with_variables(store, &a, named);
            format!(
                "function from {a} to {}",
                written_with_variables(store, &b, named)
            )
        }
        SortTerm::Pair(a, b) => {
            let a = written_with_variables(store, &a, named);
            format!(
                "pair of {a} and {}",
                written_with_variables(store, &b, named)
            )
        }
    }
}

/// What a phrase's `where` part says one of its slots is, into the reader's
/// sorts: a set holds things of a sort the meaning may still settle, as
/// `let W be a set` does; a function takes and gives the sorts it names.
fn slot_kind(reader: &mut Reader, said: &SlotKind, store: &mut Store) {
    let sort = match &said.kind {
        KindSaid::Set => SortTerm::set(store.var_said(false, &said.slot)),
        KindSaid::Function { from, to } => {
            SortTerm::function(thing_sort(*from), thing_sort(*to))
        }
        KindSaid::Point => POINT,
        KindSaid::Number => NUMBER,
        KindSaid::Group { identity } => {
            let element = SortTerm::element_of(&said.slot);
            reader.env.insert(Symbol::of(identity), element.clone());
            SortTerm::set(element)
        }
    };
    reader.env.insert(Symbol::of(&said.slot), sort);
}

/// The sort of the things a `where` part names.
fn thing_sort(thing: Thing) -> SortTerm {
    match thing {
        Thing::Numbers | Thing::Reals => NUMBER,
        Thing::Points => POINT,
    }
}

/// What a proved theorem's statement says its names are: its hypotheses and
/// its conclusion, without the proof beneath, which is what a citation of it
/// reads.
///
/// A cited statement is read on its own, and each citation takes its own
/// copy of what it says (`Store::copy`), so the sorts a statement relates
/// stay related and nothing one citation fixes reaches another.
pub fn read_statement(thm: &Theorem, env: Env, store: &mut Store) -> Reader {
    let mut reader = Reader::new(env, &thm.path);
    reader.ranges = Arc::new(ranges_of(&thm.ranges));
    reader.imported = Arc::new(imported_in(thm, env));
    reader.phrases = Some(Arc::new(phrases_in(thm, env)));
    file_defined_sorts(&mut reader, thm, env, store);
    // A define among the hypotheses names something the statement speaks
    // of, read where it stands: it may name what a line above it gives, a
    // letter a `let` introduces or a function another define does.
    let mut defines = thm
        .defines
        .iter()
        .filter(|d| d.line < thm.conclusion_line)
        .peekable();
    for h in &thm.hypotheses {
        while let Some(d) = defines.next_if(|d| d.line < h.line) {
            defined_sorts(&mut reader, &d.text, d.line.into(), env, store);
        }
        let body = str::trim(&unlabel(&h.text[h.kind.as_str().len()..])).to_string();
        if h.kind == Intro::Let {
            introduce(&mut reader, &body, h.line.into(), env, store);
        } else {
            assumed_text(&mut reader, &body, h.line.into(), env, store);
        }
    }
    for d in defines {
        defined_sorts(&mut reader, &d.text, d.line.into(), env, store);
    }
    claim_text(&mut reader, &thm.conclusion, thm.line.into(), env, store);
    reader
}

/// An item's sorts as its `let` lines alone say them: what the item
/// declares, before its assumptions and conclusions use anything.
pub fn read_lets(record: &Record, env: Env, store: &mut Store) -> Reader {
    let mut reader = Reader::new(env, &record.path);
    reader.ranges = Arc::new(ranges_of(&record.ranges));
    reader.imported = Arc::new(every_function(env));
    for h in record.hypotheses.iter().filter(|h| h.kind == Intro::Let) {
        introduce(&mut reader, &h.text, h.line.into(), env, store);
    }
    reader
}

/// The sort of a function taking `taken` one at a time and giving `gives`:
/// a function of two is a function from the first to a function from the
/// second, as `application-to-several` reads one.
fn curried(taken: Vec<SortTerm>, gives: SortTerm) -> SortTerm {
    taken
        .into_iter()
        .rev()
        .fold(gives, |inner, one| SortTerm::function(one, inner))
}

/// The sort of a define's function giving `gives`: one on pairs
/// (`Define::pairs`) takes the pair of its two coordinates, and any other
/// its arguments one at a time (`curried`).
fn defined_sort(taken: Vec<SortTerm>, on_pairs: bool, gives: SortTerm) -> SortTerm {
    match <[SortTerm; 2]>::try_from(taken) {
        Ok([x, y]) if on_pairs => SortTerm::function(SortTerm::pair(x, y), gives),
        Ok(two) => curried(two.into(), gives),
        Err(taken) => curried(taken, gives),
    }
}

/// The sorts of the functions a define by recursion gives: each takes its
/// arguments one at a time, an index a number and a parameter a member of
/// its domain, and gives what its first rule gives, which every other rule
/// must give too. Every name is in scope in every rule, since a rule may
/// name any of the functions below its head.
fn recursion_sorts(
    reader: &mut Reader,
    said: &Recursion,
    line: At,
    env: Env,
    store: &mut Store,
) {
    let mut local_sorts = reader.sorts(store);
    let mut taken: IndexMap<String, SortTerm> = IndexMap::new();
    for a in &said.arguments {
        let one = match a.role {
            ArgumentRole::Index => NUMBER,
            ArgumentRole::Parameter => {
                let domain = Written::set(Written::new(
                    a.domain.as_str(),
                    &reader.path,
                    line.line,
                ));
                let one = store.var();
                // A domain that does not read is `check_formulas`'s to report.
                if let Ok(tree) =
                    domain.formula().and_then(|s| s.read(env.g, &local_sorts))
                {
                    let over = reader.sort_of(&tree, line, &IndexMap::new(), store);
                    let wanted = SortTerm::set(one.clone());
                    if store.unify(&over, &wanted).is_declined() {
                        reader.clash(
                            line,
                            a.domain.clone(),
                            store.apart(&over, &wanted),
                        );
                    }
                }
                one
            }
        };
        taken.insert(a.letter.clone(), one);
    }
    let mut gives: IndexMap<String, SortTerm> = IndexMap::new();
    for name in &said.names {
        gives.insert(name.clone(), store.var());
    }
    for name in &said.names {
        let curried_sort =
            curried(taken.values().cloned().collect(), gives[name].clone());
        reader.env.insert(Symbol::of(name), curried_sort);
    }
    for a in &said.arguments {
        if let Some(sort) = sort(store, &taken[&a.letter]) {
            local_sorts.insert(Symbol::of(&a.letter), sort);
        }
    }
    for rule in &said.rules {
        // The letters its head binds, at their sorts.
        let local: IndexMap<String, SortTerm> = rule
            .head
            .iter()
            .filter_map(HeadArgument::letter)
            .map(|letter| (letter.to_string(), taken[letter].clone()))
            .collect();
        let written = rule.rule.written(&reader.path, line.line);
        let Ok(tree) = written.formula().and_then(|s| s.read(env.g, &local_sorts))
        else {
            continue; // `check_recursions` says it does not read
        };
        let got = reader.sort_of(&tree, line, &local, store);
        if store.unify(&got, &gives[&rule.name]).is_declined() {
            reader.clash(line, &rule.name, store.apart(&got, &gives[&rule.name]));
        }
    }
}

/// The sorts of what the theorem sees from outside it, the definitions above
/// it and those its file imports, each read from its rule written out where
/// it was defined: in scope before the theorem's first line.
fn file_defined_sorts(reader: &mut Reader, thm: &Theorem, env: Env, store: &mut Store) {
    for (name, made) in file_definitions(thm, env) {
        let term = match made {
            Defined::Rule(rule) => {
                let mut local = IndexMap::new();
                let mut taken = Vec::new();
                for p in &rule.params {
                    let one = store.var();
                    local.insert(p.name.clone(), one.clone());
                    taken.push(one);
                }
                let gives = reader.sort_of(&rule.body, thm.line.into(), &local, store);
                defined_sort(taken, rule.on_pairs, gives)
            }
            Defined::Term(t) => {
                reader.sort_of(&t, thm.line.into(), &IndexMap::new(), store)
            }
        };
        reader.env.insert(Symbol::of(&name), term);
    }
}

/// The sort of the name a define of a theorem gives, read where the define
/// stands: of the statement (`read_statement`) or of the proof
/// (`read_theorem`), in scope in every line below it.
fn defined_sorts(reader: &mut Reader, text: &str, no: At, env: Env, store: &mut Store) {
    let Built(said) = define_parts(text) else {
        return;
    };
    let said = match said {
        DefineParts::Recursion(r) => {
            recursion_sorts(reader, &r, no, env, store);
            return;
        }
        // A phrase is the file's and gives no name a theorem
        // holds.
        DefineParts::Phrase(_) => return,
        DefineParts::One(d) => d,
    };
    let sorts = reader.sorts(store);
    // A part that does not read is `check_formulas`'s to report.
    let path = reader.path.clone();
    let part = |written: Written, sorts: &Sorts| {
        written.formula().and_then(|s| s.read(env.g, sorts))
    };
    let body = said.body.written(&path, no.line);
    if said.params.is_empty() {
        let Ok(tree) = part(body, &sorts) else {
            return;
        };
        let k = reader.sort_of(&tree, no, &IndexMap::new(), store);
        reader.env.insert(Symbol::of(&said.name), k);
        return;
    }
    // A function: what each domain holds goes in, one argument
    // at a time, what its rule gives comes out, and the
    // parameters are its rule's own names.
    let Ok(local_sorts) = define_sorts(&said, &sorts, env.g, &path, no.line) else {
        return;
    };
    let mut local = IndexMap::new();
    let mut taken = Vec::new();
    let mut domains = Vec::new();
    let mut read = true;
    for p in &said.params {
        let Ok(over_tree) = part(p.domain_written(&path, no.line), &local_sorts) else {
            read = false;
            break;
        };
        domains.push(over_tree.clone());
        let over = reader.sort_of(&over_tree, no, &IndexMap::new(), store);
        let one = store.var();
        let wanted = SortTerm::set(one.clone());
        if store.unify(&over, &wanted).is_declined() {
            reader.clash(no, p.domain.clone(), store.apart(&over, &wanted));
        }
        local.insert(p.name.clone(), one.clone());
        taken.push(one);
    }
    if !read {
        return;
    }
    let Ok(body_tree) = part(body, &local_sorts) else {
        return;
    };
    let gives = reader.sort_of(&body_tree, no, &local, store);
    // A number on {1, …, n} and {1, …, m} is a matrix, its name
    // read as one (`Rule::matrix_size`).
    let over: Vec<&Node> = domains.iter().collect();
    let size = matching::matrix_domains(&over)
        .filter(|_| said.pairs.is_none())
        .filter(|_| !store.unify(&gives, &NUMBER).is_declined());
    let named = match size {
        Some(size) => SortTerm::matrix(
            side_term(Side::of_size(&size.rows), store),
            side_term(Side::of_size(&size.columns), store),
        ),
        None => defined_sort(taken, said.pairs.is_some(), gives),
    };
    reader.env.insert(Symbol::of(&said.name), named);
}

/// What a step's citations are fitted against: its justification's, called
/// after its claim is read, with no requires line; a requires line's,
/// called after that line's fact is read, with the line.
pub type Cite<'c> =
    &'c mut dyn FnMut(&mut Reader, &mut Store, &Step, Option<&Requires>);

/// A theorem's sorts, read in the order its lines are written.
///
/// A `let` shadows an earlier name, since blocks reuse letters. What the
/// statement or a block's opening lines declared of any sort is fixed where
/// the proof under them begins. `cite` is called after each step's claim is
/// read, and after each requires line's fact, for whoever fits their
/// citations: a requires line's citation is read with what the line says.
pub fn read_theorem(
    thm: &Theorem,
    env: Env,
    store: &mut Store,
    mut cite: Option<Cite>,
) -> Reader {
    let mut reader = Reader::new(env, &thm.path);
    reader.ranges = Arc::new(ranges_of(&thm.ranges));
    reader.imported = Arc::new(imported_in(thm, env));
    reader.phrases = Some(Arc::new(phrases_in(thm, env)));
    file_defined_sorts(&mut reader, thm, env, store);
    enum Event<'t> {
        Let(&'t str),
        Said(String),
        Assumed(String),
        Define(&'t str),
        Claim(&'t Step),
        Requires(&'t Step, &'t Requires),
    }
    // Each line, where it stands, and whether reading it first fixes what
    // was declared of any sort: a define, a claim and a requires line do,
    // since the proof has begun by then.
    let mut events: Vec<(At, bool, Event)> = Vec::new();
    fn opening(intro: Intro, text: &str) -> Event<'_> {
        let rest = &text[intro.as_str().len()..];
        if intro == Intro::Let {
            Event::Let(rest)
        } else {
            Event::Assumed(str::trim(&unlabel(rest)).to_string())
        }
    }
    for h in &thm.hypotheses {
        events.push((h.line.into(), false, opening(h.kind, &h.text)));
    }
    // The conclusion is the statement's last line, so it may still relate
    // what the hypotheses declared of any sort.
    let after = thm
        .hypotheses
        .iter()
        .map(|h| h.line)
        .max()
        .unwrap_or(thm.line);
    events.push((
        At::after(after),
        false,
        Event::Said(str::trim(&unlabel(&thm.conclusion)).to_string()),
    ));
    for d in &thm.defines {
        events.push((d.line.into(), true, Event::Define(&d.text)));
    }
    for step in &thm.steps {
        for o in &step.openers {
            // An induction hypothesis says what its induction's claim does,
            // which is read where the claim is.
            if !o.is_hypothesis {
                events.push((o.line.into(), false, opening(o.kind, &o.text)));
            }
        }
        events.push((step.line.into(), true, Event::Claim(step)));
        for r in &step.requires {
            events.push((r.line.into(), true, Event::Requires(step, r)));
        }
    }
    events.sort_by_key(|e| e.0);
    for (no, fixes, event) in &events {
        let no = *no;
        if *fixes {
            reader.fix_declared(store);
        }
        match event {
            Event::Let(text) => introduce(&mut reader, text, no, env, store),
            Event::Said(text) => claim_text(&mut reader, text, no, env, store),
            Event::Assumed(text) => assumed_text(&mut reader, text, no, env, store),
            Event::Define(text) => defined_sorts(&mut reader, text, no, env, store),
            Event::Claim(step) => {
                if step.just.head.is(Method::Obtain) {
                    for name in &step.just.obtained {
                        let v = store.var();
                        reader.env.insert(Symbol::of(name), v);
                    }
                }
                claim_text(&mut reader, &step.claim_text(), no, env, store);
                if let Some(cite) = cite.as_mut() {
                    cite(&mut reader, store, step, None);
                }
            }
            Event::Requires(step, r) => {
                let fact = str::trim(&unlabel(r.fact.text())).to_string();
                claim_text(&mut reader, &fact, no, env, store);
                if let Some(cite) = cite.as_mut() {
                    cite(&mut reader, store, step, Some(r));
                }
            }
        }
    }
    reader
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sort_variables_go_on_past_omega() {
        assert_eq!(sort_variable(0), "α");
        assert_eq!(sort_variable(24), "ω");
        assert_eq!(sort_variable(25), "α25");
        for place in 0..60 {
            assert_eq!(sort_variable_place(&sort_variable(place)), Some(place));
        }
        // α with a place a letter already writes is not a second spelling.
        assert_eq!(sort_variable_place("α3"), None);
        assert_eq!(sort_variable_place("β25"), None);
    }

    #[test]
    fn a_sort_line_of_twenty_six_slots_reads() {
        let vars: Vec<String> = (0..26).map(sort_variable).collect();
        let line = format!("{} → formula", vars.join(", "));
        let Built(said) = signature(&line) else {
            panic!("{line} does not read");
        };
        let mut store = Store::default();
        let (holes, _) = said.fresh(&mut store);
        assert_eq!(holes.len(), 26);
    }
}
