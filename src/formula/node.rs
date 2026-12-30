//! A parsed formula.

use std::collections::BTreeSet;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, OnceLock};

use rustc_hash::FxHasher;

use super::interner::{Interner, Near};
use super::notation_id::{LiteralId, NotationId, Spelling, NO_LITERAL};
use super::symbol::Symbol;
use crate::matching::{FxIndexMap, Standardized};
use crate::notations::{
    FOR_ALL_GROUPS, LITERAL, NAME, NUMERAL, PROPERTY_OF, THERE_IS_GROUP,
};
use crate::sorts::infer::is_sort_variable;
use crate::term::Rpn;

/// The sort of a node: what kind of thing its term is, or none at all.
///
/// Sorts nest: a number, a set of numbers and a set of sets of numbers are
/// three sorts, and a set of things of a sort not settled is a fourth. Where
/// the reading of the lines settled a name's sort it is here whole. The
/// parser tells readings apart by a coarser class, the sort's category (a
/// number, a set, a set of sets, a function, …), which is all a notation's
/// hole asks for and all a parse tree's node knows of what it yields.
///
/// "None" is kept apart from "unknown": they are printed differently where a
/// message names a sort.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Sort {
    category: Option<Category>,
    whole: Option<Arc<Whole>>,
}

/// A sort's category by name. The categories the code itself names are
/// variants, so that a sort of one is made without allocating; any other
/// name a record or a sort line writes, a sort variable `α` among them, is
/// kept as written. `Category::of` makes a known name its variant always,
/// so two categories are equal exactly where their names are.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Category {
    Number,
    Point,
    Formula,
    GroupElement,
    RingElement,
    Matrix,
    Set,
    GroupSet,
    SetOfSets,
    Property,
    Function,
    Any,
    Variable,
    Unknown,
    Named(Arc<str>),
}

impl Category {
    fn of(name: &str) -> Category {
        match name {
            "number" => Category::Number,
            "point" => Category::Point,
            "formula" => Category::Formula,
            "group-element" => Category::GroupElement,
            "ring-element" => Category::RingElement,
            "matrix" => Category::Matrix,
            "set" => Category::Set,
            "group-set" => Category::GroupSet,
            "set-of-sets" => Category::SetOfSets,
            "property" => Category::Property,
            "function" => Category::Function,
            "any" => Category::Any,
            "variable" => Category::Variable,
            "unknown" => Category::Unknown,
            other => Category::Named(Arc::from(other)),
        }
    }

    fn name(&self) -> &str {
        match self {
            Category::Number => "number",
            Category::Point => "point",
            Category::Formula => "formula",
            Category::GroupElement => "group-element",
            Category::RingElement => "ring-element",
            Category::Matrix => "matrix",
            Category::Set => "set",
            Category::GroupSet => "group-set",
            Category::SetOfSets => "set-of-sets",
            Category::Property => "property",
            Category::Function => "function",
            Category::Any => "any",
            Category::Variable => "variable",
            Category::Unknown => "unknown",
            Category::Named(name) => name,
        }
    }
}

/// One side of a matrix, its rows or its columns, as the sorts tell it:
/// whether it is one, or another size. A vector is a matrix of one column
/// (`SYNTAX.md`), and a product of a row and a column is a number, so the
/// parser tells the readings of the dot apart by this and needs no size.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Side {
    /// The page writes the numeral 1, or the side is a vector's column.
    One,
    /// Any other size.
    Other,
    /// A side the lines leave open.
    Open,
}

impl Side {
    /// The side a size written on the page gives: one where it is the
    /// numeral 1, and another where it is anything else, a letter that
    /// may be 1 among them, since there the readings agree.
    pub fn of_size(size: &Node) -> Side {
        match size.notation() == NUMERAL && size.text() == "1" {
            true => Side::One,
            false => Side::Other,
        }
    }

    /// A side as a `sort` field writes it: `1`, or a sort variable, which
    /// `open` reads as a side left open and otherwise does not read.
    fn read(text: &str, open: bool) -> Option<Side> {
        match str::trim(text) {
            "1" => Some(Side::One),
            said if open && is_sort_variable(said) => Some(Side::Open),
            _ => None,
        }
    }
}

/// The sides of a matrix as a `sort` field writes them, `matrix(1, α)`,
/// or `vector`, a matrix of one column; None for another sort.
fn read_matrix(text: &str, open: bool) -> Option<Whole> {
    match text {
        "vector" => return Some(Whole::Matrix(Side::Other, Side::One)),
        "matrix" => return Some(Whole::Matrix(Side::Open, Side::Open)),
        _ => {}
    }
    let inside = text.strip_prefix("matrix(")?.strip_suffix(')')?;
    let (rows, columns) = inside.split_once(',')?;
    Some(Whole::Matrix(
        Side::read(rows, open)?,
        Side::read(columns, open)?,
    ))
}

/// A sort in full, as the reading of the lines settles it.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Whole {
    Number,
    Point,
    Formula,
    /// An element of the group of this name, or of one the lines leave open.
    GroupElement(Option<Symbol>),
    /// An element of the ring 𝔽₂[G] of the group G of this name, or of one
    /// the lines leave open: a sum of elements of G.
    RingElement(Option<Symbol>),
    /// A matrix, by its rows and its columns. A vector is one of one
    /// column, `Matrix(Other, One)`.
    Matrix(Side, Side),
    Set(Arc<Whole>),
    Property(Arc<Whole>),
    Function(Arc<Whole>, Arc<Whole>),
    /// A pair, of the sorts of its first and second parts.
    Pair(Arc<Whole>, Arc<Whole>),
    /// A sort the lines leave open.
    Open,
}

impl Whole {
    /// A sort as a record's `sort` line writes it in full, `set of function
    /// from number to number`; None for one that names a sort variable or a
    /// word it does not know.
    pub fn read(text: &str) -> Option<Whole> {
        let text = str::trim(text);
        if let Some(rest) = text.strip_prefix("set of ") {
            return Some(Whole::Set(Arc::new(Whole::read(rest)?)));
        }
        if let Some(rest) = text.strip_prefix("property of ") {
            return Some(Whole::Property(Arc::new(Whole::read(rest)?)));
        }
        if let Some(rest) = text.strip_prefix("function from ") {
            let (from, to) = rest.split_once(" to ")?;
            return Some(Whole::Function(
                Arc::new(Whole::read(from)?),
                Arc::new(Whole::read(to)?),
            ));
        }
        if let Some(rest) = text.strip_prefix("pair of ") {
            let (first, second) = rest.split_once(" and ")?;
            return Some(Whole::Pair(
                Arc::new(Whole::read(first)?),
                Arc::new(Whole::read(second)?),
            ));
        }
        Some(match text {
            "number" => Whole::Number,
            "point" => Whole::Point,
            "formula" => Whole::Formula,
            "group-element" => Whole::GroupElement(None),
            "ring-element" => Whole::RingElement(None),
            _ => return read_matrix(text, false),
        })
    }

    /// `read`, with each sort variable read as a sort left open: `set of
    /// function from α to α` is a set of functions, whatever they map.
    pub fn read_open(text: &str) -> Option<Whole> {
        let text = str::trim(text);
        if let Some(rest) = text.strip_prefix("set of ") {
            return Some(Whole::Set(Arc::new(Whole::read_open(rest)?)));
        }
        if let Some(rest) = text.strip_prefix("property of ") {
            return Some(Whole::Property(Arc::new(Whole::read_open(rest)?)));
        }
        if let Some(rest) = text.strip_prefix("function from ") {
            let (from, to) = rest.split_once(" to ")?;
            return Some(Whole::Function(
                Arc::new(Whole::read_open(from)?),
                Arc::new(Whole::read_open(to)?),
            ));
        }
        if let Some(rest) = text.strip_prefix("pair of ") {
            let (first, second) = rest.split_once(" and ")?;
            return Some(Whole::Pair(
                Arc::new(Whole::read_open(first)?),
                Arc::new(Whole::read_open(second)?),
            ));
        }
        if is_sort_variable(text) {
            return Some(Whole::Open);
        }
        read_matrix(text, true).or_else(|| Whole::read(text))
    }

    /// The sort as a record's `sort` line writes it, the text `read` reads
    /// back: `set of number`. None where any part is left open, which a
    /// `sort` line writes as a sort variable and not as one sort.
    pub fn written(&self) -> Option<String> {
        Some(match self {
            Whole::Number => "number".into(),
            Whole::Point => "point".into(),
            Whole::Formula => "formula".into(),
            Whole::GroupElement(_) => "group-element".into(),
            Whole::RingElement(_) => "ring-element".into(),
            Whole::Matrix(Side::Other, Side::One) => "vector".into(),
            Whole::Matrix(Side::Open, Side::Open) => "matrix".into(),
            Whole::Matrix(rows, columns) => {
                let side = |s: &Side| match s {
                    Side::One => Some("1"),
                    Side::Other | Side::Open => None,
                };
                format!("matrix({}, {})", side(rows)?, side(columns)?)
            }
            Whole::Set(k) => format!("set of {}", k.written()?),
            Whole::Property(k) => format!("property of {}", k.written()?),
            Whole::Function(a, b) => {
                format!("function from {} to {}", a.written()?, b.written()?)
            }
            Whole::Pair(a, b) => {
                format!("pair of {} and {}", a.written()?, b.written()?)
            }
            Whole::Open => return None,
        })
    }

    /// The sort as a reader would say it: `a set of numbers`.
    pub fn describe(&self) -> String {
        match self {
            Whole::Number => "a number".into(),
            Whole::Point => "a point".into(),
            Whole::Formula => "a statement".into(),
            Whole::GroupElement(_) => "a group element".into(),
            Whole::RingElement(_) => "a ring element".into(),
            Whole::Matrix(Side::Other, Side::One) => "a vector".into(),
            Whole::Matrix(..) => "a matrix".into(),
            Whole::Set(k) => format!("a set of {}", plural(&k.describe())),
            Whole::Property(k) => format!("a property of {}", plural(&k.describe())),
            Whole::Function(a, b) => format!(
                "a function from {} to {}",
                plural(&a.describe()),
                plural(&b.describe())
            ),
            Whole::Pair(a, b) => {
                format!("a pair of {} and {}", a.describe(), b.describe())
            }
            Whole::Open => "a thing of a sort not yet settled".into(),
        }
    }

    /// The sort a category says, with what it leaves open left open: `set`
    /// is a set of things of an open sort. None for a name that is no
    /// category of a term.
    pub fn of_category(category: &str) -> Option<Whole> {
        let open = || Arc::new(Whole::Open);
        Some(match category {
            "number" => Whole::Number,
            "point" => Whole::Point,
            "group-element" => Whole::GroupElement(None),
            "ring-element" => Whole::RingElement(None),
            "matrix" => Whole::Matrix(Side::Open, Side::Open),
            "set" => Whole::Set(open()),
            "group-set" => Whole::Set(Arc::new(Whole::GroupElement(None))),
            "set-of-sets" => Whole::Set(Arc::new(Whole::Set(open()))),
            "property" => Whole::Property(open()),
            "function" => Whole::Function(open(), open()),
            "pair" => Whole::Pair(open(), open()),
            _ => return None,
        })
    }

    /// The coarse class the parser tells readings apart by, or None for a
    /// sort that has none: a statement, or one left open.
    pub fn category(&self) -> Option<&'static str> {
        Some(match self {
            Whole::Number => "number",
            Whole::Point => "point",
            Whole::GroupElement(_) => "group-element",
            Whole::RingElement(_) => "ring-element",
            Whole::Matrix(..) => "matrix",
            Whole::Set(inner) => match &**inner {
                Whole::GroupElement(_) => "group-set",
                Whole::Set(_) => "set-of-sets",
                _ => "set",
            },
            Whole::Property(_) => "property",
            Whole::Function(..) => "function",
            Whole::Pair(..) => "pair",
            Whole::Formula | Whole::Open => return None,
        })
    }

    /// The sort with each group it names called by its name in `groups`.
    fn with_groups(&self, groups: &FxIndexMap<Symbol, Symbol>) -> Whole {
        let inside = |of: &Whole| Arc::new(of.with_groups(groups));
        match self {
            Whole::GroupElement(Some(group)) => {
                Whole::GroupElement(Some(*groups.get(group).unwrap_or(group)))
            }
            Whole::RingElement(Some(group)) => {
                Whole::RingElement(Some(*groups.get(group).unwrap_or(group)))
            }
            Whole::Set(of) => Whole::Set(inside(of)),
            Whole::Property(of) => Whole::Property(inside(of)),
            Whole::Function(from, to) => Whole::Function(inside(from), inside(to)),
            Whole::Pair(first, second) => Whole::Pair(inside(first), inside(second)),
            Whole::Number
            | Whole::Point
            | Whole::Formula
            | Whole::GroupElement(None)
            | Whole::RingElement(None)
            | Whole::Matrix(..)
            | Whole::Open => self.clone(),
        }
    }

    /// Whether any part of the sort is left open.
    pub fn has_open(&self) -> bool {
        match self {
            Whole::Open => true,
            Whole::Set(inner) | Whole::Property(inner) => inner.has_open(),
            Whole::Function(a, b) | Whole::Pair(a, b) => a.has_open() || b.has_open(),
            Whole::Matrix(rows, columns) => {
                *rows == Side::Open || *columns == Side::Open
            }
            Whole::Number
            | Whole::Point
            | Whole::Formula
            | Whole::GroupElement(_)
            | Whole::RingElement(_) => false,
        }
    }

    /// Whether the sort is a vector's, a matrix of one column whose rows
    /// are not one.
    pub fn is_vector(&self) -> bool {
        *self == Whole::Matrix(Side::Other, Side::One)
    }
}

/// `a number` as `numbers`, `a set of X` as `sets of X`: the phrase for many
/// of what `one` names one of.
pub fn plural(one: &str) -> String {
    for (a, many) in [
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
        ("a thing of", "things of"),
        ("a name", "names"),
        ("a term", "terms"),
    ] {
        if let Some(rest) = one.strip_prefix(a) {
            return format!("{many}{rest}");
        }
    }
    format!("things that are {one}")
}

/// A category as a reader would say it: what a hole wants.
pub fn describe_category(category: &str) -> String {
    match category {
        "number" => "a number",
        "point" => "a point",
        "formula" => "a statement",
        "group-element" => "a group element",
        "ring-element" => "a ring element",
        "matrix" => "a matrix",
        "set" => "a set",
        "group-set" => "a set of group elements",
        "set-of-sets" => "a set of sets",
        "function" => "a function",
        "pair" => "a pair",
        "property" => "a property",
        "variable" => "a name",
        _ => "a term",
    }
    .to_string()
}

impl Sort {
    /// The sort as a reader would say it, in full where the reading of the
    /// lines settled it and by its category otherwise.
    pub fn describe(&self) -> String {
        match (&self.whole, self.name()) {
            (Some(whole), _) => whole.describe(),
            (None, None) | (None, Some("unknown")) => "of no sort yet".into(),
            (None, Some(category)) => describe_category(category),
        }
    }

    pub fn none() -> Sort {
        Sort::default()
    }

    /// A sort known only by its category, as a notation says what it yields.
    pub fn of(name: &str) -> Sort {
        Sort {
            category: Some(Category::of(name)),
            whole: None,
        }
    }

    /// A sort in full, or None where it has no category.
    pub fn whole(whole: Whole) -> Option<Sort> {
        Sort::of_whole(Arc::new(whole))
    }

    /// `whole`, for a sort in full already shared, as sort inference shares
    /// the ones it settles again and again.
    pub fn of_whole(whole: Arc<Whole>) -> Option<Sort> {
        let category = whole.category()?;
        Some(Sort {
            category: Some(Category::of(category)),
            whole: Some(whole),
        })
    }

    pub fn unknown() -> Sort {
        Sort::of("unknown")
    }

    /// The sort in full, where the reading settled it.
    pub fn full(&self) -> Option<&Whole> {
        self.whole.as_deref()
    }

    /// The sort's category, or None for no sort.
    pub fn name(&self) -> Option<&str> {
        self.category.as_ref().map(Category::name)
    }

    /// The sort of what a set of this sort holds, where it says: a set of
    /// numbers holds numbers, a group's set its elements, and a set of sets
    /// sets.
    pub fn held(&self) -> Option<Sort> {
        if let Some(whole) = &self.whole {
            return match &**whole {
                Whole::Set(inner) => inner.category().map(|category| Sort {
                    category: Some(Category::of(category)),
                    whole: Some(inner.clone()),
                }),
                _ => None,
            };
        }
        match self.name() {
            Some("group-set") => Some(Sort::of("group-element")),
            Some("set-of-sets") => Some(Sort::of("set")),
            _ => None,
        }
    }

    pub fn is(&self, name: &str) -> bool {
        self.name() == Some(name)
    }

    /// Whether the sort is settled as a vector's, a matrix of one column.
    pub fn is_vector(&self) -> bool {
        self.full().is_some_and(Whole::is_vector)
    }

    /// Whether this is no sort, `unknown`, or `any`: the three a value of no
    /// known sort is written as.
    pub fn is_unsorted(&self) -> bool {
        matches!(self.name(), None | Some("unknown") | Some("any"))
    }

    /// Whether this is no sort or `unknown`.
    pub fn is_unknown(&self) -> bool {
        matches!(self.name(), None | Some("unknown"))
    }
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name().unwrap_or("None"))
    }
}

/// The characters of a sentence a node was read from, as offsets from the
/// sentence's start.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    /// The first character.
    pub from: usize,
    /// The character after the last, the end being exclusive.
    pub to: usize,
}

/// A `Span` as a node keeps it: offsets within one sentence, which fit in
/// 32 bits, or `NOWHERE` for a node not read from a sentence, so that a
/// node is 8 bytes larger than the pointer it holds.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Place {
    from: u32,
    to: u32,
}

impl Place {
    /// Where a node built other than by reading stands.
    const NOWHERE: Place = Place {
        from: u32::MAX,
        to: u32::MAX,
    };

    fn of(from: usize, to: usize) -> Place {
        Place {
            from: Place::offset(from),
            to: Place::offset(to),
        }
    }

    /// An offset as a place keeps it; `u32::MAX` is kept for `NOWHERE`.
    fn offset(at: usize) -> u32 {
        u32::try_from(at)
            .ok()
            .filter(|&at| at != u32::MAX)
            .expect("a sentence is shorter than 2³² - 1 characters")
    }

    fn span(self) -> Option<Span> {
        (self != Place::NOWHERE).then_some(Span {
            from: self.from as usize,
            to: self.to as usize,
        })
    }
}

pub struct NodeData {
    pub sort: Sort,
    pub children: Vec<Node>,
    /// A letter's name, a numeral's digits, or a notation node's literal.
    pub text: Symbol,
    /// The notation and the literal as ids (`Node::notation`,
    /// `Node::spelling`).
    notation_id: NotationId,
    literal_id: LiteralId,
    /// For a node standing in for a term the elaborator already holds, the
    /// term in reverse Polish.
    pub rpn: Option<Rpn>,
    shape: OnceLock<Box<str>>,
    /// A hash of the shape, worked out from the parts and not the text
    /// (`spelt_alike`).
    shape_hash: OnceLock<u64>,
    /// The node's standard form and spelling, made the first time either
    /// is asked for (`Standards`).
    standards: OnceLock<Box<Standards>>,
    /// Whether the text wrote this node inside brackets, which closes it:
    /// what follows extends the group whatever its level.
    grouped: bool,
    /// The letter the text wrote in the holes a pattern leaves out of the
    /// node, `t` of `lim(t → c) u(t) = K` (`Notation::places`): no part of
    /// the tree, which reads alike whatever letter it is, and kept so that
    /// the node prints with the letter the page wrote.
    left_out: Option<Symbol>,
}

/// A node's standard form or spelling as one context works it out
/// (`matching::standardized`), the context named by its `Context::id`; None
/// where the node is its own. A node standard in itself holds None rather
/// than itself, which would keep it alive forever.
pub struct CachedStandard {
    pub context: u64,
    pub made: Option<Arc<Standardized>>,
}

/// What a node keeps of its standard forms, apart from the node: about
/// one node in forty is ever asked for one (`matching::standardized`), and
/// kept in the node the two would make every node 40 bytes larger.
#[derive(Default)]
struct Standards {
    /// The node in its standard form, every identity element dropped
    /// (`matching::standardized`), worked out the first time a context asks.
    standard: OnceLock<CachedStandard>,
    /// The node in its standard spelling alone, identity elements kept
    /// (`matching::spelt_standardized`).
    spelt: OnceLock<CachedStandard>,
}

/// A parsed formula: a notation, the sort of what it builds, its children,
/// and the literal that stands in it.
///
/// A letter or a numeral is a value: every occurrence of one letter of one
/// sort is one leaf (`Leaf`). An interior node is an occurrence, and its
/// identity is meaningful: which occurrence of a property may decide what
/// it stands for is a set of occurrences, not of shapes
/// (`matching::binding_sites`).
#[derive(Clone)]
pub struct Node {
    body: Body,
    /// The characters of the sentence the parser read this occurrence
    /// from, for a tool that restates a part of what was written;
    /// `Place::NOWHERE` for a node built any other way.
    at: Place,
}

/// What a node is, apart from where it was read from.
#[derive(Clone)]
enum Body {
    Leaf(Arc<Leaf>),
    Inner(Arc<NodeData>),
}

/// A letter or a numeral, shared by every occurrence of it (`Node::leaf`). Everything it holds besides `key` is worked out from the
/// key, and nothing holds it mutably, so the occurrences sharing it cannot
/// see one another.
struct Leaf {
    key: LeafKey,
    /// `Node::shape`, worked out when the leaf is made.
    shape: Box<str>,
    /// `Node::shape_hash`, worked out when the leaf is made.
    shape_hash: u64,
    /// The leaf's standard forms, as a context works them out; a function
    /// of the leaf and the context's records, which `Context::id` digests.
    standards: OnceLock<Box<Standards>>,
}

/// What makes two leaves one: a letter of one sort, or a numeral.
#[derive(Clone, PartialEq, Eq, Hash)]
struct LeafKey {
    kind: LeafKind,
    /// The letter, or the numeral's digits.
    text: Symbol,
    sort: Sort,
}

/// Whether a leaf is a letter or a numeral.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum LeafKind {
    Name,
    Numeral,
}

impl LeafKind {
    fn notation(self) -> NotationId {
        match self {
            LeafKind::Name => NAME,
            LeafKind::Numeral => NUMERAL,
        }
    }
}

thread_local! {
    static NEAR_LEAVES: Near<LeafKey, Arc<Leaf>> = Near::default();
}

/// Every leaf made, on any thread, so that one letter is one leaf
/// everywhere (`Node::leaf`).
static LEAVES: Interner<LeafKey, Arc<Leaf>> = Interner::new(&NEAR_LEAVES);

impl fmt::Debug for Node {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.shape())
    }
}

/// A node's identity, for sets of occurrences.
pub type NodeId = usize;

/// A node as a key by its shape: two keys are equal where their nodes have
/// one shape (`Node::spelt_alike`), for a set of formulas told apart as
/// `shape` tells them.
#[derive(Clone, Debug)]
pub struct ByShape(pub Node);

impl PartialEq for ByShape {
    fn eq(&self, other: &ByShape) -> bool {
        self.0.spelt_alike(&other.0)
    }
}

impl Eq for ByShape {}

impl Hash for ByShape {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.shape_hash());
    }
}

impl Node {
    /// A node of `data`, read from nowhere.
    fn inner(data: NodeData) -> Node {
        Node {
            body: Body::Inner(Arc::new(data)),
            at: Place::NOWHERE,
        }
    }

    /// The leaf `key` names, from the table of leaves, made the first time
    /// it is asked for; read from nowhere.
    fn leaf(key: LeafKey) -> Node {
        Node {
            body: Body::Leaf(LEAVES.get(&key, new_leaf)),
            at: Place::NOWHERE,
        }
    }

    /// A node of `spelling` over `children`, holding `text`: a leaf where
    /// it is a letter or a numeral, written with no literal and joining
    /// nothing, and an interior node otherwise. Every node but a `literal`
    /// is made here, so that one letter is never two leaves.
    fn made(spelling: Spelling, sort: Sort, children: Vec<Node>, text: Symbol) -> Node {
        let kind = if spelling.notation == NAME {
            Some(LeafKind::Name)
        } else if spelling.notation == NUMERAL {
            Some(LeafKind::Numeral)
        } else {
            None
        };
        if let Some(kind) =
            kind.filter(|_| children.is_empty() && spelling.literal == NO_LITERAL)
        {
            return Node::leaf(LeafKey { kind, text, sort });
        }
        Node::inner(NodeData {
            sort,
            children,
            text,
            notation_id: spelling.notation,
            literal_id: spelling.literal,
            rpn: None,
            shape: OnceLock::new(),
            shape_hash: OnceLock::new(),
            standards: OnceLock::new(),
            grouped: false,
            left_out: None,
        })
    }

    /// A node of a notation, written with one of its literals.
    pub fn of(spelling: Spelling, sort: Sort, children: Vec<Node>) -> Node {
        Node::made(spelling, sort, children, spelling.text())
    }

    /// A letter.
    pub fn name(sort: Sort, letter: &str) -> Node {
        Node::made(
            Spelling::new(NAME, NO_LITERAL),
            sort,
            Vec::new(),
            Symbol::of(letter),
        )
    }

    /// A numeral, its digits as written.
    pub fn numeral(digits: &str) -> Node {
        Node::made(
            Spelling::new(NUMERAL, NO_LITERAL),
            Sort::of("number"),
            Vec::new(),
            Symbol::of(digits),
        )
    }

    /// What a property stands for: `body` with the letter `hole` marked as
    /// its hole. No text is parsed as one; it exists only inside a binding.
    pub fn property(hole: &str, body: Node) -> Node {
        Node::made(
            Spelling::new(PROPERTY_OF, NO_LITERAL),
            Sort::of("property"),
            vec![body],
            Symbol::of(hole),
        )
    }

    /// This node with other children: its notation, literal, text and sort
    /// kept, and nothing of where it was read or what term it stood for.
    pub fn with_children(&self, children: Vec<Node>) -> Node {
        Node::made(self.spelling(), self.sort().clone(), children, self.text())
    }

    /// The tree with every element of a group in `groups`, and every set or
    /// function of them, one of the group it is mapped to: what putting that
    /// group for the first makes of the terms around it.
    pub fn with_groups(&self, groups: &FxIndexMap<Symbol, Symbol>) -> Node {
        if groups.is_empty() {
            return self.clone();
        }
        // A quantifier over groups binds its letter anew.
        if let (THERE_IS_GROUP | FOR_ALL_GROUPS, [bound, ..]) =
            (self.notation(), self.children())
        {
            if groups.contains_key(&bound.text()) {
                let mut outer = groups.clone();
                outer.swap_remove(&bound.text());
                return self.with_groups(&outer);
            }
        }
        let whole = self.sort().full().map(|w| w.with_groups(groups));
        let same_sort = whole.as_ref() == self.sort().full();
        let children: Vec<Node> = self
            .children()
            .iter()
            .map(|c| c.with_groups(groups))
            .collect();
        if same_sort && children.iter().zip(self.children()).all(|(a, b)| a.same(b)) {
            return self.clone();
        }
        let sort = whole
            .and_then(|w| Sort::of_whole(Arc::new(w)))
            .unwrap_or_else(|| self.sort().clone());
        match self.rpn() {
            Some(rpn) => Node::literal_of(sort, rpn),
            None => Node::made(self.spelling(), sort, children, self.text()),
        }
    }

    /// The node's notation.
    pub fn notation(&self) -> NotationId {
        match &self.body {
            Body::Leaf(leaf) => leaf.key.kind.notation(),
            Body::Inner(data) => data.notation_id,
        }
    }

    /// The name of the node's notation, as its record declares it: for a
    /// message, and for the node's shape.
    pub fn notation_name(&self) -> Arc<str> {
        self.notation().name()
    }

    /// The node's notation and the literal it is written with.
    pub fn spelling(&self) -> Spelling {
        match &self.body {
            Body::Leaf(leaf) => Spelling::new(leaf.key.kind.notation(), NO_LITERAL),
            Body::Inner(data) => Spelling::new(data.notation_id, data.literal_id),
        }
    }

    /// Whether the text wrote this node inside brackets; never of a leaf,
    /// which brackets do not close, since nothing extends it.
    pub fn grouped(&self) -> bool {
        match &self.body {
            Body::Leaf(_) => false,
            Body::Inner(data) => data.grouped,
        }
    }

    /// This node, said to be written inside brackets (`remade`); a leaf is
    /// given back as it is (`grouped`).
    pub fn in_brackets(self) -> Node {
        self.remade(true)
    }

    /// The letter the text wrote in the holes the node's pattern leaves
    /// out of it (`NodeData::left_out`); None for a leaf, and for a node no
    /// text wrote so.
    pub fn left_out(&self) -> Option<Symbol> {
        match &self.body {
            Body::Leaf(_) => None,
            Body::Inner(data) => data.left_out,
        }
    }

    /// This node, said to be written with `letter` in the holes its pattern
    /// leaves out of it (`left_out`), its own occurrence (`remade`); a leaf
    /// is given back as it is.
    pub fn with_left_out(self, letter: Symbol) -> Node {
        let grouped = self.grouped();
        let mut node = self.remade(grouped);
        if let Body::Inner(arc) = &mut node.body {
            if let Some(data) = Arc::get_mut(arc) {
                data.left_out = Some(letter);
            }
        }
        node
    }

    /// Where in the sentence the parser read this node from, as character
    /// offsets, end exclusive.
    pub fn span(&self) -> Option<Span> {
        self.at.span()
    }

    /// This node, said to be read from `from..to`. A span runs forwards,
    /// which `written` relies on, so one that does not is the parser's
    /// fault and stops it where it is made.
    ///
    /// An interior node is made its own occurrence first (`remade`): one
    /// held elsewhere too is copied, so that the two places it stands are
    /// two nodes, as `matching::binding_sites` counts them. A leaf is one
    /// value wherever it stands, and only the handle takes the place.
    pub fn spanned(self, from: usize, to: usize) -> Node {
        assert!(
            from <= to,
            "a span runs forwards, and {} was given {from}..{to}",
            self.notation_name()
        );
        let grouped = self.grouped();
        let mut node = self.remade(grouped);
        node.at = Place::of(from, to);
        node
    }

    /// This node with another bracketing, everything else kept, and what
    /// it has worked out about itself forgotten; a leaf as it is
    /// (`grouped`).
    ///
    /// A node held anywhere else does not change: this is a new node. One
    /// held nowhere else, as the parser's are when it gives each the place
    /// it read it from, is changed where it is, since nothing can see the
    /// difference, and the parser does this for every node it reads.
    fn remade(mut self, grouped: bool) -> Node {
        let Body::Inner(arc) = &mut self.body else {
            return self;
        };
        if let Some(data) = Arc::get_mut(arc) {
            data.grouped = grouped;
            data.shape = OnceLock::new();
            data.shape_hash = OnceLock::new();
            data.standards = OnceLock::new();
            return self;
        }
        let data = &**arc;
        Node {
            body: Body::Inner(Arc::new(NodeData {
                sort: data.sort.clone(),
                children: data.children.clone(),
                text: data.text,
                notation_id: data.notation_id,
                literal_id: data.literal_id,
                rpn: data.rpn.clone(),
                shape: OnceLock::new(),
                shape_hash: OnceLock::new(),
                standards: OnceLock::new(),
                grouped,
                left_out: data.left_out,
            })),
            at: self.at,
        }
    }

    /// The text the parser read this node from, cut from the sentence it
    /// read; None for a node it did not read.
    pub fn written(&self, sentence: &str) -> Option<String> {
        let Span { from, to } = self.span()?;
        Some(sentence.chars().skip(from).take(to - from).collect())
    }

    /// The same tree read from no sentence: for a node standing where the
    /// text wrote nothing, as the declared set does in "for all ε > 0", so
    /// that nothing cuts text for it from a sentence it was not read from.
    pub fn unwritten(&self) -> Node {
        let data = match &self.body {
            Body::Leaf(_) => {
                return Node {
                    body: self.body.clone(),
                    at: Place::NOWHERE,
                }
            }
            Body::Inner(data) => data,
        };
        Node::inner(NodeData {
            sort: data.sort.clone(),
            children: data.children.iter().map(Node::unwritten).collect(),
            text: data.text,
            notation_id: data.notation_id,
            literal_id: data.literal_id,
            rpn: data.rpn.clone(),
            shape: OnceLock::new(),
            shape_hash: OnceLock::new(),
            standards: OnceLock::new(),
            grouped: data.grouped,
            left_out: data.left_out,
        })
    }

    /// A term already in kernel form, standing in a tree: notation
    /// `literal`, no sort, no children and no text.
    pub fn literal(rpn: &Rpn) -> Node {
        Node::literal_of(Sort::none(), rpn)
    }

    /// `literal` of a term whose sort is known, as a letter's is: which group
    /// an element is of is read off its sort (`Whole::GroupElement`).
    pub fn literal_of(sort: Sort, rpn: &Rpn) -> Node {
        Node::inner(NodeData {
            sort,
            children: Vec::new(),
            text: Symbol::default(),
            notation_id: LITERAL,
            literal_id: NO_LITERAL,
            rpn: Some(rpn.clone()),
            shape: OnceLock::new(),
            shape_hash: OnceLock::new(),
            standards: OnceLock::new(),
            grouped: false,
            left_out: None,
        })
    }

    /// What the node's notation joins, in the order its pattern writes
    /// them; none for a letter or a numeral.
    pub fn children(&self) -> &[Node] {
        match &self.body {
            Body::Leaf(_) => &[],
            Body::Inner(data) => &data.children,
        }
    }

    /// A letter's name, a numeral's digits, or a notation node's literal.
    pub fn text(&self) -> Symbol {
        match &self.body {
            Body::Leaf(leaf) => leaf.key.text,
            Body::Inner(data) => data.text,
        }
    }

    /// The sort of what the node stands for.
    pub fn sort(&self) -> &Sort {
        match &self.body {
            Body::Leaf(leaf) => &leaf.key.sort,
            Body::Inner(data) => &data.sort,
        }
    }

    /// For a node standing in for a term the elaborator already holds, the
    /// term in reverse Polish.
    pub fn rpn(&self) -> Option<&Rpn> {
        match &self.body {
            Body::Leaf(_) => None,
            Body::Inner(data) => data.rpn.as_ref(),
        }
    }

    /// Which node this is, apart from where it was read from: two handles
    /// to one node have one id. Every occurrence of one leaf has its id;
    /// an interior node's is its occurrence's.
    pub fn id(&self) -> NodeId {
        match &self.body {
            Body::Leaf(leaf) => Arc::as_ptr(leaf) as usize,
            Body::Inner(data) => Arc::as_ptr(data) as usize,
        }
    }

    /// Whether the two are one node (`id`).
    pub fn same(&self, other: &Node) -> bool {
        self.id() == other.id()
    }

    pub fn is_name(&self) -> bool {
        self.notation() == NAME
    }

    /// The leftmost leaf of the tree: the name a `let` line introduces, and
    /// the letter a definition is about.
    pub fn leftmost(&self) -> &Node {
        let mut node = self;
        while let Some(first) = node.children().first() {
            node = first;
        }
        node
    }

    /// Where the node's standard form is kept (`CachedStandard`).
    pub fn standard_cache(&self) -> &OnceLock<CachedStandard> {
        &self.standards().standard
    }

    /// Where the node's standard spelling alone is kept (`CachedStandard`).
    pub fn spelt_cache(&self) -> &OnceLock<CachedStandard> {
        &self.standards().spelt
    }

    /// The node's standard forms, made empty the first time one is asked
    /// for: whoever asks fills it.
    fn standards(&self) -> &Standards {
        let standards = match &self.body {
            Body::Leaf(leaf) => &leaf.standards,
            Body::Inner(data) => &data.standards,
        };
        standards.get_or_init(Box::default)
    }

    /// A parenthesis-free rendering, which is what two instances are
    /// compared by. Layout plays no part once the tree is built.
    ///
    /// The literal is part of it wherever there is one, because a record may
    /// declare several patterns and they are different formulas: `a < b` and
    /// `a ≥ b` are both `order`, and only the sign tells them apart.
    pub fn shape(&self) -> &str {
        match &self.body {
            Body::Leaf(leaf) => &leaf.shape,
            Body::Inner(data) => data
                .shape
                .get_or_init(|| shape_of(data.notation_id, data.text, &data.children)),
        }
    }

    /// Whether the two are spelt alike: the same notation, text and
    /// children's shapes, as `shape` writes them, compared part by part and
    /// with no text built. The hashes settle most pairs that differ.
    ///
    /// This asks how two trees are written, not whether they say one thing:
    /// `b = a` is not spelt as `a = b`, nor `x > 0` as `0 < x`. Where the
    /// question is whether two formulas are one claim, they are compared as
    /// formulas (`Known::alike`, `matching::alike`), and a corpus rewritten
    /// in other spellings must still check (`tests/invariance.rs`).
    pub fn spelt_alike(&self, other: &Node) -> bool {
        self.same(other)
            || (self.shape_hash() == other.shape_hash()
                && self.notation() == other.notation()
                && self.text() == other.text()
                && self.children().len() == other.children().len()
                && self
                    .children()
                    .iter()
                    .zip(other.children())
                    .all(|(a, b)| a.spelt_alike(b)))
    }

    /// A hash of the shape, the same for two nodes `spelt_alike` holds of,
    /// worked out once.
    pub fn shape_hash(&self) -> u64 {
        match &self.body {
            Body::Leaf(leaf) => leaf.shape_hash,
            Body::Inner(data) => *data.shape_hash.get_or_init(|| {
                shape_hash_of(data.notation_id, data.text, &data.children)
            }),
        }
    }

    /// The node as a key that two nodes of one shape share (`spelt_alike`).
    pub fn by_shape(&self) -> ByShape {
        ByShape(self.clone())
    }

    /// The names the formula uses.
    pub fn names(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        self.gather_names(&mut out);
        out
    }

    fn gather_names(&self, out: &mut BTreeSet<String>) {
        if self.children().is_empty() {
            if self.is_name() {
                out.insert(self.text().to_string());
            }
            return;
        }
        for c in self.children() {
            c.gather_names(out);
        }
    }

    /// The node and every node under it, in the order a walk meets them.
    pub fn walk(&self) -> Vec<Node> {
        let mut out = Vec::new();
        let mut stack = vec![self.clone()];
        while let Some(n) = stack.pop() {
            for c in n.children().iter().rev() {
                stack.push(c.clone());
            }
            out.push(n);
        }
        out
    }
}

/// Every node of every tree, in order.
pub fn walk(nodes: &[Node]) -> Vec<Node> {
    nodes.iter().flat_map(|n| n.walk()).collect()
}

/// The leaf `key` names, made for the table of leaves, and its key.
fn new_leaf(key: &LeafKey) -> (LeafKey, Arc<Leaf>) {
    let notation = key.kind.notation();
    let leaf = Arc::new(Leaf {
        shape: shape_of(notation, key.text, &[]),
        shape_hash: shape_hash_of(notation, key.text, &[]),
        key: key.clone(),
        standards: OnceLock::new(),
    });
    (key.clone(), leaf)
}

/// `Node::shape` of a node of `notation` holding `text` over `children`.
fn shape_of(notation: NotationId, text: Symbol, children: &[Node]) -> Box<str> {
    let name = notation.name();
    let head = if text.is_empty() {
        name.to_string()
    } else {
        format!("{name}:{text}")
    };
    if children.is_empty() {
        return head.into_boxed_str();
    }
    let inner: Vec<&str> = children.iter().map(Node::shape).collect();
    format!("{head}({})", inner.join(", ")).into_boxed_str()
}

/// `Node::shape_hash` of a node of `notation` holding `text` over
/// `children`.
fn shape_hash_of(notation: NotationId, text: Symbol, children: &[Node]) -> u64 {
    let mut state = FxHasher::default();
    notation.hash(&mut state);
    text.hash(&mut state);
    children.len().hash(&mut state);
    for c in children {
        c.shape_hash().hash(&mut state);
    }
    state.finish()
}

#[cfg(test)]
mod tests {
    use std::thread;

    use super::*;

    #[test]
    fn one_letter_read_twice_is_one_leaf_in_two_places() {
        let first = Node::name(Sort::of("number"), "k").spanned(0, 1);
        let second = Node::name(Sort::of("number"), "k").spanned(4, 5);
        assert!(first.same(&second));
        assert_eq!(first.span(), Some(Span { from: 0, to: 1 }));
        assert_eq!(second.span(), Some(Span { from: 4, to: 5 }));
    }

    #[test]
    fn one_letter_made_on_two_threads_is_one_leaf() {
        let here = Node::name(Sort::of("number"), "m");
        let there = thread::spawn(|| Node::name(Sort::of("number"), "m"))
            .join()
            .expect("the other thread made its leaf");
        assert!(here.same(&there));
    }

    #[test]
    fn letters_of_two_sorts_are_two_leaves() {
        let number = Node::name(Sort::of("number"), "k");
        let set = Node::name(Sort::of("set"), "k");
        assert!(!number.same(&set));
    }

    #[test]
    fn a_bracketed_leaf_is_the_leaf() {
        let k = Node::numeral("2");
        let bracketed = k.clone().in_brackets();
        assert!(bracketed.same(&k));
        assert!(!bracketed.grouped());
    }

    #[test]
    fn a_leaf_rebuilt_with_no_children_is_the_leaf() {
        let k = Node::name(Sort::of("number"), "k");
        assert!(k.with_children(Vec::new()).same(&k));
    }

    #[test]
    fn a_leaf_is_shaped_as_an_interior_node_would_be() {
        let k = Node::name(Sort::of("number"), "k");
        assert_eq!(k.shape(), shape_of(NAME, Symbol::of("k"), &[]).as_ref());
        assert_eq!(k.shape_hash(), shape_hash_of(NAME, Symbol::of("k"), &[]));
    }

    #[test]
    fn an_interior_node_spanned_twice_is_two_occurrences() {
        let k = Node::name(Sort::of("number"), "k");
        let sum = Node::of(
            Spelling::new(PROPERTY_OF, NO_LITERAL),
            Sort::none(),
            vec![k],
        );
        let first = sum.clone().spanned(0, 3);
        let second = sum.spanned(4, 7);
        assert!(!first.same(&second));
    }

    #[test]
    fn a_node_is_a_pointer_and_a_place() {
        assert_eq!(size_of::<Node>(), 24);
    }
}
