//! A parsed formula.

use std::collections::BTreeSet;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, OnceLock};

use rustc_hash::FxHasher;

use super::notation_id::{LiteralId, NotationId, Spelling, NO_LITERAL};
use super::symbol::Symbol;
use crate::matching::Standardized;
use crate::notations::{LITERAL, NAME, NUMERAL, PROPERTY_OF};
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

/// A sort in full, as the reading of the lines settles it.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Whole {
    Number,
    Point,
    Formula,
    GroupElement,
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
            "group-element" => Whole::GroupElement,
            _ => return None,
        })
    }

    /// The sort as a record's `sort` line writes it, the text `read` reads
    /// back: `set of number`. None where any part is left open, which a
    /// `sort` line writes as a sort variable and not as one sort.
    pub fn written(&self) -> Option<String> {
        Some(match self {
            Whole::Number => "number".into(),
            Whole::Point => "point".into(),
            Whole::Formula => "formula".into(),
            Whole::GroupElement => "group-element".into(),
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
            Whole::GroupElement => "a group element".into(),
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
            "group-element" => Whole::GroupElement,
            "set" => Whole::Set(open()),
            "group-set" => Whole::Set(Arc::new(Whole::GroupElement)),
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
            Whole::GroupElement => "group-element",
            Whole::Set(inner) => match &**inner {
                Whole::GroupElement => "group-set",
                Whole::Set(_) => "set-of-sets",
                _ => "set",
            },
            Whole::Property(_) => "property",
            Whole::Function(..) => "function",
            Whole::Pair(..) => "pair",
            Whole::Formula | Whole::Open => return None,
        })
    }
}

/// `a number` as `numbers`, `a set of X` as `sets of X`: the phrase for many
/// of what `one` names one of.
pub fn plural(one: &str) -> String {
    for (a, many) in [
        ("a number", "numbers"),
        ("a point", "points"),
        ("a group element", "group elements"),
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
/// Nodes are shared, and a node's identity is meaningful: which occurrence
/// of a property may decide what it stands for is a set of occurrences, not
/// of shapes (`matching::binding_sites`).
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
    Inner(Arc<NodeData>),
}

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

    /// What the node holds.
    fn data(&self) -> &NodeData {
        match &self.body {
            Body::Inner(data) => data,
        }
    }

    fn made(spelling: Spelling, sort: Sort, children: Vec<Node>, text: Symbol) -> Node {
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
        Node::inner(NodeData {
            sort: self.sort().clone(),
            children,
            text: self.text(),
            notation_id: self.data().notation_id,
            literal_id: self.data().literal_id,
            rpn: None,
            shape: OnceLock::new(),
            shape_hash: OnceLock::new(),
            standards: OnceLock::new(),
            grouped: false,
        })
    }

    /// The node's notation.
    pub fn notation(&self) -> NotationId {
        self.data().notation_id
    }

    /// The name of the node's notation, as its record declares it: for a
    /// message, and for the node's shape.
    pub fn notation_name(&self) -> Arc<str> {
        self.data().notation_id.name()
    }

    /// The node's notation and the literal it is written with.
    pub fn spelling(&self) -> Spelling {
        Spelling::new(self.data().notation_id, self.data().literal_id)
    }

    /// Whether the text wrote this node inside brackets.
    pub fn grouped(&self) -> bool {
        self.data().grouped
    }

    /// This node, said to be written inside brackets (`remade`).
    pub fn in_brackets(self) -> Node {
        self.remade(true)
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
    /// The node is made its own occurrence first (`remade`): one held
    /// elsewhere too is copied, so that the two places it stands are two
    /// nodes, as `matching::binding_sites` counts them.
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
    /// it has worked out about itself forgotten.
    ///
    /// A node held anywhere else does not change: this is a new node. One
    /// held nowhere else, as the parser's are when it gives each the place
    /// it read it from, is changed where it is, since nothing can see the
    /// difference, and the parser does this for every node it reads.
    fn remade(mut self, grouped: bool) -> Node {
        let Body::Inner(arc) = &mut self.body;
        if let Some(data) = Arc::get_mut(arc) {
            data.grouped = grouped;
            data.shape = OnceLock::new();
            data.shape_hash = OnceLock::new();
            data.standards = OnceLock::new();
            return self;
        }
        let data = self.data();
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
        let data = self.data();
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
        })
    }

    /// A term already in kernel form, standing in a tree: notation
    /// `literal`, no sort, no children and no text.
    pub fn literal(rpn: &Rpn) -> Node {
        Node::inner(NodeData {
            sort: Sort::none(),
            children: Vec::new(),
            text: Symbol::default(),
            notation_id: LITERAL,
            literal_id: NO_LITERAL,
            rpn: Some(rpn.clone()),
            shape: OnceLock::new(),
            shape_hash: OnceLock::new(),
            standards: OnceLock::new(),
            grouped: false,
        })
    }

    /// What the node's notation joins, in the order its pattern writes
    /// them; none for a letter or a numeral.
    pub fn children(&self) -> &[Node] {
        &self.data().children
    }

    /// A letter's name, a numeral's digits, or a notation node's literal.
    pub fn text(&self) -> Symbol {
        self.data().text
    }

    /// The sort of what the node stands for.
    pub fn sort(&self) -> &Sort {
        &self.data().sort
    }

    /// For a node standing in for a term the elaborator already holds, the
    /// term in reverse Polish.
    pub fn rpn(&self) -> Option<&Rpn> {
        self.data().rpn.as_ref()
    }

    /// Which node this is, apart from where it was read from: two handles
    /// to one node have one id.
    pub fn id(&self) -> NodeId {
        let Body::Inner(data) = &self.body;
        Arc::as_ptr(data) as usize
    }

    /// Whether the two are one node (`id`).
    pub fn same(&self, other: &Node) -> bool {
        self.id() == other.id()
    }

    pub fn is_name(&self) -> bool {
        self.data().notation_id == NAME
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
        self.data().standards.get_or_init(Box::default)
    }

    /// A parenthesis-free rendering, which is what two instances are
    /// compared by. Layout plays no part once the tree is built.
    ///
    /// The literal is part of it wherever there is one, because a record may
    /// declare several patterns and they are different formulas: `a < b` and
    /// `a ≥ b` are both `order`, and only the sign tells them apart.
    pub fn shape(&self) -> &str {
        self.data().shape.get_or_init(|| {
            let notation = self.notation_name();
            let head = if self.text().is_empty() {
                notation.to_string()
            } else {
                format!("{notation}:{}", self.text())
            };
            if self.children().is_empty() {
                return head.into_boxed_str();
            }
            let inner: Vec<&str> = self.children().iter().map(|c| c.shape()).collect();
            format!("{head}({})", inner.join(", ")).into_boxed_str()
        })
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
                && self.data().notation_id == other.data().notation_id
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
        *self.data().shape_hash.get_or_init(|| {
            let mut state = FxHasher::default();
            self.data().notation_id.hash(&mut state);
            self.text().hash(&mut state);
            self.children().len().hash(&mut state);
            for c in self.children() {
                c.shape_hash().hash(&mut state);
            }
            state.finish()
        })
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
