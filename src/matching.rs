//! Matching an item's hypothesis against the fact a step supplies for it.
//!
//! The match is one-way: the item is a pattern whose names stand for
//! anything, and the fact is ground. `mun:stdlib/sets/subset-transitive`
//! assumes X ⊆ Y and Y ⊆ Z, and a step citing it from two lines claiming
//! S ⊆ [a, b] and [a, b] ⊆ ℝ supplies them with X, Y, Z standing for S,
//! [a, b] and ℝ. A name that appears twice must stand for the same thing
//! both times, which is what makes the middle Y load-bearing.
//!
//! A citation may write its instantiation, and the written pairs seed the
//! binding, so they are checked rather than trusted; a citation that writes
//! none is read the same way.

use std::borrow::Cow;
use std::cmp::Reverse;
use std::collections::BTreeSet;
use std::ops::Deref;
use std::slice;
use std::sync::{Arc, OnceLock};

use indexmap::{IndexMap, IndexSet};
use rustc_hash::FxBuildHasher;
use sha2::{Digest, Sha256};

use crate::corpus::define::LetterRuns;
use crate::corpus::{Param, Record, RecordKind};
use crate::formula::grammar::Grammar;
use crate::formula::node::CachedStandard;
use crate::formula::notation_id::{NotationId, Spelling, NO_LITERAL};
use crate::formula::symbol::Symbol;
use crate::formula::{
    page, Binds, ByShape, Node, NodeId, Notation, Sort, Sorts, Whole,
};
use crate::notations::{
    APPLICATION, APPLICATION_TO_SEVERAL, COMPLEXES, INTEGERS, INTEGER_RANGE, MAP,
    MAP_OF_SEVERAL, MATRIX_ENTRY, NAME, NATURALS, NATURALS0, NUMERAL, PAIR,
    PROPERTY_OF, RATIONALS, REALS,
};
use crate::targets::Commutes;
use crate::{regex, rules, targets};

/// Split on the commas outside brackets, without the pieces that are empty,
/// which `has_stray_comma` tells of.
pub fn split_commas(text: &str) -> Vec<&str> {
    pieces_at_commas(text)
        .into_iter()
        .filter(|p| !str::trim(p).is_empty())
        .collect()
}

/// Whether a comma of `text` outside brackets has nothing on one side of it:
/// `H1,, H2`, or one the text opens or closes on.
pub fn has_stray_comma(text: &str) -> bool {
    let pieces = pieces_at_commas(text);
    pieces.len() > 1 && pieces.iter().any(|p| str::trim(p).is_empty())
}

/// What stands between the commas outside brackets.
fn pieces_at_commas(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth: i64 = 0;
    let mut start = 0;
    for (i, ch) in text.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                out.push(&text[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(&text[start..]);
    out
}

/// What the names of a pattern have been matched to.
pub type Binding = IndexMap<Symbol, Node>;

/// What a match needs to know of the notations: which bind a variable,
/// which apply a property or a function, and which are equations.
#[derive(Clone, Debug, Default)]
pub struct Context {
    pub binders: FxIndexMap<NotationId, Binds>,
    /// For each application, whether it applies a `property` or a
    /// `function`.
    pub props: FxIndexMap<NotationId, String>,
    pub equations: FxIndexSet<NotationId>,
    /// The notations saying a function is a function on a set (`wfn`).
    pub functions_on: FxIndexSet<NotationId>,
    /// The notations writing a sum (`csu`).
    pub sums: FxIndexSet<NotationId>,
    /// The notations saying there is something (`wrex`).
    pub existences: FxIndexSet<NotationId>,
    /// The notations joining two claims by "and" (`wa`).
    pub conjunctions: FxIndexSet<NotationId>,
    /// The notations saying one claim gives another, "if A then B" and "A
    /// implies B" (`wi`).
    pub implications: FxIndexSet<NotationId>,
    /// The notations saying two claims hold together or not at all, "A if
    /// and only if B" (`wb`).
    pub biconditionals: FxIndexSet<NotationId>,
    /// The notations saying something of everything, over a set or not
    /// (`wral`, `wal`).
    pub universals: FxIndexSet<NotationId>,
    /// Each spelling that is another of its notation's with the holes in
    /// another order: `x > 0` is `0 < x` (`turned`).
    pub turned: TurnedSpellings,
    /// Each spelling that, holding another in one hole, is a third: a
    /// product over the set {a, …, b} is the product from a to b (`filled`).
    pub filled: FxIndexMap<Spelling, Vec<Filled>>,
    /// The notations whose holes stand in any order, `commutes any order`:
    /// "A, B, C form a triangle" is "C, A, B form a triangle", and {v, w} is
    /// {w, v}.
    pub unordered: FxIndexSet<NotationId>,
    /// The notations two of whose holes stand in no order, by those two
    /// places counted from 0, `commutes any order of holes 1 and 2`: a ≡ b
    /// (mod n) is b ≡ a (mod n).
    pub unordered_pairs: FxIndexMap<NotationId, UnorderedHoles>,
    /// Each operation's identity element, by its spelling, from the
    /// records' `identity` field. It goes without saying wherever it
    /// stands, so every match and comparison reads x + 0 as x (`SYNTAX.md`).
    pub identities: IdentityLaws,
    /// The notations writing a function by its value, `lim(n → ∞) x(n) = L`
    /// of x (`Notation::maps`), with where their nodes hold it.
    pub mapped: FxIndexMap<NotationId, MappedPlace>,
    /// Each fact the page may write in two forms, by the form that is not
    /// standard, with the standard one (`rules::OTHER_FORMS`): `x ⊆ S` read
    /// as `x ∈ 𝒫S`.
    other_forms: OtherForms,
    /// A digest of the records the context was read from, which a node's
    /// cached standard spelling is kept for (`standardized`): two contexts
    /// read from the same records spell every tree alike and share it, and
    /// a context read from others, as a planted defect's, works its own out.
    pub id: u64,
}

/// Where a node holds the function its pattern writes by its value, among
/// its children counted from 0.
#[derive(Clone, Copy, Debug)]
pub struct MappedPlace {
    /// The function.
    pub function: usize,
    /// The whole number its letter runs from; None where it runs over ℕ.
    pub from: Option<usize>,
}

/// A fact's form that is not standard, as the grammar reads it, with its
/// standard one and the letters both are written in (`rules::OTHER_FORMS`).
#[derive(Clone, Debug)]
pub struct OtherForm {
    pub written: Node,
    pub standard: Node,
    pub letters: &'static [rules::FormLetter],
    pub form: &'static rules::SaidOtherwise,
}

/// The forms of `rules::OTHER_FORMS` as a context's grammar reads them, or
/// why it reads one not at all. A database with a defect in it, its
/// notations marked mundane, may read none, and the checker reports that
/// defect before any comparison asks for a form (`Context::other_forms`).
#[derive(Clone, Debug, Default)]
struct OtherForms {
    read: Vec<OtherForm>,
    unread: Option<String>,
}

/// Each form of `rules::OTHER_FORMS` whose other form is its standard one,
/// read by the grammar.
fn other_forms(g: &Grammar) -> OtherForms {
    let mut read = Vec::new();
    let readable = rules::OTHER_FORMS
        .iter()
        .filter(|family| family.phrase.is_none_or(|p| g.phrases.contains(p)));
    for family in readable {
        let mut sorts = Sorts::new();
        for rules::FormLetter { name, sort } in family.letters {
            sorts.insert((*name).into(), Sort::of(sort));
        }
        for form in family.forms.iter().filter(|f| f.to_standard) {
            let both = form_read(form.written, g, &sorts)
                .and_then(|written| Ok((written, form_read(form.also, g, &sorts)?)));
            match both {
                Ok((written, standard)) => read.push(OtherForm {
                    written,
                    standard,
                    letters: family.letters,
                    form,
                }),
                Err(unread) => {
                    return OtherForms {
                        read: Vec::new(),
                        unread: Some(unread),
                    };
                }
            }
        }
    }
    OtherForms { read, unread: None }
}

/// A form of `rules::OTHER_FORMS` as the grammar reads it, or why it does
/// not.
fn form_read(said: &'static str, g: &Grammar, sorts: &Sorts) -> Result<Node, String> {
    page::template(said, g, sorts).map_err(|p| {
        format!("the notation database no longer reads {said:?}, a form in rules::OTHER_FORMS: {p}")
    })
}

/// Whether `fact` has the form `form` writes, with its `letters` standing
/// for whatever is in their places, and what they stand for put in `put`.
pub fn fits_form(
    form: &Node,
    fact: &Node,
    letters: &[rules::FormLetter],
    put: &mut Binding,
) -> bool {
    if form.is_name() && letters.iter().any(|letter| form.text() == letter.name) {
        return match put.get(&form.text()) {
            Some(held) => held.spelt_alike(fact),
            None => {
                put.insert(form.text(), fact.clone());
                true
            }
        };
    }
    form.notation() == fact.notation()
        && form.text() == fact.text()
        && form.children().len() == fact.children().len()
        && form
            .children()
            .iter()
            .zip(fact.children())
            .all(|(f, g)| fits_form(f, g, letters, put))
}

/// The defines a comparison may read out where two trees differ, by the
/// name each defines (`Reading`): what a citation cites, which the page
/// writes by name and a comparison reads as what it names only where the
/// other tree asks for that.
#[derive(Clone, Debug, Default)]
pub struct Unfolds {
    pub defines: Definitions,
}

/// What a match or a comparison reads its trees with: the notations
/// (`Context`), and the defines it may read out where the two differ
/// (`Unfolds`), none deeper than `budget` on any one path. With no defines
/// the trees are compared as they are written.
#[derive(Clone, Copy)]
pub struct Reading<'a> {
    pub ctx: &'a Context,
    pub unfolds: Option<&'a Unfolds>,
    pub budget: u8,
    /// The letters the ground's binders above the place being matched bind.
    bound: Option<&'a BoundAbove<'a>>,
}

/// The letters one binder of the ground binds, those the pattern's binder
/// beside it binds, and those of the binders the two stand in.
struct BoundAbove<'a> {
    letters: Vec<Symbol>,
    /// The pattern's letters, as `bound_as` spells them.
    pattern: Vec<Symbol>,
    outer: Option<&'a BoundAbove<'a>>,
}

impl BoundAbove<'_> {
    /// Whether `node` names a letter bound here or further out.
    fn named_in(&self, node: &Node, ctx: &Context) -> bool {
        let names = free_names(node, &ctx.binders);
        self.letters.iter().any(|l| names.contains(l.as_str()))
            || self.outer.is_some_and(|o| o.named_in(node, ctx))
    }

    /// Whether `letter` is one the pattern's binders bind here or further
    /// out, which stands for the ground's letter and not for a value.
    fn binds_in_pattern(&self, letter: Symbol) -> bool {
        self.pattern.contains(&letter)
            || self.outer.is_some_and(|o| o.binds_in_pattern(letter))
    }
}

impl<'a> Reading<'a> {
    /// A reading with no defines to read out.
    pub fn plain(ctx: &'a Context) -> Reading<'a> {
        Reading {
            ctx,
            unfolds: None,
            budget: 0,
            bound: None,
        }
    }

    /// A reading that may read out the defines `unfolds` holds, as deep
    /// as `expand` reads them.
    pub fn with(ctx: &'a Context, unfolds: &'a Unfolds) -> Reading<'a> {
        Reading {
            ctx,
            unfolds: Some(unfolds),
            budget: 8,
            bound: None,
        }
    }

    /// The reading one define deeper along a path, where it may read one
    /// more; None where it has no defines or has read as deep as it may.
    fn deeper(self) -> Option<Reading<'a>> {
        let unfolds = self.unfolds?;
        (self.budget > 0 && !unfolds.defines.is_empty()).then(|| Reading {
            budget: self.budget - 1,
            ..self
        })
    }

    /// The define `node` names at its head, where this reading may read
    /// it out: a name a term or a function of one argument defines, or a
    /// defined function applied to as many values as it takes.
    fn define_at(&self, node: &Node) -> Option<(&'a str, &'a Defined)> {
        let unfolds = self.unfolds?;
        if self.budget == 0 {
            return None;
        }
        let head = match node.is_name() {
            true => node,
            false
                if applies(node)
                    && node.children().len() >= 2
                    && node.children()[0].is_name() =>
            {
                &node.children()[0]
            }
            false => return None,
        };
        let (name, defined) = unfolds.defines.get_key_value(head.text().as_str())?;
        Some((name.as_str(), defined))
    }
}

/// The define at the head of `node` read out one step, in standard form,
/// with the name it defines: a term for its name; a function of one
/// argument standing alone as its rule, a property with the argument as
/// its hole; a defined function applied, its rule at the values; a defined
/// map applied, the map's rule at the values. None where the head is no
/// define this reading may read out, a function of several arguments
/// stands alone, or a name that is no map is applied.
fn unfold_head(node: &Node, ctx: Reading<'_>) -> Option<(Node, String)> {
    unfold_head_against(node, None, ctx)
}

/// `unfold_head` where `node` is compared with `other`: a function of one
/// argument standing alone reads as its map where `other` is a map
/// (`Rule::map`), and as its rule otherwise.
fn unfold_head_against(
    node: &Node,
    other: Option<&Node>,
    ctx: Reading<'_>,
) -> Option<(Node, String)> {
    let put = head_put(node, other, ctx)?;
    Some((standard(&put.read, ctx.ctx), put.name.to_string()))
}

/// `unfold_head_against` as a meeting records it (`Unfold`): with what
/// reading the define out adds.
fn unfold_head_recorded(
    node: &Node,
    other: Option<&Node>,
    ctx: Reading<'_>,
) -> Option<HeadRead> {
    let put = head_put(node, other, ctx)?;
    let added = applications_placed(&put.written, &put.read);
    let read = standard(&put.read, ctx.ctx);
    Some(HeadRead {
        read,
        name: put.name.to_string(),
        added,
    })
}

/// The define at the head of a node with its values put in, before it is
/// put in standard form (`head_put`).
struct HeadPut<'a> {
    name: &'a str,
    /// The tree the define writes.
    written: Cow<'a, Node>,
    /// The same tree with the values put in, each part that is no letter in
    /// its place.
    read: Node,
}

/// `unfold_head_against`'s reading, not yet in standard form, with the
/// tree the define writes.
fn head_put<'a>(
    node: &Node,
    other: Option<&Node>,
    ctx: Reading<'a>,
) -> Option<HeadPut<'a>> {
    let (name, defined) = ctx.define_at(node)?;
    let map_asked = other.filter(|o| o.notation() == MAP);
    let (written, read) = match (defined, node.is_name()) {
        (Defined::Term(term), true) => (Cow::Borrowed(term), term.clone()),
        // A matrix's define read out, or a function on pairs', is its map of
        // two arguments.
        (Defined::Rule(rule), true) if rule.is_map_of_two() => {
            let map = rule.map_of_two()?;
            (Cow::Owned(map.clone()), map)
        }
        // Compared with a map, a function of one argument is its map.
        (Defined::Rule(rule), true) if map_asked.is_some() => {
            let map = rule.map(map_asked?)?;
            (Cow::Owned(map.clone()), map)
        }
        (Defined::Rule(rule), true) => {
            let [param] = rule.params.as_slice() else {
                return None;
            };
            let property = Node::property(&param.name, rule.body.clone());
            (Cow::Owned(property.clone()), property)
        }
        (Defined::Rule(rule), false) => {
            (Cow::Borrowed(&rule.body), rule.at(&node.children()[1..])?)
        }
        // A name a map defines, applied, is the map applied, which reads as
        // its rule at the values (`map_applied`): p(t) with p := (s ∈ A ↦
        // f(s)) is f(t).
        (Defined::Term(term), false) => {
            let mut applied = vec![term.clone()];
            applied.extend(node.children()[1..].iter().cloned());
            let read = map_applied(&node.with_children(applied), ctx.ctx)?;
            (Cow::Borrowed(term.children().last()?), read)
        }
    };
    Some(HeadPut {
        name,
        written,
        read,
    })
}

/// A define at the head of a node read out one step, as a meeting records
/// it (`unfold_head_recorded`).
struct HeadRead {
    /// What it reads as.
    read: Node,
    /// The name it defines.
    name: String,
    /// The applications reading it out adds (`Unfold::added`).
    added: Vec<Node>,
}

/// Each application `written`, a define's own tree, makes, taken from
/// `read`, the same tree with the values put in, where it stands there:
/// putting values in leaves every part that is no letter in its place.
fn applications_placed(written: &Node, read: &Node) -> Vec<Node> {
    let mut places = Vec::new();
    application_places(written, &mut Vec::new(), &mut places);
    places
        .iter()
        .filter_map(|p| node_at(read, p))
        .cloned()
        .collect()
}

/// The place of each application in `node`, which stands at `at`.
fn application_places(node: &Node, at: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
    if applies(node) {
        out.push(at.clone());
    }
    for (k, child) in node.children().iter().enumerate() {
        at.push(k);
        application_places(child, at, out);
        at.pop();
    }
}

/// The define at the head of `node` read out one step (`unfold_head`);
/// None where its head is no define the reading may read out.
pub fn head_read_out(node: &Node, ctx: Reading<'_>) -> Option<Node> {
    unfold_head(node, ctx).map(|(read, _)| read)
}

/// `node` with each of its parts whose head is a define read out, where
/// reading a part out changes how the node itself is spelt: `∏(k ∈ R) k`
/// with R := {1, …, n} is the product from 1 to n, and `x + Z` with Z := 0
/// holds its identity, which comparing the node notes. With each part read
/// out, by its place in the node. None where no part's head is a define this
/// reading may read out. Where `other`, the tree `node` is compared with,
/// has its notation and as many parts, each part is read against the part
/// of `other` at its place (`unfold_head_against`), and a function the
/// notation takes the values of over the set it takes them at
/// (`map_where_taken`).
fn parts_unfolded(
    node: &Node,
    other: Option<&Node>,
    ctx: Reading<'_>,
) -> Option<(Node, Vec<Rewritten>)> {
    let others = other
        .filter(|o| {
            o.notation() == node.notation()
                && o.children().len() == node.children().len()
        })
        .map(|o| o.children());
    let mut read = Vec::new();
    let mut kids = Vec::with_capacity(node.children().len());
    for (i, child) in node.children().iter().enumerate() {
        let against = others.map(|o| &o[i]);
        match unfold_head_recorded(child, against, ctx) {
            Some(HeadRead {
                read: part,
                name,
                added,
            }) => {
                let part = against
                    .and_then(|like| map_where_taken(node, i, &part, like, ctx.ctx))
                    .unwrap_or(part);
                read.push(Rewritten {
                    rewrite: Rewrite::ReadOut(Unfold {
                        name,
                        read: part.clone(),
                        added,
                    }),
                    at: vec![i],
                });
                kids.push(part);
            }
            None => kids.push(child.clone()),
        }
    }
    if read.is_empty() {
        return None;
    }
    Some((node.with_children(kids), read))
}

/// Whether `node` or one of its parts has a define at its head that this
/// reading may read out: what a match does not refuse at its root, since
/// reading it out may make the ground what the pattern asks.
fn unfoldable(node: &Node, ctx: Reading<'_>) -> bool {
    ctx.define_at(node).is_some()
        || node.children().iter().any(|c| ctx.define_at(c).is_some())
}

/// `node`, a value the match bound a pattern's function letter to, read as
/// what it names where it is a define: a function's name as its rule, a
/// map's as the map, which is what a letter applied in the pattern asks.
fn value_read(node: &Node, ctx: Reading<'_>) -> Node {
    match node.is_name() {
        true => unfold_head(node, ctx).map_or_else(|| node.clone(), |(read, _)| read),
        false => node.clone(),
    }
}

impl<'a> From<&'a Context> for Reading<'a> {
    fn from(ctx: &'a Context) -> Reading<'a> {
        Reading::plain(ctx)
    }
}

impl Deref for Reading<'_> {
    type Target = Context;

    fn deref(&self) -> &Context {
        self.ctx
    }
}

/// The maps every match and comparison looks a notation up in, at each
/// node: hashed by `FxHash`, for short keys the program makes itself and no
/// one chooses to collide, where the default hasher guards against that.
pub type FxIndexMap<K, V> = IndexMap<K, V, FxBuildHasher>;
pub type FxIndexSet<K> = IndexSet<K, FxBuildHasher>;

/// The notations of these names, as ids.
/// The notations whose holes stand in no order (`commutes any order`), by
/// id: a triangle's three points, a listed set's elements, a distance's two
/// points.
pub fn unordered_notations(records: &[Record]) -> FxIndexSet<NotationId> {
    ids_of(unordered(records))
}

fn ids_of(names: IndexSet<String>) -> FxIndexSet<NotationId> {
    names.iter().map(|n| NotationId::of(n)).collect()
}

/// An operation's identity element, and the holes, counted from 0, it may
/// stand in: 0 in either of x + y's, 0 in the second of x − y's.
#[derive(Clone, Debug)]
pub struct IdentityElement {
    pub element: String,
    pub holes: Vec<usize>,
    /// The law's pattern among its notation's (`targets::IdentityLaw`).
    pub pattern: usize,
}

impl IdentityElement {
    /// Whether the node is this element, a numeral written as it.
    fn is(&self, node: &Node) -> bool {
        node.children().is_empty()
            && node.notation() == NUMERAL
            && node.text() == self.element
    }
}

/// Each operation's identity element, by the spelling of the operation.
pub type IdentityLaws = FxIndexMap<Spelling, IdentityElement>;

/// Each operation's identity element, from the `identity` field.
pub(crate) fn identities(notations: &[Notation], records: &[Record]) -> IdentityLaws {
    let mut out = FxIndexMap::default();
    for law in targets::identity_laws(records) {
        let Some(pattern) = notations
            .iter()
            .filter(|n| n.name == law.notation)
            .nth(law.pattern)
        else {
            continue;
        };
        out.insert(
            Spelling::new(pattern.key_id, pattern.literal_id),
            IdentityElement {
                element: law.element.to_string(),
                holes: law.holes,
                pattern: law.pattern,
            },
        );
    }
    out
}

/// The notations whose record says `commutes any order`. A notation whose
/// two holes may only be exchanged, as `·`'s, is not one: k · 2 and 2k are
/// one number to the elaborator, and the page writes the one it cites.
fn unordered(records: &[Record]) -> IndexSet<String> {
    records
        .iter()
        .filter(|r| r.kind == RecordKind::Notation)
        .filter(|r| targets::commutes_said(r).contains(&Some(Commutes::AnyOrder)))
        .map(|r| r.name.clone())
        .collect()
}

/// The notations whose record names two holes that stand in no order,
/// `commutes any order of holes 1 and 2`, with those two places. A record's
/// patterns build one notation, so the first such entry stands for it.
fn unordered_pairs(records: &[Record]) -> FxIndexMap<NotationId, UnorderedHoles> {
    let mut out = FxIndexMap::default();
    for r in records.iter().filter(|r| r.kind == RecordKind::Notation) {
        let pair = targets::commutes_said(r).into_iter().find_map(|c| match c {
            Some(Commutes::AnyOrderOf(one, other)) => {
                Some(UnorderedHoles { one, other })
            }
            _ => None,
        });
        if let Some(pair) = pair {
            out.insert(NotationId::of(&r.name), pair);
        }
    }
    out
}

/// The two places of a notation's holes, counted from 0, that stand in no
/// order (`Context::unordered_pairs`).
#[derive(Clone, Copy, Debug)]
pub struct UnorderedHoles {
    pub one: usize,
    pub other: usize,
}

/// What a spelling is in its notation's standard order: the literal it is
/// written with there, and which of its own holes, counted from 1, fills
/// each hole of that one.
#[derive(Clone, Debug)]
pub struct Turned {
    pub spelling: Spelling,
    pub places: Vec<usize>,
}

/// Each spelling another is in the kernel, by the spelling (`turned`).
pub type TurnedSpellings = FxIndexMap<Spelling, Turned>;

/// Whether `a` and `b` are two spellings of one term in the kernel with
/// their holes in the same order, `x⁰` and `x^0`: a comparison reads their
/// children place by place. One spelling is not two, since its literal
/// tells `a < b` from `a ≥ b`.
pub fn one_spelling(a: Spelling, b: Spelling, turned: &TurnedSpellings) -> bool {
    let standard = |s: Spelling| {
        turned
            .get(&s)
            .filter(|t| in_order(&t.places))
            .map_or(s, |t| t.spelling)
    };
    a != b && standard(a) == standard(b)
}

impl Context {
    pub fn new(g: &Grammar, records: &[Record]) -> Context {
        let notations = &g.notations;
        let (binders, props) = binding_context(notations);
        let filled = filled(notations, records, &binders);
        Context {
            binders,
            props,
            equations: ids_of(equations(records)),
            functions_on: ids_of(functions_on(records)),
            sums: ids_of(sums(records)),
            existences: ids_of(existences(records)),
            conjunctions: ids_of(conjunctions(records)),
            implications: ids_of(targeting(records, "wi")),
            biconditionals: ids_of(targeting(records, "wb")),
            universals: ids_of(universals(records)),
            turned: g.turned.clone(),
            filled,
            unordered: ids_of(unordered(records)),
            unordered_pairs: unordered_pairs(records),
            identities: g.identities.clone(),
            mapped: mapped_places(notations),
            other_forms: other_forms(g),
            id: records_digest(records),
        }
    }

    /// Each fact the page may write in two forms, by the form that is not
    /// standard (`OtherForms`).
    ///
    /// # Panics
    /// Where the context's grammar does not read a form: the notation
    /// database no longer writes what `rules::OTHER_FORMS` says.
    pub fn other_forms(&self) -> &[OtherForm] {
        if let Some(unread) = &self.other_forms.unread {
            panic!("{unread}");
        }
        &self.other_forms.read
    }

    /// The places of a binder that hold the letters it binds, and those of
    /// the body they are bound in; neither for a notation that binds none.
    pub fn held_body(&self, notation: NotationId) -> Binds {
        match self.binders.get(&notation) {
            Some(b) => b.clone(),
            None => Binds::none(),
        }
    }
}

/// The records whole, where they are and what they say, as a number
/// (`Context::id`), as the grammar keys its own on them.
fn records_digest(records: &[Record]) -> u64 {
    let digest = Sha256::digest(format!("{records:?}").as_bytes());
    let mut first = [0u8; 8];
    first.copy_from_slice(&digest[..8]);
    u64::from_le_bytes(first)
}

/// Which notations bind a variable, and which apply a property or a
/// function.
///
/// Both are read from the declarations: a binder is a notation with a
/// `binds` line, and an application is one whose first hole takes a property
/// or a function and whose second takes what that applies to. The second map
/// says which of the two each applies, because a function is read as a
/// family only where a binder applies it to what it binds. Nothing here is
/// known by name.
pub fn binding_context(
    notations: &[Notation],
) -> (
    FxIndexMap<NotationId, Binds>,
    FxIndexMap<NotationId, String>,
) {
    let mut binders = FxIndexMap::default();
    let mut props = FxIndexMap::default();
    for n in notations {
        if let Some(first) = n.holes.first() {
            if (first == "property" || first == "function") && applies_first(n) {
                props.insert(n.key_id, first.clone());
            }
        }
        if let Some(b) = n.node_binds() {
            binders.insert(n.key_id, b);
        }
    }
    (binders, props)
}

/// The names free in `node`: those no binder in it holds, `binders` being
/// the binding notations as `binding_context` reads them.
pub fn free_names(
    node: &Node,
    binders: &FxIndexMap<NotationId, Binds>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    free_names_under(node, binders, &mut Vec::new(), &mut out);
    out
}

/// The letters the binders of `node` above the part at `at` hold there, `at`
/// the way down to it, a child's index at each level: x of "for all x ∈ ℝ,
/// w(x) = 1·s(x)" at 1·s(x).
pub fn letters_bound_around(
    node: &Node,
    at: &[usize],
    binders: &FxIndexMap<NotationId, Binds>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut here = node;
    for &step in at {
        let count = here.children().len();
        let held = binders
            .get(&here.notation())
            .filter(|binds| binds.is_body(step, count))
            .map(|binds| binds.held_in(count))
            .unwrap_or_default();
        let letters = held.into_iter().filter_map(|h| here.children().get(h));
        out.extend(
            letters
                .filter(|l| l.is_name())
                .map(|l| l.text().to_string()),
        );
        let Some(next) = here.children().get(step) else {
            break;
        };
        here = next;
    }
    out
}

/// `free_names` of a part, `bound` holding the letters the binders around
/// it hold.
fn free_names_under(
    node: &Node,
    binders: &FxIndexMap<NotationId, Binds>,
    bound: &mut Vec<Symbol>,
    out: &mut BTreeSet<String>,
) {
    if node.is_name() {
        if !bound.contains(&node.text()) {
            out.insert(node.text().to_string());
        }
        return;
    }
    // A rule standing alone binds the letter it holds as its text.
    if let (PROPERTY_OF, [body]) = (node.notation(), node.children()) {
        bound.push(node.text());
        free_names_under(body, binders, bound, out);
        bound.pop();
        return;
    }
    let binds = binders.get(&node.notation());
    for (at, child) in node.children().iter().enumerate() {
        let Some(binds) = binds else {
            free_names_under(child, binders, bound, out);
            continue;
        };
        let count = node.children().len();
        if binds.holds(at, count) {
            continue;
        }
        if binds.is_body(at, count) {
            let held: Vec<Symbol> = binds
                .held_in(count)
                .into_iter()
                .filter_map(|h| node.children().get(h))
                .filter(|h| h.is_name())
                .map(|h| h.text())
                .collect();
            let depth = bound.len();
            bound.extend(held);
            free_names_under(child, binders, bound, out);
            bound.truncate(depth);
            continue;
        }
        free_names_under(child, binders, bound, out);
    }
}

/// The notation's second hole takes what its first applies to: `f(x)` puts
/// an α where f is a function from α, and `P(x)` where P is a property of
/// α. `f is a function on X` and `f : X → Y` take a set of α there, and say
/// something of f rather than apply it.
fn applies_first(n: &Notation) -> bool {
    let Some(sort) = &n.sort else {
        return false;
    };
    let Some((holes, _)) = sort.rsplit_once(" → ") else {
        return false;
    };
    let holes: Vec<&str> = holes.split(", ").map(str::trim).collect();
    let domain = holes[0]
        .strip_prefix("function from ")
        .and_then(|rest| rest.split_once(" to "))
        .map(|(from, _)| from)
        .or_else(|| holes[0].strip_prefix("property of "));
    domain.is_some() && holes.get(1).copied() == domain
}

/// The occurrences of a property that may decide what it stands for.
///
/// Only one may: the occurrence inside the braces, applied to the very
/// variable the braces bind. There the answer is forced, because a property
/// is introduced before the braces open and so cannot mention what they
/// bind, and every occurrence of that variable in the condition must
/// therefore be the hole. An occurrence outside is applied to an ordinary
/// name the property is allowed to mention, where several readings would
/// fit, so it is checked against what the inside one decided and never
/// allowed to decide.
pub fn binding_sites(
    pattern: &Node,
    ctx: &Context,
    bound: &[Symbol],
    out: &mut IndexSet<NodeId>,
) {
    if ctx.props.contains_key(&pattern.notation())
        && pattern.children().len() == 2
        && pattern.children()[1].is_name()
        && bound.contains(&pattern.children()[1].text())
    {
        out.insert(pattern.id());
    }
    let binds = ctx.held_body(pattern.notation());
    let (held, body) = (binds.held_of(pattern), binds.body_of(pattern));
    let own: Vec<Symbol> = held
        .iter()
        .filter(|&&at| pattern.children()[at].is_name())
        .map(|&at| pattern.children()[at].text())
        .collect();
    for (i, child) in pattern.children().iter().enumerate() {
        if body.contains(&i) {
            let mut inner = bound.to_vec();
            inner.extend(own.iter().cloned());
            binding_sites(child, ctx, &inner, out);
        } else {
            binding_sites(child, ctx, bound, out);
        }
    }
}

regex!(WCEQ, r"^wceq\b");

/// The notations that are equations, taken from what they target in the
/// kernel, `wceq`, rather than named here. An equation's two sides say the
/// same read either way round (`SYNTAX.md`).
pub fn equations(records: &[Record]) -> IndexSet<String> {
    records
        .iter()
        .filter(|r| {
            r.kind == RecordKind::Notation && WCEQ.is_match(str::trim(r.syntax()))
        })
        .map(|r| r.name.clone())
        .collect()
}

/// A target with its holes blanked, and the hole each blank held:
/// `_2 _1 clt wbr` is `_ _ clt wbr` with holes 2 and 1.
fn blanked(target: &str) -> (String, Vec<usize>) {
    let mut holes = Vec::new();
    let shape: Vec<&str> = target
        .split_whitespace()
        .map(|t| match t.strip_prefix('_').and_then(|n| n.parse().ok()) {
            Some(n) => {
                holes.push(n);
                "_"
            }
            None => t,
        })
        .collect();
    (shape.join(" "), holes)
}

/// Whether a target's holes stand in order, `_1 _2 …`.
fn in_order(holes: &[usize]) -> bool {
    holes.iter().enumerate().all(|(at, &h)| h == at + 1)
}

/// Each pattern whose target is another pattern's with the holes in another
/// order, or in the same order, and how its holes stand in that one. Two
/// such patterns are one term in the kernel, and so one term to compare.
///
/// Within a record: `_ > _` targets `_2 _1 clt wbr`, which is `_ < _`'s
/// `_1 _2 clt wbr` with the two holes exchanged, so x > 0 and 0 < x are one.
/// The pattern whose holes stand in order is the standard one.
///
/// Across records: `if A then B` and `A → B` both target `_1 _2 wi`, so a
/// record stating A → B is cited at a conditional.
/// The record first in the database is the standard one.
///
/// Which is standard is taken from what the database targets rather than
/// named here.
pub fn turned(notations: &[Notation], records: &[Record]) -> TurnedSpellings {
    let mut out = FxIndexMap::default();
    // The first in-order pattern of each target shape, across records.
    let mut first_of: FxIndexMap<String, Spelling> = FxIndexMap::default();
    for r in records.iter().filter(|r| r.kind == RecordKind::Notation) {
        let targets: Vec<&str> = r
            .metamath_target_or_empty()
            .split(", ")
            .map(str::trim)
            .collect();
        let patterns: Vec<&Notation> =
            notations.iter().filter(|n| n.name == r.name).collect();
        if targets.len() != patterns.len() {
            continue;
        }
        let read: Vec<(String, Vec<usize>)> =
            targets.iter().map(|t| blanked(t)).collect();
        for (i, (shape, holes)) in read.iter().enumerate() {
            if holes.is_empty() || !in_order(holes) {
                continue;
            }
            match first_of.get(shape) {
                Some(standard)
                    if standard.notation != patterns[i].spelling().notation =>
                {
                    out.insert(
                        patterns[i].spelling(),
                        Turned {
                            spelling: *standard,
                            places: holes.clone(),
                        },
                    );
                }
                Some(_) => {}
                None => {
                    first_of.insert(shape.clone(), patterns[i].spelling());
                }
            }
        }
        for (i, (shape, holes)) in read.iter().enumerate() {
            if holes.is_empty() || in_order(holes) {
                continue;
            }
            let standard = read.iter().enumerate().find(|(j, (other, theirs))| {
                *j != i && other == shape && in_order(theirs)
            });
            if let Some((j, _)) = standard {
                out.insert(
                    patterns[i].spelling(),
                    Turned {
                        spelling: patterns[j].spelling(),
                        places: holes.clone(),
                    },
                );
            }
        }
    }
    // A pattern turned to its record's standard, where that standard is
    // itself another record's pattern, goes to the other's standard at once.
    let across: FxIndexMap<Spelling, Spelling> = out
        .iter()
        .filter(|(_, t)| in_order(&t.places))
        .map(|(from, t)| (*from, t.spelling))
        .collect();
    for t in out.values_mut() {
        if let Some(standard) = across.get(&t.spelling) {
            t.spelling = *standard;
        }
    }
    out
}

/// Where a part of the standard pattern comes from, in a tree of a pattern
/// that holds another in one hole (`Filled`): a part of the outer pattern
/// or of the inner one, by its hole counted from 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    Outer(usize),
    Inner(usize),
}

/// A pattern that, holding a second one in one hole, is a third pattern's
/// term: `∏(k ∈ {a, …, b}) t`, product-over holding a range, is
/// `∏(k = a to b) t`.
#[derive(Clone, Debug)]
pub struct Filled {
    /// The outer pattern's hole, counted from 1, that the inner one fills.
    pub hole: usize,
    /// The inner pattern.
    pub inner: Spelling,
    /// The pattern the two are, which is the one they are compared in.
    pub standard: Spelling,
    /// The part each hole of the standard pattern takes, in its order.
    pub places: Vec<Source>,
}

/// One token of a target: a word of set.mm's, or a hole by its number.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Token<'t> {
    Word(&'t str),
    Hole(usize),
}

/// A pattern with its target read as tokens, where each hole stands once.
struct Targeted<'t> {
    spelling: Spelling,
    tokens: Vec<Token<'t>>,
    holes: usize,
}

/// The target's tokens, where it writes each of its holes once.
fn tokens_of(target: &str) -> Option<(Vec<Token<'_>>, usize)> {
    let tokens: Vec<Token> = target
        .split_whitespace()
        .map(|t| match t.strip_prefix('_').and_then(|n| n.parse().ok()) {
            Some(n) => Token::Hole(n),
            None => Token::Word(t),
        })
        .collect();
    let mut holes: Vec<usize> = tokens
        .iter()
        .filter_map(|t| match t {
            Token::Hole(n) => Some(*n),
            Token::Word(_) => None,
        })
        .collect();
    let count = holes.len();
    holes.sort_unstable();
    holes.dedup();
    (holes.len() == count && holes.iter().enumerate().all(|(at, &h)| h == at + 1))
        .then_some((tokens, count))
}

/// The words of a target with every hole blanked, as `blanked` writes them.
fn shape_of<'t>(tokens: impl Iterator<Item = Token<'t>>) -> String {
    tokens
        .map(|t| match t {
            Token::Word(w) => w,
            Token::Hole(_) => "_",
        })
        .collect::<Vec<&str>>()
        .join(" ")
}

/// Each pattern that, with another pattern in one of its holes, is a third
/// pattern's target, the holes read in that one's order. The two trees are
/// one term in the kernel, and so one term to compare, in the third
/// pattern: product-over targets `_2 _3 _1 cprod`, a range `_1 _2 cfz co`,
/// and the range in the set's hole is `_2 _3 cfz co _4 _1 cprod`, which is
/// product's target, so `∏(k ∈ {a, …, b}) t` is `∏(k = a to b) t`.
///
/// Which is standard is taken from what the database targets rather than
/// named here: the pattern whose target is the whole, since the outer one
/// may hold any set and is the whole only where it holds the inner.
///
/// Only a whole that binds a letter is read so: a sum or a product written
/// over a set and over a range, two ways a reader writes where its letter
/// runs. A divisibility of a difference is a congruence in the kernel too,
/// and |P − Q| a distance, but the page says each as its own claim, and
/// they are compared as written.
fn filled(
    notations: &[Notation],
    records: &[Record],
    binders: &FxIndexMap<NotationId, Binds>,
) -> FxIndexMap<Spelling, Vec<Filled>> {
    let mut all: Vec<Targeted> = Vec::new();
    for r in records.iter().filter(|r| r.kind == RecordKind::Notation) {
        let targets: Vec<&str> = r
            .metamath_target_or_empty()
            .split(", ")
            .map(str::trim)
            .collect();
        let patterns: Vec<&Notation> =
            notations.iter().filter(|n| n.name == r.name).collect();
        if targets.len() != patterns.len() {
            continue;
        }
        for (target, pattern) in targets.iter().zip(patterns) {
            if let Some((tokens, holes)) = tokens_of(target) {
                if holes > 0 {
                    all.push(Targeted {
                        spelling: pattern.spelling(),
                        tokens,
                        holes,
                    });
                }
            }
        }
    }
    let mut by_shape: FxIndexMap<String, Vec<usize>> = FxIndexMap::default();
    for (at, t) in all.iter().enumerate() {
        by_shape
            .entry(shape_of(t.tokens.iter().copied()))
            .or_default()
            .push(at);
    }
    let mut out: FxIndexMap<Spelling, Vec<Filled>> = FxIndexMap::default();
    for outer in &all {
        for hole in 1..=outer.holes {
            for inner in &all {
                if inner.spelling.notation == outer.spelling.notation {
                    continue;
                }
                // The tokens with the inner target in the hole, each hole
                // with the part it is.
                let mut spliced: Vec<(Token, Option<Source>)> = Vec::new();
                for &t in &outer.tokens {
                    match t {
                        Token::Hole(n) if n == hole => {
                            spliced.extend(inner.tokens.iter().map(|&i| match i {
                                Token::Hole(m) => (i, Some(Source::Inner(m))),
                                Token::Word(_) => (i, None),
                            }))
                        }
                        Token::Hole(n) => spliced.push((t, Some(Source::Outer(n)))),
                        Token::Word(_) => spliced.push((t, None)),
                    }
                }
                let shape = shape_of(spliced.iter().map(|(t, _)| *t));
                for &at in by_shape.get(&shape).into_iter().flatten() {
                    let standard = &all[at];
                    if standard.spelling.notation == outer.spelling.notation
                        || standard.spelling.notation == inner.spelling.notation
                        || !binders.contains_key(&standard.spelling.notation)
                    {
                        continue;
                    }
                    let mut places = vec![Source::Outer(0); standard.holes];
                    let pairs = standard.tokens.iter().zip(&spliced).filter_map(
                        |(t, (_, from))| match (t, from) {
                            (Token::Hole(n), Some(from)) => Some((*n, *from)),
                            _ => None,
                        },
                    );
                    for (n, from) in pairs {
                        places[n - 1] = from;
                    }
                    out.entry(outer.spelling).or_default().push(Filled {
                        hole,
                        inner: inner.spelling,
                        standard: standard.spelling,
                        places,
                    });
                }
            }
        }
    }
    out
}

/// The tree with each spelling put in its standard one (`Context::turned`,
/// `Context::filled`), as two trees are compared: `x > 0` read as `0 < x`,
/// x² as x^2, `∏(k ∈ {1, …, n}) k` as `∏(k = 1 to n) k`. A message that
/// prints a tree read so prints the standard spelling.
pub fn standard(node: &Node, ctx: &Context) -> Node {
    standard_how(node, ctx).0
}

/// `standard`, with whether it respelt anything: true where the tree had a
/// spelling to turn, a hole to fill or a map applied to read as its rule.
pub fn standard_how(node: &Node, ctx: &Context) -> (Node, bool) {
    match spelt_standardized(node, ctx) {
        Some(made) => (made.node.clone(), true),
        None => (node.clone(), false),
    }
}

/// A tree in its standard spelling, and each rewrite that put it there.
#[derive(Clone, Debug)]
pub struct Standardized {
    pub node: Node,
    /// In the order they were made, from the inside out.
    pub notes: Vec<Rewritten>,
}

/// One rewrite made in putting a tree in its standard spelling, and where:
/// the place of each child to go down by from the root, counted from 0, in
/// the tree as the rewrites before it left it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rewritten {
    pub rewrite: Rewrite,
    pub at: Vec<usize>,
}

/// What a rewrite did to a tree: one to the standard spelling, or one a
/// comparison made to meet the other tree (`Meeting::first`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rewrite {
    /// A spelling put in its notation's standard order, `x > 0` as `0 < x`
    /// (`Context::turned`).
    Turned { from: Spelling },
    /// A spelling holding another in one hole read as a third, a product
    /// over {a, …, b} as the product from a to b (`Context::filled`).
    Filled { from: Spelling },
    /// A map applied to a value read as its rule at the value
    /// (`map_applied`).
    MapApplied,
    /// The map sending n ∈ ℕ to s(n) read as s, where a notation writes the
    /// function by its values there (`map_of_values`): the limit of either
    /// is said of the same numbers.
    MapOfValues,
    /// An identity element dropped, x + 0 read as x.
    Dropped(Dropped),
    /// A fact read in its standard form, `x ⊆ S` as `x ∈ 𝒫S`, by the form's
    /// row of `rules::OTHER_FORMS`, whose lemmas cross between the two.
    OtherForm(&'static rules::SaidOtherwise),
    /// A define read out where the other tree asked for what it names.
    ReadOut(Unfold),
}

impl Rewrite {
    /// Whether the rewrite spells one term otherwise and changes nothing
    /// a reader reads: a spelling turned or filled, or a fact read in its
    /// other form. A map applied is read as its rule, a different term.
    pub fn spelling_only(&self) -> bool {
        matches!(
            self,
            Rewrite::Turned { .. } | Rewrite::Filled { .. } | Rewrite::OtherForm(_)
        )
    }
}

impl Rewritten {
    /// `tree` with this rewrite made at its place; None where what stands
    /// there is not what the rewrite was made of, so `tree` is not the one
    /// it was made in.
    pub fn made_in(&self, tree: &Node, ctx: &Context) -> Option<Node> {
        let here = node_at(tree, &self.at)?;
        let made = match &self.rewrite {
            Rewrite::Turned { from } | Rewrite::Filled { from } => {
                if here.spelling() != *from {
                    return None;
                }
                respelt_at_head(here, spelling_at_head(here, ctx)?).0
            }
            Rewrite::MapApplied => map_applied(here, ctx)?,
            Rewrite::MapOfValues => map_of_values(here)?,
            Rewrite::Dropped(dropped) => here.children().get(1 - dropped.hole)?.clone(),
            Rewrite::OtherForm(form) => {
                let (made, rewrite) = other_form_at_head(here, ctx)?;
                if rewrite != Rewrite::OtherForm(form) {
                    return None;
                }
                made
            }
            Rewrite::ReadOut(unfold) => unfold.read.clone(),
        };
        Some(put_at_places(tree, slice::from_ref(&self.at), &made))
    }

    /// Where `place`, a place in the tree this rewrite made of `before`,
    /// stood in `before`. A place outside the rewrite's, or the rewrite's
    /// own, is where it was. Under a turned spelling a part moves to the
    /// hole it was written in, `x` of `0 < x` to the second hole of `x >
    /// 0`; under a filled one, to the outer or inner hole it came from;
    /// under a dropped identity element, into the operand's hole. A read-out
    /// leaves places as they are, as the tree a place is carried back to
    /// has that read-out made too (`Meeting::with_unfolded`). None under a
    /// map read as its rule or a fact in its other form, which put no part
    /// where a part was.
    pub fn place_before(
        &self,
        before: &Node,
        place: &[usize],
        ctx: &Context,
    ) -> Option<Vec<usize>> {
        let Some(rest) = place.strip_prefix(self.at.as_slice()) else {
            return Some(place.to_vec());
        };
        let Some((&k, tail)) = rest.split_first() else {
            return Some(place.to_vec());
        };
        let moved: Vec<usize> = match &self.rewrite {
            Rewrite::Turned { from } => {
                let turned = ctx.turned.get(from)?;
                vec![turned.places.get(k)? - 1]
            }
            Rewrite::Filled { .. } => {
                let Standard::Filled(filled) =
                    spelling_at_head(node_at(before, &self.at)?, ctx)?
                else {
                    return None;
                };
                match filled.places.get(k)? {
                    Source::Outer(n) => vec![n - 1],
                    Source::Inner(n) => vec![filled.hole - 1, n - 1],
                }
            }
            Rewrite::Dropped(dropped) => {
                let operand = 1 - dropped.hole;
                return Some([self.at.as_slice(), &[operand], rest].concat());
            }
            Rewrite::ReadOut(_) => return Some(place.to_vec()),
            Rewrite::MapApplied | Rewrite::MapOfValues | Rewrite::OtherForm(_) => {
                return None
            }
        };
        Some([self.at.as_slice(), &moved, tail].concat())
    }
}

/// How far a tree is put in standard form.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Form {
    /// Each spelling put in its standard one, a fact in its other form
    /// included, identity elements kept: what `standard` gives.
    Spelling,
    /// Each spelling put in its standard one and each identity element
    /// dropped, x + 0 read as x: what two trees are compared in.
    Full,
}

/// The tree in its standard form, every identity element dropped, with the
/// rewrites that put it there; None where it is in its standard form
/// already. Worked out once for each node and kept on it
/// (`Node::standard_cache`) for the context that asked; a context read from
/// other records works its own out each time.
pub fn standardized(node: &Node, ctx: &Context) -> Option<Arc<Standardized>> {
    put_standard(node, ctx, Form::Full)
}

/// `standardized`, each identity element kept: the tree in its standard
/// spelling alone (`Node::spelt_cache`).
pub fn spelt_standardized(node: &Node, ctx: &Context) -> Option<Arc<Standardized>> {
    put_standard(node, ctx, Form::Spelling)
}

/// Whether `a` and `b` are one statement, and not two a lemma or a
/// definition makes equivalent: spelt alike once each spelling is put in
/// its notation's standard order or filled (`Rewrite::Turned`,
/// `Rewrite::Filled`), which build one formula, and with the same facts
/// read in another form and the same maps applied. `n ≥ n` is `n ≤ n`;
/// `t ⊆ A` is not `t ∈ 𝒫A`, `R is between T and S` is not `R is between
/// S and T`, nor is a map applied to x its rule at x.
pub fn same_statement(a: &Node, b: &Node, ctx: &Context) -> bool {
    let spelt = |n: &Node| -> (Node, Vec<Rewrite>) {
        match spelt_standardized(n, ctx) {
            Some(s) => (
                s.node.clone(),
                s.notes
                    .iter()
                    .map(|r| r.rewrite.clone())
                    .filter(|r| {
                        !matches!(r, Rewrite::Turned { .. } | Rewrite::Filled { .. })
                    })
                    .collect(),
            ),
            None => (n.clone(), Vec::new()),
        }
    };
    let ((a, mut a_read), (b, mut b_read)) = (spelt(a), spelt(b));
    let key = |r: &Rewrite| format!("{r:?}");
    a_read.sort_by_key(key);
    b_read.sort_by_key(key);
    a.spelt_alike(&b) && a_read == b_read
}

/// The cache of `node` that holds its `form`.
fn cache_of(node: &Node, form: Form) -> &OnceLock<CachedStandard> {
    match form {
        Form::Spelling => node.spelt_cache(),
        Form::Full => node.standard_cache(),
    }
}

/// `node` in the standard form `form` names.
fn put_standard(node: &Node, ctx: &Context, form: Form) -> Option<Arc<Standardized>> {
    let cache = cache_of(node, form);
    if let Some(kept) = cache.get() {
        if kept.context == ctx.id {
            return kept.made.clone();
        }
        return standardized_here(node, ctx, form);
    }
    let made = standardized_here(node, ctx, form);
    if let Some(kept) = made.as_ref().map(|m| cache_of(&m.node, form)) {
        // The tree it is put in is standard in itself.
        let _ = kept.set(CachedStandard {
            context: ctx.id,
            made: None,
        });
    }
    let _ = cache.set(CachedStandard {
        context: ctx.id,
        made: made.clone(),
    });
    made
}

/// What a node is in its standard spelling, where it is another's.
enum Standard<'c> {
    Turned(&'c Turned),
    Filled(&'c Filled),
}

/// The spelling `node` is put in at its head, its parts as they stand;
/// None where its head is spelt the standard way.
fn spelling_at_head<'c>(node: &Node, ctx: &'c Context) -> Option<Standard<'c>> {
    let filled = ctx.filled.get(&node.spelling()).and_then(|all| {
        all.iter().find(|f| {
            node.children()
                .get(f.hole - 1)
                .is_some_and(|c| c.spelling() == f.inner)
        })
    });
    match filled {
        Some(f) => Some(Standard::Filled(f)),
        None => ctx
            .turned
            .get(&node.spelling())
            .filter(|t| t.places.len() == node.children().len())
            .map(Standard::Turned),
    }
}

/// `node` put in the spelling `here`, its parts as they stand, and the
/// rewrite that does it.
fn respelt_at_head(node: &Node, here: Standard<'_>) -> (Node, Rewrite) {
    let from = node.spelling();
    let children = &node.children();
    match here {
        Standard::Turned(t) => {
            let placed = t.places.iter().map(|&p| children[p - 1].clone()).collect();
            let made = Node::of(t.spelling, node.sort().clone(), placed);
            (made, Rewrite::Turned { from })
        }
        Standard::Filled(f) => {
            let inner = &children[f.hole - 1];
            let placed = f
                .places
                .iter()
                .map(|p| match *p {
                    Source::Outer(n) => children[n - 1].clone(),
                    Source::Inner(n) => inner.children()[n - 1].clone(),
                })
                .collect();
            let made = Node::of(f.standard, node.sort().clone(), placed);
            (made, Rewrite::Filled { from })
        }
    }
}

/// The identity element `node` holds at its head, x + 0 of an operation
/// whose identity is 0: what dropping it leaves, the operand, and the
/// rewrite that drops it. None where its head holds none.
fn identity_at_head(node: &Node, ctx: &Context) -> Option<(Node, Rewrite)> {
    let law = identity_of(node, ctx)?;
    let hole = *law.holes.iter().find(|&&h| law.is(&node.children()[h]))?;
    let dropped = Dropped {
        operation: node.notation_name().to_string(),
        literal: node.spelling().text().to_string(),
        hole,
        element: law.element.clone(),
        pattern: law.pattern,
    };
    Some((node.children()[1 - hole].clone(), Rewrite::Dropped(dropped)))
}

/// The fact `node` states in its standard form, where it writes the other
/// one (`rules::OTHER_FORMS`), with the form's row: `Z ∈ line HK` of "Z is
/// on line HK". The standard form holds every part the other does and the
/// set besides, `line HK`, which a substitution puts for. None where it
/// writes no other form.
pub fn in_standard_form(
    node: &Node,
    ctx: &Context,
) -> Option<(Node, &'static rules::SaidOtherwise)> {
    match other_form_at_head(node, ctx)? {
        (made, Rewrite::OtherForm(form)) => Some((made, form)),
        _ => None,
    }
}

/// `node` with its head in its standard form (`in_standard_form`): `X ∈
/// 𝒫A` of `X ⊆ A`, `P ∈ line AB` of "P is on line AB", `node` itself where
/// it writes no other form. A reader that asks what a sentence says of its
/// letter reads this, and so meets one spelling.
pub fn head_standard(node: &Node, ctx: &Context) -> Node {
    in_standard_form(node, ctx).map_or_else(|| node.clone(), |(standard, _)| standard)
}

/// The fact `node` states at its head in its standard form, where it
/// writes another (`Context::other_forms`), and the rewrite that reads it
/// so; None where it writes none.
fn other_form_at_head(node: &Node, ctx: &Context) -> Option<(Node, Rewrite)> {
    ctx.other_forms()
        .iter()
        .filter(|f| f.written.spelling() == node.spelling())
        .find_map(|f| {
            let mut put = Binding::new();
            fits_form(&f.written, node, f.letters, &mut put).then(|| {
                let made = substitute_apart(&f.standard, &put, ctx);
                (made, Rewrite::OtherForm(f.form))
            })
        })
}

/// `standardized`, worked out from the node's children's: each child put
/// in its form, then the node's head respelt and read in its standard form,
/// then its identity element dropped.
fn standardized_here(
    node: &Node,
    ctx: &Context,
    form: Form,
) -> Option<Arc<Standardized>> {
    let drops = form != Form::Spelling && !ctx.identities.is_empty();
    let forms = !ctx.other_forms().is_empty();
    if ctx.turned.is_empty() && ctx.filled.is_empty() && !drops && !forms {
        return None;
    }
    // A map applied to a value is its rule at the value, as the build reads
    // it (`applied_body`): the map sending y ∈ D to u(y), applied to x, is
    // u(x). That x is in D is the step's to say (`SYNTAX.md`, a map).
    if let Some(read) = map_applied(node, ctx) {
        let mut notes = vec![Rewritten {
            rewrite: Rewrite::MapApplied,
            at: Vec::new(),
        }];
        let made = match put_standard(&read, ctx, form) {
            Some(further) => {
                notes.extend(further.notes.iter().cloned());
                further.node.clone()
            }
            None => read,
        };
        return Some(Arc::new(Standardized { node: made, notes }));
    }
    let kids: Vec<Option<Arc<Standardized>>> = node
        .children()
        .iter()
        .map(|c| put_standard(c, ctx, form))
        .collect();
    // Each child's rewrites, at its place under this node, the first
    // child's first: a child's are made before the next child's.
    let mut notes = Vec::new();
    for (place, kid) in kids.iter().enumerate() {
        for note in kid.iter().flat_map(|k| &k.notes) {
            let mut at = vec![place];
            at.extend(&note.at);
            notes.push(Rewritten {
                rewrite: note.rewrite.clone(),
                at,
            });
        }
    }
    let mut made = match kids.iter().all(Option::is_none) {
        true => node.clone(),
        false => {
            let children = kids
                .iter()
                .zip(node.children())
                .map(|(k, c)| k.as_ref().map_or_else(|| c.clone(), |k| k.node.clone()))
                .collect();
            node.with_children(children)
        }
    };
    if let Some((read, at)) = values_at_head(&made, ctx) {
        notes.push(Rewritten {
            rewrite: Rewrite::MapOfValues,
            at: vec![at],
        });
        made = read;
    }
    if let Some(here) = spelling_at_head(&made, ctx) {
        let (respelt, rewrite) = respelt_at_head(&made, here);
        notes.push(Rewritten {
            rewrite,
            at: Vec::new(),
        });
        made = respelt;
    }
    if forms {
        if let Some((standard, rewrite)) = other_form_at_head(&made, ctx) {
            notes.push(Rewritten {
                rewrite,
                at: Vec::new(),
            });
            made = standard;
        }
    }
    if drops {
        if let Some((kept, rewrite)) = identity_at_head(&made, ctx) {
            notes.push(Rewritten {
                rewrite,
                at: Vec::new(),
            });
            made = kept;
        }
    }
    if notes.is_empty() {
        return None;
    }
    Some(Arc::new(Standardized { node: made, notes }))
}

/// `node` with the function it writes by its value read as s where it is
/// the map sending each whole number the notation takes it at to s(n)
/// (`Context::mapped`), and the function's place among the children. None
/// where the notation writes no function so, or the function is no such map,
/// as one over another set, whose values the notation asks for elsewhere.
fn values_at_head(node: &Node, ctx: &Context) -> Option<(Node, usize)> {
    let taken = values_taken(node, ctx)?;
    let map = node.children().get(taken.function)?;
    if map.notation() != MAP || map.children().get(1)?.spelling() != taken.over {
        return None;
    }
    let mut children = node.children().to_vec();
    children[taken.function] = map_of_values(map)?;
    Some((node.with_children(children), taken.function))
}

/// Where a notation writes a function by its values (`Context::mapped`),
/// and the numbers it takes it at.
struct ValuesTaken {
    /// The function's place among the children.
    function: usize,
    /// ℕ for a limit or a series from 1, ℕ₀ for a series from 0.
    over: Spelling,
}

/// What `node`'s notation takes a function's values at. None where it
/// writes no function so, or a series starts at another number.
fn values_taken(node: &Node, ctx: &Context) -> Option<ValuesTaken> {
    let place = ctx.mapped.get(&node.notation())?;
    let over = match place.from.map(|from| node.children().get(from)) {
        None => NATURALS,
        Some(from) => match (from?.notation(), from?.text().as_str()) {
            (NUMERAL, "1") => NATURALS,
            (NUMERAL, "0") => NATURALS0,
            _ => return None,
        },
    };
    Some(ValuesTaken {
        function: place.function,
        over,
    })
}

/// The map `read`, a define of one argument read out where `node` takes a
/// function's values at `like`'s set, over that set: r of `let r(n) = e, for
/// n ∈ ℕ₀` in `lim(n → ∞) r(n)` is n ∈ ℕ ↦ e there, as the limit asks r at
/// the n ∈ ℕ alone. None where the set is not the one `node` takes, or r's
/// own is no number system holding it.
fn map_where_taken(
    node: &Node,
    at: usize,
    read: &Node,
    like: &Node,
    ctx: &Context,
) -> Option<Node> {
    let taken = values_taken(node, ctx).filter(|t| t.function == at)?;
    let ((MAP, [letter, own, rule]), (MAP, [_, set, _])) = (
        (read.notation(), read.children()),
        (like.notation(), like.children()),
    ) else {
        return None;
    };
    let holds_it = SYSTEMS_IN_ORDER
        .iter()
        .skip_while(|s| **s != taken.over)
        .any(|s| *s == own.spelling());
    (set.spelling() == taken.over && holds_it)
        .then(|| read.with_children(vec![letter.clone(), set.clone(), rule.clone()]))
}

/// The number systems, each inside the next.
const SYSTEMS_IN_ORDER: [Spelling; 6] =
    [NATURALS, NATURALS0, INTEGERS, RATIONALS, REALS, COMPLEXES];

/// s of the map sending n ∈ D to s(n), where s holds no n; None for any
/// other map.
pub fn map_of_values(map: &Node) -> Option<Node> {
    let (MAP, [letter, _, rule]) = (map.notation(), map.children()) else {
        return None;
    };
    let (APPLICATION, [function, at]) = (rule.notation(), rule.children()) else {
        return None;
    };
    let values = letter.is_name()
        && at.is_name()
        && at.text() == letter.text()
        && !function.names().contains(letter.text().as_str());
    values.then(|| function.clone())
}

/// The notations of `Context::mapped`, from each notation's `maps` and the
/// holes its node holds.
fn mapped_places(notations: &[Notation]) -> FxIndexMap<NotationId, MappedPlace> {
    let mut out = FxIndexMap::default();
    for n in notations {
        let (Some(maps), Some(places)) = (n.maps, n.places.as_ref()) else {
            continue;
        };
        let at = |hole: usize| places.iter().position(|p| *p == hole);
        // The map sending t ∈ [a, b] to f(t) is not read as f, which may be
        // a function on more: an integral speaks of its function's domain.
        let from = match maps.runs {
            LetterRuns::Naturals => None,
            LetterRuns::From(from) => at(from),
            LetterRuns::Between { .. } => continue,
        };
        if let Some(function) = at(maps.formula) {
            out.insert(n.spelling().notation, MappedPlace { function, from });
        }
    }
    out
}

/// A map applied to a value, read as the map's rule with the value for the
/// letter it binds, and a map of several applied to as many values the same
/// way with each for its letter; None for anything else.
pub fn map_applied(node: &Node, ctx: &Context) -> Option<Node> {
    let applied = map_applied_parts(node)?;
    if !applied.letters.iter().all(|l| l.is_name()) {
        return None;
    }
    let binding: Binding = applied
        .letters
        .iter()
        .zip(applied.values)
        .map(|(l, v)| (l.text(), v.clone()))
        .collect();
    Some(substitute_apart(applied.rule, &binding, ctx))
}

/// A map applied to as many values as it names letters, or a map of two to
/// one pair, whose coordinates are the values: its letters, each with its
/// domain, its rule, and the values, in order.
struct MapApplied<'n> {
    letters: Vec<&'n Node>,
    domains: Vec<&'n Node>,
    rule: &'n Node,
    values: &'n [Node],
}

/// The parts of a map, of one argument or of several, applied to as many
/// values; None for anything else.
fn map_applied_parts(node: &Node) -> Option<MapApplied<'_>> {
    let (map, values) = node.children().split_first()?;
    let values = match (node.notation(), map.notation()) {
        (APPLICATION, MAP) | (APPLICATION_TO_SEVERAL, MAP_OF_SEVERAL) => values,
        (APPLICATION, MAP_OF_SEVERAL) => values_given(true, values)?,
        _ => return None,
    };
    let (rule, named) = map.children().split_last()?;
    if named.len() != 2 * values.len() {
        return None;
    }
    Some(MapApplied {
        letters: named.iter().step_by(2).collect(),
        domains: named.iter().skip(1).step_by(2).collect(),
        rule,
        values,
    })
}

/// A value a map is applied at, and the domain the map gives that value.
pub struct MapArgument {
    pub value: Node,
    pub domain: Node,
}

/// Each value a map applied in `node` is read at, with the domain the map
/// gives that value: one for a map, one for each argument of a map of
/// several. Empty for anything else.
pub fn map_arguments(node: &Node) -> Vec<MapArgument> {
    let Some(applied) = map_applied_parts(node) else {
        return Vec::new();
    };
    applied
        .values
        .iter()
        .zip(applied.domains)
        .map(|(value, domain)| MapArgument {
            value: value.clone(),
            domain: domain.clone(),
        })
        .collect()
}

/// The notations whose `metamath-syntax` is set.mm's `Fn`: what a define with a
/// parameter says of its function.
pub fn functions_on(records: &[Record]) -> IndexSet<String> {
    records
        .iter()
        .filter(|r| r.kind == RecordKind::Notation && str::trim(r.syntax()) == "wfn")
        .map(|r| r.name.clone())
        .collect()
}

/// The notations whose `metamath-syntax` is set.mm's `csu`, a sum over some range.
pub fn sums(records: &[Record]) -> IndexSet<String> {
    records
        .iter()
        .filter(|r| {
            r.kind == RecordKind::Notation && str::trim(r.syntax()).starts_with("csu ")
        })
        .map(|r| r.name.clone())
        .collect()
}

/// The notations saying there is something: the first word of their
/// `metamath-syntax` is `wrex`, once or nested, over whatever set.
pub fn existences(records: &[Record]) -> IndexSet<String> {
    targeting(records, "wrex")
}

/// The notations joining two claims by "and": the first word of their
/// `metamath-syntax` is `wa`.
pub fn conjunctions(records: &[Record]) -> IndexSet<String> {
    targeting(records, "wa")
}

/// The notations whose `metamath-syntax` has `label` for its first word, as
/// "wa, …" may say more after the label.
fn targeting(records: &[Record], label: &str) -> IndexSet<String> {
    let first_word = |r: &Record| -> String {
        str::trim(r.syntax())
            .chars()
            .take_while(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || *c == '-')
            .collect()
    };
    records
        .iter()
        .filter(|r| r.kind == RecordKind::Notation && first_word(r) == label)
        .map(|r| r.name.clone())
        .collect()
}

/// The notations saying something of everything: their `metamath-syntax` is
/// `wral`, once or nested, over whatever set, or `wal`, over no set.
pub fn universals(records: &[Record]) -> IndexSet<String> {
    records
        .iter()
        .filter(|r| {
            let metamath = str::trim(r.syntax());
            r.kind == RecordKind::Notation
                && (metamath.starts_with("wral") || metamath.starts_with("wal"))
        })
        .map(|r| r.name.clone())
        .collect()
}

/// A claim whose notation says its parts stand in no order (`commutes any
/// order`), read in each order of its parts; any other claim as it stands.
/// The ways b's parts may stand against a's: as written, and turned round
/// where a is an equation. Where a's notation is unordered its parts are
/// paired in any order instead (`fit_in_any_order`, `parts_related`).
fn orders(a: &Node, b: &Node, ctx: &Context) -> Vec<Vec<Node>> {
    order_places(a, b, ctx)
        .iter()
        .map(|places| places.iter().map(|&k| b.children()[k].clone()).collect())
        .collect()
}

/// `orders` as places: for each way, the place in b of the part against
/// each of a's, in a's order.
fn order_places(a: &Node, b: &Node, ctx: &Context) -> Vec<Vec<usize>> {
    let written: Vec<usize> = (0..b.children().len()).collect();
    if ctx.equations.contains(&a.notation()) && b.children().len() == 2 {
        return vec![written, vec![1, 0]];
    }
    if let Some(&UnorderedHoles { one: i, other: j }) =
        ctx.unordered_pairs.get(&a.notation())
    {
        if i.max(j) < b.children().len() {
            let mut turned = written.clone();
            turned.swap(i, j);
            return vec![written, turned];
        }
    }
    vec![written]
}

/// Bind the pattern's variables so that it becomes the ground tree.
///
/// Returns the binding, or None where the pattern does not fit. The
/// pattern is fitted in its standard spelling (`standard`), and the ground
/// is read in its standard spelling at each node it is fitted at
/// (`spelt_head`), so an item's `X ∈ 𝒫A` fits a line's `X ⊆ A`, and what a
/// variable is bound to is the ground's part as written. Two trees
/// are compared up to the letters they bind and the order of an equation's
/// sides (`alike`), and a binder of the pattern's may take the ground's
/// letter (`bound_as`). Where `ctx` is a `Reading` with defines, a define
/// is read out where the pattern asks for what it names.
pub fn match_tree<'c>(
    pattern: &Node,
    ground: &Node,
    binding: &Binding,
    variables: &BTreeSet<String>,
    sites: &IndexSet<NodeId>,
    ctx: impl Into<Reading<'c>>,
) -> Option<Binding> {
    let ctx = ctx.into();
    let (pattern, ground) = (&standard(pattern, &ctx), &spelt_head(ground, &ctx));
    // Most matches are refused at the root, by a notation that differs, and
    // the binding is copied only for one that is not.
    if refused_at_root(pattern, ground, binding, variables, ctx) {
        return None;
    }
    let mut out = binding.clone();
    fit(pattern, ground, &mut out, variables, sites, ctx).then_some(out)
}

/// The pattern is one of the variables being bound.
fn is_variable(pattern: &Node, variables: &BTreeSet<String>) -> bool {
    pattern.is_name() && variables.contains(pattern.text().as_str())
}

/// The pattern applies a property or function that is one of the variables.
fn applies_variable(
    pattern: &Node,
    variables: &BTreeSet<String>,
    ctx: &Context,
) -> bool {
    ctx.props.contains_key(&pattern.notation())
        && pattern.children().len() == 2
        && pattern.children()[0].is_name()
        && variables.contains(pattern.children()[0].text().as_str())
}

/// The two nodes differ in what they are, so no binding makes one the other.
fn differs(pattern: &Node, ground: &Node) -> bool {
    pattern.notation() != ground.notation()
        || pattern.text() != ground.text()
        || pattern.children().len() != ground.children().len()
}

/// `fit` would give back false at the root without copying the binding.
fn refused_at_root(
    pattern: &Node,
    ground: &Node,
    binding: &Binding,
    variables: &BTreeSet<String>,
    ctx: Reading<'_>,
) -> bool {
    !is_variable(pattern, variables)
        && !applies_variable(pattern, variables, &ctx)
        && differs(pattern, ground)
        && !holds_identity(pattern, binding, variables, &ctx)
        && identity_kept(ground, ctx).is_none()
        && !unfoldable(ground, ctx)
}

/// Whether a pattern's operation holds its identity element in a hole:
/// written there, or a variable there the binding holds as it.
fn holds_identity(
    pattern: &Node,
    binding: &Binding,
    variables: &BTreeSet<String>,
    ctx: &Context,
) -> bool {
    identity_of(pattern, ctx).is_some_and(|law| {
        law.holes.iter().any(|&hole| {
            let unit = &pattern.children()[hole];
            law.is(unit)
                || (is_variable(unit, variables)
                    && binding.get(&unit.text()).is_some_and(|b| law.is(b)))
        })
    })
}

/// The identity element of the operation a node applies, where it has one
/// and two holes.
fn identity_of<'c>(node: &Node, ctx: &'c Context) -> Option<&'c IdentityElement> {
    law_of(node, &ctx.identities)
}

/// `identity_of`, from the laws `laws`.
fn law_of<'l>(node: &Node, laws: &'l IdentityLaws) -> Option<&'l IdentityElement> {
    if node.children().len() != 2 {
        return None;
    }
    laws.get(&node.spelling())
}

/// Every binding under which the pattern fits the ground, each once: what
/// `match_tree` gives back, and the others it would have found had it gone
/// on. A listing whose elements stand in any order, or an equation, inside
/// a claim may fit more than one way, and which way is the citation is
/// decided by the rest of the claim and by the cited lines: `{a, b} ⊆ S`
/// against `{v, w} ⊆ S` with a := v and with a := w.
pub fn match_every_way<'c>(
    pattern: &Node,
    ground: &Node,
    binding: &Binding,
    variables: &BTreeSet<String>,
    sites: &IndexSet<NodeId>,
    ctx: impl Into<Reading<'c>>,
) -> Vec<Binding> {
    let ctx = ctx.into();
    let (pattern, ground) = (&standard(pattern, &ctx), &spelt_head(ground, &ctx));
    let mut found: Vec<Binding> = Vec::new();
    if refused_at_root(pattern, ground, binding, variables, ctx) {
        return found;
    }
    let mut keys: Vec<Vec<(Symbol, ByShape)>> = Vec::new();
    let mut out = binding.clone();
    let mut keep = |b: &mut Binding| {
        let key: Vec<(Symbol, ByShape)> =
            b.iter().map(|(k, v)| (*k, v.by_shape())).collect();
        if !keys.contains(&key) {
            keys.push(key);
            found.push(b.clone());
        }
        false
    };
    fit_each(pattern, ground, &mut out, variables, sites, ctx, &mut keep);
    found
}

/// What is done with a binding under which a pattern fits: true ends the
/// search with it, false asks for the next way the pattern fits.
type Then<'t> = dyn FnMut(&mut Binding) -> bool + 't;

/// `match_tree` into one binding, growing it in place: the first way the
/// pattern fits.
fn fit(
    pattern: &Node,
    ground: &Node,
    binding: &mut Binding,
    variables: &BTreeSet<String>,
    sites: &IndexSet<NodeId>,
    ctx: Reading<'_>,
) -> bool {
    fit_each(pattern, ground, binding, variables, sites, ctx, &mut |_| {
        true
    })
}

/// Each way the pattern fits the ground, handed to `then` in turn until it
/// gives back true.
///
/// Matching only ever adds a variable the binding does not have, and adds it
/// at the end, so an attempt that fails is undone by cutting the binding
/// back to the length it had before; a value it puts in place of one the
/// variable has, a define's name for what it reads out to, it puts back
/// where the attempt fails. Copying the binding at every node of
/// every attempt instead measured at a quarter of a check. When this gives
/// back false, the binding is as it was.
fn fit_each(
    pattern: &Node,
    ground: &Node,
    binding: &mut Binding,
    variables: &BTreeSet<String>,
    sites: &IndexSet<NodeId>,
    ctx: Reading<'_>,
    then: &mut Then,
) -> bool {
    let before = binding.len();
    if is_variable(pattern, variables) {
        if let Some(seen) = binding.get(&pattern.text()).cloned() {
            if captured(pattern.text(), &seen, ctx) {
                return false;
            }
            let none = IndexMap::new();
            let Some(met) = alike_how(&seen, ground, ctx, &none, &none) else {
                return false;
            };
            // A rule standing alone, met again as the name of a define that
            // reads out to it, is that define: g of g(x) = f(x) for x ∈ L,
            // met first as x ↦ f(x), is f on L, a domain the rule alone
            // does not have. Any other value is kept as it was first met.
            let named = seen.notation() == PROPERTY_OF
                && ground.is_name()
                && met.reads_out_define()
                && met.read_outs().all(|r| r.tree == Tree::Second);
            if !named {
                return then(binding);
            }
            binding.insert(pattern.text(), ground.clone());
            if then(binding) {
                return true;
            }
            binding.insert(pattern.text(), seen);
            return false;
        }
        let value = value_outside(ground, ctx);
        if captured(pattern.text(), &value, ctx) {
            return false;
        }
        binding.insert(pattern.text(), value);
        return then_kept(true, before, binding, then);
    }
    if applies_variable(pattern, variables, &ctx) {
        let applied = pattern.children()[0].text();
        if binding
            .get(&applied)
            .is_some_and(|seen| captured(applied, seen, ctx))
        {
            return false;
        }
        // A value read off here is held to the same as one met before.
        let then = &mut |b: &mut Binding| {
            !b.get(&applied)
                .is_some_and(|value| captured(applied, value, ctx))
                && then(b)
        };
        if ctx.props.get(&pattern.notation()).map(String::as_str) != Some("function") {
            let fits = property(pattern, ground, binding, sites, ctx);
            return then_kept(fits, before, binding, then);
        }
        // A rule or a map filled in is matched in the pattern's place, but
        // not one that names the page's letter of the pattern's
        // (`names_its_letter`).
        let own = names_its_letter(pattern, binding, &ctx);
        if let Some(filled) =
            rule_at_open_argument(pattern, binding, variables, ctx).filter(|_| !own)
        {
            return fit_each(&filled, ground, binding, variables, sites, ctx, then);
        }
        if argument_open(pattern, binding, variables, &ctx) {
            if let Some(filled) =
                map_at_argument(pattern, binding, ctx).filter(|_| !own)
            {
                return fit_each(&filled, ground, binding, variables, sites, ctx, then);
            }
        } else if let Some(fits) = map_at_read_argument(pattern, ground, binding, ctx) {
            return then_kept(fits, before, binding, then);
        }
        if let Some(fits) = family(pattern, ground, binding, variables, sites, ctx) {
            return then_kept(fits, before, binding, then);
        }
        if let Some(rule) = applied_as_rule(pattern, ground, binding, sites, &ctx) {
            // t is first the function the ground applies, and then the rule
            // that applies it: f stands for t only where the item's other
            // mentions of t say f's domain, and a product over a part of
            // that domain takes the rule x ↦ f(x) over the part.
            if fit_structure(pattern, ground, binding, variables, sites, ctx, then) {
                return true;
            }
            binding.insert(pattern.children()[0].text(), rule);
            return then_kept(true, before, binding, then);
        }
    }
    if let Some(respelt) = rule_over(pattern, ground, variables, &ctx) {
        return fit_structure(&respelt, ground, binding, variables, sites, ctx, then);
    }
    let ground = &spelt_head(ground, &ctx);
    if let Some(rest) = values_met(pattern, ground, binding, variables, ctx) {
        return fit_structure(
            &rest.pattern,
            &rest.ground,
            binding,
            variables,
            sites,
            ctx,
            then,
        );
    }
    fit_structure(pattern, ground, binding, variables, sites, ctx, then)
}

/// A pattern and its ground, the function each writes by its value met
/// already and a numeral in its place in both (`values_met`).
struct ValuesMet {
    pattern: Node,
    ground: Node,
}

/// What is left to fit of a pattern writing a letter of the item by its
/// value, `lim(n → ∞) x(n) = L` with x bound already to a map, once the
/// map and the function the ground writes there have met as that notation
/// reads the two (`values_at_head`): the map sending n ∈ ℕ to s(n) meets s
/// there, and nowhere else. None where neither is read so, or the two do
/// not meet, and the parts are fitted as they stand.
fn values_met(
    pattern: &Node,
    ground: &Node,
    binding: &Binding,
    variables: &BTreeSet<String>,
    ctx: Reading<'_>,
) -> Option<ValuesMet> {
    let place = ctx.mapped.get(&pattern.notation())?;
    if pattern.spelling() != ground.spelling() {
        return None;
    }
    let written = pattern.children().get(place.function)?;
    if !is_variable(written, variables) {
        return None;
    }
    let with = |node: &Node, function: Node| {
        let mut children = node.children().to_vec();
        children[place.function] = function;
        node.with_children(children)
    };
    let stands = with(pattern, binding.get(&written.text())?.clone());
    let read = values_at_head(&stands, &ctx);
    let ground_read = values_at_head(ground, &ctx);
    if read.is_none() && ground_read.is_none() {
        return None;
    }
    let ours = read.map_or(stands, |(node, _)| node);
    let theirs = ground_read.map_or_else(|| ground.clone(), |(node, _)| node);
    alike_top(
        &ours.children()[place.function],
        &theirs.children()[place.function],
        ctx,
    )
    .then(|| ValuesMet {
        pattern: with(pattern, Node::numeral("0")),
        ground: with(ground, Node::numeral("0")),
    })
}

/// What a letter of the item stands for where it meets `ground`: the page's
/// term as written, but a map applied to a letter bound above it, h(x) under
/// "for all x ∈ D" with h the map sending x ∈ D to C, is the map's rule
/// there, C, where the rule names no such letter. The item's letter stands
/// outside the binder, where x is nothing.
fn value_outside(ground: &Node, ctx: Reading<'_>) -> Node {
    ctx.bound
        .filter(|above| above.named_in(ground, &ctx))
        .and_then(|above| {
            map_applied(ground, &ctx).filter(|rule| !above.named_in(rule, &ctx))
        })
        .unwrap_or_else(|| ground.clone())
}

/// Whether `value`, which the item's letter `letter` stands for, names a
/// letter the ground binds above the place being matched. The value is said
/// outside that binder, where the letter is another thing or nothing: p of
/// "there is j ∈ ℤ with p < j" is not i against "there is i ∈ ℤ with i < i".
/// A letter the pattern's own binder binds stands for the ground's there.
fn captured(letter: Symbol, value: &Node, ctx: Reading<'_>) -> bool {
    ctx.bound.is_some_and(|above| {
        !above.binds_in_pattern(letter) && above.named_in(value, &ctx)
    })
}

/// t(u) where t is bound already to a rule and u holds a letter of the item
/// still to be bound: the rule with u, as the pattern writes it, in its
/// hole. Matching that binds u's letters, as they would be bound with t
/// written out: `product-reindex` at ∏(x ∈ L) f(x), with t the rule z ↦ z,
/// meets t(g(y)) as g(y), whose g is then the rule x ↦ f(x). The pattern's
/// own u is put in, not a copy read through the binding, so that what is
/// under a binder there is still known to be. None where t is bound to no
/// rule or u has no such letter.
fn rule_at_open_argument(
    pattern: &Node,
    binding: &Binding,
    variables: &BTreeSet<String>,
    ctx: Reading<'_>,
) -> Option<Node> {
    let stands = &value_read(binding.get(&pattern.children()[0].text())?, ctx);
    let [arg] = &pattern.children()[1..] else {
        return None;
    };
    let open = free_names(arg, &ctx.binders)
        .into_iter()
        .any(|n| variables.contains(&n) && !binding.contains_key(&Symbol::of(&n)));
    if stands.notation() != PROPERTY_OF || !open {
        return None;
    }
    let mut put = Binding::new();
    put.insert(stands.text(), arg.clone());
    Some(substitute_apart(&stands.children()[0], &put, &ctx))
}

/// t(u) where t is bound already to a map: the map's rule with u, as the
/// pattern writes it, for the letter it binds (`map_applied`): L'Hôpital's
/// f(x)/g(x), with f the map sending y ∈ D to u(y), is u(x)/g(x). None
/// where t is bound to no map.
fn map_at_argument(
    pattern: &Node,
    binding: &Binding,
    ctx: Reading<'_>,
) -> Option<Node> {
    let stands = value_read(binding.get(&pattern.children()[0].text())?, ctx);
    let mut children = vec![stands];
    children.extend(pattern.children()[1..].iter().cloned());
    map_applied(
        &Node::of(pattern.spelling(), pattern.sort().clone(), children),
        &ctx,
    )
}

/// Whether what the pattern applies its function letter to holds a letter of
/// the item still to be bound.
fn argument_open(
    pattern: &Node,
    binding: &Binding,
    variables: &BTreeSet<String>,
    ctx: &Context,
) -> bool {
    pattern.children()[1..].iter().any(|arg| {
        free_names(arg, &ctx.binders)
            .into_iter()
            .any(|n| variables.contains(&n) && !binding.contains_key(&Symbol::of(&n)))
    })
}

/// t(u) where t is bound to a map and u holds no letter still to be bound
/// (`argument_open`): the map's rule at u, read through the binding, is the
/// page's own term, compared with the ground as written. A letter in it is
/// the page's whatever the item's letters are named: `continuous-bounded`'s
/// f(x), with f the map sending y ∈ [c, d] to f(y), is the page's f(x), and
/// `continuous-on`'s f(x), with f the map sending y ∈ C to D, is the page's
/// D and not the item's. None where t is bound to no map.
fn map_at_read_argument(
    pattern: &Node,
    ground: &Node,
    binding: &Binding,
    ctx: Reading<'_>,
) -> Option<bool> {
    let stands = value_read(binding.get(&pattern.children()[0].text())?, ctx);
    let args = &pattern.children()[1..];
    let mut children = vec![stands];
    children.extend(args.iter().map(|arg| read_at(arg, binding, &ctx)));
    let applied = Node::of(pattern.spelling(), pattern.sort().clone(), children);
    let filled = map_applied(&applied, &ctx)?;
    Some(alike_top(&filled, &spelt_head(ground, &ctx), ctx))
}

/// The rule `x ↦ g(x)` a function letter t of the pattern may stand for at
/// `t(x)` under a binder of x, where the ground applies a function of the
/// page, g, to the same x: the other way `family` leaves to the written
/// match, which makes t g itself. None where t is bound already, x is not
/// a letter a binder binds there, or the ground is no such application.
fn applied_as_rule(
    pattern: &Node,
    ground: &Node,
    binding: &Binding,
    sites: &IndexSet<NodeId>,
    ctx: &Context,
) -> Option<Node> {
    let name = &pattern.children()[0].text();
    let arg = read_at(&pattern.children()[1], binding, ctx);
    let plain = ground.notation() == pattern.notation()
        && ground.children().len() == 2
        && ground.children()[1].spelt_alike(&arg);
    (plain
        && !binding.contains_key(name)
        && sites.contains(&pattern.id())
        && arg.is_name())
    .then(|| Node::property(&arg.text(), ground.clone()))
}

/// The ground written in the pattern's spelling, where the ground is the
/// standard form of that spelling holding another in one hole and the
/// pattern holds something else there: `∏(k = 2 to n) k` read as
/// `∏(k ∈ {2, …, n}) k` for a pattern `∏(x ∈ X) x`, so that X is bound to
/// the range. None where the pattern's spelling is the ground's, or the
/// ground is no such standard form.
fn unfilled(pattern: &Node, ground: &Node, ctx: &Context) -> Option<Node> {
    if pattern.spelling() == ground.spelling() {
        return None;
    }
    let f = ctx.filled.get(&pattern.spelling())?.iter().find(|f| {
        f.standard == ground.spelling() && f.places.len() == ground.children().len()
    })?;
    let held = pattern.children().get(f.hole - 1)?;
    if held.spelling() == f.inner {
        return None;
    }
    let from = |wanted: Source| {
        f.places
            .iter()
            .position(|&p| p == wanted)
            .map(|at| ground.children()[at].clone())
    };
    let inner_holes = f
        .places
        .iter()
        .filter_map(|p| match p {
            Source::Inner(n) => Some(*n),
            Source::Outer(_) => None,
        })
        .max()?;
    let inner_children: Vec<Node> = (1..=inner_holes)
        .map(|n| from(Source::Inner(n)))
        .collect::<Option<Vec<Node>>>()?;
    let inner = Node::of(f.inner, held.sort().clone(), inner_children);
    let mut children = Vec::new();
    for n in 1..=pattern.children().len() {
        if n == f.hole {
            children.push(inner.clone());
        } else {
            children.push(from(Source::Outer(n))?);
        }
    }
    Some(Node::of(
        pattern.spelling(),
        ground.sort().clone(),
        children,
    ))
}

/// Each way the pattern fits the ground part by part, as `fit_each` does
/// once a variable at the root has had its turn, handed to `then` in turn.
fn fit_structure(
    pattern: &Node,
    ground: &Node,
    binding: &mut Binding,
    variables: &BTreeSet<String>,
    sites: &IndexSet<NodeId>,
    ctx: Reading<'_>,
    then: &mut Then,
) -> bool {
    // A product over a set whose set is still to be bound meets a product
    // from a to b as the product over {a, …, b}, the form it is the
    // standard of (`Context::filled`).
    if let Some(open) = unfilled(pattern, ground, &ctx) {
        return fit_structure(pattern, &open, binding, variables, sites, ctx, then);
    }
    // Whether the pattern fitted as written, its parts against the ground's,
    // in some way.
    let mut written = false;
    if !differs(pattern, ground) {
        let BoundAs { pattern, own } =
            bound_as(pattern, ground, binding, variables, &ctx);
        let mut inside = Cow::Borrowed(variables);
        for letter in &own {
            inside.to_mut().remove(letter.as_str());
        }
        let variables = &*inside;
        // The letters a binder binds are paired before what it binds them
        // over, wherever the notation writes them: ∫(a to x) f(t) dt names
        // its letter last, and f(t) read before t is paired would make f
        // a function of a letter it does not mention.
        let held = ctx.held_body(pattern.notation()).held_of(&pattern);
        let mut first: Vec<usize> = held.clone();
        // A part holding an occurrence that decides what a function letter
        // stands for is paired before the parts that only check it:
        // t(k + 1) − t(k) reads t off t(k), wherever t(k) is written.
        let rest: Vec<usize> = (0..pattern.children().len())
            .filter(|i| !held.contains(i))
            .collect();
        let (deciding, checking): (Vec<usize>, Vec<usize>) = rest
            .into_iter()
            .partition(|&i| holds_site(&pattern.children()[i], sites));
        first.extend(deciding);
        first.extend(checking);
        let above = BoundAbove {
            letters: held.iter().map(|&i| ground.children()[i].text()).collect(),
            pattern: held.iter().map(|&i| pattern.children()[i].text()).collect(),
            outer: ctx.bound,
        };
        let ctx = match held.is_empty() {
            true => ctx,
            false => Reading {
                bound: Some(&above),
                ..ctx
            },
        };
        let mut marked = |b: &mut Binding| {
            written = true;
            then(b)
        };
        if ctx.unordered.contains(&pattern.notation()) {
            let mut pairing = Pairing {
                pattern: pattern.children(),
                ground: ground.children(),
                order: &first,
                taken: vec![false; ground.children().len()],
            };
            if fit_in_any_order(
                &mut pairing,
                0,
                binding,
                variables,
                sites,
                ctx,
                &mut marked,
            ) {
                return true;
            }
        } else {
            for children in orders(&pattern, ground, &ctx) {
                let parts = Parts {
                    pattern: pattern.children(),
                    ground: &children,
                    order: &first,
                };
                if fit_parts(&parts, 0, binding, variables, sites, ctx, &mut marked) {
                    return true;
                }
            }
        }
    }
    if written {
        // A function letter applied meets a define applied both as written,
        // F := f, and read out, where the item's other mentions of F ask for
        // what f is: f(x) with f(x) := F(x) is F(x), whose F is the page's.
        // The way as written is offered first.
        if let (true, Some(deeper), Some((read, _))) = (
            applies_variable(pattern, variables, &ctx),
            ctx.deeper(),
            unfold_head(ground, ctx),
        ) {
            return fit_each(pattern, &read, binding, variables, sites, deeper, then);
        }
        return false;
    }
    // x + 0 is x wherever it stands (`Context::identities`), and is read so
    // where the pattern's head and the ground's differ: the pattern's
    // element, else the ground's. Where they are one, they are fitted part
    // by part, as written, and a variable binds an element where it stands:
    // b of a + b is 0 against x + 0.
    if differs(pattern, ground) {
        if without_identity(pattern, ground, binding, variables, sites, ctx, then) {
            return true;
        }
        if let Some(kept) = identity_kept(ground, ctx) {
            if fit_each(pattern, &kept, binding, variables, sites, ctx, then) {
                return true;
            }
        }
    }
    // A define the pattern asks for what it names is read out there, and
    // only there: the ground's head, else a part whose reading respells
    // the ground (`Reading`). A variable of the pattern binds the ground as
    // written, so what no structure asks for keeps the page's spelling.
    let Some(deeper) = ctx.deeper() else {
        return false;
    };
    if let Some((read, _)) = unfold_head_against(ground, Some(pattern), ctx) {
        return fit_each(pattern, &read, binding, variables, sites, deeper, then);
    }
    match parts_unfolded(ground, Some(pattern), ctx) {
        Some((read, _)) => {
            fit_each(pattern, &read, binding, variables, sites, deeper, then)
        }
        None => false,
    }
}

/// `then` of a binding a fit that takes one way only left, where it fitted;
/// the binding cut back to `before` where it did not, or `then` asked on.
fn then_kept(
    fitted: bool,
    before: usize,
    binding: &mut Binding,
    then: &mut Then,
) -> bool {
    if fitted && then(binding) {
        return true;
    }
    binding.truncate(before);
    false
}

/// A pattern's parts each against the ground's part in the same place, in
/// the order they are paired (`fit_each`'s).
struct Parts<'n> {
    pattern: &'n [Node],
    ground: &'n [Node],
    /// The parts by place, in the order they are paired.
    order: &'n [usize],
}

/// `fit_each` of the parts from `at` on in `parts.order`, every way each
/// fits handed on to the parts after it, and `then` asked of each way they
/// all fit. When this gives back false, the binding is as it was.
fn fit_parts(
    parts: &Parts,
    at: usize,
    binding: &mut Binding,
    variables: &BTreeSet<String>,
    sites: &IndexSet<NodeId>,
    ctx: Reading<'_>,
    then: &mut Then,
) -> bool {
    let Some(&i) = parts.order.get(at) else {
        return then(binding);
    };
    fit_each(
        &parts.pattern[i],
        &parts.ground[i],
        binding,
        variables,
        sites,
        ctx,
        &mut |b| fit_parts(parts, at + 1, b, variables, sites, ctx, then),
    )
}

/// A pattern's parts being paired with the ground's where the notation
/// says they stand in any order: the pattern's parts in the order they are
/// paired (`fit`'s), and which of the ground's parts are taken.
struct Pairing<'n> {
    pattern: &'n [Node],
    ground: &'n [Node],
    /// The pattern's parts by place, in the order they are paired.
    order: &'n [usize],
    /// Whether the ground's part at each place is paired already.
    taken: Vec<bool>,
}

/// `fit_each` of the pattern's parts from `at` on in `pairing.order`, each
/// with one of the ground's parts not yet taken, and `then` asked of each
/// pairing that fits whole. A part is tried against each ground part in
/// turn and the rest paired after it, so the orders tried are only those
/// whose first parts fit, and a list of any length is not written out in
/// every order. When this gives back false, the binding is as it was.
fn fit_in_any_order(
    pairing: &mut Pairing,
    at: usize,
    binding: &mut Binding,
    variables: &BTreeSet<String>,
    sites: &IndexSet<NodeId>,
    ctx: Reading<'_>,
    then: &mut Then,
) -> bool {
    let Some(&part) = pairing.order.get(at) else {
        return then(binding);
    };
    let (pattern, ground) = (pairing.pattern, pairing.ground);
    for (place, against) in ground.iter().enumerate() {
        if pairing.taken[place] {
            continue;
        }
        pairing.taken[place] = true;
        let done = fit_each(
            &pattern[part],
            against,
            binding,
            variables,
            sites,
            ctx,
            &mut |b| fit_in_any_order(pairing, at + 1, b, variables, sites, ctx, then),
        );
        if done {
            return true;
        }
        pairing.taken[place] = false;
    }
    false
}

/// Whether each of `a`'s parts is paired with one of `b`'s, every one of
/// `b`'s used once, where `related` says which two may pair: a matching
/// found by augmenting paths, so that a listing of any length is compared
/// in every order without each order written out.
fn paired_in_some_order(
    whole: &Node,
    a: &[Node],
    b: &[Node],
    related: &dyn Fn(&Node, &Node) -> Option<Meeting>,
) -> Option<Meeting> {
    if a.len() != b.len() {
        return None;
    }
    let met: Vec<Vec<Option<Meeting>>> = a
        .iter()
        .map(|x| b.iter().map(|y| related(x, y)).collect())
        .collect();
    // Each part in its own place where that pairs them: {2, 3, 2} meets
    // itself as written, not with its two 2s crossed.
    let in_place: Option<Vec<Meeting>> =
        (0..a.len()).map(|i| met[i][i].clone()).collect();
    if let Some(in_place) = in_place {
        return Some(
            in_place
                .into_iter()
                .enumerate()
                .map(|(i, m)| m.under(i, i))
                .fold(Meeting::default(), Meeting::with),
        );
    }
    let pairs: Vec<Vec<bool>> = met
        .iter()
        .map(|row| row.iter().map(Option::is_some).collect())
        .collect();
    let mut partner: Vec<Option<usize>> = vec![None; b.len()];
    if !(0..a.len())
        .all(|i| augmented(i, &pairs, &mut partner, &mut vec![false; b.len()]))
    {
        return None;
    }
    let mut out = Meeting::default();
    let mut order = Vec::new();
    for (j, i) in partner.iter().enumerate() {
        let i = (*i)?;
        out.permuted |= i != j;
        order.push(i);
        out = out.with(met[i][j].clone()?.under(i, j));
    }
    if out.permuted {
        out.flips.push(Flip {
            notation: whole.notation_name().to_string(),
            at: Vec::new(),
            order,
            term: whole.clone(),
        });
    }
    Some(out)
}

/// Whether `a`'s part `i` is given a partner, taking a free one of `b`'s
/// it may pair with or moving the part that holds one to another
/// (`paired_in_some_order`).
fn augmented(
    i: usize,
    pairs: &[Vec<bool>],
    partner: &mut [Option<usize>],
    seen: &mut [bool],
) -> bool {
    for j in 0..pairs[i].len() {
        if !pairs[i][j] || seen[j] {
            continue;
        }
        seen[j] = true;
        if partner[j].is_none_or(|k| augmented(k, pairs, partner, seen)) {
            partner[j] = Some(i);
            return true;
        }
    }
    false
}

/// Whether each of a's parts is `related` to the part of b's that stands
/// against it (`orders`), or, where a's notation says its parts stand in
/// any order, to one of b's parts each.
fn parts_related(
    a: &Node,
    b: &Node,
    ctx: &Context,
    related: &dyn Fn(&Node, &Node) -> bool,
) -> bool {
    parts_related_how(a, b, ctx, &|x, y| related(x, y).then(Meeting::default)).is_some()
}

/// `parts_related`, with how the parts met: each pair's meeting, the parts
/// taken the other way round where the second of `orders` paired them, and
/// paired out of order where an unordered notation's matching did.
fn parts_related_how(
    a: &Node,
    b: &Node,
    ctx: &Context,
    related: &dyn Fn(&Node, &Node) -> Option<Meeting>,
) -> Option<Meeting> {
    if ctx.unordered.contains(&a.notation()) {
        return paired_in_some_order(a, a.children(), b.children(), related);
    }
    order_places(a, b, ctx)
        .iter()
        .enumerate()
        .find_map(|(way, places)| {
            let mut out = Meeting {
                turned: way > 0,
                turns: match way > 0 && ctx.equations.contains(&a.notation()) {
                    true => vec![Vec::new()],
                    false => Vec::new(),
                },
                ..Meeting::default()
            };
            for (k, (x, &at)) in a.children().iter().zip(places.iter()).enumerate() {
                out = out.with(related(x, &b.children()[at])?.under(k, at));
            }
            // Two holes of a notation that stands in no order in those two
            // only, taken the other way round.
            if let (true, Some(&UnorderedHoles { one: i, other: j })) =
                (way > 0, ctx.unordered_pairs.get(&a.notation()))
            {
                let mut order: Vec<usize> = (0..a.children().len()).collect();
                order.swap(i, j);
                out.flips.push(Flip {
                    notation: a.notation_name().to_string(),
                    at: Vec::new(),
                    order,
                    term: a.clone(),
                });
            }
            Some(out)
        })
}

/// Whether one of `sites`, the occurrences that may decide a property or
/// function (`binding_sites`), stands in `node`.
fn holds_site(node: &Node, sites: &IndexSet<NodeId>) -> bool {
    !sites.is_empty()
        && (sites.contains(&node.id())
            || node.children().iter().any(|c| holds_site(c, sites)))
}

/// A pattern's operation read with its identity element in one hole, the
/// other hole matched against the ground: a + c against 1 with a := 0.
fn without_identity(
    pattern: &Node,
    ground: &Node,
    binding: &mut Binding,
    variables: &BTreeSet<String>,
    sites: &IndexSet<NodeId>,
    ctx: Reading<'_>,
    then: &mut Then,
) -> bool {
    let Some(law) = identity_of(pattern, ctx.ctx) else {
        return false;
    };
    for &hole in &law.holes {
        let (unit, kept) = (&pattern.children()[hole], &pattern.children()[1 - hole]);
        // The element is one the instance has, written or a variable already
        // fixed as it: none is made up to read x as 0 + x.
        let written = law.is(unit)
            || (is_variable(unit, variables)
                && binding.get(&unit.text()).is_some_and(|b| law.is(b)));
        if written && fit_each(kept, ground, binding, variables, sites, ctx, then) {
            return true;
        }
    }
    false
}

/// The pattern with the letter it binds spelt as the ground spells it,
/// where the letter is no variable of the pattern's, or is one the match
/// has bound already to another letter, and the ground's letter is free
/// nowhere in it; the pattern as it is otherwise.
///
/// A definition's formula read at a term binds a letter of its own, and a
/// line saying the same thing may bind another: `there is b ∈ G with gH =
/// bH` answers K's `there is g ∈ G with X = gH` at X := gH. An item's
/// hypotheses that each bind n, `lim(n → ∞) x(n)/n = L` and `x(n) ≤ B for all
/// n ≥ N`, meet lines that bind n in one and i in the other: the first
/// pairs n with n, and the second is read as binding i. Each binder pairs
/// its own letter: what another of the item's paired a letter of that name
/// with says nothing of it.
fn bound_as(
    pattern: &Node,
    ground: &Node,
    binding: &Binding,
    variables: &BTreeSet<String>,
    ctx: &Context,
) -> BoundAs {
    let binds = ctx.held_body(pattern.notation());
    let (held, body) = (binds.held_of(pattern), binds.body_of(pattern));
    let mut pattern = pattern.clone();
    let mut own: Vec<Symbol> = Vec::new();
    for at in held {
        let ours = pattern.children()[at].clone();
        let theirs = ground.children()[at].clone();
        let paired_elsewhere = binding
            .get(&ours.text())
            .is_some_and(|stood| stood.is_name() && stood.text() != theirs.text());
        if !ours.is_name() || !theirs.is_name() {
            continue;
        }
        if ours.text() == theirs.text() {
            if paired_elsewhere {
                own.push(ours.text());
            }
            continue;
        }
        if (variables.contains(ours.text().as_str()) && !paired_elsewhere)
            || free_names(&pattern, &ctx.binders).contains(theirs.text().as_str())
        {
            continue;
        }
        if variables.contains(theirs.text().as_str()) {
            own.push(theirs.text());
        }
        let mut swap = Binding::new();
        swap.insert(ours.text(), theirs.clone());
        let children = pattern
            .children()
            .iter()
            .enumerate()
            .map(|(i, c)| {
                if i == at {
                    theirs.clone()
                } else if body.contains(&i) {
                    // Apart from a binder inside that binds the new letter.
                    substitute_apart(c, &swap, ctx)
                } else {
                    c.clone()
                }
            })
            .collect();
        pattern = pattern.with_children(children);
    }
    BoundAs { pattern, own }
}

/// A pattern as `bound_as` spells it beside a ground.
struct BoundAs {
    pattern: Node,
    /// The letters its binder binds that are letters of the item's by name
    /// alone: inside the binder each is the ground's bound letter, and
    /// stands for nothing the match has bound.
    own: Vec<Symbol>,
}

/// A rule standing alone in the pattern, a define's written out, with the
/// letter it binds spelt as the ground's rule spells its own: x ↦ (b if x =
/// a, x otherwise) over y, where the page's is y ↦ (d if y = c, y
/// otherwise). None where either is no rule, where the two bind one letter
/// already, or where the pattern's holds the ground's letter as another.
fn rule_over(
    pattern: &Node,
    ground: &Node,
    variables: &BTreeSet<String>,
    ctx: &Context,
) -> Option<Node> {
    let ((PROPERTY_OF, [body]), PROPERTY_OF) =
        ((pattern.notation(), pattern.children()), ground.notation())
    else {
        return None;
    };
    let (ours, theirs) = (pattern.text(), ground.text());
    if ours == theirs
        || variables.contains(theirs.as_str())
        || free_names(body, &ctx.binders).contains(theirs.as_str())
    {
        return None;
    }
    let mut swap = Binding::new();
    swap.insert(ours, Node::name(letter_sort(body, ours), &theirs));
    Some(Node::property(&theirs, substitute_apart(body, &swap, ctx)))
}

/// Whether two trees are one formula, spelt alike but for the letters they
/// bind: `there is a ∈ G with Z = aH` and `there is b ∈ G with Z = bH` are
/// one claim, and neither says anything of a or of b.
///
/// A letter one of them binds is paired with the letter the other binds in
/// the same place, and a free letter must be the same letter on both sides,
/// never one the other side binds. An equation is alike either way round
/// (`orders`).
pub fn alike<'c>(
    a: &Node,
    b: &Node,
    ctx: impl Into<Reading<'c>>,
    ours: &IndexMap<Symbol, Symbol>,
    theirs: &IndexMap<Symbol, Symbol>,
) -> bool {
    alike_how(a, b, ctx, ours, theirs).is_some()
}

/// How two formulas `alike` finds one are one: what pairing them took.
/// Each backend carries out the same differences by its own lemmas, and
/// reads them here instead of comparing the two again.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Meeting {
    /// An equation, or two holes that stand in no order, taken the other
    /// way round somewhere.
    pub turned: bool,
    /// The parts of a notation whose parts stand in any order paired other
    /// than in their places.
    pub permuted: bool,
    /// A letter one binds paired with a different letter the other binds.
    pub renamed: bool,
    /// What was done to the first tree to meet the second, in the order it
    /// was done: each identity element dropped, x + 0 read as x, and each
    /// define read out where the two differed and the other asked for what
    /// it names (`Reading`). Each stands at its place in the tree as the
    /// ones before it left it, so a backend makes them in turn.
    pub first: Vec<Rewritten>,
    /// The same of the second tree.
    pub second: Vec<Rewritten>,
    /// Each notation whose parts stand in no order that met with its parts
    /// paired other than in their places, where it stands.
    pub flips: Vec<Flip>,
    /// Where each equation taken the other way round stands in the first
    /// tree (`turned`): the place of each child to go down by from its
    /// root, `[0]` of the `k = 1` in "k = 1 or k = n! + k" met with "1 = k
    /// or k = n! + k". A backend turns it there by its own lemma. Two holes
    /// of another notation taken the other way round are a flip
    /// (`flips`), which holds its own place.
    pub turns: Vec<Vec<usize>>,
}

/// A define read out where a comparison needed what it names: `S` of `i ∈
/// S` read as `{i ∈ … : …}` where the other tree writes that. The name, and
/// what it was read as, which a backend reaches from the name by the
/// define's equation. A meeting's flips and turns are placed in the first
/// tree with every change to it made (`Meeting::first`).
#[derive(Clone, Debug)]
pub struct Unfold {
    pub name: String,
    pub read: Node,
    /// The applications reading it out puts in the tree: each application
    /// the define's own tree makes, at the values, as the define writes it
    /// before any respelling. One the values carry in, s(t) in `(s(t) + 1)
    /// mod 10` read from s(s(t)), stood in the tree before and is not among
    /// them.
    pub added: Vec<Node>,
}

impl PartialEq for Unfold {
    fn eq(&self, other: &Unfold) -> bool {
        self.name == other.name && self.read.shape() == other.read.shape()
    }
}

impl Eq for Unfold {}

/// A notation whose parts stand in no order (`commutes`), met with its
/// parts in another order than the other tree writes them: |AB| against
/// |BA|, or `P is between A and B` against `P is between B and A`. A
/// backend turns it by its own lemma for the notation.
#[derive(Clone, Debug)]
pub struct Flip {
    /// The notation's name.
    pub notation: String,
    /// Where it stands in the first tree: the place of each child to go
    /// down by from its root, counted from 0.
    pub at: Vec<usize>,
    /// Which of the first tree's parts is paired with each of the second's:
    /// `order[k]` is the place in the first of the part against the
    /// second's k-th.
    pub order: Vec<usize>,
    /// The notation's term as the first tree writes it, |AB|; the second
    /// writes it with its parts in `order`, |BA|.
    pub term: Node,
}

/// Two flips are one where they are of one notation at one place in one
/// order, their terms one tree by shape, as the checker compares trees.
impl PartialEq for Flip {
    fn eq(&self, other: &Flip) -> bool {
        self.notation == other.notation
            && self.at == other.at
            && self.order == other.order
            && self.term.shape() == other.term.shape()
    }
}

impl Eq for Flip {}

impl Flip {
    /// The term as the second tree writes it: the first's parts in `order`.
    pub fn turned(&self) -> Node {
        let parts: Vec<Node> = self
            .order
            .iter()
            .filter_map(|&k| self.term.children().get(k).cloned())
            .collect();
        self.term.with_children(parts)
    }
}

impl Meeting {
    /// The same meeting of two parts that stand as the `first`-th child of
    /// the first tree and the `second`-th of the second: each place gains
    /// its tree's step.
    fn under(self, first: usize, second: usize) -> Meeting {
        self.within(Tree::First, first).within(Tree::Second, second)
    }

    /// The same meeting, with one of its trees the `index`-th child of a
    /// larger one: each place in that tree gains the step. A flip's place is
    /// in the first tree.
    pub fn within(mut self, tree: Tree, index: usize) -> Meeting {
        if tree == Tree::First {
            for flip in &mut self.flips {
                flip.at.insert(0, index);
            }
            for turn in &mut self.turns {
                turn.insert(0, index);
            }
        }
        let changes = match tree {
            Tree::First => &mut self.first,
            Tree::Second => &mut self.second,
        };
        for change in changes {
            change.at.insert(0, index);
        }
        self
    }

    /// How the two meet at the part `at`, the place of a part in both trees,
    /// each place counted from the part's top: Q of "P and Q" is met turned
    /// where P is met as it stands. None where the parts were paired out of
    /// their places or something was taken above the part, so the meeting
    /// says nothing of the part alone.
    pub fn at_part(&self, at: &[usize]) -> Option<Meeting> {
        let above = |place: &[usize]| at.starts_with(place) && place.len() < at.len();
        let mut places = (self.every_change().map(|c| &c.at))
            .chain(self.flips.iter().map(|f| &f.at))
            .chain(&self.turns);
        if self.permuted || places.any(|p| above(p)) {
            return None;
        }
        let below = |place: &[usize]| place.strip_prefix(at).map(<[usize]>::to_vec);
        let changes = |of: &[Rewritten]| -> Vec<Rewritten> {
            of.iter()
                .filter_map(|c| {
                    Some(Rewritten {
                        at: below(&c.at)?,
                        ..c.clone()
                    })
                })
                .collect()
        };
        let flips: Vec<Flip> = self
            .flips
            .iter()
            .filter_map(|f| {
                Some(Flip {
                    at: below(&f.at)?,
                    ..f.clone()
                })
            })
            .collect();
        let turns: Vec<Vec<usize>> =
            self.turns.iter().filter_map(|t| below(t)).collect();
        Some(Meeting {
            turned: self.turned && !(flips.is_empty() && turns.is_empty()),
            first: changes(&self.first),
            second: changes(&self.second),
            flips,
            turns,
            ..self.clone()
        })
    }

    /// What was done to the tree `which` names to meet the other, in order
    /// (`first`, `second`).
    /// Each place the tree `which` names is read in its other form at
    /// (`Rewrite::OtherForm`): `K ∈ line QR` meets `K is on line QR` at the
    /// top, and `K ∉ line QR`, spelt ¬(K ∈ line QR), meets `K is not on
    /// line QR` under its negation.
    pub fn other_forms(&self, which: Tree) -> impl Iterator<Item = &[usize]> {
        self.changes(which)
            .iter()
            .filter(|c| matches!(c.rewrite, Rewrite::OtherForm(_)))
            .map(|c| c.at.as_slice())
    }

    pub fn changes(&self, which: Tree) -> &[Rewritten] {
        match which {
            Tree::First => &self.first,
            Tree::Second => &self.second,
        }
    }

    /// `tree`, the one of the two trees the meeting is of that `which`
    /// names, with each change the meeting made to it made in turn: the tree
    /// the comparison met. None where a change does not apply where it
    /// stands, so `tree` is not the one met.
    pub fn with_changes(
        &self,
        tree: &Node,
        which: Tree,
        ctx: &Context,
    ) -> Option<Node> {
        let mut out = tree.clone();
        for change in self.changes(which) {
            out = change.made_in(&out, ctx)?;
        }
        Some(out)
    }

    /// Each change to either tree, the first's first.
    fn every_change(&self) -> impl Iterator<Item = &Rewritten> {
        self.first.iter().chain(&self.second)
    }

    /// Each identity element dropped from either tree, the first's first.
    pub fn identities(&self) -> impl Iterator<Item = &Dropped> {
        self.every_change().filter_map(|c| match &c.rewrite {
            Rewrite::Dropped(d) => Some(d),
            _ => None,
        })
    }

    /// Whether an identity element was dropped from either tree.
    pub fn drops_identity(&self) -> bool {
        self.identities().next().is_some()
    }

    /// Whether either tree was read in its other form somewhere
    /// (`Rewrite::OtherForm`).
    pub fn crosses_other_form(&self) -> bool {
        self.every_change()
            .any(|c| matches!(c.rewrite, Rewrite::OtherForm(_)))
    }

    /// Whether either tree was put in another spelling to meet the other:
    /// `x > 0` read as `0 < x`, x² as x^2, or a map applied as its rule.
    pub fn respells(&self) -> bool {
        self.every_change().any(|c| {
            matches!(
                c.rewrite,
                Rewrite::Turned { .. }
                    | Rewrite::Filled { .. }
                    | Rewrite::MapApplied
                    | Rewrite::MapOfValues
            )
        })
    }

    /// Whether either tree was changed as a term to meet the other: an
    /// identity element dropped, a define read out or a map applied read
    /// as its rule. A spelling read otherwise is the same term
    /// (`Rewrite::spelling_only`), which a backend whose target spells the
    /// two apart replays from the notes.
    pub fn changes_term(&self) -> bool {
        self.every_change().any(|c| !c.rewrite.spelling_only())
    }

    /// Each define read out in either tree, the first's first, with the
    /// tree and its place there.
    pub fn read_outs(&self) -> impl Iterator<Item = ReadOutAt<'_>> {
        let first = self.first.iter().map(|c| (Tree::First, c));
        let second = self.second.iter().map(|c| (Tree::Second, c));
        first
            .chain(second)
            .filter_map(|(tree, c)| match &c.rewrite {
                Rewrite::ReadOut(unfold) => Some(ReadOutAt {
                    tree,
                    at: &c.at,
                    unfold,
                }),
                _ => None,
            })
    }

    /// Whether a define was read out in either tree.
    pub fn reads_out_define(&self) -> bool {
        self.read_outs().next().is_some()
    }

    /// What was read at its argument in the tree `which` names, each where
    /// it was read, in order: each define read out and each map applied
    /// read as its rule (`reads_out`).
    pub fn read_out_changes(
        &self,
        which: Tree,
    ) -> impl Iterator<Item = Rewritten> + '_ {
        self.changes(which)
            .iter()
            .filter(|c| matches!(c.rewrite, Rewrite::ReadOut(_) | Rewrite::MapApplied))
            .cloned()
    }

    /// The same meeting with no fact read in its other form in either
    /// tree: what is left to carry once a backend has crossed them itself.
    pub fn without_other_forms(mut self) -> Meeting {
        for changes in [&mut self.first, &mut self.second] {
            changes.retain(|c| !matches!(c.rewrite, Rewrite::OtherForm(_)));
        }
        self
    }

    /// The same meeting with no identity element dropped from either tree:
    /// what is left to carry once a backend has dropped them itself.
    pub fn without_drops(mut self) -> Meeting {
        for changes in [&mut self.first, &mut self.second] {
            changes.retain(|c| !matches!(c.rewrite, Rewrite::Dropped(_)));
        }
        self
    }

    /// The same meeting, with `changes` made to the tree `which` names
    /// after its own.
    fn changed(mut self, which: Tree, changes: Vec<Rewritten>) -> Meeting {
        match which {
            Tree::First => self.first.extend(changes),
            Tree::Second => self.second.extend(changes),
        }
        self
    }

    /// The same meeting with nothing read at its argument in either tree:
    /// no define read out and no map applied read as its rule
    /// (`read_out_changes`).
    pub fn without_read_outs(mut self) -> Meeting {
        for changes in [&mut self.first, &mut self.second] {
            changes.retain(|c| {
                !matches!(c.rewrite, Rewrite::ReadOut(_) | Rewrite::MapApplied)
            });
        }
        self
    }

    /// Whether a backend has nothing to carry from the one tree to the
    /// other: they are one term as written (`as_written`), and neither is
    /// read in its other form, which Metamath builds as another term,
    /// `wss` for `wcel cpw`. A record keeps any meeting but these.
    pub fn carries_nothing(&self) -> bool {
        self.as_written()
            && self
                .every_change()
                .all(|c| !matches!(c.rewrite, Rewrite::OtherForm(_)))
    }

    /// Whether the two are one term as written: nothing was taken to pair
    /// them but a spelling read otherwise (`changes_term`).
    pub fn as_written(&self) -> bool {
        !self.turned
            && !self.permuted
            && !self.renamed
            && self.flips.is_empty()
            && self.turns.is_empty()
            && !self.changes_term()
    }

    /// Whether the two are one term up to the letters they bind: nothing
    /// was taken to pair them but a bound letter renamed. A flip comes with
    /// `turned` or `permuted`, so none is left.
    pub fn renamed_only(&self) -> bool {
        !self.turned && !self.permuted && !self.changes_term()
    }

    /// Whether nothing was taken to pair the two but a define read out
    /// (`read_outs`) and a bound letter renamed: what a backend's rewrite by
    /// the define's equation leaves closed.
    pub fn renamed_or_read_out(&self) -> bool {
        !self.turned && !self.permuted && !self.applies_map() && !self.drops_identity()
    }

    /// Whether the parts of a notation that stand in any order were paired
    /// out of their places, and nothing else was taken but a bound letter
    /// renamed: no side turned, read otherwise or without an identity.
    pub fn permuted_only(&self) -> bool {
        self.permuted && !self.turned && !self.changes_term()
    }

    /// Whether equations were turned round (`turns`), and nothing else was
    /// taken but a bound letter renamed: nothing permuted, flipped,
    /// a map read as its rule, read out or without an identity.
    pub fn turned_only(&self) -> bool {
        !self.turns.is_empty()
            && !self.permuted
            && self.flips.is_empty()
            && !self.changes_term()
    }

    /// Both meetings at once: what either took, this one's changes to each
    /// tree before the other's.
    fn with(mut self, other: Meeting) -> Meeting {
        self.turned |= other.turned;
        self.permuted |= other.permuted;
        self.renamed |= other.renamed;
        self.first.extend(other.first);
        self.second.extend(other.second);
        self.flips.extend(other.flips);
        self.turns.extend(other.turns);
        self
    }

    /// The first tree with each equation the meeting took the other way
    /// round turned at its place (`turns`), the deepest first so that each
    /// place still names its equation: the first tree written as the second
    /// writes those equations. None where a place is no equation of the
    /// tree, so `tree` is not the one met.
    pub fn with_turned(&self, tree: &Node) -> Option<Node> {
        let mut turns = self.turns.clone();
        turns.sort_by_key(|t| Reverse(t.len()));
        let mut out = tree.clone();
        for at in &turns {
            let equation = node_at(&out, at)?;
            let [left, right] = equation.children() else {
                return None;
            };
            let turned = equation.with_children(vec![right.clone(), left.clone()]);
            out = put_at_places(&out, slice::from_ref(at), &turned);
        }
        Some(out)
    }

    /// `tree`, the one of the two trees the meeting is of that `which`
    /// names, with each define the meeting read out in it put as what it
    /// was read as, the outermost first, and nothing else changed. A
    /// read-out's place is in the tree the changes before it left, `q` at
    /// the left of `q ≤ A/B` turned from `A/B ≥ q`, so it is carried back
    /// through each of them (`Rewritten::place_before`) to where it stands
    /// in `tree`. None where a place is no part of the tree, so `tree` is
    /// not the one met.
    pub fn with_unfolded(
        &self,
        tree: &Node,
        which: Tree,
        ctx: &Context,
    ) -> Option<Node> {
        let changes = self.changes(which);
        // The tree before each change, as `with_changes` makes them.
        let mut before: Vec<Node> = vec![tree.clone()];
        let mut out = tree.clone();
        for (k, change) in changes.iter().enumerate() {
            if let Rewrite::ReadOut(unfold) = &change.rewrite {
                let mut place = change.at.clone();
                for (earlier, was) in changes[..k].iter().zip(&before).rev() {
                    place = earlier.place_before(was, &place, ctx)?;
                }
                node_at(&out, &place)?;
                out = put_at_places(&out, slice::from_ref(&place), &unfold.read);
            }
            let made = change.made_in(before.last()?, ctx)?;
            before.push(made);
        }
        Some(out)
    }

    /// Whether the two met with something read at its argument: a define
    /// read out (`read_outs`), or a map applied read as its rule.
    pub fn reads_out(&self) -> bool {
        self.reads_out_define() || self.applies_map()
    }

    /// Whether a define was read out as the map it names, its name standing
    /// alone where the other tree writes a map: `lim(n → ∞) r(n)` beside the
    /// limit of a formula. The two maps are one where the notation applies
    /// them, and may be over sets apart (`map_where_taken`), so a backend
    /// reads each at its argument there.
    pub fn reads_out_map(&self) -> bool {
        self.read_outs().any(|r| r.unfold.read.notation() == MAP)
    }

    /// Whether a map applied was read as its rule in either tree.
    pub fn applies_map(&self) -> bool {
        self.every_change()
            .any(|c| matches!(c.rewrite, Rewrite::MapApplied | Rewrite::MapOfValues))
    }
}

/// An identity element dropped: the operation by its notation's name and
/// the literal it is written with, the hole the element stood in, and the
/// element, `additive` written `+` with 0 in hole 1 for x + 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dropped {
    pub operation: String,
    pub literal: String,
    pub hole: usize,
    pub element: String,
    /// The law, by its pattern among the operation's
    /// (`targets::IdentityLaw`).
    pub pattern: usize,
}

/// A define a meeting read out (`Meeting::read_outs`): the tree it was read
/// out in, its place there as the changes before it left it, and the
/// define.
#[derive(Clone, Copy, Debug)]
pub struct ReadOutAt<'m> {
    pub tree: Tree,
    pub at: &'m [usize],
    pub unfold: &'m Unfold,
}

/// Which of the two trees `alike_how` compared a place is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tree {
    First,
    Second,
}

impl Tree {
    /// The tree compared with this one.
    pub fn other(self) -> Tree {
        match self {
            Tree::First => Tree::Second,
            Tree::Second => Tree::First,
        }
    }
}

/// `alike`, with how the two met; None where they are not alike. Where
/// `ctx` is a `Reading` with defines, a define is read out where the two
/// trees differ, and the meeting records where.
pub fn alike_how<'c>(
    a: &Node,
    b: &Node,
    ctx: impl Into<Reading<'c>>,
    ours: &IndexMap<Symbol, Symbol>,
    theirs: &IndexMap<Symbol, Symbol>,
) -> Option<Meeting> {
    let ctx = ctx.into();
    // Two trees written alike meet as they stand, with nothing to record.
    if written_alike(a, b, ours, theirs) {
        return Some(Meeting::default());
    }
    // Each is compared in its standard form (`standardized`), x + 0 as x and
    // `x > 0` as `0 < x`. Where the two rewrite their heads alike, by none
    // or by the same, their parts are compared in turn, each in its own
    // standard form, which is comparing the two forms: (∏(x ∈ Y) 1)·1 and
    // (∏(y ∈ Y) 1)·1 meet with x renamed and nothing dropped. Otherwise the
    // whole of each is, and the meeting records the rewrites that put each
    // there, before what the comparison of the two forms takes.
    let first = put_standard(a, ctx.ctx, Form::Full);
    let second = put_standard(b, ctx.ctx, Form::Full);
    if heads_rewritten_alike(first.as_deref(), second.as_deref()) {
        return alike_as_written(a, b, ctx, ours, theirs)
            .or_else(|| alike_unfolded(a, b, ctx, ours, theirs));
    }
    // Two maps applied, each read as its rule at its argument: where map
    // meets map and argument argument but for the letters they bind, the two
    // are one term as written, and neither is applied to say so.
    let applied = |s: Option<&Standardized>| {
        head_rewrites(s)
            .iter()
            .any(|r| matches!(r, Rewrite::MapApplied))
    };
    if applied(first.as_deref()) && applied(second.as_deref()) {
        let met = alike_as_written(a, b, ctx, ours, theirs);
        if let Some(met) = met.filter(Meeting::renamed_only) {
            return Some(met);
        }
    }
    // Where each head is only spelt otherwise, each is put in its standard
    // spelling at the head alone and the two compared again, so that their
    // parts meet part by part: an element both write, x − 0 in each, is
    // dropped from neither.
    let respelt = (
        respelt_head(a, first.as_deref(), ctx.ctx),
        respelt_head(b, second.as_deref(), ctx.ctx),
    );
    if let (Some(ra), Some(rb)) = respelt {
        let met = alike_how(&ra.node, &rb.node, ctx, ours, theirs)?;
        let made = Meeting::default()
            .changed(Tree::First, ra.notes)
            .changed(Tree::Second, rb.notes);
        return Some(made.with(met));
    }
    let sa = first.as_ref().map_or(a, |s| &s.node);
    let sb = second.as_ref().map_or(b, |s| &s.node);
    let met = alike_as_written(sa, sb, ctx, ours, theirs)
        .or_else(|| alike_unfolded(sa, sb, ctx, ours, theirs))?;
    let notes =
        |s: Option<Arc<Standardized>>| s.map(|s| s.notes.clone()).unwrap_or_default();
    let made = Meeting::default()
        .changed(Tree::First, notes(first))
        .changed(Tree::Second, notes(second));
    Some(made.with(met))
}

/// Whether two trees are written alike, letter for letter, with no letter
/// bound in one paired with another letter in the other.
fn written_alike(
    a: &Node,
    b: &Node,
    ours: &IndexMap<Symbol, Symbol>,
    theirs: &IndexMap<Symbol, Symbol>,
) -> bool {
    ours.iter().all(|(k, v)| k == v)
        && theirs.iter().all(|(k, v)| k == v)
        && a.spelt_alike(b)
}

/// Whether putting two trees in their standard forms rewrites their heads
/// alike: neither, or each by the same rewrites, so that the two forms are
/// their parts' forms under one head. A map applied is read as its rule,
/// which its parts are not, so two maps applied are not; nor is a head that
/// reads a part as it does not stand alone (`reads_values`).
fn heads_rewritten_alike(
    first_made: Option<&Standardized>,
    second: Option<&Standardized>,
) -> bool {
    let first = head_rewrites(first_made);
    first == head_rewrites(second)
        && !first.iter().any(|r| matches!(r, Rewrite::MapApplied))
        && !reads_values(first_made)
        && !reads_values(second)
}

/// Whether the head's standard form reads the function it writes by its
/// value as another (`Rewrite::MapOfValues`), which that part by itself is
/// not.
fn reads_values(made: Option<&Standardized>) -> bool {
    made.is_some_and(|m| {
        m.notes
            .iter()
            .any(|n| n.at.len() == 1 && n.rewrite == Rewrite::MapOfValues)
    })
}

/// `node` with each rewrite its standard form makes at its head made there
/// and none inside it, where each only spells the head otherwise
/// (`Rewrite::spelling_only`), with those rewrites. None where one changes
/// the term, an element dropped or a map applied, which the head's parts
/// in their standard forms decide; and where one reads a part as its
/// standard form spells it, a filled set or a line, which the part as
/// written is not.
fn respelt_head(
    node: &Node,
    made: Option<&Standardized>,
    ctx: &Context,
) -> Option<Standardized> {
    let notes: Vec<Rewritten> = made
        .map(|m| {
            m.notes
                .iter()
                .filter(|n| n.at.is_empty())
                .cloned()
                .collect()
        })
        .unwrap_or_default();
    if reads_values(made) || !notes.iter().all(|n| n.rewrite.spelling_only()) {
        return None;
    }
    let mut out = node.clone();
    for note in &notes {
        out = note.made_in(&out, ctx)?;
    }
    Some(Standardized { node: out, notes })
}

/// `node` with each rewrite its standard spelling makes at its head made
/// there and none inside it: `x > 0` as `0 < x` and `X ⊆ A` as `X ∈ 𝒫A`,
/// each part as written. A fit reads the ground so, node by node, so that
/// what it binds is the ground's part as the page writes it.
fn spelt_head(node: &Node, ctx: &Context) -> Node {
    let Some(made) = spelt_standardized(node, ctx) else {
        return node.clone();
    };
    let mut out = node.clone();
    for note in made.notes.iter().filter(|n| n.at.is_empty()) {
        match note.made_in(&out, ctx) {
            Some(next) => out = next,
            None => return node.clone(),
        }
    }
    out
}

/// The rewrites putting a tree in its standard form makes at its head.
fn head_rewrites(made: Option<&Standardized>) -> Vec<&Rewrite> {
    made.map(|m| {
        m.notes
            .iter()
            .filter(|n| n.at.is_empty())
            .map(|n| &n.rewrite)
            .collect()
    })
    .unwrap_or_default()
}

/// `alike_how` of two trees that meet neither as written nor with an
/// identity element dropped, once a define is read out where one differs
/// from the other (`Reading`): the define at the head of the first, else
/// at the second's, else at the head of a part whose reading respells the
/// node. The read-outs are recorded where they were made, the outermost
/// first. None where the reading has no defines to read out.
fn alike_unfolded(
    a: &Node,
    b: &Node,
    ctx: Reading<'_>,
    ours: &IndexMap<Symbol, Symbol>,
    theirs: &IndexMap<Symbol, Symbol>,
) -> Option<Meeting> {
    let deeper = ctx.deeper()?;
    for tree in [Tree::First, Tree::Second] {
        let (node, other) = if tree == Tree::First { (a, b) } else { (b, a) };
        let Some(HeadRead { read, name, added }) =
            unfold_head_recorded(node, Some(other), ctx)
        else {
            continue;
        };
        let met = match tree {
            Tree::First => alike_how(&read, b, deeper, ours, theirs),
            Tree::Second => alike_how(a, &read, deeper, ours, theirs),
        };
        if let Some(met) = met {
            let read_out = Rewritten {
                rewrite: Rewrite::ReadOut(Unfold { name, read, added }),
                at: Vec::new(),
            };
            let here = Meeting::default().changed(tree, vec![read_out]);
            return Some(here.with(met));
        }
    }
    for tree in [Tree::First, Tree::Second] {
        let (node, other) = if tree == Tree::First { (a, b) } else { (b, a) };
        let Some((read, parts)) = parts_unfolded(node, Some(other), ctx) else {
            continue;
        };
        let met = match tree {
            Tree::First => alike_how(&read, b, deeper, ours, theirs),
            Tree::Second => alike_how(a, &read, deeper, ours, theirs),
        };
        if let Some(met) = met {
            return Some(Meeting::default().changed(tree, parts).with(met));
        }
    }
    None
}

/// The operand an identity element leaves, where `node` is an operation
/// with its identity in a hole the record allows it: x for x + 0. None
/// otherwise. The identity may itself be written with one left out, so
/// a^(0 + 1) leaves a.
fn identity_kept<'c>(node: &Node, ctx: impl Into<Reading<'c>>) -> Option<Node> {
    kept_by(node, &ctx.into().ctx.identities)
}

/// `identity_kept`, by the laws `laws`.
fn kept_by(node: &Node, laws: &IdentityLaws) -> Option<Node> {
    dropped_by(node, laws).map(|(kept, _)| kept)
}

/// What each identity element dropped between `instance` and `ground`
/// leaves, where the two are one once the elements are dropped (`fit`), each
/// with its own elements dropped first: comparing A − 1·⌊A/1⌋ with A − ⌊A⌋
/// drops 1· from ⌊A/1⌋ and /1 from A, and gives ⌊A⌋ and A. An identity law
/// holds of a number, so each is one a citation must say is a number
/// (`SYNTAX.md`, "An identity element goes without saying"). Read off the
/// meeting of the two (`alike_how`): each drop it records, in the tree as
/// the changes before it left it. Empty where the two do not meet.
pub fn identities_dropped(instance: &Node, ground: &Node, ctx: &Context) -> Vec<Node> {
    let none = IndexMap::new();
    let Some(met) = alike_how(instance, ground, ctx, &none, &none) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for (tree, which) in [(instance, Tree::First), (ground, Tree::Second)] {
        let mut now = tree.clone();
        for change in met.changes(which) {
            if let Rewrite::Dropped(dropped) = &change.rewrite {
                let kept = node_at(&now, &change.at)
                    .and_then(|operation| operation.children().get(1 - dropped.hole));
                out.extend(kept.map(|k| bare(k, ctx)));
            }
            let Some(made) = change.made_in(&now, ctx) else {
                break;
            };
            now = made;
        }
    }
    out
}

/// A term with every identity element dropped, its parts first.
pub fn bare(node: &Node, ctx: &Context) -> Node {
    bare_by(node, &ctx.identities)
}

/// `bare`, by the laws `laws`: what reading a formula drops by, where the
/// grammar holds the laws and there is no `Context` (`page::changed`).
pub fn bare_by(node: &Node, laws: &IdentityLaws) -> Node {
    bared_by(node, laws).node
}

/// `bared`, by the laws `laws`.
pub fn bared_by(node: &Node, laws: &IdentityLaws) -> Bared {
    let mut drops = Vec::new();
    let node = bared_into(node, laws, &mut Vec::new(), &mut drops);
    Bared { node, drops }
}

/// A formula with every identity element dropped (`bare`), and each
/// element dropped: x + 0 read as x, and f(j + 0) as f(j). An identity law
/// holds of a number, so what each leaves is a term the formula is read as
/// a number of (`SYNTAX.md`, "An identity element goes without saying").
pub struct Bared {
    pub node: Node,
    /// Each element dropped, parts before the terms that hold them.
    pub drops: Vec<DroppedAt>,
}

impl Bared {
    /// What each element dropped leaves (`DroppedAt::left`).
    pub fn left(&self) -> impl Iterator<Item = &Node> {
        self.drops.iter().map(|d| &d.left)
    }
}

/// An identity element a formula is read without (`Bared`).
#[derive(Clone, Debug)]
pub struct DroppedAt {
    /// The place of the operation that holds the element, in the formula
    /// as written: the way down to it, a child's index at each level.
    pub at: Vec<usize>,
    /// The operation and the element (`Rewrite::Dropped`).
    pub dropped: Dropped,
    /// What dropping it leaves, the operation's other part, itself with
    /// its identity elements dropped: x of x + 0, and j of f(j + 0) + 0.
    pub left: Node,
}

/// `node` with its identity elements dropped, and each element dropped.
pub fn bared(node: &Node, ctx: &Context) -> Bared {
    bared_by(node, &ctx.identities)
}

/// `bare_by` of the node at `here` in the formula, putting each element
/// dropped in `drops`.
fn bared_into(
    node: &Node,
    laws: &IdentityLaws,
    here: &mut Vec<usize>,
    drops: &mut Vec<DroppedAt>,
) -> Node {
    if node.children().is_empty() {
        return node.clone();
    }
    let mut kids: Vec<Node> = Vec::with_capacity(node.children().len());
    for (i, c) in node.children().iter().enumerate() {
        here.push(i);
        kids.push(bared_into(c, laws, here, drops));
        here.pop();
    }
    let mut out = node.with_children(kids);
    let mut at = here.clone();
    while let Some((kept, dropped)) = dropped_by(&out, laws) {
        let hole = 1 - dropped.hole;
        drops.push(DroppedAt {
            at: at.clone(),
            dropped,
            left: kept.clone(),
        });
        at.push(hole);
        out = kept;
    }
    out
}

/// The operand an identity element leaves where `node` is an operation
/// with its identity in a hole the law allows it, as `kept_by` finds it,
/// with the element dropped.
fn dropped_by(node: &Node, laws: &IdentityLaws) -> Option<(Node, Dropped)> {
    let law = law_of(node, laws)?;
    law.holes.iter().find_map(|&hole| {
        // The element may itself be written with one left out, so
        // a^(0 + 1) leaves a.
        let at = &node.children()[hole];
        let is_element = law.is(at) || kept_by(at, laws).is_some_and(|i| law.is(&i));
        is_element.then(|| {
            let dropped = Dropped {
                operation: node.notation_name().to_string(),
                literal: node.spelling().text().to_string(),
                hole,
                element: law.element.clone(),
                pattern: law.pattern,
            };
            (node.children()[1 - hole].clone(), dropped)
        })
    })
}

/// What two binders of one notation hold at one of the places that hold
/// the letters they bind: `ours` of the first, `theirs` of the second.
struct HeldLetters<'n> {
    ours: &'n Node,
    theirs: &'n Node,
}

/// `alike_how`, the two read as written at the head.
fn alike_as_written(
    a: &Node,
    b: &Node,
    ctx: Reading<'_>,
    ours: &IndexMap<Symbol, Symbol>,
    theirs: &IndexMap<Symbol, Symbol>,
) -> Option<Meeting> {
    if a.is_name() && b.is_name() {
        if ours.contains_key(&a.text()) || theirs.contains_key(&b.text()) {
            let paired = ours.get(&a.text()) == Some(&b.text())
                && theirs.get(&b.text()) == Some(&a.text());
            return paired.then(|| Meeting {
                renamed: a.text() != b.text(),
                ..Meeting::default()
            });
        }
        return (a.text() == b.text()).then(Meeting::default);
    }
    // A rule standing alone, a define's written out, binds the letter it
    // holds as its text: x ↦ (b if x = a, x otherwise) and the same of y are
    // one rule.
    if let ((PROPERTY_OF, [p]), (PROPERTY_OF, [q])) =
        ((a.notation(), a.children()), (b.notation(), b.children()))
    {
        if a.text() != b.text() {
            let (mut inner_ours, mut inner_theirs) = (ours.clone(), theirs.clone());
            inner_ours.insert(a.text(), b.text());
            inner_theirs.insert(b.text(), a.text());
            let met = alike_how(p, q, ctx, &inner_ours, &inner_theirs)?;
            let renamed = Meeting {
                renamed: true,
                ..Meeting::default()
            };
            return Some(renamed.with(met.under(0, 0)));
        }
    }
    if a.notation() != b.notation()
        || a.text() != b.text()
        || a.children().len() != b.children().len()
    {
        return None;
    }
    let Some(shape) = ctx.binders.get(&a.notation()) else {
        return parts_related_how(a, b, &ctx, &|x, y| {
            alike_how(x, y, ctx, ours, theirs)
        });
    };
    let (held, body) = (shape.held_of(a), shape.body_of(a));
    let pairs: Vec<HeldLetters> = held
        .iter()
        .map(|&at| HeldLetters {
            ours: &a.children()[at],
            theirs: &b.children()[at],
        })
        .collect();
    if pairs
        .iter()
        .any(|p| !p.ours.is_name() || !p.theirs.is_name())
    {
        return a.spelt_alike(b).then(Meeting::default);
    }
    let mut inner_ours = ours.clone();
    let mut inner_theirs = theirs.clone();
    for p in &pairs {
        inner_ours.insert(p.ours.text(), p.theirs.text());
    }
    for p in &pairs {
        inner_theirs.insert(p.theirs.text(), p.ours.text());
    }
    let mut out = Meeting {
        renamed: pairs.iter().any(|p| p.ours.text() != p.theirs.text()),
        ..Meeting::default()
    };
    for (i, (p, q)) in a.children().iter().zip(b.children().iter()).enumerate() {
        if held.contains(&i) {
            continue;
        }
        let met = match body.contains(&i) {
            true => alike_how(p, q, ctx, &inner_ours, &inner_theirs),
            false => alike_how(p, q, ctx, ours, theirs),
        };
        out = out.with(met?.under(i, i));
    }
    Some(out)
}

/// Whether two trees are one formula, compared from the top.
pub fn alike_top<'c>(a: &Node, b: &Node, ctx: impl Into<Reading<'c>>) -> bool {
    alike(a, b, ctx, &IndexMap::new(), &IndexMap::new())
}

/// Whether `aim` is `start` with one side of the equation `left = right`
/// put for the other at some of the places it stands, every place or fewer,
/// as a `substitute` makes it (`SYNTAX.md`). Either side may be the one
/// `start` holds, and an identity element the putting makes may be left
/// out, as anywhere (`alike`): put in at every place, p(a) = 0 makes
/// p(x) = (x − a)·q(x) + p(a) into p(x) = (x − a)·q(x).
pub fn substituted_in(
    start: &Node,
    aim: &Node,
    left: &Node,
    right: &Node,
    ctx: &Context,
) -> bool {
    put_at_some(start, aim, left, right, ctx)
        || [(left, right), (right, left)].iter().any(|(was, now)| {
            alike_top(&put_everywhere(start, was, now, ctx), aim, ctx)
        })
}

/// `start` with `now` put at every place `was` stands.
pub fn put_everywhere(start: &Node, was: &Node, now: &Node, ctx: &Context) -> Node {
    put_places(start, was, now, ctx).unwrap_or_else(|| start.clone())
}

/// `put_everywhere`, or None where `was` stands nowhere in `start`. A part
/// is a place before the whole is: `0 + 1` holds 1 as its second part, and
/// is 1 itself only with its 0 dropped, which a part standing there needs
/// no one to say. A whole written as `was` is written is the place itself,
/// though a part of it is `was` with an identity element dropped:
/// (1/(m + 1))·1 is put for as a whole, not its 1/(m + 1).
pub(crate) fn put_places(
    start: &Node,
    was: &Node,
    now: &Node,
    ctx: &Context,
) -> Option<Node> {
    if start.spelt_alike(was) {
        return Some(now.clone());
    }
    let mut any = false;
    let kids: Vec<Node> = start
        .children()
        .iter()
        .map(|c| match put_places(c, was, now, ctx) {
            Some(put) => {
                any = true;
                put
            }
            None => c.clone(),
        })
        .collect();
    if any {
        return Some(start.with_children(kids));
    }
    alike_top(start, was, ctx).then(|| now.clone())
}

/// `substituted_in` put at some of the places, each part compared with its
/// own.
pub fn put_at_some(
    start: &Node,
    aim: &Node,
    left: &Node,
    right: &Node,
    ctx: &Context,
) -> bool {
    if alike_top(start, aim, ctx)
        || alike_top(start, left, ctx) && alike_top(aim, right, ctx)
        || alike_top(start, right, ctx) && alike_top(aim, left, ctx)
    {
        return true;
    }
    if start.notation() == aim.notation()
        && start.text() == aim.text()
        && !start.children().is_empty()
        && start.children().len() == aim.children().len()
        && parts_related(start, aim, ctx, &|a, b| {
            substituted_in(a, b, left, right, ctx)
        })
    {
        return true;
    }
    identity_kept(start, ctx).is_some_and(|k| substituted_in(&k, aim, left, right, ctx))
        || identity_kept(aim, ctx)
            .is_some_and(|k| substituted_in(start, &k, left, right, ctx))
}

/// Where a substitution puts its equation: of `aim` as `start` with one
/// side of `left = right` put for the other, which way round, and the
/// places in `start` it is put at, each by its path of children from the
/// top. Each part is compared as the same tree, as the page writes it: no
/// standard order, no identity element dropped, no bound letter renamed,
/// so that putting the one side for the other at the places makes `aim`
/// exactly. One side is put for the other at every place: the equation's
/// left side for its right where `turned`. None where no one way makes
/// `aim` so.
pub fn substitution_places(
    start: &Node,
    aim: &Node,
    left: &Node,
    right: &Node,
) -> Option<SubstitutionPlaces> {
    [(left, right, false), (right, left, true)]
        .into_iter()
        .find_map(|(was, now, turned)| {
            let mut places = Vec::new();
            let made = places_put(start, aim, was, now, &mut Vec::new(), &mut places);
            (made && !places.is_empty())
                .then_some(SubstitutionPlaces { turned, places })
        })
}

/// Every place `was` stands in `term`, compared as the same tree as the
/// page writes it, each by its path of children from the top; none inside
/// another.
pub fn places_of(term: &Node, was: &Node) -> Vec<Vec<usize>> {
    fn walk(term: &Node, was: &Node, at: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if term.spelt_alike(was) {
            out.push(at.clone());
            return;
        }
        for (k, child) in term.children().iter().enumerate() {
            at.push(k);
            walk(child, was, at, out);
            at.pop();
        }
    }
    let mut out = Vec::new();
    walk(term, was, &mut Vec::new(), &mut out);
    out
}

/// Every place a term `alike` to `was` stands in `term`, |BA| of |AB|, each
/// by its path of children from the top; none inside another. Where the
/// page writes `was` as it stands, `places_of` finds the same places.
pub fn places_alike(term: &Node, was: &Node, ctx: &Context) -> Vec<Vec<usize>> {
    fn walk(
        term: &Node,
        was: &Node,
        ctx: &Context,
        at: &mut Vec<usize>,
        out: &mut Vec<Vec<usize>>,
    ) {
        if alike_top(term, was, ctx) {
            out.push(at.clone());
            return;
        }
        for (k, child) in term.children().iter().enumerate() {
            at.push(k);
            walk(child, was, ctx, at, out);
            at.pop();
        }
    }
    let mut out = Vec::new();
    walk(term, was, ctx, &mut Vec::new(), &mut out);
    out
}

/// The node at `path`, a path of children from the top of `tree`; None
/// where the tree has no such place.
pub fn node_at<'n>(tree: &'n Node, path: &[usize]) -> Option<&'n Node> {
    path.iter()
        .try_fold(tree, |node, &k| node.children().get(k))
}

/// The term with `now` put at each of `places`, paths of children from the
/// top.
pub fn put_at_places(term: &Node, places: &[Vec<usize>], now: &Node) -> Node {
    if places.iter().any(|p| p.is_empty()) {
        return now.clone();
    }
    let children = term
        .children()
        .iter()
        .enumerate()
        .map(|(k, child)| {
            let below: Vec<Vec<usize>> = places
                .iter()
                .filter(|p| p[0] == k)
                .map(|p| p[1..].to_vec())
                .collect();
            match below.is_empty() {
                true => child.clone(),
                false => put_at_places(child, &below, now),
            }
        })
        .collect();
    term.with_children(children)
}

/// What `substitution_places` finds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubstitutionPlaces {
    /// Whether the equation's left side is put for its right; its right
    /// side is put for its left where not.
    pub turned: bool,
    /// Each place put at, by its path of children from the top of what the
    /// equation is put into.
    pub places: Vec<Vec<usize>>,
}

/// Whether `aim` is `start` with `now` put for `was` at some places, each
/// place put at pushed onto `places` by its path from the top, `at` being
/// the path to `start`.
fn places_put(
    start: &Node,
    aim: &Node,
    was: &Node,
    now: &Node,
    at: &mut Vec<usize>,
    places: &mut Vec<Vec<usize>>,
) -> bool {
    if start.spelt_alike(aim) {
        return true;
    }
    if start.spelt_alike(was) && aim.spelt_alike(now) {
        places.push(at.clone());
        return true;
    }
    let shaped = start.notation() == aim.notation()
        && start.text() == aim.text()
        && !start.children().is_empty()
        && start.children().len() == aim.children().len();
    shaped
        && start
            .children()
            .iter()
            .zip(aim.children())
            .enumerate()
            .all(|(k, (s, a))| {
                at.push(k);
                let put = places_put(s, a, was, now, at, places);
                at.pop();
                put
            })
}

/// P applied to something, where P is one of the pattern's variables.
fn property(
    pattern: &Node,
    ground: &Node,
    binding: &mut Binding,
    sites: &IndexSet<NodeId>,
    ctx: Reading<'_>,
) -> bool {
    let name = &pattern.children()[0].text();
    let arg = read_at(&pattern.children()[1], binding, &ctx);
    let Some(stands) = binding.get(name).map(|s| value_read(s, ctx)) else {
        if !sites.contains(&pattern.id()) || !arg.is_name() {
            return false; // only the inside occurrence decides
        }
        binding.insert(*name, Node::property(&arg.text(), ground.clone()));
        return true;
    };
    if stands.notation() != PROPERTY_OF {
        return false;
    }
    let mut at = Binding::new();
    at.insert(stands.text(), arg);
    let filled = substitute_apart(&stands.children()[0], &at, &ctx);
    alike_top(&filled, ground, ctx)
}

/// What a pattern applying a property says, where the property is one of
/// the variables and the binding already holds it: its body with the
/// pattern's argument in its hole, the argument still a pattern. None for
/// any other pattern.
///
/// A conclusion `P(u)` is offered whole, since what P stands for is not
/// known until the requirement holding the braces decides it; this is what
/// it says once that is decided, so that a claim may take a conjunct of it
/// as it takes a conjunct of any conclusion.
pub fn property_said(
    pattern: &Node,
    binding: &Binding,
    variables: &BTreeSet<String>,
    ctx: &Context,
) -> Option<Node> {
    if !applies_variable(pattern, variables, ctx)
        || ctx.props.get(&pattern.notation()).map(String::as_str) != Some("property")
    {
        return None;
    }
    let stands = binding.get(&pattern.children()[0].text())?;
    if stands.notation() != PROPERTY_OF {
        return None;
    }
    let mut at = Binding::new();
    at.insert(stands.text(), pattern.children()[1].clone());
    Some(substitute_apart(&stands.children()[0], &at, ctx))
}

/// What a property or a function is applied to, in the ground's terms.
///
/// Every name in it the match has bound is what it was bound to: an item's
/// `t(n + 1)` asks of the step's summand at m + 1 where n is m, and its
/// `t(k − c)` at k − 1 where c is 1. What is bound to a property is not a
/// term, and is left alone.
fn read_at(arg: &Node, binding: &Binding, ctx: &Context) -> Node {
    let terms: Binding = binding
        .iter()
        .filter(|(_, t)| t.notation() != PROPERTY_OF)
        .map(|(v, t)| (*v, t.clone()))
        .collect();
    substitute_apart(arg, &terms, ctx)
}

/// Whether the rule or map bound to the pattern's function letter names a
/// letter of the page with that letter's name: t bound to the page's
/// y ↦ t(g(y)), where a citation gives t no value. Filled in at t(z), it
/// gives t(g(z)), whose t is the page's; matched again, that t is read as
/// the item's letter and filled in again, t(g(g(z))), without end, and E
/// bound to s ↦ E(s) gives back E(s) itself each time. What such a rule
/// gives is the page's own term, which is compared as written.
fn names_its_letter(pattern: &Node, binding: &Binding, ctx: &Context) -> bool {
    let letter = &pattern.children()[0].text();
    binding
        .get(letter)
        .is_some_and(|rule| free_names(rule, &ctx.binders).contains(letter.as_str()))
}

/// t applied to something, where t is a function the pattern names.
///
/// Under a binder that applies it to what it binds, t is whatever is summed
/// or said there, read as a term with that variable as its hole: an item
/// summing t(k) over k is about d(k)·10^k − d(k) when that is the step's
/// summand. It is read so only where the term is not itself a function
/// applied to the variable, since there t is simply that function, and the
/// item's other mentions of t, which are not applications, still name it.
///
/// Gives back whether the match fits, where this decides it, growing the
/// binding where it fits; None where it does not decide, and the
/// application is matched as it stands.
fn family(
    pattern: &Node,
    ground: &Node,
    binding: &mut Binding,
    variables: &BTreeSet<String>,
    sites: &IndexSet<NodeId>,
    ctx: Reading<'_>,
) -> Option<bool> {
    let name = &pattern.children()[0].text();
    let arg = read_at(&pattern.children()[1], binding, &ctx);
    let stands = binding.get(name).map(|s| value_read(s, ctx));
    if let Some(stands) = &stands {
        if stands.notation() == PROPERTY_OF {
            let mut at = Binding::new();
            at.insert(stands.text(), arg.clone());
            let filled = substitute_apart(&stands.children()[0], &at, &ctx);
            // At a letter still to be bound, a "there is"'s own in u =
            // E(s), the rule there is matched, which binds it: E(s) with E
            // the map n ↦ 2n meets 2m at s := m. A rule naming the page's
            // letter of the pattern's is compared as written
            // (`names_its_letter`).
            if !names_its_letter(pattern, binding, &ctx)
                && is_variable(&arg, variables)
                && !binding.contains_key(&arg.text())
            {
                return Some(fit(&filled, ground, binding, variables, sites, ctx));
            }
            return Some(alike_top(&filled, ground, ctx));
        }
    }
    let plain = ground.notation() == pattern.notation()
        && ground.children().len() == 2
        && ground.children()[1].spelt_alike(&arg);
    if stands.is_none() && sites.contains(&pattern.id()) && arg.is_name() && !plain {
        binding.insert(*name, Node::property(&arg.text(), ground.clone()));
        return Some(true);
    }
    None
}

/// What a define with arguments stands for: `define S(m) := …` is a
/// function, and S(t) is its body with t for m; `define G(a, n) := …` is a
/// function of two, and G(s, t) is its body with s for a and t for n.
#[derive(Clone, Debug)]
pub struct Rule {
    /// The arguments, in the order the name takes them, each with its
    /// domain.
    pub params: Vec<Param>,
    /// The same arguments read where the define is written: each name with
    /// the sort its domain gives it, and the domain.
    pub read: Vec<ParamRead>,
    /// Whether the function takes one pair, whose two coordinates `params`
    /// are (`Define::pairs`): v(a, b) is v of the pair (a, b).
    pub on_pairs: bool,
    pub body: Node,
    /// What binds, from the grammar the body was read with
    /// (`Grammar::binders`).
    pub binders: Arc<FxIndexMap<NotationId, Binds>>,
}

/// One argument of a define, read: its name and its domain.
#[derive(Clone, Debug)]
pub struct ParamRead {
    pub name: Node,
    pub domain: Node,
}

impl Rule {
    /// The rule with `values` put for its arguments, in order; None where
    /// the count differs, and for a function on pairs at a point z not
    /// written as a pair, whose coordinates nothing names. A letter the body
    /// binds is kept apart from the values: `f(x) := Σ(k = 1 to x) 1/k` at k
    /// sums over another letter.
    pub fn at(&self, values: &[Node]) -> Option<Node> {
        let values = values_given(self.on_pairs, values)?;
        if values.len() != self.params.len() {
            return None;
        }
        let mut put = Binding::new();
        for (p, v) in self.params.iter().zip(values) {
            put.insert(Symbol::of(&p.name), v.clone());
        }
        Some(substitute_apart_by(&self.body, &put, &self.binders))
    }

    /// The applications the rule's body makes, with `values` put for its
    /// arguments (`at`): what reading it out there adds, and not those the
    /// values carry in (`Unfold::added`).
    pub fn applied_at(&self, values: &[Node]) -> Option<Vec<Node>> {
        Some(applications_placed(&self.body, &self.at(values)?))
    }

    /// The size of the matrix the rule defines, where it is one: a
    /// function of two arguments, the first on {1, …, n} and the second on
    /// {1, …, m}, whose value is a number, is an n × m matrix (`SYNTAX.md`,
    /// a matrix is a function of two arguments). None for any other rule.
    pub fn matrix_size(&self) -> Option<MatrixSize> {
        // A value by cases, `1 if x = r and y = s, 0 otherwise`, is read
        // before its sort is settled.
        if self.on_pairs || !matches!(self.body.sort().name(), Some("number" | "any")) {
            return None;
        }
        let domains: Vec<&Node> = self.read.iter().map(|p| &p.domain).collect();
        matrix_domains(&domains)
    }

    /// The map a define of one argument names, `the map sending x ∈ D to
    /// e` of `let h(x) = e, for x ∈ D`: what the name standing alone reads
    /// as where the tree it is compared with is a map, as `let h = (x ∈ D
    /// ↦ e)` reads (`SYNTAX.md`, the two forms of a function's define say
    /// the same), spelt as `like`, the map it is compared with. None for a
    /// rule of several arguments.
    pub fn map(&self, like: &Node) -> Option<Node> {
        let [param] = self.read.as_slice() else {
            return None;
        };
        Some(Node::of(
            like.spelling(),
            like.sort().clone(),
            vec![param.name.clone(), param.domain.clone(), self.body.clone()],
        ))
    }

    /// Whether the define's name standing alone reads as a map of two
    /// arguments (`map_of_two`): a matrix's does, and a function on pairs'.
    pub fn is_map_of_two(&self) -> bool {
        self.on_pairs || self.matrix_size().is_some()
    }

    /// The map of two arguments a define names, `the map sending x ∈ {1, …,
    /// n}, y ∈ {1, …, m} to …`: what the name of a matrix or of a function on
    /// pairs reads as standing alone, as a function of one argument reads as
    /// its rule. A function on pairs applied at a point not written as a pair
    /// is this map applied there, so that what its define says of the point
    /// is not lost. None for any other rule.
    pub fn map_of_two(&self) -> Option<Node> {
        let sort = match self.on_pairs {
            true => Sort::of("function"),
            false => {
                self.matrix_size()?;
                Sort::of("matrix")
            }
        };
        let [first, second] = self.read.as_slice() else {
            return None;
        };
        Some(Node::of(
            Spelling::new(MAP_OF_SEVERAL, NO_LITERAL),
            sort,
            vec![
                first.name.clone(),
                first.domain.clone(),
                second.name.clone(),
                second.domain.clone(),
                self.body.clone(),
            ],
        ))
    }
}

/// The size of the matrix a function on `domains` is, where its value is a
/// number: two domains {1, …, n} and {1, …, m} give an n × m matrix. None
/// for any other domains.
pub fn matrix_domains(domains: &[&Node]) -> Option<MatrixSize> {
    let [row, column] = domains else {
        return None;
    };
    Some(MatrixSize {
        rows: counted_from_one(row)?.clone(),
        columns: counted_from_one(column)?.clone(),
    })
}

/// The values an application to `args` gives a define's parameters: the
/// arguments themselves, or for a function on pairs the two coordinates of
/// the pair it is applied to; None at a point not written as a pair.
pub fn values_given(on_pairs: bool, args: &[Node]) -> Option<&[Node]> {
    match (on_pairs, args) {
        (false, _) => Some(args),
        (true, [pair]) if pair.notation() == PAIR => Some(pair.children()),
        (true, _) => None,
    }
}

/// Whether `node` applies its first part to the rest, as a define is
/// applied: f(x), G(a, n), and E(x, y) of a matrix a define writes entry by
/// entry (`Rule::matrix_size`), whose entry is its rule at x and y.
pub fn applies(node: &Node) -> bool {
    matches!(
        node.notation(),
        APPLICATION | APPLICATION_TO_SEVERAL | MATRIX_ENTRY
    )
}

/// The rows and columns of a matrix a define of two arguments names.
#[derive(Clone, Debug)]
pub struct MatrixSize {
    pub rows: Node,
    pub columns: Node,
}

/// The n of a range {1, …, n}; None for any other set.
fn counted_from_one(domain: &Node) -> Option<&Node> {
    match (domain.notation(), domain.children()) {
        (INTEGER_RANGE, [first, last])
            if first.notation() == NUMERAL && first.text() == "1" =>
        {
            Some(last)
        }
        _ => None,
    }
}

/// What a defined name stands for: a term, or a function's rule.
#[derive(Clone, Debug)]
pub enum Defined {
    Term(Node),
    Rule(Rule),
}

impl Defined {
    /// The letters free in what the name stands for: a rule's arguments are
    /// its own, and its domains may name others.
    pub fn free_names(
        &self,
        binders: &FxIndexMap<NotationId, Binds>,
    ) -> BTreeSet<String> {
        match self {
            Defined::Term(t) => free_names(t, binders),
            Defined::Rule(rule) => {
                let mut out = free_names(&rule.body, binders);
                out.retain(|n| !rule.params.iter().any(|p| p.name == *n));
                let domains = rule.read.iter().map(|p| &p.domain);
                out.extend(domains.flat_map(|d| free_names(d, binders)));
                out
            }
        }
    }
}

pub type Definitions = IndexMap<String, Defined>;

/// The tree with every defined name replaced by the term it names.
///
/// A define abbreviates and asserts nothing, so the two are one formula when
/// two formulas are compared: a step claiming `𝒫X = U ∪ T` and a theorem
/// concluding the same thing with the sets written out say the same thing. A
/// define may be written in terms of an earlier one, so this repeats, however
/// long the chain; a name met again inside its own value, which nothing stops
/// a file writing, is left as it stands.
///
/// A defined function is read where it is applied: S(k + 1) is the rule with
/// k + 1 for its parameter. Standing alone it is the rule itself, a property
/// with the parameter as its hole, which is what an item's function letter
/// is bound to where the item applies it under a binder. So `f : S → S` and
/// every f(r) lying in S are about one thing, however each is written.
///
/// A letter a binder holds is kept apart from what is written under it. With
/// `let M = k + 1`, "there is k ∈ ℤ with k = M" is "there is a ∈ ℤ with a =
/// k + 1", since the k of M is another letter.
pub fn expand(
    node: &Node,
    definitions: &Definitions,
    binders: &FxIndexMap<NotationId, Binds>,
) -> Node {
    if definitions.is_empty() {
        return node.clone();
    }
    let writing = WritingOut {
        definitions,
        binders,
    };
    writing.out(node, &mut Vec::new())
}

/// `node`, where it is a binder, with each letter it holds that is free in
/// what `definitions` write out under it spelt with another letter, as `expand`
/// keeps the two apart; any other node as it stands. A backend that writes a
/// define out as it reads down a tree takes each binder through this first.
pub fn binder_apart(
    node: &Node,
    definitions: &Definitions,
    binders: &FxIndexMap<NotationId, Binds>,
) -> Node {
    let writing = WritingOut {
        definitions,
        binders,
    };
    writing.held_apart(node, &[])
}

/// What `expand` writes out, and the binding notations it keeps apart from.
struct WritingOut<'a> {
    definitions: &'a Definitions,
    binders: &'a FxIndexMap<NotationId, Binds>,
}

impl WritingOut<'_> {
    /// `node` written out, inside the values of the names in `within`.
    fn out(&self, node: &Node, within: &mut Vec<Symbol>) -> Node {
        if node.is_name() {
            return self.name_out(node, within);
        }
        if applies(node) && node.children().len() >= 2 && node.children()[0].is_name() {
            let name = node.children()[0].text();
            if let Some(Defined::Rule(rule)) = self.definition(&name, within) {
                let values: Vec<Node> = node.children()[1..]
                    .iter()
                    .map(|c| self.out(c, within))
                    .collect();
                if let Some(at) = rule.at(&values) {
                    return self.value_out(&at, name, within);
                }
            }
        }
        if node.children().is_empty() {
            return node.clone();
        }
        let node = self.held_apart(node, within);
        node.with_children(
            node.children()
                .iter()
                .map(|c| self.out(c, within))
                .collect(),
        )
    }

    /// The name `node` written out where it stands alone.
    fn name_out(&self, node: &Node, within: &mut Vec<Symbol>) -> Node {
        let name = node.text();
        match self.definition(&name, within) {
            // A function of one argument standing alone is its rule, a
            // property with the argument as its hole. One of two has no such
            // reading, and its name stands as written, unless it is a matrix
            // or a function on pairs, which is its map of two arguments
            // (`Rule::map_of_two`).
            Some(Defined::Rule(rule)) if rule.is_map_of_two() => {
                match rule.map_of_two() {
                    Some(map) => self.value_out(&map, name, within),
                    None => node.clone(),
                }
            }
            Some(Defined::Rule(rule)) if rule.params.len() == 1 => {
                let property = Node::property(&rule.params[0].name, rule.body.clone());
                self.value_out(&property, name, within)
            }
            Some(Defined::Term(t)) => self.value_out(t, name, within),
            _ => node.clone(),
        }
    }

    /// `value`, which `name` stands for, written out.
    fn value_out(&self, value: &Node, name: Symbol, within: &mut Vec<Symbol>) -> Node {
        within.push(name);
        let out = self.out(value, within);
        within.pop();
        out
    }

    /// What `name` stands for; None inside its own value.
    fn definition(&self, name: &Symbol, within: &[Symbol]) -> Option<&Defined> {
        match within.contains(name) {
            true => None,
            false => self.definitions.get(name.as_str()),
        }
    }

    /// `node`, where it is a binder, with each letter it holds that is free
    /// in what will be written under it, or is itself a defined name, spelt
    /// with another letter; any other node as it stands.
    fn held_apart(&self, node: &Node, within: &[Symbol]) -> Node {
        let held: Vec<Symbol> =
            match (node.notation(), self.binders.get(&node.notation())) {
                (PROPERTY_OF, _) => vec![node.text()],
                (_, Some(binds)) => binds
                    .held_of(node)
                    .into_iter()
                    .map(|at| &node.children()[at])
                    .filter(|letter| letter.is_name())
                    .map(|letter| letter.text())
                    .collect(),
                (_, None) => return node.clone(),
            };
        let coming = self.coming_in(node, within);
        let clash: BTreeSet<String> = held
            .iter()
            .filter(|l| {
                coming.contains(l.as_str()) || self.definitions.contains_key(l.as_str())
            })
            .map(|l| l.to_string())
            .collect();
        if clash.is_empty() {
            return node.clone();
        }
        let mut used = coming;
        used.extend(self.definitions.keys().cloned());
        let (PROPERTY_OF, [body]) = (node.notation(), node.children()) else {
            return bound_apart(node, &clash, &used, self.binders);
        };
        used.extend(body.names());
        let letter = fresh_letters()
            .into_iter()
            .find(|c| !used.contains(c))
            .unwrap_or_default();
        let put =
            Binding::from_iter([(node.text(), Node::name(Sort::default(), &letter))]);
        Node::property(&letter, substitute_apart_by(body, &put, self.binders))
    }

    /// The letters free in the values that writing `node` out puts in it,
    /// those of the values' own defined names among them.
    fn coming_in(&self, node: &Node, within: &[Symbol]) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let mut reached: BTreeSet<String> = BTreeSet::new();
        let mut next: Vec<String> = node.names().into_iter().collect();
        while let Some(name) = next.pop() {
            let Some(defined) = self.definition(&Symbol::of(&name), within) else {
                continue;
            };
            if !reached.insert(name) {
                continue;
            }
            let free = defined.free_names(self.binders);
            next.extend(free.iter().cloned());
            out.extend(free);
        }
        out
    }
}

/// Letters a binder is renamed to, where a value put under it would be
/// caught.
pub fn fresh_letters() -> Vec<String> {
    let mut out: Vec<String> = ('a'..='z').map(|c| c.to_string()).collect();
    out.extend(('a'..='z').map(|c| format!("{c}'")));
    out
}

/// The tree with each bound name replaced by what it stands for, keeping
/// what a binder binds apart from what is put under it, which is the one
/// way a value is put into a tree: K's `there is g ∈ G with X = gH` at
/// X := gH is `there is a ∈ G with
/// gH = aH`, and never `there is g ∈ G with gH = gH`, which catches the g of
/// gH and says something else. A binder whose letter a value mentions is
/// spelt with a letter nothing there uses; one naming a letter the binding
/// replaces keeps it, as the letter is its own inside.
pub fn substitute_apart(node: &Node, binding: &Binding, ctx: &Context) -> Node {
    substitute_apart_by(node, binding, &ctx.binders)
}

/// The tree with each letter a binder in it holds that is one of `clash`
/// spelt with a letter neither `clash` nor `used` has, in the binder and
/// in its body: an item's `for all n ∈ ℕ, f(n) > 0` beside its free n is
/// `for all a ∈ ℕ, f(a) > 0`, so that what a citation puts for the free n
/// is never caught by the binder.
pub fn bound_apart(
    node: &Node,
    clash: &BTreeSet<String>,
    used: &BTreeSet<String>,
    binders: &FxIndexMap<NotationId, Binds>,
) -> Node {
    let held = binders
        .get(&node.notation())
        .map(|b| (b.held_of(node), b.body_of(node)));
    let mut spelt: IndexMap<usize, Node> = IndexMap::new();
    if let Some((held, _)) = &held {
        let mut taken: BTreeSet<String> = used.union(clash).cloned().collect();
        taken.extend(node.names().iter().map(|n| n.to_string()));
        for &at in held {
            let var = &node.children()[at];
            if !var.is_name() || !clash.contains(var.text().as_str()) {
                continue;
            }
            let letter = fresh_letters()
                .into_iter()
                .find(|c| !taken.contains(c))
                .unwrap_or_default();
            taken.insert(letter.clone());
            spelt.insert(at, renamed_letter(var, &letter));
        }
    }
    let respelt = Respelt::of(node, &spelt);
    let body = held.map(|(_, body)| body).unwrap_or_default();
    let children: Vec<Node> = node
        .children()
        .iter()
        .enumerate()
        .map(|(i, c)| {
            if let Some(fresh) = spelt.get(&i) {
                return fresh.clone();
            }
            let c = if body.contains(&i) {
                respelt.in_body(c, binders)
            } else {
                c.clone()
            };
            bound_apart(&c, clash, used, binders)
        })
        .collect();
    // A tree no binder in it renames is the tree itself, whose nodes keep
    // their identity (`Node::same`).
    if children.iter().zip(node.children()).all(|(a, b)| a.same(b)) {
        return node.clone();
    }
    node.with_children(children)
}

/// `substitute_apart` with only the table of what binds, which the grammar
/// keeps (`Grammar::binders`), for a place that has no matching context.
pub fn substitute_apart_by(
    node: &Node,
    binding: &Binding,
    binders: &FxIndexMap<NotationId, Binds>,
) -> Node {
    substitute_apart_from(node, binding, binders, &BTreeSet::new())
}

/// `substitute_apart_from` of a rule standing alone, `rule`, whose body is
/// `body`: x ↦ (b if x = a, x otherwise) at a := x is z ↦ (b if z = x, z
/// otherwise), and never x ↦ (b if x = x, x otherwise).
fn rule_substituted(
    rule: &Node,
    body: &Node,
    binding: &Binding,
    binders: &FxIndexMap<NotationId, Binds>,
    apart: &BTreeSet<String>,
) -> Node {
    let own = rule.text();
    let inner: Binding = binding
        .iter()
        .filter(|(k, _)| **k != own)
        .map(|(k, v)| (*k, v.clone()))
        .collect();
    let clashes = apart.contains(own.as_str())
        || inner.iter().any(|(_, v)| v.names().contains(own.as_str()));
    if !clashes {
        let body = substitute_apart_from(body, &inner, binders, apart);
        return Node::property(&own, body);
    }
    let mut used = body.names();
    used.extend(binding.values().flat_map(|v| v.names()));
    used.extend(apart.iter().cloned());
    used.insert(own.to_string());
    let letter = fresh_letters()
        .into_iter()
        .find(|c| !used.contains(c))
        .unwrap_or_default();
    let respelt = Respelt::one(own, Symbol::of(&letter));
    let body = respelt.in_body(body, binders);
    let body = substitute_apart_from(&body, &respelt.values(inner), binders, apart);
    Node::property(&letter, body)
}

/// The sort a rule's body gives the letter it binds.
pub(crate) fn letter_sort(body: &Node, letter: Symbol) -> Sort {
    body.walk()
        .into_iter()
        .find(|n| n.is_name() && n.text() == letter)
        .map_or_else(Sort::unknown, |n| n.sort().clone())
}

/// `substitute_apart_by` with each bound letter also kept apart from the
/// names in `apart`, which renames it alike in two trees written out side by
/// side: "F(3k) is even" and "F(n) is even", each written out as its meaning
/// bound by k, are compared once the substitution n = 3k puts one into the
/// other, which a k renamed in the first alone would not let them be.
///
/// A group put for a group takes the elements too: where G is put for P, an
/// element of P is one of G (`groups_put`).
pub fn substitute_apart_from(
    node: &Node,
    binding: &Binding,
    binders: &FxIndexMap<NotationId, Binds>,
    apart: &BTreeSet<String>,
) -> Node {
    let groups = groups_put(binding);
    if groups.is_empty() {
        return put_apart_from(node, binding, binders, apart);
    }
    put_apart_from(&node.with_groups(&groups), binding, binders, apart)
}

/// Each group the binding puts another for, with the other: a letter given
/// the name of a group whose elements the name's sort says are its own.
pub(crate) fn groups_put(binding: &Binding) -> FxIndexMap<Symbol, Symbol> {
    binding
        .iter()
        .filter(|(letter, value)| {
            value.is_name() && value.text() != **letter && is_group_named(value)
        })
        .map(|(letter, value)| (*letter, value.text()))
        .collect()
}

/// The letters a binder was given in place of its own, and what its body is
/// with them. Another letter for a bound name changes how the name is spelt
/// and nothing else: what each place in the body says of it, as that it is
/// an element of the group P, stays as that place has it, where the name in
/// the binder's own hole may say nothing yet.
pub(crate) struct Respelt {
    /// Each letter replaced, with the one put for it.
    letters: FxIndexMap<Symbol, Symbol>,
    /// Those that are a group's own name, whose elements go with it.
    groups: FxIndexMap<Symbol, Symbol>,
}

impl Respelt {
    /// The letters the binder `node` is given, `spelt` by the place of each.
    pub(crate) fn of(node: &Node, spelt: &IndexMap<usize, Node>) -> Respelt {
        let given: Binding = spelt
            .iter()
            .map(|(&at, fresh)| (node.children()[at].text(), fresh.clone()))
            .collect();
        Respelt {
            letters: given.iter().map(|(old, new)| (*old, new.text())).collect(),
            groups: groups_put(&given),
        }
    }

    /// The one letter of a rule, `old`, spelt `new`.
    fn one(old: Symbol, new: Symbol) -> Respelt {
        Respelt {
            letters: FxIndexMap::from_iter([(old, new)]),
            groups: FxIndexMap::default(),
        }
    }

    /// The name in a hole of the binder, of the groups as they are spelt.
    pub(crate) fn binder(&self, name: &Node) -> Node {
        name.with_groups(&self.groups)
    }

    /// `binding` as it goes into the body so spelt. A value for a new letter
    /// is left out: the tree did not write that letter, so the value was for
    /// nothing in it and would now be put for the letter. Each letter
    /// replaced is given its new one, which nothing in the body is left to
    /// take, so that a binder further in, which looks at the values for the
    /// letters to keep off, does not take the new letter for its own and
    /// write the sum over a of t(a), less a.
    pub(crate) fn values(&self, binding: Binding) -> Binding {
        let kept = binding
            .into_iter()
            .filter(|(k, _)| !self.letters.values().any(|new| new == k));
        let spelt = self
            .letters
            .iter()
            .map(|(old, new)| (*old, Node::name(Sort::unknown(), new)));
        kept.chain(spelt).collect()
    }

    /// `body`, which the letters are bound in, with each spelt anew. None of
    /// the new letters is one `body` writes, so no binder in it catches one.
    pub(crate) fn in_body(
        &self,
        body: &Node,
        binders: &FxIndexMap<NotationId, Binds>,
    ) -> Node {
        if self.letters.is_empty() {
            return body.clone();
        }
        respelt_in(&body.with_groups(&self.groups), &self.letters, binders)
    }
}

/// `node` with each of `letters` that is free in it spelt anew.
fn respelt_in(
    node: &Node,
    letters: &FxIndexMap<Symbol, Symbol>,
    binders: &FxIndexMap<NotationId, Binds>,
) -> Node {
    if node.is_name() {
        return match letters.get(&node.text()) {
            Some(new) => Node::name(node.sort().clone(), new),
            None => node.clone(),
        };
    }
    if letters.is_empty() || node.children().is_empty() {
        return node.clone();
    }
    // A rule standing alone binds the letter it holds as its text.
    let (own, body): (Vec<Symbol>, Vec<usize>) = match binders.get(&node.notation()) {
        _ if node.notation() == PROPERTY_OF => (vec![node.text()], vec![0]),
        Some(b) => {
            let held = b.held_of(node);
            let names = held.iter().map(|&at| node.children()[at].text());
            (names.collect(), [held.clone(), b.body_of(node)].concat())
        }
        None => (Vec::new(), Vec::new()),
    };
    let inner: FxIndexMap<Symbol, Symbol> = letters
        .iter()
        .filter(|(old, _)| !own.contains(*old))
        .map(|(old, new)| (*old, *new))
        .collect();
    let children: Vec<Node> = node
        .children()
        .iter()
        .enumerate()
        .map(|(i, c)| {
            let letters = if body.contains(&i) { &inner } else { letters };
            respelt_in(c, letters, binders)
        })
        .collect();
    // A tree that writes none of them is the tree itself, whose nodes keep
    // their identity (`Node::same`).
    if children.iter().zip(node.children()).all(|(a, b)| a.same(b)) {
        return node.clone();
    }
    node.with_children(children)
}

/// The bound name `var` under another letter; a group's own name is then
/// the name of the group its elements are of.
pub(crate) fn renamed_letter(var: &Node, letter: &str) -> Node {
    let fresh = Node::name(var.sort().clone(), letter);
    if !is_group_named(var) {
        return fresh;
    }
    fresh.with_groups(&FxIndexMap::from_iter([(var.text(), Symbol::of(letter))]))
}

/// Whether a name is a group's own: a set of the elements of the group of
/// that name, as a subgroup's name is not.
fn is_group_named(name: &Node) -> bool {
    let Some(Whole::Set(member)) = name.sort().full() else {
        return false;
    };
    matches!(&**member, Whole::GroupElement(Some(group)) if *group == name.text())
}

/// `substitute_apart_from`, with the elements' groups as the tree has them.
fn put_apart_from(
    node: &Node,
    binding: &Binding,
    binders: &FxIndexMap<NotationId, Binds>,
    apart: &BTreeSet<String>,
) -> Node {
    if node.notation() == NAME || node.notation() == NUMERAL {
        return binding
            .get(&node.text())
            .cloned()
            .unwrap_or_else(|| node.clone());
    }
    // A leaf that is no name holds nothing to put in, and a literal keeps the
    // term it stands for, which a rebuilt node would not.
    if node.children().is_empty() {
        return node.clone();
    }
    // A rule standing alone binds the letter it holds as its text.
    if let (PROPERTY_OF, [body]) = (node.notation(), node.children()) {
        return rule_substituted(node, body, binding, binders, apart);
    }
    let (held, body) = match binders.get(&node.notation()) {
        Some(b) => (b.held_of(node), b.body_of(node)),
        None => (Vec::new(), Vec::new()),
    };
    if held.is_empty() || held.iter().any(|&at| !node.children()[at].is_name()) {
        return node.with_children(
            node.children()
                .iter()
                .map(|c| put_apart_from(c, binding, binders, apart))
                .collect(),
        );
    }
    let own: BTreeSet<Symbol> =
        held.iter().map(|&at| node.children()[at].text()).collect();
    let inner: Binding = binding
        .iter()
        .filter(|(k, _)| !own.contains(*k))
        .map(|(k, v)| (*k, v.clone()))
        .collect();
    let mut used = node.names();
    for v in binding.values() {
        used.extend(v.names());
    }
    used.extend(apart.iter().cloned());
    let mut spelt: IndexMap<usize, Node> = IndexMap::new();
    for &at in &held {
        let var = &node.children()[at];
        let clashes = apart.contains(var.text().as_str())
            || inner
                .values()
                .any(|v| v.names().contains(var.text().as_str()));
        if clashes {
            let letter = fresh_letters()
                .into_iter()
                .find(|c| !used.contains(c))
                .unwrap_or_default();
            spelt.insert(at, renamed_letter(var, &letter));
            used.insert(letter);
        }
    }
    let respelt = Respelt::of(node, &spelt);
    let inner = respelt.values(inner);
    let children = node
        .children()
        .iter()
        .enumerate()
        .map(|(i, c)| {
            if held.contains(&i) {
                respelt.binder(spelt.get(&i).unwrap_or(c))
            } else if body.contains(&i) {
                put_apart_from(&respelt.in_body(c, binders), &inner, binders, apart)
            } else {
                put_apart_from(c, binding, binders, apart)
            }
        })
        .collect();
    node.with_children(children)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::corpus::Within;
    use crate::formula::notation_id::NO_LITERAL;
    use crate::formula::Sort;
    use crate::notations::{EQUALS, IN, MAP, PLUS, WITHOUT};

    fn name(letter: &str) -> Node {
        Node::name(Sort::of("set"), letter)
    }

    fn made(spelling: Spelling, children: Vec<Node>) -> Node {
        Node::of(spelling, Sort::of("set"), children)
    }

    fn member(a: Node, set: Node) -> Node {
        made(IN, vec![a, set])
    }

    fn without(a: Node, b: Node) -> Node {
        made(WITHOUT, vec![a, b])
    }

    fn plus(a: Node, b: Node) -> Node {
        made(PLUS, vec![a, b])
    }

    fn equal(a: Node, b: Node) -> Node {
        made(EQUALS, vec![a, b])
    }

    fn variables(names: &[&str]) -> BTreeSet<String> {
        names.iter().map(|n| n.to_string()).collect()
    }

    /// S defined as A ∖ B.
    fn s_is_a_without_b() -> Unfolds {
        let mut defines = Definitions::new();
        defines.insert(
            "S".to_string(),
            Defined::Term(without(name("A"), name("B"))),
        );
        Unfolds { defines }
    }

    fn fitted(
        pattern: &Node,
        ground: &Node,
        letters: &[&str],
        ctx: Reading<'_>,
    ) -> Option<Binding> {
        let sites = IndexSet::new();
        match_tree(
            pattern,
            ground,
            &Binding::new(),
            &variables(letters),
            &sites,
            ctx,
        )
    }

    fn bound(binding: &Binding, letter: &str) -> String {
        binding[&Symbol::of(letter)].shape().to_string()
    }

    #[test]
    fn a_name_is_read_out_where_the_pattern_asks_for_what_it_names() {
        let ctx = Context::default();
        let unfolds = s_is_a_without_b();
        let pattern = member(name("u"), without(name("X"), name("Y")));
        let ground = member(name("i"), name("S"));
        let read = Reading::with(&ctx, &unfolds);
        let binding = fitted(&pattern, &ground, &["u", "X", "Y"], read)
            .expect("S read as A ∖ B fits X ∖ Y");
        assert_eq!(bound(&binding, "u"), name("i").shape());
        assert_eq!(bound(&binding, "X"), name("A").shape());
        assert_eq!(bound(&binding, "Y"), name("B").shape());
        // As written, without the define, nothing fits.
        let plain = Reading::plain(&ctx);
        assert!(fitted(&pattern, &ground, &["u", "X", "Y"], plain).is_none());
    }

    #[test]
    fn a_variable_binds_the_page_s_term_as_written() {
        let ctx = Context::default();
        let unfolds = s_is_a_without_b();
        let pattern = member(name("u"), name("X"));
        let ground = member(name("i"), name("S"));
        let read = Reading::with(&ctx, &unfolds);
        let binding = fitted(&pattern, &ground, &["u", "X"], read).expect("it fits");
        assert_eq!(bound(&binding, "X"), name("S").shape());
    }

    #[test]
    fn a_defined_function_applied_is_read_as_its_rule_at_the_values() {
        let ctx = Context::default();
        // g(x) := x + 1
        let rule = Rule {
            params: vec![Param {
                name: "x".to_string(),
                domain: "ℕ".to_string(),
                within: Within::Members,
                said: "x ∈ ℕ".to_string(),
            }],
            read: Vec::new(),
            on_pairs: false,
            body: plus(name("x"), Node::numeral("1")),
            binders: Arc::new(FxIndexMap::default()),
        };
        let mut defines = Definitions::new();
        defines.insert("g".to_string(), Defined::Rule(rule));
        let unfolds = Unfolds { defines };
        let applied = made(
            Spelling::new(APPLICATION, NO_LITERAL),
            vec![name("g"), Node::numeral("3")],
        );
        let pattern = plus(name("a"), name("b"));
        let read = Reading::with(&ctx, &unfolds);
        let binding = fitted(&pattern, &applied, &["a", "b"], read)
            .expect("g(3) read as 3 + 1 fits a + b");
        assert_eq!(bound(&binding, "a"), Node::numeral("3").shape());
        assert_eq!(bound(&binding, "b"), Node::numeral("1").shape());
    }

    #[test]
    fn an_identity_element_spelt_as_a_define_is_dropped() {
        let mut ctx = Context::default();
        ctx.identities.insert(
            PLUS,
            IdentityElement {
                element: "0".to_string(),
                holes: vec![1],
                pattern: 0,
            },
        );
        let mut defines = Definitions::new();
        defines.insert("Z".to_string(), Defined::Term(Node::numeral("0")));
        let unfolds = Unfolds { defines };
        let none = IndexMap::new();
        let met = alike_how(
            &plus(name("x"), name("Z")),
            &name("x"),
            Reading::with(&ctx, &unfolds),
            &none,
            &none,
        )
        .expect("x + Z, Z := 0, meets x");
        // Z is read out where it stands, then x + 0 is x.
        let made: Vec<(&str, &[usize])> = met
            .first
            .iter()
            .map(|c| match &c.rewrite {
                Rewrite::ReadOut(u) => (u.name.as_str(), c.at.as_slice()),
                Rewrite::Dropped(_) => ("dropped", c.at.as_slice()),
                _ => ("other", c.at.as_slice()),
            })
            .collect();
        assert_eq!(made, vec![("Z", &[1][..]), ("dropped", &[][..])]);
        assert!(met.second.is_empty());
    }

    #[test]
    fn a_letter_bound_by_name_meets_the_term_the_name_reads_as() {
        let ctx = Context::default();
        let unfolds = s_is_a_without_b();
        let pattern = equal(name("X"), name("X"));
        let ground = equal(name("S"), without(name("A"), name("B")));
        let read = Reading::with(&ctx, &unfolds);
        let binding = fitted(&pattern, &ground, &["X"], read)
            .expect("X is S, and S read out is A ∖ B");
        assert_eq!(bound(&binding, "X"), name("S").shape());
        let plain = Reading::plain(&ctx);
        assert!(fitted(&pattern, &ground, &["X"], plain).is_none());
    }

    #[test]
    fn a_meeting_records_where_a_define_was_read_out() {
        let ctx = Context::default();
        let unfolds = s_is_a_without_b();
        let none = IndexMap::new();
        let read_out = without(name("A"), name("B"));
        let met = alike_how(
            &member(name("i"), name("S")),
            &member(name("i"), read_out.clone()),
            Reading::with(&ctx, &unfolds),
            &none,
            &none,
        )
        .expect("i ∈ S meets i ∈ A ∖ B");
        assert_eq!(
            met.first,
            vec![Rewritten {
                rewrite: Rewrite::ReadOut(Unfold {
                    name: "S".to_string(),
                    read: read_out.clone(),
                    added: Vec::new(),
                }),
                at: vec![1],
            }]
        );
        // The first tree with the read-out made is the second.
        let made = met
            .with_unfolded(&member(name("i"), name("S")), Tree::First, &ctx)
            .expect("the place is in the tree");
        assert_eq!(made.shape(), member(name("i"), read_out).shape());
    }

    #[test]
    fn a_part_is_read_out_where_that_respells_the_node() {
        // A product over a set holding a range is the product from one end
        // to the other: over(R, t) with R := range(1, n) is from-to(1, n, t).
        let spelt =
            |notation: &str| Spelling::new(NotationId::of(notation), NO_LITERAL);
        let (over, range, from_to) = (
            spelt("test-over"),
            spelt("test-range"),
            spelt("test-from-to"),
        );
        let mut ctx = Context::default();
        ctx.filled.insert(
            over,
            vec![Filled {
                hole: 1,
                inner: range,
                standard: from_to,
                places: vec![Source::Inner(1), Source::Inner(2), Source::Outer(2)],
            }],
        );
        let set = made(range, vec![Node::numeral("1"), name("n")]);
        let mut defines = Definitions::new();
        defines.insert("R".to_string(), Defined::Term(set.clone()));
        let unfolds = Unfolds { defines };
        let none = IndexMap::new();
        let written = made(over, vec![name("R"), name("t")]);
        let standard = made(from_to, vec![Node::numeral("1"), name("n"), name("t")]);
        let met = alike_how(
            &written,
            &standard,
            Reading::with(&ctx, &unfolds),
            &none,
            &none,
        )
        .expect("over(R, t), R := range(1, n), meets from-to(1, n, t)");
        // R read out at its place, then the product filled at the head.
        assert_eq!(
            met.first,
            vec![
                Rewritten {
                    rewrite: Rewrite::ReadOut(Unfold {
                        name: "R".to_string(),
                        read: set,
                        added: Vec::new(),
                    }),
                    at: vec![0],
                },
                Rewritten {
                    rewrite: Rewrite::Filled { from: over },
                    at: vec![],
                },
            ]
        );
        assert!(alike_how(&written, &standard, &ctx, &none, &none).is_none());
    }

    fn applied(f: &str, arg: Node) -> Node {
        made(Spelling::new(APPLICATION, NO_LITERAL), vec![name(f), arg])
    }

    #[test]
    fn a_defined_map_applied_is_read_as_its_rule_at_the_value() {
        let ctx = Context::default();
        // p := (s ∈ A ↦ s + 1)
        let map = made(
            Spelling::new(MAP, NO_LITERAL),
            vec![name("s"), name("A"), plus(name("s"), Node::numeral("1"))],
        );
        let mut defines = Definitions::new();
        defines.insert("p".to_string(), Defined::Term(map));
        let unfolds = Unfolds { defines };
        let pattern = plus(name("a"), name("b"));
        let read = Reading::with(&ctx, &unfolds);
        let binding = fitted(&pattern, &applied("p", name("t")), &["a", "b"], read)
            .expect("p(t) read as t + 1 fits a + b");
        assert_eq!(bound(&binding, "a"), name("t").shape());
        assert_eq!(bound(&binding, "b"), Node::numeral("1").shape());
    }

    #[test]
    fn a_function_letter_meets_a_defined_function_both_ways() {
        let mut ctx = Context::default();
        ctx.props.insert(APPLICATION, "function".to_string());
        // f(x) := F(x)
        let rule = Rule {
            params: vec![Param {
                name: "x".to_string(),
                domain: "ℝ".to_string(),
                within: Within::Members,
                said: "x ∈ ℝ".to_string(),
            }],
            read: Vec::new(),
            on_pairs: false,
            body: applied("F", name("x")),
            binders: Arc::new(FxIndexMap::default()),
        };
        let mut defines = Definitions::new();
        defines.insert("f".to_string(), Defined::Rule(rule));
        let unfolds = Unfolds { defines };
        let ways = match_every_way(
            &applied("G", name("u")),
            &applied("f", name("y")),
            &Binding::new(),
            &variables(&["G", "u"]),
            &IndexSet::new(),
            Reading::with(&ctx, &unfolds),
        );
        let gs: Vec<String> = ways.iter().map(|b| bound(b, "G")).collect();
        assert_eq!(
            gs,
            vec![name("f").shape().to_string(), name("F").shape().to_string()]
        );
    }

    #[test]
    fn a_rule_met_again_as_its_define_is_bound_to_the_name() {
        let ctx = Context::default();
        // f(x) := F(x)
        let rule = Rule {
            params: vec![Param {
                name: "x".to_string(),
                domain: "ℝ".to_string(),
                within: Within::Members,
                said: "x ∈ ℝ".to_string(),
            }],
            read: Vec::new(),
            on_pairs: false,
            body: applied("F", name("x")),
            binders: Arc::new(FxIndexMap::default()),
        };
        let mut defines = Definitions::new();
        defines.insert("f".to_string(), Defined::Rule(rule));
        // e := a + 1
        defines.insert("e".to_string(), Defined::Term(plus(name("a"), name("1"))));
        let unfolds = Unfolds { defines };
        let met_as = |first: Node, ground: &str| {
            let mut seed = Binding::new();
            seed.insert(Symbol::of("G"), first);
            let ways = match_every_way(
                &name("G"),
                &name(ground),
                &seed,
                &variables(&["G"]),
                &IndexSet::new(),
                Reading::with(&ctx, &unfolds),
            );
            ways.iter().map(|b| bound(b, "G")).collect::<Vec<String>>()
        };
        // x ↦ F(x), which has no domain, is f on ℝ.
        assert_eq!(
            met_as(Node::property("x", applied("F", name("x"))), "f"),
            vec![name("f").shape().to_string()]
        );
        // a + 1, met again as e, stays as it was first met.
        let sum = plus(name("a"), name("1"));
        assert_eq!(met_as(sum.clone(), "e"), vec![sum.shape().to_string()]);
    }

    #[test]
    fn nothing_is_read_out_without_defines() {
        let ctx = Context::default();
        let none = IndexMap::new();
        let met = alike_how(
            &member(name("i"), name("S")),
            &member(name("i"), without(name("A"), name("B"))),
            &ctx,
            &none,
            &none,
        );
        assert!(met.is_none());
    }
}
