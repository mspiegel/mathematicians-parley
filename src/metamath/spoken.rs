//! A kernel term said back in the page's notation, for a message.
//!
//! The elaborator holds terms as set.mm writes them, and a message naming
//! one in that spelling, `( p ` x ) e. RR`, makes the reader translate it.
//! Each notation's `target` says what kernel term its pattern builds, holes
//! numbered, so the same table read the other way says which pattern a term
//! came from: the term is matched against each target, what fills each hole
//! is said back the same way, and the tree is printed (`Grammar::print`).
//! A name is the page name the proof gave the kernel term, a numeral its
//! digits, and a library function its application.
//!
//! A term no target reads, as a lemma's own construct may be, is said in
//! the kernel's spelling whole: half a translation would read as page text
//! and mean something else.

use std::cmp::Reverse;
use std::sync::Arc;

use indexmap::IndexMap;

use crate::checker::shapes::SQUARE;
use crate::formula::notation::Repeat;
use crate::formula::notation_id::Spelling;
use crate::formula::page::{read_back, Sentence};
use crate::formula::symbol::Symbol;
use crate::formula::{
    wanted_reading, Grammar, Node, Notation, Sort, Whole, RING_ELEMENT,
};
use crate::notations::{
    APPLICATION, APPLICATION_TO_SEVERAL, EQUALITY, FOR_ALL_GROUPS, IS_A_GROUP,
    MEMBERSHIP, THERE_IS_GROUP,
};
use crate::outcome::{Built, Checked, Declined};
use crate::rules::NUMERALS;
use crate::sorts::powers::needs_not_be_whole;
use crate::t;
use crate::targets::{is_context, is_hole, repeated, shape_part, GROUP, GROUP_PARTS};
use crate::term::Rpn;
use crate::term::Term;

use super::reading::page_letter;
use super::state::{fit, Binding, Elaborator};
use crate::formula::grammar::sort_in_full;
use crate::formula::Sorts;
use crate::metamath::Kind;
use crate::notations::{NUMBER_SYSTEMS, WITHOUT};

/// A `metamath-builds` read as a tree: a hole, numbered from 1, a label applied to
/// what it takes, or a part of a structure a `let` line introduced, which
/// stands for the kernel term the theorem gave it (`@op`).
enum Pattern {
    Hole(usize),
    Apply(String, Vec<Pattern>),
    Fixed(Rpn),
    /// The part of a group with this label, `+g` for `@op`: that part of any
    /// one structure, the same for every part the target takes.
    GroupPart(&'static str),
    /// The group itself, `@group`: the one structure its parts are taken of.
    Group,
    /// A part of the shape of what fills a hole, `@rows1`: whatever stands
    /// there, since the hole's term fixes it, and the term read back is
    /// compared whole.
    Shape,
    /// A set variable the target writes itself, as a phrase's meaning binds
    /// one: where a binder of the target binds it, any letter the term's
    /// binder at that place binds; elsewhere that letter itself.
    Letter(Rpn),
}

/// A letter a binder of a target binds, and the letter the term's binder at
/// the same place binds, for as long as the two are matched under it
/// (`Elaborator::fills_target`).
struct BoundPair {
    target: Rpn,
    term: Rpn,
}

/// What a target's holes and its group's parts stand for in a term it builds.
#[derive(Default)]
struct Filled {
    /// What fills each hole, in hole order, as far as they are found.
    holes: Vec<Option<Term>>,
    /// The structure the group's parts are of.
    structure: Option<Rpn>,
}

/// What a binder around a part says of a letter it binds, as the page reads
/// it inside that binder.
#[derive(Clone)]
struct BoundAs {
    /// The sort of what the binder's domain holds, where it says.
    sort: Sort,
    /// Whether the domain holds numbers that need not be whole, which makes
    /// a power to the letter a real power (`sorts::powers`).
    real: bool,
    /// The kernel term the letter names, where that is no variable: the set
    /// and the identity of a group a quantifier binds.
    names: Option<Rpn>,
}

/// `sorts` with a bound letter among numbers that need not be whole as its
/// binder says, over what the lines say of a letter of that name.
fn said_real(sorts: &mut Sorts, letter: &str, said: &BoundAs) {
    sorts.set_real(letter, said.real);
}

/// The sort the pattern's `sort` line gives the letter it binds: in full
/// where it names no sort variable, and otherwise by its category alone, as
/// the page reads the f "there is f : X → Y" binds where X and Y say
/// nothing of their members: a function.
fn bound_sort(n: &Notation) -> Sort {
    let held = n
        .binds
        .as_ref()
        .and_then(|b| b.held_in(n.holes.len()).first().copied());
    let said = n.sort.as_deref().and_then(|line| {
        let holes = line.split('→').next()?;
        holes.split(',').nth(held?).map(str::trim)
    });
    let Some(said) = said else {
        return Sort::none();
    };
    Whole::read(said)
        .and_then(Sort::whole)
        .or_else(|| said.split_whitespace().next().map(Sort::of))
        .unwrap_or_else(Sort::none)
}

/// How many of a term's readings a caller asks for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Asked {
    /// The first the page reads back as itself.
    First,
    /// Every one, in the order they are tried.
    Every,
}

/// A term matched against one reading's target, and what the parts of it a
/// binder's domain fills are read as.
struct Parts<'a> {
    reading: &'a Reading,
    /// The category the reading's pattern is given only where a hole wants
    /// it, if it is one such; and an element of a ring for any pattern where
    /// one is wanted.
    wanted: Option<&'a str>,
    /// What fills each hole of the target, in hole order.
    holes: &'a [Term],
    /// What each hole's place wants, from the notation's holes.
    hole_wants: &'a [Option<&'a str>],
    /// The holes holding a letter the reading binds.
    binding_at: &'a [usize],
    /// The holes holding a domain of a bound letter.
    domain_at: &'a [usize],
    /// What each of `domain_at` is read as, in its order.
    domains: &'a [Node],
}

/// Every way of taking one node from each list, the first list's earliest
/// first; one empty choice where there are no lists.
fn combinations(choices: &[Vec<Node>]) -> Vec<Vec<Node>> {
    let mut out: Vec<Vec<Node>> = vec![Vec::new()];
    for options in choices {
        let mut next: Vec<Vec<Node>> = Vec::new();
        for taken in &out {
            for option in options {
                let mut one = taken.clone();
                one.push(option.clone());
                next.push(one);
            }
        }
        out = next;
    }
    out
}

/// The digits of a numeral as set.mm writes it: a digit's label, or
/// decimals `; A B` with A the digits before the last.
fn numeral(term: &Term) -> Option<String> {
    let label = term.label()?;
    if let Some((digit, _)) = NUMERALS.iter().find(|(_, l)| *l == label) {
        return term.children().is_empty().then(|| digit.to_string());
    }
    if label == "cdc" && term.children().len() == 2 {
        let before = numeral(&term.children()[0])?;
        let last = numeral(&term.children()[1])?;
        return (last.len() == 1).then(|| format!("{before}{last}"));
    }
    None
}

/// One way to read a term: the target a pattern builds, the notation and
/// literal its node has, and for a library function the name it applies.
#[derive(Clone)]
struct Reading {
    target: String,
    /// The notation record's and its literal, which the node read back is
    /// of.
    spelling: Spelling,
    applies: Option<String>,
    /// Where the pattern joins two neighbouring holes into a set the page
    /// never writes alone (`Grammar::joined_by`).
    joined: Option<Joined>,
}

/// Two neighbouring holes a pattern joins into one set: the first of them,
/// counted from 0, the set's notation, the notation of the node the pattern
/// builds, which is the one it spells, and the sort of the set's members,
/// which a letter running over it has.
#[derive(Clone)]
struct Joined {
    first: usize,
    by: Spelling,
    node: Spelling,
    member: Sort,
}

impl Reading {
    /// The pattern this reading is written by: the plain one of its
    /// spelling, the one joining a set, or the one leaving a bound letter
    /// out of the node, as a phrase binding one does (`Grammar::placed_by`).
    fn pattern<'g>(&self, g: &'g Grammar) -> Option<&'g Notation> {
        g.written_by(self.spelling)
            .or_else(|| g.joined_by(self.spelling))
            .or_else(|| g.placed_by(self.spelling))
    }

    /// The spelling of the node this reading builds.
    fn node_spelling(&self) -> Spelling {
        self.joined.as_ref().map_or(self.spelling, |j| j.node)
    }
}

/// A reading of the grammar's, with where it stands among them, the order
/// that settles readings of one length.
pub(super) struct Ranked {
    reading: Reading,
    place: usize,
    /// For a list's pattern, what reads it at more elements than it writes.
    list: Option<ListReading>,
}

/// What reads a list's pattern at more elements: the holes it writes, the
/// target each further element adds, and that target's last label, which a
/// term holds once for each element it adds.
struct ListReading {
    holes: usize,
    repeat: Repeat,
    last: String,
}

/// A list's pattern read at `count` elements, standing where its pattern
/// does.
struct ListAt {
    place: usize,
    count: usize,
    reading: Reading,
}

/// The order readings are tried in: the one saying most of the term first,
/// then by where its pattern stands, a list's at fewer elements first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct ReadingOrder {
    longer: Reverse<usize>,
    place: usize,
    count: usize,
}

impl ReadingOrder {
    fn of(reading: &Reading, place: usize, count: usize) -> ReadingOrder {
        ReadingOrder {
            longer: Reverse(reading.target.split_whitespace().count()),
            place,
            count,
        }
    }
}

impl Elaborator<'_> {
    /// The term as page text, or None where some part of it has no page
    /// reading.
    pub fn spoken(&self, rpn: &Rpn) -> Checked<Option<String>> {
        let node = self.page_node(&self.to_term(rpn))?;
        Ok(node.map(|node| self.g.print(&node)))
    }

    /// Each sentence read as the kernel term it is, said back, and read
    /// again; one that comes back as another term, or cannot be said, is
    /// kept in `said_back`.
    pub fn say_back(&mut self, sentences: &[Sentence], line: usize) -> Checked<()> {
        self.aside(|me| me.said_back_each(sentences, line))
    }

    /// `f`, leaving nothing behind of what reading does: reading a sentence
    /// may give a bound letter a kernel letter, and what a test reads it
    /// reads only to compare.
    pub fn aside<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let kept = (
            self.names.clone(),
            self.bound_as.clone(),
            self.written_as.clone(),
            self.identity_as.clone(),
            self.spare.clone(),
        );
        let out = f(self);
        (
            self.names,
            self.bound_as,
            self.written_as,
            self.identity_as,
            self.spare,
        ) = kept;
        out
    }

    fn said_back_each(&mut self, sentences: &[Sentence], line: usize) -> Checked<()> {
        for sentence in sentences {
            let node = self.read(sentence)?;
            let kernel = self.term(&node)?;
            let again = match self.page_node(&self.to_term(&kernel))? {
                Some(said) => {
                    // What the page would write, read as the page is read.
                    let back = match read_back(self.g, &said, &self.sorts_now)? {
                        Built(n) => Some(self.term(&n)?),
                        Declined(_) => None,
                    };
                    // A phrase said back binds the letters its meaning does,
                    // ε as k: one statement, its bound letters renamed.
                    let alike = back.is_some_and(|b| self.rebound(&b, &kernel));
                    (!alike).then(|| self.g.print(&said))
                }
                None => Some("(no page reading)".to_string()),
            };
            if let Some(said) = again {
                let path = self.thm.path.clone();
                if let Some(out) = &mut self.said_back {
                    out.push(format!(
                        "{path}:{line}  {sentence}  said back as  {said}"
                    ));
                }
            }
        }
        Ok(())
    }

    /// Every reading the grammar has, library functions first and then
    /// each notation's patterns, in the order they are tried
    /// (`ReadingOrder`), made once for an elaborator, since its grammar and
    /// targets do not change.
    pub(super) fn reading_table(&self) -> Vec<Ranked> {
        let mut table: Vec<Ranked> = Vec::new();
        for f in self.g.functions.values() {
            let notation = if f.arity == 1 {
                APPLICATION
            } else {
                APPLICATION_TO_SEVERAL
            };
            let Some(&spelling) = self.literals.get(&notation).and_then(|l| l.first())
            else {
                continue;
            };
            table.push(Ranked {
                reading: Reading {
                    target: f.builds.clone(),
                    spelling,
                    applies: Some(f.name.clone()),
                    joined: None,
                },
                place: table.len(),
                list: None,
            });
        }
        for (notation, entries) in &self.terms {
            for (at, entry) in entries.iter().enumerate() {
                let Some(target) = entry else { continue };
                let Some(&spelling) =
                    self.literals.get(notation).and_then(|l| l.get(at))
                else {
                    continue;
                };
                let reading = Reading {
                    target: target.clone(),
                    spelling,
                    applies: None,
                    joined: self.g.joined_by(spelling).and_then(|n| {
                        let j = n.joins.as_ref()?;
                        Some(Joined {
                            first: j.first - 1,
                            by: j.by.spelling,
                            node: n.spelling(),
                            member: bound_sort(n),
                        })
                    }),
                };
                let Some(written) = reading.pattern(self.g) else {
                    continue;
                };
                let list = written.repeat.as_ref().and_then(|r| {
                    let last = r.building.split_whitespace().last()?;
                    Some(ListReading {
                        holes: written.holes.len(),
                        repeat: r.clone(),
                        last: last.to_string(),
                    })
                });
                table.push(Ranked {
                    reading,
                    place: table.len(),
                    list,
                });
            }
        }
        table.sort_by_key(|r| ReadingOrder::of(&r.reading, r.place, 0));
        table
    }

    pub(super) fn page_node(&self, term: &Term) -> Checked<Option<Node>> {
        self.page_node_under(term, &IndexMap::new(), None)
    }

    /// `page_node` of a set, read where a set is wanted: `( A (,) B )` is
    /// the open interval (A, B), which reads as a pair anywhere else.
    pub(super) fn page_set(&self, term: &Term) -> Checked<Option<Node>> {
        self.page_node_under(term, &IndexMap::new(), Some("set"))
    }

    /// What a set the page writes as a term holds, read back with the sorts
    /// in scope and those of the letters `bound`; None where it reads as no
    /// set, or does not read.
    fn read_set_holds(
        &self,
        node: &Node,
        bound: &IndexMap<String, BoundAs>,
    ) -> Checked<Option<Sort>> {
        // A set with points taken out holds what the set holds: the x of
        // "for all x ∈ ℝ ∖ {0}" is a number, as the page reads it.
        if let ([from, _], true) = (node.children(), node.spelling() == WITHOUT) {
            return self.read_set_holds(from, bound);
        }
        // A number system holds numbers, as the page reader gives a letter
        // bound in one (`grammar`, a binder's letter): the x of "for all
        // x ∈ ℝ" is a number, and |x| its absolute value.
        if node.notation() == NUMBER_SYSTEMS {
            return Ok(Some(Sort::of("number")));
        }
        let mut sorts = self.sorts_now.clone();
        for (letter, said) in bound {
            if said.sort.name().is_some() {
                sorts.insert(Symbol::of(letter), said.sort.clone());
            }
            said_real(&mut sorts, letter, said);
        }
        // In full, as the page reader takes a set's sort: `the permutations
        // of X` reads as a `set`, and its notation says it holds functions.
        Ok(match read_back(self.g, node, &sorts)? {
            Built(read) => sort_in_full(self.g, &read).held(),
            Declined(_) => None,
        })
    }

    /// `page_node` of a part of a term, inside binders that introduce the
    /// letters `bound`: a part is read back with them as names, as the page
    /// reads it inside its binder, so the i of {i ∈ X : P(i)} is a letter and
    /// not the imaginary unit. Each letter has the sort of what its binder's
    /// domain holds where the domain says, as the page reads it: the k of
    /// "there is k ∈ H" is an element of the group H is a set of, and g·k
    /// reads as the group's product. A letter whose domain holds numbers
    /// that need not be whole is one, so 2^y over y ∈ ℝ reads back as the
    /// real power it is. `want` is the category the place the
    /// part fills wants, where a notation's hole says: a reading the page
    /// gives only where a hole wants it (`wanted`) is taken only there, so
    /// x + i·y is the point (x, y) where a point is wanted and a sum
    /// anywhere else.
    fn page_node_under(
        &self,
        term: &Term,
        bound: &IndexMap<String, BoundAs>,
        want: Option<&str>,
    ) -> Checked<Option<Node>> {
        Ok(self
            .page_nodes_under(term, bound, want, Asked::First)?
            .into_iter()
            .next())
    }

    /// A symbol a define gives by recursion, `f♯⁽ᵏ⁾`, where the term is the
    /// value at an index of the function made for it with some term in its
    /// slot (`symbol_function`): the page writes the symbol, not the
    /// function, which no notation reads. None for any other term.
    fn symbol_at(
        &self,
        term: &Term,
        bound: &IndexMap<String, BoundAs>,
    ) -> Checked<Option<Node>> {
        let ([index, function], Some("cfv")) = (term.children(), term.label()) else {
            return Ok(None);
        };
        let function = self.rpn(function);
        let Some(key) = self
            .symbol_functions
            .iter()
            .find_map(|(key, made)| (self.rebound(made, &function)).then_some(key))
        else {
            return Ok(None);
        };
        let Some(notation) = self.g.notations.iter().find(|n| n.name == key.notation)
        else {
            return Ok(None);
        };
        let slot = self.page_node_under(&self.to_term(&key.slot), bound, None)?;
        let index = self.page_node_under(index, bound, None)?;
        let (Some(slot), Some(index)) = (slot, index) else {
            return Ok(None);
        };
        Ok(Some(Node::of(
            notation.spelling(),
            Sort::none(),
            vec![slot, index],
        )))
    }

    /// A sentence the page writes of a group, whose structure it never names:
    /// `K is a group with operation · and identity i`, and a quantifier over
    /// groups. A group the quantifier binds has the letter the page gave its
    /// structure, and its identity the one the page gave with it; where a
    /// phrase's meaning bound them, the variable's own letter and one that
    /// nothing in reach has. None for any other term.
    fn said_of_groups(
        &self,
        term: &Term,
        bound: &IndexMap<String, BoundAs>,
    ) -> Checked<Option<Node>> {
        let is_grp = |t: &Term| t.label() == Some("cgrp");
        let part = |of: &Rpn, label: &str| t!(of, label, "cfv");
        let (notation, children) = match (term.label(), term.children()) {
            (Some("wcel"), [structure, groups]) if is_grp(groups) => {
                let structure = self.rpn(structure);
                let mut named = Vec::new();
                for label in ["cbs", "c0g"] {
                    let of = self.to_term(&part(&structure, label));
                    match self.page_node_under(&of, bound, None)? {
                        Some(node) if node.is_name() => named.push(node),
                        _ => return Ok(None),
                    }
                }
                (IS_A_GROUP, named)
            }
            (Some(label @ ("wral" | "wrex")), [body, var, groups])
                if is_grp(groups) =>
            {
                let Some(own) = var.variable() else {
                    return Ok(None);
                };
                let float = self.rpn(var);
                let letter = float
                    .alone()
                    .and_then(|f| self.written_as.get(f))
                    .map_or(own, String::as_str);
                let given = float.alone().and_then(|f| self.identity_as.get(f));
                let identity = match given {
                    Some(identity) => identity.as_str(),
                    None => match self.free_identity(letter, body, bound) {
                        Some(free) => free,
                        None => return Ok(None),
                    },
                };
                let structure = t!(float, "cv");
                let element = Whole::GroupElement(Some(Symbol::of(letter)));
                let elements = Whole::Set(Arc::new(element.clone()));
                let mut inner = bound.clone();
                for (name, whole, label) in
                    [(letter, elements, "cbs"), (identity, element, "c0g")]
                {
                    inner.insert(
                        name.to_string(),
                        BoundAs {
                            sort: Sort::whole(whole).unwrap_or_else(Sort::none),
                            real: false,
                            names: Some(part(&structure, label)),
                        },
                    );
                }
                let Some(body) = self.page_node_under(body, &inner, None)? else {
                    return Ok(None);
                };
                let name = |n: &str| Node::name(inner[n].sort.clone(), n);
                let notation = match label {
                    "wral" => FOR_ALL_GROUPS,
                    _ => THERE_IS_GROUP,
                };
                (notation, vec![name(letter), name(identity), body])
            }
            _ => return Ok(None),
        };
        let Some(&spelling) = self.literals.get(&notation).and_then(|l| l.first())
        else {
            return Ok(None);
        };
        let node = Node::of(spelling, Sort::none(), children);
        let back = read_back(self.g, &node, &self.sorts_under(bound))?;
        let alike = matches!(back, Built(back) if back.spelt_alike(&node));
        Ok(alike.then_some(node))
    }

    /// A letter for the identity of a group a phrase's meaning binds as
    /// `group`: one the page gives nothing in reach, and no variable of
    /// `body` is.
    fn free_identity(
        &self,
        group: &str,
        body: &Term,
        bound: &IndexMap<String, BoundAs>,
    ) -> Option<&'static str> {
        let within = self.rpn(body);
        ["e", "i", "j", "u", "v", "w"].into_iter().find(|letter| {
            let float = self.b.flabel.get(letter);
            *letter != group
                && !bound.contains_key(*letter)
                && !self.names.contains_key(*letter)
                && !float.is_some_and(|f| within.tokens().contains(&f))
        })
    }

    /// The readings of a term `page_node_under` tries, as many as `asked`
    /// says, in the order they are tried. A binder's domain is read every
    /// way it reads, since one kernel set may be two on the page: `cc` is ℂ
    /// and 𝔼², and only the plane makes the H of "there is H ∈ 𝔼² with H
    /// is on line QR" a point.
    fn page_nodes_under(
        &self,
        term: &Term,
        bound: &IndexMap<String, BoundAs>,
        want: Option<&str>,
        asked: Asked,
    ) -> Checked<Vec<Node>> {
        let rpn = self.rpn(term);
        let of_bound = bound.iter().find(|(_, b)| b.names.as_ref() == Some(&rpn));
        if let Some((letter, said)) = of_bound {
            return Ok(vec![Node::name(said.sort.clone(), letter)]);
        }
        // A name the proof gave this term; a part of a structure is held
        // under a name no page writes (`@op`), and is read by its notation.
        let named = |page: &str| {
            let page = page_letter(page);
            let sort = self.sorts_now.get(page).cloned().unwrap_or_else(Sort::none);
            Node::name(sort, page)
        };
        if let Some((page, _)) = self
            .names
            .iter()
            .find(|(page, kernel)| **kernel == rpn && !is_context(page))
        {
            return Ok(vec![named(page)]);
        }
        // A letter a binder introduced, by the name the page bound it under.
        if let Some(letter) = term.variable() {
            return Ok(vec![named(
                rpn.alone()
                    .and_then(|float| self.written_as.get(float))
                    .map_or(letter, String::as_str),
            )]);
        }
        let Some(label) = term.label() else {
            return Ok(Vec::new());
        };
        let kids = term.children();
        // A letter a binder introduced, used as a class.
        if label == "cv" && kids.len() == 1 {
            return self.page_nodes_under(&kids[0], bound, want, asked);
        }
        if let Some(digits) = numeral(term) {
            return Ok(vec![Node::numeral(&digits)]);
        }
        if let Some(symbol) = self.symbol_at(term, bound)? {
            return Ok(vec![symbol]);
        }
        if let Some(said) = self.said_of_groups(term, bound)? {
            return Ok(vec![said]);
        }
        // Every pattern that builds a term of this shape, the one saying most
        // of it first: ∠PQR is an absolute value too, and reads as an angle.
        // A list is read at each length the term could hold: no more
        // elements past the pattern's than the term has of what each one
        // adds last, `cun` for {a, b, c, d, e}.
        let table = self.readings.get_or_init(|| self.reading_table());
        let mut lists: Vec<ListAt> = Vec::new();
        for ranked in table {
            let Some(list) = &ranked.list else { continue };
            let most = rpn.tokens().iter().filter(|t| **t == list.last).count();
            let size = list.repeat.run.size;
            for times in 1..=most {
                let count = list.holes + times * size;
                lists.push(ListAt {
                    place: ranked.place,
                    count,
                    reading: Reading {
                        target: repeated(&ranked.reading.target, &list.repeat, count),
                        ..ranked.reading.clone()
                    },
                });
            }
        }
        let readings: Vec<&Reading> = if lists.is_empty() {
            table.iter().map(|r| &r.reading).collect()
        } else {
            let mut all: Vec<(ReadingOrder, &Reading)> = table
                .iter()
                .map(|r| (ReadingOrder::of(&r.reading, r.place, 0), &r.reading))
                .chain(lists.iter().map(|l| {
                    (ReadingOrder::of(&l.reading, l.place, l.count), &l.reading)
                }))
                .collect();
            all.sort_by_key(|(order, _)| *order);
            all.into_iter().map(|(_, r)| r).collect()
        };
        let mut read: Vec<Node> = Vec::new();
        for r in readings {
            let written = r.pattern(self.g);
            let wanted = written.and_then(|n| n.wanted.as_deref());
            if wanted.is_some() && wanted != want {
                continue;
            }
            let Some(filled) = self.matched(&r.target, term) else {
                continue;
            };
            let Some(mut holes) = filled.holes.into_iter().collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            // A square matrix's target builds its size once, and the page
            // writes it twice, the n × n identity matrix (`SQUARE`).
            if let Some(n) = written.filter(|n| SQUARE.contains(&n.name.as_str())) {
                if holes.len() + 1 == n.holes.len() {
                    if let Some(size) = holes.first().cloned() {
                        holes.insert(1, size);
                    }
                }
            }
            // `H is a subgroup of G` builds no term of G, whose subgroups
            // the target takes: G is the set of the group they are of.
            if let Some(structure) = filled
                .structure
                .filter(|_| written.is_some_and(|n| n.holes.len() == holes.len() + 1))
            {
                holes.push(self.to_term(&t!(structure, "cbs", "cfv")));
            }
            // What each part's place wants, from the notation's holes where
            // the node holds them (`Notation::node_hole`); a function applied
            // has its name in the first.
            let skip = usize::from(r.applies.is_some());
            let hole_wants: Vec<Option<&str>> = (0..holes.len())
                .map(|i| written.and_then(|n| n.node_hole(i + skip)))
                .collect();
            // The letters this reading binds are names in its parts, of the
            // sort its domain's elements have where a hole holds one.
            let binding_at: Vec<usize> = self
                .binders
                .get(&r.node_spelling().notation)
                .map(|b| b.held_in(holes.len()))
                .unwrap_or_default();
            // A binder's domain is read every way it reads, and each reading
            // is tried in turn as what the letter is a member of. The domain
            // is every hole that is neither a letter it binds nor where the
            // letter is its own.
            let body: Vec<usize> = written
                .and_then(|n| n.binds.as_ref())
                .map_or(Vec::new(), |b| b.body_in(holes.len()));
            let domain_at: Vec<usize> = if binding_at.is_empty() {
                Vec::new()
            } else {
                (0..holes.len())
                    .filter(|at| !binding_at.contains(at) && !body.contains(at))
                    .collect()
            };
            let mut choices: Vec<Vec<Node>> = Vec::new();
            for &at in &domain_at {
                let want = hole_wants[at];
                let every =
                    self.page_nodes_under(&holes[at], bound, want, Asked::Every)?;
                choices.push(every);
            }
            // A sum or a product that stands where an element of a ring is
            // wanted is the ring's, though its parts do not say so: 1 + 1.
            let wanted = wanted.or(want.filter(|w| *w == RING_ELEMENT));
            for domains in combinations(&choices) {
                let parts = Parts {
                    reading: r,
                    wanted,
                    holes: &holes,
                    hole_wants: &hole_wants,
                    binding_at: &binding_at,
                    domain_at: &domain_at,
                    domains: &domains,
                };
                if let Some(node) = self.read_parts(&parts, bound)? {
                    read.push(node);
                    if asked == Asked::First {
                        return Ok(read);
                    }
                }
            }
        }
        if !read.is_empty() {
            return Ok(read);
        }
        // A term no notation reads, said as the standard form puts it
        // (`rules::STANDARD`): set.mm's a =/= b is the page's not (a = b),
        // which the page says as a ≠ b.
        let [plain, _] = self.standard_rules();
        for rule in plain {
            if let Some(found) = fit(&rule.given, term, &Binding::new(), &rule.names) {
                if rule.gives.names().iter().all(|n| found.contains_key(n)) {
                    return self.page_nodes_under(
                        &rule.gives.substitute(&found),
                        bound,
                        want,
                        asked,
                    );
                }
            }
        }
        Ok(Vec::new())
    }

    /// The node one reading builds of a term, with a binder's domains read
    /// as `parts` says; None where a part does not read, or the page does
    /// not read the node back as itself.
    fn read_parts(
        &self,
        parts: &Parts,
        bound: &IndexMap<String, BoundAs>,
    ) -> Checked<Option<Node>> {
        let r = parts.reading;
        let domains = parts.domains;
        // Over a set two holes join, the letter is a member of it. A
        // domain written as more than a name, 𝒫{1, …, n} or U(k), holds
        // what the page reads it as holding, as the page's own reading of
        // the binder gives its letter (`grammar::set_written`).
        let domain_holds = match &r.joined {
            Some(j) => self.member_settled(&j.member, domains, bound)?,
            None => self
                .domains_hold(domains, bound)?
                .unwrap_or_else(Sort::none),
        };
        let real_name = |name: &str| match bound.get(name) {
            Some(said) => said.real,
            None => self.sorts_now.reals.contains(name),
        };
        let real = domains.iter().any(|d| needs_not_be_whole(d, &real_name));
        let mut inner = bound.clone();
        for at in parts.binding_at {
            let Some(hole) = parts.holes.get(*at) else {
                continue;
            };
            if let Some(letter) = self.page_node_under(hole, bound, None)? {
                if letter.is_name() {
                    inner.insert(
                        letter.text().to_string(),
                        BoundAs {
                            sort: domain_holds.clone(),
                            real,
                            names: None,
                        },
                    );
                }
            }
        }
        let mut children: Vec<Node> = Vec::new();
        for (at, (h, w)) in parts.holes.iter().zip(parts.hole_wants).enumerate() {
            let w = self.side_wants(parts, at, &inner)?.or(*w);
            match parts.domain_at.iter().position(|d| *d == at) {
                Some(i) => children.push(domains[i].clone()),
                None => match self.page_node_under(h, &inner, w)? {
                    Some(child) => children.push(child),
                    None => return Ok(None),
                },
            }
        }
        if let Some(name) = &r.applies {
            children.insert(0, Node::name(Sort::none(), name));
        }
        // Two holes the pattern joins are one set in the node, where the
        // first of them stood, as the page reads them.
        if let Some(j) = &r.joined {
            let joined: Vec<Node> = children.drain(j.first..j.first + 2).collect();
            children.insert(j.first, Node::of(j.by, Sort::none(), joined));
        }
        let node = Node::of(r.node_spelling(), Sort::none(), children);
        // A reading is the page's only where the page reads it back as
        // itself: |xc| is a distance between points, and of two numbers
        // the page reads nothing, so |x − c| is the reading.
        let Built(back) = read_back(self.g, &node, &self.sorts_under(bound))? else {
            return Ok(None);
        };
        // A reading the page gives only where a hole wants it, the open
        // interval of `(a, b)`, is read back as that hole reads it.
        let back = match parts.wanted {
            Some(want) => wanted_reading(self.g, &back, want, &self.sorts_now.rings)
                .unwrap_or(back),
            None => back,
        };
        Ok(back.spelt_alike(&node).then_some(node))
    }

    /// The sorts in scope, with those of the letters `bound`, as the page
    /// reads a part inside its binders.
    fn sorts_under(&self, bound: &IndexMap<String, BoundAs>) -> Sorts {
        let mut sorts = self.sorts_now.clone();
        for (letter, said) in bound {
            if said.sort.name().is_some() {
                sorts.insert(Symbol::of(letter), said.sort.clone());
            } else if !sorts.introduces(letter) {
                sorts.unsettled.insert(Symbol::of(letter));
            }
            said_real(&mut sorts, letter, said);
        }
        sorts
    }

    /// What the side `at` of an equation or a membership wants where its hole
    /// says nothing, by what the other side is, as the page reads the two
    /// (`read_as_related`). `=` asks its two sides to be of one sort: a set
    /// beside a set, so that `(a, b)` is the open interval, and an element of
    /// a group's ring beside one, so that `1` is the ring's. A member of a set
    /// of the ring's elements is one too. None for any other reading, or side.
    fn side_wants(
        &self,
        parts: &Parts,
        at: usize,
        bound: &IndexMap<String, BoundAs>,
    ) -> Checked<Option<&'static str>> {
        let notation = parts.reading.node_spelling().notation;
        let [_, _] = parts.holes else {
            return Ok(None);
        };
        let member = notation == MEMBERSHIP && at == 0;
        if notation != EQUALITY && !member {
            return Ok(None);
        }
        let other = &parts.holes[1 - at];
        let Some(node) = self.page_node_under(other, bound, None)? else {
            // 1 = e: neither side reads but as an element of the ring.
            let of_ring = !member
                && self
                    .page_node_under(other, bound, Some(RING_ELEMENT))?
                    .is_some();
            return Ok(of_ring.then_some(RING_ELEMENT));
        };
        let Built(read) = read_back(self.g, &node, &self.sorts_under(bound))? else {
            return Ok(None);
        };
        let sort = sort_in_full(self.g, &read);
        if member {
            let of_ring = sort.held().is_some_and(|held| held.is(RING_ELEMENT));
            return Ok(of_ring.then_some(RING_ELEMENT));
        }
        Ok([RING_ELEMENT, "set"]
            .into_iter()
            .find(|name| sort.name() == Some(name)))
    }

    /// The sort of the letter a binder takes over the set two holes join,
    /// `member` as the notation says it: a function, whose domain and
    /// codomain are what the two sets hold where they say, so the C of
    /// "there is C : {0, …, d} → the n × n matrices over ℂ" has matrices
    /// for values and C(k)(x, y) reads back as an entry, as the page reads it.
    fn member_settled(
        &self,
        member: &Sort,
        domains: &[Node],
        bound: &IndexMap<String, BoundAs>,
    ) -> Checked<Sort> {
        let ([from, to], Some("function"), None) =
            (domains, member.name(), member.full())
        else {
            return Ok(member.clone());
        };
        let held = |sort: Option<Sort>| sort.and_then(|s| s.full().cloned());
        let (Some(from), Some(to)) = (
            held(self.read_set_holds(from, bound)?),
            held(self.read_set_holds(to, bound)?),
        ) else {
            return Ok(member.clone());
        };
        let whole = Whole::Function(Arc::new(from), Arc::new(to));
        Ok(Sort::whole(whole).unwrap_or_else(|| member.clone()))
    }

    /// What the letter a binder takes over `domains` holds: what a domain
    /// named in scope holds, else what the first domain written out holds as
    /// the page reads it (`read_set_holds`); None where none says.
    fn domains_hold(
        &self,
        domains: &[Node],
        bound: &IndexMap<String, BoundAs>,
    ) -> Checked<Option<Sort>> {
        let named = domains.iter().filter(|n| n.is_name()).find_map(|n| {
            let name = n.text();
            match bound.get(name.as_str()).filter(|b| b.names.is_some()) {
                Some(group) => group.sort.held(),
                None => self.sorts_now.get(name.as_str()).and_then(Sort::held),
            }
        });
        if named.is_some() {
            return Ok(named);
        }
        for n in domains.iter().filter(|n| !n.is_name()) {
            if let Some(held) = self.read_set_holds(n, bound)? {
                return Ok(Some(held));
            }
        }
        Ok(None)
    }

    /// What fills the holes of `target`, and the structure its group's parts
    /// are of, where the term is what it builds; None where it is not.
    fn matched(&self, target: &str, term: &Term) -> Option<Filled> {
        let pattern = self.pattern_tree(target)?;
        let mut filled = Filled::default();
        self.fills_target(&pattern, term, &mut filled, &mut Vec::new())
            .then_some(filled)
    }

    /// A target as a tree, by each label's arity; None for one that takes a
    /// part of a structure this theorem has none of.
    fn pattern_tree(&self, target: &str) -> Option<Pattern> {
        let mut stack: Vec<Pattern> = Vec::new();
        for token in target.split_whitespace() {
            if shape_part(token).is_some() {
                stack.push(Pattern::Shape);
                continue;
            }
            if let Some((_, label)) = GROUP_PARTS.iter().find(|(n, _)| *n == token) {
                stack.push(Pattern::GroupPart(label));
                continue;
            }
            if token == GROUP {
                stack.push(Pattern::Group);
                continue;
            }
            if is_context(token) {
                stack.push(Pattern::Fixed(self.names.get(token)?.clone()));
                continue;
            }
            if is_hole(token) {
                stack.push(Pattern::Hole(token[1..].parse().ok()?));
                continue;
            }
            let sig = self.b.sigs.get(token)?;
            // A letter the target binds itself, as `s` in "u is an upper
            // bound of S", is the letter the term binds at that place, which
            // reads it as a variable: the term may bind another letter there,
            // as a phrase's meaning written out in a recursion's rule does.
            if sig.kind == Kind::Float {
                stack.push(match self.is_setvar(token) {
                    true => Pattern::Letter(Rpn::read(token)),
                    false => Pattern::Fixed(Rpn::read(token)),
                });
                continue;
            }
            let arity = sig.floats.len();
            if stack.len() < arity {
                return None;
            }
            let args = stack.split_off(stack.len() - arity);
            stack.push(Pattern::Apply(token.to_string(), args));
        }
        if stack.len() == 1 {
            stack.pop()
        } else {
            None
        }
    }

    /// Whether `term` is what `pattern` builds, with what fills each hole
    /// put in `filled`. A letter the pattern binds is matched with the letter
    /// the term binds at that place, under the binder alone: `bound` holds
    /// the pairs of the binders around, innermost last, and a letter of
    /// either is the other's only where the innermost binder of each binds
    /// the two together.
    fn fills_target(
        &self,
        pattern: &Pattern,
        term: &Term,
        filled: &mut Filled,
        bound: &mut Vec<BoundPair>,
    ) -> bool {
        match pattern {
            Pattern::Letter(letter) => {
                let said = self.rpn(term);
                let ours = bound.iter().rposition(|p| p.target == *letter);
                let theirs = bound.iter().rposition(|p| p.term == said);
                match (ours, theirs) {
                    (None, None) => said == *letter,
                    (ours, theirs) => ours == theirs,
                }
            }
            Pattern::Hole(n) => {
                let holes = &mut filled.holes;
                if holes.len() < *n {
                    holes.resize(*n, None);
                }
                match &holes[n - 1] {
                    // One hole the target writes twice holds one thing
                    // whatever letters it binds at each: the f of f′ at f′.
                    Some(held) => self.rebound(&self.rpn(held), &self.rpn(term)),
                    None => {
                        holes[n - 1] = Some(term.clone());
                        true
                    }
                }
            }
            Pattern::Fixed(rpn) => self.rpn(term) == *rpn,
            Pattern::GroupPart(label) => {
                let ("cfv", [structure, part]) =
                    (term.label().unwrap_or_default(), term.children())
                else {
                    return false;
                };
                let structure = self.rpn(structure);
                let one = filled.structure.get_or_insert_with(|| structure.clone());
                part.label() == Some(*label) && *one == structure
            }
            Pattern::Group => {
                let structure = self.rpn(term);
                let one = filled.structure.get_or_insert_with(|| structure.clone());
                *one == structure
            }
            Pattern::Shape => true,
            Pattern::Apply(label, args) => {
                if term.label() != Some(label.as_str())
                    || term.children().len() != args.len()
                {
                    return false;
                }
                // A set variable standing directly under a constructor other
                // than `cv` is one the constructor binds (`letters_bound`).
                let around = bound.len();
                if label != "cv" {
                    for (a, t) in args.iter().zip(term.children()) {
                        if let (Pattern::Letter(letter), Some(_)) = (a, t.variable()) {
                            bound.push(BoundPair {
                                target: letter.clone(),
                                term: self.rpn(t),
                            });
                        }
                    }
                }
                let fits = args
                    .iter()
                    .zip(term.children())
                    .all(|(a, t)| self.fills_target(a, t, filled, bound));
                bound.truncate(around);
                fits
            }
        }
    }
}
