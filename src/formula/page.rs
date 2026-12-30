//! The one way page text becomes a formula (`GOALS.md` decision 18,
//! `GRAMMAR.md` "One front end").
//!
//! The skeleton reader cuts a line into its parts, and a part that is
//! formula text is `Written`, with the place it was written. The splitter
//! cuts it into `Sentence`s at its full stops and drops them, and the parser
//! reads one sentence into a tree. A `Sentence` is made only here, so a tree
//! read from text was read from what the splitter cut, the same way for
//! every tool.

use std::fmt;
use std::fmt::Display;
use std::hash::{Hash, Hasher};
use std::iter;
use std::ops::Range;
use std::sync::Arc;

use smallvec::SmallVec;

use super::grammar::{
    beside, fits, holds, in_set_of, parse, parse_whole, sort_in_full, wanted_reading,
    Grammar, Parse, Sorts, RING_ELEMENT,
};
use super::node::{Node, Sort};
use super::notation::{Binds, Notation};
use super::notation_id::{NotationId, Spelling};
use super::symbol::Symbol;
use super::token::{is_letter, is_mark, Lexing, Token};
use crate::matching;
use crate::matching::{Binding, DroppedAt, FxIndexMap};
use crate::notations::{
    AND, EQUALITY, EQUALS, EQUAL_CHAIN, LOGICAL_NOT, OR, ORDER, PRODUCT_SET, SINGLETON,
    THERE_IS, THERE_IS_GROUP,
};
use crate::outcome::{Built, Checked, Declined, Problem, Route};
use crate::sorts::NUMBER_SYSTEMS;

/// Formula text as the skeleton reader cut it out of a line, and where.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Written {
    /// Shared by the sentences cut from it, each of which is a stretch of
    /// it: a formula is cut into its sentences every time it is read.
    text: Arc<str>,
    /// Interned: the files are few, and every formula of one says it.
    path: Symbol,
    line: usize,
    /// Where the formula is one the page says in parts, the parts, from
    /// which its tree is made (`Made`).
    made: Option<Box<Made>>,
}

/// A formula a line says in parts it writes, whose tree is made from the
/// parts' trees and never from text.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Made {
    /// A membership said in words, `let A = …, a real number`: the term,
    /// and the set a kind of number names.
    Member { term: Written, set: Written },
    /// A define by cases: each value and the condition it is taken under,
    /// and the value `otherwise`, nested from the right into `_ if _, _
    /// otherwise` (`SYNTAX.md`).
    Cases {
        cases: Vec<Case>,
        otherwise: Written,
    },
    /// The domain of `for X ⊆ A`, the parts of A: 𝒫A.
    Parts { of: Written },
    /// What a naming let says, `head = rule`: the name, with its arguments
    /// where it takes any, and its rule (`let_says`).
    LetSays { head: Written, rule: Written },
    /// The set a define's argument runs over, A of `for x ∈ A`, read where
    /// a set is wanted, as the right of ∈ is: `(a, b)` is the open interval
    /// there and not the pair of its ends (`wanted_reading`).
    Set { of: Written },
    /// The set one coordinate of a define on pairs runs over, X or Y of `for
    /// (x, y) ∈ X × Y`: the factor numbered `at` of the product, `of`.
    Factor { of: Written, at: usize },
    /// A link of a calculation: the term the line before reaches, the
    /// line's relation and the term it reaches, and the modulus a `≡` line
    /// says (`related`).
    Related {
        from: Written,
        relation: String,
        to: Written,
        modulus: Option<Written>,
    },
    /// The change a row of a `substitute` step makes to the row above it:
    /// the one term where the two part, equal to what stands there in its
    /// place, `was = now` (`changed`), or the term `up` levels above it,
    /// as the checker found the row's reason to say (`row_changes`).
    Changed {
        above: Written,
        below: Written,
        up: usize,
    },
    /// What a function's define says at every member of its domain, `for
    /// all a ∈ D, P`: the letter, the domain and what is said, which speaks
    /// of the letter (`every_member`).
    EveryMember {
        letter: Written,
        domain: Written,
        said: Written,
    },
    /// Several statements that are one, joined by "and" from the left: a
    /// phrase define's meaning of several sentences (`all_said`).
    AllSaid(Vec<Written>),
    /// A phrase define's meaning with what the sentences after it say put
    /// in (`meaning`): the meaning, each range of letters it may leave
    /// unbound, and each condition a `there exists` is also chosen with.
    Meaning {
        said: Written,
        ranges: Vec<RangeLetters>,
        chosen: Vec<ChosenCondition>,
    },
    /// A claim's `there is q … with P` with the sentence after it, `q is
    /// also a B`, which puts "q is a B" first in what is asked of q
    /// (`Written::sentences`).
    Also {
        said: Written,
        also: ChosenCondition,
    },
    /// What a phrase define states, its phrase and its meaning related by
    /// `↔`, or by `=` where it names a value (`defines`).
    Defines {
        phrase: Written,
        relation: Defining,
        meaning: Written,
    },
}

/// A range a phrase define's sentence or `where` part says: its letters,
/// and the set they range over, read where a set is wanted.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RangeLetters {
    pub letters: Vec<Symbol>,
    pub set: Written,
    /// The range as written, for a message.
    pub said: String,
}

/// A condition a sentence adds to what a `there exists` asks of its letter:
/// the letter and P of `δ is also chosen with P`, after a phrase define's
/// meaning, or the letter and "q is a B" of `q is also a B`, after a claim's
/// `there is q … with`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ChosenCondition {
    pub letter: Symbol,
    pub with: Written,
}

/// How a phrase define relates its phrase to its meaning.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Defining {
    /// A phrase saying something is its meaning, `↔`.
    Statement,
    /// A phrase naming a value is that value, `=`.
    Value,
}

impl Defining {
    fn sign(self) -> &'static str {
        match self {
            Defining::Statement => "↔",
            Defining::Value => "=",
        }
    }
}

/// One line of a define by cases: its value, and the condition it is
/// taken under.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Case {
    pub value: Written,
    pub condition: Written,
}

/// The sentences of a `Written` (`Written::sentences`), the one of nearly
/// every formula kept inline: a formula is cut every time it is read.
pub type Sentences = SmallVec<[Sentence; 1]>;

/// One sentence of a `Written`, without its full stop, and where it was
/// written. It is compared and hashed by what it says, its text, and not
/// by the text it was cut from.
#[derive(Clone)]
pub struct Sentence {
    /// The text of the `Written` it was cut from, shared.
    source: Arc<str>,
    /// Where in `source` it stands, in bytes.
    from: usize,
    to: usize,
    path: Symbol,
    line: usize,
    made: Option<Box<Made>>,
}

impl PartialEq for Sentence {
    fn eq(&self, other: &Sentence) -> bool {
        self.text() == other.text()
            && self.path == other.path
            && self.line == other.line
            && self.made == other.made
    }
}

impl Eq for Sentence {}

impl Hash for Sentence {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.text().hash(state);
        self.path.hash(state);
        self.line.hash(state);
        self.made.hash(state);
    }
}

impl fmt::Debug for Sentence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Sentence")
            .field("text", &self.text())
            .field("path", &self.path)
            .field("line", &self.line)
            .field("made", &self.made)
            .finish()
    }
}

impl Written {
    pub fn new(text: impl AsRef<str>, path: &str, line: usize) -> Written {
        Written {
            text: Arc::from(text.as_ref()),
            path: Symbol::of(path),
            line,
            made: None,
        }
    }

    /// `term ∈ set`, a membership no line writes, with the place of the
    /// line that says it. It reads as the tree of `x ∈ S` filled with the
    /// two parts' trees; its text is for a message and is never read.
    pub fn member(term: Written, set: Written, path: &str, line: usize) -> Written {
        Written {
            text: Arc::from(format!("{term} ∈ {set}")),
            path: Symbol::of(path),
            line,
            made: Some(Box::new(Made::Member { term, set })),
        }
    }

    /// `head = rule`, what a naming let says, which no line writes: the
    /// claim of the step the let would be (`DefineLine::as_step`), the tree
    /// of the equation over the two parts' trees. Its text is for a message
    /// and is never read.
    pub fn let_says(head: Written, rule: Written, path: &str, line: usize) -> Written {
        Written {
            text: Arc::from(format!("{head} = {rule}")),
            path: Symbol::of(path),
            line,
            made: Some(Box::new(Made::LetSays { head, rule })),
        }
    }

    /// `for all letter ∈ domain, said`, what a function's define says at
    /// every member of its domain, which no line writes: the tree of the
    /// for-all over the three parts' trees, binding the letter `said`
    /// speaks of. Its text is for a message and is never read.
    pub fn every_member(
        letter: Written,
        domain: Written,
        said: Written,
        path: &str,
        line: usize,
    ) -> Written {
        Written {
            text: Arc::from(format!("for all {letter} ∈ {domain}, {said}")),
            path: Symbol::of(path),
            line,
            made: Some(Box::new(Made::EveryMember {
                letter,
                domain,
                said,
            })),
        }
    }

    /// The statements of `said` as one, each read by itself and joined to
    /// those before it by "and"; the one itself where there is one.
    pub fn all_said(mut said: Vec<Written>) -> Written {
        if said.len() == 1 {
            return said.remove(0);
        }
        let texts: Vec<&str> = said.iter().map(Written::text).collect();
        Written {
            text: Arc::from(texts.join(". ")),
            path: said[0].path,
            line: said[0].line,
            made: Some(Box::new(Made::AllSaid(said))),
        }
    }

    /// A phrase define's meaning, `said`, with the sentences after it put in
    /// (`SYNTAX.md`, "A long meaning may be followed by sentences"), `text`
    /// writing the meaning and its sentences for a message. Each range's
    /// letter that no quantifier of the meaning binds is bound by "for all
    /// x ∈ S" around the smallest statement holding every x, and each
    /// condition P a letter is also chosen with is put first in what the
    /// `there exists` introducing it asks: `there exists δ > 0 such that Q`
    /// is the tree of `there exists δ > 0 such that P and Q`. The tree is
    /// made from the parts' trees.
    pub fn meaning(
        text: impl AsRef<str>,
        said: Written,
        ranges: Vec<RangeLetters>,
        chosen: Vec<ChosenCondition>,
    ) -> Written {
        Written {
            text: Arc::from(text.as_ref()),
            path: said.path,
            line: said.line,
            made: Some(Box::new(Made::Meaning {
                said,
                ranges,
                chosen,
            })),
        }
    }

    /// What a phrase define states, `phrase ↔ (meaning)`, or `phrase =
    /// (meaning)` where the phrase names a value: the tree of the relation
    /// over the two parts' trees, the meaning in brackets. Its text is for a
    /// message and is never read.
    pub fn defines(phrase: Written, relation: Defining, meaning: Written) -> Written {
        Written {
            text: Arc::from(format!("{phrase} {} ({meaning})", relation.sign())),
            path: phrase.path,
            line: phrase.line,
            made: Some(Box::new(Made::Defines {
                phrase,
                relation,
                meaning,
            })),
        }
    }

    /// A define by cases, its lines as `text` writes them: each case's value
    /// and condition, and the value `otherwise`. It reads as `_ if _, _
    /// otherwise` nested from the right, made from the parts' trees.
    pub fn cases(
        text: impl AsRef<str>,
        cases: Vec<Case>,
        otherwise: Written,
        path: &str,
        line: usize,
    ) -> Written {
        Written {
            text: Arc::from(text.as_ref()),
            path: Symbol::of(path),
            line,
            made: Some(Box::new(Made::Cases { cases, otherwise })),
        }
    }

    /// The domain `for X ⊆ A` gives X, as `text` writes it: the parts of
    /// A, read as the tree of 𝒫A made from the tree of A.
    pub fn parts(
        text: impl AsRef<str>,
        of: Written,
        path: &str,
        line: usize,
    ) -> Written {
        Written {
            text: Arc::from(text.as_ref()),
            path: Symbol::of(path),
            line,
            made: Some(Box::new(Made::Parts { of })),
        }
    }

    /// A link of a calculation, `from relation to`, with the place of the
    /// chain line that writes `to`: the relation between the two terms'
    /// trees (`related`). Its text is for a message and is never read.
    pub fn related(
        from: Written,
        relation: &str,
        to: Written,
        modulus: Option<Written>,
        path: &str,
        line: usize,
    ) -> Written {
        let text = match &modulus {
            Some(n) => format!("{from} {relation} {to} (mod {n})"),
            None => format!("{from} {relation} {to}"),
        };
        Written {
            text: Arc::from(text),
            path: Symbol::of(path),
            line,
            made: Some(Box::new(Made::Related {
                from,
                relation: relation.to_string(),
                to,
                modulus,
            })),
        }
    }

    /// The change a row of a `substitute` step makes to the row above it,
    /// with the place of the row: `was = now`, where was is the one term
    /// where the two rows part, or the term `up` levels above it
    /// (`row_changes`), and now what the row writes in its place
    /// (`changed`). Its text is for a message and is never read.
    pub fn changed(
        above: Written,
        below: Written,
        up: usize,
        path: &str,
        line: usize,
    ) -> Written {
        Written {
            text: Arc::from(format!("the change from {above} to {below}")),
            path: Symbol::of(path),
            line,
            made: Some(Box::new(Made::Changed { above, below, up })),
        }
    }

    /// The set `for x ∈ A` gives x, A as it is written, read where a set is
    /// wanted: `for t ∈ (a, b)` runs over the open interval.
    pub fn set(of: Written) -> Written {
        Written {
            text: Arc::clone(&of.text),
            path: of.path,
            line: of.line,
            made: Some(Box::new(Made::Set { of })),
        }
    }

    /// The set a pair's coordinate runs over in `for (x, y) ∈ X × Y`: X for
    /// the coordinate at 0 and Y for the one at 1, `product` read as a
    /// product of two sets. Each has its own text, since a page's readings
    /// are kept by the line and the text (`PartKey`).
    pub fn factor(product: Written, at: usize) -> Written {
        let which = if at == 0 { "first" } else { "second" };
        Written {
            text: format!("the {which} set of {}", product.text).into(),
            path: product.path,
            line: product.line,
            made: Some(Box::new(Made::Factor { of: product, at })),
        }
    }

    /// The letters of a phrase define's ranges no quantifier of its meaning
    /// binds, read with `sorts`: those the ranges bind (`meaning`), and any
    /// the meaning does not write, which reading it tells. A range of such
    /// a letter is no range line, which a quantifier leaving its set out
    /// leans on. Empty for any formula but a phrase define's meaning or
    /// what the define states (`defines`).
    pub fn range_bound_letters(
        &self,
        g: &Grammar,
        sorts: &Sorts,
    ) -> Checked<Vec<Symbol>> {
        let (said, ranges) = match self.made.as_deref() {
            Some(Made::Defines { meaning, .. }) => {
                return meaning.range_bound_letters(g, sorts)
            }
            Some(Made::Meaning { said, ranges, .. }) => (said, ranges),
            _ => return Ok(Vec::new()),
        };
        let meaning = said.formula()?.read(g, sorts)?;
        let binders = g.binders();
        let mut out = Vec::new();
        for letter in ranges.iter().flat_map(|r| &r.letters) {
            let mut free = Vec::new();
            free_places(
                &meaning,
                *letter,
                &binders,
                &mut Vec::new(),
                false,
                &mut free,
            );
            let written = meaning
                .walk()
                .iter()
                .any(|n| n.is_name() && n.text() == *letter);
            if !free.is_empty() || !written {
                out.push(*letter);
            }
        }
        Ok(out)
    }

    /// The text with a line that continues it, as one claim written across
    /// two lines is one text.
    pub fn continued(&mut self, more: &str) {
        self.text = Arc::from(format!("{} {more}", self.text));
    }

    /// The text as written, for a message or a key.
    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn line(&self) -> usize {
        self.line
    }

    /// The sentences of a part that is a claim, in the order written:
    /// a step's claim, an `assume` or `suppose` line, a statement. Several
    /// mean their conjunction (`conjoined`). Every other part is one formula
    /// and is read with `formula`.
    ///
    /// A sentence ends at a full stop followed by any space, a line break
    /// included, so a claim written across two lines splits where it would
    /// written on one. The full stop is dropped, the last one included.
    ///
    /// `q is also a B` after `there is q … with P` is one sentence with it,
    /// the claim `there is q … with (q is a B and P)` (`SYNTAX.md`): q is
    /// bound only there, so the words say nothing by themselves.
    pub fn sentences(&self) -> Sentences {
        if self.made.is_some() {
            return SmallVec::from_buf([Sentence {
                source: Arc::clone(&self.text),
                from: 0,
                to: self.text.len(),
                path: self.path,
                line: self.line,
                made: self.made.clone(),
            }]);
        }
        let mut out = Sentences::new();
        for at in split(&self.text) {
            let mut sentence = Sentence {
                source: Arc::clone(&self.text),
                from: at.start,
                to: at.end,
                path: self.path,
                line: self.line,
                made: None,
            };
            if let Some(also) = also_said(&sentence) {
                if let Some(before) = out.pop() {
                    sentence.from = before.from;
                    let said = before.as_written();
                    sentence.made = Some(Box::new(Made::Also { said, also }));
                }
            }
            out.push(sentence);
        }
        out
    }

    /// The one sentence of a part that is one formula: a `let` line's
    /// introduction, a requires line's fact, a substitute's equation, a
    /// value, a term, a set; a defect where it is not one.
    pub fn formula(&self) -> Checked<Sentence> {
        let mut all = self.sentences();
        if all.len() != 1 {
            return Err(Problem::new(
                self.path.as_str(),
                self.line,
                format!(
                    "{:?} is {} sentences where one formula is written",
                    self.text,
                    all.len()
                ),
            ));
        }
        Ok(all.remove(0))
    }
}

impl Display for Written {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> fmt::Result {
        f.write_str(&self.text)
    }
}

impl Sentence {
    /// The sentence as written, without its full stop.
    pub fn text(&self) -> &str {
        &self.source[self.from..self.to]
    }

    /// The text that alone decides what the sentence reads as, with given
    /// sorts: its own, where it is not made from parts (`Made`); None for
    /// one that is.
    pub fn deciding_text(&self) -> Option<&str> {
        self.made.is_none().then_some(self.text())
    }

    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn line(&self) -> usize {
        self.line
    }

    /// The sentence as a part another is made from (`Made`).
    fn as_written(&self) -> Written {
        Written {
            text: Arc::from(self.text()),
            path: self.path,
            line: self.line,
            made: self.made.clone(),
        }
    }

    /// Whether the sentence is what a naming let says, made by the checker
    /// as the step the let would be (`Written::let_says`, perhaps said of
    /// every member of the let's domain): the let's line writes its parts,
    /// and the build reads those, never this.
    pub fn stands_for_a_let(&self) -> bool {
        match self.made.as_deref() {
            Some(Made::LetSays { .. }) => true,
            Some(Made::EveryMember { said, .. }) => {
                said.sentences().iter().all(Sentence::stands_for_a_let)
            }
            _ => false,
        }
    }

    /// The tree the sentence reads as, with the sorts in scope.
    /// A reading that waits on a letter's sort is a defect here, where the
    /// sorts are what the lines say.
    pub fn read(&self, g: &Grammar, sorts: &Sorts) -> Checked<Node> {
        match self.read_so_far(g, sorts)? {
            Built(node) => Ok(node),
            Declined(why) => Err(why.into_problem(&*self.path, self.line)),
        }
    }

    /// The tree the sentence reads as with the sorts found so far, while
    /// they are still being found (`sorts::infer`): it declines where the
    /// reading waits on the sort of a letter nothing has given one yet,
    /// `s(t)` before anything says whether s is a function or a number.
    pub fn read_so_far(&self, g: &Grammar, sorts: &Sorts) -> Checked<Route<Node>> {
        let Some(made) = self.made.as_deref() else {
            if let Some(also) = also_said(self) {
                return Err(unintroduced(also.letter, (&self.path, self.line)));
            }
            let read =
                parse(self.text(), Lexing::Page, g, sorts, &self.path, self.line)?;
            if let Built(node) = &read {
                functions_placed(node, g, (&self.path, self.line))?;
            }
            return Ok(read);
        };
        if let Made::Also { said, also } = made {
            return read_also(said, also, g, sorts, (&self.path, self.line));
        }
        // What one statement says a letter is, the next is read with, as
        // the parts of one long sentence are; and a phrase's slots are what
        // its meaning says, so it is read after its meaning.
        let mut said_so_far = match made {
            Made::AllSaid(_) | Made::Defines { .. } => Some(sorts.clone()),
            _ => None,
        };
        let phrase_last = matches!(made, Made::Defines { .. });
        let mut parts = parts_of(made);
        if phrase_last {
            parts.reverse();
        }
        let mut read = Vec::new();
        for part in parts {
            let sorts = said_so_far.as_ref().unwrap_or(sorts);
            match part.formula()?.read_so_far(g, sorts)? {
                Built(node) => {
                    if let Some(so_far) = &mut said_so_far {
                        settle_free_letters(&node, g, so_far);
                    }
                    read.push(node);
                }
                waits => return Ok(waits),
            }
        }
        if phrase_last {
            read.reverse();
        }
        let node = made_of(made, read, g, sorts, (&self.path, self.line))?;
        functions_placed(&node, g, (&self.path, self.line))?;
        Ok(Built(node))
    }
}

/// Gives each letter free in `node` the sort it is read with there, where
/// `sorts` has none for it.
fn settle_free_letters(node: &Node, g: &Grammar, sorts: &mut Sorts) {
    let binders = g.binders();
    for leaf in node.walk().iter().filter(|n| n.is_name()) {
        let letter = leaf.text();
        let known = !leaf.sort().is_unknown() && !leaf.sort().is("name");
        if !known || sorts.get(&letter).is_some_and(|s| !s.is_unknown()) {
            continue;
        }
        let mut free = Vec::new();
        free_places(node, letter, &binders, &mut Vec::new(), false, &mut free);
        if !free.is_empty() {
            sorts.insert(letter, leaf.sort().clone());
        }
    }
}

/// Every function a reading puts in a hole that takes any term stands
/// where the language supports it: as a member of a set of functions,
/// beside that set in the same notation, as `σ ∈ the permutations of X`
/// and `Σ(σ ∈ the permutations of X) …` place it, or as the member of a
/// singleton, `{σ}`, a set of functions itself, which a sum over the parts
/// of a set of functions adds one member by; or a side of an equation,
/// `f = g`, saying two functions have one domain and agree on it. A
/// function is an object in mathematics, and the grammar reads it as a
/// term wherever one fits; what else may be said of one, `{f, g}`, waits on
/// what each backend makes of it, so a reading saying it is a defect until
/// then.
fn functions_placed(node: &Node, g: &Grammar, at: (&str, usize)) -> Checked<()> {
    for n in node.walk() {
        if n.spelling() == EQUALS {
            continue;
        }
        let Some(notation) = g.writing(n.spelling()).find(|m| m.wanted.is_none())
        else {
            continue;
        };
        let kids = n.children();
        // Beside a set of functions, or the one member of a singleton, the a
        // of {a}, which is a set of functions.
        let beside_functions = kids.iter().any(|k| holds_functions(k, g))
            || (n.notation() == SINGLETON && holds_functions(&n, g));
        for (child, kid) in kids.iter().enumerate() {
            let Some(hole) = notation.node_hole(child) else {
                continue;
            };
            if hole != "any"
                || kid.sort().name() != Some("function")
                || beside_functions
            {
                continue;
            }
            return Err(Problem::new(
                at.0,
                at.1,
                format!(
                    "'{}' puts the function {} where `{}` takes a term; a function stands as a term only as a member of a set of functions or a side of an equation, so far",
                    g.print(&n),
                    g.print(kid),
                    notation.pattern
                ),
            ));
        }
    }
    Ok(())
}

/// Whether `node` is a set of functions, by its sort in full
/// (`sort_in_full`): a letter a line says holds maps, or `the permutations
/// of X`, whose node carries only its category.
fn holds_functions(node: &Node, g: &Grammar) -> bool {
    holds(&sort_in_full(g, node)).is_some_and(|held| held.name() == Some("function"))
}

/// The parts a formula said in parts is read from, each one formula the
/// page writes, in the order `made_of` takes their trees.
fn parts_of(made: &Made) -> Vec<&Written> {
    match made {
        Made::Member { term, set } => vec![term, set],
        Made::Cases { cases, otherwise } => cases
            .iter()
            .flat_map(|c| [&c.value, &c.condition])
            .chain([otherwise])
            .collect(),
        Made::Parts { of } | Made::Set { of } | Made::Factor { of, .. } => vec![of],
        Made::LetSays { head, rule } => vec![head, rule],
        Made::Related {
            from, to, modulus, ..
        } => [from, to].into_iter().chain(modulus.as_ref()).collect(),
        Made::Changed { above, below, .. } => vec![above, below],
        Made::EveryMember {
            letter,
            domain,
            said,
        } => vec![letter, domain, said],
        Made::AllSaid(said) => said.iter().collect(),
        Made::Meaning {
            said,
            ranges,
            chosen,
        } => iter::once(said)
            .chain(ranges.iter().map(|r| &r.set))
            .chain(chosen.iter().map(|c| &c.with))
            .collect(),
        Made::Also { said, also } => vec![said, &also.with],
        Made::Defines {
            phrase, meaning, ..
        } => vec![phrase, meaning],
    }
}

/// The pieces where two trees part, each the largest piece that differs:
/// where the two are one notation written alike with as many children, the
/// pieces their children part at, and otherwise the two whole. Two
/// notations one in the kernel with their holes in one order are one here,
/// so `x⁰` to `x^|∅|` parts at the exponent. Two pieces that are one once
/// their identity elements are dropped, by the grammar's laws, do not part
/// (`SYNTAX.md`, "An identity element goes without saying": a `substitute`
/// and the line it makes); each element dropped there is kept in
/// `out.drops`, placed in its own row.
fn parted(
    above: &Node,
    below: &Node,
    g: &Grammar,
    path: &mut Vec<usize>,
    out: &mut RowsParted,
) {
    let laws = &g.identities;
    let turned = &g.turned;
    if above.spelt_alike(below) {
        return;
    }
    let (bare_above, bare_below) = (
        matching::bared_by(above, laws),
        matching::bared_by(below, laws),
    );
    if bare_above.node.spelt_alike(&bare_below.node) {
        let placed = |d: DroppedAt| DroppedAt {
            at: path.iter().chain(&d.at).copied().collect(),
            ..d
        };
        out.drops
            .above
            .extend(bare_above.drops.into_iter().map(placed));
        out.drops
            .below
            .extend(bare_below.drops.into_iter().map(placed));
        return;
    }
    let written_alike =
        above.spelling() == below.spelling() && above.text() == below.text();
    let alike = (written_alike
        || matching::one_spelling(above.spelling(), below.spelling(), turned))
        && !above.children().is_empty()
        && above.children().len() == below.children().len();
    if !alike {
        out.pieces.push(Parting {
            was: above.clone(),
            now: below.clone(),
            path: path.clone(),
        });
        return;
    }
    for (i, (a, b)) in above.children().iter().zip(below.children()).enumerate() {
        path.push(i);
        parted(a, b, g, path, out);
        path.pop();
    }
}

/// Where two rows part (`parted`).
#[derive(Default)]
struct RowsParted {
    pieces: Vec<Parting>,
    /// Each identity element dropped where two pieces are one without it.
    drops: RowDrops,
}

/// The identity elements dropped where a row of a `substitute` step and
/// the row above part (`row_drops`), each placed in the row it stands in.
#[derive(Default)]
pub struct RowDrops {
    pub above: Vec<DroppedAt>,
    pub below: Vec<DroppedAt>,
}

/// The identity elements a row of a `substitute` step drops where it and
/// the row above part (`parted`): the 0 of x + 0 < y to x < 3, which leaves
/// x. A row is read across such a drop only where what is left is a
/// number, which the checker asks (`check_identities_numbered`).
pub fn row_drops(above: &Node, below: &Node, g: &Grammar) -> RowDrops {
    let mut parts = RowsParted::default();
    parted(above, below, g, &mut Vec::new(), &mut parts);
    parts.drops
}

/// One place two rows part: what the row above has there, what the row
/// below has, and the way down to it, a child's index at each level.
struct Parting {
    was: Node,
    now: Node,
    path: Vec<usize>,
}

/// The term at `path` in `node`.
fn at_path<'n>(node: &'n Node, path: &[usize]) -> &'n Node {
    path.iter().fold(node, |n, &i| &n.children()[i])
}

/// `was = now`, the one change between the trees of two rows. Where every
/// piece they part in is the same term put for the same term, at one place
/// or several, that is the change; otherwise it is the smallest term that
/// holds every piece, as a row putting the sum (a − b)² + (c − d)² for
/// another changes both its terms. Two rows alike change nothing, and two
/// whose smallest such piece is a statement make no one change. A piece
/// one with its identity elements dropped is no change (`parted`), so
/// x + 0 < y to x < 3 puts 3 for y and changes nothing else, and
/// 1!·(1 + 1) to 1·(1 + 1) puts 1 for 1!.
///
/// `up` reads the change as the term that many levels above that one,
/// the first of `row_changes` being the term itself.
fn changed(
    above: &Node,
    below: &Node,
    up: usize,
    g: &Grammar,
    sorts: &Sorts,
    at: (&str, usize),
) -> Checked<Node> {
    let ladder = match change_ladder(above, below, g) {
        Built(ladder) => ladder,
        Declined(why) => return Err(why.into_problem(at.0, at.1)),
    };
    let Some(change) = ladder.get(up) else {
        return Err(Problem::internal(
            at.0,
            at.1,
            "a row's change read further out than a term encloses it",
        ));
    };
    filled("a = b", g, sorts, &[("a", &change.was), ("b", &change.now)])
}

/// One change a row of a `substitute` step may be read as making to the
/// row above it: the term `was` the row above has, and `now` in its place
/// (`row_changes`).
#[derive(Clone, Debug)]
pub struct RowChange {
    pub was: Node,
    pub now: Node,
}

/// The changes a row of a `substitute` step may be read as making to the
/// row above it, innermost first: the one term where the two part
/// (`changed`), and each term enclosing it that is no statement. A row
/// putting g(x) for f(x) parts at f and g, and f(x) = g(x) encloses that;
/// which the row makes is what its reason's equation says, which the
/// checker finds and records. Empty where the two rows make no one change,
/// which reading the change reports. A row making one change at several
/// places is read only as that change.
pub fn row_changes(above: &Node, below: &Node, g: &Grammar) -> Vec<RowChange> {
    match change_ladder(above, below, g) {
        Built(ladder) => ladder,
        Declined(_) => Vec::new(),
    }
}

/// `row_changes`, declined with what makes the row no one change.
fn change_ladder(above: &Node, below: &Node, g: &Grammar) -> Route<Vec<RowChange>> {
    let mut parts = RowsParted::default();
    parted(above, below, g, &mut Vec::new(), &mut parts);
    let pieces = parts.pieces;
    let Some(first) = pieces.first() else {
        return Route::no("the row is the row above it, and changes nothing");
    };
    let one = pieces
        .iter()
        .all(|p| p.was.spelt_alike(&first.was) && p.now.spelt_alike(&first.now));
    let is_statement = |n: &Node| n.sort().name() == Some("formula");
    if one && pieces.len() > 1 {
        if is_statement(&first.was) {
            return Route::no(
                "the row changes a statement of the row above it; a row puts one term for another",
            );
        }
        return Built(vec![RowChange {
            was: first.was.clone(),
            now: first.now.clone(),
        }]);
    }
    let shared = pieces.iter().fold(first.path.clone(), |mut common, p| {
        let same = common
            .iter()
            .zip(&p.path)
            .take_while(|(a, b)| a == b)
            .count();
        common.truncate(same);
        common
    });
    if is_statement(at_path(above, &shared)) {
        return Route::no(match one {
            true => "the row changes a statement of the row above it; a row puts one term for another",
            false => "the row makes more than one change to the row above it; each row puts one term for another",
        });
    }
    let ladder = (0..=shared.len())
        .rev()
        .map(|depth| RowChange {
            was: at_path(above, &shared[..depth]).clone(),
            now: at_path(below, &shared[..depth]).clone(),
        })
        .take_while(|change| !is_statement(&change.was))
        .collect();
    Built(ladder)
}

/// The tree of a formula said in parts, from the parts' trees in the order
/// `parts_of` gives them; `at` is where it is said, for a message.
fn made_of(
    made: &Made,
    mut read: Vec<Node>,
    g: &Grammar,
    sorts: &Sorts,
    at: (&str, usize),
) -> Checked<Node> {
    match made {
        Made::Related { relation, .. } => {
            let modulus = (read.len() == 3).then(|| read.pop()).flatten();
            let [from, to] = <[Node; 2]>::try_from(read).expect("two terms");
            related(g, sorts, relation, &from, &to, modulus.as_ref(), at)
        }
        Made::Changed { up, .. } => {
            let [above, below] = <[Node; 2]>::try_from(read).expect("two rows");
            changed(&above, &below, *up, g, sorts, at)
        }
        Made::Member { .. } => {
            let [term, set] = <[Node; 2]>::try_from(read).expect("a term and a set");
            let term = in_set_of(g, &term, &set, sorts);
            filled("x ∈ S", g, sorts, &[("x", &term), ("S", &set)])
        }
        // Made, not filled: a template binds no letter of what fills it,
        // and this one binds the letter `said` speaks of.
        Made::EveryMember { .. } => {
            made_as(g, "for all _ ∈ _, _", read).ok_or_else(|| {
                Problem::new(at.0, at.1, "the database declares no for all _ ∈ _, _")
            })
        }
        Made::Factor { of, at: factor } => {
            match (read[0].notation(), read[0].children()) {
                (PRODUCT_SET, sets @ [_, _]) => Ok(sets[*factor].clone()),
                _ => Err(Problem::new(
                    at.0,
                    at.1,
                    format!("a pair runs over a product of two sets, X × Y, and {of} is none"),
                )),
            }
        }
        Made::Parts { .. } => filled("𝒫A", g, sorts, &[("A", &read[0])]),
        Made::AllSaid(_) => Ok(read
            .into_iter()
            .reduce(|before, said| self::made(g, AND, vec![before, said.unwritten()]))
            .expect("a statement")),
        Made::Meaning {
            said,
            ranges,
            chosen,
        } => {
            let mut read = read.into_iter();
            let mut meaning = read.next().expect("the meaning");
            let sets: Vec<Node> = read.by_ref().take(ranges.len()).collect();
            // A letter the ranges bind takes its sort from its set, as one a
            // binder names does, where nothing has said it: the meaning is
            // read again with it.
            let binders = g.binders();
            let mut local = sorts.clone();
            let mut given = false;
            for (range, set) in ranges.iter().zip(&sets) {
                for letter in &range.letters {
                    let mut free = Vec::new();
                    free_places(
                        &meaning,
                        *letter,
                        &binders,
                        &mut Vec::new(),
                        false,
                        &mut free,
                    );
                    let unsaid = local.get(letter).is_none_or(Sort::is_unknown);
                    let held = member_sort(set, g);
                    if let (false, true, Some(held)) = (free.is_empty(), unsaid, held) {
                        local.insert(*letter, held);
                        given = true;
                    }
                }
            }
            if given {
                meaning = said.formula()?.read(g, &local)?;
            }
            for (range, set) in ranges.iter().zip(sets) {
                for letter in &range.letters {
                    meaning = bound_where_free(meaning, *letter, &set, range, g, at)?;
                }
            }
            for (choice, with) in chosen.iter().zip(read) {
                meaning = chosen_also(meaning, choice.letter, with, g, at)?;
            }
            Ok(meaning)
        }
        Made::Also { .. } => Err(Problem::internal(
            at.0,
            at.1,
            "a claim followed by `is also` is read by `read_also`",
        )),
        Made::Defines { relation, .. } => {
            let [phrase, meaning] =
                <[Node; 2]>::try_from(read).expect("a phrase and its meaning");
            let meaning = meaning.in_brackets();
            let form = match relation {
                Defining::Statement => "P ↔ Q",
                Defining::Value => "a = b",
            };
            let (left, right) = match relation {
                Defining::Statement => ("P", "Q"),
                Defining::Value => ("a", "b"),
            };
            filled(form, g, sorts, &[(left, &phrase), (right, &meaning)])
        }
        Made::LetSays { .. } => {
            let [head, rule] = <[Node; 2]>::try_from(read).expect("a head and a rule");
            filled("a = b", g, sorts, &[("a", &head), ("b", &rule)])
        }
        Made::Set { .. } => {
            let set = read.pop().expect("the set");
            if fits("set", set.sort()) {
                return Ok(set);
            }
            Ok(wanted_reading(g, &set, "set", &sorts.rings).unwrap_or(set))
        }
        Made::Cases { .. } => {
            let mut term = read.pop().expect("the value otherwise");
            while let (Some(condition), Some(value)) = (read.pop(), read.pop()) {
                term = filled(
                    "a if c, b otherwise",
                    g,
                    sorts,
                    &[("a", &value), ("c", &condition), ("b", &term)],
                )?;
            }
            Ok(term)
        }
    }
}

/// `meaning` with `letter`, which `range` says ranges over `set`, bound
/// where nothing in it binds it: "for all x ∈ S" put around the smallest
/// statement holding every x free (`Written::meaning`). A letter the
/// meaning's quantifiers bind is left to them; one the meaning does not
/// write at all is a defect.
fn bound_where_free(
    meaning: Node,
    letter: Symbol,
    set: &Node,
    range: &RangeLetters,
    g: &Grammar,
    at: (&str, usize),
) -> Checked<Node> {
    if !meaning
        .walk()
        .iter()
        .any(|n| n.is_name() && n.text() == letter)
    {
        return Err(Problem::new(
            at.0,
            at.1,
            format!(
                "`{}` names {letter}, which the meaning does not write",
                range.said
            ),
        ));
    }
    let mut free: Vec<Vec<usize>> = Vec::new();
    free_places(
        &meaning,
        letter,
        &g.binders(),
        &mut Vec::new(),
        false,
        &mut free,
    );
    let Some(first) = free.first() else {
        return Ok(meaning);
    };
    // The deepest node holding every place: the places' common start.
    let mut around: Vec<usize> = first.clone();
    for place in &free[1..] {
        let common = around.iter().zip(place).take_while(|(a, b)| a == b).count();
        around.truncate(common);
    }
    // Up from there to the smallest statement.
    while !node_at(&meaning, &around).sort().is("formula") {
        around.pop();
    }
    // The letter where the binder names it, as the parser makes it.
    let named = Node::name(Sort::of("variable"), letter.as_str());
    let body = node_at(&meaning, &around).clone();
    let every = made_as(g, "for all _ ∈ _, _", vec![named, set.clone(), body])
        .ok_or_else(|| {
            Problem::new(at.0, at.1, "the database declares no for all _ ∈ _, _")
        })?;
    Ok(replaced(&meaning, &around, every))
}

/// The sort a letter takes from `set`, the set a binder names it in, as the
/// parser gives it one (`grammar::bound_sorts`): a number system, and ℂ,
/// holds numbers, and any other set what its sort says it holds.
fn member_sort(set: &Node, g: &Grammar) -> Option<Sort> {
    let text = set.text();
    if set.children().is_empty()
        && (NUMBER_SYSTEMS.contains(&text.as_str()) || text == "ℂ")
    {
        return Some(Sort::of("number"));
    }
    holds(&sort_in_full(g, set))
}

/// The places in `node`, each a path of children from it, where `letter`
/// stands free: no binder around it holds it, `bound` saying whether one
/// above `node` does.
fn free_places(
    node: &Node,
    letter: Symbol,
    binders: &FxIndexMap<NotationId, Binds>,
    path: &mut Vec<usize>,
    bound: bool,
    out: &mut Vec<Vec<usize>>,
) {
    if node.is_name() {
        if !bound && node.text() == letter {
            out.push(path.clone());
        }
        return;
    }
    let count = node.children().len();
    let binds = binders.get(&node.notation());
    for (i, child) in node.children().iter().enumerate() {
        let mut under = bound;
        if let Some(binds) = binds {
            if binds.holds(i, count) {
                continue;
            }
            if binds.is_body(i, count) {
                under = under
                    || binds
                        .held_in(count)
                        .into_iter()
                        .filter_map(|h| node.children().get(h))
                        .any(|h| h.is_name() && h.text() == letter);
            }
        }
        path.push(i);
        free_places(child, letter, binders, path, under, out);
        path.pop();
    }
}

/// `meaning` with `with` put first in what the `there exists` introducing
/// `letter` asks of it, after the bound it writes where it writes one:
/// `there exists δ > 0 such that Q` is the tree of `there exists δ > 0 such
/// that P and Q`, which joins the bound and P before Q, as the parser joins
/// a bound into the run of `and`s after it. A letter no `there exists` of
/// the meaning introduces is a defect.
fn chosen_also(
    meaning: Node,
    letter: Symbol,
    with: Node,
    g: &Grammar,
    at: (&str, usize),
) -> Checked<Node> {
    let mut found: Vec<Vec<usize>> = Vec::new();
    places_where(
        &meaning,
        &|n| introduces(n, letter),
        &mut Vec::new(),
        &mut found,
    );
    let Some(exists) = found.first() else {
        return Err(Problem::new(
            at.0,
            at.1,
            format!(
                "`{letter} is also chosen with …` names {letter}, which no `there exists` of the meaning introduces"
            ),
        ));
    };
    asked_also(meaning, exists, letter, with, g, at)
}

/// Whether `node` is a "there is" introducing `letter`.
fn introduces(node: &Node, letter: Symbol) -> bool {
    matches!(node.notation(), THERE_IS | THERE_IS_GROUP)
        && node
            .children()
            .first()
            .is_some_and(|l| l.is_name() && l.text() == letter)
}

/// Where the claim `said` introduces `letter`: the claim is a "there is",
/// and the letter is its own or that of one in what it asks, as `there are
/// p ∈ ℤ and q ∈ ℕ with …` nests them, beside anything an "and" joins to
/// it. A letter introduced under a "not" or an "if" is introduced by no
/// claim.
fn introduced_at(said: &Node, letter: Symbol) -> Option<Vec<usize>> {
    if !matches!(said.notation(), THERE_IS | THERE_IS_GROUP) {
        return None;
    }
    if introduces(said, letter) {
        return Some(Vec::new());
    }
    let body = said.children().len().checked_sub(1)?;
    let mut inner = introduced_beside(&said.children()[body], letter)?;
    inner.insert(0, body);
    Some(inner)
}

/// `introduced_at` in `asked`, or in a part of it an "and" joins.
fn introduced_beside(asked: &Node, letter: Symbol) -> Option<Vec<usize>> {
    if asked.notation() != AND.notation {
        return introduced_at(asked, letter);
    }
    asked.children().iter().enumerate().find_map(|(i, part)| {
        let mut inner = introduced_beside(part, letter)?;
        inner.insert(0, i);
        Some(inner)
    })
}

/// The defect of `q is also a B` where the sentence before it is no `there
/// is q … with`.
fn unintroduced(letter: Symbol, at: (&str, usize)) -> Problem {
    Problem::new(
        at.0,
        at.1,
        format!(
            "`{letter} is also a …` follows a sentence `there is {letter} … with …`, which introduces {letter}, and none stands before it"
        ),
    )
}

/// The condition of a sentence `q is also a B`, or `q is also B`, "q is a B"
/// as the page writes it without the "also"; None for any other sentence.
fn also_said(sentence: &Sentence) -> Option<ChosenCondition> {
    let (letter, rest) = sentence.text().split_once(char::is_whitespace)?;
    let mut chars = letter.chars();
    let named = chars.next().is_some_and(is_letter) && chars.all(is_mark);
    let mut words = rest.split_whitespace();
    let is_also = words.next() == Some("is") && words.next() == Some("also");
    let phrase: Vec<&str> = words.collect();
    let worded = !phrase.is_empty();
    (named && is_also && worded).then(|| ChosenCondition {
        letter: Symbol::of(letter),
        with: Written {
            text: Arc::from(format!("{letter} is {}", phrase.join(" "))),
            path: sentence.path,
            line: sentence.line,
            made: None,
        },
    })
}

/// The tree of `there is q … with P. q is also a B`: the claim's, and "q is
/// a B" read with q as the claim introduces it, put first in what it asks.
fn read_also(
    said: &Written,
    also: &ChosenCondition,
    g: &Grammar,
    sorts: &Sorts,
    at: (&str, usize),
) -> Checked<Route<Node>> {
    let claim = match said.formula()?.read_so_far(g, sorts)? {
        Built(claim) => claim,
        waits => return Ok(waits),
    };
    let Some(exists) = introduced_at(&claim, also.letter) else {
        return Err(unintroduced(also.letter, at));
    };
    let mut inside = sorts.clone();
    let introducing = node_at(&claim, &exists);
    match (introducing.notation(), introducing.children()) {
        (THERE_IS_GROUP, [group, identity, _]) => {
            let held = super::grammar::group_sorts(group.text());
            inside.insert(group.text(), held.set);
            inside.insert(identity.text(), held.element);
        }
        (_, [_, set, ..]) => {
            if let Some(held) = member_sort(set, g) {
                inside.insert(also.letter, held);
            }
        }
        _ => {}
    }
    let with = match also.with.formula()?.read_so_far(g, &inside)? {
        Built(with) => with,
        waits => return Ok(waits),
    };
    let node = asked_also(claim, &exists, also.letter, with, g, at)?;
    functions_placed(&node, g, at)?;
    Ok(Built(node))
}

/// `meaning` with `with` put first in what the "there is" at `exists`,
/// which introduces `letter`, asks of it, after the bound it writes. `with`
/// was read from a text of its own, so it stands in `meaning` as read from
/// none (`Node::unwritten`): nothing cuts its text from the claim's.
fn asked_also(
    meaning: Node,
    exists: &[usize],
    letter: Symbol,
    with: Node,
    g: &Grammar,
    at: (&str, usize),
) -> Checked<Node> {
    let with = with.unwritten();
    let binders = g.binders();
    let node = node_at(&meaning, exists);
    let count = node.children().len();
    let Some(body) = (0..count).find(|&i| {
        binders
            .get(&node.notation())
            .is_some_and(|b| b.is_body(i, count))
    }) else {
        return Err(Problem::new(
            at.0,
            at.1,
            format!("the `there exists` introducing {letter} has no body"),
        ));
    };
    // The first of the run of `and`s the body is, written without brackets.
    let mut first: Vec<usize> = exists.iter().copied().chain([body]).collect();
    while in_and_run(node_at(&meaning, &first), g) {
        first.push(0);
    }
    let leading = node_at(&meaning, &first).clone();
    let joined = match bound_on(&leading, letter) {
        true => made(g, AND, vec![leading, with]),
        false => made(g, AND, vec![with, leading]),
    };
    Ok(replaced(&meaning, &first, joined))
}

/// Whether `node` is a link of a run of `and`s written without brackets:
/// a node of two parts, at the level of `and`, as `_ and _` and `_, and _`
/// are, which the parser joins a bound into.
fn in_and_run(node: &Node, g: &Grammar) -> bool {
    let level_of = |id: NotationId| {
        g.notations
            .iter()
            .find(|n| n.record_id == id)
            .map(|n| n.level.as_str())
    };
    !node.grouped()
        && node.children().len() == 2
        && level_of(node.notation()).is_some_and(|l| !l.is_empty())
        && level_of(node.notation()) == level_of(AND.notation)
}

/// Whether `node` is the bound a `there exists` writes on its letter, `δ >
/// 0` or `δ ≠ 0`, as the parser joins it into the body.
fn bound_on(node: &Node, letter: Symbol) -> bool {
    let compared = match node.notation() {
        LOGICAL_NOT => match node.children() {
            [inner] if inner.notation() == EQUALITY => inner,
            _ => return false,
        },
        ORDER => node,
        _ => return false,
    };
    compared
        .children()
        .first()
        .is_some_and(|l| l.is_name() && l.text() == letter)
}

/// The places in `node`, each a path of children from it, of the nodes
/// `wanted` holds of, outermost first.
fn places_where(
    node: &Node,
    wanted: &dyn Fn(&Node) -> bool,
    path: &mut Vec<usize>,
    out: &mut Vec<Vec<usize>>,
) {
    if wanted(node) {
        out.push(path.clone());
    }
    for (i, child) in node.children().iter().enumerate() {
        path.push(i);
        places_where(child, wanted, path, out);
        path.pop();
    }
}

/// The node at `path` in `node`, a path of children from it.
fn node_at<'n>(node: &'n Node, path: &[usize]) -> &'n Node {
    path.iter().fold(node, |n, &i| &n.children()[i])
}

/// `node` with the node at `path` replaced by `by`.
fn replaced(node: &Node, path: &[usize], by: Node) -> Node {
    let Some((&first, rest)) = path.split_first() else {
        return by;
    };
    let mut children = node.children().to_vec();
    children[first] = replaced(&children[first], rest, by);
    node.with_children(children)
}

impl Display for Sentence {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> fmt::Result {
        f.write_str(self.text())
    }
}

/// A formula a tool makes from trees it has, by the notation the database
/// declares under `name` with the symbol or words `literal` (`+` of the two
/// `additive` patterns): the tree the parser builds for that notation over
/// those holes, made without text to read.
///
/// The code names the notations it makes, as `rules` names those it reads,
/// so one the database does not declare is a fault of the build, not of a
/// page.
pub fn made(g: &Grammar, spelling: Spelling, children: Vec<Node>) -> Node {
    let Some(n) = g
        .notations
        .iter()
        .find(|n| n.spelling() == spelling && n.holes.len() == children.len())
    else {
        panic!(
            "the database declares no notation {} written {} of {} holes",
            spelling.notation.name(),
            spelling.text(),
            children.len()
        );
    };
    Node::of(n.spelling(), Sort::of(&n.yields), children)
}

/// `made`, for a notation the database declares with one pattern of that
/// many holes, `∅` or `{_}`, named by the notation alone, its literal being
/// the pattern's own.
pub fn made_by_name(g: &Grammar, notation: NotationId, children: Vec<Node>) -> Node {
    // A spelling another record gives, x·c of c·x or x² of x^2, builds the
    // notation's tree and is not one of its patterns.
    let mut found = g.notations.iter().filter(|n| {
        n.spelling().notation == notation
            && *n.name == *notation.name()
            && n.holes.len() == children.len()
    });
    let (Some(n), None) = (found.next(), found.next()) else {
        panic!(
            "the database declares no one notation {} of {} holes",
            notation.name(),
            children.len()
        );
    };
    Node::of(n.spelling(), Sort::of(&n.yields), children)
}

/// The tokens the front end lexes a written part into, for a question about
/// how it is written rather than what it says: which names it writes, or
/// whether a quantifier writes a bound in place of its set, which reads as
/// the same tree as the long form. Lexing is the parser's first stage, so
/// this is the same reading, stopped before the tree.
///
/// A formula of one sentence gives the tokens the grammar keeps for it,
/// shared: the checker holds the tokens of every formula of the corpus at
/// once.
pub fn tokens(written: &Written, g: &Grammar) -> Checked<Arc<Vec<Token>>> {
    if let Some(made) = written.made.as_deref() {
        return parts_of(made)
            .into_iter()
            .map(|part| tokens(part, g))
            .collect::<Checked<Vec<_>>>()
            .map(|all| Arc::new(all.iter().flat_map(|t| t.iter().cloned()).collect()));
    }
    let mut all = written
        .sentences()
        .iter()
        .map(|s| match s.made {
            Some(_) => tokens(&s.as_written(), g),
            None => g.tokens(s.text(), Lexing::Page, s.path(), s.line()),
        })
        .collect::<Checked<Vec<_>>>()?;
    if all.len() == 1 {
        return Ok(all.remove(0));
    }
    Ok(Arc::new(
        all.iter().flat_map(|t| t.iter().cloned()).collect(),
    ))
}

/// What the page reads `node` as, printed: a tree a tool built, read back
/// as the page would read its printed form with `sorts`. It answers a
/// question about the printer and the notations, whether a tree is one the
/// page writes as itself (`|x − c|` is, of two numbers, and `|xc|` is a
/// distance between points); the printed text is no page's, and is read
/// nowhere else. Declined where no reading takes the printed text whole:
/// the page does not write the tree, which is an answer and no defect.
pub fn read_back(g: &Grammar, node: &Node, sorts: &Sorts) -> Checked<Route<Node>> {
    let sentence = Written::new(g.print(node), "", 0).formula()?;
    let at = (sentence.path(), sentence.line());
    match parse_whole(sentence.text(), Lexing::Page, g, sorts, at.0, at.1)? {
        Parse::Read(read) => {
            functions_placed(&read, g, at)?;
            Ok(Built(read))
        }
        Parse::Unread(why) => Ok(Route::no(why.message)),
        Parse::Waits(why) => Err(why.into_problem(at.0, at.1)),
    }
}

/// A formula the code writes with letters to fill, `x ≠ 0`, read as the
/// page's are, by the one parser; the letters are then filled with trees
/// (`matching::substitute_apart`). The text is the code's own, fixed when it is
/// compiled, so no formula is put together as text and read: what fills it
/// is a tree.
pub fn template(text: &'static str, g: &Grammar, sorts: &Sorts) -> Checked<Node> {
    Written::new(text, "", 0).formula()?.read(g, sorts)
}

/// A record's condition, a formula over the holes of the operation it is
/// said of, `_2 ≠ 0` for a quotient (`DATABASE.md`), read with `sorts`
/// giving each hole its sort. The holes are names here and nowhere else.
pub fn condition(written: &Written, g: &Grammar, sorts: &Sorts) -> Checked<Node> {
    let sentence = written.formula()?;
    match parse(
        sentence.text(),
        Lexing::Holes,
        g,
        sorts,
        sentence.path(),
        sentence.line(),
    )? {
        Built(node) => Ok(node),
        Declined(why) => Err(why.into_problem(sentence.path(), sentence.line())),
    }
}

/// A template filled: each letter it writes read with the sort of the tree
/// that fills it, whatever the page calls that letter, and then that tree
/// put in its place. A template binds no letter of what fills it.
pub fn filled(
    text: &'static str,
    g: &Grammar,
    sorts: &Sorts,
    fills: &[(&str, &Node)],
) -> Checked<Node> {
    let mut local = sorts.clone();
    let mut put = Binding::new();
    for (letter, node) in fills {
        local.insert(Symbol::of(letter), node.sort().clone());
        put.insert(Symbol::of(letter), (*node).clone());
    }
    let made = template(text, g, &local)?;
    Ok(matching::substitute_apart_by(&made, &put, &g.binders()))
}

/// `a rel b`, and `a ≡ b (mod n)` for a congruence, as a chain's link
/// claims it (`GRAMMAR.md`, calculation chains); a defect for a relation a
/// chain does not join by, a `≡` with no modulus, or a modulus on any other
/// relation.
pub fn related(
    g: &Grammar,
    sorts: &Sorts,
    relation: &str,
    a: &Node,
    b: &Node,
    modulus: Option<&Node>,
    at: (&str, usize),
) -> Checked<Node> {
    // The 1 of `= 1` is the ring's after a term of 𝔽₂[G].
    let [a, b] = &beside(g, a, b, sorts);
    let terms = [("a", a), ("b", b)];
    let form = match (relation, modulus) {
        ("=", None) => "a = b",
        ("≤", None) => "a ≤ b",
        ("<", None) => "a < b",
        ("≥", None) => "a ≥ b",
        (">", None) => "a > b",
        ("≡", Some(n)) => {
            return filled("a ≡ b (mod n)", g, sorts, &[("a", a), ("b", b), ("n", n)]);
        }
        ("≡", None) => {
            return Err(Problem::new(at.0, at.1, "a ≡ line says its modulus"));
        }
        (_, Some(_)) => {
            return Err(Problem::new(at.0, at.1, "only a ≡ line says a modulus"));
        }
        _ => {
            return Err(Problem::new(
                at.0,
                at.1,
                format!(
                    "a chain line joins by =, ≤, <, ≥, > or ≡, and not by {relation:?}"
                ),
            ));
        }
    };
    filled(form, g, sorts, &terms)
}

/// The terms of a chain as its rows read them (`related`): beside a term of a
/// group's ring, a 1 or a 0 alone in a row is the ring's. None where each
/// reads as it does alone.
pub fn chain_terms(g: &Grammar, sorts: &Sorts, terms: &[Node]) -> Option<Vec<Node>> {
    let of_ring = terms.iter().find(|t| t.sort().is(RING_ELEMENT))?;
    let read: Vec<Node> = terms
        .iter()
        .map(|t| {
            let [_, read] = beside(g, of_ring, t, sorts);
            read
        })
        .collect();
    let alone = read.iter().zip(terms).all(|(r, t)| r.spelt_alike(t));
    (!alone).then_some(read)
}

/// The formula the notation written `pattern` builds over `children`, where
/// the database declares one; the words of the pattern are the page's, as
/// `be one-to-one` names the notation `_ : _ → _ is one-to-one`. Where
/// several share the pattern, the sorts of the children tell them apart as
/// the parser's do: f(k) applies a function and b(i) takes an entry of a
/// vector.
pub fn made_as(g: &Grammar, pattern: &str, children: Vec<Node>) -> Option<Node> {
    let shared: SmallVec<[&Notation; 2]> = g
        .notations
        .iter()
        .filter(|n| n.pattern == pattern && takes_count(n, children.len()))
        .collect();
    let n = match shared.as_slice() {
        [one] => *one,
        _ => *shared.iter().find(|n| {
            children.iter().enumerate().all(|(at, c)| {
                n.holes
                    .get(n.hole_of(at, children.len()))
                    .is_some_and(|hole| made_fits(hole, c))
            })
        })?,
    };
    let node = Node::of(n.spelling(), Sort::of(&n.yields), children);
    // A pattern declared as the negation of another builds the other and
    // wraps it, as the parser builds it: `a ≠ b` is not (a = b).
    Some(match n.fold {
        Some(fold) => Node::of(fold, Sort::of("formula"), vec![node]),
        None => node,
    })
}

/// Whether a node of `n` may have `count` children: as many as its pattern
/// writes holes, or more by repeats of a run of them (`Repeat`).
fn takes_count(n: &Notation, count: usize) -> bool {
    n.holes.len() == count
        || n.repeat
            .as_ref()
            .is_some_and(|r| r.run.extra(count).is_some())
}

/// Whether `child` fills `hole` of a notation `made_as` builds: a letter
/// fills the hole a binder names its letter in, the k of Σ(k = 1 to n),
/// and any other hole takes what its sort fits.
fn made_fits(hole: &str, child: &Node) -> bool {
    match hole {
        "variable" => child.is_name(),
        _ => fits(hole, child.sort()),
    }
}

/// A numeral, as the parser reads one.
pub fn numeral(digits: &str) -> Node {
    Node::numeral(digits)
}

/// Several sentences as one claim: their conjunction, joined from the left
/// as a claim of several sentences is (`SYNTAX.md`); the one sentence where
/// there is one.
pub fn conjoined(g: &Grammar, said: Vec<Node>) -> Option<Node> {
    joined(g, AND, said)
}

/// What a chain of equations states: the equation between each term and
/// the next, `a = b` and `b = c` of `a = b = c` (`SYNTAX.md`). None for any
/// other node.
pub fn chain_links(g: &Grammar, node: &Node) -> Option<Vec<Node>> {
    (node.notation() == EQUAL_CHAIN).then(|| {
        node.children()
            .windows(2)
            .map(|two| made(g, EQUALS, two.to_vec()))
            .collect()
    })
}

/// What a line claiming a chain of equations supplies: the equation between
/// any two of its terms, `a = c` of `a = b = c` as well as its links
/// (`SYNTAX.md`). None for any other node.
pub fn chain_pairs(g: &Grammar, node: &Node) -> Option<Vec<Node>> {
    chain_pairs_placed(g, node)
        .map(|pairs| pairs.into_iter().map(|p| p.equation).collect())
}

/// The equation between two terms of a chain, with where they stand.
#[derive(Clone, Debug)]
pub struct ChainPair {
    /// The place of the first term among the chain's terms, from 0.
    pub from: usize,
    /// The place of the second, after the first.
    pub to: usize,
    /// The equation, the first term = the second.
    pub equation: Node,
}

/// `chain_pairs`, each equation with the places of its two terms: x = w of
/// x = y = z = w joins the terms at 0 and 3. None for any other node.
pub fn chain_pairs_placed(g: &Grammar, node: &Node) -> Option<Vec<ChainPair>> {
    if node.notation() != EQUAL_CHAIN {
        return None;
    }
    let terms = &node.children();
    let mut pairs = Vec::new();
    for (from, first) in terms.iter().enumerate() {
        for (to, second) in terms.iter().enumerate().skip(from + 1) {
            pairs.push(ChainPair {
                from,
                to,
                equation: made(g, EQUALS, vec![first.clone(), second.clone()]),
            });
        }
    }
    Some(pairs)
}

/// Several formulas joined by "or", from the left, as `A or B or C` reads.
pub fn disjoined(g: &Grammar, said: Vec<Node>) -> Option<Node> {
    joined(g, OR, said)
}

fn joined(g: &Grammar, by: Spelling, mut said: Vec<Node>) -> Option<Node> {
    if said.is_empty() {
        return None;
    }
    let first = said.remove(0);
    Some(
        said.into_iter()
            .fold(first, |whole, next| made(g, by, vec![whole, next])),
    )
}

/// The sentences of a text, each without its full stop.
///
/// Each is where it stands in `text`, in bytes, so that a sentence shares
/// the text it was cut from. Kept inline: nearly every formula is one
/// sentence, and a formula is cut every time it is read.
fn split(text: &str) -> SmallVec<[Range<usize>; 2]> {
    let mut out = SmallVec::new();
    let mut start = 0;
    let mut chars = text.char_indices().peekable();
    let mut before = None;
    while let Some((at, c)) = chars.next() {
        if c.is_whitespace() && before == Some('.') {
            while chars.next_if(|(_, w)| w.is_whitespace()).is_some() {}
            out.extend(sentence_within(text, start..at));
            start = chars.peek().map_or(text.len(), |&(next, _)| next);
            before = None;
            continue;
        }
        before = Some(c);
    }
    out.extend(sentence_within(text, start..text.len()));
    out
}

/// The sentence a piece of `text` holds, without the spaces around it or
/// its full stop; None for a piece that holds nothing.
fn sentence_within(text: &str, piece: Range<usize>) -> Option<Range<usize>> {
    let written = &text[piece.clone()];
    let from = piece.start + (written.len() - written.trim_start().len());
    let said = str::trim(str::trim(written).trim_end_matches('.'));
    (!said.is_empty()).then(|| from..from + said.len())
}
