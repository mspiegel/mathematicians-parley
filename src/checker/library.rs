//! What each theorem's lines give the checks that read them.

use std::cell::{OnceCell, RefCell};
use std::collections::BTreeSet;
use std::sync::Arc;
use std::{iter, slice};

use indexmap::{IndexMap, IndexSet};

use crate::methods::membership::UsedBare;
use crate::methods::terms::Targets;
use rustc_hash::FxHashMap;

use super::citations;
use super::record::{CheckedTheorem, FirstAt, PageReading, PartKey};
use super::shapes::{ShapeReading, Shapes};
use super::structure::{labels_in_scope, Declared};
use crate::citing::{
    self, at_a_member, conjuncts_in, finished, implied_by, introduction, said_once,
    subset_members, GroupLine, Implication, Introduced, Library, Parts, Taken,
};
use crate::corpus::proof::RowsMet;
use crate::corpus::{
    proof, Intro, Kinded, Method, Opener, Step, StepPlace, Theorem, Values,
};
use crate::formula::page::{
    chain_pairs_placed, conjoined, filled, ChainPair, Sentence, Written,
};
use crate::formula::symbol::Symbol;
use crate::formula::{Node, Sort, Sorts, Whole};
use crate::matching::{
    alike_how, expand, free_names, standard, substitute_apart, substituted_in, Binding,
    Context, Defined, Definitions, Meeting, Reading, Unfolds,
};
use crate::memo::Memo;
use crate::notations::{
    FOR_ALL, IS_A_GROUP, MEMBERSHIP, NUMBER_SYSTEMS, PLANE, POWERSET, SUM,
};
use crate::outcome::Route;
use crate::rules::System;
use crate::sorts::introduction::{Form, Introduction};
use crate::sorts::{
    cited_defines, citing_labels, statement_definitions, Env, OutsideDefines, TYPING,
};
use crate::Checked;

type PartsKey = (StepPlace, String, String, Vec<String>, Vec<String>);

/// Which search of an item's groups a check asks of a step's parts
/// (`citations::searched`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Search {
    /// The group whose conclusions cover the claim (`citing::taken`).
    Takes,
    /// The group whose "there is" the step obtains through
    /// (`citing::obtained`).
    Obtains,
    /// The group whose conclusions alone cover the claim, its hypotheses
    /// not asked (`citations::concluded_alone`).
    Alone,
}

/// A search's place in `Known::searches`: the step's parts and the item's
/// groups, each by the address of the one shared copy the run keeps of it.
type SearchKey = (usize, usize, Search);

/// Every line a step's citation may name, by the reference that names it,
/// with what the line says.
pub type Statements = IndexMap<String, Stated>;

/// One sentence of a line in scope at a step (`Known::scope_sentences`).
pub struct ScopeSentence {
    /// The line, by the reference that names it.
    pub line: String,
    /// The sentence's place among those the line writes, from 0.
    pub sentence: usize,
    /// The sentence as `scope_lines` reads it.
    pub node: Node,
}

/// One thing a cited line says (`Known::says`).
#[derive(Clone, Debug)]
pub struct Said {
    /// As the page writes it; a fact the line says without writing it is
    /// spelt as its rule spells it. A comparison puts it in its standard
    /// form and reads a define the citation names out where the two trees
    /// differ (`Known::alike_through`).
    pub written: Node,
    pub from: SaidFrom,
    /// Of a fact the line implies (`SaidFrom::Implied`), what implies it.
    pub implied: Option<Implied>,
}

/// What implies a fact a line says without writing it: another thing the
/// line says, and the rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Implied {
    /// Where in the line the implying fact comes from; never itself implied.
    pub source: SaidFrom,
    pub rule: Implication,
}

/// One thing a line says, before it is read as a citation reads it.
struct Saying {
    node: Node,
    from: SaidFrom,
    implied: Option<Implied>,
}

impl Saying {
    fn of(node: Node, from: SaidFrom) -> Saying {
        Saying {
            node,
            from,
            implied: None,
        }
    }
}

/// Where in a line one thing it says comes from, each counted from 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SaidFrom {
    /// A sentence as written.
    Sentence(usize),
    /// The conjunction of the line's several sentences.
    Whole,
    /// A part of a sentence joined by "and".
    Part { sentence: usize, part: usize },
    /// An equation between two terms of a chain the sentence writes, by
    /// the places of the two among the chain's terms (`ChainPair`).
    Pair {
        sentence: usize,
        from: usize,
        to: usize,
    },
    /// The sentence, a "for all", read at a block's letter, or with `part`
    /// a part of that reading joined by "and".
    AtLetter {
        sentence: usize,
        part: Option<usize>,
    },
    /// A part of a sentence joined by "and" that is a "for all", read at a
    /// block's letter.
    PartAtLetter { sentence: usize, part: usize },
    /// What a membership, a range or a function's type the sentence says
    /// implies.
    Implied(usize),
    /// A subset the sentence says, as "for all" of its members.
    Members(usize),
}

impl SaidFrom {
    /// Whether the line writes it, as a sentence, a part of one, or their
    /// conjunction.
    pub fn is_written(&self) -> bool {
        matches!(
            self,
            SaidFrom::Sentence(_) | SaidFrom::Whole | SaidFrom::Part { .. }
        )
    }
}

/// What a line a citation may name says: formula text, a step's claim or
/// an assumption; or a `let` line's introduction, which asserts what its
/// form does (`Introduction::asserted`).
#[derive(Clone)]
pub enum Stated {
    Written(Written),
    Introduced(Introduction),
    /// A naming `let` that says what kind of number its name is, `let m =
    /// gcd(s, w), a natural number`: the name, and the number system the
    /// kind's record names, which the line says the name is in.
    Kind {
        name: Written,
        set: Written,
    },
    /// An induction hypothesis: what its induction's claim, "for all k ∈ X,
    /// …", says at its letter.
    Hypothesis(Written),
    /// A line cited where lets `let x ∈ X` introduce letters: the header's,
    /// and those opening blocks around the citing step below the line. What
    /// it writes, and the lets, by which a sentence "for all a ∈ X, P(a)"
    /// of it supplies P(x) as well (`SYNTAX.md`).
    InBlocks {
        line: Written,
        lets: Arc<Vec<BlockLet>>,
    },
}

/// A line as `Known::says` keeps what it says: the formula text it is made
/// of, kind by kind. An introduction is named by its body, from which it is
/// read (`Introduction::read`), and a line in blocks by its lets' bodies.
#[derive(Clone, PartialEq, Eq, Hash)]
enum LineKey {
    Written(Written),
    Introduced(Written),
    Kind { name: Written, set: Written },
    Hypothesis(Written),
    InBlocks { line: Written, lets: Vec<Written> },
}

impl LineKey {
    fn of(stated: &Stated) -> LineKey {
        match stated {
            Stated::Written(w) => LineKey::Written(w.clone()),
            Stated::Introduced(i) => LineKey::Introduced(i.body.clone()),
            Stated::Kind { name, set } => LineKey::Kind {
                name: name.clone(),
                set: set.clone(),
            },
            Stated::Hypothesis(w) => LineKey::Hypothesis(w.clone()),
            Stated::InBlocks { line, lets } => LineKey::InBlocks {
                line: line.clone(),
                lets: lets.iter().map(|l| l.introduction.body.clone()).collect(),
            },
        }
    }
}

/// A `let x ∈ X` line of the header, or opening a block around a step: its
/// label, and what it introduces.
#[derive(Clone)]
pub struct BlockLet {
    pub label: String,
    pub introduction: Introduction,
    /// Whether the let is the header's, whose letter a block's of the same
    /// set hides.
    pub header: bool,
}

/// A membership `x ∈ X` a `let` a line is cited under says, where it
/// stands, and whether the let is the header's.
struct LetMember {
    member: Node,
    at: super::record::FirstAt,
    header: bool,
}

impl Stated {
    /// The line's text as written, for a message.
    pub fn text(&self) -> &str {
        match self {
            Stated::Written(w) => w.text(),
            Stated::Introduced(i) => i.body.text(),
            Stated::Kind { name, .. } => name.text(),
            Stated::Hypothesis(claim) => claim.text(),
            Stated::InBlocks { line, .. } => line.text(),
        }
    }

    /// The line it stands on; None for a kind, which stands under its
    /// define.
    pub fn line(&self) -> Option<usize> {
        match self {
            Stated::Written(w) | Stated::Hypothesis(w) => Some(w.line()),
            Stated::Introduced(i) => Some(i.body.line()),
            Stated::InBlocks { line, .. } => Some(line.line()),
            Stated::Kind { .. } => None,
        }
    }
}

/// What a theorem's lines give every check of it, read once a run.
///
/// The sort of each name depends on the theorem alone, what each `define`
/// stands for on the lines a citation names, the lines a citation may name
/// on its step, and what a step's citation supplies on the step. Each is
/// read the first time a check asks and kept for the run; nothing that uses
/// them changes them.
///
/// What a step's citation supplies is kept by what it depends on — the
/// step, its claim and reason, the lines it names and its requires lines —
/// so that a step with a
/// line taken away, as `work::check_work` asks about, is read afresh.
pub struct Known<'a> {
    pub thm: &'a Theorem,
    pub env: Env<'a>,
    pub sorts: Sorts,
    /// What the notations are, read once for the corpus: which spelling of a
    /// relation is another turned around (`matching::standard`).
    pub ctx: &'a Context,
    /// The notations' and library functions' targets, read once for the
    /// corpus, which say what operation a term applies, as the membership
    /// rule's closure reads it (`methods::membership::Facts::targets`).
    pub targets: &'a Targets,
    /// The definitions from outside the theorem a citation may write out.
    outside: OutsideDefines,
    cited: Memo<Vec<String>, Arc<Definitions>>,
    scopes: Memo<ScopeKey, Arc<Statements>>,
    /// What is in scope at each place a step stands, read once for the
    /// place: a step's copies with a line taken away stand there too
    /// (`Known::in_scope`).
    in_scope: Memo<ScopeKey, Arc<InScope>>,
    parts: Memo<PartsKey, Arc<Parts>>,
    /// Each search a check has asked of a step's citation, which several
    /// checks ask alike: the parts and the groups are kept for the run
    /// (`parts`, `Library::groups`), so their addresses name them.
    pub(super) searches: Memo<SearchKey, Arc<Route<Taken>>>,
    /// What each line asked of says (`Known::says`).
    said: Memo<LineKey, Arc<[Said]>>,
    /// The theorem's blocks and where each step stands, made once
    /// (`CheckedTheorem::of`, `Known::shape`).
    shape: OnceCell<CheckedTheorem>,
    /// Each sentence read, by its text (`Known::parse`).
    parsed: RefCell<FxHashMap<String, Node>>,
    /// The defined names that stand for a number system, made once
    /// (`Known::systems`).
    systems: OnceCell<Definitions>,
    /// The shape of each matrix and vector the theorem names, made once
    /// (`Known::shapes`).
    shapes: OnceCell<Shapes>,
    /// Each sentence of the page read, by where it is written and its text,
    /// for the build (`CheckedTheorem::page`).
    page: RefCell<FxHashMap<PartKey, Node>>,
    /// Each fact a membership was shown from with an identity element
    /// dropped, by the reason that asked it (`Known::used_bare`), which the
    /// one walk asks what each element leaves of
    /// (`formulas::identities_read`).
    bare_uses: RefCell<IndexMap<ReasonKey, Vec<UsedBare>>>,
    /// How far out each `substitute` row reads its change, found once its
    /// reasons' equations are read (`formulas::rows_met`).
    rows_met: OnceCell<RowsMet>,
    /// What a row reads before then: the one term where it parts.
    rows_unmet: RowsMet,
}

/// Where a step stands and the letter its claim says "for all" of
/// (`Known::member_letter`), on which what is in scope there depends.
type ScopeKey = (StepPlace, usize, Option<Symbol>);

/// A reason a membership is asked for: the line its justification is on,
/// and the requires lines of the step it is read as, so that a step with a
/// requires line taken away (`work::check_work`) is asked afresh; or a
/// line of the statement, by its page line, with none.
#[derive(Clone, PartialEq, Eq, Hash)]
struct ReasonKey {
    line: usize,
    requires: Vec<String>,
}

impl ReasonKey {
    fn statement(line: usize) -> ReasonKey {
        ReasonKey {
            line,
            requires: Vec::new(),
        }
    }

    fn of(reason: &Step) -> ReasonKey {
        ReasonKey {
            line: reason.just.line,
            requires: reason
                .requires
                .iter()
                .map(|r| r.fact.text().to_string())
                .collect(),
        }
    }
}

impl<'a> Known<'a> {
    /// `sorts` is what the theorem's one reading settled (`checker::run`).
    pub fn new(
        thm: &'a Theorem,
        env: Env<'a>,
        sorts: Sorts,
        ctx: &'a Context,
        targets: &'a Targets,
    ) -> Known<'a> {
        Known {
            thm,
            env,
            sorts,
            ctx,
            targets,
            outside: OutsideDefines::of(thm, env),
            cited: Memo::default(),
            scopes: Memo::default(),
            in_scope: Memo::default(),
            parts: Memo::default(),
            searches: Memo::default(),
            said: Memo::default(),
            shape: OnceCell::new(),
            parsed: RefCell::new(FxHashMap::default()),
            systems: OnceCell::new(),
            shapes: OnceCell::new(),
            page: RefCell::new(FxHashMap::default()),
            bare_uses: RefCell::new(IndexMap::new()),
            rows_met: OnceCell::new(),
            rows_unmet: RowsMet::default(),
        }
    }

    /// How far out each `substitute` row of the theorem reads the change it
    /// makes (`RowsMet`), once `set_rows_met` has said; until then each
    /// reads the one term where it parts from the row above.
    pub fn rows_met(&self) -> &RowsMet {
        self.rows_met.get().unwrap_or(&self.rows_unmet)
    }

    /// Settle how far out each `substitute` row reads its change
    /// (`formulas::rows_met`), once for the theorem.
    pub fn set_rows_met(&self, met: RowsMet) {
        let _ = self.rows_met.set(met);
    }

    /// Hand back the facts a membership asked by `reason` was shown from
    /// with an identity element dropped (`membership::BaredFacts::used`).
    pub fn used_bare(&self, reason: &Step, used: &[UsedBare]) {
        self.hand_back(ReasonKey::of(reason), used);
    }

    fn hand_back(&self, key: ReasonKey, used: &[UsedBare]) {
        if used.is_empty() {
            return;
        }
        let mut uses = self.bare_uses.borrow_mut();
        let held = uses.entry(key).or_default();
        for u in used {
            if !held.iter().any(|h| h.fact.spelt_alike(&u.fact)) {
                held.push(u.clone());
            }
        }
    }

    /// Hand back the facts a membership asked of the statement's line at
    /// page line `line`, a hypothesis or the conclusion, was shown from with
    /// an identity element dropped.
    pub fn used_bare_in_statement(&self, line: usize, used: &[UsedBare]) {
        self.hand_back(ReasonKey::statement(line), used);
    }

    /// The facts handed back for `reason` (`used_bare`).
    pub fn bare_used(&self, reason: &Step) -> Vec<UsedBare> {
        self.handed_back(&ReasonKey::of(reason))
    }

    /// The facts handed back for the statement's line at page line `line`
    /// (`used_bare_in_statement`).
    pub fn bare_used_in_statement(&self, line: usize) -> Vec<UsedBare> {
        self.handed_back(&ReasonKey::statement(line))
    }

    fn handed_back(&self, key: &ReasonKey) -> Vec<UsedBare> {
        self.bare_uses
            .borrow()
            .get(key)
            .cloned()
            .unwrap_or_default()
    }

    /// The shape of each matrix and vector the theorem's `let` lines and
    /// defines name (`Shapes::of_theorem`).
    pub fn shapes(&self) -> &Shapes {
        self.shapes.get_or_init(|| {
            Shapes::of_theorem(self.thm, self.env, &self.sorts, self.targets)
        })
    }

    /// What `Shapes::of` reads a term with.
    pub fn shape_reading(&self) -> ShapeReading<'_> {
        ShapeReading {
            g: self.env.g,
            targets: self.targets,
            met: None,
        }
    }

    /// Each defined name the theorem may write that stands for a number
    /// system, its defines read out, with the system: M of `let M = ℕ`, and
    /// W of `let W = V` with `let V = ℤ`. Such a name is the system wherever
    /// it is written, as `parse` reads it, so that `m ∈ M` says m ∈ ℕ. A
    /// value that is any other set, `{n ∈ ℤ : n > 0}`, is no system.
    pub fn systems(&self) -> &Definitions {
        self.systems.get_or_init(|| {
            let labels: Vec<String> =
                self.thm.defines.iter().map(|d| d.label.clone()).collect();
            let mut all = statement_definitions(self.thm, self.env, &self.sorts);
            all.extend(cited_defines(self.thm, self.env, &self.sorts, &labels));
            all.iter()
                .filter_map(|(name, d)| system_named(name, d, &all, self.ctx))
                .collect()
        })
    }

    /// Drop what has been worked out for the theorem: once its record is
    /// made, nothing reads it again, and the theorems checked after it would
    /// otherwise hold every one's until the run ends. A later question is
    /// worked out again.
    pub fn forget(&self) {
        self.cited.clear();
        self.scopes.clear();
        self.in_scope.clear();
        self.parts.clear();
        self.searches.clear();
        self.said.clear();
        self.parsed.borrow_mut().clear();
        self.page.borrow_mut().clear();
        self.bare_uses.borrow_mut().clear();
    }

    /// Every sentence of the page read so far, for the record the build is
    /// handed (`CheckedTheorem::page`).
    pub fn page_reading(&self) -> PageReading {
        PageReading::new(self.page.borrow().clone())
    }

    /// What each definition the theorem sees from outside it stands for,
    /// written out (`sorts::file_definitions`).
    pub fn outside_definitions(&self) -> &Definitions {
        &self.outside.outside
    }

    /// A sentence of the page read, kept for the build: by `parse`, and by
    /// the checks that read a define's rule with its own letters' sorts.
    /// The first reading of a sentence is the one kept. What a naming let
    /// says, made as the step it would be, is the checker's reading and no
    /// line's: the build reads the let's own parts at its line.
    fn keep(&self, sentence: &Sentence, node: &Node) {
        if sentence.stands_for_a_let() {
            return;
        }
        let key = PartKey::of(sentence);
        self.page
            .borrow_mut()
            .entry(key)
            .or_insert_with(|| node.clone());
    }

    /// A sentence of the page read with sorts of its own, a define's rule
    /// with its argument's sort or its index a number, and kept for the
    /// build in place of any reading with the theorem's sorts, as this is
    /// how the line means it.
    pub fn keep_read(&self, sentence: &Sentence, sorts: &Sorts) -> Checked<Node> {
        let node = sentence.read(self.env.g, sorts)?;
        let key = PartKey::of(sentence);
        self.page.borrow_mut().insert(key, node.clone());
        Ok(node)
    }

    /// The blocks of `thm`, the theorem this knows, and where each of its
    /// steps stands: what scopes and defines are read against.
    pub fn shape(&self) -> &CheckedTheorem {
        self.shape.get_or_init(|| CheckedTheorem::of(self.thm))
    }

    /// Each sentence of a written part as written (`read_as_written`), in
    /// the order written; one that does not read is left out, as
    /// `check_formulas` reports it.
    pub fn said_written(&self, written: &Written) -> Vec<Node> {
        written
            .sentences()
            .iter()
            .filter_map(|s| self.read_as_written(s))
            .collect()
    }

    /// A written part as one formula as a calculating method at `step` reads
    /// it: each define the step cites written out at every application, for
    /// its value (`citing_step`), in the standard order; None where a
    /// sentence does not read. `inspection` decides `2 ∈ S` of `let S = {1,
    /// 2, 3}` so.
    pub fn whole_valued(&self, step: &Step, written: &Written) -> Option<Node> {
        let defined = self.citing_step(step);
        let said: Option<Vec<Node>> = written
            .sentences()
            .iter()
            .map(|s| self.read_valued(s, &defined))
            .collect();
        conjoined(self.env.g, said?)
    }

    /// A written part as one formula, as written with its defined names
    /// kept (`read_as_written`): its sentence, or the conjunction of its
    /// sentences, as a claim of several is one claim (`SYNTAX.md`); None
    /// where a sentence does not read, which `check_formulas` reports.
    pub fn whole_as_written(&self, written: &Written) -> Option<Node> {
        let read: Option<Vec<Node>> = written
            .sentences()
            .iter()
            .map(|s| self.read_as_written(s))
            .collect();
        conjoined(self.env.g, read?)
    }

    /// Each thing a line says, read as written: a sentence of what is
    /// written, or a formula its introduction asserts. One that does not
    /// read is None, which `check_formulas` reports of a sentence and the
    /// elaborator of an introduction.
    fn said_parts(&self, stated: &Stated) -> Vec<Option<Node>> {
        match stated {
            Stated::Written(w) | Stated::InBlocks { line: w, .. } => w
                .sentences()
                .iter()
                .map(|s| self.read_as_written(s))
                .collect(),
            Stated::Introduced(i) => match i.asserted(self.env.g, &self.sorts) {
                Ok(said) => said
                    .into_iter()
                    .map(|n| Some(self.systems_read(n)))
                    .collect(),
                Err(_) => vec![None],
            },
            Stated::Kind { name, set } => {
                let read = |w: &Written| self.read_as_written(&w.formula().ok()?);
                let said = match (read(name), read(set)) {
                    (Some(x), Some(s)) => {
                        let fills = [("x", &x), ("S", &s)];
                        filled("x ∈ S", self.env.g, &self.sorts, &fills).ok()
                    }
                    _ => None,
                };
                vec![said]
            }
            Stated::Hypothesis(claim) => {
                let statement = claim
                    .formula()
                    .ok()
                    .and_then(|s| self.read_as_written(&s))
                    .and_then(|c| match (c.notation(), c.children()) {
                        (FOR_ALL, [_, _, body]) => Some(body.clone()),
                        _ => None,
                    });
                vec![statement]
            }
        }
    }

    /// The letters a formula binds for itself: each a binder holds, by what
    /// the grammar declares it holds (`for all c ∈ ℕ`, `{c ∈ A : …}`,
    /// `Σ(c = 1 to n)`).
    pub fn bound(&self, node: &Node) -> BTreeSet<String> {
        let binders = self.env.g.binders();
        let mut out = BTreeSet::new();
        for n in node.walk() {
            let Some(binds) = binders.get(&n.notation()) else {
                continue;
            };
            for at in binds.held_of(&n) {
                if let Some(letter) = n.children().get(at).filter(|l| l.is_name()) {
                    out.insert(letter.text().to_string());
                }
            }
        }
        out
    }

    /// A tree as a calculating method reads it: each define of `defined`
    /// written out at every application, for its value, in the standard
    /// order (`read_valued`). A check comparing two trees reads them as
    /// written and meets them through `alike_through`.
    pub fn valued(&self, node: &Node, defined: &Definitions) -> Node {
        standard(&self.written_out(node, defined), self.ctx)
    }

    /// A tree with each define of `defined` written out at every
    /// application, for its value, and otherwise as the page spells it:
    /// `valued` before the standard spelling.
    pub fn written_out(&self, node: &Node, defined: &Definitions) -> Node {
        expand(node, defined, &self.ctx.binders)
    }

    /// The sentence read with its defined names kept, as a message prints
    /// it; None where it does not read, which `check_formulas` reports.
    pub fn read_as_written(&self, sentence: &Sentence) -> Option<Node> {
        self.parse(sentence).ok()
    }

    /// The sentence parsed with the theorem's sorts, or why it does not
    /// read. The sorts are the theorem's throughout, so a sentence's text
    /// decides its tree, and each text is parsed once; a reading that fails
    /// is not kept, as its problem says where the sentence is written.
    pub fn parse(&self, sentence: &Sentence) -> Checked<Node> {
        let Some(text) = sentence.deciding_text() else {
            let node = self.systems_read(sentence.read(self.env.g, &self.sorts)?);
            self.keep(sentence, &node);
            return Ok(node);
        };
        let cached = self.parsed.borrow().get(text).cloned();
        let node = match cached {
            Some(node) => node,
            None => {
                let node = self.systems_read(sentence.read(self.env.g, &self.sorts)?);
                self.parsed
                    .borrow_mut()
                    .insert(text.to_string(), node.clone());
                node
            }
        };
        self.keep(sentence, &node);
        Ok(node)
    }

    /// A sentence's tree with each name for a number system written as the
    /// system (`systems`).
    pub(in crate::checker) fn systems_read(&self, node: Node) -> Node {
        match self.systems().is_empty() {
            true => node,
            false => expand(&node, self.systems(), &self.ctx.binders),
        }
    }

    /// Whether two readings are one formula: alike but for the letters they
    /// bind, the way round an equation is written (`matching::alike`), and
    /// the spelling of an order, `x > 0` for `0 < x` (`matching::standard`).
    /// The order of anything else, the two sides of an "or" among them, is
    /// kept: a disjunction has one pattern, and nothing turns it.
    pub fn alike(&self, a: &Node, b: &Node) -> bool {
        self.alike_how(a, b).is_some()
    }

    /// The sentences a formula says: an "and" taken apart, and a chain of
    /// equations into its links, as every reader of a part takes them
    /// (`citing::conjuncts_in`).
    pub fn conjuncts(&self, node: &Node) -> Vec<Node> {
        conjuncts_in(node, self.ctx, self.env.g)
    }

    /// `alike`, with how the two met (`matching::Meeting`): respelt where
    /// they meet only once a side is in the standard spelling.
    pub fn alike_how(&self, a: &Node, b: &Node) -> Option<Meeting> {
        self.alike_through(a, b, None)
    }

    /// `alike_how`, reading out a define of `unfolds` where the two differ
    /// and the other asks for what it names (`matching::Reading`); the
    /// meeting records where.
    pub fn alike_through(
        &self,
        a: &Node,
        b: &Node,
        unfolds: Option<&Unfolds>,
    ) -> Option<Meeting> {
        let none = IndexMap::new();
        let reading = match unfolds {
            Some(u) => Reading::with(self.ctx, u),
            None => Reading::plain(self.ctx),
        };
        alike_how(a, b, reading, &none, &none)
    }

    /// Whether `aim` is `start` with one side of `left = right` put for the
    /// other (`matching::substituted_in`), each read in the standard order
    /// as `alike` reads it.
    pub fn substituted(
        &self,
        start: &Node,
        aim: &Node,
        left: &Node,
        right: &Node,
    ) -> bool {
        substituted_in(start, aim, left, right, self.ctx)
    }

    /// What a defined name stands for in a citation naming `refs`: each
    /// define the citation names, the theorem's own or one from outside it,
    /// which is named by its label in this file or the label its import
    /// gives. A defined name and the term it names are one formula in a step
    /// that cites the define (`SYNTAX.md`), and the elaborator reads a
    /// citation the same way.
    pub fn citing(&self, refs: &[String]) -> Arc<Definitions> {
        self.cited.get_or_make(refs, || {
            let read = self.outside.citing(self.thm, self.env, &self.sorts, refs);
            Arc::new(self.systems_read_in(read))
        })
    }

    /// Each term of `definitions` with the names for number systems in it
    /// written as the systems, as `parse` reads a sentence: what a define
    /// names is read as the page it is put into is.
    fn systems_read_in(&self, definitions: Definitions) -> Definitions {
        if self.systems().is_empty() {
            return definitions;
        }
        definitions
            .into_iter()
            .map(|(name, d)| match d {
                Defined::Term(t) => (
                    name,
                    Defined::Term(expand(&t, self.systems(), &self.ctx.binders)),
                ),
                Defined::Rule(r) => (name, Defined::Rule(r)),
            })
            .collect()
    }

    /// What a defined name stands for in `step`'s citation (`citing`). A
    /// step citing a theorem of its own file speaks of the defines above it
    /// by name as that theorem's statement does, and reads them without
    /// citing them (`sorts::stated_over`).
    pub fn citing_step(&self, step: &Step) -> Arc<Definitions> {
        let item = step.just.cited_item().map(|c| step.just.item(&c));
        self.citing_item(&step.just.refs, item.as_deref())
    }

    /// `citing` for a citation naming `refs` and citing `item`, by its full
    /// name, where it cites one: a theorem of this file brings the defines
    /// it is stated over with it (`citing_step`).
    pub fn citing_item(&self, refs: &[String], item: Option<&str>) -> Arc<Definitions> {
        self.citing(&citing_labels(self.thm, self.env.scopes, refs, item))
    }

    /// `alike`, reading out where the two trees differ the defines a
    /// citation's parts carry (`Parts::unfolds`, `alike_through`).
    pub fn alike_in(&self, a: &Node, b: &Node, parts: &Parts) -> bool {
        self.alike_through(a, b, parts.unfolds.as_deref()).is_some()
    }

    /// The defines a citation naming `refs` lets a comparison read out
    /// where two trees differ (`citing`, `alike_through`).
    pub fn unfolds_citing(&self, refs: &[String]) -> Unfolds {
        Unfolds {
            defines: (*self.citing(refs)).clone(),
        }
    }

    /// The defines `step`'s citation lets a comparison read out where two
    /// trees differ (`citing_step`, `alike_through`).
    pub fn unfolds_step(&self, step: &Step) -> Unfolds {
        Unfolds {
            defines: (*self.citing_step(step)).clone(),
        }
    }

    /// A sentence as a calculating method reads it: each define of
    /// `defined` (`citing`) written out at every application, for its
    /// value, in the standard order (`matching::standard`); None where it
    /// does not read. `algebra` reads `d·|u|` of `let d = |C| + 1` as
    /// `(|C| + 1)·|u|`.
    pub fn read_valued(
        &self,
        sentence: &Sentence,
        defined: &Definitions,
    ) -> Option<Node> {
        self.read_as_written(sentence)
            .map(|n| self.valued(&n, defined))
    }

    /// The membership a step said of every member in one line gives its
    /// member, k ∈ X of "for all k ∈ X, P", read as written
    /// (`citing::claimed_member`); "for all X ⊆ A" gives X ⊆ A. A reason
    /// read as a step speaks of the member of the step it stands under
    /// (`Step::member_claim`). None for a claim of another form or of more
    /// than one sentence.
    pub fn step_member(&self, step: &Step) -> Option<Node> {
        let [sentence] = step.member_claim().sentences().into_inner().ok()?;
        let whole = self.read_as_written(&sentence)?;
        citing::claimed_member(&whole, self.env.g).map(|at| at.member)
    }

    /// The letter of `step_member`, x of a claim "for all x ∈ X, …" that no
    /// block proves. What a line in scope says of an x it introduces is not
    /// said of this one (`InScope::says`).
    pub fn member_letter(&self, step: &Step) -> Option<Symbol> {
        if !step.openers.is_empty() {
            return None;
        }
        let member = self.step_member(step)?;
        let letter = member.children().first()?;
        letter.is_name().then(|| letter.text())
    }

    /// Whether `step` is read at the member its claim's "for all" gives
    /// (`citing::at_a_member`).
    pub fn said_of_member(&self, step: &Step, library: &Library) -> bool {
        let sentences = step.claim.sentences();
        let claims: Option<Vec<Node>> =
            sentences.iter().map(|s| self.read_as_written(s)).collect();
        claims.is_some_and(|claims| at_a_member(step, &claims, library).is_some())
    }

    /// Whether `letter` is free in `node`.
    pub fn speaks_of(&self, node: &Node, letter: Symbol) -> bool {
        free_names(node, &self.ctx.binders).contains(letter.as_str())
    }

    /// Whether the line `step` cites as `key` speaks of `letter`: a sentence
    /// it writes, or what a define names.
    pub fn line_speaks_of(&self, key: &str, letter: Symbol, step: &Step) -> bool {
        let written = self.scope(step).get(key).is_some_and(|stated| {
            let said = self.said_parts(stated);
            said.iter().flatten().any(|n| self.speaks_of(n, letter))
        });
        let defined = self.citing(slice::from_ref(&key.to_string()));
        let binders = &self.ctx.binders;
        written
            || defined
                .values()
                .any(|d| d.free_names(binders).contains(letter.as_str()))
    }

    /// What a citation's values `v := t` say each letter stands for, all
    /// read together, each as its place in the cited item wants it
    /// (`letters`, its sorts), as written, in the standard order; nothing
    /// where one is not a formula that reads, which the elaborator reports.
    pub fn seed(&self, values: &Values, letters: Option<&Sorts>) -> Binding {
        let Ok(read) = values.read_wanted(self.env.g, &self.sorts, letters) else {
            return Binding::new();
        };
        // A value read as its place wants it, `U := (a, b)` the open
        // interval, is kept for the build in place of its plain reading, the
        // pair, as this is how the line means it.
        for (written, v) in values.written().zip(&read) {
            let Ok(sentence) = written.formula() else {
                continue;
            };
            let key = PartKey::of(&sentence);
            let mut page = self.page.borrow_mut();
            if let Some(kept) = page.get_mut(&key) {
                if kept.notation() != v.value.notation() {
                    *kept = v.value.clone();
                }
            }
        }
        read.into_iter()
            .map(|v| (Symbol::of(&v.name), v.value.clone()))
            .collect()
    }

    /// How many sentences the line writes, those that do not read among
    /// them: what `SaidFrom::Sentence` counts.
    pub fn sentence_count(&self, stated: &Stated) -> usize {
        self.said_parts(stated).len()
    }

    /// Everything a cited line says (`SYNTAX.md`, What a cited line says):
    /// each sentence, and where it has several their conjunction; the parts
    /// of a sentence joined by "and"; every equation of a chain; a "for all"
    /// read at the letter of a block around the step; and what a membership
    /// implies, a range's bounds and a function's wider types among it.
    /// Each is given as written, and so in the standard order, with where in
    /// the line it comes from. A sentence that does not read is left out, as
    /// `check_formulas` reports it.
    ///
    /// What a line says is worked out once for the theorem and kept: the
    /// checks ask it of the same lines many times over.
    pub fn says(&self, stated: &Stated) -> Arc<[Said]> {
        self.said
            .get_or_make(&LineKey::of(stated), || self.worked_out(stated).into())
    }

    /// `says`, worked out.
    fn worked_out(&self, stated: &Stated) -> Vec<Said> {
        let sentences: Vec<Option<Node>> = self.said_parts(stated);
        let mut written: Vec<Saying> = Vec::new();
        let read: Vec<&Node> = sentences.iter().flatten().collect();
        let used = line_names(read.iter().copied());
        for (i, sentence) in sentences.iter().enumerate() {
            let Some(sentence) = sentence else {
                continue;
            };
            self.say_of(sentence, i, SaidFrom::Sentence(i), &used, &mut written);
            for at in self.at_block_letters(stated, slice::from_ref(sentence)) {
                let from = SaidFrom::AtLetter {
                    sentence: i,
                    part: None,
                };
                self.say_of(&at, i, from, &used, &mut written);
            }
            // A "for all" that is one "and" part of the sentence is read at
            // the block's letter as one written as its own sentence is:
            // `q is a polynomial and (for all x ∈ ℂ, …)` says the "for all"
            // at the block's x.
            let parts = conjuncts_in(sentence, self.ctx, self.env.g);
            if parts.len() > 1 {
                for (j, part) in parts.iter().enumerate() {
                    for at in self.at_block_letters(stated, slice::from_ref(part)) {
                        let from = SaidFrom::PartAtLetter {
                            sentence: i,
                            part: j,
                        };
                        self.say_of(&at, i, from, &used, &mut written);
                    }
                }
            }
            // A subset's members said as a "for all" are read at a block's
            // letter as a written one is.
            let members: Vec<Node> = written
                .iter()
                .filter(|s| s.from == SaidFrom::Members(i))
                .map(|s| s.node.clone())
                .collect();
            for at in self.at_block_letters(stated, &members) {
                written.push(Saying::of(at, SaidFrom::Members(i)));
            }
        }
        if sentences.len() > 1 && read.len() == sentences.len() {
            let all: Vec<Node> = read.into_iter().cloned().collect();
            if let Some(whole) = conjoined(self.env.g, all) {
                written.push(Saying::of(whole, SaidFrom::Whole));
            }
        }
        // A saying another stands for already is left out: the two compared
        // in their standard forms, so that the two forms of one fact
        // (`rules::OTHER_FORMS`) are one saying, kept as first written.
        let none = IndexMap::new();
        let plain = Reading::plain(self.ctx);
        let mut out: Vec<Said> = Vec::new();
        for saying in written {
            if out.iter().any(|s| {
                alike_how(&s.written, &saying.node, plain, &none, &none).is_some()
            }) {
                continue;
            }
            out.push(Said {
                written: saying.node,
                from: saying.from,
                implied: saying.implied,
            });
        }
        out
    }

    /// What one sentence of a line, or its reading at a block's letter,
    /// says: itself as `from`, its "and" parts and a chain's equations, and
    /// what each of those implies, with the rule (`implied_by`). `used` is
    /// every name the line uses, which a subset's members are said apart
    /// from (`subset_members`).
    fn say_of(
        &self,
        sentence: &Node,
        i: usize,
        from: SaidFrom,
        used: &BTreeSet<String>,
        out: &mut Vec<Saying>,
    ) {
        let mut here: Vec<Saying> = vec![Saying::of(sentence.clone(), from)];
        let parts = conjuncts_in(sentence, self.ctx, self.env.g);
        if parts.len() > 1 {
            for (j, part) in parts.into_iter().enumerate() {
                let tag = match from {
                    SaidFrom::AtLetter { .. } | SaidFrom::PartAtLetter { .. } => {
                        SaidFrom::AtLetter {
                            sentence: i,
                            part: Some(j),
                        }
                    }
                    _ => SaidFrom::Part {
                        sentence: i,
                        part: j,
                    },
                };
                here.push(Saying::of(part, tag));
            }
        }
        let pairs: Vec<ChainPair> = here
            .iter()
            .filter_map(|s| chain_pairs_placed(self.env.g, &s.node))
            .flatten()
            .collect();
        here.extend(pairs.into_iter().map(|p| {
            Saying::of(
                p.equation,
                SaidFrom::Pair {
                    sentence: i,
                    from: p.from,
                    to: p.to,
                },
            )
        }));
        let members: Vec<Node> = here
            .iter()
            .filter_map(|s| {
                subset_members(&s.node, used, self.env, &self.sorts, self.ctx)
            })
            .collect();
        here.extend(
            members
                .into_iter()
                .map(|m| Saying::of(m, SaidFrom::Members(i))),
        );
        let implied: Vec<Saying> = here
            .iter()
            .flat_map(|s| {
                implied_by(&s.node, self.env, &self.sorts).into_iter().map(
                    |(node, rule)| Saying {
                        node,
                        from: SaidFrom::Implied(i),
                        implied: Some(Implied {
                            source: s.from,
                            rule,
                        }),
                    },
                )
            })
            .collect();
        here.extend(implied);
        out.extend(here);
    }

    /// Whether every sentence of a line reads; one that does not is
    /// `check_formulas`'s to report, and a check of what the line says is
    /// then not judged.
    pub fn reads(&self, stated: &Stated) -> bool {
        self.said_parts(stated).iter().all(Option::is_some)
    }

    /// What a line writes, for `join` (`SYNTAX.md`, What a cited line says),
    /// as the page has it: each sentence and their conjunction, and the
    /// parts of a sentence joined by "and", a chain's equations between
    /// neighbouring terms among them; and a "for all" of it read at a
    /// block's letter, which is the line as the block reads it. Neither what
    /// it implies nor a chain's other equations.
    pub fn writes(&self, stated: &Stated) -> Vec<Node> {
        self.says(stated)
            .iter()
            .filter(|s| {
                !matches!(
                    s.from,
                    SaidFrom::Pair { .. } | SaidFrom::Implied(_) | SaidFrom::Members(_)
                )
            })
            .map(|s| s.written.clone())
            .collect()
    }

    /// The line's sentences as the page writes them, for a check of how the
    /// page is written: the letters a sentence binds, the applications it
    /// writes. A sentence that does not read is left out.
    pub fn sentences(&self, stated: &Stated) -> Vec<Node> {
        self.said_parts(stated).into_iter().flatten().collect()
    }

    /// What a cited line says (`says`) for a route that reads what a
    /// membership implies itself: an item's facts are finished with it
    /// (`citing::finished`), and a method takes it as an automatic fact
    /// (`METHODS.md`), so a fact the line only implies is left out here and
    /// is not counted as a line the step adds. Each as written, in the
    /// standard order (`Said::standard`).
    pub fn supplied(&self, stated: &Stated) -> Vec<Node> {
        self.says(stated)
            .iter()
            .filter(|s| !matches!(s.from, SaidFrom::Implied(_)))
            .map(|s| s.written.clone())
            .collect()
    }

    /// What a cited line says (`supplied`) as a calculating method reads
    /// it: each define of `defined` written out at every application, for
    /// its value (`valued`).
    pub fn supplied_valued(&self, stated: &Stated, defined: &Definitions) -> Vec<Node> {
        self.says(stated)
            .iter()
            .filter(|s| !matches!(s.from, SaidFrom::Implied(_)))
            .map(|s| self.valued(&s.written, defined))
            .collect()
    }

    /// What the "for all" sentences `said` of a line say at the letter of a
    /// block around the citing step (`SYNTAX.md`): "for all a ∈ X, P(a)" in a
    /// block that opened with `let x ∈ X` supplies P(x). The lets are read
    /// as written; where two give letters of X the citation says neither.
    fn at_block_letters(&self, stated: &Stated, said: &[Node]) -> Vec<Node> {
        let members = self.block_members(stated);
        let mut out = Vec::new();
        for sentence in said {
            let Some(k) = self.block_letter(&members, sentence) else {
                continue;
            };
            let letter = members[k].member.children()[0].clone();
            let [bound, _, body] = sentence.children() else {
                continue;
            };
            let mut put = Binding::new();
            put.insert(bound.text(), letter);
            out.push(substitute_apart(body, &put, self.ctx));
        }
        out
    }

    /// The memberships the `let` lines a line is cited under say, `x ∈ X`
    /// (`Stated::InBlocks`), each with where it stands; none for a line
    /// cited otherwise.
    fn block_members(&self, stated: &Stated) -> Vec<LetMember> {
        let Stated::InBlocks { lets, .. } = stated else {
            return Vec::new();
        };
        lets.iter()
            .flat_map(|l| {
                let introduced = Stated::Introduced(l.introduction.clone());
                self.said_parts(&introduced)
                    .into_iter()
                    .enumerate()
                    .filter_map(|(k, m)| m.map(|m| (k, m)))
                    .map(|(k, m)| LetMember {
                        at: super::record::FirstAt {
                            line: l.label.clone(),
                            sentence: Some(k),
                            part: None,
                            written: m.clone(),
                            at_letter: false,
                            implied: None,
                            implying: None,
                            pair: None,
                        },
                        member: m,
                        header: l.header,
                    })
                    .collect::<Vec<_>>()
            })
            .filter(|m| {
                m.member.notation() == MEMBERSHIP && m.member.children().len() == 2
            })
            .collect()
    }

    /// The letter a sentence "for all a ∈ X, P" is read at, by the place in
    /// `members` of the one membership that puts a letter in X, a block's
    /// before the header's: a block's letter is the nearer, as an inner
    /// letter hides an outer. None for any other sentence, or where none or
    /// several of the nearest do.
    fn block_letter(&self, members: &[LetMember], sentence: &Node) -> Option<usize> {
        let [_, domain, _] = sentence.children() else {
            return None;
        };
        if sentence.notation() != FOR_ALL {
            return None;
        }
        let found: Vec<(usize, bool)> = members
            .iter()
            .enumerate()
            .filter(|(_, m)| self.alike(&m.member.children()[1], domain))
            .map(|(k, m)| (k, m.header))
            .collect();
        let in_block = found.iter().any(|(_, header)| !header);
        let nearest: Vec<usize> = found
            .iter()
            .filter(|(_, header)| !(in_block && *header))
            .map(|(k, _)| *k)
            .collect();
        match nearest.as_slice() {
            [k] => Some(*k),
            _ => None,
        }
    }

    /// Whether the line in scope under `key` is one `step` may reach: a step
    /// only where it is in reach (`structure::out_of_reach`), not one in
    /// another case of the same "cases"; a line that is no step, a `let`,
    /// always.
    pub fn in_reach(&self, key: &str, step: &Step) -> bool {
        let thm = self.thm;
        match thm
            .steps
            .iter()
            .find(|s| s.number.number().is_some_and(|n| n.to_string() == key))
        {
            Some(s) => {
                super::structure::out_of_reach(thm, self.shape(), &s.number, step)
                    .is_none()
            }
            None => true,
        }
    }

    /// The groups the lines `step` may reach introduce: a `let` line, or an
    /// obtain, which says `F is a group with operation · and identity i` of
    /// the group it names.
    pub fn groups_in_reach(&self, step: &Step) -> Vec<GroupLine> {
        let mut out: Vec<GroupLine> = Vec::new();
        for (label, stated) in self.scope(step).iter() {
            if !self.in_reach(label, step) {
                continue;
            }
            let found = match stated {
                Stated::Introduced(i) => GroupLine::of(i).into_iter().collect(),
                _ => self.groups_said(stated),
            };
            for line in found {
                if !out.iter().any(|l| l.group == line.group) {
                    out.push(line);
                }
            }
        }
        out
    }

    /// The groups a line's sentences name, each with its identity.
    fn groups_said(&self, stated: &Stated) -> Vec<GroupLine> {
        self.said_parts(stated)
            .into_iter()
            .flatten()
            .filter_map(|said| match (said.notation(), said.children()) {
                (IS_A_GROUP, [group, identity]) => Some(GroupLine {
                    group: group.text().to_string(),
                    identity: identity.text().to_string(),
                }),
                _ => None,
            })
            .collect()
    }

    /// What the lines in scope above a step say, sentence by sentence, as
    /// read: those it may cite (`scope`) that stand above it, a step only
    /// where it is in reach (`in_reach`), and not the lines of the blocks
    /// the step owns, which it cites as their ends.
    pub fn scope_lines(&self, step: &Step) -> Vec<Node> {
        self.scope_above(step)
            .iter()
            .flat_map(|(_, stated)| self.said_parts(stated))
            .flatten()
            .collect()
    }

    /// The lines `scope_lines` reads, each by the reference that names it.
    pub fn scope_above(&self, step: &Step) -> Vec<(String, Stated)> {
        self.scope(step)
            .iter()
            .filter(|(key, _)| self.in_reach(key, step))
            .filter(|(_, stated)| stated.line().is_none_or(|l| l < step.line))
            .map(|(key, stated)| (key.clone(), stated.clone()))
            .collect()
    }

    /// The sentences `scope_lines` reads, each with the line it is on and
    /// its place there.
    pub fn scope_sentences(&self, step: &Step) -> Vec<ScopeSentence> {
        let mut out = Vec::new();
        for (key, stated) in self.scope(step).iter() {
            if !self.in_reach(key, step)
                || stated.line().is_some_and(|l| l >= step.line)
            {
                continue;
            }
            for (k, node) in self.said_parts(stated).into_iter().enumerate() {
                if let Some(node) = node {
                    out.push(ScopeSentence {
                        line: key.clone(),
                        sentence: k,
                        node,
                    });
                }
            }
        }
        out
    }

    /// Each "for all" a cited line says that is read at a block's letter
    /// (`at_block_letters`), a sentence of it or one "and" part of one, with
    /// that letter (`CheckedTheorem::read_at`).
    pub fn letters_read_at(
        &self,
        line: &str,
        stated: &Stated,
    ) -> Vec<super::record::ReadAt> {
        let placed = self.block_members(stated);
        if placed.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::new();
        let read: Vec<Node> = self.said_parts(stated).into_iter().flatten().collect();
        let used = line_names(&read);
        for sentence in read {
            let mut sentences = vec![sentence.clone()];
            let parts = conjuncts_in(&sentence, self.ctx, self.env.g);
            if parts.len() > 1 {
                sentences.extend(parts);
            }
            // A part of a set said as `X ⊆ A` says "for all x ∈ X, x ∈ A",
            // which a block letting a member of X reads (`subset_members`).
            let members: Vec<Node> = sentences
                .iter()
                .filter_map(|s| {
                    subset_members(s, &used, self.env, &self.sorts, self.ctx)
                })
                .collect();
            sentences.extend(members);
            for said in sentences {
                let Some(k) = self.block_letter(&placed, &said) else {
                    continue;
                };
                out.push(super::record::ReadAt {
                    line: line.to_string(),
                    said,
                    letter: placed[k].member.children()[0].clone(),
                    opened_by: placed[k].at.clone(),
                });
            }
        }
        out
    }

    /// A tree as page text.
    pub fn print(&self, node: &Node) -> String {
        self.env.g.print(node)
    }

    /// Everything the lines `refs` name at `step` say (`says`), as written
    /// in the standard order; a comparison reads the step's cited defines
    /// out where it differs (`unfolds_step`).
    pub fn lines_say(&self, step: &Step, refs: &[&str]) -> Vec<Node> {
        let scope = self.scope(step);
        refs.iter()
            .filter_map(|r| scope.get(*r))
            .flat_map(|written| self.says(written).to_vec())
            .map(|s| s.written)
            .collect()
    }

    /// Every line a step's citation may name, by the reference that names
    /// it.
    pub fn scope(&self, step: &Step) -> Arc<Statements> {
        let member = self.member_letter(step);
        let key = (step.number.clone(), step.line, member);
        self.scopes.get_or_make(&key, || {
            Arc::new(statements_in_scope(
                self.thm,
                self.shape(),
                step,
                self.env,
                member,
            ))
        })
    }

    /// What is in scope where `step` stands: the lines introducing it, and
    /// what is read off them as it is first asked for. Which lines a step
    /// names does not change what is in scope at its place.
    pub fn in_scope(&self, step: &Step) -> Arc<InScope> {
        let member = self.member_letter(step);
        let key = (step.number.clone(), step.line, member);
        self.in_scope.get_or_make(&key, || {
            Arc::new(InScope {
                introducing: introducing(self, step),
                member,
                introduced: OnceCell::new(),
                places: OnceCell::new(),
                points: OnceCell::new(),
                typed: OnceCell::new(),
            })
        })
    }

    /// What a step's justification supplies and claims, as the page writes
    /// it, with the defines it cites carried to the matcher
    /// (`Parts::unfolds`): a match reads one out where the item asks for
    /// what it names.
    pub fn parts(&self, step: &Step, library: &Library) -> Arc<Parts> {
        // A requires line read as a step has its step's number and its own
        // claim and reason, so those are part of what the parts depend on.
        let key = (
            step.number.clone(),
            step.claim_text(),
            step.just.text.clone(),
            step.just.refs.clone(),
            step.requires
                .iter()
                .map(|r| r.fact.text().to_string())
                .collect(),
        );
        self.parts
            .get_or_make(&key, || Arc::new(citation_parts(step, library, self)))
    }
}

/// Every line a step's citation may name, by the reference that names it.
///
/// A block's label holds inside that block only, so two sibling blocks may
/// each fix a k under the same label, and what the label says is what the
/// block around the citing step says.
pub fn statements_in_scope(
    thm: &Theorem,
    shape: &CheckedTheorem,
    step: &Step,
    env: Env,
    member: Option<Symbol>,
) -> Statements {
    // A `let` line says what its introduction asserts, and an `assume` or
    // `suppose` line its formula.
    let said = |kind, body: Written| match kind {
        Intro::Let => Stated::Introduced(Introduction::read(body)),
        _ => Stated::Written(body),
    };
    // An induction hypothesis says what its induction's claim says at the
    // letter.
    let opened = |owner: &Step, o: &Opener| match o.is_hypothesis {
        true => Stated::Hypothesis(owner.claim.clone()),
        false => said(o.kind, o.body(&thm.path)),
    };
    // A number written twice is `check_numbering`'s to report; a citation
    // of it reads the one written nearest above the citing step.
    let visible = labels_in_scope(thm, shape, step, env.scopes);
    // A line "for all a ∈ X, P(a)" is read at the letters of the lets, not
    // at the x of a claim "for all x ∈ S, …" that a `let` has another x by.
    let of_member = |l: &BlockLet| {
        member.is_some_and(|m| l.introduction.names().iter().any(|n| m == *n))
    };
    let mut lets = block_lets(thm, &visible);
    lets.retain(|(_, l)| !of_member(l));
    let mut header = header_lets(thm);
    header.retain(|l| !of_member(l));
    let mut out: Statements = Statements::new();
    // A step is cited by its number, or the theorem's own step by the label
    // of the goal a `suffices` line names (`Step::reference`).
    for s in &thm.steps {
        let key = s.reference();
        if s.line <= step.line || !out.contains_key(&key) {
            out.insert(key, in_blocks(s.claim.clone(), s.line, &lets, &header));
        }
    }
    for h in &thm.hypotheses {
        if let Some(label) = &h.label {
            let stated = match h.kind {
                Intro::Let => said(h.kind, h.body(&thm.path)),
                _ => in_blocks(h.body(&thm.path), h.line, &lets, &header),
            };
            out.insert(label.clone(), stated);
        }
    }
    for other in &thm.steps {
        for o in &other.openers {
            if visible.get(&o.label) == Some(&Declared::Block(o.line)) {
                out.insert(o.label.clone(), opened(other, o));
            }
        }
    }
    // A let saying what kind of number its name is says so to a line citing
    // it, besides what it names; a kind no record names is reported where
    // the lets are checked (`check_kinds`).
    for k in kinded_above(thm, shape, step, env) {
        out.insert(
            k.label.clone(),
            Stated::Kind {
                name: Written::new(&k.name, &thm.path, k.shown.line),
                set: Written::new(&k.set, &thm.path, k.shown.line),
            },
        );
    }
    out
}

/// The `let x ∈ X` lines opening the blocks around a step, by the line each
/// stands on.
fn block_lets(
    thm: &Theorem,
    visible: &IndexMap<String, Declared>,
) -> Vec<(usize, BlockLet)> {
    thm.steps
        .iter()
        .flat_map(|s| &s.openers)
        .filter(|o| o.kind == Intro::Let)
        .filter(|o| visible.get(&o.label) == Some(&Declared::Block(o.line)))
        .map(|o| {
            let introduction = Introduction::read(o.body(&thm.path));
            (
                o.line,
                BlockLet {
                    label: o.label.clone(),
                    introduction,
                    header: false,
                },
            )
        })
        .filter(|(_, l)| matches!(l.introduction.form, Form::Member))
        .collect()
}

/// What a line written on `line` says to a citation: its text, read at the
/// letters of the header's lets (`header`), which hold on every line, and
/// of the lets below it that open blocks around the citing step
/// (`Stated::InBlocks`).
fn in_blocks(
    written: Written,
    line: usize,
    lets: &[(usize, BlockLet)],
    header: &[BlockLet],
) -> Stated {
    let mut at: Vec<BlockLet> = header.to_vec();
    at.extend(
        lets.iter()
            .filter(|(at, _)| *at > line)
            .map(|(_, l)| l.clone()),
    );
    if at.is_empty() {
        return Stated::Written(written);
    }
    Stated::InBlocks {
        line: written,
        lets: Arc::new(at),
    }
}

/// The header's `let x ∈ X` lines, each with its label.
fn header_lets(thm: &Theorem) -> Vec<BlockLet> {
    thm.hypotheses
        .iter()
        .filter(|h| h.kind == Intro::Let)
        .filter_map(|h| {
            let label = h.label.clone()?;
            let introduction = Introduction::read(h.body(&thm.path));
            matches!(introduction.form, Form::Member).then_some(BlockLet {
                label,
                introduction,
                header: true,
            })
        })
        .collect()
}

/// The lets above `step` that say what kind of number their names are, each
/// read; one whose kind no record names is left out.
pub fn kinded_above(
    thm: &Theorem,
    shape: &CheckedTheorem,
    step: &Step,
    env: Env,
) -> Vec<Kinded> {
    thm.defines
        .iter()
        .enumerate()
        .filter(|(i, _)| shape.define_in_scope(thm, *i, step))
        .filter_map(|(_, d)| d.kinded(&thm.path, &env.g.members).ok().flatten())
        .collect()
}

/// A citation's seed with each name a graph given in full in the cited
/// theorem gives standing for what the citing proof calls by that name
/// (`Library::listed_names`), read in the citing proof's scope. A name the
/// citing proof does not read, or one the citation already names, is left
/// as it is.
pub fn listed_seed(
    seed: &mut Binding,
    item: &str,
    line: usize,
    known: &Known,
    library: &Library,
) {
    for name in library.listed_names(item) {
        if seed.contains_key(name.as_str()) {
            continue;
        }
        let said = Written::new(&name, &known.thm.path, line);
        let Ok(sentence) = said.formula() else {
            continue;
        };
        if let Some(got) = known.read_as_written(&sentence) {
            seed.insert(Symbol::of(&name), got);
        }
    }
}

/// The seeds a citation may be read with (`group_seeds`).
struct GroupSeeds {
    /// One for each way to put the page's groups for those of the item the
    /// citation leaves open, the citation read with the first it holds with.
    ways: Vec<Binding>,
    /// The one it is read with where it holds with none of those: each
    /// identity nothing decides is left as the item writes it.
    as_written: Binding,
}

impl GroupSeeds {
    /// The one seed of a citation that leaves no group open.
    fn one(seed: Binding) -> Self {
        GroupSeeds {
            ways: Vec::new(),
            as_written: seed,
        }
    }
}

/// The seeds a citation may be read with, `seed` with the identity of each
/// group the cited item lets standing for the identity of the page's group
/// put for it: the one the citation names, `G := K`; or the only one in
/// reach; or, of several, where the item lets one group, the one whose
/// elements the claim and the values given are. The identity is no letter a
/// match chooses: `x·y = e` would be met by any line, or by none, with e put
/// for x·y.
///
/// An item that lets several groups may claim something of one alone, and
/// the claim then says nothing of which group stands for another. The seeds
/// are then one for each way to put the groups in reach for those the
/// citation does not name, the letter the item and the page share first
/// (`GroupSeeds::ways`).
fn group_seeds(
    seed: Binding,
    item: &str,
    claims: &[Node],
    step: &Step,
    known: &Known,
    library: &Library,
) -> GroupSeeds {
    let asked = library.group_lines(item);
    if asked.is_empty() {
        return GroupSeeds::one(seed);
    }
    let lets = known.groups_in_reach(step);
    let written: IndexSet<Symbol> = claims
        .iter()
        .chain(seed.values())
        .flat_map(|n| n.walk())
        .filter_map(|n| match n.sort().full()? {
            Whole::GroupElement(Some(group)) | Whole::RingElement(Some(group)) => {
                Some(*group)
            }
            _ => None,
        })
        .collect();
    let mut decided = seed;
    let mut open: Vec<&GroupLine> = Vec::new();
    for line in &asked {
        let here = match decided.get(line.group.as_str()) {
            Some(group) => lets
                .iter()
                .find(|l| group.is_name() && group.text() == l.group.as_str()),
            None if lets.len() < 2 => lets.first(),
            None if asked.len() > 1 => {
                open.push(line);
                continue;
            }
            None => lets
                .iter()
                .find(|l| written.len() == 1 && written.contains(l.group.as_str())),
        };
        stand_for_identity(&mut decided, line, here.unwrap_or(line));
    }
    if open.is_empty() {
        return GroupSeeds::one(decided);
    }
    let mut ways = vec![decided.clone()];
    for &line in &open {
        let (alike, others): (Vec<&GroupLine>, Vec<&GroupLine>) =
            lets.iter().partition(|l| l.group == line.group);
        let mut next = Vec::new();
        for way in &ways {
            for &group in alike.iter().chain(&others) {
                let mut put = way.clone();
                put.insert(Symbol::of(&line.group), named_group(&group.group));
                stand_for_identity(&mut put, line, group);
                next.push(put);
            }
        }
        ways = next;
    }
    for line in open {
        stand_for_identity(&mut decided, line, line);
    }
    GroupSeeds {
        ways,
        as_written: decided,
    }
}

/// The identity of the group the item's `line` lets as that of `group`,
/// where the citation gives it no value.
fn stand_for_identity(seed: &mut Binding, line: &GroupLine, group: &GroupLine) {
    let element = Arc::new(Whole::GroupElement(Some(Symbol::of(&group.group))));
    let sort = Sort::of_whole(element).unwrap_or_default();
    seed.entry(Symbol::of(&line.identity))
        .or_insert_with(|| Node::name(sort, &group.identity));
}

/// The name of a group's set of elements, as a citation's `G := K` reads K.
fn named_group(group: &str) -> Node {
    let element = Arc::new(Whole::GroupElement(Some(Symbol::of(group))));
    let sort = Sort::of_whole(Arc::new(Whole::Set(element))).unwrap_or_default();
    Node::name(sort, group)
}

/// What a citation supplies, what it claims, and what it says its variables
/// stand for, as the page writes them, with the defines the step cites
/// carried beside them (`Parts::unfolds`). Of the ways to put the page's
/// groups for the item's (`group_seeds`), the first the citation holds with.
fn citation_parts(step: &Step, library: &Library, known: &Known) -> Parts {
    let scope = known.scope(step);
    let read = |s: &Sentence| known.read_as_written(s);
    let mut facts: Vec<Node> = Vec::new();
    for r in &step.just.refs {
        if let Some(written) = scope.get(r) {
            facts.extend(known.supplied(written));
        }
    }
    for r in &step.requires {
        facts.extend(r.fact.sentences().iter().filter_map(read));
    }
    let claims: Vec<Node> = step.claim.sentences().iter().filter_map(read).collect();
    let item = step.just.cited_item().map(|item| step.just.item(&item));
    let letters = item.as_ref().and_then(|item| library.item_sorts(item));
    let mut seed = known.seed(&step.just.values, letters);
    let seeds = match &item {
        Some(item) => {
            listed_seed(&mut seed, item, step.just.line, known, library);
            group_seeds(seed, item, &claims, step, known, library)
        }
        None => GroupSeeds::one(seed),
    };
    let with = |seed| parts_with(seed, &facts, &claims, step, library, known);
    let groups = item.as_ref().and_then(|item| library.groups(item));
    let held = groups.and_then(|groups| {
        seeds
            .ways
            .into_iter()
            .map(with)
            .find(|parts| citations::searched_with(step, &groups, parts, library))
    });
    let parts = held.unwrap_or_else(|| with(seeds.as_written));
    for walked in &parts.said_once {
        known.used_bare(step, &walked.used);
    }
    parts
}

/// `citation_parts` with one seed.
fn parts_with(
    seed: Binding,
    facts: &[Node],
    claims: &[Node],
    step: &Step,
    library: &Library,
    known: &Known,
) -> Parts {
    let mut letters = introduced(known, step);
    let mut parts = match at_a_member(step, claims, library) {
        Some(citing::ReadAtMember { member, body }) => {
            // A step said of every member introduces the member as the same
            // step's block would by its `let`: j of "for all j ∈ {1, …, m}"
            // is in ℕ, the system the range is in (`SYNTAX.md`).
            if let Some((letter, system)) = citing::introduction(&member, &letters) {
                letters.insert(letter, system);
            }
            let mut facts = facts.to_vec();
            facts.push(member);
            finished(facts, vec![body], seed, library, &known.sorts)
        }
        None => finished(facts.to_vec(), claims.to_vec(), seed, library, &known.sorts),
    };
    parts.unfolds = Some(Arc::new(Unfolds {
        defines: (*known.citing_step(step)).clone(),
    }));
    // A size the item's matrices have is a letter of it the said-once walk
    // then reads at what it stands for.
    if let Some(item) = step.just.cited_item() {
        citing::shaped_seed(
            &mut parts,
            &step.just.item(&item),
            known.shapes(),
            library,
        );
    }
    let typed = typed_in_scope(known, step);
    let points = points_introduced(known, step);
    said_once(
        &mut parts,
        &letters,
        &points,
        &typed,
        known.shapes(),
        library,
        &known.sorts,
    );
    if let Some(item) = step.just.cited_item() {
        typed_seed(&mut parts, &step.just.item(&item), step, known, library);
    }
    parts
}

/// The number system each letter in scope at `step` was introduced in, by
/// the line introducing it: a `let` of the theorem or of a block around the
/// step, or an `obtain` above it in a block around it, whose claim states
/// each name's membership (`SYNTAX.md`). A later introduction of a letter
/// stands over an earlier one.
pub fn introduced(known: &Known, step: &Step) -> Introduced {
    let here = known.in_scope(step);
    here.introduced
        .get_or_init(|| {
            // A letter may be introduced by way of the member's, y of `let y
            // ∈ {1, …, x}`, so the member's is taken out last.
            let mut out = introduced_by(known, &here.introducing);
            out.retain(|letter, _| Some(Symbol::of(letter)) != here.member);
            out
        })
        .clone()
}

/// `introduced`, from the introducing lines in scope.
fn introduced_by(known: &Known, introducing: &[IntroducingLine]) -> Introduced {
    let mut out = Introduced::new();
    for line in introducing {
        for node in known.said_parts(&line.stated).into_iter().flatten() {
            if let Some((letter, system)) = introduction(&node, &out) {
                out.insert(letter, system);
            }
        }
    }
    out
}

/// Where each letter in scope at `step` is introduced in the number system
/// `introduced` gives it: the line, and the sentence of it, that last puts
/// the letter in a system, as a citation of the line is placed
/// (`citations::placed`). `let q ∈ ℤ` and a later `obtain` saying q ∈ ℕ₀
/// place q at the `obtain`.
pub fn introduced_places(known: &Known, step: &Step) -> IndexMap<String, FirstAt> {
    let here = known.in_scope(step);
    here.places
        .get_or_init(|| {
            let mut out = places_by(known, &here.introducing);
            out.retain(|letter, _| Some(Symbol::of(letter)) != here.member);
            out
        })
        .clone()
}

/// `introduced_places`, from the introducing lines in scope.
fn places_by(
    known: &Known,
    introducing: &[IntroducingLine],
) -> IndexMap<String, FirstAt> {
    let mut out = IndexMap::new();
    let mut letters = Introduced::new();
    for line in introducing {
        let says = known.says(&line.stated);
        let own = known.sentence_count(&line.stated);
        for node in known.said_parts(&line.stated).into_iter().flatten() {
            let Some((letter, system)) = introduction(&node, &letters) else {
                continue;
            };
            letters.insert(letter.clone(), system);
            match said_place(known, line, &node, &says, own) {
                Some(at) => {
                    out.insert(letter, at);
                }
                None => {
                    out.shift_remove(&letter);
                }
            }
        }
    }
    out
}

/// Where `line` says `node`, as a citation of the line is placed: the
/// line's reading of it, as a citation reads it. None where the line has no
/// label, and so no place to name, or does not write `node`.
fn said_place(
    known: &Known,
    line: &IntroducingLine,
    node: &Node,
    says: &[Said],
    own: usize,
) -> Option<FirstAt> {
    let label = line.label.as_deref()?;
    says.iter()
        .filter(|s| s.implied.is_none())
        .find(|s| known.alike(&s.written, node))
        .and_then(|s| citations::placed(label, s, says, own))
}

/// Where the introducing lines in scope at `step` give a function its type
/// or say a letter is a point: `g : {1, …, j} → ℕ` or `A ∈ 𝔼²` of an
/// `obtain`, by the line and its sentence. Each is a sort, which a step
/// rests on without naming the line.
pub fn typed_places(known: &Known, step: &Step) -> Vec<FirstAt> {
    introducing_places(known, step, |node| {
        let typed = TYPING.contains(&node.notation())
            && node.children().len() == 3
            && node.children()[0].is_name();
        typed || point_said(node).is_some()
    })
}

/// Where the introducing lines in scope at `step` put a letter in a set:
/// `let u ∈ A ∖ B`, or `N ∈ ℕ` of an `obtain`, by the line and its
/// sentence. A letter is in the set its introducing line names by that
/// line, said once (`READERS.md`).
pub fn membership_places(known: &Known, step: &Step) -> Vec<FirstAt> {
    introducing_places(known, step, |node| {
        node.notation() == MEMBERSHIP
            && node
                .children()
                .first()
                .is_some_and(|letter| letter.is_name())
    })
}

/// Where the introducing lines in scope at `step` put a letter in the parts
/// of a set, `let Y ⊆ S`, by the line and its sentence (`part_pair`).
pub fn part_places(known: &Known, step: &Step) -> Vec<FirstAt> {
    introducing_places(known, step, |node| {
        part_pair(node, known.ctx).is_some_and(|p| p.small.is_name())
    })
}

/// Where the introducing lines in scope at `step` say each sentence `keep`
/// holds of, by the line and its sentence.
fn introducing_places(
    known: &Known,
    step: &Step,
    keep: impl Fn(&Node) -> bool,
) -> Vec<FirstAt> {
    let here = known.in_scope(step);
    let mut out = Vec::new();
    for line in &here.introducing {
        let says = known.says(&line.stated);
        let own = known.sentence_count(&line.stated);
        for node in here.says(line, known) {
            if keep(&node) {
                out.extend(said_place(known, line, &node, &says, own));
            }
        }
    }
    out
}

/// The letter a sentence says is a point, A of `A ∈ 𝔼²`; None for any other
/// sentence.
fn point_said(node: &Node) -> Option<&Node> {
    match node.children() {
        [letter, set]
            if node.notation() == MEMBERSHIP
                && set.notation() == PLANE
                && letter.is_name() =>
        {
            Some(letter)
        }
        _ => None,
    }
}

/// The letters in scope at `step` that the page introduces as points, by
/// the line introducing each: `let A be a point`, or a line saying A ∈ 𝔼²,
/// as `let A ∈ 𝔼²` or an `obtain` does. Each is in the plane by that line,
/// said once (`citing::said_once`); a letter whose sort only its use gives
/// is not.
pub fn points_introduced(known: &Known, step: &Step) -> BTreeSet<String> {
    let here = known.in_scope(step);
    here.points
        .get_or_init(|| {
            let mut out = points_by(known, &here.introducing);
            out.retain(|letter| Some(Symbol::of(letter)) != here.member);
            out
        })
        .clone()
}

/// Every name a line's sentences use, bound letters among them: what a
/// subset the line says is said apart from as its members
/// (`subset_members`, "with any letter the line does not use").
fn line_names<'a>(sentences: impl IntoIterator<Item = &'a Node>) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for sentence in sentences {
        out.extend(sentence.names());
    }
    out
}

/// `points_introduced`, from the introducing lines in scope.
fn points_by(known: &Known, introducing: &[IntroducingLine]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for IntroducingLine { stated, .. } in introducing {
        if let Stated::Introduced(i) = stated {
            if let Form::Point(name) = &i.form {
                out.insert(name.clone());
            }
        }
        for node in known.said_parts(stated).into_iter().flatten() {
            if let Some(letter) = point_said(&node) {
                out.insert(letter.text().to_string());
            }
        }
    }
    out
}

/// The sums a step writes that the page says are numbers once, by their
/// terms at every index (`citing::sum_said_once`): those in its claim, its
/// requires lines and the lines it and they cite, as written
/// (`CheckedTheorem::said_sums`).
pub fn sums_said_once(known: &Known, step: &Step) -> Vec<Node> {
    let letters = introduced(known, step);
    let typed = typed_in_scope(known, step);
    let scope = known.scope(step);
    let mut written: Vec<Node> = Vec::new();
    for w in iter::once(&step.claim).chain(step.requires.iter().map(|r| &r.fact)) {
        written.extend(
            w.sentences()
                .iter()
                .filter_map(|s| known.read_as_written(s)),
        );
    }
    // The rows of an inequalities step write what it combines, the first a
    // line it cites written out.
    if let Some(Ok(rows)) = proof::rows(&step.just, &known.thm.path) {
        for row in &rows {
            written.extend(
                row.formula
                    .sentences()
                    .iter()
                    .filter_map(|s| known.read_as_written(s)),
            );
        }
    }
    let refs = step
        .just
        .refs
        .iter()
        .chain(step.requires.iter().flat_map(|r| r.refs()));
    for r in refs {
        if let Some(stated) = scope.get(r) {
            written.extend(known.writes(stated));
        }
    }
    // A sum under a binder of the line, Σ(k = 1 to m) for all m, speaks of
    // a letter the scope does not hold, and no step combines it as it is.
    let in_scope = |sum: &Node| {
        let bound: BTreeSet<String> = sum
            .walk()
            .iter()
            .filter(|n| n.notation() == SUM)
            .filter_map(|n| n.children().first().map(|i| i.text().to_string()))
            .collect();
        sum.names().iter().all(|n| {
            bound.contains(n)
                || letters.contains_key(n)
                || typed.iter().any(|t| t.children()[0].text() == *n)
        })
    };
    let mut out: Vec<Node> = Vec::new();
    for node in written.iter().flat_map(|n| n.walk()).filter(in_scope) {
        let said = citing::sum_said_once(
            &node,
            System::C,
            &letters,
            &typed,
            known.shapes(),
            known.targets,
            known.ctx,
        );
        if let Some(used) = said {
            known.used_bare(step, &used);
            out.push(node);
        }
    }
    out
}

/// What each of the theorem's `let` lines asserts where the page does not
/// read the line as a formula, `f : A → B be one-to-one`, by the
/// hypothesis's index; empty for any other line, and for one whose reading
/// fails, which the checker reports where it reads the line.
pub fn let_assertions(known: &Known) -> Vec<Vec<Node>> {
    let path = &known.thm.path;
    known
        .thm
        .hypotheses
        .iter()
        .map(|h| {
            let body = h.body(path);
            let on_page = body
                .sentences()
                .iter()
                .all(|s| known.read_as_written(s).is_some());
            if h.kind != Intro::Let || on_page {
                return Vec::new();
            }
            known
                .said_parts(&Stated::Introduced(Introduction::read(body)))
                .into_iter()
                .flatten()
                .collect()
        })
        .collect()
}

/// What each `let` opening a block asserts where the page does not read it
/// as a formula, `let X ⊆ A`, by the line it is on; such lines alone.
pub fn opener_assertions(known: &Known) -> IndexMap<usize, Vec<Node>> {
    let path = &known.thm.path;
    let mut out = IndexMap::new();
    for o in known.thm.steps.iter().flat_map(|s| &s.openers) {
        if o.kind != Intro::Let || o.is_claim || o.is_hypothesis {
            continue;
        }
        let body = o.body(path);
        let on_page = body
            .sentences()
            .iter()
            .all(|s| known.read_as_written(s).is_some());
        if on_page {
            continue;
        }
        let said: Vec<Node> = known
            .said_parts(&Stated::Introduced(Introduction::read(body)))
            .into_iter()
            .flatten()
            .collect();
        out.insert(o.line, said);
    }
    out
}

/// The function types the lines in scope at `step` say, `v : {0, …, n} →
/// V`, read off the same introducing lines as `introduced`.
pub fn typed_in_scope(known: &Known, step: &Step) -> Vec<Node> {
    let here = known.in_scope(step);
    here.typed
        .get_or_init(|| {
            let said = here.introducing.iter().flat_map(|l| here.says(l, known));
            function_types(said)
        })
        .clone()
}

/// A set a sentence puts inside another: X and ℤ of `X ⊆ ℤ` or `X ∈ 𝒫ℤ`.
pub struct SetPart {
    /// The set inside, X.
    pub small: Node,
    /// The set it is inside, ℤ.
    pub big: Node,
}

/// Every sentence the introducing lines in scope at `step` say: `let k ∈
/// ℕ₀` says k ∈ ℕ₀, and `obtain` its claim's sentences.
pub fn said_in_scope(known: &Known, step: &Step) -> Vec<Node> {
    let here = known.in_scope(step);
    here.introducing
        .iter()
        .flat_map(|line| here.says(line, known))
        .collect()
}

/// The sets the introducing lines in scope at `step` put inside others:
/// `let X ⊆ ℤ` says X ∈ 𝒫ℤ, kept as X inside ℤ.
pub fn parts_in_scope(known: &Known, step: &Step) -> Vec<SetPart> {
    let here = known.in_scope(step);
    here.introducing
        .iter()
        .flat_map(|line| here.says(line, known))
        .filter_map(|n| part_pair(&n, known.ctx))
        .collect()
}

/// The two sets a sentence says the first is inside the second of, read in
/// its standard form `X ∈ 𝒫Y`, which `X ⊆ Y` is too; None for any other
/// sentence.
pub(super) fn part_pair(said: &Node, ctx: &Context) -> Option<SetPart> {
    let said = standard(said, ctx);
    let (MEMBERSHIP, [small, power]) = (said.notation(), said.children()) else {
        return None;
    };
    let (POWERSET, [big]) = (power.notation(), power.children()) else {
        return None;
    };
    Some(SetPart {
        small: small.clone(),
        big: big.clone(),
    })
}

/// `typed_in_scope`, from the introducing lines in scope.
fn typed_by(known: &Known, introducing: &[IntroducingLine]) -> Vec<Node> {
    let said = introducing
        .iter()
        .flat_map(|line| known.said_parts(&line.stated).into_iter().flatten());
    function_types(said)
}

/// Of `said`, what gives a letter its type as a function.
fn function_types(said: impl Iterator<Item = Node>) -> Vec<Node> {
    said.filter(|n| TYPING.contains(&n.notation()))
        .filter(|n| n.children().len() == 3 && n.children()[0].is_name())
        .collect()
}

/// The citation's seed with what the citing proof says a function of the
/// item maps between (`citing::typed_seed`), from the function types the
/// lines in scope at `step` say.
pub fn typed_seed(
    parts: &mut Parts,
    name: &str,
    step: &Step,
    known: &Known,
    library: &Library,
) {
    citing::typed_seed(parts, name, &typed_in_scope(known, step), library);
}

/// What is in scope at one place a step stands (`Known::in_scope`): the
/// introducing lines, and what `introduced`, `points_introduced` and
/// `typed_in_scope` read off them, each read when first asked for.
pub struct InScope {
    introducing: Vec<IntroducingLine>,
    /// The letter the step's own claim says "for all" of
    /// (`Known::member_letter`).
    member: Option<Symbol>,
    introduced: OnceCell<Introduced>,
    places: OnceCell<IndexMap<String, FirstAt>>,
    points: OnceCell<BTreeSet<String>>,
    typed: OnceCell<Vec<Node>>,
}

impl InScope {
    /// Each thing an introducing line says, without what it says of a letter
    /// the step's own "for all" takes for its member: `let x ∈ ℝ` says
    /// nothing of the x of "for all x ∈ S, …".
    fn says(&self, line: &IntroducingLine, known: &Known) -> Vec<Node> {
        let mut said: Vec<Node> = known
            .said_parts(&line.stated)
            .into_iter()
            .flatten()
            .collect();
        if let Some(member) = self.member {
            said.retain(|n| !known.speaks_of(n, member));
        }
        said
    }
}

/// A line introducing what is in scope, and the reference that names it:
/// a `let`'s label, an `obtain`'s step number, a kind's define's label;
/// None for a theorem's `let` written without one, which nothing cites.
pub struct IntroducingLine {
    pub label: Option<String>,
    pub stated: Stated,
}

/// The theorem's own `let` lines, each by the line it is on.
fn theorem_lets(known: &Known) -> Vec<(usize, IntroducingLine)> {
    let path = &known.thm.path;
    known
        .thm
        .hypotheses
        .iter()
        .filter(|h| h.kind == Intro::Let)
        .map(|h| {
            let stated = Stated::Introduced(Introduction::read(h.body(path)));
            let label = h.label.clone();
            (h.line, IntroducingLine { label, stated })
        })
        .collect()
}

/// What is in scope at the theorem's statement: the letters its `let`
/// lines introduce and the function types they give, as `introduced` and
/// `typed_in_scope` read them at a step.
pub fn statement_scope(known: &Known) -> (Introduced, Vec<Node>) {
    let lines: Vec<IntroducingLine> = theorem_lets(known)
        .into_iter()
        .map(|(_, line)| line)
        .collect();
    (introduced_by(known, &lines), typed_by(known, &lines))
}

/// The lines introducing what is in scope at `step`, in the order they are
/// written: a `let` of the theorem or of a block around the step, an
/// `obtain` above it in a block around it, and a naming `let` of a kind.
fn introducing(known: &Known, step: &Step) -> Vec<IntroducingLine> {
    let path = &known.thm.path;
    // What each introducing line says, by the line it is on.
    let mut said = theorem_lets(known);
    let shape = known.shape();
    let visible = labels_in_scope(known.thm, shape, step, known.env.scopes);
    let at = CheckedTheorem::index_of(known.thm, step);
    for (i, other) in known.thm.steps.iter().enumerate() {
        for o in &other.openers {
            if o.kind == Intro::Let
                && visible.get(&o.label) == Some(&Declared::Block(o.line))
            {
                let stated = Stated::Introduced(Introduction::read(o.body(path)));
                let label = Some(o.label.clone());
                said.push((o.line, IntroducingLine { label, stated }));
            }
        }
        // An `obtain` in one case of a `cases` block names its letter in
        // that case only: a sibling case, under the same step number, has
        // its own.
        let around = other.number.parent().contains(&step.number)
            && at.is_none_or(|at| {
                shape.encloses(shape.places.get(i).copied().flatten(), at)
            });
        if other.just.head.is(Method::Obtain) && other.line < step.line && around {
            let stated = Stated::Written(other.claim.clone());
            let label = Some(other.number.to_string());
            said.push((other.line, IntroducingLine { label, stated }));
        }
    }
    for k in kinded_above(known.thm, known.shape(), step, known.env) {
        let stated = Stated::Kind {
            name: Written::new(&k.name, path, k.shown.line),
            set: Written::new(&k.set, path, k.shown.line),
        };
        let label = Some(k.label.clone());
        said.push((k.shown.line, IntroducingLine { label, stated }));
    }
    said.sort_by_key(|(line, _)| *line);
    said.into_iter().map(|(_, line)| line).collect()
}

/// The name and the system it stands for, where a define's value, with the
/// names `all` defines read out, is a number system (`Known::systems`).
fn system_named(
    name: &str,
    d: &Defined,
    all: &Definitions,
    ctx: &Context,
) -> Option<(String, Defined)> {
    let Defined::Term(value) = d else {
        return None;
    };
    let out = expand(value, all, &ctx.binders);
    (out.notation() == NUMBER_SYSTEMS).then(|| (name.to_string(), Defined::Term(out)))
}
