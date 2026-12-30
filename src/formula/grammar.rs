//! Reading one sentence against the declared notations.

use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::ops::{Deref, DerefMut};
use std::sync::{Arc, Mutex};

use indexmap::{IndexMap, IndexSet};
use rustc_hash::FxBuildHasher;
use smallvec::SmallVec;

use super::library::{library_functions, Function};
use super::node::{describe_category, Node, Side, Sort, Span, Whole};
use super::notation::{
    binds_tighter, compile_notations, compile_precedence, Binds, Compiled, Instead,
    Nest, Notation, Part, Tighter, Wrap,
};
use super::notation_id::{NotationId, Spelling};
use super::page;
use super::symbol::Symbol;
use super::token::{lowered, tokenise, Lexing, Token, TokenKind, Vocabulary};
use crate::corpus::define::LetterRuns;
use crate::corpus::{Record, RecordKind};
use crate::matching::{FxIndexMap, FxIndexSet};
use crate::memo::{Frozen, Memo, Seeded};
use crate::notations::{
    AND, APPLICATION, AT_LEAST, AT_MOST, CLOSED_INTERVAL, EQUALITY,
    FUNCTION_DIFFERENCE, FUNCTION_MINUS_NUMBER, FUNCTION_PLUS_NUMBER, FUNCTION_PRODUCT,
    FUNCTION_SUM, GREATER, GROUP_RING, INTEGERS, LESS, LOGICAL_NOT, MAP, NATURALS,
    NATURALS0, NUMBER_MINUS_FUNCTION, NUMBER_PLUS_FUNCTION, NUMBER_TIMES_FUNCTION,
    NUMERAL, ORDER, SET_BUILDER,
};
use crate::outcome::{Built, Checked, Decline, Declined, Problem, Route};
use crate::sorts::infer::{function_sort, signature, NotationSorts};
use crate::sorts::powers::ROOT_SIGN;
use crate::sorts::{powers, NUMBER_SYSTEMS};
use crate::text::repr;
use crate::{matching, targets, text};
use indexmap::map::Iter;
use sha2::{Digest, Sha256};

/// The sort of each name a text states one for, and the set each letter its
/// theorem declares a range for belongs to (`ε, δ range over ℝ`).
///
/// It reads as the map of sorts, which is what nearly every use wants. The
/// ranges ride along with it because a theorem's sorts go everywhere its
/// text is read, and a short form, "for all ε > 0", reads only where its
/// range is known.
#[derive(Clone, Debug)]
pub struct Sorts {
    /// Hashed with Fx, as the grammar's caches are, and so are the ranges
    /// and sets below: every token of every sentence read looks its name up
    /// here, and every reading kept for a sentence is asked again of each
    /// name and phrase there (`SentenceReadings::found`).
    ///
    /// Names here and in the sets below are interned: the sorts are settled
    /// again at every line a theorem reads, and each time every name is
    /// copied.
    names: IndexMap<Symbol, Sort, FxBuildHasher>,
    /// This and the sets below but `unsettled` are shared with the reading
    /// that settled them, which keeps them for the whole theorem.
    pub ranges: Arc<FxIndexMap<String, String>>,
    /// Names the lines introduce whose sort the reading has not settled, as
    /// a set defined from what it has not read yet. They are the theorem's
    /// all the same, so a library function of the same name is not meant.
    pub unsettled: FxIndexSet<Symbol>,
    /// The library functions in scope: those the file imports, or every one
    /// in the library's own records.
    pub imported: Arc<FxIndexSet<Symbol>>,
    /// The phrases defines give that are in scope, by their notations' names:
    /// those the file defines above the theorem and those it imports. None
    /// where every one is, as in the library's records, which see the
    /// library whole.
    pub phrases: Option<Arc<FxIndexSet<Symbol>>>,
    /// Names the lines put among numbers that need not be whole: a number
    /// in ℚ, ℝ or ℂ, or in a set within one of them; such a set; and a
    /// function whose values are such numbers. A power whose exponent holds
    /// one is a real power (`real_powers`).
    pub reals: Arc<FxIndexSet<Symbol>>,
    /// The groups whose ring the lines name, G of `u ∈ 𝔽₂[G]`. An element of
    /// G stands as an element of that ring, and 1 and 0 as the ring's, only
    /// where one does (`ring_reading`).
    pub rings: Arc<FxIndexSet<Symbol>>,
}

impl Sorts {
    /// Whether the name is one the lines introduce, with a sort or without.
    pub fn introduces(&self, name: &str) -> bool {
        self.names.contains_key(name) || self.unsettled.contains(name)
    }
}

thread_local! {
    /// The empty ranges and sets every new `Sorts` starts with, shared, as
    /// sorts are made at every line a theorem reads and most never fill
    /// them; one that changes is copied first.
    static NO_RANGES: Arc<FxIndexMap<String, String>> = Arc::default();
    static NO_NAMES: Arc<FxIndexSet<Symbol>> = Arc::default();
}

impl Default for Sorts {
    fn default() -> Sorts {
        Sorts {
            names: IndexMap::default(),
            ranges: NO_RANGES.with(Arc::clone),
            unsettled: FxIndexSet::default(),
            imported: NO_NAMES.with(Arc::clone),
            phrases: None,
            reals: NO_NAMES.with(Arc::clone),
            rings: NO_NAMES.with(Arc::clone),
        }
    }
}

impl Sorts {
    pub fn new() -> Sorts {
        Sorts::default()
    }

    /// These sorts with none of the theorem's names, for reading a pattern
    /// the code writes, whose letters its caller gives. What is in scope
    /// (functions, phrases, ranges, reals, rings) is kept, shared.
    pub fn without_names(&self) -> Sorts {
        Sorts {
            names: IndexMap::default(),
            unsettled: FxIndexSet::default(),
            ranges: Arc::clone(&self.ranges),
            imported: Arc::clone(&self.imported),
            phrases: self.phrases.clone(),
            reals: Arc::clone(&self.reals),
            rings: Arc::clone(&self.rings),
        }
    }

    /// Whether the phrase whose notation is `name` may be written here.
    pub fn phrase_in_scope(&self, name: &str) -> bool {
        self.phrases.as_ref().is_none_or(|p| p.contains(name))
    }

    /// Put `name` among the reals, or take it out. The set is shared with
    /// the reading the sorts came from, so it is copied only when this
    /// changes it.
    pub fn set_real(&mut self, name: &str, real: bool) {
        if self.reals.contains(name) == real {
            return;
        }
        let reals = Arc::make_mut(&mut self.reals);
        if real {
            reals.insert(Symbol::of(name));
        } else {
            reals.shift_remove(name);
        }
    }
}

impl Deref for Sorts {
    type Target = IndexMap<Symbol, Sort, FxBuildHasher>;
    fn deref(&self) -> &IndexMap<Symbol, Sort, FxBuildHasher> {
        &self.names
    }
}

impl DerefMut for Sorts {
    fn deref_mut(&mut self) -> &mut IndexMap<Symbol, Sort, FxBuildHasher> {
        &mut self.names
    }
}

impl FromIterator<(Symbol, Sort)> for Sorts {
    fn from_iter<I: IntoIterator<Item = (Symbol, Sort)>>(iter: I) -> Sorts {
        Sorts {
            names: iter.into_iter().collect(),
            ..Sorts::default()
        }
    }
}

impl<'a> IntoIterator for &'a Sorts {
    type Item = (&'a Symbol, &'a Sort);
    type IntoIter = Iter<'a, Symbol, Sort>;
    fn into_iter(self) -> Self::IntoIter {
        self.names.iter()
    }
}

/// Every sentence one grammar has read, frozen to seed the grammars of
/// other threads (`Grammar::freeze`, `Grammar::seed`).
#[derive(Clone, Default)]
pub struct Parsed(Frozen<String, SentenceReadings, FxBuildHasher>);

/// The readings kept of one sentence (`Grammar::readings`), each with what
/// the sorts said when it was read.
///
/// A sentence is asked for far more often than it is read, so what it is
/// looked up by is compared where it stands, with nothing built to look it
/// up: the names it writes are found once, and each lookup asks the sorts
/// about those names.
#[derive(Clone)]
struct SentenceReadings {
    /// The names the sentence writes, each once, in the order they first
    /// appear.
    names: Vec<Symbol>,
    read: Vec<KeptReading>,
}

/// A reading of a sentence, and everything it depends on besides the
/// sentence and the grammar.
#[derive(Clone)]
struct KeptReading {
    /// What the sorts said of each of the sentence's names, in its order.
    names: Vec<NameFacts>,
    /// Whether each of the grammar's phrases was in scope, in its order.
    in_scope: Vec<bool>,
    /// The groups whose ring was named (`Sorts::rings`).
    rings: Arc<FxIndexSet<Symbol>>,
    node: Node,
}

/// What the sorts say of one name, as far as a reading depends on it.
#[derive(Clone, PartialEq)]
struct NameFacts {
    sort: Option<Sort>,
    range: Option<String>,
    unsettled: bool,
    imported: bool,
    real: bool,
}

impl NameFacts {
    fn of(name: &str, sorts: &Sorts) -> NameFacts {
        NameFacts {
            sort: sorts.get(name).cloned(),
            range: sorts.ranges.get(name).cloned(),
            unsettled: sorts.unsettled.contains(name),
            imported: sorts.imported.contains(name),
            real: sorts.reals.contains(name),
        }
    }

    /// Whether the sorts say of `name` what they said when this was kept.
    fn hold(&self, name: &str, sorts: &Sorts) -> bool {
        self.sort.as_ref() == sorts.get(name)
            && self.range.as_ref() == sorts.ranges.get(name)
            && self.unsettled == sorts.unsettled.contains(name)
            && self.imported == sorts.imported.contains(name)
            && self.real == sorts.reals.contains(name)
    }
}

impl SentenceReadings {
    /// The names `tokens` write, each once, in the order they first appear.
    fn of(tokens: &[Token]) -> SentenceReadings {
        let mut names: Vec<Symbol> = Vec::new();
        for t in tokens {
            if t.kind == TokenKind::Name && !names.contains(&t.text) {
                names.push(t.text);
            }
        }
        SentenceReadings {
            names,
            read: Vec::new(),
        }
    }

    /// The reading kept for these sorts, where one is.
    fn found(&self, sorts: &Sorts, phrases: &IndexSet<String>) -> Option<&Node> {
        self.read
            .iter()
            .find(|kept| {
                self.names
                    .iter()
                    .zip(&kept.names)
                    .all(|(name, facts)| facts.hold(name, sorts))
                    && phrases
                        .iter()
                        .zip(&kept.in_scope)
                        .all(|(p, was)| sorts.phrase_in_scope(p) == *was)
                    && kept.rings == sorts.rings
            })
            .map(|kept| &kept.node)
    }

    /// Keep `node` as the reading for these sorts.
    fn keep(&mut self, node: Node, sorts: &Sorts, phrases: &IndexSet<String>) {
        self.read.push(KeptReading {
            names: self
                .names
                .iter()
                .map(|name| NameFacts::of(name, sorts))
                .collect(),
            in_scope: phrases.iter().map(|p| sorts.phrase_in_scope(p)).collect(),
            rings: Arc::clone(&sorts.rings),
            node,
        });
    }

    /// The readings `more` kept of the same sentence, kept here as well:
    /// each was read under sorts none of these held for, as it was looked
    /// for here first.
    fn join(&mut self, more: SentenceReadings) {
        self.read.extend(more.read);
    }
}

/// What the last reading of a corpus parsed, kept for the next reading of
/// the same records (`Grammar::seed_with_earlier`).
struct Earlier {
    /// The digest of the records its grammar was built from (`Grammar::load`).
    digest: String,
    parsed: Parsed,
}

/// What the last reading of a corpus parsed, for any thread. A process that
/// checks the corpus many times over, as the tests that change one file and
/// check again do, reads each check on threads of its own, and a thread's
/// grammar ends with it: kept here, the sentences no change touched are
/// read once for the whole process. One is kept, the last, so a process
/// whose records change keeps no readings of records it no longer has.
static EARLIER: Mutex<Option<Earlier>> = Mutex::new(None);

/// The declared notations, the words and symbols they are written with, and
/// the precedence order between their levels.
///
/// It also keeps what it has read. One check reads the same sentence many
/// times over (the sorts, the formulas, and every citation asking again with
/// a line taken away), and a reading depends only on the grammar, the
/// sentence, and the sorts of the names in it; so each is read once. Only a
/// reading that succeeded is kept, since a failure names the place it was
/// asked from.
pub struct Grammar {
    pub notations: Vec<Notation>,
    /// What the tokeniser knows of the notations and of the library.
    pub vocabulary: Vocabulary,
    pub tighter: IndexMap<String, IndexSet<String>, FxBuildHasher>,
    /// The functions the library declares, by name (`library_functions`).
    pub functions: IndexMap<String, Function>,
    /// The sort each library function's name has in a formula.
    function_sorts: IndexMap<String, Sort, FxBuildHasher>,
    /// How a reader says one member of a set, by the words, and the set's
    /// symbol: `a natural number` is a member of ℕ (the `member` field).
    pub members: IndexMap<String, String>,
    /// The notations defines of phrases stand for, by name, each written
    /// only where it is in scope (`Sorts::phrases`).
    pub phrases: IndexSet<String>,
    /// Each operation's identity element, from the records' `identity`
    /// field: what reading the change a row makes drops (`page::changed`),
    /// and what every comparison drops (`matching::Context::identities`).
    pub identities: matching::IdentityLaws,
    /// Each pattern another one is in the kernel, `x²` being `x^2`: what
    /// reading the change a row makes reads as one (`page::changed`), and
    /// what every comparison does (`matching::Context::turned`).
    pub turned: matching::TurnedSpellings,
    /// The tighter levels, the functions' sorts and the two caches are
    /// hashed with Fx rather than the default SipHash: every sentence read
    /// is looked up in the caches and every node in the tables, and with
    /// SipHash the looking up took about half the time reading did.
    tokens: Memo<String, Arc<Vec<Token>>>,
    /// Each sentence read, by its text: those the corpus's reading parsed,
    /// shared, then those this thread parsed besides (`Grammar::seed`).
    readings: Seeded<String, SentenceReadings>,
    notation_sorts: OnceCell<Arc<NotationSorts>>,
    binders: OnceCell<Arc<IndexMap<NotationId, Binds, FxBuildHasher>>>,
    binder_sides: OnceCell<Arc<BinderSides>>,
    binding_places: OnceCell<Arc<BindingPlaces>>,
    /// Where each notation stands in `notations`, by what printing a node
    /// asks of it (`NotationIndex`).
    index: NotationIndex,
    /// The digest of the records it was built from (`Grammar::load`), by
    /// which what it read is kept for a later grammar of the same records.
    digest: String,
}

/// The places in `Grammar::notations` of the notations, by what printing a
/// node asks of them, built once with the grammar: printing asks of every
/// node, and each list keeps the notations' order, so the first one found
/// in a list is the first found in them all.
struct NotationIndex {
    /// By the spelling each writes (`Notation::spelling`).
    by_spelling: IndexMap<Spelling, Vec<usize>, FxBuildHasher>,
    /// By the record that declares each (`Notation::record_id`).
    by_record: IndexMap<NotationId, Vec<usize>, FxBuildHasher>,
    /// Those of no level opening on a hole, as f(x) does, which read their
    /// operand as the last name before their tokens.
    opening_on_a_hole: Vec<usize>,
}

impl NotationIndex {
    fn of(notations: &[Notation]) -> NotationIndex {
        let mut by_spelling: IndexMap<Spelling, Vec<usize>, FxBuildHasher> =
            IndexMap::default();
        let mut by_record: IndexMap<NotationId, Vec<usize>, FxBuildHasher> =
            IndexMap::default();
        for (at, n) in notations.iter().enumerate() {
            by_spelling.entry(n.spelling()).or_default().push(at);
            by_record.entry(n.record_id).or_default().push(at);
        }
        let opening_on_a_hole = notations
            .iter()
            .enumerate()
            .filter(|(_, n)| {
                n.level.is_empty() && n.parts.first().is_some_and(Part::is_hole)
            })
            .map(|(at, _)| at)
            .collect();
        NotationIndex {
            by_spelling,
            by_record,
            opening_on_a_hole,
        }
    }
}

thread_local! {
    /// Every grammar this thread has loaded, by a digest of the records it
    /// was loaded from.
    static LOADED: RefCell<BTreeMap<String, Arc<Grammar>>> =
        const { RefCell::new(BTreeMap::new()) };
}

impl Grammar {
    /// The grammar the records declare, with what it has read so far.
    ///
    /// A grammar is the same for the same records, and what it has read
    /// holds for as long as it does; so one is kept for the life of the
    /// thread, and a later run over the same records reads with it. The
    /// records are compared whole, where they are and what they say, so a
    /// grammar is shared only where nothing it was built from differs.
    pub fn load(records: &[Record]) -> Checked<Arc<Grammar>> {
        let key = {
            Sha256::digest(format!("{records:?}").as_bytes())
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>()
        };
        if let Some(found) = LOADED.with_borrow(|loaded| loaded.get(&key).cloned()) {
            return Ok(found);
        }
        let made = Arc::new(Grammar::build(records, key.clone())?);
        LOADED.with_borrow_mut(|loaded| loaded.insert(key, Arc::clone(&made)));
        Ok(made)
    }

    /// Read from now on with what the last reading of a corpus parsed,
    /// where it was read with a grammar of the same records (`EARLIER`),
    /// and with nothing seeded otherwise.
    pub fn seed_with_earlier(&self) {
        let earlier = EARLIER.lock().expect("no thread panicked holding it");
        let parsed = match &*earlier {
            Some(e) if e.digest == self.digest => e.parsed.clone(),
            _ => Parsed::default(),
        };
        self.seed(&parsed);
    }

    /// Every sentence this grammar has read, those it was seeded with and
    /// those it read itself, frozen, leaving it none of its own: the
    /// corpus's reading hands them to every worker, and keeps them for the
    /// next reading of the same records (`EARLIER`).
    pub fn freeze(&self) -> Parsed {
        let parsed = Parsed(self.readings.freeze(SentenceReadings::join));
        *EARLIER.lock().expect("no thread panicked holding it") = Some(Earlier {
            digest: self.digest.clone(),
            parsed: parsed.clone(),
        });
        parsed
    }

    /// Read from now on with the sentences `parsed` holds, looked for there
    /// first, in place of any seed held before.
    pub fn seed(&self, parsed: &Parsed) {
        self.readings.seed_with(parsed.0.clone());
    }

    fn build(records: &[Record], digest: String) -> Checked<Grammar> {
        let Compiled {
            notations,
            words,
            symbols,
            raised_symbols,
        } = compile_notations(records)?;
        let functions = library_functions(records)?;
        let long_names = functions
            .keys()
            .filter(|name| name.chars().count() > 1)
            .cloned()
            .collect();
        let function_sorts = functions
            .iter()
            .filter_map(|(name, f)| Some((name.clone(), function_sort(&f.sort)?)))
            .collect();
        let members = members(records, &notations)?;
        let phrases = records
            .iter()
            .filter(|r| r.kind == RecordKind::Notation && r.phrase.is_some())
            .map(|r| r.name.clone())
            .collect();
        let identities = matching::identities(&notations, records);
        let turned = matching::turned(&notations, records);
        let index = NotationIndex::of(&notations);
        Ok(Grammar {
            digest,
            index,
            identities,
            turned,
            notations,
            vocabulary: Vocabulary {
                words,
                long_names,
                symbols,
                raised_symbols,
            },
            functions,
            function_sorts,
            members,
            phrases,
            tighter: compile_precedence(records).into_iter().collect(),
            tokens: Memo::default(),
            readings: Seeded::default(),
            notation_sorts: OnceCell::new(),
            binders: OnceCell::new(),
            binder_sides: OnceCell::new(),
            binding_places: OnceCell::new(),
        })
    }

    /// The notations that write this spelling, in their order.
    pub(super) fn writing(
        &self,
        spelling: Spelling,
    ) -> impl Iterator<Item = &Notation> + Clone {
        self.indexed(self.index.by_spelling.get(&spelling))
    }

    /// The notations this record declares, in their order.
    pub(super) fn of_record(
        &self,
        record: NotationId,
    ) -> impl Iterator<Item = &Notation> + Clone {
        self.indexed(self.index.by_record.get(&record))
    }

    /// The notations of no level opening on a hole, in their order
    /// (`NotationIndex::opening_on_a_hole`).
    pub(super) fn opening_on_a_hole(&self) -> impl Iterator<Item = &Notation> + Clone {
        self.indexed(Some(&self.index.opening_on_a_hole))
    }

    fn indexed<'g>(
        &'g self,
        places: Option<&'g Vec<usize>>,
    ) -> impl Iterator<Item = &'g Notation> + Clone {
        places
            .map_or(&[][..], Vec::as_slice)
            .iter()
            .map(|&at| &self.notations[at])
    }

    /// Which notations bind, and the places of what they bind and of what it
    /// is bound in (`matching::binding_context`), read once: what keeps a
    /// value put into a tree apart from the tree's own letters
    /// (`matching::substitute_apart_by`).
    pub fn binders(&self) -> Arc<IndexMap<NotationId, Binds, FxBuildHasher>> {
        Arc::clone(
            self.binders
                .get_or_init(|| Arc::new(matching::binding_context(&self.notations).0)),
        )
    }

    /// What the binders say of the names they bind, read the first time a
    /// sentence asks and shared by every one after: it depends on the
    /// notations alone, and reading it reads every binder's `sort` field.
    fn binder_sides(&self) -> Arc<BinderSides> {
        Arc::clone(
            self.binder_sides
                .get_or_init(|| Arc::new(BinderSides::read(self))),
        )
    }

    /// Where the notations write the names they bind, read and shared as
    /// `binder_sides` is.
    fn binding_places(&self) -> Arc<BindingPlaces> {
        Arc::clone(
            self.binding_places
                .get_or_init(|| Arc::new(BindingPlaces::read(self))),
        )
    }

    /// What the notations say about sorts, read the first time a reading
    /// asks and shared by every one after.
    pub fn notation_sorts(&self) -> Arc<NotationSorts> {
        Arc::clone(
            self.notation_sorts
                .get_or_init(|| Arc::new(NotationSorts::read(self))),
        )
    }

    /// The sentence's tokens, a page's read once. A record's condition is
    /// read once for the run by its reader, and kept out of the cache, so
    /// no page text is ever lexed with its holes.
    pub(super) fn tokens(
        &self,
        text: &str,
        lexing: Lexing,
        path: &str,
        line: usize,
    ) -> Checked<Arc<Vec<Token>>> {
        if lexing == Lexing::Holes {
            return tokenise(text, &self.vocabulary, lexing, path, line).map(Arc::new);
        }
        self.tokens.get_or_check(text, || {
            tokenise(text, &self.vocabulary, lexing, path, line).map(Arc::new)
        })
    }
}

/// The words for one member of each set a notation record names one for,
/// one entry of its `member` field per pattern, with the set's symbol.
fn members(
    records: &[Record],
    notations: &[Notation],
) -> Checked<IndexMap<String, String>> {
    let mut out = IndexMap::new();
    for r in records {
        let Some(said) = r.field("member") else {
            continue;
        };
        let says = targets::split_entries(said);
        let patterns: Vec<&Notation> =
            notations.iter().filter(|n| n.name == r.name).collect();
        let line = r.lines.get("member").copied().unwrap_or(r.line);
        if says.len() != patterns.len() {
            return Err(Problem::new(
                &r.path,
                line,
                format!(
                    "notation {} says the member of {} sets and has {} patterns",
                    r.name,
                    says.len(),
                    patterns.len()
                ),
            ));
        }
        // An entry may give several wordings for one set: `a natural number /
        // a positive integer`.
        for (entry, pattern) in says.into_iter().zip(patterns) {
            for words in entry.split('/').map(text::squash) {
                if out.insert(words.clone(), pattern.literal.clone()).is_some() {
                    return Err(Problem::new(
                        &r.path,
                        line,
                        format!("{} is said of the members of two sets", repr(&words)),
                    ));
                }
            }
        }
    }
    Ok(out)
}

/// The sorts a term may have to fill any hole: every sort of a term.
pub const TERM_SORTS: [&str; 11] = [
    "number",
    "function",
    "set",
    "point",
    "pair",
    "group-element",
    "ring-element",
    "matrix",
    "group-set",
    "set-of-sets",
    "any",
];

/// What a set of each sort holds, where the sort says (`Sort::held`).
pub fn holds(sort: &Sort) -> Option<Sort> {
    sort.held()
}

/// A value fits a hole when the sorts agree, when the hole takes any term,
/// or when the value's sort is not known. The last is the permissive rule: a
/// value of no known sort fits anywhere, because refusing it would reject
/// proofs for failing a test the sorts were never introduced to run.
///
/// `any` means two different things and both are unknown-ish. As a hole it
/// says "any term"; as what a notation yields, as application does, it says
/// "whatever came back", which is exactly a value of no known sort.
pub fn fits(hole: &str, sort: &Sort) -> bool {
    // Except a group element's, a ring element's or a matrix's hole, a
    // vector's among them:
    // `k·m` with neither sort known is a product of numbers, as it always
    // was, and a letter is one of those only where the page says so or says
    // what it ranges over.
    if sort.is_unsorted() {
        return !matches!(hole, "group-element" | "ring-element" | "matrix");
    }
    let Some(name) = sort.name() else {
        return false;
    };
    if hole == "any" {
        return TERM_SORTS.contains(&name);
    }
    // A group's set and a set of sets are sets, and fit wherever one is
    // wanted.
    if hole == "set" && holds(sort).is_some() {
        return true;
    }
    // A set whose members' sort is not yet settled may be a set of sets, as
    // `let G be a set` is until a line says what G holds; the sorts settle
    // it from what the hole wants.
    let members_open =
        matches!(sort.full(), Some(Whole::Set(held)) if **held == Whole::Open);
    if hole == "set-of-sets" && members_open {
        return true;
    }
    hole == name
}

/// `node` read as the notation of its pattern that a place wanting `want`
/// reads it as (`wanted`), with the same parts: `(a, b)` is a pair, and
/// where a set is wanted the open interval between its ends. Where an
/// element of a ring is wanted, `rings` says which rings the page names
/// (`ring_reading`). None where no such notation shares its pattern, or its
/// parts do not fit it.
pub fn wanted_reading(
    g: &Grammar,
    node: &Node,
    want: &str,
    rings: &FxIndexSet<Symbol>,
) -> Option<Node> {
    if want == RING_ELEMENT {
        return ring_reading(g, node, rings);
    }
    let pattern = &g
        .writing(node.spelling())
        .find(|m| m.wanted.is_none())?
        .pattern;
    let other = g.notations.iter().find(|m| {
        m.wanted.as_deref() == Some(want)
            && m.pattern == *pattern
            && m.holes.len() == node.children().len()
            && m.holes
                .iter()
                .zip(node.children())
                .all(|(h, c)| fits(h, c.sort()))
    })?;
    let read = Node::of(
        other.spelling(),
        Sort::of(&other.yields),
        node.children().to_vec(),
    );
    Some(match node.span() {
        Some(Span { from, to }) => read.spanned(from, to),
        None => read,
    })
}

/// The category of an element of a group's ring, which a hole wants.
pub const RING_ELEMENT: &str = "ring-element";

/// The pattern of the notation that lets one term stand as another sort's,
/// a group's element as one of its ring.
const STANDING_AS: &str = "_";

/// `node` read as an element of a group's ring, where a line has named that
/// ring (`Sorts::rings`): x of G stands in 𝔽₂[G] as itself, 1 and 0 are the
/// ring's, and a sum or a product of such is the ring's sum or product, so
/// that the 1 + 1 of (1 + 1)·u adds in the ring. The notations are the ones
/// the database gives a `wanted` of a ring element, and those yielding one
/// that are written as the node is. None where the node reads as no such
/// element, or no line names the ring.
fn ring_reading(g: &Grammar, node: &Node, rings: &FxIndexSet<Symbol>) -> Option<Node> {
    if node.sort().is(RING_ELEMENT) {
        return Some(node.clone());
    }
    let standing = |pattern: &str| {
        g.notations
            .iter()
            .find(|m| m.wanted.as_deref() == Some(RING_ELEMENT) && m.pattern == pattern)
    };
    let (notation, children) = if node.sort().is("group-element") {
        let named = group_of_term(g, node).is_some_and(|group| rings.contains(&group));
        if !named {
            return None;
        }
        (standing(STANDING_AS)?, vec![node.clone()])
    } else if node.notation() == NUMERAL {
        if rings.is_empty() {
            return None;
        }
        (standing(&node.text())?, Vec::new())
    } else {
        let pattern = &g
            .writing(node.spelling())
            .find(|m| m.wanted.is_none())?
            .pattern;
        let written_so = g.notations.iter().find(|m| {
            m.yields == RING_ELEMENT
                && m.wanted.is_none()
                && m.pattern == *pattern
                && m.holes.len() == node.children().len()
                && m.holes.iter().all(|hole| hole == RING_ELEMENT)
        })?;
        let children: Option<Vec<Node>> = node
            .children()
            .iter()
            .map(|c| ring_reading(g, c, rings))
            .collect();
        (written_so, children?)
    };
    // The one ring the page names, where it names one and no part says.
    let only = match rings.len() {
        1 => rings.first().copied(),
        _ => None,
    };
    let group = children.iter().find_map(|c| group_of_term(g, c)).or(only);
    let sort = Sort::whole(Whole::RingElement(group)).unwrap_or_default();
    let children = children
        .into_iter()
        .map(|c| in_ring_of(g, c, group))
        .collect();
    let read = Node::of(notation.spelling(), sort, children);
    Some(where_read(read, node))
}

/// The group a term's sort names: G of an element of G, of one of 𝔽₂[G],
/// and of a set of either. A product of elements of G is of the group its
/// parts are of.
fn group_of_term(g: &Grammar, node: &Node) -> Option<Symbol> {
    match sort_in_full(g, node).full()? {
        Whole::GroupElement(None) => {
            node.children().iter().find_map(|c| group_of_term(g, c))
        }
        Whole::GroupElement(group) | Whole::RingElement(group) => *group,
        Whole::Set(held) => match &**held {
            Whole::GroupElement(group) | Whole::RingElement(group) => *group,
            _ => None,
        },
        _ => None,
    }
}

/// `node`, an element of a ring no line said the group of, 1 or 1 + 1 where
/// the page names two rings, put in the ring of `group`, which what stands
/// beside it is of. Any other node is as it was.
fn in_ring_of(g: &Grammar, node: Node, group: Option<Symbol>) -> Node {
    let open = node.sort().is(RING_ELEMENT) && group_of_term(g, &node).is_none();
    if !open || group.is_none() {
        return node;
    }
    let sort = Sort::whole(Whole::RingElement(group)).unwrap_or_default();
    let children = node
        .children()
        .iter()
        .map(|c| in_ring_of(g, c.clone(), group))
        .collect();
    let read = match node.is_name() {
        true => Node::name(sort, &node.text()),
        false => Node::of(node.spelling(), sort, children),
    };
    where_read(read, &node)
}

/// `read`, another reading of what `node` was read from, with its place in
/// the sentence and its brackets.
fn where_read(read: Node, node: &Node) -> Node {
    let read = match node.span() {
        Some(Span { from, to }) => read.spanned(from, to),
        None => read,
    };
    match node.grouped() {
        true => read.in_brackets(),
        false => read,
    }
}

/// Two terms one line puts beside each other from two places it was read
/// at, the terms of a calculation's link, with the one the page reads as a
/// number or a group's element read as the ring's where the other is of a
/// ring: `= 1` after a term of 𝔽₂[G].
pub(super) fn beside(g: &Grammar, a: &Node, b: &Node, sorts: &Sorts) -> [Node; 2] {
    let of_ring = |n: &Node| n.sort().is(RING_ELEMENT);
    let read = |n: &Node, other: &Node| {
        ring_reading(g, n, &sorts.rings)
            .map_or_else(|| n.clone(), |r| in_ring_of(g, r, group_of_term(g, other)))
    };
    match (of_ring(a), of_ring(b)) {
        (true, false) => [a.clone(), read(b, a)],
        (false, true) => [read(a, b), b.clone()],
        _ => [a.clone(), b.clone()],
    }
}

/// `term`, put in `set` by what is made of the two apart, read as an
/// element of a group's ring where that is what the set holds: 1 ∈ 𝔽₂[G].
pub(super) fn in_set_of(g: &Grammar, term: &Node, set: &Node, sorts: &Sorts) -> Node {
    let holds_ring = holds(&sort_in_full(g, set)).is_some_and(|s| s.is(RING_ELEMENT));
    let read = holds_ring
        .then(|| ring_reading(g, term, &sorts.rings))
        .flatten();
    read.map_or_else(|| term.clone(), |r| in_ring_of(g, r, group_of_term(g, set)))
}

/// The groups whose ring the tokens name, G of `𝔽₂[G]`.
fn rings_named<'t>(
    g: &'t Grammar,
    tokens: &'t [Token],
) -> impl Iterator<Item = Symbol> + 't {
    let opening: Vec<&str> = g
        .of_record(GROUP_RING)
        .next()
        .map(|n| n.parts.iter().map_while(Part::literal).collect())
        .unwrap_or_default();
    let size = opening.len();
    tokens
        .windows(size + 1)
        .filter(move |run| {
            size > 0
                && run[size].kind == TokenKind::Name
                && run.iter().zip(&opening).all(|(t, lit)| t.text == **lit)
        })
        .map(move |run| run[size].text)
}

/// Parse one sentence.
///
/// Nothing below gives up by raising: a reading that did not work out gives
/// back no node and says where it stopped. This is the one place that turns
/// having no reading into a defect, because it is the one place that knows
/// there is no other reading left to try. Two readings fitting is the other
/// defect, and that is raised wherever it is found.
///
/// A letter the sentence binds has no sort of its own, but what it ranges
/// over may say one: in `for all g ∈ G, …` with G a group's set, g is a
/// group element, and `g·h` is the group's operation and not a product of
/// numbers. So each `x ∈ S` the sentence writes gives an x of no sort what S
/// holds, for this sentence only (`bound_sorts`).
///
/// Only the front end calls it (`page`), with a sentence the splitter cut:
/// nothing else in the crate can, so every tree read from text was read
/// one way (`GOALS.md` decision 18).
///
/// It declines where the reading waits on the sort of a letter nothing has
/// given one (`Stop::Waits`), and a sentence no reading takes whole is a
/// defect.
pub(super) fn parse(
    text: &str,
    lexing: Lexing,
    g: &Grammar,
    sorts: &Sorts,
    path: &str,
    line: usize,
) -> Checked<Route<Node>> {
    match parse_whole(text, lexing, g, sorts, path, line)? {
        Parse::Read(node) => Ok(Built(node)),
        Parse::Waits(why) => Ok(Declined(why)),
        Parse::Unread(problem) => Err(problem),
    }
}

/// What reading a sentence comes to, short of a defect in the text.
pub(super) enum Parse {
    Read(Node),
    /// The reading waits on the sort of a letter nothing has given one.
    Waits(Decline),
    /// No reading takes the sentence whole, for the reason the problem says
    /// (`Stop::Unread`).
    Unread(Problem),
}

/// `parse`, with a sentence no reading takes whole given back as such: of
/// a tree a tool printed, that is the page not writing the tree as itself,
/// which the tool asks (`page::read_back`).
pub(super) fn parse_whole(
    text: &str,
    lexing: Lexing,
    g: &Grammar,
    sorts: &Sorts,
    path: &str,
    line: usize,
) -> Checked<Parse> {
    // Text with no token at some place is text no reading takes, the one
    // way cutting it into tokens fails (`tokenise`).
    let tokens = match g.tokens(text, lexing, path, line) {
        Ok(tokens) => tokens,
        Err(uncut) => return Ok(Parse::Unread(uncut)),
    };
    let found = g
        .readings
        .find(text, |kept| kept.found(sorts, &g.phrases).cloned());
    if let Some(found) = found {
        return Ok(Parse::Read(found));
    }
    let node = match read(text, &tokens, g, sorts, path, line) {
        Ok(node) => node,
        Err(Stop::Waits(why)) => return Ok(Parse::Waits(why)),
        Err(Stop::Unread(problem)) => return Ok(Parse::Unread(problem)),
        Err(Stop::Defect(problem)) => return Err(problem),
    };
    g.readings.change(
        text,
        || SentenceReadings::of(&tokens),
        |kept| kept.keep(node.clone(), sorts, &g.phrases),
    );
    Ok(Parse::Read(node))
}

/// Read the sentence's tokens into one node, or say why there is none.
fn read(
    text: &str,
    tokens: &[Token],
    g: &Grammar,
    sorts: &Sorts,
    path: &str,
    line: usize,
) -> Result<Node, Stop> {
    let mut local = sorts.clone();
    for group in rings_named(g, tokens) {
        if !local.rings.contains(&group) {
            Arc::make_mut(&mut local.rings).insert(group);
        }
    }
    let sorts = &local.clone();
    // A letter the sentence's own binder names is a name the text
    // introduces, throughout the sentence: `for all s, i ∈ A, … f(i) …`.
    // Any other letter that is a `shadowed` constant stays the constant, so
    // `i ∈ ℂ` says something of the imaginary unit and gives no letter i a
    // sort.
    let bound = bound_here(tokens, g);
    let sentence = Sentence {
        text,
        tokens,
        g,
        path,
        line,
    };
    for (k, v) in bound_sorts(&sentence, sorts)? {
        if is_shadowed(&k, g) && !bound.contains(&k) && !sorts.introduces(&k) {
            continue;
        }
        local.insert(k, v);
    }
    for name in bound {
        if !local.introduces(&name) {
            local.unsettled.insert(name);
        }
    }
    let mut p = Parser {
        t: tokens,
        g,
        sorts: &local,
        path,
        line,
        src: text,
        i: 0,
        stopped: None,
        refused: None,
        refused_order: false,
        unimported: Vec::new(),
        leaves: SmallVec::new(),
        stood_in_ring: false,
    };
    let read = p.expression(None, &[])?;
    // A hyphen standing apart is the minus sign mistyped, which is what a
    // sentence that does not read is told before any reason a notation
    // tried along the way gave.
    if read.is_none() || p.i != tokens.len() {
        if let Some(why) = p.unimported.iter().find(|u| u.fits()).map(|u| &u.why) {
            return Err(Stop::Unread(Problem::new(
                path,
                line,
                format!("{}: {why}", repr(text)),
            )));
        }
        if let Some(hyphen) = stray_hyphen(tokens) {
            return Err(Stop::Unread(Problem::new(
                path,
                line,
                format!(
                    "{}: the `-` at {} is a hyphen, and the minus sign is `−`",
                    repr(text),
                    repr(&near_token(text, hyphen))
                ),
            )));
        }
    }
    let Some(node) = read else {
        // Where every reading stopped inside a word cut into letters, since
        // no notation writes it, the word is named rather than the pattern
        // that tried its letters: `average` in "the average of x and y",
        // read as far as `the a` of "the n × n identity matrix". A word only
        // a phrase out of scope writes is named the same way.
        let stuck_in = p
            .stopped
            .as_ref()
            .and_then(|(at, _)| tokens.get(*at))
            .filter(|t| t.kind != TokenKind::Word || !p.writes_in_scope(&t.text))
            .and_then(|t| word_at(text, t.at));
        let why = match stuck_in {
            Some(word) => format!(
                "{} does not read past {}, a word no notation in scope writes",
                repr(text),
                repr(&word)
            ),
            None => p.why(),
        };
        return Err(Stop::Unread(Problem::new(path, line, why)));
    };
    if p.i != tokens.len() {
        // A reading that went further than the one that stopped here, and
        // was turned away, says why the rest does not read: in `s is a set`
        // with s a number, `s` reads and `_ is a set` does not take it.
        if let Some((at, why)) = &p.refused {
            if *at > p.i {
                let why = why.said();
                return Err(Stop::Unread(Problem::new(
                    path,
                    line,
                    format!("{}: {why}", repr(text)),
                )));
            }
        }
        // Where the rest starts inside a word, the word is named whole
        // rather than the letters it was cut into: `which` in "p ≤ k, which
        // contradicts k < p", or `contradicting` read as a row. The two
        // words a writer reaches for to say a line contradicts another are
        // told where that is said.
        if let Some(word) = word_at(text, tokens[p.i].at) {
            let hint = match word.as_str() {
                "contradicting" | "which" => "; a step reaching the opposite of an earlier line names it after its reasons on its method line, as `inequalities, from 3.1, contradicting 3.4`, and `, which is impossible` follows only a closed claim",
                _ => "",
            };
            return Err(Stop::Unread(Problem::new(
                path,
                line,
                format!(
                    "{} does not read past {}, a word no notation in scope writes{hint}",
                    repr(text),
                    repr(&word)
                ),
            )));
        }
        let left = &tokens[p.i..];
        return Err(Stop::Unread(Problem::new(
            path,
            line,
            format!(
                "{} has {} token(s) left over, starting at {}",
                repr(text),
                page_tokens(left),
                repr(&page_text(text, left))
            ),
        )));
    }
    Ok(powers::settled(&node, g, &local, path, line)?)
}

/// The pattern of a function's derivative, `f′`: the database's
/// `derivative`, or a symbol define's that writes it.
const DERIVATIVE_PATTERN: &str = "_′";

/// The pattern of a function's n-th derivative as the reader holds it,
/// `f^(n)` for the page's `f⁽ⁿ⁾`: read only off a stem said to be a
/// function, since off any other it is a power's.
const NTH_DERIVATIVE_PATTERN: &str = "_^(_)";

/// Whether the page writes a raised run at `at` that opens with no bracket,
/// the `ⁿ` of `fⁿ`, which is lowered to the same `^(n)` as `⁽ⁿ⁾` is.
fn raised_without_brackets(text: &str, at: usize) -> bool {
    text.chars()
        .nth(at)
        .is_some_and(|c| c != '⁽' && super::token::is_raised(c))
}

/// The notations that combine functions at each point, `f + g` and `c·f`
/// (`SYNTAX.md`, "Functions combine at each point").
const POINTWISE: [NotationId; 8] = [
    FUNCTION_SUM,
    FUNCTION_DIFFERENCE,
    FUNCTION_PRODUCT,
    NUMBER_TIMES_FUNCTION,
    FUNCTION_PLUS_NUMBER,
    NUMBER_PLUS_FUNCTION,
    FUNCTION_MINUS_NUMBER,
    NUMBER_MINUS_FUNCTION,
];

/// Whether `n` combines functions at each point, so that a hole of it
/// wanting a function takes only a term the lines say is one
/// (`unsaid_function`).
fn takes_said_functions(n: &Notation) -> bool {
    POINTWISE.contains(&n.key_id)
}

/// Whether a term of `sort` is turned away from a hole of `n` wanting
/// `want`, though `fits` lets a term of no known sort in: `f + g` adds
/// functions where the lines give f and g as functions, and numbers
/// otherwise (`SYNTAX.md`), so `x + y` of two letters nothing sorts is one
/// sum of numbers and not four readings.
fn unsaid_function(n: &Notation, want: &str, sort: &Sort) -> bool {
    want == "function" && takes_said_functions(n) && !sort.is("function")
}

/// What to say where a function stands in a hole of the operation written
/// `pattern` that wants a number, `what` being the function as the message
/// names it and `letter` whether that is its letter (`SYNTAX.md`,
/// "Functions combine at each point"). A power of a function may mean two
/// things, a quotient is not read until a theorem needs it, and any other
/// operation written between two terms is none of the ones that combine a
/// function. None for a pattern that is no such operation.
fn function_as_number(pattern: &str, what: &str, letter: bool) -> Option<String> {
    if pattern == "_^_" || pattern == "_ⁿ" {
        let square = match letter {
            true => format!("{what}·{what}"),
            false => "the function times itself".to_string(),
        };
        return Some(format!(
            "{what} is a function, and a power of a function is not read: it may mean a power of each value, as f(x)², or the function applied again, as f(f(x)), and a reader cannot tell which; the square of the values is written {square}"
        ));
    }
    if pattern == "_ / _" {
        return Some(format!(
            "{what} is a function, and a quotient with a function in it, as f/g, is not read until a theorem needs one"
        ));
    }
    let between = pattern.len() > 4
        && pattern.starts_with("_ ")
        && pattern.ends_with(" _")
        && !pattern[2..pattern.len() - 2].contains('_');
    between.then(|| {
        format!(
            "{what} is a function, and `{pattern}` wants a number: functions combine at each point only as f + g, f − g and f·g, and a function and a number only as f + C, C + f, f − C, C − f and c·f"
        )
    })
}

/// What to say where a number stands after a function in a product,
/// `f·c`: the number is written first.
fn number_after_function(function: &str, number: &str) -> String {
    format!(
        "{function} is a function and {number} a number: a number times a function is written with the number first, {number}·{function}"
    )
}

/// The words a pattern is first written with, after any hole it opens on:
/// what a message names it by, since a pattern shares them with its variants.
fn first_words(n: &Notation) -> String {
    n.parts
        .iter()
        .skip_while(|p| p.is_hole())
        .map_while(Part::literal)
        .collect::<Vec<_>>()
        .join(" ")
}

/// The word of three letters or more that the character at `at` of `text`
/// is in, read as the letters touching it on either side; None where it is
/// in no such word.
fn word_at(text: &str, at: usize) -> Option<String> {
    let chars: Vec<char> = text.chars().collect();
    if !chars.get(at)?.is_alphabetic() {
        return None;
    }
    let start = (0..at)
        .rev()
        .take_while(|&i| chars[i].is_alphabetic())
        .last()
        .unwrap_or(at);
    let end = (at..chars.len())
        .take_while(|&i| chars[i].is_alphabetic())
        .last()
        .unwrap_or(at);
    let word: String = chars[start..=end].iter().collect();
    (word.chars().count() >= 3).then_some(word)
}

/// How many tokens the page writes among `tokens`. The tokens a raised run
/// is lowered to, `^(k+1)` for the `ᵏ⁺¹` of `aᵏ⁺¹`, all start where the run
/// does, and the run is one.
fn page_tokens(tokens: &[Token]) -> usize {
    tokens.iter().map(|t| t.at).collect::<BTreeSet<_>>().len()
}

/// The page's own characters for the first of `tokens`: its text, and for a
/// token lowered from a raised run, the run, which ends where the next
/// token the page writes starts.
fn page_text(text: &str, tokens: &[Token]) -> String {
    let first = &tokens[0];
    let chars: Vec<char> = text.chars().collect();
    let written: String = chars[first.at..].iter().collect();
    if written.starts_with(first.text.as_str()) {
        return first.text.to_string();
    }
    let end = tokens
        .iter()
        .map(|t| t.at)
        .find(|&at| at > first.at)
        .unwrap_or(chars.len());
    chars[first.at..end]
        .iter()
        .collect::<String>()
        .trim_end()
        .to_string()
}

/// The first hyphen among `tokens` that is no part of a word: one a word's
/// letters do not touch on both sides, as they do in `one-to-one`.
fn stray_hyphen(tokens: &[Token]) -> Option<&Token> {
    let touches = |a: &Token, b: &Token| a.at + a.text.chars().count() == b.at;
    tokens.iter().enumerate().find_map(|(k, t)| {
        if t.text != "-" {
            return None;
        }
        let before = k.checked_sub(1).and_then(|j| tokens.get(j));
        let after = tokens.get(k + 1);
        let worded = |n: &Token| matches!(n.kind, TokenKind::Word | TokenKind::Name);
        let inside = before.is_some_and(|b| worded(b) && touches(b, t))
            && after.is_some_and(|a| worded(a) && touches(t, a));
        // A numeral joined to a word, the 2 of `2-subgroup`, fills an
        // attached slot; a bracket closed against the hyphen is a term put in
        // one, which the attached slot's pattern says it does not take.
        let attached = before.is_some_and(|b| {
            matches!(b.kind, TokenKind::Numeral | TokenKind::Close) && touches(b, t)
        }) && after
            .is_some_and(|a| a.kind == TokenKind::Word && touches(t, a));
        (!inside && !attached).then_some(t)
    })
}

/// The text around a token, for a message pointing at it.
fn near_token(text: &str, token: &Token) -> String {
    let chars: Vec<char> = text.chars().collect();
    let start = token.at.saturating_sub(4);
    let end = (token.at + 5).min(chars.len());
    chars[start..end].iter().collect()
}

/// The readings that went furthest (`Parser::apply`), each with where it
/// ended: nearly always one, or two where the text is ambiguous, so kept
/// inline.
type Winners<'r> = SmallVec<[&'r (Node, usize); 2]>;

/// The sorts of what fills a pattern's holes, to ask its signature about
/// (`Signature::admits`): asked on every try, of a few holes, so kept
/// inline.
type Filled<'s> = SmallVec<[&'s Sort; 4]>;

/// `deg(_)` read by its argument's sort (`GRAMMAR.md`): a polynomial's
/// degree where the argument is said to be a function, as f′ is read off a
/// stem said to be one (`derivative`), and a vertex's degree in its graph
/// otherwise, a vertex being given no sort of its own. Other readings are
/// kept as they are.
fn degree_read(winners: Winners<'_>) -> Winners<'_> {
    let named = |w: &&(Node, usize), name: &str| &*w.0.notation_name() == name;
    let (Some(polynomial), Some(_)) = (
        winners.iter().find(|w| named(w, "polynomial-degree")),
        winners.iter().find(|w| named(w, "degree")),
    ) else {
        return winners;
    };
    let said_function = polynomial
        .0
        .children()
        .first()
        .is_some_and(|arg| arg.sort().is("function"));
    let dropped = if said_function {
        "degree"
    } else {
        "polynomial-degree"
    };
    winners.into_iter().filter(|w| !named(w, dropped)).collect()
}

/// `a or as b`, `a, as b or as c`: the readings a sentence has, for a
/// message saying it has more than one.
fn one_of(readings: &[String]) -> String {
    match readings {
        [] => String::new(),
        [one] => one.clone(),
        [rest @ .., last] => format!("{} or as {last}", rest.join(", as ")),
    }
}

/// Whether the letter is a constant whose notation is `shadowed`: `i`.
fn is_shadowed(letter: &str, g: &Grammar) -> bool {
    g.notations
        .iter()
        .any(|n| n.shadowed && n.parts.first().and_then(Part::literal) == Some(letter))
}

/// The letters a binder of the sentence names that are also a `shadowed`
/// constant's letter.
///
/// A binding notation writes a literal on each side of a hole it binds:
/// `for all _ ∈`, `Σ(_ =`, `{_ ∈`, and `for all _, _ ∈` gives the first name
/// `all` and `,` and the second `,` and `∈`. A name stands in a bound hole
/// where the tokens on its two sides are such a pair, and, where the left
/// one is a comma, the name before the comma stands in one too: so `{i}` and
/// `x, i ∈ S` bind nothing, and `for all s, i ∈ A` binds s and i. Only a
/// shadowed letter is wanted, since any other letter is a name already.
///
/// Parentheses say nothing alone, being a function's at its argument too,
/// `g(e)`: a hole between them, the x of `the function _ on _ with _(_) =`,
/// is told by the literals past them, `with _(_) =` (`Beside`).
///
/// A phrase a define gives binds the letter its node leaves out, the x of
/// `lim(x → a) f(x) = L` and the t of `∫(a to b) f(t) dt`, and is told by the
/// words the phrase writes there (`PhraseLetter`).
fn bound_here(tokens: &[Token], g: &Grammar) -> Vec<Symbol> {
    if !tokens.iter().any(|t| is_shadowed(&t.text, g)) {
        return Vec::new();
    }
    let mut out = bound_names(tokens, g);
    out.retain(|name| is_shadowed(name, g));
    out
}

/// Every name the sentence binds, told as `bound_here` tells a shadowed one.
fn bound_names(tokens: &[Token], g: &Grammar) -> Vec<Symbol> {
    let places = g.binding_places();
    let mut bound = vec![false; tokens.len()];
    let mut out = Vec::new();
    for i in 1..tokens.len() {
        let name = &tokens[i];
        if name.kind != TokenKind::Name || !places.bind_at(tokens, i) {
            continue;
        }
        if tokens[i - 1].text == "," && !(i >= 2 && bound[i - 2]) {
            continue;
        }
        bound[i] = true;
        if !out.contains(&name.text) {
            out.push(name.text);
        }
    }
    out
}

/// Where the notations write the names they bind (`bound_here`).
struct BindingPlaces {
    /// The literals on the two sides of a hole a notation binds, the right
    /// ones by the left.
    beside: IndexMap<String, IndexSet<String>>,
    in_parentheses: Vec<Beside>,
    phrases: Vec<PhraseLetter>,
}

impl BindingPlaces {
    fn read(g: &Grammar) -> BindingPlaces {
        let mut beside: IndexMap<String, IndexSet<String>> = IndexMap::new();
        let mut in_parentheses = Vec::new();
        for n in &g.notations {
            let Some(binds) = &n.binds else { continue };
            let holes = n.parts.iter().enumerate().filter(|(_, p)| p.is_hole());
            for (seen, (k, _)) in holes.enumerate() {
                if k == 0 || !binds.holds(seen, n.holes.len()) {
                    continue;
                }
                let left = n.parts[k - 1].literal();
                let right = n.parts.get(k + 1).and_then(Part::literal);
                match (left, right) {
                    (Some("("), Some(")")) => {
                        in_parentheses.extend(Beside::of(&n.parts, k));
                    }
                    (Some(left), Some(right)) => {
                        beside
                            .entry(left.to_string())
                            .or_default()
                            .insert(right.to_string());
                    }
                    _ => {}
                }
            }
        }
        BindingPlaces {
            beside,
            in_parentheses,
            phrases: g.notations.iter().filter_map(PhraseLetter::of).collect(),
        }
    }

    /// Whether the name at `i`, with a token before it, stands where a
    /// notation binds one.
    fn bind_at(&self, tokens: &[Token], i: usize) -> bool {
        let beside = tokens.get(i + 1).is_some_and(|next| {
            self.beside
                .get(tokens[i - 1].text.as_str())
                .is_some_and(|rights| rights.contains(next.text.as_str()))
        });
        beside
            || self.in_parentheses.iter().any(|b| b.stands_at(tokens, i))
            || self.phrases.iter().any(|p| p.stands_at(tokens, i))
    }
}

/// Where a phrase a define gives writes the letter it binds, by the first of
/// the holes its node leaves out (`Phrase::places`): `lim ( _ →`, and the
/// `d _` of an integral, which ends the phrase, after its `∫ (`.
struct PhraseLetter {
    /// The words the phrase opens with, up to its first hole.
    opening: Vec<String>,
    /// The words just before the letter, back to the hole before it: the
    /// opening again where the letter is the first hole.
    before: Vec<String>,
    /// The word after the letter; None where the phrase ends on it.
    after: Option<String>,
}

impl PhraseLetter {
    fn of(n: &Notation) -> Option<PhraseLetter> {
        let places = n.places.as_ref().filter(|_| n.phrase)?;
        let holes = n.parts.iter().enumerate().filter(|(_, p)| p.is_hole());
        let (_, (at, _)) = holes
            .enumerate()
            .find(|(seen, _)| !places.contains(&(seen + 1)))?;
        let words = |parts: &[Part]| -> Vec<String> {
            let literals = parts.iter().map_while(Part::literal);
            literals.map(String::from).collect()
        };
        let from = n.parts[..at].iter().rposition(Part::is_hole);
        Some(PhraseLetter {
            opening: words(&n.parts),
            before: words(&n.parts[from.map_or(0, |hole| hole + 1)..at]),
            after: n
                .parts
                .get(at + 1)
                .and_then(Part::literal)
                .map(String::from),
        })
    }

    /// Whether the name at `i` stands so.
    fn stands_at(&self, tokens: &[Token], i: usize) -> bool {
        let spells = |at: usize, words: &[String]| {
            tokens.get(at..at + words.len()).is_some_and(|run| {
                run.iter().zip(words).all(|(t, w)| t.text.as_str() == w)
            })
        };
        let Some(from) = i.checked_sub(self.before.len()) else {
            return false;
        };
        let follows = self
            .after
            .as_ref()
            .is_none_or(|w| tokens.get(i + 1).is_some_and(|t| t.text.as_str() == w));
        !self.before.is_empty()
            && follows
            && spells(from, &self.before)
            && (0..=from).any(|at| spells(at, &self.opening))
    }
}

/// The literals past the parentheses around a hole a notation binds, with
/// one name before the first: `with _(_) =`.
struct Beside {
    before: String,
    after: String,
}

impl Beside {
    /// Those of the hole at `k` of `parts`; None where the notation writes
    /// anything else around its parentheses.
    fn of(parts: &[Part], k: usize) -> Option<Beside> {
        if !parts.get(k.checked_sub(2)?)?.is_hole() {
            return None;
        }
        Some(Beside {
            before: parts.get(k.checked_sub(3)?)?.literal()?.to_string(),
            after: parts.get(k + 2)?.literal()?.to_string(),
        })
    }

    /// Whether the name at `i` stands so: `with g(e) =`.
    fn stands_at(&self, tokens: &[Token], i: usize) -> bool {
        let text = |at: Option<usize>| at.and_then(|k| tokens.get(k)).map(|t| t.text);
        text(i.checked_sub(3)).is_some_and(|t| t.as_str() == self.before)
            && text(i.checked_sub(1)).is_some_and(|t| t.as_str() == "(")
            && text(Some(i + 1)).is_some_and(|t| t.as_str() == ")")
            && text(Some(i + 2)).is_some_and(|t| t.as_str() == self.after)
    }
}

/// Whether a sort is a set's: one that says what it holds, or a set, a
/// group's set or a set of sets by its category alone.
fn is_set(sort: &Sort) -> bool {
    sort.held().is_some()
        || matches!(sort.name(), Some("set" | "group-set" | "set-of-sets"))
}

/// The node a pattern built, wrapped in its negation where the pattern is
/// the negation of another, so the folded spelling and the `not` spelling
/// are one tree. The wrapper is named by the pattern, not known here.
fn folded(n: &Notation, node: Node, begin: Option<usize>, end: Option<usize>) -> Node {
    let Some(fold) = n.fold else {
        return node;
    };
    let folded = Node::of(fold, Sort::of("formula"), vec![node]);
    match (begin, end) {
        (Some(from), Some(to)) => folded.spanned(from, to),
        _ => folded,
    }
}

/// What the binders' own `sort` fields say of the names they bind, by the
/// literals beside a bound hole: which literal after one makes the name a
/// part of the set that follows, of that set's sort (`⊆` in `for all _ ⊆ _,
/// _` and `{_ ⊆ _ : _}`), and which literal before one makes the name a set
/// (`sets` in `for all sets _, _`). A literal two binders read otherwise
/// says nothing, as `all` does, which `for all _ ∈ _` and `for all _ ⊆ _`
/// both write before their name. Read once for a grammar
/// (`Grammar::binder_sides`).
struct BinderSides {
    part_of: IndexMap<String, bool>,
    named_set: IndexMap<String, Option<&'static str>>,
}

impl BinderSides {
    fn read(g: &Grammar) -> BinderSides {
        let (part_of, named_set) = sides_of_sorts(g);
        BinderSides { part_of, named_set }
    }
}

/// `BinderSides::part_of` and `named_set`, from the binders' `sort` fields.
fn sides_of_sorts(
    g: &Grammar,
) -> (
    IndexMap<String, bool>,
    IndexMap<String, Option<&'static str>>,
) {
    let mut part_of: IndexMap<String, bool> = IndexMap::new();
    let mut named_set: IndexMap<String, Option<&'static str>> = IndexMap::new();
    for n in &g.notations {
        // A pattern laying out another notation's holes in its own order
        // is read by that notation's field, not by its own.
        let (Some(binds), Some(said), None, None) =
            (&n.binds, &n.sort, &n.places, &n.nests)
        else {
            continue;
        };
        let Built(sig) = signature(said) else {
            continue;
        };
        let mut seen = 0;
        for (k, part) in n.parts.iter().enumerate() {
            if !part.is_hole() {
                continue;
            }
            if binds.holds(seen, n.holes.len()) && k > 0 {
                let category = sig
                    .hole_category(seen)
                    .filter(|c| matches!(*c, "set" | "group-set" | "set-of-sets"));
                if let Some(before) = n.parts[k - 1].literal() {
                    let entry = named_set.entry(before.to_string()).or_insert(category);
                    if *entry != category {
                        *entry = None;
                    }
                }
                let next_is_set = n.parts.get(k + 2).is_some_and(Part::is_hole)
                    && !binds.holds(seen + 1, n.holes.len());
                if let (Some(after), true) =
                    (n.parts.get(k + 1).and_then(Part::literal), next_is_set)
                {
                    let same = category.is_some() && sig.same_sort(seen, seen + 1);
                    let entry = part_of.entry(after.to_string()).or_insert(same);
                    if *entry != same {
                        *entry = false;
                    }
                }
            }
            seen += 1;
        }
    }
    (part_of, named_set)
}

/// A sentence's text and tokens, with where it was written, for reading a
/// term inside it on its own.
struct Sentence<'a> {
    text: &'a str,
    tokens: &'a [Token],
    g: &'a Grammar,
    path: &'a str,
    line: usize,
}

/// The words and symbols that end a set written after `∈` or `⊆` outside
/// any bracket opened after it: the comma or `with` that ends a binder's
/// set, the colon of a set-builder, and the connectives of a formula the
/// membership stands in.
const SET_ENDS: [&str; 9] =
    [",", "with", ":", "such", "and", "or", "if", "then", "for"];

/// Where the set written from `at` ends: at a word of `SET_ENDS` outside
/// every bracket opened after `at`, at a bracket closing one opened before
/// it, or at the end of the sentence.
fn set_end(tokens: &[Token], at: usize) -> usize {
    let mut depth = 0usize;
    for (j, t) in tokens.iter().enumerate().skip(at) {
        match t.text.as_str() {
            "(" | "{" | "[" => depth += 1,
            ")" | "}" | "]" if depth == 0 => return j,
            ")" | "}" | "]" => depth -= 1,
            word if depth == 0 && SET_ENDS.contains(&word) => return j,
            _ => {}
        }
    }
    tokens.len()
}

/// The sort of the set the tokens from `at` write, where it is one name, or
/// a notation of one literal and one hole applied to a name, `𝒫A`, or any
/// other term that reads whole with the sorts known so far, `𝒫{1, …, n}` or
/// `U(k)` with U a function a define gives sets of sets; None where that is
/// not a set's sort, or where the term's reading waits on a sort nothing has
/// given yet.
fn set_written(
    sentence: &Sentence,
    at: usize,
    of_set: &dyn Fn(&str) -> Sort,
    found: &Found,
) -> Result<Option<Sort>, Stop> {
    let (tokens, g) = (sentence.tokens, sentence.g);
    let Some(first) = tokens.get(at) else {
        return Ok(None);
    };
    if first.kind == TokenKind::Name {
        let named = of_set(&first.text);
        if is_set(&named) {
            return Ok(Some(named));
        }
    }
    if let Some(name) = tokens.get(at + 1).filter(|t| t.kind == TokenKind::Name) {
        let sorts = g.notation_sorts();
        let made = g.notations.iter().find_map(|n| {
            let [Part::Lit(lit), Part::Hole] = n.parts.as_slice() else {
                return None;
            };
            if *lit != first.text {
                return None;
            }
            sorts.signature(n.key_id)?.settled(&[&of_set(&name.text)])
        });
        if let Some(made) = made {
            return Ok(Some(made).filter(is_set));
        }
    }
    set_read(sentence, at, found)
}

/// The sorts a sentence is read with, and those `bound_sorts` has found so
/// far for the letters the sentence binds.
struct Found<'a> {
    sorts: &'a Sorts,
    bound: &'a IndexMap<Symbol, Sort>,
}

/// The sort of the term written from `at`, read on its own as far as it
/// reads before where the set ends (`set_end`); None where nothing reads
/// there, or where its reading waits on a sort nothing has given yet.
fn set_read(
    sentence: &Sentence,
    at: usize,
    found: &Found,
) -> Result<Option<Sort>, Stop> {
    set_read_to(sentence, at, set_end(sentence.tokens, at), found)
}

/// `set_read` of the tokens from `at` up to, not including, `end`: the X
/// and Y of `f : X → Y`, which the arrow and not a word ends.
fn set_read_to(
    sentence: &Sentence,
    at: usize,
    end: usize,
    found: &Found,
) -> Result<Option<Sort>, Stop> {
    if end <= at {
        return Ok(None);
    }
    let mut known = found.sorts.clone();
    for (name, sort) in found.bound {
        known.insert(*name, sort.clone());
    }
    let mut p = Parser {
        t: &sentence.tokens[..end],
        g: sentence.g,
        sorts: &known,
        path: sentence.path,
        line: sentence.line,
        src: sentence.text,
        i: at,
        stopped: None,
        refused: None,
        refused_order: false,
        unimported: Vec::new(),
        leaves: SmallVec::new(),
        stood_in_ring: false,
    };
    let read = match p.expression(None, &[]) {
        Ok(read) => read,
        Err(Stop::Waits(_)) => return Ok(None),
        Err(defect) => return Err(defect),
    };
    Ok(read
        .map(|node| sort_in_full(sentence.g, &node))
        .filter(is_set))
}

/// The sort of `node` in full: the one the reading gave it, or where that
/// is only a category, what its notation's `sort` field says it yields,
/// `set of function from α to α` of `the permutations of X`. Where the
/// field leaves a part open, the sorts of what fills the holes settle it
/// (`Signature::settled`): `S ∖ Y` is a set of what S holds, and `{a}` a
/// set of what a is.
pub fn sort_in_full(g: &Grammar, node: &Node) -> Sort {
    if node.sort().full().is_some() {
        return node.sort().clone();
    }
    let yielded = g
        .writing(node.spelling())
        .find(|m| m.wanted.is_none())
        .and_then(|m| m.yields_whole.as_ref())
        .and_then(|whole| Sort::of_whole(whole.clone()))
        .filter(|full| full.name() == node.sort().name());
    let open = yielded
        .as_ref()
        .and_then(Sort::full)
        .is_some_and(Whole::has_open);
    if open {
        if let Some(settled) = settled_by_holes(g, node) {
            return settled;
        }
    }
    yielded.unwrap_or_else(|| node.sort().clone())
}

/// The sort the node's signature yields, from the sorts in full of what
/// fills its holes; None where they leave it open or the node has no
/// signature.
fn settled_by_holes(g: &Grammar, node: &Node) -> Option<Sort> {
    let sorts = g.notation_sorts();
    let signature = sorts.signature(node.notation())?;
    let filled: Vec<Sort> =
        node.children().iter().map(|c| sort_in_full(g, c)).collect();
    let filled: Vec<&Sort> = filled.iter().collect();
    signature
        .settled(&filled)
        .filter(|s| s.name() == node.sort().name())
}

/// The sorts a group gives its letters.
pub(super) struct GroupSorts {
    /// The group's own letter: the set of its elements.
    pub(super) set: Sort,
    /// An element of it, its identity among them.
    pub(super) element: Sort,
}

/// The sorts the group written `group` gives.
pub(super) fn group_sorts(group: Symbol) -> GroupSorts {
    let element = Arc::new(Whole::GroupElement(Some(group)));
    let set = Arc::new(Whole::Set(element.clone()));
    let sort = |whole| Sort::of_whole(whole).unwrap_or_default();
    GroupSorts {
        set: sort(set),
        element: sort(element),
    }
}

/// A group and its identity, as a sentence names the two together.
struct GroupNamed<'t> {
    group: &'t Token,
    identity: &'t Token,
}

/// Each group the tokens name with its identity, `P is a group with operation
/// · and identity e`, `there is a group P with operation · and identity e`
/// and `for all groups P with operation · and identity e`: the letter the
/// words `group` or `groups` stand beside, and the one after `identity`.
fn groups_named(tokens: &[Token]) -> Vec<GroupNamed<'_>> {
    let is = |t: &Token, word: &str| t.text == word;
    let mut out = Vec::new();
    for (at, words) in tokens.windows(6).enumerate() {
        let [with, operation, _, and, word, identity] = words else {
            continue;
        };
        let worded = is(with, "with")
            && is(operation, "operation")
            && is(and, "and")
            && is(word, "identity");
        if !worded {
            continue;
        }
        let group = match &tokens[..at] {
            [.., name, verb, a, group]
                if is(verb, "is") && is(a, "a") && is(group, "group") =>
            {
                name
            }
            [.., group, name] if is(group, "group") || is(group, "groups") => name,
            _ => continue,
        };
        if group.kind == TokenKind::Name && identity.kind == TokenKind::Name {
            out.push(GroupNamed { group, identity });
        }
    }
    out
}

/// The sort of each letter the tokens put in a set that says what it holds,
/// `x ∈ S` or `x ∈ 𝒫A`, or in a coset of one, `x ∈ gH`, or make a part of a
/// set, `S ⊆ A`, or that a binder names right after its words, `there is a
/// polynomial q`, `for all sets X`. Only for letters of no sort already, or
/// that the sentence binds: a bound letter is what its own binder says and
/// not what a line elsewhere calls by the same name, so that in `for all
/// groups K …, for all x ∈ K, x·x = i` the product is K's where a later line
/// takes an x of G. Where the binder does not say what its set holds, the
/// letter's sort elsewhere is kept.
fn bound_sorts(
    sentence: &Sentence,
    sorts: &Sorts,
) -> Result<Vec<(Symbol, Sort)>, Stop> {
    let (tokens, g) = (sentence.tokens, sentence.g);
    let mut out: IndexMap<Symbol, Sort> = IndexMap::new();
    let sort_of = |name: &str| sorts.get(name).cloned().unwrap_or_default();
    let bound_letters = bound_names(tokens, g);
    let settled =
        |name: &Symbol| !bound_letters.contains(name) && !sort_of(name).is_unknown();
    let sides = g.binder_sides();
    for pair in tokens.windows(2) {
        let (word, x) = (&pair[0], &pair[1]);
        if x.kind != TokenKind::Name || settled(&x.text) {
            continue;
        }
        if let Some(Some(category)) = sides.named_set.get(word.text.as_str()) {
            // A group's letter has the set of its own elements
            // (`groups_named`).
            if *category != "group-set" {
                out.entry(x.text).or_insert_with(|| Sort::of(category));
            }
        }
    }
    for GroupNamed { group, identity } in groups_named(tokens) {
        let held = group_sorts(group.text);
        for (name, sort) in [(group, held.set), (identity, held.element)] {
            if !settled(&name.text) {
                out.entry(name.text).or_insert(sort);
            }
        }
    }
    for i in 0..tokens.len().saturating_sub(2) {
        let (x, sign, s) = (&tokens[i], &tokens[i + 1], &tokens[i + 2]);
        if x.kind != TokenKind::Name || settled(&x.text) {
            continue;
        }
        // A letter of the set may be bound earlier in the same sentence, as a
        // is in `for all a ∈ G, for all x ∈ aH`, and has the sort found there.
        let of_set =
            |name: &str| out.get(name).cloned().unwrap_or_else(|| sort_of(name));
        let found = Found { sorts, bound: &out };
        if sides.part_of.get(sign.text.as_str()) == Some(&true) {
            if let Some(set) = set_written(sentence, i + 2, &of_set, &found)? {
                out.entry(x.text).or_insert(set);
            }
            continue;
        }
        if sign.text != "∈" {
            continue;
        }
        // A number system holds numbers, as a `let` line in one says
        // (`sorts::NUMBER_SYSTEMS`), and ℂ does too.
        let numbers = NUMBER_SYSTEMS.contains(&s.text.as_str()) || s.text == "ℂ";
        let mut held = if numbers {
            Some(Sort::of("number"))
        } else if s.kind == TokenKind::Name {
            holds(&of_set(&s.text))
        } else {
            None
        };
        if held.is_none() && !numbers {
            held = set_written(sentence, i + 2, &of_set, &found)?
                .and_then(|set| holds(&set));
        }
        if held.is_none()
            && i + 3 < tokens.len()
            && tokens[i + 3].kind == TokenKind::Name
            && of_set(&s.text).is("group-element")
        {
            held = holds(&of_set(&tokens[i + 3].text));
        }
        if let Some(held) = held {
            // Each name of a list before the `∈` is in the set too:
            // `there are k, m, n ∈ ℕ` makes all three numbers.
            let mut j = i;
            while j >= 2
                && tokens[j - 1].text == ","
                && tokens[j - 2].kind == TokenKind::Name
                && !settled(&tokens[j - 2].text)
            {
                j -= 2;
                out.entry(tokens[j].text).or_insert(held.clone());
            }
            out.entry(x.text).or_insert(held);
        }
    }
    // `f : X → Y`, as "there is f : X → Y with …" binds it: f is a function
    // from what X holds to what Y holds, or a function where they do not say.
    // X and Y may be written as more than a name, `{1, …, n}`: the arrow is
    // the first outside brackets, and the type ends at a `with` or a comma
    // outside them.
    for i in 0..tokens.len().saturating_sub(4) {
        let (f, colon) = (&tokens[i], &tokens[i + 1]);
        // f′ of a function f is its derivative, typed and not named here
        // (`derivative`): `f′ : ℝ → ℝ` says what the derivative is.
        let derivative = f
            .text
            .strip_suffix('′')
            .is_some_and(|stem| sort_of(stem).is("function"));
        if f.kind != TokenKind::Name
            || colon.text != ":"
            || settled(&f.text)
            || derivative
        {
            continue;
        }
        let ends = |t: &Token| t.text == "with" || t.text == ",";
        let mut depth = 0i32;
        let mut arrow = None;
        for (j, t) in tokens.iter().enumerate().skip(i + 2) {
            match t.text.as_str() {
                "(" | "{" | "[" => depth += 1,
                ")" | "}" | "]" => depth -= 1,
                "→" if depth == 0 => {
                    arrow = Some(j);
                    break;
                }
                _ if depth == 0 && ends(t) => break,
                _ => {}
            }
        }
        let Some(arrow) = arrow.filter(|&a| a > i + 2 && a + 1 < tokens.len()) else {
            continue;
        };
        let single = |at: usize, next: Option<&Token>| {
            (tokens[at].kind == TokenKind::Name && next.is_none_or(ends))
                .then(|| tokens[at].text.as_str())
        };
        let from = (arrow == i + 3)
            .then(|| tokens[i + 2].text.as_str())
            .filter(|_| tokens[i + 2].kind == TokenKind::Name);
        let to = single(arrow + 1, tokens.get(arrow + 2));
        let whole = |set: &str| {
            let sort = out.get(set).cloned().unwrap_or_else(|| sort_of(set));
            holds(&sort).and_then(|s| s.full().cloned())
        };
        // A side written out, `{0, …, n − 1}` or `the n × n matrices over
        // ℂ`, by what the set it reads as holds.
        let found = Found { sorts, bound: &out };
        let read_whole = |at: usize, end: usize| -> Result<Option<Whole>, Stop> {
            Ok(set_read_to(sentence, at, end, &found)?
                .and_then(|s| holds(&s))
                .and_then(|s| s.full().cloned()))
        };
        let from = match from.and_then(whole) {
            Some(a) => Some(a),
            None => read_whole(i + 2, arrow)?,
        };
        let to = match to.and_then(whole) {
            Some(b) => Some(b),
            None => read_whole(arrow + 1, type_end(tokens, arrow + 1))?,
        };
        let sort = match (from, to) {
            (Some(a), Some(b)) => {
                Sort::whole(Whole::Function(Arc::new(a), Arc::new(b)))
                    .unwrap_or_default()
            }
            _ => Sort::of("function"),
        };
        out.entry(f.text).or_insert(sort);
    }
    out.retain(|name, sort| {
        let elsewhere = sort_of(name);
        elsewhere.is_unknown()
            || sort.full().is_some()
            || sort.name() != elsewhere.name()
    });
    Ok(out.into_iter().collect())
}

/// Where the Y of `f : X → Y` written from `at` ends: at the first `with`
/// or comma outside the brackets it opens, or at the end of the sentence.
fn type_end(tokens: &[Token], at: usize) -> usize {
    let mut depth = 0i32;
    for (j, t) in tokens.iter().enumerate().skip(at) {
        match t.text.as_str() {
            "(" | "{" | "[" => depth += 1,
            ")" | "}" | "]" => depth -= 1,
            "with" | "," if depth == 0 => return j,
            _ => {}
        }
    }
    tokens.len()
}

/// The place among a pattern's parts of its hole `hole`, counted from 0:
/// where a run of holes that repeats is read again from.
fn run_start(n: &Notation, hole: usize) -> usize {
    n.parts
        .iter()
        .enumerate()
        .filter(|(_, p)| p.fills())
        .nth(hole)
        .map_or(n.parts.len(), |(at, _)| at)
}

/// Whether a notation is tried where the text may write it (`apply`),
/// rather than only where a hole wants it or a power stands for it.
fn tried_alone(n: &Notation) -> bool {
    n.wanted.is_none() && n.instead.is_none()
}

/// The tokens a pattern's hole took: from the token at `from` up to, not
/// including, the one at `to`.
#[derive(Clone, Copy)]
struct TokensTaken {
    from: usize,
    to: usize,
}

/// One sentence being read.
///
/// A notation is recognised by trying it, so most of what is tried does not
/// fit and saying so is not a complaint: `p` in `d divides p, and ...` is a
/// candidate first point of a triangle until the comma rules it out, and a
/// sentence of ordinary words rules out dozens. So not fitting is a value
/// here: no node. Two notations fitting is a defect however it was reached,
/// and that is the error.
///
/// `stopped` keeps the furthest any reading reached and what stood in its
/// way there, which is the reading that got closest to working and the one
/// worth telling a reader about. `refused` keeps the furthest a notation the
/// text writes was turned away by the sort of what stood in one of its
/// holes, which is what to say when a shorter reading leaves tokens over.
struct Parser<'a> {
    t: &'a [Token],
    g: &'a Grammar,
    sorts: &'a Sorts,
    path: &'a str,
    line: usize,
    src: &'a str,
    i: usize,
    stopped: Option<(usize, Stuck<'a>)>,
    refused: Option<(usize, Refusal<'a>)>,
    /// Whether what `refused` says is about the precedence order.
    refused_order: bool,
    /// Each phrase the text writes that was turned away because its file
    /// does not import it, in the order met. Where the sentence does not
    /// read, the first whose term before it fits the phrase's first slot is
    /// said over every other reason, since it is a defect of the text
    /// whatever else was tried (`UnimportedPhrase::fits`).
    unimported: Vec<UnimportedPhrase<'a>>,
    /// The leaf each token reads as, by the token's place, kept the first
    /// time it is made (`leaf`); None for a token not yet reached as one.
    /// Made a slot for every token at the first, and inline where the
    /// sentence is short, as most are.
    leaves: SmallVec<[Option<Node>; 16]>,
    /// Whether the pattern last matched read a part as a ring's element that
    /// is a number or a group's element alone (`ring_reading`).
    stood_in_ring: bool,
}

/// A phrase the text writes after a term, turned away because its file
/// does not import it (`Parser::unimported`).
struct UnimportedPhrase<'a> {
    /// What the sentence is told: the phrase, and the define that gives it.
    why: String,
    /// The term written before the phrase's run.
    before: Node,
    /// The sort the phrase's first slot takes, from its notation record.
    wants: &'a str,
}

impl UnimportedPhrase<'_> {
    /// Whether the term before the run could fill the phrase's first slot:
    /// only then is the text taken to write the phrase. `aᵏ⁺` with a a
    /// number writes no symbol whose slot is a function. A term whose sort
    /// is not known may.
    fn fits(&self) -> bool {
        let sort = self.before.sort();
        sort.is_unknown() || fits(self.wants, sort)
    }
}

/// Why a notation the text writes was turned away (`Parser::refused`).
///
/// A parse turns notations away by the thousand on its way to the reading
/// it takes, and a reason is written out only where a sentence does not
/// read, so the common one is kept as its parts.
enum Refusal<'a> {
    /// What stood before a pattern is not of the sort its first hole takes.
    Sort {
        /// The letter that stood there, or None for anything longer.
        letter: Option<Symbol>,
        sort: Sort,
        pattern: &'a str,
        /// The categories the hole takes, of each notation written so.
        wants: Vec<&'a str>,
    },
    /// A reason already written out.
    Said(String),
}

impl Refusal<'_> {
    fn said(&self) -> String {
        match self {
            Refusal::Sort {
                letter,
                sort,
                pattern,
                wants,
            } => {
                let what = match letter {
                    Some(letter) => letter.to_string(),
                    None => format!("what stands before `{pattern}`"),
                };
                if sort.is("function") && wants.contains(&"number") {
                    if let Some(why) =
                        function_as_number(pattern, &what, letter.is_some())
                    {
                        return why;
                    }
                }
                let wanted: Vec<String> =
                    wants.iter().map(|w| describe_category(w)).collect();
                format!(
                    "{what} is {}, and `{pattern}` wants {}",
                    sort.describe(),
                    wanted.join(" or ")
                )
            }
            Refusal::Said(why) => why.clone(),
        }
    }
}

/// What an order or equality sign after an inequality does with it
/// (`Parser::chained`).
enum Chained<'a> {
    /// The sign goes the inequality's way: the chain goes on by `by`, the
    /// order pattern the sign writes, from `middle`, the term the
    /// inequality ends on.
    On { middle: Node, by: &'a Notation },
    /// The sign goes the other way, or is `=` or `≠`: the text says
    /// nothing of the first term against the last.
    Turned {
        /// How the inequality is written.
        last: Spelling,
        /// The sign after it.
        sign: Symbol,
    },
}

/// Why a phrase opening on a word may not stand where it was read
/// (`Parser::phrase_unordered`).
enum Unordered {
    /// The notation around it binds tighter.
    Looser,
    /// The precedence order leaves the two unrelated, as it leaves a phrase
    /// and `not`: what to say.
    Unrelated(String),
}

/// Which way an inequality goes: `<` and `≤` up, `>` and `≥` down.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Way {
    Up,
    Down,
}

impl Way {
    /// The way an order node written `spelling` goes; None for any other.
    fn of(spelling: Spelling) -> Option<Way> {
        match spelling {
            LESS | AT_MOST => Some(Way::Up),
            GREATER | AT_LEAST => Some(Way::Down),
            _ => None,
        }
    }
}

/// Why the reading that got furthest stopped where it did
/// (`Parser::stopped`).
///
/// Readings stop by the thousand on the way to the one a parse takes, and
/// a reason is written out only where a sentence does not read, so the
/// common ones are kept as their parts.
enum Stuck<'a> {
    /// The text ended where a pattern wanted its next token. Any other
    /// reason at the same place is said over it, as `_ = _ = _` runs out
    /// where `for all η > 0, η = η` has a reason of its own to give.
    RanOut,
    /// The token at a pattern's literal is another.
    Unmatched {
        /// The name of the notation whose literal it is.
        notation: &'a str,
        /// The token the text writes there.
        token: &'a str,
    },
    /// A reason already written out.
    Said(String),
}

impl Stuck<'_> {
    /// The reason in words, of a reading of `src`; None where there is none
    /// to give.
    fn said(&self, src: &str) -> Option<String> {
        match self {
            Stuck::RanOut => Some(format!("{} ends early", repr(src))),
            Stuck::Unmatched { notation, token } => Some(format!(
                "{notation} does not fit at {} in {}",
                repr(token),
                repr(src)
            )),
            Stuck::Said(message) if message.is_empty() => None,
            Stuck::Said(message) => Some(message.clone()),
        }
    }
}

/// A reading, no reading, or why there is none to give.
type Reading = Result<Option<Node>, Stop>;

/// Why a reading stops short of a tree.
enum Stop {
    /// The text is wrong whatever its letters are: a defect.
    Defect(Problem),
    /// No reading takes the text whole, for the reason said: tokens left
    /// over, or a reading turned away. Of the page's text a defect; of a
    /// tree a tool printed and reads back, the answer that the page does
    /// not write the tree as itself (`page::read_back`).
    Unread(Problem),
    /// The text reads several ways, and what would tell them apart is the
    /// sort of a letter nothing has given one yet. Where the sorts are
    /// still being found (`sorts::infer`) that is the ordinary course of a
    /// run; where they are settled, it is a defect (`Sentence::read`).
    Waits(Decline),
}

impl From<Problem> for Stop {
    fn from(p: Problem) -> Stop {
        Stop::Defect(p)
    }
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<&Token> {
        self.t.get(self.i)
    }

    /// `peek` for as long as the tokens live, so that what a message says
    /// of the token may be said after the parser is borrowed again.
    /// Whether the token here is a raised numeral standing before √, which
    /// makes it a root's index.
    fn indexes_a_root(&self) -> bool {
        self.t.get(self.i + 1).is_some_and(|t| t.text == ROOT_SIGN)
    }

    /// Whether the tokens from here on are `run`, a pattern's literals.
    fn writes_run(&self, run: &[Symbol]) -> bool {
        !run.is_empty()
            && run
                .iter()
                .enumerate()
                .all(|(j, lit)| self.t.get(self.i + j).is_some_and(|t| t.text == *lit))
    }

    /// Whether a notation in scope writes the word `word`: a phrase whose
    /// file is not defined or imported here writes nothing.
    fn writes_in_scope(&self, word: &str) -> bool {
        self.g.notations.iter().any(|n| {
            (!n.phrase || self.sorts.phrase_in_scope(&n.name))
                && n.parts.iter().any(|part| part.literal() == Some(word))
        })
    }

    fn here(&self) -> Option<&'a Token> {
        self.t.get(self.i)
    }

    /// The sentence's text from token `from` up to token `to`, as written.
    fn written(&self, from: usize, to: usize) -> String {
        let (Some(first), Some(last)) = (
            self.t.get(from),
            to.checked_sub(1).and_then(|l| self.t.get(l)),
        ) else {
            return String::new();
        };
        let end = last.at + last.text.chars().count();
        self.src
            .chars()
            .skip(first.at)
            .take(end.saturating_sub(first.at))
            .collect()
    }

    /// What to say where `what`, an element of a group, is turned away from
    /// an operation written as a ring's is, `1 + x`, and no line names the
    /// ring that would read it (`Sorts::rings`); None anywhere else.
    fn ring_unnamed(&self, n: &Notation, what: &str, sort: &Sort) -> Option<String> {
        let Some(Whole::GroupElement(Some(group))) = sort.full() else {
            return None;
        };
        let of_a_ring = self
            .g
            .notations
            .iter()
            .any(|m| m.pattern == n.pattern && m.yields == RING_ELEMENT);
        (of_a_ring && !self.sorts.rings.contains(group)).then(|| {
            format!(
                "{what} is an element of the group {group}, and `{}` beside a number takes one only in a ring the page names: write 𝔽₂[{group}] on this line or a line above, as in `let u ∈ 𝔽₂[{group}]`",
                n.pattern
            )
        })
    }

    /// Whether a notation written as `n` is, of another sort, takes `sort`
    /// in hole `hole`: then that notation is the one the text means, `k +
    /// 1` of numbers and not of matrices, and whatever stops its reading is
    /// what to say, not that `n` wants another sort there.
    fn alike_takes(&self, n: &Notation, hole: usize, sort: &Sort) -> bool {
        self.g.notations.iter().any(|other| {
            other.pattern == n.pattern
                && other.holes.get(hole).is_some_and(|w| fits(w, sort))
        })
    }

    /// The categories hole `hole` takes in each notation written as `n` is,
    /// each once, in the order the notations are declared; a ring's only
    /// where the page names one.
    fn alike_wants(&self, n: &Notation, hole: usize) -> Vec<&'a str> {
        let mut out: Vec<&'a str> = Vec::new();
        for other in &self.g.notations {
            let unnamed = other.yields == RING_ELEMENT && self.sorts.rings.is_empty();
            if other.pattern != n.pattern || unnamed {
                continue;
            }
            if let Some(w) = other.holes.get(hole) {
                if !out.contains(&w.as_str()) {
                    out.push(w.as_str());
                }
            }
        }
        out
    }

    /// Keep the furthest place a notation the text writes was turned away by
    /// the sort of what stood in a hole, and why.
    fn refuse(&mut self, at: usize, why: Refusal<'a>) {
        if self.refused.as_ref().is_none_or(|(was, _)| at > *was) {
            self.refused = Some((at, why));
            self.refused_order = false;
        }
    }

    /// `refuse`, for two notations the precedence order leaves unrelated:
    /// at the same point it is said over a sort refused inside one of the
    /// readings tried, since it is about the text as written, and not over
    /// another such, since the first found is the innermost pair.
    fn refuse_order(&mut self, at: usize, why: Refusal<'a>) {
        let over = match &self.refused {
            None => true,
            Some((was, _)) => at > *was || (at == *was && !self.refused_order),
        };
        if over {
            self.refused = Some((at, why));
            self.refused_order = true;
        }
    }

    /// No reading here, and why: `message` is written only where this
    /// reading got further than any before it, the one `why` would say, and
    /// a parse tries and drops many readings on its way to the one it takes.
    fn no(&mut self, message: impl FnOnce() -> String) -> Reading {
        self.stuck(|| Stuck::Said(message()))
    }

    /// `no`, for a reason kept as its parts (`Stuck`).
    fn stuck(&mut self, why: impl FnOnce() -> Stuck<'a>) -> Reading {
        let over = match &self.stopped {
            None => true,
            Some((at, was)) => {
                self.i > *at || (self.i == *at && matches!(was, Stuck::RanOut))
            }
        };
        if over {
            self.stopped = Some((self.i, why()));
        }
        Ok(None)
    }

    /// `no`, where the text ended before a pattern's next token: said only
    /// where no reading got as far.
    fn ran_out(&mut self) -> Reading {
        let further = match &self.stopped {
            None => true,
            Some((at, _)) => self.i > *at,
        };
        if further {
            self.stopped = Some((self.i, Stuck::RanOut));
        }
        Ok(None)
    }

    /// What to say about a sentence no reading fitted.
    fn why(&self) -> String {
        self.stopped
            .as_ref()
            .and_then(|(_, why)| why.said(self.src))
            .unwrap_or_else(|| format!("nothing reads {}", repr(self.src)))
    }

    /// Parse a primary, then extend it with any notation whose first hole it
    /// can fill, so long as that notation binds tighter than `outer`, the
    /// notation whose right-edge hole this expression fills.
    ///
    /// `stop` is the run of literals that closes an interior hole. Without it
    /// the hole runs past its own delimiter: the set in `for all s ∈ S, d ≤ s`
    /// would swallow the comma and try to be the first point of a triangle.
    /// It is the whole run and not its first literal, since the first may
    /// stand inside the hole as well: the bracket of `(mod n)` is also the
    /// bracket of f(x) in `a ≡ f(x) (mod n)`.
    fn expression(&mut self, outer: Option<&Notation>, stop: &[Symbol]) -> Reading {
        self.expression_until(outer, &[stop])
    }

    /// `expression`, closed by whichever of several runs of literals comes
    /// first: the last hole of a run that repeats ends where the pattern
    /// goes on and where the run's separator stands, `to` and `,` of `B` in
    /// `x ∈ A, y ∈ B, z ∈ C to e`.
    fn expression_until(
        &mut self,
        outer: Option<&Notation>,
        stops: &[&[Symbol]],
    ) -> Reading {
        let Some(mut left) = self.primary()? else {
            return Ok(None);
        };
        match outer.and_then(|outer| self.phrase_unordered(&left, outer)) {
            None => {}
            Some(Unordered::Looser) => return Ok(None),
            // Said both as why no reading takes the sentence, where the
            // outer notation opens it, and as why a shorter reading stops
            // short.
            Some(Unordered::Unrelated(why)) => {
                self.refuse_order(self.i, Refusal::Said(why.clone()));
                return self.stuck(|| Stuck::Said(why));
            }
        }
        loop {
            let closed = stops.iter().any(|stop| {
                !stop.is_empty()
                    && stop.len() <= self.t.len() - self.i
                    && stop
                        .iter()
                        .zip(&self.t[self.i..])
                        .all(|(lit, tok)| tok.text == *lit)
            });
            if closed {
                return Ok(Some(left));
            }
            match self.extend(&left, outer)? {
                None => return Ok(Some(left)),
                Some(next) => left = next,
            }
        }
    }

    /// Whether `left`, read as a primary in the last hole of `outer`, is a
    /// phrase a define gives that opens on a word, as `lim(x → a) f(x) = L`
    /// does, and whose level does not bind tighter than `outer`'s. Such a
    /// phrase is held by precedence as one opening on a hole is (`extend`):
    /// `not lim(x → c) g(x) = M` is refused as `not n is odd` is, and the
    /// brackets say where the negation stops.
    fn phrase_unordered(&self, left: &Node, outer: &Notation) -> Option<Unordered> {
        if left.grouped() {
            return None;
        }
        let g = self.g;
        let phrase = g
            .notations
            .iter()
            .find(|n| n.phrase && n.record_id == left.notation())?;
        let opening = phrase.parts.first().and_then(Part::literal)?;
        if phrase.level.is_empty() {
            return None;
        }
        let order = binds_tighter(&g.tighter, &phrase.level, &outer.level);
        if order == Tighter::Yes {
            return None;
        }
        let unrelated = order == Tighter::Incomparable
            && phrase.level != outer.level
            && !outer.level.is_empty();
        if !unrelated {
            return Some(Unordered::Looser);
        }
        Some(Unordered::Unrelated(format!(
            "`{}` and `{opening}` are not ordered against each other, so which is inside the other is written with brackets",
            first_words(outer)
        )))
    }

    fn primary(&mut self) -> Reading {
        let Some(tok) = self.peek().cloned() else {
            let src = self.src;
            return self.no(|| format!("{} ends early", repr(src)));
        };
        if tok.kind == TokenKind::Open {
            // A notation may open with a bracket, as the open interval (a, b)
            // does, and is tried as one opening with a name is: what none
            // reads is a bracketed group. The interval's two holes and its
            // comma are what tell it from a group, so `(P, Q, R are
            // collinear)` is still the group it always was.
            let g = self.g;
            let opening: SmallVec<[&Notation; 8]> = g
                .notations
                .iter()
                .filter(|n| {
                    n.parts.first().and_then(Part::literal) == Some(tok.text.as_str())
                        && (!n.phrase || self.sorts.phrase_in_scope(&n.name))
                })
                .collect();
            if !opening.is_empty() {
                if let Some(found) = self.apply(&opening, None)? {
                    return Ok(Some(found));
                }
            }
            self.i += 1;
            let Some(inner) = self.expression(None, &[])? else {
                return Ok(None);
            };
            let Some(close) =
                self.peek().filter(|t| t.kind == TokenKind::Close).cloned()
            else {
                let src = self.src;
                return self.no(|| format!("unclosed bracket in {}", repr(src)));
            };
            self.i += 1;
            // The brackets are part of what was written, and what extends
            // the group starts at the first of them.
            let inner = inner
                .spanned(tok.at, close.at + close.text.chars().count())
                .in_brackets();
            return Ok(Some(inner));
        }
        // A notation may open with a literal that is also a name, as the two
        // sum functions do with S and G. Try those as well as the bare name
        // and take whichever reaches further.
        // A notation that is `shadowed` gives way to a name the text
        // introduces under the same letter, as a reader takes an i a line
        // introduces for that i and not the imaginary unit.
        let g = self.g;
        let introduced =
            tok.kind == TokenKind::Name && self.sorts.introduces(&tok.text);
        // A raised numeral opens a pattern that starts with one: a root's
        // index, the 5 of ⁵√x.
        let raised = tok.kind == TokenKind::Raised;
        // Kept inline, as `extend`'s are: few notations open with one token.
        // A phrase a define gives opens a term only where its file defines
        // it or imports it, as one a hole opens does (`extend`).
        let cands: SmallVec<[&Notation; 8]> = g
            .notations
            .iter()
            .filter(|n| {
                let opens = if raised {
                    matches!(n.parts.first(), Some(Part::Raised))
                } else {
                    n.parts.first().and_then(Part::literal) == Some(tok.text.as_str())
                };
                opens
                    && !(introduced && n.shadowed)
                    && (!n.phrase || self.sorts.phrase_in_scope(&n.name))
            })
            .collect();
        if tok.kind == TokenKind::Name {
            if let Some(found) = self.derivative(&tok.text, tok.at)? {
                self.i += 1;
                return Ok(Some(found));
            }
        }
        if tok.kind == TokenKind::Name || tok.kind == TokenKind::Numeral {
            let leaf = self.leaf(&tok)?;
            if cands.is_empty() {
                self.i += 1;
                return Ok(Some(leaf));
            }
            if let Some(found) = self.apply(&cands, None)? {
                return Ok(Some(found));
            }
            self.i += 1;
            return Ok(Some(leaf));
        }
        self.apply(&cands, None)
    }

    /// The name or numeral the token at `i` is, `tok`.
    ///
    /// A parse reaches a token once for every notation it tries there, and
    /// the leaf is the same each time, being made from the token and the
    /// sorts alone; it is made the first time and kept (`leaves`).
    fn leaf(&mut self, tok: &Token) -> Result<Node, Stop> {
        if let Some(Some(leaf)) = self.leaves.get(self.i) {
            return Ok(leaf.clone());
        }
        let leaf = self.made_leaf(tok)?;
        if self.leaves.is_empty() {
            self.leaves.resize(self.t.len(), None);
        }
        self.leaves[self.i] = Some(leaf.clone());
        Ok(leaf)
    }

    /// `leaf`, made.
    fn made_leaf(&self, tok: &Token) -> Result<Node, Stop> {
        let leaf = if tok.kind == TokenKind::Name {
            // A name the theorem does not introduce that its file imports
            // from the library has the library function's sort; one the
            // theorem introduces, as C a point or a set, is the theorem's,
            // whether its sort is settled or not.
            let own = self.sorts.introduces(&tok.text);
            let library = || {
                (!own && self.sorts.imported.contains(tok.text.as_str()))
                    .then(|| self.g.function_sorts.get(tok.text.as_str()))
                    .flatten()
            };
            // Applied without the import, it is a defect of the file's,
            // however else the letters might be read.
            let applied = self
                .t
                .get(self.i + 1)
                .is_some_and(|t| t.kind == TokenKind::Open);
            if let Some(f) = self.g.functions.get(tok.text.as_str()) {
                if applied && !own && !self.sorts.imported.contains(tok.text.as_str()) {
                    return Err(Stop::Defect(Problem::new(
                            self.path,
                            self.line,
                            format!(
                                "{} is the library's function {}, and this file does not import it: write `{}`",
                                tok.text,
                                f.cited(),
                                f.import()
                            ),
                        )));
                }
            }
            let sort = self
                .sorts
                .get(tok.text.as_str())
                .or_else(library)
                .cloned()
                .unwrap_or_else(Sort::unknown);
            Node::name(sort, &tok.text)
        } else {
            Node::numeral(&tok.text)
        };
        Ok(leaf.spanned(tok.at, tok.at + tok.text.chars().count()))
    }

    /// The sort a name has where something says it: the theorem, or the
    /// library function the file imports under that name.
    fn said_sort(&self, text: &str) -> Option<Sort> {
        let own = self.sorts.introduces(text);
        self.sorts
            .get(text)
            .or_else(|| {
                (!own && self.sorts.imported.contains(text))
                    .then(|| self.g.function_sorts.get(text))
                    .flatten()
            })
            .filter(|s| !s.is_unknown() && !s.is_unsorted())
            .cloned()
    }

    /// What a primed name stands for where its stem names a function: the
    /// derivative of that function, `f′`, and of that derivative, `f′′`. A
    /// prime is part of a name to the lexer, so c′ and P′ are names, and
    /// what decides is the sort of the stem. A primed name declared beside a
    /// function of its stem is a defect, since a reader takes it for the
    /// derivative. None where the name is a name like any other.
    fn derivative(&self, text: &str, at: usize) -> Checked<Option<Node>> {
        let Some(stem) = text.strip_suffix('′') else {
            return Ok(None);
        };
        // The notation writing `_′`: the database's, or a symbol define's
        // where its file defines it above or imports it.
        let Some(n) = self.g.notations.iter().find(|n| {
            n.pattern == DERIVATIVE_PATTERN
                && (!n.phrase || self.sorts.phrase_in_scope(&n.name))
        }) else {
            return Ok(None);
        };
        let inner = match self.derivative(stem, at)? {
            Some(node) => node,
            None => match self.said_sort(stem) {
                Some(sort) => Node::name(sort, stem),
                None => return Ok(None),
            },
        };
        if inner.sort().is_unknown() || !fits(&n.holes[0], inner.sort()) {
            return Ok(None);
        }
        if self.said_sort(text).is_some() {
            return Err(Problem::new(
                self.path,
                self.line,
                format!(
                    "{text} is how the derivative of the function {stem} is written, so it cannot name anything else: call it {stem}₁"
                ),
            ));
        }
        // f′ is a function of the kind f is, so f′(x) is a number where f(x)
        // is one, as |f′(x)| asks to be read.
        let sort = if inner.sort().is("function") && !inner.sort().is_unknown() {
            inner.sort().clone()
        } else {
            Sort::of(&n.yields)
        };
        let node = Node::of(n.spelling(), sort, vec![inner])
            .spanned(at, at + text.chars().count());
        Ok(Some(node))
    }

    /// The precedence level of the notation a node was built by, where it
    /// declares one; a name, a numeral and a closed pattern have none.
    fn level_of(&self, node: &Node) -> Option<&'a str> {
        self.g
            .notations
            .iter()
            .find(|n| n.record_id == node.notation())
            .map(|n| n.level.as_str())
            .filter(|level| !level.is_empty())
    }

    /// The pattern the text wrote `node` with, of those that build its
    /// notation: `for some` of "x < y for some x ∈ A", which is stored as
    /// the "there is" it spells. The record the node is stored under where
    /// the text shows no other.
    fn written_as(&self, node: &Node) -> Option<&'a Notation> {
        let notations = &self.g.notations;
        let of_text = node.span().and_then(|span| {
            let tokens: Vec<&str> = self
                .t
                .iter()
                .filter(|t| (span.from..span.to).contains(&t.at))
                .map(|t| t.text.as_str())
                .collect();
            notations.iter().find(|n| {
                let words: Vec<&str> = n
                    .parts
                    .iter()
                    .skip_while(|p| p.is_hole())
                    .map_while(Part::literal)
                    .collect();
                let opens_on_hole = n.parts.first().is_some_and(Part::is_hole);
                n.key_id == node.notation()
                    && !words.is_empty()
                    && match opens_on_hole {
                        true => tokens.windows(words.len()).skip(1).any(|w| w == words),
                        false => tokens.starts_with(&words),
                    }
            })
        });
        of_text.or_else(|| notations.iter().find(|n| n.record_id == node.notation()))
    }

    /// What the token `tok` after `left` does to the inequality `left` ends
    /// on (`GRAMMAR.md`, "A chain of inequalities"): `left` an inequality
    /// not in brackets, or a chain read so far, whose last conjunct is one
    /// (`last_inequality`). None where `left` ends on no inequality, or `tok`
    /// is no sign of order or equality.
    fn chained(&self, left: &Node, tok: &Token) -> Option<Chained<'a>> {
        let last = self.last_inequality(left)?;
        let way = Way::of(last.spelling())?;
        let sign = tok.text.as_str();
        let written_by = |record: NotationId| {
            self.g.notations.iter().find(|n| {
                n.record_id == record
                    && n.parts.get(1).and_then(Part::literal) == Some(sign)
            })
        };
        if let Some(by) = written_by(ORDER) {
            if Way::of(by.spelling()) == Some(way) {
                let middle = last.children().get(1)?.clone();
                return Some(Chained::On { middle, by });
            }
            return Some(Chained::Turned {
                last: last.spelling(),
                sign: tok.text,
            });
        }
        written_by(EQUALITY).map(|_| Chained::Turned {
            last: last.spelling(),
            sign: tok.text,
        })
    }

    /// The inequality `left` ends on: `left` itself, or the last conjunct
    /// of a run of `and`s, neither in brackets, which closes it. The run is
    /// a chain read so far, `a ≤ x < b` before `≤ c`: an `and` written out
    /// takes the inequality after it into its last hole, where the chain is
    /// read whole before the run sees the sign.
    fn last_inequality<'n>(&self, left: &'n Node) -> Option<&'n Node> {
        if left.grouped() {
            return None;
        }
        if left.notation() == ORDER {
            return Some(left);
        }
        let conjunction = self.conjunction()?;
        let [_, last] = left.children() else {
            return None;
        };
        (self.level_of(left) == Some(conjunction.level.as_str())
            && !last.grouped()
            && last.notation() == ORDER)
            .then_some(last)
    }

    /// The notation of `and`, which a chain of inequalities builds.
    fn conjunction(&self) -> Option<&'a Notation> {
        self.g.notations.iter().find(|n| n.spelling() == AND)
    }

    /// The chain `left` and the order sign after it make, as `chained` read
    /// them, where `outer` is the notation whose last hole `left` fills.
    ///
    /// The chain is the `and` of `left` and the inequality from its last
    /// term on, so `a ≤ x < b ≤ c` goes on from the left as written-out
    /// `and`s do. The chain is closed wherever it stands, as a bracketed
    /// group is: `P and 0 < x < 1` is the tree of `P and (0 < x and x < 1)`.
    /// Under `not` it is written in brackets, since `not 0 < x < 1` could
    /// deny the first inequality or the chain.
    fn chain(
        &mut self,
        left: &Node,
        chained: Chained<'a>,
        outer: Option<&Notation>,
    ) -> Reading {
        let at = self.i + 1;
        let (middle, by) = match chained {
            Chained::On { middle, by } => (middle, by),
            Chained::Turned { last, sign } => {
                let why = format!(
                    "`{sign}` after `{}` turns the chain: inequalities chain going one way, `<` and `≤` together or `>` and `≥` together, and equations chain with `=` alone",
                    last.text()
                );
                self.refuse_order(at, Refusal::Said(why));
                return Ok(None);
            }
        };
        if outer.is_some_and(|outer| outer.record_id == LOGICAL_NOT) {
            let why = "a chain of inequalities is an `and`, and under `not` it is written in brackets, as `not (0 < x < 1)`";
            self.refuse_order(at, Refusal::Said(why.to_string()));
            return Ok(None);
        }
        let start = self.i;
        let Some(link) = self.match_pattern(by, Some(&middle))? else {
            self.i = start;
            return Ok(None);
        };
        let joined = page::made(self.g, AND, vec![left.clone(), link.clone()]);
        Ok(Some(match (left.span(), link.span()) {
            (Some(from), Some(to)) => joined.spanned(from.from, to.to),
            _ => joined,
        }))
    }

    /// Notations whose pattern opens with a hole, which `left` fills.
    fn extend(&mut self, left: &Node, outer: Option<&Notation>) -> Reading {
        let Some(tok) = self.peek().cloned() else {
            return Ok(None);
        };
        if tok.kind == TokenKind::Close {
            return Ok(None);
        }
        // An order sign after an inequality chains it, `0 < x ≤ 1`, and no
        // notation takes an inequality before an order sign.
        if let Some(chained) = self.chained(left, &tok) {
            return self.chain(left, chained, outer);
        }
        let g = self.g;
        // Kept inline: this is asked after every term read, and a few
        // notations at most continue one with the token that follows.
        let mut cands: SmallVec<[&Notation; 8]> = SmallVec::new();
        for n in &g.notations {
            if n.parts.len() < 2 || !n.parts[0].is_hole() {
                continue;
            }
            // A phrase a define gives is written only where its file defines
            // it or imports it; where the text writes it anyway, say which.
            if n.phrase && !self.sorts.phrase_in_scope(&n.name) {
                let run = n.following();
                if self.writes_run(run) {
                    // A phrase is named by its words; a symbol, whose run is
                    // signs, by its whole pattern, `_^(_)` and not `^ (`.
                    let worded = run.iter().any(|w| w.chars().all(char::is_alphabetic));
                    let shown = if worded {
                        run.join(" ")
                    } else {
                        n.pattern.clone()
                    };
                    self.unimported.push(UnimportedPhrase {
                        why: format!(
                            "`{shown}` is the phrase {} defines, which this file does not import",
                            n.name
                        ),
                        before: left.clone(),
                        wants: n.holes.first().map_or("", String::as_str),
                    });
                }
                continue;
            }
            // A pattern whose second part is also a hole has no token to
            // recognise it by: juxtaposition. It is a candidate whenever what
            // follows could begin a term.
            match &n.parts[1] {
                Part::Hole => {
                    if !matches!(
                        tok.kind,
                        TokenKind::Name | TokenKind::Numeral | TokenKind::Open
                    ) {
                        continue;
                    }
                    // Juxtaposition never joins two bare names. That
                    // restriction is what makes a run of letters decidable at
                    // all, since `and` would otherwise read as a product of
                    // three variables the corpus uses. It leaves `2k` and
                    // `k(k + 1)`, which are the only shapes the corpus writes.
                    // The one pair of letters it does join is a group element
                    // beside a group's set, `gH`, the coset: the sorts say so,
                    // and "and" has none.
                    if tok.kind == TokenKind::Name
                        && left.is_name()
                        && !(left.sort().is("group-element")
                            && self
                                .sorts
                                .get(tok.text.as_str())
                                .is_some_and(|s| s.is("group-set"))
                            && n.holes.len() >= 2
                            && n.holes[0] == "group-element"
                            && n.holes[1] == "group-set")
                    {
                        continue;
                    }
                }
                // A raised numeral before √ is the root's index and never an
                // exponent: ⁵√x is the fifth root, and 2·⁵√x writes its dot.
                Part::Raised => {
                    if tok.kind != TokenKind::Raised || self.indexes_a_root() {
                        continue;
                    }
                }
                Part::Lit(lit) => {
                    if *lit != tok.text {
                        continue;
                    }
                }
            }
            // The n-th derivative is read off a stem something says is a
            // function, as f′ is (`derivative`): a stem nothing sorts is a
            // power's base, as (a^(p − 2)) is where a is not yet said. Its
            // index is raised in brackets: fⁿ is a power of a function.
            if n.pattern == NTH_DERIVATIVE_PATTERN
                && (left.sort().is_unknown()
                    || left.sort().is_unsorted()
                    || raised_without_brackets(self.src, tok.at))
            {
                continue;
            }
            let want = n.holes.first().map_or("", String::as_str);
            // A binder whose bound letter stands first, `x ∈ A ↦ e`, binds
            // the name before it, whatever that name was read as so far.
            let binds_first = left.is_name()
                && n.binds.as_ref().is_some_and(|b| b.holds(0, n.holes.len()));
            // What stands before is read as the hole wants it where its
            // pattern has such a reading (`wanted_reading`), as `(0, 1) ⊆ ℝ`
            // reads the interval.
            if !binds_first
                && !fits(want, left.sort())
                && self.wanted_reading(left, want).is_none()
            {
                // The tokens after it are the pattern's own, so the text
                // writes this notation and only the sort of what stands
                // before it turns it away: say so, in case nothing reads.
                // A raised numeral after a function, f², writes a power of
                // it as f^2 does, and after a ring's element, u², of that.
                let raised_after = (left.sort().is("function")
                    || left.sort().is(RING_ELEMENT))
                    && matches!(n.parts.get(1), Some(Part::Raised));
                if (self.writes_run(n.following()) || raised_after)
                    && !self.alike_takes(n, 0, left.sort())
                {
                    let what = match left.is_name() {
                        true => left.text().to_string(),
                        false => format!("what stands before `{}`", n.pattern),
                    };
                    let why = match self.ring_unnamed(n, &what, left.sort()) {
                        Some(why) => Refusal::Said(why),
                        None => Refusal::Sort {
                            letter: left.is_name().then_some(left.text()),
                            sort: left.sort().clone(),
                            pattern: &n.pattern,
                            wants: self.alike_wants(n, 0),
                        },
                    };
                    let past = match raised_after {
                        true => 1,
                        false => n.following().len(),
                    };
                    self.refuse(self.i + past, why);
                }
                continue;
            }
            if unsaid_function(n, want, left.sort()) {
                continue;
            }
            // A pattern that ends in a token and declares no level is closed:
            // it competes for nothing that follows and nests anywhere, as
            // `f(x)` and `|x|` do. A pattern that declares a level takes part
            // in precedence wherever it stands, even when a token closes it,
            // or `√2 is irrational` reads as the root of `2 is irrational`.
            // A notation declared `assoc right` nests in its own last hole,
            // so `a ^ b ^ c` is a ^ (b ^ c).
            if let Some(outer) = outer {
                let competes =
                    n.parts[n.parts.len() - 1].is_hole() || !n.level.is_empty();
                let nests =
                    n.level == outer.level && n.assoc.as_deref() == Some("right");
                let order = binds_tighter(&g.tighter, &n.level, &outer.level);
                if competes && !nests && order != Tighter::Yes {
                    // Two levels the order leaves unrelated, and the text
                    // writes this pattern's tokens here: only the order
                    // turns it away, as `P = M or P is between A and M`.
                    // Each is named by the words the text wrote for it, as
                    // where the looser notation stands to the left.
                    let run = n.following();
                    if order == Tighter::Incomparable
                        && n.level != outer.level
                        && !n.level.is_empty()
                        && !outer.level.is_empty()
                        && self.writes_run(run)
                    {
                        let why = format!(
                            "`{}` and `{}` are not ordered against each other, so which is inside the other is written with brackets",
                            first_words(outer),
                            run.join(" ")
                        );
                        self.refuse_order(self.i + run.len(), Refusal::Said(why));
                    }
                    continue;
                }
            }
            // What stands to the left is this notation's operand only where
            // it binds tighter, or is the same level chained as `assoc left`
            // says. Levels unrelated in the precedence order need brackets
            // whichever side each stands on, so `P and Q or R` has no
            // reading; a bracketed group is closed and extends at any level.
            if !n.level.is_empty() && !left.grouped() {
                if let Some(level) = self.level_of(left) {
                    let chains = level == n.level && n.assoc.as_deref() == Some("left");
                    if !chains
                        && binds_tighter(&g.tighter, level, &n.level) != Tighter::Yes
                    {
                        // The pattern's own tokens follow, so the text writes
                        // it and only the order turns it away: say so.
                        let run = n.following();
                        if self.writes_run(run) {
                            // Each is named by the words the text wrote for
                            // it, which a pattern shares with its variants.
                            let before = self
                                .written_as(left)
                                .map(first_words)
                                .unwrap_or_else(|| left.notation_name().to_string());
                            let why = format!(
                                "`{before}` and `{}` are not ordered against each other, so which is inside the other is written with brackets",
                                run.join(" ")
                            );
                            self.refuse_order(self.i + run.len(), Refusal::Said(why));
                        }
                        continue;
                    }
                }
            }
            cands.push(n);
        }
        if cands.is_empty() {
            return Ok(None);
        }
        // An extension is optional, so a candidate that cannot match ends the
        // expression rather than failing it. The sorts only narrow the
        // candidates and a value of unknown sort fits every hole, so a
        // pattern is regularly reached here that the tokens then rule out.
        self.apply(&cands, Some(left))
    }

    /// Try each candidate. Exactly one must fit, or none does and this is no
    /// reading; two do and the text is ambiguous, which is a defect.
    fn apply(&mut self, cands: &[&'a Notation], left: Option<&Node>) -> Reading {
        // A notation read only where a hole wants it is reached from the
        // hole (`wanted_reading`), never on its own, and one standing in for
        // a power is made from the power read (`real_powers`).
        if !cands.iter().any(|n| tried_alone(n)) {
            let (tok, src) = (self.here(), self.src);
            return self.no(|| {
                let tok = tok.map(|t| t.text.as_str()).unwrap_or_default();
                format!("no notation starts at {} in {}", repr(tok), repr(src))
            });
        }
        let start = self.i;
        // Nearly always one fits, or two where the text is ambiguous.
        let mut results: SmallVec<[(Node, usize); 2]> = SmallVec::new();
        // Those of them a part stands in a ring for (`stood_in_ring`).
        let mut stood: SmallVec<[(Node, usize); 1]> = SmallVec::new();
        for n in cands.iter().filter(|n| tried_alone(n)) {
            self.i = start;
            self.stood_in_ring = false;
            if let Some(found) = self.match_pattern(n, left)? {
                match self.stood_in_ring && n.yields == RING_ELEMENT {
                    true => stood.push((found, self.i)),
                    false => results.push((found, self.i)),
                }
            }
        }
        // g·h of two elements of a group is the group's product and 1 + 1
        // the numbers' sum: neither is the ring's unless a place wants one
        // of the ring, where it is read so (`ring_reading`).
        let furthest = results.iter().map(|r| r.1).max();
        results.extend(
            stood
                .into_iter()
                .filter(|s| furthest.is_none_or(|f| s.1 > f)),
        );
        if results.is_empty() {
            self.i = start;
            let (tok, src) = (self.here(), self.src);
            return self.no(|| {
                let tok = tok.map(|t| t.text.as_str()).unwrap_or_default();
                format!("no notation fits at {} in {}", repr(tok), repr(src))
            });
        }
        let best = results.iter().map(|r| r.1).max().unwrap();
        let mut winners: Winners<'_> = results.iter().filter(|r| r.1 == best).collect();
        // Readings the categories leave open are told apart by the full
        // sorts of what fills them, where those are settled: f(x, y) applies
        // a function on pairs or one taking two arguments by what f is.
        let mut none_admitted = false;
        if winners.len() > 1 {
            let sorts = self.g.notation_sorts();
            let admitted: Winners<'_> = winners
                .iter()
                .copied()
                .filter(|(node, _)| {
                    let filled: Filled<'_> =
                        node.children().iter().map(|c| c.sort()).collect();
                    sorts
                        .signature(node.notation())
                        .is_none_or(|s| s.admits(&filled))
                })
                .collect();
            none_admitted = admitted.is_empty();
            if !none_admitted {
                winners = admitted;
            }
        }
        if winners.len() > 1 {
            winners = degree_read(winners);
        }
        if winners.len() > 1 {
            let readings: BTreeSet<String> = winners
                .iter()
                .map(|w| w.0.notation_name().to_string())
                .collect();
            let readings: Vec<String> = readings.into_iter().collect();
            // What would tell the readings apart is the sort of a name in
            // them that nothing has given one.
            let mut open: Vec<String> = Vec::new();
            for (w, _) in &winners {
                for node in w.walk() {
                    if node.is_name()
                        && node.sort().is_unknown()
                        && !open.iter().any(|o| *o == node.text())
                    {
                        open.push(node.text().to_string());
                    }
                }
            }
            // Every part's sort is settled and none of the readings takes
            // them: `x·A`, a vector times a matrix, is no product.
            if none_admitted && open.is_empty() {
                let parts: Vec<String> = winners[0]
                    .0
                    .children()
                    .iter()
                    .map(|c| c.sort().describe())
                    .collect();
                let pattern = self
                    .g
                    .notations
                    .iter()
                    .find(|m| m.key_id == winners[0].0.notation())
                    .map_or_else(String::new, |m| m.pattern.clone());
                let why = format!(
                    "{} has no reading: `{pattern}` of {} is none of {}",
                    repr(self.src),
                    parts.join(" and "),
                    readings.join(", ")
                );
                return Err(Stop::Defect(Problem::new(self.path, self.line, why)));
            }
            let undecided = match open.as_slice() {
                [] => "nothing tells them apart".to_string(),
                [one] => format!("nothing says what {one} is"),
                [rest @ .., last] => {
                    format!("nothing says what {} and {last} are", rest.join(", "))
                }
            };
            let why = format!(
                "{} reads as {}, and {undecided}",
                repr(self.src),
                one_of(&readings)
            );
            return Err(if open.is_empty() {
                Stop::Defect(Problem::new(self.path, self.line, why))
            } else {
                Stop::Waits(Decline::new(why))
            });
        }
        self.i = winners[0].1;
        Ok(Some(winners[0].0.clone()))
    }

    /// Match one pattern, filling its holes.
    ///
    /// A hole with a token after it is delimited by that token and takes any
    /// expression. Only a hole at the right edge needs the pattern's level as
    /// a barrier, since only there can a looser notation swallow the rest.
    fn match_pattern(&mut self, n: &'a Notation, left: Option<&Node>) -> Reading {
        let begin = match left {
            Some(l) => l.span().map(|s| s.from),
            None => self.t.get(self.i).map(|t| t.at),
        };
        // Kept inline as `took` is: most tries are turned away, and one that
        // fits gives the node its children in a list of their own.
        let mut kids: SmallVec<[Node; 4]> = SmallVec::new();
        // The tokens each hole took, for a message to quote; the value to
        // the left of an extension was read before it, and took none here.
        // Kept inline: a pattern is tried at every place its notation may
        // start, and most tries are turned away after a hole or two.
        let mut took: SmallVec<[Option<TokensTaken>; 4]> = SmallVec::new();
        // The part read next, and the hole of the pattern it fills: a run
        // of holes that repeats is read again from its first part after
        // each separator (`repeats`).
        let mut next = 0;
        let mut filled = 0;
        while let Some(part) = n.parts.get(next) {
            let (k, hole) = (next, filled);
            next += 1;
            if part.fills() {
                filled += 1;
            }
            match part {
                Part::Hole => {
                    let want = n.holes.get(hole).map_or("any", String::as_str);
                    if let (0, Some(left)) = (k, left) {
                        // A letter the pattern binds here is the binder's,
                        // whatever it was read as before the binder was seen.
                        let bound = left.is_name()
                            && n.binds
                                .as_ref()
                                .is_some_and(|b| b.holds(0, n.holes.len()));
                        if bound {
                            let name = Node::name(Sort::unknown(), &left.text());
                            kids.push(match left.span() {
                                Some(Span { from, to }) => name.spanned(from, to),
                                None => name,
                            });
                        } else {
                            kids.push(left.clone());
                        }
                        took.push(None);
                    } else if n.parts.get(k + 1).and_then(Part::literal) == Some("-") {
                        // A hole joined to the word after it by a hyphen, the
                        // p of `p-subgroup`, takes one letter or one numeral
                        // and nothing longer (`SYNTAX.md`, attached slots).
                        let from = self.i;
                        let one = self.peek().is_some_and(|t| {
                            matches!(t.kind, TokenKind::Name | TokenKind::Numeral)
                        });
                        // The text writes the pattern up to here, and only
                        // what stands in the slot turns it away: said as a
                        // refusal, which a sentence reading part way gives.
                        let why = format!(
                            "`{}` wants a letter or a numeral before its hyphen",
                            n.pattern
                        );
                        if !one {
                            self.refuse(from + 1, Refusal::Said(why));
                            return Ok(None);
                        }
                        let Some(kid) = self.primary()? else {
                            return Ok(None);
                        };
                        if self.i != from + 1 {
                            self.i = from;
                            self.refuse(from + 1, Refusal::Said(why));
                            return Ok(None);
                        }
                        kids.push(kid);
                        took.push(Some(TokensTaken { from, to: self.i }));
                    } else {
                        let at_edge = k == n.parts.len() - 1;
                        let barrier = if at_edge { Some(n) } else { None };
                        // The last hole of a run that repeats ends at the
                        // run's separator too, and after one the run is read
                        // again from its first hole: {a, b, c, d, e}, and
                        // `x ∈ A, y ∈ B, z ∈ C` of a map. What follows the
                        // hole in the pattern closes the last run.
                        let ends_run = n
                            .repeat
                            .as_ref()
                            .filter(|r| hole + 1 == r.run.first + r.run.size);
                        let separator = ends_run.map(|r| [r.after]);
                        let mut stops: SmallVec<[&[Symbol]; 2]> = SmallVec::new();
                        stops.push(n.literals_after(k));
                        if let Some(separator) = &separator {
                            stops.push(separator);
                        }
                        let from = self.i;
                        let Some(kid) = self.hole(want, barrier, &stops)? else {
                            return Ok(None);
                        };
                        kids.push(kid);
                        took.push(Some(TokensTaken { from, to: self.i }));
                        if let Some(r) = ends_run {
                            if self.peek().is_some_and(|t| t.text == r.after) {
                                self.i += 1;
                                next = run_start(n, r.run.first);
                                filled = r.run.first;
                            }
                        }
                    }
                }
                // A raised numeral is the numeral it writes, `2` for `²`.
                Part::Raised => {
                    let Some(tok) = self.peek().filter(|t| t.kind == TokenKind::Raised)
                    else {
                        let src = self.src;
                        return self.no(|| {
                            format!(
                                "{} wants a raised numeral in {}",
                                n.name,
                                repr(src)
                            )
                        });
                    };
                    let leaf = Node::numeral(&lowered(&tok.text));
                    let leaf = leaf.spanned(tok.at, tok.at + tok.text.chars().count());
                    kids.push(leaf);
                    took.push(Some(TokensTaken {
                        from: self.i,
                        to: self.i + 1,
                    }));
                    self.i += 1;
                }
                Part::Lit(lit) => {
                    let Some(tok) = self.here() else {
                        return self.ran_out();
                    };
                    if tok.text != *lit {
                        return self.stuck(|| Stuck::Unmatched {
                            notation: &n.name,
                            token: &tok.text,
                        });
                    }
                    self.i += 1;
                }
            }
        }
        // A pattern may name fewer hole sorts than it has holes, which the
        // record check reports; here the extra holes simply go unchecked. A
        // hole read again takes the category of the hole it repeats.
        for i in 0..took.len() {
            let Some(want) = n.holes.get(n.hole_of(i, took.len())) else {
                continue;
            };
            if !fits(want, kids[i].sort()) {
                if let Some(read) = self.wanted_reading(&kids[i], want) {
                    self.stood_in_ring |= want == RING_ELEMENT;
                    kids[i] = read;
                    continue;
                }
            }
            let kid = &kids[i];
            if !fits(want, kid.sort()) {
                let what = |at: usize| match took.get(at) {
                    _ if kids[at].is_name() => kids[at].text().to_string(),
                    Some(Some(TokensTaken { from, to })) => {
                        repr(&self.written(*from, *to))
                    }
                    _ => format!("what stands before `{}`", n.pattern),
                };
                // f·c: the function product of f and c, turned away for the
                // number in its second hole.
                if n.key_id == FUNCTION_PRODUCT && i == 1 && kid.sort().is("number") {
                    let written = |at: usize| match took.get(at) {
                        Some(Some(TokensTaken { from, to })) => {
                            self.written(*from, *to)
                        }
                        _ => what(at),
                    };
                    let why = number_after_function(&written(0), &written(1));
                    self.refuse(self.i, Refusal::Said(why.clone()));
                    return self.no(|| why);
                }
                let apart = kids.iter().any(|k| k.sort().is(RING_ELEMENT))
                    && kids.iter().any(|k| k.sort().is("number"));
                if apart {
                    let why = format!(
                        "`{}` joins an element of a ring to a number, and of the numbers 𝔽₂ has 1 and 0 alone",
                        n.pattern
                    );
                    self.refuse(self.i, Refusal::Said(why.clone()));
                    return self.no(|| why);
                }
                if self.alike_takes(n, n.hole_of(i, took.len()), kid.sort()) {
                    return Ok(None);
                }
                let beside = match (want.as_str(), kid.sort().is("function")) {
                    ("number", true) => {
                        function_as_number(&n.pattern, &what(i), kid.is_name())
                    }
                    _ => None,
                };
                let unnamed = self.ring_unnamed(n, &what(i), kid.sort());
                let why = beside.or(unnamed).unwrap_or_else(|| {
                    format!(
                        "{} is {}, and `{}` wants {}",
                        what(i),
                        kid.sort().describe(),
                        n.pattern,
                        describe_category(want)
                    )
                });
                self.refuse(self.i, Refusal::Said(why.clone()));
                return self.no(|| why);
            }
            if unsaid_function(n, want, kid.sort()) {
                return Ok(None);
            }
        }
        if let Some(m) = n.maps {
            let (letter, value) = (&kids[m.letter - 1], &kids[m.formula - 1]);
            if !letter.is_name() {
                return self.no(|| format!("`{}` binds a letter", n.pattern));
            }
            if value.sort().is("function") {
                let (what, letter) = (value.text(), letter.text());
                let why = format!("`{}` takes the value of a function at {letter}, as in {what}({letter})", n.pattern);
                self.refuse(self.i, Refusal::Said(why.clone()));
                return self.no(|| why);
            }
            let over = letter_set(self.g, letter, m.runs, |hole| &kids[hole - 1]);
            kids[m.formula - 1] = self.function_of(letter, value, over);
        }
        // A part the hole takes as any term is read as its sort calls for
        // where the other parts settle that: in A = (1, 2), with A a point,
        // the pair is the point with those coordinates.
        self.read_as_related(n, &mut kids);
        let ring = kids.iter().find_map(|k| group_of_term(self.g, k));
        for kid in &mut kids {
            *kid = in_ring_of(self.g, kid.clone(), ring);
        }
        // What it yields, where its record leaves that to what fills it:
        // f(x) is of the sort f maps to.
        let mut yields = Sort::of(&n.yields);
        if n.yields == "any" {
            let filled: Filled<'_> = kids.iter().map(|k| k.sort()).collect();
            let sorts = self.g.notation_sorts();
            if let Some(found) =
                sorts.signature(n.key_id).and_then(|s| s.settled(&filled))
            {
                yields = found;
            }
        }
        // A map is the function its domains and its rule make it, so that
        // applied to two values it takes them one at a time and not as a
        // pair: `the map sending x ∈ ℝ, y ∈ ℝ to x + y` is a function from
        // numbers to functions from numbers to numbers.
        if n.yields == "function" && n.binds.is_some() {
            let full: Vec<Sort> =
                kids.iter().map(|k| sort_in_full(self.g, k)).collect();
            let filled: Filled<'_> = full.iter().collect();
            let sorts = self.g.notation_sorts();
            if let Some(found) = sorts
                .signature(n.key_id)
                .and_then(|s| s.settled(&filled))
                .filter(|s| s.name() == yields.name())
            {
                yields = found;
            }
        }
        // The node is named by the record and carries the literal of the
        // pattern it stands for. Both are needed: ℝ and ℕ₀ are one record,
        // and so are `a < b` and `a ≥ b`, and nothing comparing two formulas
        // could otherwise tell either pair apart.
        if let Some(w) = &n.wrap {
            let inner = kids[w.hole - 1].clone();
            kids[w.hole - 1] = Node::of(w.spelling, Sort::of(&w.yields), vec![inner]);
        }
        // A binder written with a bound where its set stands, "for all ε >
        // 0", builds the node its long form builds, "for all ε ∈ ℝ with ε >
        // 0": the set is the one its theorem declares for the name, and the
        // condition is what the text wrote from the name to the bound, read
        // as it would be read anywhere else.
        if let Some(b) = &n.bounds {
            let held = kids[b.name - 1].clone();
            let name = held.text().to_string();
            let Some(set) = self.sorts.ranges.get(&name).cloned() else {
                let why = format!(
                    "nothing says what set {name} belongs to: write `{name} ∈` a set before the bound, or say what {name} ranges over in the theorem's statement or the define's `where` part"
                );
                self.refuse(self.i, Refusal::Said(why.clone()));
                return self.no(|| why);
            };
            let set = match parse(
                &set,
                Lexing::Page,
                self.g,
                self.sorts,
                self.path,
                self.line,
            )? {
                Built(set) => set.unwritten(),
                Declined(why) => return Err(Stop::Waits(why)),
            };
            let (
                Some(Some(TokensTaken { from, .. })),
                Some(Some(TokensTaken { to, .. })),
            ) = (took.get(b.name - 1).copied(), took.get(b.to - 1).copied())
            else {
                return self.no(|| format!("`{}` has no condition to read", n.pattern));
            };
            let mut sub = Parser {
                t: &self.t[..to],
                g: self.g,
                sorts: self.sorts,
                path: self.path,
                line: self.line,
                src: self.src,
                i: from,
                stopped: None,
                refused: None,
                refused_order: false,
                unimported: Vec::new(),
                leaves: SmallVec::new(),
                stood_in_ring: false,
            };
            let read = sub.expression(None, &[])?;
            self.unimported.append(&mut sub.unimported);
            let condition = match read {
                Some(c) if sub.i == to => c,
                _ => {
                    let what = repr(&self.written(from, to));
                    return self.no(|| format!("{what} does not read as a condition"));
                }
            };
            // The holes outside the condition, in the order written: the body
            // after "for all ε > 0,", or before "for all n ≥ N".
            let rest: Vec<Node> = kids
                .iter()
                .enumerate()
                .filter(|(i, _)| *i + 1 < b.name || *i + 1 > b.to)
                .map(|(_, k)| k.clone())
                .collect();
            kids = match &b.join {
                None => [held, set, condition].into_iter().chain(rest).collect(),
                Some(w) => {
                    let body = self.joined(condition, &kids[w.hole - 1], w);
                    [held, set, body].into_iter().collect()
                }
            };
        }
        // A spelling that writes the other notation's holes in another order
        // puts them back in that notation's order, so the two build one tree:
        // "f(x) ≠ B for all x ∈ A" is "for all x ∈ A, f(x) ≠ B".
        let wrapped_at = n.wrap.as_ref().map(|w| match &n.places {
            Some(places) => places
                .iter()
                .position(|p| *p == w.hole)
                .unwrap_or(w.hole - 1),
            None => w.hole - 1,
        });
        // A spelling that holds two of its holes as one puts that node where
        // the first stood, so "for all x ∈ S with A, B" is "for all x ∈ S, if
        // A then B". `places` counts holes as written, and names the joined
        // node by the first hole's number and the second by none.
        let mut gone: Option<usize> = None;
        let mut left_out_letter: Option<Symbol> = None;
        if let Some(j) = &n.joins {
            let (first, then) = (&kids[j.first - 1], &kids[j.then - 1]);
            let joined = Node::of(
                j.by.spelling,
                Sort::of(&j.by.yields),
                vec![first.clone(), then.clone()],
            );
            kids[j.first - 1] = match (first.span(), then.span()) {
                (Some(a), Some(b)) => {
                    joined.spanned(a.from.min(b.from), a.to.max(b.to))
                }
                _ => joined,
            };
            gone = Some(j.then - 1);
        }
        if let Some(places) = &n.places {
            // The holes a spelling writes and leaves out of the node it
            // builds name one letter of the phrase, the P of `the function P
            // on A with P(x) = e`: each is a name, and the same name.
            let left_out: Vec<&Node> = kids
                .iter()
                .enumerate()
                .filter(|(at, _)| !places.contains(&(at + 1)) && Some(*at) != gone)
                .map(|(_, k)| k)
                .collect();
            if let Some(first) = left_out.first() {
                let one_name = left_out
                    .iter()
                    .all(|k| k.is_name() && k.text() == first.text());
                if !one_name {
                    let names: Vec<String> =
                        left_out.iter().map(|k| k.text().to_string()).collect();
                    return self.no(|| {
                        format!(
                            "`{}` writes {} where it names one letter twice",
                            n.pattern,
                            names.join(" and ")
                        )
                    });
                }
                left_out_letter = Some(first.text());
            }
            kids = places.iter().map(|p| kids[p - 1].clone()).collect();
        } else if let Some(gone) = gone {
            kids.remove(gone);
        }
        // Where it was read from: its first token, or the value it extends,
        // to its last token.
        let end = self
            .i
            .checked_sub(1)
            .and_then(|last| self.t.get(last))
            .map(|t| t.at + t.text.chars().count());
        // A spelling for several names builds the binder it spells once for
        // each, innermost last, so "for all x, y ∈ ℤ, P" is "for all x ∈ ℤ,
        // for all y ∈ ℤ, P".
        if let Some(levels) = &n.nests {
            let mut body = kids[kids.len() - 1].clone();
            for Nest { name, domain } in levels.iter().rev() {
                let level = Node::of(
                    n.spelling(),
                    Sort::of(&n.yields),
                    vec![kids[name - 1].clone(), kids[domain - 1].clone(), body],
                );
                body = match (begin, end) {
                    (Some(from), Some(to)) => level.spanned(from, to),
                    _ => level,
                };
            }
            return Ok(Some(folded(n, body, begin, end)));
        }
        // A wrapped part takes the span of what it wraps, set on it before
        // the node holding it is made.
        if let (Some(_), Some(_), Some(at)) = (begin, end, wrapped_at) {
            if let Some(span) = kids[at].children()[0].span() {
                kids[at] = kids[at].clone().spanned(span.from, span.to);
            }
        }
        // A matrix's sides, from what fills the holes: Aᵀ has A's columns
        // for its rows, and A·x is a vector where x is one. Functions
        // combined at each point are functions on what theirs take, so
        // (f + g)(x) is a number.
        let yields = match yields.full() {
            None if n.yields == "matrix"
                || n.yields == RING_ELEMENT
                || n.key_id == GROUP_RING
                || takes_said_functions(n) =>
            {
                self.sides(n, &kids).unwrap_or(yields)
            }
            _ => yields,
        };
        let node = match self.one_by_one(n, &yields) {
            Some(number) => {
                Node::of(number.spelling(), Sort::of(&number.yields), kids.into_vec())
            }
            None => Node::of(n.spelling(), yields, kids.into_vec()),
        };
        let node = match left_out_letter {
            Some(letter) => node.with_left_out(letter),
            None => node,
        };
        let node = match (begin, end) {
            (Some(from), Some(to)) => node.spanned(from, to),
            _ => node,
        };
        Ok(Some(folded(n, node, begin, end)))
    }

    /// `value`, a formula in `letter`, as the function sending each member
    /// of `over` to it: `n ∈ ℕ ↦ 1/n` of 1/n, and x of x(n).
    fn function_of(&self, letter: &Node, value: &Node, over: Node) -> Node {
        if let (APPLICATION, [f, at]) = (value.notation(), value.children()) {
            if at.is_name()
                && at.text() == letter.text()
                && !f.names().contains(letter.text().as_str())
            {
                return f.clone();
            }
        }
        let kids = vec![letter.clone(), over, value.clone()];
        let full: Vec<Sort> = kids.iter().map(|k| sort_in_full(self.g, k)).collect();
        let filled: Filled<'_> = full.iter().collect();
        let sort = self
            .g
            .notation_sorts()
            .signature(MAP)
            .and_then(|s| s.settled(&filled));
        let map = page::made_by_name(self.g, MAP, kids);
        let map = match sort {
            Some(sort) => Node::of(map.spelling(), sort, map.children().to_vec()),
            None => map,
        };
        match value.span() {
            Some(span) => map.spanned(span.from, span.to),
            None => map,
        }
    }

    /// The sort of the matrix or function a node of `n` makes of `kids`,
    /// settled by theirs (`Signature::settled`); None where the signature
    /// leaves it open, or the kids do not fit it, which `apply` weighs.
    fn sides(&self, n: &Notation, kids: &[Node]) -> Option<Sort> {
        let filled: Filled<'_> = kids.iter().map(|k| k.sort()).collect();
        self.g
            .notation_sorts()
            .signature(n.key_id)?
            .settled(&filled)
    }

    /// The notation whose node stands in place of `n`'s where the matrix it
    /// makes is 1 × 1, which is the number in it (`SYNTAX.md`): xᵀ·y. None
    /// where it is not 1 × 1, or no notation stands in for `n`'s.
    fn one_by_one(&self, n: &Notation, made: &Sort) -> Option<&'a Notation> {
        if made.full() != Some(&Whole::Matrix(Side::One, Side::One)) {
            return None;
        }
        self.g.notations.iter().find(|m| {
            m.instead == Some(Instead::OneByOne)
                && m.pattern == n.pattern
                && m.holes.len() == n.holes.len()
        })
    }

    /// `condition` put in front of `body` as the long form writes it there,
    /// "δ > 0 and A and B". Conjunctions group to the left, so it goes at
    /// the far left of the body's run of them, by the join that run itself
    /// uses there; a body that is no such run is joined by `join`. Put in
    /// front of the whole run instead, "δ > 0 and (A and B)", it would build
    /// another tree than the long form does. A join that does not group to
    /// the left has no run to go into, and takes the body whole: "if ε > 0
    /// then if A then B".
    fn joined(&self, condition: Node, body: &Node, join: &Wrap) -> Node {
        let level = self
            .g
            .notations
            .iter()
            .find(|m| m.record_id == join.spelling.notation)
            .filter(|m| m.assoc.as_deref() == Some("left"))
            .map(|m| m.level.as_str());
        let in_run = |node: &Node| {
            !node.grouped()
                && node.children().len() == 2
                && self.level_of(node) == level
        };
        // The joined node was read from the sentence where the condition is
        // written before what it joins, "for all ε > 0, A". Written after
        // it, "A for all n ≥ N", the two are no one stretch of the sentence,
        // and the node has no span.
        let from = condition.span().map(|s| s.from);
        let spanned = |node: Node, over: &Node| match (from, over.span()) {
            (Some(from), Some(Span { from: start, to })) if from <= start => {
                node.spanned(from, to)
            }
            _ => node,
        };
        if level.is_none() || !in_run(body) {
            let node = Node::of(
                join.spelling,
                Sort::of(&join.yields),
                vec![condition, body.clone()],
            );
            return spanned(node, body);
        }
        let first = &body.children()[0];
        let first = if in_run(first) {
            self.joined(condition, first, join)
        } else {
            // The new join is never a list's last, so it takes the run's
            // first pattern: "d > 1, A, and B" joins d > 1 to A by `_, _`,
            // and only B by `_, and _`.
            let spelling = self
                .g
                .notations
                .iter()
                .find(|m| m.record_id == body.notation())
                .map_or(body.spelling(), Notation::spelling);
            let node = Node::of(
                spelling,
                body.sort().clone(),
                vec![condition, first.clone()],
            );
            spanned(node, first)
        };
        spanned(
            body.with_children(vec![first, body.children()[1].clone()]),
            body,
        )
    }

    fn wanted_reading(&self, kid: &Node, want: &str) -> Option<Node> {
        wanted_reading(self.g, kid, want, &self.sorts.rings)
    }

    /// `kids`, where the notation's full sort does not admit them as read,
    /// with one part read as a notation of its pattern given only where a
    /// hole wants it (`wanted`), the first such reading that the sort then
    /// admits: `=` asks its two sides to be of one sort, so beside a point
    /// the pair (1, 2) is the point with those coordinates.
    fn read_as_related(&self, n: &Notation, kids: &mut [Node]) {
        let sorts = self.g.notation_sorts();
        let Some(signature) = sorts.signature(n.key_id) else {
            return;
        };
        let admits = |kids: &[Node]| {
            let filled: Filled<'_> = kids.iter().map(|k| k.sort()).collect();
            signature.admits(&filled)
        };
        if admits(kids) {
            return;
        }
        let wants: Vec<&str> = self
            .g
            .notations
            .iter()
            .filter_map(|m| m.wanted.as_deref())
            .collect();
        for i in 0..kids.len() {
            for want in &wants {
                let Some(read) = self.wanted_reading(&kids[i], want) else {
                    continue;
                };
                let was = mem::replace(&mut kids[i], read);
                if admits(kids) {
                    return;
                }
                kids[i] = was;
            }
        }
        // Several parts at once: in 1 = e, with e the identity of a group,
        // both sides stand in the ring the page names.
        let read: Vec<Node> = kids
            .iter()
            .map(|k| {
                self.wanted_reading(k, RING_ELEMENT)
                    .unwrap_or_else(|| k.clone())
            })
            .collect();
        if admits(&read) {
            kids.clone_from_slice(&read);
        }
    }

    /// A `variable` hole takes a bare name; any other takes an expression,
    /// bounded by `barrier` when the hole sits at the pattern's right edge
    /// and by `stop`, the literals that follow it, when it does not.
    fn hole(
        &mut self,
        want: &str,
        barrier: Option<&Notation>,
        stops: &[&[Symbol]],
    ) -> Reading {
        if want == "variable" {
            let Some(tok) = self.peek().cloned() else {
                return self.no(|| "a binder wants a name".into());
            };
            if tok.kind != TokenKind::Name {
                return self.no(|| "a binder wants a name".into());
            }
            self.i += 1;
            let leaf = Node::name(Sort::of("variable"), &tok.text);
            let leaf = leaf.spanned(tok.at, tok.at + tok.text.chars().count());
            return Ok(Some(leaf));
        }
        self.expression_until(barrier, stops)
    }
}

/// The set the letter of a formula read as a function runs over (`Maps`),
/// `held` giving what a hole holds.
pub(super) fn letter_set<'n>(
    g: &Grammar,
    letter: &Node,
    runs: LetterRuns,
    held: impl Fn(usize) -> &'n Node,
) -> Node {
    match runs {
        LetterRuns::Naturals => whole_numbers_from(g, letter, None),
        LetterRuns::From(from) => whole_numbers_from(g, letter, Some(held(from))),
        LetterRuns::Between { from, to } => {
            let ends = vec![held(from).clone(), held(to).clone()];
            page::made_by_name(g, CLOSED_INTERVAL, ends)
        }
    }
}

/// The whole numbers a letter runs over: ℕ
/// where nothing says where it starts, or it starts at 1, ℕ₀ where it
/// starts at 0, and otherwise the integers from its start on, `{k ∈ ℤ : k ≥
/// m}` with `letter` for k.
fn whole_numbers_from(g: &Grammar, letter: &Node, from: Option<&Node>) -> Node {
    let Some(from) = from else {
        return page::made(g, NATURALS, Vec::new());
    };
    match (from.notation(), from.text().as_str()) {
        (NUMERAL, "1") => page::made(g, NATURALS, Vec::new()),
        (NUMERAL, "0") => page::made(g, NATURALS0, Vec::new()),
        _ => {
            let late = page::made(g, AT_LEAST, vec![letter.clone(), from.clone()]);
            let integers = page::made(g, INTEGERS, Vec::new());
            page::made_by_name(g, SET_BUILDER, vec![letter.clone(), integers, late])
        }
    }
}
