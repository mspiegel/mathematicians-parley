//! The records a define of a phrase stands for.
//!
//! `define triangular-number: n is a triangular number means …` gives a new
//! way to say something, which the reader learns from a notation record, and
//! an item another file cites, which is a definition record. So each define
//! of a phrase is made into the two records a database file would write for
//! it: a notation whose patterns are the phrase and its negation, and a
//! definition whose statement is the phrase and its meaning. The notation
//! says what its slots take only once the meaning is read
//! (`sorts::settle_phrases`); until then each slot takes a sort of its own
//! left open.

use indexmap::IndexMap;

use super::define::{
    define_parts, DefineParts, KindSaid, LetterRuns, Phrase, PhraseHole, PhraseNames,
};
use super::module_of;
use super::proof::{DefineLine, FileScope, Hypothesis, Intro, Range, UnderDefine};
use super::records::{Record, RecordKind};
use crate::formula::page::Written;
use crate::notations::IS_A_POINT;
use crate::outcome::Built;
use crate::sorts::infer::{signature, sort_variable};

/// A define of a phrase as the records are made from: the define, what it
/// says, and the lines under it.
pub struct PhraseDefine<'s> {
    pub line: &'s DefineLine,
    pub said: Phrase,
    pub under: UnderDefine,
}

/// Every define of a phrase the files write, read into its parts. A define
/// that does not read is the file reader's to report, and it stops there.
pub fn phrase_defines(scopes: &[FileScope]) -> Vec<PhraseDefine<'_>> {
    let mut out = Vec::new();
    for scope in scopes {
        for d in &scope.phrases {
            let Built(DefineParts::Phrase(said)) = define_parts(&d.text) else {
                continue;
            };
            let under = scope.under.get(&d.label).cloned().unwrap_or_default();
            out.push(PhraseDefine {
                line: d,
                said,
                under,
            });
        }
    }
    out
}

/// The name of the notation a phrase's define makes: its item's full name,
/// `stdlib/calculus/upper-bound`, which no notation of the database has,
/// since theirs are one word.
pub fn notation_name(d: &DefineLine, said: &Phrase) -> String {
    format!("{}/{}", module_of(&d.path), said.name)
}

/// The `sort` line of a phrase whose slots are left open, each a sort of
/// its own: `α, β → formula`, past ω α25 and on (`sort_variable`). A phrase
/// naming a value gives a sort of its own too, `α, β → γ`. The letter a
/// phrase binds takes one more, in each hole it is written in.
pub fn open_sort(said: &Phrase) -> String {
    let count = said.slots().len();
    let mut slot = 0;
    let mut vars: Vec<String> = Vec::new();
    for hole in said.holes() {
        match hole {
            PhraseHole::Slot(_) | PhraseHole::Mapped(_) => {
                vars.push(sort_variable(slot));
                slot += 1;
            }
            PhraseHole::Bound(_) => vars.push(sort_variable(count)),
        }
    }
    let gives = match said.names {
        PhraseNames::Statement => "formula".to_string(),
        PhraseNames::Value => sort_variable(count),
    };
    format!("{} → {gives}", vars.join(", "))
}

/// The level a phrase's notation stands at: a word predicate's, or, where
/// its own words write "and" or "or", the level the precedence order leaves
/// unordered against the connectives, so that beside them it is bracketed
/// (`GRAMMAR.md`, "Precedence and nesting"). A phrase naming a value has
/// no level, as `the domain of _` has none: it is a term. A series stands
/// at the level of the sums it is the limit of.
fn level(said: &Phrase) -> Option<&'static str> {
    if said.is_series() {
        Some("summation")
    } else if said.names == PhraseNames::Value {
        None
    } else if said.words().iter().any(|w| *w == "and" || *w == "or") {
        Some("betweenness")
    } else {
        Some("predicate")
    }
}

/// The notation record a phrase's define stands for, with `sort` as given:
/// the phrase and its negation, the second the first wrapped in `not`.
pub fn notation_record(p: &PhraseDefine<'_>, sort: &str) -> Record {
    let d = p.line;
    let mut fields = IndexMap::new();
    let patterns = p.said.patterns();
    fields.insert("pattern".to_string(), patterns.join("  "));
    if patterns.len() == 2 {
        fields.insert(
            "negates".to_string(),
            "pattern 2 is logical-not of pattern 1".to_string(),
        );
    }
    fields.insert("sort".to_string(), sort.to_string());
    // The letter a phrase binds is written twice and held by neither
    // node, as the function's letter of `the function P on A with P(x) =
    // e` is not; the negation's holes stand where the phrase's do.
    if let Some(places) = p.said.places() {
        let places: Vec<String> = places.iter().map(usize::to_string).collect();
        fields.insert("places".to_string(), places.join(" "));
    }
    // A formula in the letter, read as the function it gives on ℕ, on the
    // whole numbers from a slot on, or on the interval between two slots.
    if let Some(mapped) = p.said.mapped() {
        let runs = match mapped.runs {
            LetterRuns::Naturals => "in ℕ".to_string(),
            LetterRuns::From(from) => format!("from hole {from}"),
            LetterRuns::Between { from, to } => {
                format!("between holes {from} and {to}")
            }
        };
        fields.insert(
            "maps".to_string(),
            format!("hole {} over hole {} {runs}", mapped.formula, mapped.letter),
        );
    }
    if let Some(level) = level(&p.said) {
        let levels: Vec<&str> = patterns.iter().map(|_| level).collect();
        fields.insert("level".to_string(), levels.join(", "));
    }
    if let Some(reads) = &p.under.reads {
        fields.insert("reads".to_string(), reads.text.clone());
    }
    // Two slots in no order, as a record's `commutes` field names their
    // holes, counted from 1; the negation's holes stand where the phrase's
    // do. A line naming no two slots is the checker's to report.
    let commuting = p
        .under
        .commutes
        .as_ref()
        .and_then(|c| p.said.commuting(&c.text));
    if let Some(c) = commuting {
        let entry = format!("any order of holes {} and {}", c.first + 1, c.second + 1);
        let entries: Vec<&str> = patterns.iter().map(|_| entry.as_str()).collect();
        fields.insert("commutes".to_string(), entries.join(", "));
    }
    made(RecordKind::Notation, notation_name(d, &p.said), fields, d)
}

/// The definition record a phrase's define stands for: an item of its
/// file's module, cited `def:`, whose statement is the phrase and its meaning and whose set.mm lemma is
/// `biid`. The meaning is bracketed, since it may be any statement and `↔`
/// is unordered against some. The Lean build writes the phrase out as its
/// meaning too, so there it is `Iff.rfl`.
pub fn definition_record(p: &PhraseDefine<'_>) -> Record {
    let d = p.line;
    let mut fields = IndexMap::new();
    // The phrase is written out as its meaning wherever it stands, so the
    // two sides are one formula, as for the database's definitions whose
    // notation's target is the formula they define. A phrase naming a value
    // is one term with the value it names, in Lean by the `rfl` tactic,
    // which also takes an equation of functions on sets
    // (`LeanBridges.Functions.SameFunction.refl`).
    // A symbol given by recursion has no lemma for a rule: each backend
    // builds the symbol's function from the rules and takes a rule where a
    // step cites it (`CheckedTheorem::recursion_steps`), Metamath by `frr2`
    // at the step and Lean by the rule's lemma written beside the function.
    let (metamath, lean) = match p.said.names {
        _ if !p.said.rules.is_empty() => (
            super::records::NOTHING_TO_PROVE,
            super::records::NOTHING_TO_PROVE,
        ),
        PhraseNames::Statement => ("biid", "Iff.rfl"),
        PhraseNames::Value => ("eqid", "by rfl"),
    };
    fields.insert(
        super::records::METAMATH_PROOF.to_string(),
        metamath.to_string(),
    );
    fields.insert(super::records::LEAN_PROOF.to_string(), lean.to_string());
    if let Some(reads) = &p.under.reads {
        fields.insert("reads".to_string(), reads.text.clone());
    }
    // The methods that decide the word, as a database definition names them
    // (`DATABASE.md`, `decided`), checked as that field is.
    if let Some(decided) = &p.under.decided {
        fields.insert("decided".to_string(), decided.text.clone());
    }
    let mut record = made(RecordKind::Definition, p.said.name.clone(), fields, d);
    if let Some(decided) = &p.under.decided {
        record.lines.insert("decided".to_string(), decided.line);
    }
    record.slot_kinds = p.said.kinds.clone();
    // A range the `where` part or a sentence after the meaning says is the
    // item's range line, read with its statement as a theorem's is.
    record.ranges = p
        .said
        .ranges
        .iter()
        .map(|said| Range {
            names: said.letters.clone(),
            set: said.set.clone(),
            text: said.text.clone(),
            line: d.line,
        })
        .collect();
    // Each `for` condition is a let of the item, which a step citing it
    // shows as it shows a theorem's; and so is a group its `where` part
    // names, so that the phrase is cited at a group and at no other set
    // (`check_groups_cited`).
    let groups = p.said.kinds.iter().filter_map(|k| match &k.kind {
        KindSaid::Group { identity } => Some(format!(
            "{} be a group with operation · and identity {identity}",
            k.slot
        )),
        _ => None,
    });
    record.hypotheses = p
        .said
        .conditions
        .iter()
        .map(|condition| condition.said.clone())
        .chain(groups)
        .enumerate()
        .map(|(i, text)| Hypothesis {
            kind: Intro::Let,
            text,
            label: Some(format!("H{}", i + 1)),
            line: d.line,
            requires: Vec::new(),
        })
        .collect();
    // A symbol given by recursion concludes each of its rules; any other
    // phrase, that it is its value or meaning.
    record.conclusions = if p.said.rules.is_empty() {
        vec![p.said.stated(&d.path, d.line)]
    } else {
        p.said
            .rules
            .iter()
            .map(|r| {
                Written::new(format!("{} = ({})", r.head, r.value), &d.path, d.line)
            })
            .collect()
    };
    record
}

/// Add to the records the two each define of a phrase stands for, each slot
/// taking a sort of its own until the meaning is read. A phrase whose
/// pattern, or its negation's, is one another notation writes and shares
/// with none (`never_shared`) gets no notation, so that it changes how
/// nothing else reads; the checker says why (`structure::check_phrases`).
/// Whether any other shared pattern is told apart waits on the sorts of the
/// slots (`sorts::settle_phrases`).
pub fn add_phrase_records(records: &mut Vec<Record>, scopes: &[FileScope]) {
    for p in phrase_defines(scopes) {
        let refused = records
            .iter()
            .any(|r| writes_alike(&p.said, r) && never_shared(&p.said, r));
        if !refused {
            records.push(notation_record(&p, &open_sort(&p.said)));
        }
        records.push(definition_record(&p));
    }
}

/// The first of `others` that keeps the phrase from having a notation, its
/// slots taking what `sort` says: a notation writing a pattern of the
/// phrase's, where the pattern is never shared, the define does not say what
/// each of its slots is, or no slot's sort tells the two apart (`SYNTAX.md`,
/// "A phrase may be one another notation writes").
pub fn taken_by<'r>(
    said: &Phrase,
    sort: &str,
    others: impl IntoIterator<Item = &'r Record>,
) -> Option<&'r Record> {
    let unsaid = !said.unsaid_slots().is_empty();
    others.into_iter().find(|r| {
        writes_alike(said, r)
            && (unsaid
                || never_shared(said, r)
                || !told_apart(sort, r.field_or_empty("sort")))
    })
}

/// Whether the record is a notation writing a pattern the phrase writes.
pub fn writes_alike(said: &Phrase, r: &Record) -> bool {
    r.kind == RecordKind::Notation && said.patterns().iter().any(|p| writes(r, p))
}

/// Whether the notation record writes `pattern`, among its patterns two
/// spaces or more apart.
pub fn writes(r: &Record, pattern: &str) -> bool {
    r.field_or_empty("pattern")
        .split("  ")
        .any(|p| p.trim() == pattern)
}

/// Whether the phrase may not share a pattern with the notation, whatever
/// their slots take. A symbol, `f′`, reads one way only. `P is a point` is
/// how a line says what P is, so a letter's sort cannot be what tells a
/// second meaning from it.
pub fn never_shared(said: &Phrase, r: &Record) -> bool {
    said.is_symbol() || r.name == *IS_A_POINT.name()
}

/// Whether two `sort` fields of one pattern differ at some hole
/// (`Signature::told_apart`). A field that does not read tells nothing.
fn told_apart(ours: &str, theirs: &str) -> bool {
    match (signature(ours), signature(theirs)) {
        (Built(a), Built(b)) => a.told_apart(&b),
        _ => false,
    }
}

/// A record made from the define `d`, at its line. Neither a notation nor a
/// definition is ever mundane.
fn made(
    kind: RecordKind,
    name: String,
    fields: IndexMap<String, String>,
    d: &DefineLine,
) -> Record {
    let lines = fields.keys().map(|k| (k.clone(), d.line)).collect();
    Record {
        kind,
        mundane: false,
        name,
        fields,
        hypotheses: Vec::new(),
        ranges: Vec::new(),
        conclusions: Vec::new(),
        repeats: Vec::new(),
        lines,
        line: d.line,
        path: d.path.clone(),
        phrase: Some(d.label.clone()),
        slot_kinds: Vec::new(),
    }
}
