//! What the database files say of themselves: records, notation, symbols,
//! item statements, and the characters every file is written in.

use std::collections::BTreeSet;

use indexmap::{IndexMap, IndexSet};
use unicode_names2::name as character_name;

use super::library::Known;
use super::shapes::SQUARE;
use super::Report;
use crate::corpus::records::{
    allowed_fields, Provided, LEAN_PROOF, METAMATH_HYPOTHESES, METAMATH_PROOF,
    METAMATH_READS, NOTHING_TO_PROVE, NOT_YET,
};
use crate::corpus::{in_stdlib, Intro, Record, RecordKind, Theorem, PART_MARKERS};
use crate::formula::notation_id::NotationId;
use crate::formula::page::{made_as, Written};
use crate::formula::symbol::Symbol;
use crate::formula::{
    categories_of, holes_in, patterns_of, Grammar, Node, Sorts, TERM_SORTS,
};
use crate::notations::{COMPLEXES, FUNCTION_TYPE, LOGICAL_NOT};
use crate::outcome::{Built, Declined};
use crate::sorts::introduction::{Form, Introduction};
use crate::sorts::{infer, settled, unlabel, Env};
use crate::targets::Commutes;
use crate::text::{prefix, repr};
use crate::{regex, targets};

pub fn check_characters(
    report: &mut Report,
    path: &str,
    text: &str,
    allowed: &IndexSet<char>,
) {
    for (at, line) in text.split('\n').enumerate() {
        for ch in line.chars() {
            if (ch as u32) < 128 || allowed.contains(&ch) {
                continue;
            }
            let name = character_name(ch)
                .map(|n| n.to_string())
                .unwrap_or_else(|| "unnamed".to_string());
            report.say(
                path,
                at + 1,
                format!(
                    "character {} (U+{:04X}, {name}) is in no record of corpus/db/notation.records",
                    repr(&ch.to_string()),
                    ch as u32
                ),
            );
            return;
        }
    }
}

regex!(PART_SPLIT, r",\s*");

pub fn check_database(report: &mut Report, records: &[Record]) {
    let mut seen: IndexMap<(String, String), usize> = IndexMap::new();
    for r in records {
        // Notation and methods are one vocabulary; an item's name need only
        // be unique within its file, since it is cited with the file's path.
        let key = if matches!(r.kind, RecordKind::Notation | RecordKind::Method) {
            (r.kind.as_str().to_string(), r.name.clone())
        } else {
            ("item".to_string(), r.qualified())
        };
        if let Some(at) = seen.get(&key) {
            report.say(
                &r.path,
                r.line,
                format!("{} {} is already defined at line {at}", r.header(), r.name),
            );
        }
        seen.insert(key, r.line);
        for (name, no) in &r.repeats {
            report.say(
                &r.path,
                *no,
                format!(
                    "{} {} states {name} a second time; the two are joined into one field, so the second is not read on its own and saying it changes nothing",
                    r.header(), r.name
                ),
            );
        }
        if let Some(allowed) = allowed_fields(r.kind) {
            for name in r.fields.keys() {
                if !allowed.contains(&name.as_str()) {
                    let mut sorted: Vec<&str> = allowed.to_vec();
                    sorted.sort();
                    report.say(
                        &r.path,
                        r.lines.get(name).copied().unwrap_or(r.line),
                        format!(
                            "{} {} has a field {}, which a {} record does not have; its fields are {}",
                            r.header(),
                            r.name,
                            repr(name),
                            r.kind,
                            sorted.join(", ")
                        ),
                    );
                }
            }
        }
        if r.kind.is_item() {
            // A record a proof file's define of a phrase stands for lives in
            // that file's module, wherever the file is.
            if !in_stdlib(&r.qualified()) && r.phrase.is_none() {
                report.say(
                    &r.path,
                    r.line,
                    format!(
                        "{} {} is outside stdlib/; an item the database states lives in the standard library",
                        r.header(), r.name
                    ),
                );
            }
            // Each build says how it proves the item: the library's own
            // statement, a Parley proof, a bridge, `none` where it has
            // nothing to prove, or `not yet implemented`.
            for (field, build) in [(METAMATH_PROOF, "Metamath"), (LEAN_PROOF, "Lean")] {
                let Some(value) = r.fields.get(field) else {
                    report.say(
                        &r.path,
                        r.line,
                        format!(
                            "{} has no `{field}`: say how the {build} build proves it, or `none` or `not yet implemented`",
                            r.name
                        ),
                    );
                    continue;
                };
                // `none` and `not yet implemented` are the whole value, so
                // a paragraph that runs on after one, as a note's second
                // paragraph does, is not read as a proof.
                for keyword in [NOTHING_TO_PROVE, NOT_YET] {
                    let more = value
                        .trim()
                        .strip_prefix(keyword)
                        .filter(|rest| rest.starts_with(char::is_whitespace));
                    if more.is_some() {
                        report.say(
                            &r.path,
                            r.line,
                            format!(
                                "{}'s `{field}` says `{keyword}` and then more; `{keyword}` is the whole value",
                                r.name
                            ),
                        );
                    }
                }
            }
            // How the lemma meets the item is said in the record, one reading
            // to a sentence and the lemma's order of the hypotheses, and a
            // field that says it wrongly is refused here, before any build
            // reads it.
            if let Err(why) = targets::sentence_lemmas(r) {
                report.say(
                    &r.path,
                    r.lines.get(METAMATH_READS).copied().unwrap_or(r.line),
                    format!("{} {}: {why}", r.header(), r.name),
                );
            }
            if let Err(why) = r.metamath_lists() {
                report.say(
                    &r.path,
                    r.lines.get(METAMATH_HYPOTHESES).copied().unwrap_or(r.line),
                    format!("{} {}'s metamath-hypotheses: {why}", r.header(), r.name),
                );
            }
            // A definition that introduces a symbol says what it stands for
            // in `defines`, and that is its statement: what follows from it
            // is a theorem of its own. A function says what an application of
            // it builds (`metamath-builds`), which is its statement in the
            // same way, as min's is
            // where set.mm has no minimum of its own. A word the readable
            // layer cannot yet state, collinear, states nothing, and its
            // `metamath-proof` says so with `none`.
            let states_nothing =
                matches!(r.metamath_provided(), Some(Provided::Nothing));
            if r.conclusions.is_empty()
                && !states_nothing
                && !r.fields.contains_key("defines")
                && !r.is_function()
            {
                report.say(&r.path, r.line, format!("{} has no `then` line", r.name));
            }
        }
        if r.kind == RecordKind::Method {
            if let Some(parts) = r.field("parts") {
                for part in PART_SPLIT.split(parts) {
                    let Some(word) = part.split_whitespace().next() else {
                        continue;
                    };
                    if !PART_MARKERS.contains(&word) {
                        report.say(
                            &r.path,
                            r.line,
                            format!(
                                "method {} declares part {}, which is not a part marker",
                                r.name,
                                repr(word)
                            ),
                        );
                    }
                }
            }
        }
    }
}

regex!(TARGET_HOLE, r"_(\d+)");
regex!(CONTEXT_TOKEN, r"@[a-z]+");

/// A notation record declares a pattern and, in `sort`, the sort of each
/// hole and of what it yields. What follows mechanically is checked here.
pub fn check_notation(report: &mut Report, records: &[Record]) {
    for r in records {
        if r.kind != RecordKind::Notation {
            continue;
        }
        let raw = match r.field("pattern") {
            Some(raw) if !raw.is_empty() => raw,
            _ => {
                report.say(
                    &r.path,
                    r.line,
                    format!("notation {} declares no pattern", r.name),
                );
                continue;
            }
        };
        let patterns = patterns_of(str::trim(raw));
        let counts: BTreeSet<usize> = patterns.iter().map(|p| holes_in(p)).collect();

        // `sort` is the one place a notation says what its holes take and
        // what it yields, so every notation says it, one sort per hole. The
        // parser's categories are read off it (`Signature::categories`).
        let mut want = patterns.first().map_or(0, |p| holes_in(p));
        match r.field("sort").map(str::trim).filter(|s| !s.is_empty()) {
            None => report.say(
                &r.path,
                r.line,
                format!(
                    "notation {} has no `sort` saying what its holes take and what it yields",
                    r.name
                ),
            ),
            Some(said) => match infer::signature(said) {
                Declined(d) => report.say(
                    &r.path,
                    r.line,
                    format!("notation {}: sort {}", r.name, d.reason()),
                ),
                Built(made) => want = made.holes(),
            },
        }

        // Every pattern of one record takes the same holes, so they must
        // agree on how many there are, and with its sort.
        if counts.len() != 1 || !counts.contains(&want) {
            let shown: Vec<String> = counts.iter().map(|c| c.to_string()).collect();
            report.say(
                &r.path,
                r.line,
                format!(
                    "notation {} has a sort for {want} hole(s) but its pattern(s) have [{}]",
                    r.name,
                    shown.join(", ")
                ),
            );
        }
        let (holes, yields) = categories_of(r);
        let holes: Vec<&str> = holes.iter().map(String::as_str).collect();
        let yields = yields.as_str();

        // A `metamath-builds` says what each pattern builds, one entry per pattern, so
        // the two lists have to line up and every hole has to be used. What
        // the entries name is checked against set.mm, which is not read here.
        if let Some(target) = r.metamath_target() {
            let entries: Vec<&str> = target
                .split(',')
                .map(str::trim)
                .filter(|e| !e.is_empty())
                .collect();
            if entries.len() != patterns.len() {
                report.say(
                    &r.path,
                    r.line,
                    format!(
                        "notation {} has {} pattern(s) but {} metamath-builds entr(ies)",
                        r.name,
                        patterns.len(),
                        entries.len()
                    ),
                );
            }
            for entry in entries {
                if entry == "folded" {
                    continue;
                }
                let used: BTreeSet<usize> = TARGET_HOLE
                    .captures_iter(entry)
                    .map(|c| c[1].parse().unwrap_or(0))
                    .collect();
                let all: BTreeSet<usize> = (1..=want).collect();
                if used.iter().any(|&n| n < 1 || n > want) {
                    report.say(
                        &r.path,
                        r.line,
                        format!(
                            "notation {} metamath-builds {} names a hole outside 1 to {want}",
                            r.name,
                            repr(entry)
                        ),
                    );
                } else if used != all
                    // A hole naming the group a context token takes the part
                    // from, as `H is a subgroup of G` names G, is left to it.
                    && !(CONTEXT_TOKEN.is_match(entry) && used.len() + 1 == want)
                    // The second size of a square matrix is its first, which
                    // the shapes hold (`checker::shapes::SQUARE`).
                    && !(SQUARE.contains(&r.name.as_str()) && used.len() + 1 == want)
                {
                    report.say(
                        &r.path,
                        r.line,
                        format!(
                            "notation {} metamath-builds {} leaves a hole out",
                            r.name,
                            repr(entry)
                        ),
                    );
                }
            }
        }

        // `commutes` says of each pattern, in order, whether its holes may
        // stand in another order: one of the field's three words, or two of
        // the pattern's holes named.
        if r.fields.contains_key("commutes") {
            let said = targets::commutes_said(r);
            if said.len() != patterns.len() {
                report.say(
                    &r.path,
                    r.line,
                    format!(
                        "notation {} has {} pattern(s) but {} commutes entr(ies)",
                        r.name,
                        patterns.len(),
                        said.len()
                    ),
                );
            }
            if said.contains(&None) {
                report.say(
                    &r.path,
                    r.line,
                    format!(
                        "notation {}: commutes says {}, where each entry is `yes`, `any order`, `any order of holes I and J` or `no`",
                        r.name,
                        repr(r.field_or_empty("commutes"))
                    ),
                );
            }
            for (p, entry) in patterns.iter().zip(&said) {
                let Some(Commutes::AnyOrderOf(i, j)) = entry else {
                    continue;
                };
                if i.max(j) >= &holes_in(p) {
                    report.say(
                        &r.path,
                        r.line,
                        format!(
                            "notation {}: commutes names hole {}, and the pattern {} has {}",
                            r.name,
                            i.max(j) + 1,
                            repr(p),
                            holes_in(p)
                        ),
                    );
                }
            }
        }

        // Associativity is needed exactly when the pattern can nest in
        // itself: both edges are holes, and what it yields fits those holes.
        for p in &patterns {
            let edges = p.starts_with('_') && p.ends_with('_');
            let nests = holes.contains(&yields)
                || (TERM_SORTS.contains(&yields) && holes.contains(&"any"));
            if edges && nests && !r.fields.contains_key("assoc") {
                report.say(
                    &r.path,
                    r.line,
                    format!(
                        "notation {} has a hole at each edge and yields {yields}, so {} can nest in itself and is ambiguous without an assoc",
                        r.name,
                        repr(p)
                    ),
                );
            }
            if !(edges && nests) && r.fields.contains_key("assoc") {
                report.say(
                    &r.path,
                    r.line,
                    format!(
                        "notation {} declares an assoc it does not need: {} cannot nest in itself",
                        r.name,
                        repr(p)
                    ),
                );
            }
        }
    }
}

/// A library function's name is not a word a notation writes.
///
/// A run of letters that is both would lex one way or the other by which list
/// the tokeniser tried first, and a reader could not tell which was meant.
pub fn check_functions(report: &mut Report, g: &Grammar) {
    for f in g.functions.values() {
        if g.words.contains(&f.name) {
            report.say(
                &f.path,
                f.line,
                format!(
                    "{} is a word a notation writes, so it cannot also name a function",
                    repr(&f.name)
                ),
            );
        }
    }
}

/// A definition that introduces a symbol says which, and is alone in it.
///
/// Most definitions name a word for something the library already has and
/// introduce nothing. One that introduces a symbol is the case decision 12
/// of `GOALS.md` is about, wanting a definitional axiom "syntactically
/// checked to introduce one new symbol and be eliminable". It says so with a
/// `symbol` field naming the token, and a `defines` field giving the term the
/// token stands for.
///
/// What is checked here is what the corpus knows about itself: that the two
/// fields come together, that the token is one word, that no two definitions
/// claim the same token, and that some notation actually reaches it. Whether
/// the token is already a label of the library, and whether the term parses
/// and closes over its own variables, wants the library — which this checker
/// does not read — and is checked where the library is.
pub fn check_symbols(report: &mut Report, records: &[Record]) {
    let mut claimed: IndexMap<String, &Record> = IndexMap::new();
    for r in records {
        if r.kind != RecordKind::Definition {
            continue;
        }
        let token = str::trim(r.field_or_empty("symbol"));
        let body = str::trim(r.field_or_empty("defines"));
        if !token.is_empty() && body.is_empty() {
            report.say(
                &r.path,
                r.line,
                format!(
                    "definition {}: introduces {} and says nothing it stands for",
                    r.name,
                    repr(token)
                ),
            );
        }
        if !body.is_empty() && token.is_empty() {
            report.say(
                &r.path,
                r.line,
                format!(
                    "definition {}: defines a term and names no symbol for it",
                    r.name
                ),
            );
        }
        if token.is_empty() {
            continue;
        }
        if token.split_whitespace().count() != 1 {
            report.say(
                &r.path,
                r.line,
                format!("definition {}: {} is not one token", r.name, repr(token)),
            );
            continue;
        }
        if let Some(other) = claimed.get(token) {
            report.say(
                &r.path,
                r.line,
                format!(
                    "definition {}: {} is already introduced by definition {}",
                    r.name,
                    repr(token),
                    other.name
                ),
            );
            continue;
        }
        claimed.insert(token.to_string(), r);
    }
    // A symbol nothing reaches is a symbol the corpus cannot write. The
    // constant a definition introduces is `c` and the token, by the naming
    // set.mm uses for every other one.
    let mut reached: IndexSet<&str> = IndexSet::new();
    for r in records {
        if r.kind == RecordKind::Notation {
            reached.extend(r.metamath_target_or_empty().split_whitespace());
        }
    }
    for (token, r) in &claimed {
        if !reached.contains(format!("c{token}").as_str()) {
            report.say(
                &r.path,
                r.line,
                format!(
                    "definition {}: nothing writes c{token}, so the symbol it introduces cannot be reached",
                    r.name
                ),
            );
        }
    }
}

/// Every statement in the database parses, and parses one way.
///
/// An item's statement is a formula in the same language as a claim, and
/// the elaborator matches one against the other, so a statement that does
/// not read is a defect wherever it is written. An item proved in this
/// corpus keeps its statement at the head of its proof file and has none
/// here.
pub fn check_statements(
    report: &mut Report,
    records: &[Record],
    env: Env,
    record_sorts: &IndexMap<usize, Sorts>,
) {
    for (i, r) in records.iter().enumerate() {
        // A record a phrase's define makes is read, and its problems told,
        // at the define (`structure::check_phrases`).
        if !r.kind.is_item() || r.phrase.is_some() {
            continue;
        }
        let sorts = &record_sorts[&i];
        for h in &r.hypotheses {
            if h.kind != Intro::Let {
                continue;
            }
            let body = Written::new(str::trim(&unlabel(&h.text)), &r.path, h.line);
            if let Some(said) = introduction_problem(&body, env, sorts) {
                report.say(
                    &r.path,
                    h.line,
                    format!("{} {}: {said}", r.header(), r.name),
                );
            }
        }
        let mut places: Vec<(&str, usize)> = r
            .hypotheses
            .iter()
            .filter(|h| h.kind == Intro::Assume)
            .map(|h| (h.text.as_str(), h.line))
            .collect();
        places.extend(r.conclusions.iter().map(|(t, n)| (t.as_str(), *n)));
        for (text, no) in places {
            for sentence in Written::new(unlabel(text), &r.path, no).sentences() {
                if let Err(p) = sentence.read(env.g, sorts) {
                    report.say(
                        &r.path,
                        no,
                        format!("{} {}: {}", r.header(), r.name, p.message),
                    );
                }
            }
        }
    }
}

/// A name an item treats as a number, a line of the item says what it is.
///
/// An item's statement holds of every value of its names, so a name it
/// leaves open is read as anything at all. An item that said `assume |X| =
/// k + 1` and never what k was held its hypotheses at k = −1 and X = ∅ and
/// not its conclusion, so no target could prove it. A name standing
/// where the notation wants a number, which nothing says anything of, is
/// that shape.
///
/// This asks what the lines say, not what the name's sort is: `k + 1` makes
/// k a number, and that is the use being asked about, not an answer to it.
/// A name is spoken for where a `let` says what it is, where a binder
/// introduces it, or where a line puts it in a set said to hold numbers, as
/// `n ∈ ℕ₀` does in `nat0-as-int`, a statement true of every n. The set
/// must say so itself, through a notation or a `let`: a set read as holding
/// numbers only because its elements are added tells the kernel nothing.
///
/// It asks whether anything is said, not whether enough is: `let k ∈ ℤ`
/// where the statement needs `k ∈ ℕ₀` passes here.
pub fn check_unsorted(
    report: &mut Report,
    records: &[Record],
    env: Env,
    record_sorts: &IndexMap<usize, Sorts>,
) {
    let mut shapes: IndexMap<NotationId, Vec<&Vec<String>>> = IndexMap::new();
    for n in &env.g.notations {
        shapes.entry(n.key_id).or_default().push(&n.holes);
        shapes.entry(n.record_id).or_default().push(&n.holes);
    }
    let wanted = |node: &Node, i: usize| -> BTreeSet<String> {
        shapes
            .get(&node.notation())
            .map(|all| {
                all.iter()
                    .filter(|h| i < h.len())
                    .map(|h| h[i].clone())
                    .collect()
            })
            .unwrap_or_default()
    };
    type Wanted<'w> = &'w dyn Fn(&Node, usize) -> BTreeSet<String>;
    fn bound(node: &Node, wanted: Wanted, out: &mut BTreeSet<String>) {
        for (i, kid) in node.children().iter().enumerate() {
            if wanted(node, i).contains("variable") {
                out.insert(kid.text().to_string());
            }
            bound(kid, wanted, out);
        }
    }
    fn open_numbers(
        node: &Node,
        spoken: &BTreeSet<String>,
        wanted: Wanted,
        out: &mut Vec<String>,
    ) {
        for (i, kid) in node.children().iter().enumerate() {
            let w = wanted(node, i);
            if kid.is_name()
                && !spoken.contains(kid.text().as_str())
                && w.len() == 1
                && w.contains("number")
            {
                out.push(kid.text().to_string());
            }
            open_numbers(kid, spoken, wanted, out);
        }
    }

    /// Each name a membership in `node` puts in a set of numbers, the set's
    /// sort read with what the `let` lines say (`probe`).
    fn put_in_numbers(
        node: &Node,
        notations: &infer::NotationSorts,
        probe: &mut infer::Reader,
        store: &mut infer::Store,
        line: usize,
        out: &mut BTreeSet<String>,
    ) {
        if let Some(sig) = notations.signature(node.notation()) {
            if sig.holes() == node.children().len() {
                for infer::MemberHoles { element, set } in sig.members() {
                    let named = &node.children()[element];
                    if !named.is_name() {
                        continue;
                    }
                    let held = probe.sort_of(
                        &node.children()[set],
                        line.into(),
                        &IndexMap::new(),
                        store,
                    );
                    if let infer::SortTerm::Set(inner) = store.find(&held) {
                        if store.find(&inner) == infer::NUMBER {
                            out.insert(named.text().to_string());
                        }
                    }
                }
            }
        }
        for kid in node.children() {
            put_in_numbers(kid, notations, probe, store, line, out);
        }
    }

    let notations = env.g.notation_sorts();
    for (i, r) in records.iter().enumerate() {
        if !r.kind.is_item() {
            continue;
        }
        let mut places: Vec<(&str, usize)> = r
            .hypotheses
            .iter()
            .filter(|h| h.kind == Intro::Assume)
            .map(|h| (h.text.as_str(), h.line))
            .collect();
        if r.kind.is_fact() {
            places.extend(r.conclusions.iter().map(|(t, n)| (t.as_str(), *n)));
        }
        let mut trees: Vec<(usize, Node)> = Vec::new();
        for (text, no) in places {
            for sentence in Written::new(unlabel(text), &r.path, no).sentences() {
                let Ok(tree) = sentence.read(env.g, &record_sorts[&i]) else {
                    continue; // check_statements says so
                };
                trees.push((no, tree));
            }
        }
        // What the `let` lines say, and every name a line puts in a set
        // they or a notation say holds numbers.
        let mut store = infer::Store::default();
        let lets = infer::read_lets(r, env, &mut store);
        let mut members: BTreeSet<String> = BTreeSet::new();
        for (no, tree) in &trees {
            let mut probe = infer::Reader::new(env, &r.path);
            probe.env = lets.env.clone();
            put_in_numbers(tree, &notations, &mut probe, &mut store, *no, &mut members);
        }
        let declared = settled(&lets, &store);
        for (no, tree) in &trees {
            let mut spoken: BTreeSet<String> =
                declared.keys().map(Symbol::to_string).collect();
            spoken.extend(members.iter().cloned());
            bound(tree, &wanted, &mut spoken);
            let mut found = Vec::new();
            open_numbers(tree, &spoken, &wanted, &mut found);
            let mut said: IndexSet<String> = IndexSet::new();
            for name in found {
                if said.insert(name.clone()) {
                    report.say(
                        &r.path,
                        *no,
                        format!(
                            "{} {}: {name} stands where a number goes, and no line says what {name} is",
                            r.header(), r.name
                        ),
                    );
                }
            }
        }
    }
}

/// What each form a `let` line takes is called (`introduction::Form`).
const INTRODUCTIONS: [&str; 13] = [
    "a membership",
    "a thing not in a set",
    "an arbitrary element",
    "an arbitrary set or point",
    "a function on a set",
    "a polynomial",
    "a function",
    "a function with a property",
    "a part of a set",
    "a group",
    "a graph",
    "a graph given in full",
    "a property",
];

/// The codomain a function's type ends on where it is one word, `f : A → B`
/// gives B; None for any other line.
fn codomain_word(body: &str) -> Option<&str> {
    let (name, typed) = body.split_once(':')?;
    let (_, codomain) = typed.rsplit_once('→')?;
    let codomain = codomain.trim();
    (one_word(name.trim()) && one_word(codomain)).then_some(codomain)
}

/// Whether `text` is one word.
fn one_word(text: &str) -> bool {
    !text.is_empty() && !text.contains(char::is_whitespace)
}

fn sort_name(word: &str) -> bool {
    TERM_SORTS.contains(&word)
        || matches!(word, "formula" | "function" | "property" | "variable")
}

/// Whether a `let` asserts something besides what it names, which is
/// `assume`'s to do (`SYNTAX.md`), and `introduction_problem` reports.
pub(in crate::checker) fn asserts(
    introduced: &Introduction,
    env: Env,
    sorts: &Sorts,
) -> bool {
    match &introduced.form {
        // A membership and a thing not in a set say what the name is and
        // nothing else: `let x ∈ A and x ≠ 0` fits the shape with "A and
        // x ≠ 0" after the sign.
        Form::Member | Form::NotIn(_) => {
            let pattern = match introduced.form {
                Form::Member => "_ ∈ _",
                _ => "_ ∉ _",
            };
            let Ok(node) = introduced.body.formula().and_then(|s| s.read(env.g, sorts))
            else {
                return false;
            };
            // `a ∉ X` reads as not (a ∈ X), the membership its parts are in.
            let parts = match (node.notation(), node.children()) {
                (LOGICAL_NOT, [inner]) => inner.children().to_vec(),
                _ => node.children().to_vec(),
            };
            !made_as(env.g, pattern, parts)
                .is_some_and(|made| made.shape() == node.shape())
        }
        // A part and a function on a set name a set after the sign or `on`:
        // `let X ⊆ A and B = B` writes a statement there. Read with no sorts
        // settled, so A may stand in a statement, it reads as one.
        Form::Part { whole: set, .. } | Form::FunctionOn { set, .. } => introduced
            .part(set)
            .formula()
            .and_then(|s| s.read(env.g, &Sorts::default()))
            .is_ok_and(|node| node.sort().is("formula")),
        _ => false,
    }
}

/// The report of a `let` that asserts besides naming (`asserts`).
fn says_more(body: &str) -> String {
    format!(
        "`let {}` says more than what it introduces is; a `let` asserts nothing, so write the rest on an `assume` line",
        prefix(body, 40)
    )
}

/// What is wrong with a `let` body, or None. Used for a proof's lines and
/// for an item's alike, since an item states its hypotheses the same way.
pub fn introduction_problem(
    introduction: &Written,
    env: Env,
    sorts: &Sorts,
) -> Option<String> {
    let body = introduction.text();
    let read = |written: &Written| written.formula().and_then(|s| s.read(env.g, sorts));
    let introduced = Introduction::read(introduction.clone());
    if let Form::Other = introduced.form {
        return Some(format!(
            "`let {}` is none of the {} introductions: {}",
            prefix(body, 40),
            INTRODUCTIONS.len(),
            INTRODUCTIONS.join(", ")
        ));
    }
    // A function's type is a function into a set, and nothing else: `let g
    // : Y → X is one-to-one` fits the shape with "X is one-to-one" for the
    // set, which is a statement, and the property it states was never asked
    // for.
    if let Form::Function = introduced.form {
        if let Ok(node) = read(introduction) {
            if node.notation() != FUNCTION_TYPE {
                return Some(format!(
                    "`let {}` says more than a function's type; a property of it follows `be`, as `let f : A → B be one-to-one`",
                    prefix(body, 40)
                ));
            }
        }
    }
    if asserts(&introduced, env, sorts) {
        return Some(says_more(body));
    }
    // A polynomial is one of set.mm's, a function from ℂ to ℂ whose values
    // its coefficients give, so its type says ℂ on both sides (`SYNTAX.md`,
    // a polynomial says what it takes).
    if let Form::Polynomial { typed, .. } = &introduced.form {
        let on_complex = |set: &Node| set.spelling() == COMPLEXES;
        if let Ok(node) = read(&introduced.part(typed)) {
            if let [_, from, to] = node.children() {
                if !(on_complex(from) && on_complex(to)) {
                    return Some(format!(
                        "`let {}` says a polynomial takes or gives something other than complex numbers; a polynomial is a function from ℂ to ℂ",
                        prefix(body, 40)
                    ));
                }
            }
        }
    }
    if let Form::FunctionBeing { .. } = introduced.form {
        if introduced.asserted(env.g, sorts).is_err() {
            return Some(format!(
                "`let {}` says the function is something no notation says a function is",
                prefix(body, 40)
            ));
        }
    }
    // A function's codomain is a set. A sort is a label for what kind of
    // thing a name is, and there is no set of formulas to map into: writing
    // one there says a property is a function, which it is not.
    if let Some(codomain) = codomain_word(body) {
        if sort_name(codomain) {
            return Some(format!(
                "`let {}` sends a function into {}, which is a sort and not a set; a property is introduced with `be a property of the elements of`",
                prefix(body, 40),
                repr(codomain)
            ));
        }
    }
    None
}

/// A `let` line carries an introduction, not a formula. It names something
/// and says what it is, and `introductions` is every form one takes; what it
/// asserts is only what `be` says of a function it names. `assume` takes a
/// formula, because it does assert.
pub fn check_introductions(
    report: &mut Report,
    thm: &Theorem,
    env: Env,
    known: &Known,
) {
    let mut lines: Vec<(Intro, &str, usize)> = thm
        .hypotheses
        .iter()
        .map(|h| (h.kind, h.text.as_str(), h.line))
        .collect();
    for s in &thm.steps {
        lines.extend(s.openers.iter().map(|o| (o.kind, o.text.as_str(), o.line)));
    }
    for (kind, text, no) in lines {
        if kind != Intro::Let {
            continue;
        }
        let body = text.trim_start();
        let body = body
            .strip_prefix("let")
            .filter(|r| r.starts_with(char::is_whitespace))
            .unwrap_or(body);
        let body = Written::new(str::trim(&unlabel(body)), &thm.path, no);
        // A library item may introduce a property; a theorem may not, as
        // the build cannot state a theorem over one (`SYNTAX.md`).
        if let Form::Property { .. } = Introduction::read(body.clone()).form {
            report.say(
                &thm.path,
                no,
                format!(
                    "`let {}` introduces a property, which only a library item may",
                    prefix(body.text(), 40)
                ),
            );
            continue;
        }
        if let Some(said) = introduction_problem(&body, env, &known.sorts) {
            report.say(&thm.path, no, said);
        }
    }
}
