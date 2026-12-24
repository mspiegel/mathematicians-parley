//! Every library item with a target, proved by citing it from nothing but
//! what it says.
//!
//! An item's statement is written by hand beside the set.mm theorem its
//! `target` names, and a citation of it is built from that theorem, with the
//! theorem's own hypotheses. So a proof citing it builds and verifies
//! whatever the item's hypotheses say, and an item that says less than the
//! theorem asks — `let k ∈ ℤ` where `hashgt0elex` asks k ∈ ℕ₀ — misstates
//! the lemma, and no proof citing it notices. This stage restates each such
//! item as a theorem of its own: its hypotheses, one of its conclusions, and
//! one step citing it from every hypothesis. That proof builds only where
//! what the item says gives its target what the target asks, and the verifier
//! checks what was built.
//!
//! The restatements are made from the records on every run and never
//! written, so there is no copy of a statement to drift from its record, and
//! an item added to the library is restated the day it is written.

use std::collections::BTreeSet;
use std::sync::Arc;

use indexmap::{IndexMap, IndexSet};

use super::build::metamath::{
    artifacts, Artifact, Libraries, Maker, DEFINITIONS, PROVED,
};
use super::{path_of, verify, FileText};
use crate::checker::{ConditionsAsked, PairsAsked};
use crate::corpus::{
    corpus, link_functions, parse_proof, Corpus, Hypothesis, Intro, ItemKind, Record,
    Theorem,
};
use crate::formula::notation_id::NotationId;
use crate::formula::page::{made_as, Sentence, Written};
use crate::formula::{Grammar, Node, Sorts, Span};
use crate::notations::{FUNCTIONS_FROM, MEMBERSHIP, NUMBER_SYSTEMS};
use crate::outcome::Built;
use crate::said::Said;
use crate::sorts::infer;
use crate::sorts::introduction::{Form, Introduction};
use crate::source::{Memory, Overlay, Source};
use crate::{checker, regex, sorts, targets, Checked};

/// The shapes a restatement asks about, read off a sentence's tree by what
/// the notation at its root builds in the kernel — `wb`, `wi`, `wrex` —
/// never by how it is spelt, and cut from the sentence where the parser read
/// each part (`Node::written`).
struct Shapes<'a> {
    g: &'a Grammar,
    /// The kernel constructor each notation builds, by its record's name.
    builds: IndexMap<NotationId, String>,
}

impl<'a> Shapes<'a> {
    fn new(records: &[Record], g: &'a Grammar) -> Shapes<'a> {
        let mut builds = IndexMap::new();
        for (name, entries) in targets::terms(records) {
            if let Some(head) = entries
                .iter()
                .flatten()
                .next()
                .and_then(|e| e.split_whitespace().last())
            {
                builds.insert(NotationId::of(&name), head.to_string());
            }
        }
        Shapes { g, builds }
    }

    /// The sentence's tree, and what its root builds where it builds
    /// anything.
    fn root(
        &self,
        sentence: &Sentence,
        sorts: &Sorts,
    ) -> Checked<(Node, Option<&str>)> {
        let tree = sentence.read(self.g, sorts)?;
        let head = self.builds.get(&tree.notation()).map(String::as_str);
        Ok((tree, head))
    }

    /// The two parts of a sentence whose root builds `head`, as written;
    /// None for a sentence whose root builds anything else.
    fn parts(
        &self,
        sentence: &Sentence,
        sorts: &Sorts,
        head: &str,
    ) -> Checked<Option<Sides>> {
        let (tree, built) = self.root(sentence, sorts)?;
        if built != Some(head) || tree.children().len() != 2 {
            return Ok(None);
        }
        Ok(tree.children()[0]
            .written(sentence.text())
            .zip(tree.children()[1].written(sentence.text()))
            .map(|(left, right)| Sides { left, right }))
    }

    /// `there is k ∈ ℤ with …`, `there are m ∈ ℤ and n ∈ ℤ with …`: each
    /// name with the sentence saying what it is in, and what is said of
    /// them, as written. The names are the holes the notation's `binds` line
    /// says it introduces, and each one's set the hole its `sort` says holds
    /// it. A name among the functions from X to Y is said to be one as `let`
    /// says it, `f : X → Y`.
    fn witnesses(&self, said: &Written, sorts: &Sorts) -> Checked<Option<Witnessed>> {
        // A claim of several sentences is their conjunction, and no "there
        // is".
        let sentences = said.sentences();
        let [sentence] = sentences.as_slice() else {
            return Ok(None);
        };
        let (tree, built) = self.root(sentence, sorts)?;
        if built != Some("wrex") {
            return Ok(None);
        }
        Ok(self.named(tree, sentence.text()))
    }

    /// The names a "there is" introduces, level by level, and what is said
    /// of them; None where its notation declares no names, or a part was
    /// not written in `sentence`.
    fn named(&self, mut tree: Node, sentence: &str) -> Option<Witnessed> {
        // A "there is" whose body is a "there is" again, as "there are m, n
        // ∈ ℤ with …" builds, names each of its levels' names in turn.
        let mut names = Vec::new();
        loop {
            let n = self.g.notations.iter().find(|n| {
                n.key_id == tree.notation()
                    && n.holes.len() == tree.children().len()
                    && n.binds.is_some()
            })?;
            let binds = n.binds.as_ref()?;
            let Built(sig) = infer::signature(n.sort.as_deref()?) else {
                return None;
            };
            let members = sig.members();
            for held in binds.held_of(&tree) {
                let set = members.iter().find(|m| m.element == held)?.set;
                let name_node = tree.children().get(held)?;
                let set_node = tree.children().get(set)?;
                names.push(Witness {
                    name: name_node.written(sentence)?,
                    membership: self.g.print(&self.membership(name_node, set_node)),
                });
            }
            let [body] = binds.body_of(&tree)[..] else {
                return None;
            };
            let body = tree.children().get(body)?.clone();
            if self.builds.get(&body.notation()).map(String::as_str) != Some("wrex") {
                return Some(Witnessed {
                    names,
                    said: self.said_of(&body, sentence)?,
                });
            }
            tree = body;
        }
    }

    /// What a "there is" says of its names, as written: the body's text, or,
    /// where the body joins a bound to the rest with the binder's own words,
    /// as "there exists δ > 0 such that P" joins δ > 0 to P, the two as
    /// sentences of their own, since "δ > 0 such that P" is no sentence.
    fn said_of(&self, body: &Node, sentence: &str) -> Option<String> {
        let conjunction =
            self.builds.get(&body.notation()).map(String::as_str) == Some("wa");
        if let ([bound, rest], true) = (body.children(), conjunction) {
            let (Some(Span { to: gap_from, .. }), Some(Span { from: gap_to, .. })) =
                (bound.span(), rest.span())
            else {
                return body.written(sentence);
            };
            // "q is a B" of a sentence "q is also a B" after the claim's is
            // put first in the body and was read of a text of its own, so it
            // is printed, not cut from this one.
            if gap_to < gap_from {
                return Some(format!(
                    "{}. {}",
                    self.g.print(bound),
                    rest.written(sentence)?
                ));
            }
            let between: String = sentence
                .chars()
                .skip(gap_from)
                .take(gap_to.saturating_sub(gap_from))
                .collect();
            if between.trim() != "and" {
                return Some(format!(
                    "{}. {}",
                    bound.written(sentence)?,
                    rest.written(sentence)?
                ));
            }
        }
        body.written(sentence)
    }

    /// The sentence saying a name a "there is" introduces is in its set:
    /// `k ∈ ℤ`, or for a function `f : X → Y`, as `let` says it.
    fn membership(&self, name: &Node, set: &Node) -> Node {
        let made = if set.notation() == FUNCTIONS_FROM {
            let mut held = vec![name.clone()];
            held.extend(set.children().iter().cloned());
            made_as(self.g, "_ : _ → _", held)
        } else {
            made_as(self.g, "_ ∈ _", vec![name.clone(), set.clone()])
        };
        made.expect("the membership notations")
    }
}

/// A name a `there is` introduces.
struct Witness {
    name: String,
    /// The sentence saying what it is in: `k ∈ ℤ`, or `f : X → Y`.
    membership: String,
}

/// What a "there is" says: the names it introduces, and what it says of
/// them, as written.
struct Witnessed {
    names: Vec<Witness>,
    said: String,
}

/// One theorem an item is restated as.
struct Restated {
    /// The line the theorem assumes, where a definition is unfolded from
    /// one side of it or from a case's condition.
    assumed: Option<String>,
    /// What the theorem claims, as written.
    claim: String,
    /// The line of the item's `then` it restates.
    at: usize,
}

/// The two sides of a sentence whose root joins two, as written.
struct Sides {
    left: String,
    right: String,
}

/// The steps naming what `there is` says there is: its sentences, the
/// membership of each name and then what is said of them, obtained by `how`.
fn obtaining(number: usize, there: &Witnessed, how: &str) -> String {
    let mut claim: Vec<String> = there
        .names
        .iter()
        .map(|w| format!("{}.", w.membership))
        .collect();
    claim.push(format!("{}.", there.said));
    let named: Vec<&str> = there.names.iter().map(|w| w.name.as_str()).collect();
    format!(
        "{number}.  {}\n    obtain {}{how}\n",
        claim.join(" "),
        named.join(", ")
    )
}

/// Where the restatements stand, as if they were proof files of the tree.
pub const RESTATED: &str = "tests/restated";

/// A proof file per library file, restating each of its items that has a
/// target. A sentence of an item that does not read is a defect.
///
/// A record may use a name no line of it introduces, as `nat0-as-int` says
/// `n ∈ ℕ₀ ↔ …` of every n, and a proof introduces every name it uses. So
/// each such name is introduced by `let … be an element`, which claims
/// nothing of it: a restatement that said more than its item would supply
/// what the item leaves out, and pass where the item says too little.
///
/// An item whose letters stand for statements, as `P or not P` does, or for
/// properties, as `{t ∈ X : P(t)}` does, is a schema a proof cannot restate:
/// a proof introduces a thing, never a statement, and a proof citing the
/// item does so at a formula of its own. Those are given back by name, in
/// the second list.
///
/// A definition says `A ↔ B`, and a step unfolds it one way from a line
/// saying the other, so each way is restated: from `assume A`, `B`, and from
/// `assume B`, `A`.
pub fn restatements(records: &[Record], g: &Grammar) -> Checked<Restatements> {
    let mut files: IndexMap<String, String> = IndexMap::new();
    // What each file imports: the items it cites, and the library functions
    // they apply or it unfolds.
    let mut heads: IndexMap<String, (Vec<String>, IndexSet<String>)> = IndexMap::new();
    let mut schemas: Vec<String> = Vec::new();
    let shapes = Shapes::new(records, g);
    for r in records {
        // A define of a phrase is made into a record whose statement is the
        // phrase and its meaning, with `biid` as target, so it says what its
        // target asks by construction; and its file may be any proof file,
        // where this stage reads the library alone.
        if !r.kind.is_item() || r.metamath_target().is_none() || r.phrase.is_some() {
            continue;
        }
        if says_of_statements(r, g) {
            schemas.push(r.qualified());
            continue;
        }
        let free = free_names(r, g)?;
        let module = r.module();
        let file = module.rsplit_once('/').map_or(module, |(_, file)| file);
        // Each file restates the items of one library file, and cites them,
        // so it imports each as any proof citing it does, and each library
        // function its statements apply. A theorem restating an item takes
        // the item's name, so the item is imported under another: a file
        // gives each name once.
        let key = format!("{RESTATED}/{file}.proof");
        let head = heads.entry(key.clone()).or_default();
        head.1.extend(applied_functions(r, g));
        for phrase in written_phrases(r, g)? {
            let header = records
                .iter()
                .find(|d| d.phrase.is_some() && d.qualified() == phrase)
                .map_or("definition".to_string(), Record::header);
            let line = format!("import {header} {phrase}");
            if !head.0.contains(&line) {
                head.0.push(line);
            }
        }
        let kind = ItemKind::of_record(r);
        let cited = if r.is_function() {
            head.1.insert(r.name.clone());
            r.name.clone()
        } else {
            let alias = format!("{file}-{}", r.name);
            head.0.push(format!(
                "import {} {} as {alias}",
                r.header(),
                r.qualified()
            ));
            alias
        };
        let text = files.entry(key).or_default();
        let prefix = kind.prefix();
        let sorts = sorts::sorts_of_record(r, crate::sorts::Env { g, scopes: &[] });
        // The item's assumptions, and what its `let` lines claim, are what
        // the step cites it from, as a proof citing it names the lines that
        // say them, but for a membership in a number system, which is said
        // once, and a function's type, which declares the function and is
        // asked for by nothing (`unasked`).
        let mut cited_lines: Vec<&Hypothesis> = Vec::new();
        for h in &r.hypotheses {
            let claims = h.kind == Intro::Assume || is_claim(&h.text);
            if claims && !unasked(r, h, g, &sorts)? {
                cited_lines.push(h);
            }
        }
        // A step citing an item says what each of its names stands for,
        // which here is itself.
        let about = {
            let names: Vec<String> = let_names(r)
                .into_iter()
                .chain(free.iter().cloned())
                .collect();
            let said: Vec<String> =
                names.iter().map(|x| format!("{x} := {x}")).collect();
            if said.is_empty() {
                String::new()
            } else {
                format!(" {}", said.join(", "))
            }
        };
        let mut ways: Vec<Restated> = Vec::new();
        for conclusion in &r.conclusions {
            let at = conclusion.line();
            let claim = conclusion
                .text()
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ");
            let said = conclusion.sentences();
            let sides = match said.as_slice() {
                [one] => shapes.parts(one, &sorts, "wb")?,
                _ => None,
            };
            let mut cases: Vec<Sides> = Vec::new();
            for s in &said {
                cases.extend(shapes.parts(s, &sorts, "wi")?);
            }
            if let (true, Some(sides)) = (r.kind.unfolds(), sides) {
                ways.push(Restated {
                    assumed: Some(sides.left.clone()),
                    claim: sides.right.clone(),
                    at,
                });
                ways.push(Restated {
                    assumed: Some(sides.right),
                    claim: sides.left,
                    at,
                });
            } else if r.kind.unfolds() && !cases.is_empty() && cases.len() == said.len()
            {
                // A definition by cases is unfolded one case at a time, from
                // a line saying its condition.
                for case in cases {
                    ways.push(Restated {
                        assumed: Some(case.left),
                        claim: case.right,
                        at,
                    });
                }
            } else {
                ways.push(Restated {
                    assumed: None,
                    claim,
                    at,
                });
            }
        }
        for (n, way) in ways.iter().enumerate() {
            let Restated { assumed, claim, at } = way;
            let name = if n == 0 {
                r.name.clone()
            } else {
                format!("{}-{}", r.name, n + 1)
            };
            text.push_str(&format!("theorem {name}\n"));
            for x in &free {
                text.push_str(&format!("  let {x} be an element\n"));
            }
            for h in &r.hypotheses {
                text.push_str(&format!("  {} {}\n", h.kind.as_str(), h.text));
            }
            for range in &r.ranges {
                text.push_str(&format!("  {}\n", range.text));
            }
            // A conclusion is said of the lines above it, so the step cites
            // only those: a `let` below it introduces what a later
            // conclusion speaks of.
            let mut from: Vec<String> = cited_lines
                .iter()
                .filter(|h| h.line < *at)
                .filter_map(|h| h.label.clone())
                .collect();
            let mut steps: Vec<String> = Vec::new();
            if let Some(side) = assumed {
                text.push_str(&format!("  assume {side}    (R1)\n"));
                // What a line says there is, a step names before it is used,
                // as a proof reads a "there is" it was given.
                match shapes.witnesses(&Written::new(side, &r.path, r.line), &sorts)? {
                    Some(there) => {
                        steps.push(obtaining(steps.len() + 1, &there, " from R1"));
                        from.push(steps.len().to_string());
                    }
                    None => from.push("R1".to_string()),
                }
            }
            let item = format!("{prefix}:{cited}{about}");
            let from_text = if from.is_empty() {
                String::new()
            } else {
                format!(", from {}", from.join(", "))
            };
            text.push_str(&format!("  then {claim}\n\n"));
            // A claim that there is something is obtained from the item,
            // named, and exhibited, as a proof citing it does.
            match shapes.witnesses(&Written::new(claim, &r.path, r.line), &sorts)? {
                Some(there) => {
                    let n = steps.len() + 1;
                    let how = format!(": {item}{from_text}\n");
                    let got = obtaining(n, &there, &how);
                    steps.push(got.trim_end_matches('\n').to_string() + "\n");
                    steps.push(format!("{}.  {claim}\n    exhibit, from {n}\n", n + 1));
                }
                None => {
                    let n = steps.len() + 1;
                    steps.push(format!("{n}.  {claim}\n    {item}{from_text}\n"));
                }
            }
            text.push_str(&steps.join("\n"));
            text.push('\n');
        }
    }
    let files = files
        .into_iter()
        .map(|(key, body)| {
            let (items, applied) = &heads[&key];
            let mut head = String::new();
            for line in items {
                head.push_str(line);
                head.push('\n');
            }
            for name in applied {
                let item = &g.functions[name].item;
                let keyword = records
                    .iter()
                    .find(|r| r.qualified() == *item)
                    .map_or("definition".to_string(), Record::header);
                head.push_str(&format!("import {keyword} {item}\n"));
            }
            FileText {
                path: key,
                text: format!("{head}\n{body}"),
            }
        })
        .collect();
    Ok(Restatements { files, schemas })
}

/// What `restatements` makes of the library.
pub struct Restatements {
    /// A proof file per library file.
    pub files: Vec<FileText>,
    /// The items that state a schema, which no proof restates, by name.
    pub schemas: Vec<String>,
}

/// Whether the reading of a record's lines makes one of its names a
/// statement, or a property, which is a statement about a thing: neither is
/// something a proof can introduce.
fn says_of_statements(r: &Record, g: &Grammar) -> bool {
    let mut store = infer::Store::default();
    let reader =
        infer::read_record(r, crate::sorts::Env { g, scopes: &[] }, &mut store);
    reader.env.values().any(|term| {
        matches!(
            store.find(term),
            infer::SortTerm::Atom(infer::Atom::Formula) | infer::SortTerm::Property(_)
        )
    })
}

/// The names a record's `let` lines introduce, in order.
fn let_names(r: &Record) -> Vec<String> {
    r.hypotheses
        .iter()
        .filter(|h| h.kind == Intro::Let)
        .flat_map(|h| Introduction::read(h.body(&r.path)).names())
        .collect()
}

/// The library functions a record's statement applies, which a proof
/// restating it imports.
fn applied_functions(r: &Record, g: &Grammar) -> Vec<String> {
    // Applied: the name written with a bracket after it, as the front end
    // lexes the record's formulas.
    let tokens = sorts::written_tokens(&sorts::record_formulas(r), g);
    g.functions
        .keys()
        .filter(|name| {
            tokens.iter().any(|line| {
                line.windows(2)
                    .any(|w| &w[0].text == *name && w[1].text == "(")
            })
        })
        .cloned()
        .collect()
}

/// The names a record's formulas use that none of its `let` lines
/// introduces and no binder in them binds, in the order they first appear.
fn free_names(r: &Record, g: &Grammar) -> Checked<Vec<String>> {
    let introduced: BTreeSet<String> = let_names(r).into_iter().collect();
    let trees = record_trees(r, g)?;
    let mut out: Vec<String> = Vec::new();
    for tree in trees {
        {
            let nodes = tree.walk();
            let bound: BTreeSet<&str> = nodes
                .iter()
                .filter(|n| n.is_name() && n.sort().is("variable"))
                .map(|n| n.text().as_str())
                .collect();
            // A library function's name is the library's, and free in no
            // item that applies it.
            for n in &nodes {
                if n.is_name()
                    && !bound.contains(n.text().as_str())
                    && !introduced.contains(n.text().as_str())
                    && !g.functions.contains_key(n.text().as_str())
                    && !out.iter().any(|o| *o == n.text())
                {
                    out.push(n.text().to_string());
                }
            }
        }
    }
    Ok(out)
}

/// What a record's lines say, read: what each `let` line asserts, each
/// other hypothesis, and each conclusion.
fn record_trees(r: &Record, g: &Grammar) -> Checked<Vec<Node>> {
    let sorts = sorts::sorts_of_record(r, crate::sorts::Env { g, scopes: &[] });
    let mut trees: Vec<Node> = Vec::new();
    for h in &r.hypotheses {
        let body = h.body(&r.path);
        match h.kind {
            Intro::Let => trees.extend(Introduction::read(body).asserted(g, &sorts)?),
            _ => trees.extend(read_all(&body, g, &sorts)?),
        }
    }
    for said in r.stated() {
        trees.extend(read_all(&said, g, &sorts)?);
    }
    Ok(trees)
}

/// The phrases a record's lines write, by the define that gives each: a
/// restatement writes them too, and a file writes a phrase only where it
/// imports it.
fn written_phrases(r: &Record, g: &Grammar) -> Checked<Vec<String>> {
    let mut out: Vec<String> = Vec::new();
    for tree in record_trees(r, g)? {
        for n in tree.walk() {
            let name = n.notation_name().to_string();
            if g.phrases.contains(&name) && !out.contains(&name) {
                out.push(name);
            }
        }
    }
    Ok(out)
}

/// Each sentence of a claim, read.
fn read_all(written: &Written, g: &Grammar, sorts: &Sorts) -> Checked<Vec<Node>> {
    written
        .sentences()
        .iter()
        .map(|s| s.read(g, sorts))
        .collect()
}

/// Whether a `let` line claims something a step may cite, as `let k ∈ ℕ₀`
/// does, rather than only naming a thing, as `let X be a set` does.
/// Whether a record's line is a `let` no citation of the item asks for: a
/// letter in a number system, `let n ∈ ℕ`, which says the membership once
/// (`citing::said_once`), or a function's type, `let f : D → ℝ`, which
/// declares the function (`GRAMMAR.md`), or a matrix or vector's set, `let
/// A be an n × n matrix over ℝ`, which says its membership once. A citation
/// of any of them would be one for nothing. `let E be a function on X` says
/// what an item asks, and is cited. A membership of a range says more than
/// the range's integers, and is asked for.
fn unasked(r: &Record, h: &Hypothesis, g: &Grammar, sorts: &Sorts) -> Checked<bool> {
    if h.kind != Intro::Let {
        return Ok(false);
    }
    let introduced = Introduction::read(h.body(&r.path));
    if matches!(
        introduced.form,
        Form::Function | Form::Matrix { .. } | Form::Vector { .. }
    ) {
        return Ok(true);
    }
    let asserted = introduced.asserted(g, sorts)?;
    let [said] = asserted.as_slice() else {
        return Ok(false);
    };
    Ok(said.notation() == MEMBERSHIP
        && said
            .children()
            .get(1)
            .is_some_and(|set| set.notation() == NUMBER_SYSTEMS))
}

/// Whether a record's line claims something: any but a thing named of a
/// sort, a set, a point, an element, a group, a graph or a property.
fn is_claim(text: &str) -> bool {
    let body = sorts::unlabel(text);
    let named = Introduction::read(Written::new(str::trim(&body), "", 0)).form;
    !matches!(
        named,
        Form::Set(_)
            | Form::Point(_)
            | Form::Element(_)
            | Form::Group { .. }
            | Form::Graph(_)
            | Form::Property { .. }
    )
}

/// Build every restatement and verify what was built.
pub fn run(source: &dyn Source, libraries: Option<&Libraries>) -> Said {
    restated(source, libraries, true)
}

/// What `run` says after the files `edited` were changed, for asking whether
/// an edit is reported. Building and verifying read nothing under `docs/`,
/// so where every edit is there what they say is what they said before, and
/// only the list of items not restated is compared.
pub fn run_edited(
    source: &dyn Source,
    libraries: Option<&Libraries>,
    edited: &[String],
) -> Said {
    let built = !edited.iter().all(|path| path.starts_with("docs/"));
    restated(source, libraries, built)
}

/// Every restatement `wanted` built, and what was built verified with the
/// library files it includes: green where each builds and verifies. The
/// checker reads what is built first, the records and the restatements' own
/// files, as it reads the corpus before a build, and the build builds from
/// what it read.
fn built_and_verified(
    source: &dyn Source,
    files: &[FileText],
    wanted: &[Artifact],
    libraries: &Libraries,
) -> Said {
    let mut said = Said::default();
    let mut made: Vec<FileText> = Vec::new();
    {
        let records = match Memory::copy(source, &["corpus"]) {
            Ok(records) => records,
            Err(e) => {
                return Said {
                    printed: String::new(),
                    complained: format!("the corpus cannot be read: {e}\n"),
                    status: 2,
                }
            }
        };
        let mut read = Overlay::new(&records);
        for FileText { path, text } in files {
            read.write(path, text.clone().into_bytes());
        }
        // A restatement gives every letter its value on purpose, so no pair
        // is asked whether it does work (`checker::PairsAsked`); and its one
        // step repeats the item's statement, whose partial operations are
        // not asked their conditions, as a theorem's statement's are not
        // (`checker::ConditionsAsked`).
        let all = |_: &Theorem| true;
        let ask = crate::checker::Ask {
            wanted: &all,
            pairs: PairsAsked::No,
            conditions: ConditionsAsked::No,
        };
        let checked = match checker::front(&read, &ask) {
            Ok(front) => front.checked,
            Err(out) => return out,
        };
        let mut maker = Maker::new(source, &checked, libraries);
        for artifact in wanted {
            match maker.make(artifact) {
                Ok(text) => made.push(FileText {
                    path: artifact.path(),
                    text,
                }),
                Err(problem) => {
                    said.printed += &format!("{problem}\n");
                }
            }
        }
    }
    let unbuilt = wanted.len() - made.len();
    if unbuilt > 0 {
        said.printed += &format!(
            "\n{unbuilt} of {} library items do not give their metamath-proof what it asks\n",
            wanted.len()
        );
        said.status = 1;
        return said;
    }
    let mut built = Overlay::new(source);
    let mut paths = vec![path_of(DEFINITIONS), path_of(PROVED)];
    for FileText { path, text } in made {
        built.write(&path, text.into_bytes());
        paths.push(path);
    }
    verify::run(&built, &paths, Some(libraries))
}

/// Build every restatement and verify what was built, where `build` asks
/// for it, and compare what no proof restates with what METAMATH.md
/// lists.
fn restated(source: &dyn Source, libraries: Option<&Libraries>, build: bool) -> Said {
    let fail = |message: String| Said {
        printed: String::new(),
        complained: format!("{message}\n"),
        status: 2,
    };
    let Some(libraries) = libraries else {
        return Said {
            printed:
                "set.mm not found; say where it is with SET_MM, or leave a copy or a \
                      link at the root of the working tree\n"
                    .into(),
            complained: String::new(),
            status: 2,
        };
    };
    let found = match corpus(source) {
        Ok(found) => found,
        Err(problem) => return fail(problem.to_string()),
    };
    let g = match Grammar::load(&found.records) {
        Ok(g) => g,
        Err(problem) => return fail(problem.to_string()),
    };
    // The library and the restatements alone: a restatement cites the
    // library and nothing else, and read beside the corpus's own proofs its
    // theorem would compete with them for the labels a stem allows.
    let mut all = Corpus {
        records: found.records.clone(),
        ..Corpus::default()
    };
    let Restatements { files, schemas } = match restatements(&found.records, &g) {
        Ok(made) => made,
        Err(problem) => return fail(problem.to_string()),
    };
    for FileText { path, text } in &files {
        match parse_proof(path, text, all.scopes.len()) {
            Ok((scope, theorems)) => {
                all.scopes.push(scope);
                all.theorems.extend(theorems.into_iter().map(Arc::new));
            }
            Err(problem) => return fail(problem.to_string()),
        }
    }
    // A restatement imports each library function it applies as it imports
    // any item, and the records say which of its imports are functions.
    if let Some((path, no, message)) = link_functions(&all.records, &mut all.scopes)
        .into_iter()
        .next()
    {
        return fail(format!("{path}:{no}  {message}"));
    }
    let wanted: Vec<Artifact> = artifacts(&all)
        .into_iter()
        .filter(|a| a.name.starts_with(RESTATED))
        .collect();

    let mut said = Said::default();
    if build {
        let built = built_and_verified(source, &files, &wanted, libraries);
        if !built.green() {
            return built;
        }
    }
    // What is skipped is written up, and only that (GOALS.md, decision 17).
    let text = source.read_text("docs/METAMATH.md").unwrap_or_default();
    let Some(listed) = unrestated(&text) else {
        return fail(format!(
            "docs/METAMATH.md has no paragraph \"{UNRESTATED}\""
        ));
    };
    let skipped: BTreeSet<String> = schemas.into_iter().collect();
    let mut problems: Vec<String> = skipped
        .difference(&listed)
        .map(|name| {
            format!("{name} states a schema no proof restates, and METAMATH.md does not list it")
        })
        .collect();
    problems.extend(listed.difference(&skipped).map(|name| {
        format!("METAMATH.md lists {name} as not restated, and it is restated")
    }));
    if !problems.is_empty() {
        return fail(problems.join("\n"));
    }
    said.printed += &format!(
        "all {} restated library items build and verify\n",
        wanted.len()
    );
    said
}

/// The paragraph of `METAMATH.md` naming the items no proof restates.
const UNRESTATED: &str = "Library items no proof restates.";

regex!(NAMED_ITEM, r"`(stdlib/[^`\s]+)`");

/// The items that paragraph names, from its bold opening to the next
/// paragraph that opens bold or the next heading; None where it is missing.
fn unrestated(text: &str) -> Option<BTreeSet<String>> {
    let start = text.find(&format!("**{UNRESTATED}**"))?;
    let rest = &text[start + UNRESTATED.len() + 4..];
    let end = rest
        .find("\n**")
        .into_iter()
        .chain(rest.find("\n#"))
        .min()
        .unwrap_or(rest.len());
    Some(
        NAMED_ITEM
            .captures_iter(&rest[..end])
            .map(|c| c[1].to_string())
            .collect(),
    )
}
