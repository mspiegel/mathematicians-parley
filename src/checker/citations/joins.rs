//! Recursions cited, joins, function types and codomains.

use super::*;
use crate::checker::formulas::define_labels;
use crate::checker::shapes::Shape;
use crate::citing;
use crate::corpus::{proof, ArgumentRole, DefineLine, HeadArgument, Recursion};
use crate::formula::page::chain_links;
use crate::formula::Sorts;
use crate::matching;
use crate::methods::membership::Range;
use crate::methods::{matrix_membership, membership};
use crate::sorts::introduction::Entries;
use crate::sorts::{cited_defines, file_definitions, statement_definitions};

/// A theorem stated over a sequence it defines by recursion speaks of that
/// sequence, and a step citing it speaks of its own sequence of the name,
/// as the build reads it (`Elaborator::in_its_names`). The citation holds
/// only where the two are one recursion: the same names in the same order,
/// each with the same value at 0 and the same rule at k + 1, once the
/// letters the citation fills are put in and the index is read as the
/// citing define's. Otherwise what the theorem says is about another
/// sequence.
pub fn check_recursions_cited(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    for step in &thm.steps {
        let mut citations: Vec<(usize, String, Option<Cited>)> = Vec::new();
        if let Some(named) = step.just.cited_item() {
            citations.push((step.just.line, named, cited(step, library, known)));
        }
        for req in &step.requires {
            if let Some((named, _)) = req.cited_item() {
                let read = cited_requires(step, req, library, known);
                citations.push((req.line, named, read));
            }
        }
        // A citation no group reads is `check_conclusion`'s and
        // `check_requires`'s to report.
        for (line, named, read) in citations {
            let Some(read) = read else {
                continue;
            };
            let (Some(Item::Theorem(other)), Some(sorts)) =
                (library.item(&read.item), library.proved_sorts(&read.item))
            else {
                continue;
            };
            let theirs = FunctionsNamed {
                defines: statement_definitions(other, known.env, sorts),
                trees: library.stated_as_written(&read.item),
            }
            .alone(known);
            if !theirs.is_empty() {
                let ours = FunctionsNamed::said(step, line, &read.item, known);
                let ours = ours.alone(known);
                if let Some(why) = domain_differs(&ours, &theirs, &read.binding, known)
                {
                    report.say(
                        &thm.path,
                        line,
                        format!("{} cites {named}, {why}", step.called()),
                    );
                }
            }
            for (theirs_line, theirs) in other.stated_recursions() {
                let theirs_at = (theirs_line, &theirs);
                if let Some(why) = recursion_differs(
                    thm,
                    other,
                    sorts,
                    theirs_at,
                    &read.binding,
                    known,
                ) {
                    report.say(
                        &thm.path,
                        line,
                        format!(
                            "{} cites {named}, which is stated over {}, defined by recursion there; {why}",
                            step.called(),
                            theirs.names.join(", ")
                        ),
                    );
                }
            }
        }
    }
}

/// The sentences a citation compares on one of its two sides, and what the
/// names in them stand for.
struct FunctionsNamed {
    trees: Vec<Node>,
    defines: matching::Definitions,
}

/// A function of one argument a sentence names alone, `f is a function on
/// D`, by its rule and the domain its define gives it on, each written out.
struct NamedAlone {
    name: String,
    rule: Node,
    domain: Node,
}

impl FunctionsNamed {
    /// What the citation of `item` on `line` says, the step's own or a
    /// requires line's: its claim and the lines it names, with the defines
    /// it names.
    fn said(step: &Step, line: usize, item: &str, known: &Known) -> FunctionsNamed {
        let req = step.requires.iter().find(|r| r.line == line);
        let (claim, refs) = match req {
            Some(req) => (&req.fact, req.lines()),
            None => (&step.claim, &step.just.refs[..]),
        };
        let mut trees: Vec<Node> = known.whole_as_written(claim).into_iter().collect();
        let scope = known.scope(step);
        for stated in refs.iter().filter_map(|r| scope.get(r)) {
            trees.extend(known.says(stated).iter().map(|s| s.written.clone()));
        }
        FunctionsNamed {
            trees,
            defines: (*known.citing_item(refs, Some(item))).clone(),
        }
    }

    /// Each function of one argument the sentences name alone. One only
    /// applied, f(x), is not among them: its rule at x is what the citation
    /// compares, and x is asked to be in its domain apart
    /// (`check_define_domains`).
    fn alone(&self, known: &Known) -> Vec<NamedAlone> {
        let binders = &known.ctx.binders;
        let mut names = BTreeSet::new();
        for tree in &self.trees {
            names_alone(tree, &mut names);
        }
        names
            .into_iter()
            .filter_map(|name| {
                let Some(matching::Defined::Rule(rule)) = self.defines.get(&name)
                else {
                    return None;
                };
                let ([arg], false) = (rule.read.as_slice(), rule.is_map_of_two())
                else {
                    return None;
                };
                let value = Node::property(&arg.name.text(), rule.body.clone());
                Some(NamedAlone {
                    rule: expand(&value, &self.defines, binders),
                    domain: expand(&arg.domain, &self.defines, binders),
                    name,
                })
            })
            .collect()
    }
}

/// Each name in `node` that is not what an application applies.
fn names_alone(node: &Node, out: &mut BTreeSet<String>) {
    if node.is_name() {
        out.insert(node.text().to_string());
    }
    let applied = usize::from(matching::applies(node) && node.children()[0].is_name());
    for child in &node.children()[applied..] {
        names_alone(child, out);
    }
}

/// Whether what `item` asks and concludes speaks of its function `letter`
/// itself, `f is continuous at c` or `lim(x → c) f(x)`, and not only of its
/// values at points, `Σ(k ∈ D) f(k)`. What is said of the function itself may
/// turn on its domain: x ↦ x has a limit at 0 on ℝ, and on [0, 1] has none.
/// So only an item speaking of the values alone is cited for a function on a
/// set holding the item's.
pub(super) fn speaks_of(item: &str, letter: &str, library: &Library) -> bool {
    let Some(groups) = library.groups(item) else {
        return false;
    };
    let mut names = BTreeSet::new();
    for tree in groups.iter().flat_map(|g| g.asked().chain(&g.gives)) {
        names_alone(tree, &mut names);
    }
    names.contains(letter)
}

/// How a function `ours` names alone differs in its domain from the one of
/// the theorem, `theirs`, that it is read as. The two are compared by their
/// rules, and a rule standing alone does not say where it is given: f(x) =
/// 2·x on ℤ is a function on ℤ, and g(x) = 2·x on {1, 2} is not. None where
/// each function has one of the theorem's of its rule and domain, `binding`
/// put in, or none of its rule.
fn domain_differs(
    ours: &[NamedAlone],
    theirs: &[NamedAlone],
    binding: &Binding,
    known: &Known,
) -> Option<String> {
    let at = |t: &Node| substitute_apart(t, binding, known.ctx);
    ours.iter().find_map(|g| {
        let same_rule: Vec<&NamedAlone> = theirs
            .iter()
            .filter(|f| known.alike(&at(&f.rule), &g.rule))
            .collect();
        let f = same_rule.first()?;
        let meets = same_rule
            .iter()
            .any(|f| known.alike(&at(&f.domain), &g.domain));
        (!meets).then(|| {
            format!(
                "which is stated of {} on {}, and {} here is on {}",
                f.name,
                known.print(&at(&f.domain)),
                g.name,
                known.print(&g.domain)
            )
        })
    })
}

/// The define by recursion of `thm` that gives the first of the sequences
/// `theirs` gives, with its parts; None where it has none.
pub(super) fn our_recursion<'t>(
    thm: &'t Theorem,
    theirs: &Recursion,
) -> Option<(&'t DefineLine, Recursion)> {
    thm.defines
        .iter()
        .find_map(|d| match define_parts(&d.text) {
            Built(DefineParts::Recursion(r)) if r.names.contains(&theirs.names[0]) => {
                Some((d, r))
            }
            _ => None,
        })
}

/// Each recursion the theorem a citation names is stated over, by the
/// label of its define, with the define of the citing proof that is the
/// same recursion (`recursion_differs`), by its label (`Cited::recursions`).
/// One the citing proof has none the same of is `check_recursions_cited`'s
/// to report.
pub(super) fn recursions_met(
    read: &Cited,
    known: &Known,
    library: &Library,
) -> IndexMap<String, String> {
    let (Some(Item::Theorem(other)), Some(sorts)) =
        (library.item(&read.item), library.proved_sorts(&read.item))
    else {
        return IndexMap::new();
    };
    let thm = known.thm;
    let mut out = IndexMap::new();
    for (theirs_line, theirs) in other.stated_recursions() {
        let same = recursion_differs(
            thm,
            other,
            sorts,
            (theirs_line, &theirs),
            &read.binding,
            known,
        )
        .is_none();
        let theirs_define = other.defines.iter().find(|d| d.line == theirs_line);
        if let (true, Some(t), Some((o, _))) =
            (same, theirs_define, our_recursion(thm, &theirs))
        {
            out.insert(t.label.clone(), o.label.clone());
        }
    }
    out
}

/// How the citing proof's sequences differ from those `theirs`, a define by
/// recursion of the theorem `other` on its line `theirs_line`, read with
/// `sorts`, gives: in the names, or in the first value or rule that is not
/// the same once `binding` is put in and the index renamed. None where they
/// are one recursion.
pub(super) fn recursion_differs(
    thm: &Theorem,
    other: &Theorem,
    sorts: &Sorts,
    (theirs_line, theirs): (usize, &Recursion),
    binding: &Binding,
    known: &Known,
) -> Option<String> {
    let Some((define, ours)) = our_recursion(thm, theirs) else {
        return Some(format!(
            "this proof defines no {} by recursion",
            theirs.names[0]
        ));
    };
    let label = &define.label;
    if ours.names != theirs.names {
        return Some(format!(
            "{label} here gives {}, and the theorem's define gives {}",
            ours.names.join(", "),
            theirs.names.join(", ")
        ));
    }
    let shape = |r: &Recursion| -> Vec<(ArgumentRole, String)> {
        r.arguments
            .iter()
            .map(|a| (a.role, a.domain.clone()))
            .collect()
    };
    if shape(&ours) != shape(theirs) || ours.rules.len() != theirs.rules.len() {
        return Some(format!(
            "{label} here takes other arguments or gives other rules than the theorem's define"
        ));
    }
    if let Some(name) = theirs.names.iter().find(|n| {
        binding
            .get(&Symbol::of(n))
            .is_some_and(|put| !put.is_name() || put.text().as_str() != n.as_str())
    }) {
        return Some(format!(
            "the citation puts {} for {name}, which the theorem's define gives",
            known.print(&binding[&Symbol::of(name)])
        ));
    }
    let env = known.env;
    let g = env.g;
    // What the names in the rules stand for in each theorem: two rules
    // spelt alike are one where these are.
    let their_defines = statement_definitions(other, env, sorts);
    let mut our_defines = file_definitions(thm, env);
    let labels: Vec<String> = thm.defines.iter().map(|d| d.label.clone()).collect();
    our_defines.extend(cited_defines(thm, env, &known.sorts, &labels));
    let their_meaning = |t: &Node, put: &Binding| {
        let out = expand(t, &their_defines, &known.ctx.binders);
        standard(&substitute_apart(&out, put, known.ctx), known.ctx)
    };
    let our_meaning =
        |t: &Node| standard(&expand(t, &our_defines, &known.ctx.binders), known.ctx);
    let mut theirs_local = sorts.clone();
    let mut ours_local = known.sorts.clone();
    let mut put = binding.clone();
    for (a, b) in theirs.arguments.iter().zip(&ours.arguments) {
        if a.role == ArgumentRole::Index {
            theirs_local.insert(Symbol::of(&a.letter), Sort::of("number"));
            ours_local.insert(Symbol::of(&b.letter), Sort::of("number"));
        }
        let sort = theirs_local
            .get(&Symbol::of(&a.letter))
            .cloned()
            .unwrap_or_default();
        put.insert(Symbol::of(&a.letter), Node::name(sort, &b.letter));
    }
    for (a, b) in theirs.arguments.iter().zip(&ours.arguments) {
        let domain = |d: &str, thm: &Theorem, line: usize, sorts: &Sorts| {
            Written::new(d, &thm.path, line)
                .formula()
                .and_then(|s| s.read(g, sorts))
        };
        // A domain that does not read is `check_recursions`'s to report.
        let (Ok(a_tree), Ok(b_tree)) = (
            domain(&a.domain, other, theirs_line, sorts),
            domain(&b.domain, thm, define.line, &known.sorts),
        ) else {
            continue;
        };
        let (theirs, ours) = (their_meaning(&a_tree, binding), our_meaning(&b_tree));
        if !theirs.spelt_alike(&ours) {
            return Some(format!(
                "there {} is in {}, and in {label} here {} is in {}",
                a.letter,
                known.print(&theirs),
                b.letter,
                known.print(&ours)
            ));
        }
    }
    for (a, b) in theirs.rules.iter().zip(&ours.rules) {
        // Their head with each letter ours at its place.
        let renamed: Vec<HeadArgument> = a
            .head
            .iter()
            .zip(&ours.arguments)
            .map(|(h, o)| match h {
                HeadArgument::Numeral(c) => HeadArgument::Numeral(*c),
                HeadArgument::Step { by, .. } => HeadArgument::Step {
                    letter: o.letter.clone(),
                    by: *by,
                },
                HeadArgument::Letter(_) => HeadArgument::Letter(o.letter.clone()),
            })
            .collect();
        let heads_meet = a.name == b.name && renamed == b.head;
        if !heads_meet {
            return Some(format!(
                "there a rule gives {}, and {label} here gives {} in its place",
                a.head_written(),
                b.head_written()
            ));
        }
        // A rule that does not read is `check_recursions`'s to report, in
        // the theorem that writes it.
        let read = |rule: Written, local: &Sorts| {
            rule.formula().and_then(|s| s.read(g, local))
        };
        let (Ok(a_tree), Ok(b_tree)) = (
            read(a.rule.written(&other.path, theirs_line), &theirs_local),
            read(b.rule.written(&thm.path, define.line), &ours_local),
        ) else {
            continue;
        };
        let meant = (their_meaning(&a_tree, &put), our_meaning(&b_tree));
        let a_tree = substitute_apart(&a_tree, &put, known.ctx);
        // The rules as written, not as alike: a function by recursion is
        // the term its rules build, and F(k) + 1 + 0 builds another term
        // than F(k) + 1, which the kernel will not fit to it.
        let as_written = |t: &Node| standard(t, known.ctx);
        if !as_written(&a_tree).spelt_alike(&as_written(&b_tree)) {
            return Some(format!(
                "there {} is {}, and {label} here says it is {}",
                b.head_written(),
                known.print(&a_tree),
                str::trim(b.rule.text())
            ));
        }
        if !meant.0.spelt_alike(&meant.1) {
            return Some(format!(
                "there {} is {}, and {label} here makes it {}",
                b.head_written(),
                known.print(&meant.0),
                known.print(&meant.1)
            ));
        }
    }
    None
}

/// A definition folded from what its "there is" says of a witness is about
/// one letter, its subject, and with no pair for it the subject is the
/// proof's letter of the same name (`SYNTAX.md`, "No pair says what goes
/// without saying"): `def:odd, from H3`, where odd is about n and the proof
/// has an N and no n, writes `n := N`. A definition is folded so where its
/// right side is a "there is", the claim is not one, and no line the step
/// names is one, as the elaborator reads it too (`Elaborator::reading`,
/// `subject_given`).
pub fn check_subjects(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    let shape = super::super::record::CheckedTheorem::of(thm);
    for step in &thm.steps {
        let just = &step.just;
        if !just.head.is_item() || just.head.is(Method::Obtain) {
            continue;
        }
        let name = just.item(&just.head.to_string());
        let Some(Item::Record(record)) = library.item(&name) else {
            continue;
        };
        if !record.kind.unfolds() {
            continue;
        }
        let Some(whole) = library
            .groups(&name)
            .and_then(|groups| groups.first().and_then(|g| g.gives.first().cloned()))
        else {
            continue;
        };
        let [left, right] = whole.children() else {
            continue;
        };
        if !library.ctx.biconditionals.contains(&whole.notation())
            || !library.ctx.existences.contains(&right.notation())
        {
            continue;
        }
        let parts = known.parts(step, library);
        let refs: Vec<&str> = just.refs.iter().map(String::as_str).collect();
        let cites_one = known
            .lines_say(step, &refs)
            .iter()
            .any(|n| library.ctx.existences.contains(&n.notation()));
        let claims_one = parts
            .claims
            .iter()
            .any(|n| library.ctx.existences.contains(&n.notation()));
        if cites_one || claims_one || parts.claims.is_empty() {
            continue;
        }
        let subject = left.leftmost();
        let letter = subject.text();
        if !subject.is_name() || just.values.names().any(|n| n == letter) {
            continue;
        }
        // The proof's letter of the same name is one in scope at the step,
        // which is the letter the build gives the subject.
        let in_scope = letters_in_scope(thm, &shape, step, known);
        if !in_scope.contains(letter.as_str()) {
            report.say(
                &thm.path,
                just.line,
                format!(
                    "{} is about {letter}, and the step gives {letter} no value and the proof has no {letter}; write it, as {letter} := t",
                    just.head
                ),
            );
            continue;
        }
        // Where the claim makes the subject another term, that is not the
        // proof's letter, and its pair is written.
        let taken = searched(step, search_of(step), known, library);
        let Some(Built(taken)) = taken.as_deref() else {
            continue;
        };
        let Some(given) = taken.binding.get(letter.as_str()) else {
            continue;
        };
        if !(given.is_name() && given.text() == letter) {
            report.say(
                &thm.path,
                just.line,
                format!(
                    "{} is about {letter}, and the step gives {letter} no value and is about {given}; write it, as {letter} := {given}",
                    just.head,
                    given = known.print(given)
                ),
            );
        }
    }
}

/// Where each part of each `join` step's claim stands among the lines it
/// cites (`CheckedTheorem::joined`): for each sentence of the claim, each
/// of its parts joined by "and", by `fact_at` over the step's references,
/// as `check_joins` matches them, a define the step cites read out where
/// the part and the line differ (`fact_at_through`). Each with how
/// the line met the part (`Suppliers::meeting`). A `restate` whose claim
/// has several sentences is read as a join is. A step with a part no one
/// line states is left out.
pub fn join_places(
    thm: &Theorem,
    library: &Library,
    known: &Known,
) -> IndexMap<usize, Vec<Vec<JoinedPart>>> {
    let mut out = IndexMap::new();
    for step in thm
        .steps
        .iter()
        .filter(|s| puts_parts_together(s, library, known))
    {
        let suppliers =
            Suppliers::new(step, &step.just.refs, None, None, known, library);
        let unfolds = known.unfolds_step(step);
        let met = |part: &Node, at: FirstAt| JoinedPart {
            meeting: suppliers.meeting(part, &SuppliedBy::Line(at.clone()), None),
            at,
        };
        let placed = step
            .claim
            .sentences()
            .iter()
            .map(|s| {
                let sentence = known.read_as_written(s)?;
                conjuncts(&sentence, library)
                    .iter()
                    .map(|part| {
                        // A define the step cites read out where the part
                        // and a line differ, as `check_joins` compares them.
                        fact_at_through(
                            step,
                            &step.just.refs,
                            None,
                            part,
                            Some(&unfolds),
                            known,
                            library,
                        )
                        .map(|at| met(part, at))
                    })
                    .collect::<Option<Vec<JoinedPart>>>()
            })
            .collect::<Option<Vec<_>>>();
        if let Some(placed) = placed {
            out.insert(step.just.line, placed);
        }
    }
    out
}

/// Of each `join` step, each run of its claim's parts that one line it cites
/// states whole (`CheckedTheorem::joined_wholes`): a sentence of several
/// parts, or an "and" of several within one, as the claim groups them, by
/// the place of its first part among the claim's parts, counted across its
/// sentences as `join_places` counts them.
pub fn join_wholes(
    thm: &Theorem,
    library: &Library,
    known: &Known,
) -> IndexMap<usize, Vec<JoinedWhole>> {
    let mut out = IndexMap::new();
    for step in thm
        .steps
        .iter()
        .filter(|s| puts_parts_together(s, library, known))
    {
        let mut found = Vec::new();
        let mut first = 0;
        for s in step.claim.sentences() {
            let Some(sentence) = known.read_as_written(&s) else {
                break;
            };
            first += whole_groups(step, &sentence, first, library, known, &mut found);
        }
        if !found.is_empty() {
            out.insert(step.just.line, found);
        }
    }
    out
}

/// Whether a step's claim is put together part by part from the lines it
/// cites (`join_places`): a `join`, or a `restate` that `restatements` does
/// not place whole, one whose claim has several sentences or one sentence
/// no line states whole, as `P and (Q and R)` restated `(P and Q) and R`
/// groups its parts otherwise.
fn puts_parts_together(step: &Step, library: &Library, known: &Known) -> bool {
    if step.just.head.is(Method::Join) {
        return true;
    }
    step.just.head.is(Method::Restate)
        && (step.claim.sentences().len() > 1
            || restated_by(step, known, library).is_none())
}

/// Of each `join` step, each part of its claim as the page writes it, in
/// the order `join_places` places them (`CheckedTheorem::joined_claim`).
pub fn join_claim_parts(
    thm: &Theorem,
    library: &Library,
    known: &Known,
) -> IndexMap<usize, Vec<Node>> {
    let mut out = IndexMap::new();
    for step in thm
        .steps
        .iter()
        .filter(|s| puts_parts_together(s, library, known))
    {
        let parts: Option<Vec<Node>> = step
            .claim
            .sentences()
            .iter()
            .map(|s| known.read_as_written(s).map(|n| conjuncts(&n, library)))
            .collect::<Option<Vec<_>>>()
            .map(|each| each.into_iter().flatten().collect());
        if let Some(parts) = parts {
            out.insert(step.just.line, parts);
        }
    }
    out
}

/// `join_wholes` of one node of a claim whose first part is part `first`:
/// each "and" within it, then the node itself, where one line states it and
/// it holds more than one part. The number of parts it holds.
fn whole_groups(
    step: &Step,
    node: &Node,
    first: usize,
    library: &Library,
    known: &Known,
    out: &mut Vec<JoinedWhole>,
) -> usize {
    let count = citing::conjuncts(node, library).len();
    let joined_by_and = chain_links(library.env.g, node).is_none()
        && library.ctx.conjunctions.contains(&node.notation())
        && node.children().len() == 2;
    if joined_by_and {
        let left = whole_groups(step, &node.children()[0], first, library, known, out);
        whole_groups(step, &node.children()[1], first + left, library, known, out);
    }
    if count > 1 {
        let whole = node.clone();
        if let Some(at) = fact_at(step, &step.just.refs, None, &whole, known, library) {
            let suppliers =
                Suppliers::new(step, &step.just.refs, None, None, known, library);
            let meeting = suppliers.meeting(node, &SuppliedBy::Line(at.clone()), None);
            out.push(JoinedWhole {
                first,
                count,
                at,
                meeting,
            });
        }
    }
    count
}

/// A `join` claims the sentences of the lines it cites put together and
/// infers nothing (`SYNTAX.md`): each sentence of its claim is one a cited
/// line says, and each cited line says one of them. They are compared as
/// formulas (`Known::alike`), and the claim may group them otherwise.
///
/// `join` cites two lines or more and `restate` one, a define read beside
/// them counting as no line (`SYNTAX.md`); otherwise the two are one check.
pub fn check_joins(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    // A define of the file or one it imports is read beside the lines as a
    // `let` of the theorem is.
    let defines = define_labels(thm, known.env.scopes);
    for step in &thm.steps {
        let verb = if step.just.head.is(Method::Join) {
            "joins"
        } else if step.just.head.is(Method::Restate) {
            "restates"
        } else {
            continue;
        };
        let lines: Vec<&String> = step
            .just
            .refs
            .iter()
            .filter(|r| !defines.contains(*r))
            .collect();
        let listed = lines
            .iter()
            .map(|r| r.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        if verb == "joins" && lines.len() == 1 {
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} joins one line; a step citing one line is written `restate {}`",
                    step.called(),
                    step.just.refs.join(", ")
                ),
            );
        }
        if verb == "restates" && lines.len() > 1 {
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} restates {listed}; a step putting several lines together is written `join {}`",
                    step.called(),
                    step.just.refs.join(", ")
                ),
            );
        }
        // Putting lines together asks nothing of them, so no requires line
        // under a join is used.
        if let Some(first) = step.requires.first() {
            report.say(
                &thm.path,
                first.line,
                format!(
                    "{} is a {}, which asks nothing of the lines it puts together, and carries a requires line",
                    step.called(),
                    step.just.head
                ),
            );
        }
        let Some(claim) = known.whole_as_written(&step.claim) else {
            continue;
        };
        let claimed = conjuncts(&claim, library);
        // A reference to nothing is `check_references`'s to report.
        let scope = known.scope(step);
        let mut cited: Vec<(&String, Vec<Node>)> = Vec::new();
        // A define of the file is no line in scope: it reads the names in
        // the others, and gives no sentence of its own.
        let mut unread = false;
        for r in &step.just.refs {
            match scope.get(r).filter(|s| known.reads(s)) {
                Some(stated) => cited.push((r, known.writes(stated))),
                None if defines.contains(r) && !scope.contains_key(r) => {}
                None => unread = true,
            }
        }
        if unread {
            continue;
        }
        // Where the step cites a define, a name and what it names are one
        // formula (`SYNTAX.md`, A defined name and the term it names), so
        // a part and a sentence of the claim are compared reading a name
        // the step cites out where the two differ.
        let unfolds = known.unfolds_step(step);
        let alike =
            |p: &Node, n: &Node| known.alike_through(p, n, Some(&unfolds)).is_some();
        let said = |n: &Node| {
            cited
                .iter()
                .any(|(_, parts)| parts.iter().any(|p| alike(p, n)))
        };
        if let Some(extra) = claimed.iter().find(|n| !said(n)) {
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} {verb} {} and claims {}, which no line it {verb} says",
                    step.called(),
                    step.just.refs.join(", "),
                    known.print(extra)
                ),
            );
            continue;
        }
        // A define cited reads the names in the other lines, and need not
        // give a sentence of the claim itself where a sentence is said only
        // with the names read out.
        let read_out = claimed.iter().any(|n| {
            !cited
                .iter()
                .any(|(_, parts)| parts.iter().any(|p| known.alike(p, n)))
        });
        for (r, parts) in &cited {
            if read_out && defines.contains(*r) {
                continue;
            }
            if !parts.iter().any(|p| claimed.iter().any(|n| alike(p, n))) {
                report.say(
                    &thm.path,
                    step.just.line,
                    format!("{} {verb} {r}, and claims nothing it says", step.called()),
                );
            }
        }
    }
}

/// An item's `let f : D → E` filled by a function no `let` types, `let F be
/// a function on A`, asks that type of the citation as a hypothesis, which
/// a line the step names or a requires line says (`SYNTAX.md`, a cited item
/// whose let a citation fills with a function that declares no type). A
/// function the proof defines is `check_defined_types`'s to read.
pub fn check_function_types(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
    scopes: &[FileScope],
) {
    let defines = PageDefines::of(thm, known, scopes).names();
    for step in &thm.steps {
        let Some(item) = step.just.cited_item() else {
            continue;
        };
        if library.groups(&step.just.item(&item)).is_none() {
            continue;
        }
        let asks = family_asks(step, known, library);
        let cited = known.parts(step, library).facts.clone();
        let what = step.called();
        let at = AskedAt {
            step,
            line: step.just.line,
            what: &what,
        };
        codomains_unmet(report, thm, &at, &item, &asks, &cited, known);
        types_unstated(report, thm, &at, &asks, &defines, library, known);
        terms_unsaid(report, thm, step, step.just.line, &what, library, known);
    }
    for step in &thm.steps {
        for req in &step.requires {
            let Some(as_step) = requires_read_as_step(step, req) else {
                continue;
            };
            let named = as_step.just.cited_item().map(|c| as_step.just.item(&c));
            if !named.is_some_and(|n| library.groups(&n).is_some()) {
                continue;
            }
            let what = format!("the requires line {} of {}", req.fact, step.called());
            let asks = family_asks(&as_step, known, library);
            let at = AskedAt {
                step: &as_step,
                line: req.line,
                what: &what,
            };
            // The item the requires line's reason names, with the codomain
            // it asks met by the declaration as a step's is.
            let Some(item) = as_step.just.cited_item() else {
                continue;
            };
            let cited = known.parts(&as_step, library).facts.clone();
            codomains_unmet(report, thm, &at, &item, &asks, &cited, known);
            types_unstated(report, thm, &at, &asks, &defines, library, known);
            terms_unsaid(report, thm, &as_step, req.line, &what, library, known);
        }
    }
}

/// Where a citation asks what `types_unstated` looks for: the step, or a
/// requires line read as the step it would be, the line to report it on,
/// and how the report names it.
pub(super) struct AskedAt<'a> {
    pub(super) step: &'a Step,
    pub(super) line: usize,
    pub(super) what: &'a str,
}

/// Each function type a citation asks (`FamilyAsks::types`) of one of the
/// page's functions that no line it names states: of a function no `let`
/// types, a function made of others among them (`f + h`), its type, and of
/// one a `let` declares on a domain that does not hold the set the item asks
/// it over, its values there. A function the proof defines is
/// `check_defined_types`'s.
pub(super) fn types_unstated(
    report: &mut Report,
    thm: &Theorem,
    at: &AskedAt,
    asks: &FamilyAsks,
    defines: &BTreeSet<String>,
    library: &Library,
    known: &Known,
) {
    let Some(item) = at.step.just.cited_item() else {
        return;
    };
    let what = at.what;
    for unstated in unstated_types(at.step, asks, defines, library, known) {
        let TypeUnstated {
            asked,
            function,
            declared,
            itself,
        } = unstated;
        let message = match declared {
            Some(line) if itself => {
                let asked_on = &asked.children()[1];
                // A number system the declared one is inside is too large;
                // any other set is only said to be another.
                let larger = system_named(asked_on)
                    .zip(system_named(&line.children()[1]))
                    .is_some_and(|(asked, own)| !asked.within(own));
                format!(
                    "{what} cites {item}, which asks {}, and {} is declared {}, whose domain {} {}; the item speaks of the function itself, so its values there are not enough",
                    known.print(&asked),
                    known.print(&function),
                    known.print(&line),
                    if larger { "does not hold" } else { "is not" },
                    known.print(asked_on)
                )
            }
            Some(line) => format!(
                "{what} cites {item}, which asks {}, and {} is declared {}, whose domain does not hold {}; say its values there in a requires line, {}, from a line saying them",
                known.print(&asked),
                known.print(&function),
                known.print(&line),
                known.print(&asked.children()[1]),
                values_everywhere(&asked, known)
            ),
            None => format!(
                "{what} cites {item}, which asks {}, and no line the step names gives {} a type; cite the line stating it, or say it in a requires line",
                known.print(&asked),
                known.print(&function)
            ),
        };
        report.say(&thm.path, at.line, message);
    }
}

/// A function type a citation asks that no line the step names states
/// (`types_unstated`).
pub(super) struct TypeUnstated {
    /// The type asked, `t : {1, …, m} → ℝ`.
    pub(super) asked: Node,
    pub(super) function: Node,
    /// The `let` declaring the function on a domain that does not hold the
    /// set asked; None where no `let` types it.
    pub(super) declared: Option<Node>,
    /// Whether the item speaks of the function itself (`speaks_of`), so that
    /// its values on the set asked are not enough.
    pub(super) itself: bool,
}

/// `types_unstated`, each found.
pub(super) fn unstated_types(
    step: &Step,
    asks: &FamilyAsks,
    defines: &BTreeSet<String>,
    library: &Library,
    known: &Known,
) -> Vec<TypeUnstated> {
    let parts = known.parts(step, library);
    let declared = typed_in_scope(known, step);
    let mut out = Vec::new();
    for t in &asks.types {
        let function = &t.asked.children()[0];
        let named = function.is_name() && !defines.contains(function.text().as_str());
        if !named && !combined_function(function) {
            continue;
        }
        // A function the citation leaves the item's own letter is not one
        // of the page's, and one asked on a part of its domain is asked at
        // every point of the part (`terms_unsaid`).
        if !t.filled || t.rule.is_some() {
            continue;
        }
        if parts.facts.iter().any(|f| t.stated_by(f, known))
            || !t.itself && values_said(&t.asked, &parts.facts, library)
        {
            continue;
        }
        out.push(TypeUnstated {
            asked: t.asked.clone(),
            function: function.clone(),
            declared: declared
                .iter()
                .filter(|_| named)
                .find(|d| d.children()[0].text() == function.text())
                .cloned(),
            itself: t.itself,
        });
    }
    out
}

/// An item's function type asked of a function a `let` declares into a set
/// whose values need not be in the codomain asked (`citing::codomain_reason`,
/// `GRAMMAR.md`, the function's type is a declaration): product-real asks
/// `t : {a, …, b} → ℝ`, and `let t : {1, …, n} → ℂ` does not give that,
/// where `let t : {1, …, n} → ℕ` does, and so does `let f : X → X` with
/// `let X ⊆ ℤ` give f : X → ℤ. A codomain the item leaves open takes the
/// declared one, and a type a line the step cites states, `cited`, is
/// given by that line and asks nothing of the declaration.
pub(super) fn codomains_unmet(
    report: &mut Report,
    thm: &Theorem,
    at: &AskedAt,
    item: &str,
    asks: &FamilyAsks,
    cited: &[Node],
    known: &Known,
) {
    for unmet in unmet_codomains(at.step, asks, cited, known) {
        report.say(
            &thm.path,
            at.line,
            format!(
                "{} cites {item}, which asks {}, and {} is declared {}, whose values need not be in {}",
                at.what,
                known.print(&unmet.asked),
                known.print(&unmet.function),
                known.print(&unmet.declared),
                known.print(&unmet.codomain)
            ),
        );
    }
}

/// A function type a citation asks of a declared function whose declared
/// codomain does not give the one asked (`codomains_unmet`).
pub(super) struct UnmetCodomain {
    /// The type asked, `f : X → X`.
    pub(super) asked: Node,
    pub(super) function: Node,
    /// The type a line declares, `f : X → ℤ`.
    pub(super) declared: Node,
    /// The codomain asked, X.
    pub(super) codomain: Node,
}

/// `codomains_unmet`, each found.
pub(super) fn unmet_codomains(
    step: &Step,
    asks: &FamilyAsks,
    cited: &[Node],
    known: &Known,
) -> Vec<UnmetCodomain> {
    let mut out = Vec::new();
    let declared = typed_in_scope(known, step);
    let unfolds = known.unfolds_step(step);
    let ask = PageCodomains {
        known,
        parts: parts_in_scope(known, step),
    };
    for t in &asks.declared_types {
        let [function, _, asked] = t.asked.children() else {
            continue;
        };
        let open = asked.is_name() && t.open.contains(asked.text().as_str());
        // "F : A → C is one-to-one" states the type F : A → C as well.
        let stated = cited.iter().any(|f| {
            types_a_function(f)
                && f.children()
                    .iter()
                    .zip(t.asked.children())
                    .all(|(a, b)| known.alike_through(a, b, Some(&unfolds)).is_some())
        });
        if open || stated {
            continue;
        }
        let typed = declared
            .iter()
            .filter(|d| d.children()[0].text() == function.text())
            .filter_map(|d| d.children().get(2).map(|given| (d, given)));
        for (line, given) in typed {
            if codomain_reason(&ask, given, asked).is_some() {
                continue;
            }
            out.push(UnmetCodomain {
                asked: t.asked.clone(),
                function: function.clone(),
                declared: line.clone(),
                codomain: asked.clone(),
            });
        }
    }
    out
}

/// The page's codomains as `citing::codomain_reason` asks of them: sets as
/// the page writes them, and the parts the `let` lines in scope state.
pub(super) struct PageCodomains<'k, 'a> {
    pub(super) known: &'k Known<'a>,
    pub(super) parts: Vec<SetPart>,
}

impl CodomainAsk for PageCodomains<'_, '_> {
    type T = Node;

    fn alike(&self, a: &Node, b: &Node) -> bool {
        self.known.alike(a, b)
    }

    fn system(&self, set: &Node) -> Option<System> {
        system_named(set)
    }

    fn part(&self, small: &Node, big: &Node) -> bool {
        self.parts
            .iter()
            .any(|p| self.known.alike(&p.small, small) && self.known.alike(&p.big, big))
    }

    fn real_in_complex(&self, small: &Node, big: &Node) -> bool {
        let (Some(small), Some(big)) = (Shape::held_by(small), Shape::held_by(big))
        else {
            return false;
        };
        small.entries() == Entries::Real
            && big.entries() == Entries::Complex
            && self.known.alike(small.rows(), big.rows())
            && self.known.alike(small.columns(), big.columns())
    }
}

/// Whether every type `declared` gives the function of `asked` holds the
/// domain the item asks it over: the same set, a set the citation leaves
/// open, or a range the declared table puts inside a declared number
/// system, {1, …, n} inside ℕ (`SYNTAX.md`, a line said of every member of
/// a set). Of an item speaking of the function itself (`speaks_of`), the same
/// set alone. A function declared on {1, …, n} does not hold {1, …, 1} or
/// {1, …, j + 1} by its type alone.
pub(super) fn declared_domain_holds(
    asked: &AskedType,
    declared: &[Node],
    known: &Known,
) -> bool {
    let [function, domain, _] = asked.asked.children() else {
        return true;
    };
    if domain.is_name() && asked.open.contains(domain.text().as_str()) {
        return true;
    }
    let inside = match domain.notation() {
        INTEGER_RANGE => range_system(domain),
        NUMBER_SYSTEMS => System::of_sign(&domain.text()),
        _ => None,
    };
    let inside = inside.filter(|_| !asked.itself);
    declared
        .iter()
        .filter(|d| d.children()[0].text() == function.text())
        .all(|d| {
            let own = &d.children()[1];
            known.alike(own, domain)
                || system_named(own)
                    .zip(inside)
                    .is_some_and(|(own, asked)| asked.within(own))
        })
}

/// The number system a set node is, where it is one.
pub(super) fn system_named(set: &Node) -> Option<System> {
    (set.notation() == NUMBER_SYSTEMS)
        .then(|| System::of_sign(&set.text()))
        .flatten()
}

/// A sum item's function hypothesis, `t : {a, …, b} → ℝ`, where the
/// citation makes t a term that is no number by what the page says once
/// (`AskedType::needs_saying`), asks a line the citation names to say it at
/// every point: a divisor's `≠ 0` is written, a sum's term's too
/// (`SYNTAX.md`).
pub(super) fn terms_unsaid(
    report: &mut Report,
    thm: &Theorem,
    step: &Step,
    line: usize,
    what: &str,
    library: &Library,
    known: &Known,
) {
    let Some(item) = step.just.cited_item() else {
        return;
    };
    for unsaid in unsaid_terms(thm, step, library, known) {
        let TermUnsaid {
            asked,
            domain_open,
            letter,
            term,
            domain,
            codomain,
            fixed,
        } = unsaid;
        let (term, domain, codomain) = (
            known.print(&term),
            known.print(&domain),
            known.print(&codomain),
        );
        // A domain the citation gives no value is the item's own letter, of
        // which no line of the page can say anything: what is missing is a
        // value for it, which a claim fitting what the item concludes gives.
        let said = match (domain_open, fixed) {
            (true, _) => format!(
                "{what} cites {item}, which asks {}, and the citation gives {domain} no value",
                known.print(&asked)
            ),
            (false, fixed) => {
                let why = match fixed {
                    true => "no line the step names says so",
                    false => "it is no number by what the page says once",
                };
                format!(
                    "{what} cites {item}, which asks that every term {term} is in {codomain}, and {why}; cite a line saying for all {letter} ∈ {domain}, {term} ∈ {codomain}"
                )
            }
        };
        report.say(&thm.path, line, said);
    }
}

/// A sum item's term no line the citation names says at every point
/// (`terms_unsaid`).
pub(super) struct TermUnsaid {
    /// The type the item asks, at the citation's values: `f : X → ℝ`.
    pub(super) asked: Node,
    /// Whether the type's domain is the item's own letter, which the
    /// citation gives no value: X of `f : X → ℝ` where the step's claim
    /// fits nothing the item concludes.
    pub(super) domain_open: bool,
    /// The type's letter, k of `k ↦ 1/k`.
    pub(super) letter: String,
    pub(super) term: Node,
    pub(super) domain: Node,
    pub(super) codomain: Node,
    /// Whether the codomain is a set the citation fixes, which only a line
    /// saying the term lies there gives.
    pub(super) fixed: bool,
}

/// `terms_unsaid`, each found.
pub(super) fn unsaid_terms(
    thm: &Theorem,
    step: &Step,
    library: &Library,
    known: &Known,
) -> Vec<TermUnsaid> {
    let asks = family_asks(step, known, library);
    let parts = known.parts(step, library);
    let mut out = Vec::new();
    for t in &asks.types {
        let Some((letter, term)) = t.pointwise() else {
            continue;
        };
        let [_, domain, codomain] = t.asked.children() else {
            continue;
        };
        // A term dividing by the type's letter is said at every point by a
        // line; one holding a sum whose term divides by that sum's index is
        // a number where `membership` would build it, the sum's term said
        // at every point by a line the citation names.
        let given = asks.unlined(known);
        let needs_saying = t.needs_saying(&given);
        let inner = !t.inner_sums(&given).is_empty();
        let untyped = applies_untyped(term, thm, &parts.facts, known);
        let unplaced = !said_over_any_set(
            &PointOfASet {
                term,
                letter,
                domain,
                codomain,
            },
            &asks.letters,
            &typed_in_scope(known, step),
            step,
            known,
        );
        // Where the one rule judges the term, into a number system, it is
        // asked always: √(k − 2) at every k of {0, …, n} is no number the
        // page says once, nor 1/x at every x of a set U ⊆ ℤ. Into a set the
        // citation fixes, Z := A, it is asked as well, and only a line saying
        // the term lies there gives it, since the rule cannot judge a member
        // of a set: s/2 at every s ∈ ℤ is not in every A ⊆ ℤ. Into a letter
        // the citation leaves open, which stands for any set and so for one
        // holding every term, only the cases above are asked.
        let judged = system_named(codomain).is_some();
        let fixed = !judged && !open_codomain(codomain, &t.open);
        if !judged && !fixed && !needs_saying && !inner && !untyped && !unplaced {
            continue;
        }
        // A term asked always is judged from the lines the step names, as
        // the record holds it (`supplied_at`): a line saying the term at
        // every point, and where none does, the one rule. Into an open
        // letter, a line saying it may be one the parts read off another,
        // which the record does not name.
        let lines = cited_line_facts(step, known);
        let read = if judged || fixed {
            &lines
        } else {
            &parts.facts
        };
        if read.iter().any(|f| t.said_pointwise(f, &asks.ctx)) {
            continue;
        }
        if !needs_saying && term_built(t, step, &lines, known, library) {
            continue;
        }
        out.push(TermUnsaid {
            asked: t.asked.clone(),
            domain_open: open_codomain(domain, &t.open),
            letter: letter.to_string(),
            term: term.clone(),
            domain: domain.clone(),
            codomain: codomain.clone(),
            fixed,
        });
    }
    out
}

/// Whether a cited type's codomain is the item's own letter, which the
/// citation leaves `open` and so stands for any set: the Z of
/// `def:set-image` where the citation writes no Z := ….
fn open_codomain(codomain: &Node, open: &BTreeSet<String>) -> bool {
    codomain.is_name() && open.contains(codomain.text().as_str())
}

/// Whether `term` applies a sequence a define by recursion of the proof
/// gives, and no fact among `facts` gives its type. Nothing says what such
/// a sequence's values are, so F(j)² is no number by what the page says
/// once, as F(j) is not (`check_defined_types`). A function defined by a
/// rule is a number where its rule is, as the build reads it
/// (`Elaborator::map_into`).
pub(super) fn applies_untyped(
    term: &Node,
    thm: &Theorem,
    facts: &[Node],
    known: &Known,
) -> bool {
    let defines = proof::in_scope(thm, known.env.scopes);
    let sequences: Vec<String> = defined_functions(&defines)
        .into_iter()
        .filter(|d| d.recursive)
        .map(|d| d.name)
        .collect();
    term.walk().iter().any(|node| {
        let (APPLICATION, [f, _]) = (node.notation(), node.children()) else {
            return false;
        };
        sequences.contains(&f.text().to_string())
            && !facts.iter().any(|fact| {
                TYPING.contains(&fact.notation())
                    && fact
                        .children()
                        .first()
                        .is_some_and(|g| g.text() == f.text())
            })
    })
}

/// The rule `k ↦ f(k)` an item's function type `f : D → E` asks of a
/// function a let declares on another set than D, where D is neither a
/// range nor a number system: a product over a part of f's domain takes f's
/// values on the part, which the declaration says nothing of, so the type
/// is asked at every point of D as a summand's is. None where f is no
/// declared function, or D is its declared domain.
pub(super) fn on_a_part(asked: &Node, typed: &[Node], known: &Known) -> Option<Node> {
    let [f, domain, _] = asked.children() else {
        return None;
    };
    if !f.is_name() || matches!(domain.notation(), INTEGER_RANGE | NUMBER_SYSTEMS) {
        return None;
    }
    let declared = typed.iter().find(|t| t.children()[0].text() == f.text())?;
    if known.alike(&declared.children()[1], domain) {
        return None;
    }
    let letter = Node::name(domain.sort().held().unwrap_or_else(Sort::none), "k");
    let value = page::made_as(known.env.g, "_(_)", vec![f.clone(), letter])?;
    Some(Node::property("k", value))
}

/// The term a function hypothesis `t : D → E` asks at every point of D,
/// with the letter it is asked at.
pub(super) struct PointOfASet<'a> {
    /// The term at a point, `x·f(x)` for `t := x ↦ x·f(x)`.
    pub(super) term: &'a Node,
    /// The letter standing for the point.
    pub(super) letter: &'a str,
    /// D.
    pub(super) domain: &'a Node,
    /// E.
    pub(super) codomain: &'a Node,
}

/// Whether the term a function hypothesis asks at every point of a set is
/// in its codomain by what the page says once. A range or a number system
/// puts its letter in a system, and the other rules judge the term there;
/// a set of anything else puts its letter in none (`SYNTAX.md`, a sum's
/// term said once: the index is in the system its range starts in), so the
/// term is said once only where it holds the letter in values of functions
/// a type in scope gives on that very set, `f(x)` where `f : X → ℝ` and the
/// product runs over X. `∏(x ∈ X) x` over `X ⊆ ℤ` asks a line saying every
/// x is a number. A fact the rule takes with an identity element dropped
/// is handed back for `reason` (`Known::used_bare`).
pub(super) fn said_over_any_set(
    at: &PointOfASet,
    letters: &Introduced,
    typed: &[Node],
    reason: &Step,
    known: &Known,
) -> bool {
    if matches!(at.domain.notation(), INTEGER_RANGE | NUMBER_SYSTEMS) {
        return true;
    }
    let Some(system) = system_named(at.codomain) else {
        return true;
    };
    let mut letters = letters.clone();
    letters.shift_remove(at.letter);
    // The term at the join's own letter: a line speaks of the proof's
    // letters, not of it, so the one rule reads no line but the letter's
    // membership of the set, at which a type in scope on that set gives a
    // function's value (`membership::shown`).
    let point = at
        .term
        .walk()
        .into_iter()
        .find(|n| n.is_name() && n.text() == at.letter)
        .and_then(|x| page::made_as(known.env.g, "_ ∈ _", vec![x, at.domain.clone()]));
    let member: Vec<Node> = point.into_iter().collect();
    let given = membership::Facts {
        facts: &member,
        letters,
        ranged: IndexMap::new(),
        typed,
        in_sums: &[],
        shapes: known.shapes(),
        targets: known.targets,
        ctx: known.ctx,
    };
    let Some(found) = given.bared().shown(at.term, system) else {
        return false;
    };
    known.used_bare(reason, &found.used);
    true
}

/// Whether the term a function hypothesis `t : D → E` asks at every point
/// of D is in E as `membership` builds it (`methods::membership::holds`),
/// from the facts a citation is given, its letter at a point of D.
pub(super) fn term_built(
    asked: &AskedType,
    step: &Step,
    facts: &[Node],
    known: &Known,
    library: &Library,
) -> bool {
    let (Some((letter, term)), [_, domain, codomain]) =
        (asked.pointwise(), asked.asked.children())
    else {
        return false;
    };
    let at = PointOfASet {
        term,
        letter,
        domain,
        codomain,
    };
    rule_term_shown(&at, step, facts, known, library).is_some()
        || rule_matrix_held(&at, step, facts, known, library)
}

/// How a rule's term is in the codomain a function's type asks, by the
/// one membership rule (`rule_term_shown`).
pub(super) struct RuleShown {
    /// The number system the codomain names.
    pub system: System,
    /// How the term is shown there.
    pub shown: membership::Shown,
    /// Over a set that is no range, the line the letter takes its system
    /// from (`domain_within`).
    pub within: Option<DomainWithin>,
}

/// A line among the facts a citation is given saying a rule's domain lies
/// inside a number system, `U ⊆ ℤ` (`Pointwise::within`).
pub(super) struct DomainWithin {
    /// The system, ℤ.
    pub system: System,
    /// The line's fact.
    pub line: Node,
}

/// How a rule's term is in the codomain a function's type asks, its
/// letter at a point of the domain, by the one membership rule
/// (`methods::membership::shown`), from `facts`, what the citation is
/// given. The letter is in the domain's system: a number system's, a
/// range's, or, over a set that is neither, the system a line among the
/// facts says the set lies inside (`domain_within`), and otherwise in none.
/// None where the codomain is no number system, or the rule does not show
/// it.
pub(super) fn rule_term_shown(
    at: &PointOfASet<'_>,
    step: &Step,
    facts: &[Node],
    known: &Known,
    library: &Library,
) -> Option<RuleShown> {
    let codomain = at.codomain;
    let system = (codomain.notation() == NUMBER_SYSTEMS)
        .then(|| System::of_sign(&codomain.text()))
        .flatten()?;
    let given = RuleGiven::of(at, step, facts, known);
    let found = given.facts(known, library).shown(at.term, system)?;
    known.used_bare(step, &found.used);
    Some(RuleShown {
        system,
        shown: found.shown,
        within: given.within,
    })
}

/// Whether a rule's term is in the set of matrices the codomain a
/// function's type asks names, its letter at a point of the domain, by the
/// matrix membership rule (`methods::matrix_membership`), from `facts`,
/// what the citation is given: `t^k·F(k)` at every k of {0, …, n}, from a
/// line saying F(k) is a matrix at every k ∈ ℤ. False where the codomain is
/// no set of square matrices, or the rule does not show it.
pub(super) fn rule_matrix_held(
    at: &PointOfASet<'_>,
    step: &Step,
    facts: &[Node],
    known: &Known,
    library: &Library,
) -> bool {
    if !matrix_membership::decides(at.codomain) {
        return false;
    }
    let given = RuleGiven::of(at, step, facts, known);
    // The facts the rule needs with an element dropped are handed back for
    // the walk to ask (`Known::used_bare`).
    let held = given
        .facts(known, library)
        .held(|read| matrix_membership::holds_in(at.term, at.codomain, read));
    let Some(used) = held else {
        return false;
    };
    known.used_bare(step, &used);
    true
}

/// What a membership rule is given to judge a rule's term at its letter: the
/// facts that do not speak of the letter, the letters in their systems with
/// the rule's letter in its domain's, the letter's range where the domain
/// is one, and the function types in reach.
struct RuleGiven {
    facts: Vec<Node>,
    letters: Introduced,
    ranged: IndexMap<String, Range>,
    typed: Vec<Node>,
    /// Over a domain that is neither a range nor a number system, the line
    /// putting it inside the system the letter is in (`domain_within`).
    within: Option<DomainWithin>,
}

impl RuleGiven {
    fn of(
        at: &PointOfASet<'_>,
        step: &Step,
        facts: &[Node],
        known: &Known,
    ) -> RuleGiven {
        let PointOfASet { letter, domain, .. } = *at;
        // A fact with the rule's letter free speaks of the page's letter of
        // that name, one point, and not of every point the rule is asked
        // at: `Σ(k = 1 to n) 1/k ∈ ℝ` of the page's n says nothing of the
        // rule n ↦ Σ(k = 1 to n) 1/k at the other points of ℕ. One binding
        // the letter itself, Σ(k = 0 to m) t(k) ∈ ℝ, says nothing of any k.
        let binders = known.env.g.binders();
        let facts: Vec<Node> = facts
            .iter()
            .filter(|f| !matching::free_names(f, &binders).contains(letter))
            .cloned()
            .collect();
        let mut letters = super::super::library::introduced(known, step);
        let mut ranged = IndexMap::new();
        let mut within = None;
        match (domain.notation(), domain.children()) {
            (NUMBER_SYSTEMS, _) => {
                if let Some(s) = System::of_sign(&domain.text()) {
                    letters.insert(letter.to_string(), s);
                }
            }
            (INTEGER_RANGE, [start, end]) => {
                if let Some(s) = range_system(domain) {
                    letters.insert(letter.to_string(), s);
                }
                ranged.insert(
                    letter.to_string(),
                    Range {
                        start: start.clone(),
                        end: end.clone(),
                    },
                );
            }
            // The rule's letter is no letter of the page's, whatever the
            // page introduced under its name.
            _ => match domain_within(domain, &facts, known) {
                Some(inside) => {
                    letters.insert(letter.to_string(), inside.system);
                    within = Some(inside);
                }
                None => {
                    letters.shift_remove(letter);
                }
            },
        }
        let mut typed = typed_in_scope(known, step);
        typed.extend(facts.iter().filter(|f| types_a_function(f)).cloned());
        RuleGiven {
            facts,
            letters,
            ranged,
            typed,
            within,
        }
    }

    /// The facts as the membership rules read them, with their identity
    /// elements dropped (`membership::BaredFacts`): the range's ends among
    /// them, so the rule's letter of {0, …, 0 + 1} runs over a range ending
    /// at 1.
    fn facts<'g>(
        &'g self,
        known: &'g Known,
        library: &'g Library,
    ) -> membership::BaredFacts<'g> {
        membership::Facts {
            facts: &self.facts,
            letters: self.letters.clone(),
            ranged: self.ranged.clone(),
            typed: &self.typed,
            in_sums: &self.typed,
            shapes: known.shapes(),
            targets: &library.targets,
            ctx: known.ctx,
        }
        .bared()
    }
}

/// The line among `facts` saying `domain` lies inside a number system,
/// `U ⊆ ℤ` or `U ∈ 𝒫ℤ` read as what a subset says of its members
/// (`citing::subset_members`), of the narrowest system where several do.
/// None where no fact says so.
fn domain_within(domain: &Node, facts: &[Node], known: &Known) -> Option<DomainWithin> {
    let none = IndexMap::new();
    let found: Vec<DomainWithin> = facts
        .iter()
        .filter_map(|fact| {
            let every = citing::subset_members(
                fact,
                &BTreeSet::new(),
                known.env,
                &known.sorts,
                known.ctx,
            )?;
            let (FOR_ALL, [_, set, body]) = (every.notation(), every.children()) else {
                return None;
            };
            let (MEMBERSHIP, [_, whole]) = (body.notation(), body.children()) else {
                return None;
            };
            let system = system_named(whole)?;
            matching::alike(set, domain, known.ctx, &none, &none).then(|| {
                DomainWithin {
                    system,
                    line: fact.clone(),
                }
            })
        })
        .collect();
    let narrowest = found
        .iter()
        .position(|a| found.iter().all(|b| a.system.within(b.system)))?;
    found.into_iter().nth(narrowest)
}
