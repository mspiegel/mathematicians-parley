//! Repeated facts, lines given and what is surplus.

use std::slice;

use super::super::conditions::Conditions;
use super::super::formulas::{drops_unshown, step_shown};
use super::*;
use crate::citing;
use crate::corpus::proof;
use crate::matching::same_statement;
use crate::methods::membership;

/// Whether the walk that asks what each dropped identity element leaves
/// (`formulas::drops_unshown`) refuses `step` without its requires line
/// `i` and not with it.
fn drops_need(
    thm: &Theorem,
    step: &Step,
    i: usize,
    known: &Known,
    library: &Library,
) -> bool {
    let mut without = step.clone();
    without.requires.remove(i);
    walk_needs(thm, step, &without, known, library)
}

/// Whether the walk that asks what each dropped identity element leaves
/// (`formulas::drops_unshown`) refuses `lighter`, `step` with a line taken
/// away, and not `step`: the line is needed for what a drop leaves.
fn walk_needs(
    thm: &Theorem,
    step: &Step,
    lighter: &Step,
    known: &Known,
    library: &Library,
) -> bool {
    drops_unshown(thm, lighter, known, library)
        && !drops_unshown(thm, step, known, library)
}

/// `step` with the line `r` taken from what its requires line at page line
/// `line` cites.
fn without_requires_ref(step: &Step, line: usize, r: &str) -> Step {
    let mut lighter = step.clone();
    for req in lighter.requires.iter_mut().filter(|q| q.line == line) {
        if let Ok(by) = &mut req.by {
            by.from.retain(|x| x != r);
            by.refs.retain(|x| x != r);
        }
    }
    lighter
}

/// A requires line says something the step's other lines do not.
///
/// Every line does work (R3), and a fact the step already has does none:
/// `requires k ∈ ℝ: membership` under `requires k ∈ ℤ` says what k ∈ ℤ says
/// (`READERS.md`, what a membership line says). What the step has without
/// the line is the lines it cites, the requires lines above it, the lines
/// below it whose reason is a bare `from`, and what each of those implies.
/// Any other line below may rest on this one (R2): `2^p − 1 ∈ ℕ:
/// mun:prime-nat` below `2^p − 1 ∈ ℤ` implies it and needs it, where `m ∈
/// ℕ₀: from H3` rests on H3 alone. One line written twice is flagged where
/// it is written the second time. This holds on every step, whatever its
/// reason, so the checker and the elaborator need not each judge it.
///
/// What the step's own citations give is not in hand on a requires line
/// below, which sees only its own reason and the lines above it (R2). So a
/// line whose fact only the step's citations give is flagged only where no
/// line below needs it (`needed_below`), as the elaborator's R3 judges it.
pub fn check_repeated(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    for step in &thm.steps {
        for (i, req) in step.requires.iter().enumerate() {
            let Some(said) = known.whole_as_written(&req.fact) else {
                continue;
            };
            // The step's cited defines are read out where a fact and the
            // line differ: the citation with its lines taken away still
            // reads its defines.
            let unfolds = known.unfolds_step(step);
            let mut lighter = step.clone();
            lighter.requires = step
                .requires
                .iter()
                .enumerate()
                .filter(|(j, o)| {
                    *j < i
                        || (*j > i
                            && o.is_lines()
                            && !same_fact(known, &o.fact, &req.fact))
                })
                .map(|(_, o)| o.clone())
                .collect();
            let says = |parts: &Parts| {
                parts
                    .facts
                    .iter()
                    .any(|f| known.alike_through(f, &said, Some(&unfolds)).is_some())
            };
            let mut uncited = lighter.clone();
            uncited.just.refs.clear();
            let bounded = bound_below(step, i, &said, known);
            // A calculation's citations are its links', each in hand at its
            // own link only: a requires line may serve a link that does not
            // cite the line saying its fact, `a·f(a) ∈ ℤ` for a link `≡
            // a·f(a) (mod p)  5.7` where another link cites the line saying
            // f(a) ∈ {2, …, p − 2}.
            let calculation = !chain_links(&step.just, &thm.path).is_empty();
            let repeated = (says(&known.parts(&uncited, library)) && !bounded)
                || (!calculation
                    && says(&known.parts(&lighter, library))
                    && !bounded
                    && !needed_below(step, i, &said, known, library));
            // The other lines may say the fact only by a drop whose leftover
            // is the fact's term: z = 1·f(j) and z ∈ ℝ say f(j) ∈ ℝ only with
            // 1· dropped, which asks f(j) to be a number. The one walk that
            // asks drops judges whether the line is needed for that.
            if repeated && drops_need(thm, step, i, known, library) {
                continue;
            }
            if repeated {
                // A membership the page says once is said where its letters
                // are introduced, and the step's lines may say nothing.
                let why = match membership_said_once(&said, step, known) {
                    Some(named) if named.is_empty() => {
                        "which the page says once".to_string()
                    }
                    Some(named) => format!(
                        "which the page says once, where {} {} introduced",
                        named.join(" and "),
                        if named.len() == 1 { "is" } else { "are" }
                    ),
                    None => "which the step's other lines already say".to_string(),
                };
                report.say(
                    &thm.path,
                    req.line,
                    format!(
                        "the requires line of {} says {}, {why}",
                        step.called(),
                        str::trim(req.fact.text())
                    ),
                );
            }
        }
    }
}

/// A step citing an item claims something no line it cites already says:
/// `t ⊆ A  def:subset, from 3.4`, where 3.4 says t ⊆ A, uses nothing the
/// definition says, and gives a reason that is not the step's. Only the
/// one statement is refused (`matching::same_statement`), not another the
/// item makes equivalent: t ∈ 𝒫A from a line saying t ⊆ A is the
/// definition of a power set at work (`GRAMMAR.md`), and R between T and S
/// from R between S and T is the lemma that turns it.
pub fn check_item_restates(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    for step in &thm.steps {
        let Some(item) = step.just.cited_item() else {
            continue;
        };
        if step.just.head.is(Method::Obtain) {
            continue;
        }
        let parts = known.parts(step, library);
        if parts.claims.is_empty() {
            continue;
        }
        let scope = known.scope(step);
        let restated = step.just.refs.iter().find(|r| {
            // What the line writes, and not what it implies: a range line
            // implies its bounds, which an item may well be cited to give.
            let Some(stated) = scope.get(r.as_str()) else {
                return false;
            };
            let said = known.writes(stated);
            parts
                .claims
                .iter()
                .all(|claim| said.iter().any(|s| same_statement(s, claim, known.ctx)))
        });
        if let Some(r) = restated {
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} claims what {r} says, and {item} does nothing there",
                    step.called()
                ),
            );
        }
    }
}

/// Whether two requires lines state one fact, compared as formulas
/// (`Known::alike`). One that does not read states nothing another does,
/// and is `check_formulas`'s to report.
pub(super) fn same_fact(known: &Known, a: &Written, b: &Written) -> bool {
    match (known.whole_as_written(a), known.whole_as_written(b)) {
        (Some(a), Some(b)) => known.alike(&a, &b),
        _ => false,
    }
}

/// A requires line whose reason is only `from` uses each line it names.
///
/// Such a line reads its fact off the lines it names alone (`ELABORATION.md`,
/// R2), so a named line whose absence leaves the fact read off is one it
/// uses nothing of: `requires d(n) ∈ ℤ: from H1, K6` where H1 says
/// d : ℕ → ℤ and K6 lets n ∈ ℕ, which is said once. A fact is read off
/// where the facts say it, or say a function's type and a point of its
/// domain, a membership said once among them. A named line that shows the
/// condition of a partial operation the line writes does work as well, `3`
/// of `requires √c ∈ ℝ: from 3, 4` where 3 says c ≥ 0
/// (`formulas::step_shown`). The elaborator judges the same by what the
/// line's proof rests on (`Elaborator::does_work`).
pub fn check_from_lines(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
    scopes: &[FileScope],
    table: &Conditions,
) {
    // The defines a line may name: the theorem's own, its file's and those
    // its file imports.
    let defines: BTreeSet<String> = proof::in_scope(thm, scopes)
        .into_iter()
        .filter_map(|d| d.label)
        .collect();
    // A let's reason is read as a requires line of the step below it.
    // Its requires lines are the step's own, and are read there.
    let under = lines_read_as_steps(thm, known);
    let lines = thm.steps.iter().map(|s| (s, &s.requires[..])).chain(
        under
            .iter()
            .map(|u| (u, u.requires.last().map_or(&[][..], slice::from_ref))),
    );
    for (step, reqs) in lines {
        for req in reqs.iter().filter(|r| r.is_lines()) {
            let read_off = |without: &[&str]| -> bool {
                let Some(parts) = requires_parts(step, req, without, known, library)
                else {
                    return false;
                };
                let mut facts = parts.facts.clone();
                facts.extend(function_values(&parts.facts, library.env, &known.sorts));
                parts
                    .claims
                    .iter()
                    .all(|c| facts.iter().any(|f| known.alike_in(f, c, &parts)))
            };
            // A fact the lines do not give is the line's defect: it claims
            // its lines supply what they do not. They give it where they say
            // it, or as the build proves the line from them alone
            // (`from_lines_give`, `ELABORATION.md`, R2): never from a type
            // in scope the line does not name. A define giving its function
            // on its domain is read apart, by `function_on_unshown`; any
            // other fact a line naming a define claims is read from its
            // lines, as the build reads it.
            let define_gives_function_on =
                req.lines().iter().any(|r| defines.contains(r.as_str()))
                    && claims_function_on(req, known);
            if !read_off(&[]) {
                if define_gives_function_on {
                    if let Some(why) = function_on_unshown(thm, req, known, scopes) {
                        report.say(
                            &thm.path,
                            req.line,
                            format!(
                                "{} does not give {}: {why}",
                                str::trim(&req.how),
                                str::trim(req.fact.text())
                            ),
                        );
                    }
                    continue;
                }
                let supplied =
                    requires_parts(step, req, &[], known, library).map(|parts| {
                        parts.claims.iter().all(|c| {
                            from_lines_give(
                                c,
                                &parts,
                                step,
                                known,
                                library,
                                membership::holds,
                            )
                        })
                    });
                if supplied == Some(false) {
                    report.say(
                        &thm.path,
                        req.line,
                        format!(
                            "{} does not reach {}, which this line claims it supplies",
                            str::trim(&req.how),
                            str::trim(req.fact.text())
                        ),
                    );
                }
                if supplied != Some(true) {
                    continue;
                }
            }
            // Read off, or given as the build proves the line from its lines
            // (`from_lines_give`): d(k) ∈ ℝ from d : ℕ₀ → ℤ at a k said once.
            let gives = |without: &[&str]| -> bool {
                read_off(without)
                    || requires_parts(step, req, without, known, library).is_some_and(
                        |parts| {
                            parts.claims.iter().all(|c| {
                                from_lines_give(
                                    c,
                                    &parts,
                                    step,
                                    known,
                                    library,
                                    membership::read_off,
                                )
                            })
                        },
                    )
            };
            let refs = req.lines();
            let spare: Vec<&str> = refs
                .iter()
                .map(String::as_str)
                .filter(|r| gives(&[r]))
                .filter(|r| !shows_condition(thm, step, req, r, known, library, table))
                .filter(|r| {
                    let lighter = without_requires_ref(step, req.line, r);
                    !walk_needs(thm, step, &lighter, known, library)
                })
                .collect();
            // Lines each spare alone that the fact needs one of say it twice,
            // which `check_repeated` and the elaborator judge.
            if spare.len() > 1 && !gives(&spare) {
                continue;
            }
            for r in spare {
                report.say(
                    &thm.path,
                    req.line,
                    format!(
                        "the requires line of {} cites {r}, and {} needs nothing it says",
                        step.called(),
                        str::trim(req.fact.text())
                    ),
                );
            }
        }
    }
}

/// Whether the line `r`, which the requires line `req` of `step` names,
/// shows the condition of a partial operation the step's lines write: the
/// step's operations are shown with it and not without it.
fn shows_condition(
    thm: &Theorem,
    step: &Step,
    req: &Requires,
    r: &str,
    known: &Known,
    library: &Library,
    table: &Conditions,
) -> bool {
    let mut lighter = step.clone();
    let Some(at) = lighter.requires.iter_mut().find(|o| o.line == req.line) else {
        return false;
    };
    if let Ok(by) = &mut at.by {
        by.from.retain(|x| x != r);
        by.refs.retain(|x| x != r);
    }
    let targets = &library.targets;
    step_shown(step, &thm.path, known, targets, table)
        && !step_shown(&lighter, &thm.path, known, targets, table)
}

/// How a membership is decided from facts (`methods::membership`).
pub(super) type Member = fn(&Node, System, &crate::methods::membership::Facts) -> bool;

/// Whether the facts a bare `from` line reads give `claim` as the build
/// proves it from them (`ELABORATION.md`, R2), beside what they state and
/// supply: a membership the membership decider builds from them, a typed
/// function's value at a point of its domain among them; or an instance of
/// a "for all" among them, at a member the page says once is in its set, or
/// over a set inside its set (`SYNTAX.md`, a line said of every member).
/// Only the facts' own function types are offered, as the line rests on
/// its reason alone. `member` decides a membership: `holds` for whether
/// the lines reach the fact at all, as the build proves it, and `read_off`,
/// the page's rule, for whether a line among them is needed.
pub(super) fn from_lines_give(
    claim: &Node,
    parts: &Parts,
    step: &Step,
    known: &Known,
    library: &Library,
    member: Member,
) -> bool {
    let facts = &parts.facts;
    let letters = super::super::library::introduced(known, step);
    if let (MEMBERSHIP, [term, set]) = (claim.notation(), claim.children()) {
        if let Some(system) = (set.notation() == NUMBER_SYSTEMS)
            .then(|| System::of_sign(&set.text()))
            .flatten()
        {
            let typed: Vec<Node> = facts
                .iter()
                .filter(|f| types_a_function(f))
                .cloned()
                .collect();
            let given = crate::methods::membership::Facts {
                facts,
                letters: letters.clone(),
                ranged: IndexMap::new(),
                typed: &typed,
                in_sums: &[],
                shapes: known.shapes(),
                targets: &library.targets,
                ctx: known.ctx,
            };
            let bared = given.bared();
            if member(term, system, &bared.read()) {
                // What the one rule takes with an element dropped is handed
                // back for the walk to ask (`Known::used_bare`).
                if let Some(found) = bared.shown(term, system) {
                    known.used_bare(step, &found.used);
                }
                return true;
            }
        }
    }
    facts.iter().any(|f| {
        let (FOR_ALL, [bound, over, body]) = (f.notation(), f.children()) else {
            return false;
        };
        if let (FOR_ALL, [letter, inner, said]) = (claim.notation(), claim.children()) {
            let put = Binding::from([(bound.text(), letter.clone())]);
            return (known.alike_in(inner, over, parts)
                || citing::set_within(inner, over))
                && known.alike_in(
                    &substitute_apart(body, &put, known.ctx),
                    said,
                    parts,
                );
        }
        // At a member: the claim is the body, or one part of it, there.
        let variables = BTreeSet::from([bound.text().to_string()]);
        conjuncts(body, library).iter().any(|part| {
            let Some(fit) = match_tree(
                part,
                claim,
                &Binding::new(),
                &variables,
                &IndexSet::new(),
                known.ctx,
            ) else {
                return false;
            };
            fit.get(&bound.text())
                .is_some_and(|member| member_in(member, over, &letters, step, known))
        })
    })
}

/// Where `fact` is a membership the page says once at `step` (`member_in`),
/// the letters of its term the page introduces, where it says so; None for
/// any other fact.
pub(in crate::checker) fn membership_said_once(
    fact: &Node,
    step: &Step,
    known: &Known,
) -> Option<Vec<String>> {
    let (MEMBERSHIP, [term, set]) = (fact.notation(), fact.children()) else {
        return None;
    };
    let letters = super::super::library::introduced(known, step);
    member_in(term, set, &letters, step, known).then(|| {
        term.names()
            .into_iter()
            .filter(|n| letters.contains_key(n.as_str()))
            .collect()
    })
}

/// Whether `member` is in `set` as the page says it: by the membership it
/// says once, in a number system; or as the member of a step said of every
/// member of a set inside `set`, which its requires lines speak of
/// (`SYNTAX.md`, a step said of every member).
pub(super) fn member_in(
    member: &Node,
    set: &Node,
    letters: &Introduced,
    step: &Step,
    known: &Known,
) -> bool {
    // What the page says once, which no line is asked for: the one rule
    // over no lines (`membership::shown`).
    let given = membership::Facts {
        facts: &[],
        letters: letters.clone(),
        ranged: IndexMap::new(),
        typed: &[],
        in_sums: &[],
        shapes: known.shapes(),
        targets: known.targets,
        ctx: known.ctx,
    };
    let said_once = set.notation() == NUMBER_SYSTEMS
        && System::of_sign(&set.text())
            .is_some_and(|system| membership::holds(member, system, &given));
    if said_once {
        return true;
    }
    let Some(claimed) = known.step_member(step) else {
        return false;
    };
    matches!(
        (claimed.notation(), claimed.children()),
        (MEMBERSHIP, [bound, over])
            if bound.is_name()
                && member.is_name()
                && bound.text() == member.text()
                && (known.alike_through(over, set, Some(&known.unfolds_step(step))).is_some()
                    || citing::set_within(over, set))
    )
}

/// Whether the line `r` says that a function the proof defines is applied
/// inside its domain (`in_domain`, from `domains_asked`): `m − 1 ∈ ℕ₀` for
/// G(m − 1, n) of a G defined for m ∈ ℕ₀. The checker reads the name as its
/// rule without asking, so the item's search never needs the line, and the
/// kernel does. A membership the page says once at `step`, `m ∈ ℕ₀` of
/// `let m ∈ ℕ₀`, is no such work: it goes without citing.
pub(super) fn says_domain(
    step: &Step,
    r: &str,
    in_domain: &DomainsAsked,
    known: &Known,
) -> bool {
    known
        .scope(step)
        .get(r)
        .map(|s| known.writes_with_members(s))
        .unwrap_or_default()
        .iter()
        .any(|part| {
            in_domain.holds(part, known)
                && membership_said_once(part, step, known).is_none()
        })
}

/// Whether the line `r` says a function's type, `H : [a, b] → ℝ`. A
/// citation of a function's value or of an item about a function names it
/// beside the function (`READERS.md`, a function's type cited for its
/// values). A point in a function's domain, `k ∈ {1, …, n}`, is asked about
/// as any other line is: the item's sets are the function's
/// (`citing::typed_seed`), so the search needs the line, and one cited for
/// what a range says once, k ∈ ℤ, is cited for nothing.
pub(super) fn in_a_domain(step: &Step, r: &str, known: &Known) -> bool {
    let scope = known.scope(step);
    let Some(stated) = scope.get(r) else {
        return false;
    };
    known.sentences(stated).iter().any(types_a_function)
}

/// Whether `lighter`, `step` with a line taken away, is no longer supplied.
/// Taking a line away leaves a step whose facts are some of `step`'s, so a
/// way that step could supply the item, by either route, is one of the ways
/// `step`'s do (`ways`, found the first time a line asks). Where no way they
/// supply it fits in what is left, the step without the line is not
/// supplied; the one search takes the place of a search for each line.
pub(super) fn fails_without(
    step: &Step,
    lighter: &Step,
    ways: &OnceCell<Option<Vec<Vec<Node>>>>,
    facts: &Parts,
    known: &Known,
    library: &Library,
) -> bool {
    let Some(ways) = ways.get_or_init(|| ways_supplied(step, known, library)) else {
        return false;
    };
    let left = known.parts(lighter, library);
    // What the argument rests on, asked rather than assumed: the facts left
    // are among these, and the claim and the seed are these, so the claim's
    // route is the one the ways were found by.
    within(&left.facts, &facts.facts)
        && lists_spelt_alike(&left.claims, &facts.claims)
        && lists_spelt_alike(
            &left.seed.values().cloned().collect::<Vec<_>>(),
            &facts.seed.values().cloned().collect::<Vec<_>>(),
        )
        && left.seed.keys().eq(facts.seed.keys())
        && !ways.iter().any(|way| within(way, &left.facts))
}

/// Whether a requires line below the step's `i`-th states a bound on the term
/// `said` puts in ℕ or ℕ₀, which that membership implies (`SYNTAX.md`, what a
/// membership line says) and the same membership said once does not
/// (`READERS.md`): `requires m·n ≥ 0` below `requires m·n ∈ ℕ`.
pub(super) fn bound_below(step: &Step, i: usize, said: &Node, known: &Known) -> bool {
    let [term, set] = said.children() else {
        return false;
    };
    let system = rules::system_of(&set.text());
    if said.notation() != MEMBERSHIP || rules::implied(system).is_empty() {
        return false;
    }
    let unfolds = known.unfolds_step(step);
    step.requires[i + 1..].iter().any(|o| {
        known.whole_as_written(&o.fact).is_some_and(|f| {
            matches!(f.notation(), ORDER | EQUALITY)
                && f.walk()
                    .iter()
                    .any(|n| known.alike_through(n, term, Some(&unfolds)).is_some())
        })
    })
}

/// Whether a requires line below the step's `i`-th rests on what it says,
/// `said`: one citing a record that asks for it (`citing::asked`), or one
/// whose method asks it of the terms the line names (`built_on`).
pub(super) fn needed_below(
    step: &Step,
    i: usize,
    said: &Node,
    known: &Known,
    library: &Library,
) -> bool {
    let req = &step.requires[i];
    if built_on(req, step, known) {
        return true;
    }
    step.requires[i + 1..].iter().any(|o| {
        let Some((named, _)) = o.cited_item() else {
            return false;
        };
        let Some(parts) = requires_parts(step, o, &[], known, library) else {
            return false;
        };
        match asked(&step.just.item(&named), &parts, library) {
            Built(asks) => asks
                .hypotheses
                .iter()
                .any(|h| known.alike_in(h, said, &parts)),
            Declined(_) => false,
        }
    })
}

/// What an item citation names, it needs.
///
/// `DATABASE.md` holds that a named thing doing no work is an error, the
/// shape of a `metamath-proof` that never fires. For a step citing an item, the
/// item's statement says what is needed and the two checks above say
/// whether it is supplied; taking each named line away in turn and asking
/// them again says which lines supply it. One whose absence changes nothing
/// was supplying nothing. A requires line another one of the step leans on
/// is kept by the second check. A define is not asked about: citing one
/// names what a symbol means and supplies no fact.
pub fn check_surplus(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
    scopes: &[FileScope],
    table: &Conditions,
) {
    let functions = defined_functions(&proof::in_scope(thm, scopes));
    let defined_names: BTreeSet<String> =
        functions.iter().map(|f| f.name.clone()).collect();
    let page_defines = PageDefines::of(thm, known, scopes);

    // A step holds where its item is supplied and concluded, and every
    // define it cites or reads out to meet its item has its arguments in
    // their domains: a line saying one is in its domain does work as surely
    // as one supplying a hypothesis. So does a line showing the condition
    // of a partial operation the step writes (`formulas::step_shown`), and
    // one giving a function type or a sum's term the item asks
    // (`types_unstated`, `terms_unsaid`).
    // `requires_concluded` says its requires lines' items are known to
    // conclude them: a requires line's parts are read from its own lines
    // and none the step cites, so a step that holds holds that still with a
    // cited line taken away.
    let holds_given = |step: &Step, requires_concluded: bool| -> bool {
        if unsupplied(step, known, library).is_some()
            || !map_types_unsaid(step, known, library).is_empty()
            || !map_domains_unsaid(step, known, library).is_empty()
            || (!requires_concluded && !unconcluded(step, known, library).is_empty())
            || !domains_unsaid(step, &functions, known, library).is_empty()
            || !page_defines
                .step_types_unsaid(step, library, known)
                .is_empty()
            || !step_shown(step, &thm.path, known, &library.targets, table)
            || !read_out_unplaced_at(thm, step, &functions, known, library).is_empty()
            || !unmet_codomains(
                step,
                &family_asks(step, known, library),
                &known.parts(step, library).facts,
                known,
            )
            .is_empty()
            || !unstated_types(
                step,
                &family_asks(step, known, library),
                &defined_names,
                library,
                known,
            )
            .is_empty()
            || !unsaid_terms(thm, step, library, known).is_empty()
        {
            return false;
        }
        // What the step claims follows from what the item concludes and what
        // the step names: a definition read either way takes the other side
        // from a cited line, which asks for it as surely as a hypothesis
        // does.
        let found = |how| searched(step, how, known, library).map(|r| !r.is_declined());
        if step.just.head.is(Method::Obtain) {
            // A define the claim is read through does work, I of a claim
            // read as the identity matrix the item writes, though no
            // hypothesis needs it.
            let claimed =
                super::substitutes::obtained_reading(step, thm, library, known)
                    .is_none_or(|read| read.faults.is_empty());
            return claimed && found(Search::Obtains).unwrap_or(false);
        }
        let Some(takes) = found(Search::Takes) else {
            return false;
        };
        known.parts(step, library).claims.is_empty() || takes
    };
    let holds = |step: &Step| holds_given(step, false);

    // Each step, and each let's reason, read as a requires line of the step
    // below it (`lines_read_as_steps`), whose own citation is that step's.
    let unders = lines_read_as_steps(thm, known);
    let steps = thm.steps.iter().map(|s| (s, false));
    let lets = unders.iter().map(|u| (u, true));
    for (step, under_let) in steps.chain(lets) {
        // A requires line citing an item is the step it would be, whatever
        // its own step's reason, and what its reason names it needs as a
        // step's citation does: a line cited only for a membership said once
        // is cited for nothing there too.
        for req in &step.requires {
            // A reason citing an item is one the reader cut.
            let (Some((named, _)), Ok(by)) = (req.cited_item(), &req.by) else {
                continue;
            };
            let as_step = reason_as_step(step, req, by);
            if library.groups(&as_step.just.item(&named)).is_none() || !holds(&as_step)
            {
                continue;
            }
            let ways: OnceCell<Option<Vec<Vec<Node>>>> = OnceCell::new();
            let facts = known.parts(&as_step, library);
            let mut named_refs: IndexSet<&String> = IndexSet::new();
            named_refs.extend(as_step.just.refs.iter());
            let in_domain = domains_asked(thm, &as_step, scopes, known);
            for r in named_refs {
                if in_a_domain(step, r, known)
                    || says_domain(step, r, &in_domain, known)
                {
                    continue;
                }
                let mut lighter = as_step.clone();
                lighter.just.refs = as_step
                    .just
                    .refs
                    .iter()
                    .filter(|x| *x != r)
                    .cloned()
                    .collect();
                if !fails_without(&as_step, &lighter, &ways, &facts, known, library)
                    && holds_given(&lighter, true)
                    && !walk_needs(
                        thm,
                        step,
                        &without_requires_ref(step, req.line, r),
                        known,
                        library,
                    )
                {
                    // A let's reason is the last requires line it is read
                    // as, which the page writes as no line.
                    let called = match step.requires.last() {
                        Some(last) if under_let && last.line == req.line => {
                            format!("the reason under {}", step.called())
                        }
                        _ => format!("the requires line of {}", step.called()),
                    };
                    report.say(
                        &thm.path,
                        req.line,
                        format!(
                            "{called} cites {r}, and {named} asks for nothing it says"
                        ),
                    );
                }
            }
        }
        if under_let {
            continue;
        }
        let just = &step.just;
        let Some(item) = just.cited_item() else {
            continue;
        };
        if library.groups(&just.item(&item)).is_none() || !holds(step) {
            continue;
        }
        let mut refs: IndexSet<&String> = IndexSet::new();
        refs.extend(just.refs.iter());
        // The ways the step supplies its item, searched once and only if a
        // line asks (`fails_without`).
        let ways: OnceCell<Option<Vec<Vec<Node>>>> = OnceCell::new();
        let facts = known.parts(step, library);
        let lost_without = |lighter: &Step| {
            fails_without(step, lighter, &ways, &facts, known, library)
        };
        let asks = family_asks(step, known, library);
        // Compared as formulas, so that `x∈ℤ` is `x ∈ ℤ`.
        let in_domain = domains_asked(thm, step, scopes, known);
        // Each line the step does without, taken away alone: a cited line,
        // and a requires line by its index.
        let mut spare_refs: Vec<&String> = Vec::new();
        let mut spare_requires: Vec<usize> = Vec::new();
        for r in refs {
            // A function's type is named beside the function where its value
            // is cited (`READERS.md`, a function's type is cited for its
            // values), as a requires line names it.
            if in_a_domain(step, r, known) || says_domain(step, r, &in_domain, known) {
                continue;
            }
            let mut lighter = step.clone();
            lighter.just.refs = just.refs.iter().filter(|x| *x != r).cloned().collect();
            if !lost_without(&lighter)
                && holds_given(&lighter, true)
                && !walk_needs(thm, step, &lighter, known, library)
            {
                spare_refs.push(r);
            }
        }
        // What the step ends on by dropping an identity element asks to be
        // a number (`formulas::ends_asking`).
        let ends = super::super::formulas::ends_asking(thm, step, known, library, &[]);
        for (i, req) in step.requires.iter().enumerate() {
            let mut lighter = step.clone();
            lighter.requires.remove(i);
            let domain = known
                .whole_as_written(&req.fact)
                .is_some_and(|n| in_domain.holds(&n, known));
            let ended = known.whole_as_written(&req.fact).is_some_and(|n| {
                n.notation() == MEMBERSHIP
                    && ends.iter().any(|u| known.alike(&n.children()[0], &u.left))
            });
            // What keeps a line without a search is asked before the search.
            if !asks.asks(&req.fact, known)
                && !domain
                && !ended
                && !built_on(req, step, known)
                && !lost_without(&lighter)
                && holds(&lighter)
            {
                spare_requires.push(i);
            }
        }
        // Lines that are each spare alone, and that the step cannot do
        // without all at once, say one hypothesis twice: the item asks for
        // what they say, and one of them is enough.
        let mut without_all = step.clone();
        without_all.just.refs.retain(|x| !spare_refs.contains(&x));
        without_all.requires = step
            .requires
            .iter()
            .enumerate()
            .filter(|(i, _)| !spare_requires.contains(i))
            .map(|(_, o)| o.clone())
            .collect();
        let twice = spare_refs.len() + spare_requires.len() > 1
            && (lost_without(&without_all) || !holds(&without_all));
        if twice {
            let mut named: Vec<String> =
                spare_refs.iter().map(|r| r.to_string()).collect();
            named.extend(spare_requires.iter().map(|&i| {
                format!(
                    "the requires line {}",
                    str::trim(step.requires[i].fact.text())
                )
            }));
            report.say(
                &thm.path,
                just.line,
                format!(
                    "{} supplies one hypothesis of {item} twice, by {}; one of them is enough",
                    step.called(),
                    named.join(" and ")
                ),
            );
            continue;
        }
        for r in spare_refs {
            report.say(
                &thm.path,
                just.line,
                format!(
                    "{} cites {r}, and {item} asks for nothing it says",
                    step.called()
                ),
            );
        }
        for i in spare_requires {
            let req = &step.requires[i];
            report.say(
                &thm.path,
                req.line,
                format!(
                    "the requires line of {} says {}, and neither {item} nor the {}'s other lines ask for it",
                    step.called(),
                    req.fact,
                    step.kind_word()
                ),
            );
        }
    }
}
