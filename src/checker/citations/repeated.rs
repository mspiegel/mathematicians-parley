//! Repeated facts, lines given and what is surplus.

use std::slice;

use super::super::formulas::walk_needs;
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
            // A calculation's citations are its links', each in hand at its
            // own link only: a requires line may serve a link that does not
            // cite the line saying its fact, `a·f(a) ∈ ℤ` for a link `≡
            // a·f(a) (mod p)  5.7` where another link cites the line saying
            // f(a) ∈ {2, …, p − 2}. So with a define a link cites, w = x − c:
            // `w ≠ 0` and `x − c ≠ 0` are needed by links on its two sides.
            let calculation = !chain_links(&step.just, &thm.path).is_empty();
            let through = (!calculation).then_some(&unfolds);
            let says = |parts: &Parts| {
                parts
                    .facts
                    .iter()
                    .any(|f| known.alike_through(f, &said, through).is_some())
            };
            let mut uncited = lighter.clone();
            uncited.just.refs.clear();
            let bounded = bound_below(step, i, &said, known);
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

/// A requires line whose reason is only `from` is given by the lines it
/// names.
///
/// Such a line reads its fact off the lines it names alone (`ELABORATION.md`,
/// R2). A fact is read off where the facts say it, or say a function's type
/// and a point of its domain, a membership said once among them. Whether
/// each line named does work is `work::check_work`'s to ask.
pub fn check_from_lines(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
    scopes: &[FileScope],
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
                    if let Some(why) =
                        function_on_unshown(thm, &req.fact, req.lines(), known, scopes)
                    {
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
        }
    }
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
pub(in crate::checker) fn says_domain(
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
