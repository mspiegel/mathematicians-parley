//! Substitutions and obtained claims.

use std::iter;

use super::*;
use crate::checker::library::Said;
use crate::checker::record::{FirstAt, Substituted, SubstitutedInto, TakenCase};
use crate::citing::Implication;
use crate::citing::{part_at, BoundLevel};
use crate::corpus::proof;
use crate::corpus::proof::RowsMet;
use crate::corpus::Justification;
use crate::matching;
use crate::matching::{Flip, Meeting, SubstitutionPlaces};
use crate::notations::{FUNCTIONS_FROM, FUNCTION_TYPE, SUBSET_OF};

/// A `substitute` claims the line it puts its equation into with one side
/// put for the other at some of the places it stands, or with no line to
/// put it into, `t = t′` where t′ is t so rewritten (`SYNTAX.md`). A line
/// of several sentences offers the whole and each of its parts, as the
/// elaborator offers them.
pub fn check_substitutes(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    // A requires line whose reason is `substitute` is checked as the step it
    // would be (`checker::check_reasons_as_steps`).
    for step in &thm.steps {
        if let Some(reading) = substitution_reading(step, thm, library, known) {
            for fault in reading.faults {
                report.say(&thm.path, step.just.line, fault);
            }
        }
    }
}

/// The two sides of an equation a row's reason says, each a pattern whose
/// `letters` a citation gives values for: none for a line of the page.
struct ReasonSides {
    left: Node,
    right: Node,
    letters: BTreeSet<String>,
}

impl ReasonSides {
    /// Whether the change `was = now` is this equation, its sides either
    /// way round.
    fn meet(&self, change: &page::RowChange, known: &Known) -> bool {
        let sites = IndexSet::new();
        let fits = |pattern: &Node, ground: &Node, binding: &Binding| {
            match_tree(pattern, ground, binding, &self.letters, &sites, known.ctx)
        };
        let way = |first: &Node, second: &Node| {
            fits(first, &change.was, &Binding::new())
                .and_then(|b| fits(second, &change.now, &b))
                .is_some()
        };
        way(&self.left, &self.right) || way(&self.right, &self.left)
    }
}

/// How far out each row of each `substitute` step reads the change it
/// makes (`RowsMet`): of the one term where the row parts from the row
/// above and the terms enclosing it (`page::row_changes`), the first whose
/// sides are the sides of an equation the row's reason says, a line it
/// substitutes or an item it cites. A row whose reason says no such
/// equation, a method's, reads the one term, and so does one whose terms
/// meet none: what is wrong there is the row's reason check's to say.
pub fn rows_met(thm: &Theorem, known: &Known, library: &Library) -> RowsMet {
    let mut out = RowsMet::default();
    let unmet = RowsMet::default();
    for step in &thm.steps {
        let Some(Ok(rows)) = proof::substitute_rows(&step.just, &thm.path, &unmet)
        else {
            continue;
        };
        let read = |w: &Written| known.read_as_written(&w.formula().ok()?);
        for pair in rows.windows(2) {
            let (above, row) = (&pair[0], &pair[1]);
            let Some(reason) = &row.reason else {
                continue;
            };
            let Ok(by) = &reason.by else {
                continue;
            };
            let (Some(start), Some(made)) = (read(&above.formula), read(&row.formula))
            else {
                continue;
            };
            let ladder = page::row_changes(&start, &made, known.env.g);
            if ladder.len() < 2 {
                continue;
            }
            let at = reason_as_step(step, reason, by);
            let sides = reason_sides(&at, by, known, library);
            let met = ladder
                .iter()
                .position(|change| sides.iter().any(|s| s.meet(change, known)));
            if let Some(up) = met.filter(|&up| up > 0) {
                out.up.insert(row.line, up);
            }
        }
    }
    out
}

/// The equations a row's reason `by`, read as the step `at`, says: the one
/// it writes, those the line it substitutes says, or those the item it
/// cites concludes, its letters free. None for any other reason.
fn reason_sides(
    at: &Step,
    by: &Justification,
    known: &Known,
    library: &Library,
) -> Vec<ReasonSides> {
    let equation = |e: &Node, letters: &BTreeSet<String>| match e.children() {
        [left, right] if known.ctx.equations.contains(&e.notation()) => {
            Some(ReasonSides {
                left: left.clone(),
                right: right.clone(),
                letters: letters.clone(),
            })
        }
        _ => None,
    };
    let none = BTreeSet::new();
    if let Some(item) = by.cited_item() {
        let Some(groups) = library.groups(&by.item(&item)) else {
            return Vec::new();
        };
        return groups
            .iter()
            .flat_map(|g| {
                let letters = g.letters(&g.gives);
                g.gives
                    .iter()
                    .filter_map(|e| equation(e, &letters))
                    .collect::<Vec<_>>()
            })
            .collect();
    }
    if !by.head.is(Method::Substitute) {
        return Vec::new();
    }
    if let Some(written) = &by.equation {
        return known
            .whole_as_written(written)
            .and_then(|e| equation(&e, &none))
            .into_iter()
            .collect();
    }
    let Some(Source::At(place)) = &by.source else {
        return Vec::new();
    };
    let scope = known.scope(at);
    let Some(stated) = scope.get(place.named()).filter(|st| known.reads(st)) else {
        return Vec::new();
    };
    known
        .says(stated)
        .iter()
        .filter_map(|s| equation(&s.written, &none))
        .collect()
}

/// A `substitute` step read against its equation and what it is put into:
/// what is wrong with it, and how it makes its claim.
pub(super) struct SubstitutionReading {
    pub(super) faults: Vec<String>,
    /// How the substitution makes the claim as the page writes it; None
    /// where it is found only in the standard order, by the claim's other
    /// form, or not at all.
    pub(super) found: Option<Substituted>,
}

/// Something an equation may be put into, and what that must make.
pub(super) struct PutInto {
    /// What the equation is put into, as the page writes it.
    pub(super) start: Node,
    /// Where it stands; None for a fact of the line a backend is not told
    /// where to find.
    pub(super) into: Option<SubstitutedInto>,
}

/// What a substitution puts its equation into from `s`, a fact the line
/// `into` says: the fact in its standard form, where it writes the other
/// (`matching::in_standard_form`), so that "Z is on line HK" is put into as
/// `Z ∈ line HK`, whose part `line HK` a reader puts line XY for. The place
/// records the form crossed, which a backend proves the start by.
fn put_into(into: &str, s: &Said, says: &[Said], own: usize, known: &Known) -> PutInto {
    let place = placed(into, s, says, own);
    match matching::in_standard_form(&s.written, known.ctx) {
        Some((standard, form)) if s.implied.is_none() => PutInto {
            into: place.map(|p| {
                SubstitutedInto::Line(FirstAt {
                    written: standard.clone(),
                    implied: Some(Implication::OtherForm { form }),
                    implying: Some(Box::new(s.written.clone())),
                    ..p
                })
            }),
            start: standard,
        },
        _ => PutInto {
            start: s.written.clone(),
            into: place.map(SubstitutedInto::Line),
        },
    }
}

/// The facts one put may start from, and what it must make: the claim, or
/// one side of it.
pub(super) struct PutWay {
    pub(super) starts: Vec<PutInto>,
    pub(super) aim: Node,
}

/// `check_substitutes` of one step; None for a step that is no
/// substitution, or one another check reports.
pub(super) fn substitution_reading(
    step: &Step,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) -> Option<SubstitutionReading> {
    // A justification matching no production has no reading, and
    // `check_justification_form` says so; what the substitution makes is
    // asked only of one that reads.
    let just = &step.just;
    if !just.head.is(Method::Substitute) || just.unproduced.is_some() {
        return None;
    }
    let fault = |message: String| {
        Some(SubstitutionReading {
            faults: vec![message],
            found: None,
        })
    };
    let claim = known.whole_as_written(&step.claim)?;
    let scope = known.scope(step);
    // A define of the theorem's, or a define of a name its file writes.
    let is_define = |r: &str| {
        thm.defines.iter().any(|d| d.label == r)
            || super::super::formulas::define_equation(thm, step, r, known).is_some()
    };
    // The line the equation is taken from, as it says its facts. A define
    // of a name says its equation, as a link citing it reads it; a define of
    // a function is the elaborator's. A reference to nothing is
    // `check_references`'s to report.
    let source = just.source.as_ref().map(|s| s.named().to_string());
    let from_line = source
        .as_deref()
        .filter(|s| !is_define(s))
        .and_then(|s| scope.get(s).filter(|st| known.reads(st)).map(|st| (s, st)));
    let source_says: Arc<[super::super::library::Said]> =
        from_line.map(|(_, st)| known.says(st)).unwrap_or_default();
    let place_of = |s: &super::super::library::Said| {
        from_line.and_then(|(line, st)| {
            placed(line, s, &source_says, known.sentence_count(st))
        })
    };
    let source_define = source
        .as_deref()
        .filter(|s| is_define(s))
        .and_then(|s| super::super::formulas::define_equation(thm, step, s, known));
    // Each equation the step may put, with where its line says it.
    let equations: Vec<(Node, Option<FirstAt>)> = match &just.equation {
        Some(written) => {
            let equation = known.whole_as_written(written)?;
            let [left, right] = equation.children() else {
                return None;
            };
            // An equation worked out where it stands, `(arithmetic)`, is a
            // fact of numerals `arithmetic` decides (`METHODS.md`,
            // arithmetic).
            if let Some(Source::Arithmetic) = &just.source {
                let worked = super::super::formulas::arithmetic_worked(
                    written,
                    known,
                    &library.targets,
                );
                if let super::super::formulas::Worked::Fails(why) = worked {
                    return fault(format!(
                        "{} takes {} from arithmetic, which {why}",
                        step.called(),
                        known.print(&equation)
                    ));
                }
            }
            // The equation is part of the line it is taken from (`SYNTAX.md`,
            // substitute), as that line writes it or turned, and of a define
            // of a name the name and what it names.
            let turned = equation.with_children(vec![right.clone(), left.clone()]);
            let says_it =
                |p: &Node| known.alike(p, &equation) || known.alike(p, &turned);
            let at = source_says.iter().find(|s| says_it(&s.written));
            let said = from_line.is_some() || source_define.is_some();
            let there = at.is_some() || source_define.as_ref().is_some_and(says_it);
            if let (true, false, Some(source)) = (said, there, &source) {
                return fault(format!(
                    "{} takes {} from {source}, which does not say it",
                    step.called(),
                    known.print(&equation)
                ));
            }
            vec![(equation, at.and_then(place_of))]
        }
        // `substitute line L` writes no equation (`skeleton::substitute`):
        // the equation is one the line says. A line saying no equation
        // gives nothing to put.
        None => {
            let source = source.as_ref()?;
            if from_line.is_none() && !is_define(source) {
                return None;
            }
            let equations: Vec<(Node, Option<FirstAt>)> = match is_define(source) {
                true => source_define.iter().map(|e| (e.clone(), None)).collect(),
                false => source_says
                    .iter()
                    .map(|s| (s.written.clone(), place_of(s)))
                    .collect(),
            };
            let equations: Vec<(Node, Option<FirstAt>)> = equations
                .into_iter()
                .filter(|(e, _)| {
                    known.ctx.equations.contains(&e.notation())
                        && e.children().len() == 2
                })
                .collect();
            if equations.is_empty() {
                return fault(format!(
                    "{} substitutes {source}, which says no equation to put",
                    step.called()
                ));
            }
            equations
        }
    };
    // What the equation is put into, and what that must make: the line
    // named, or one side of the claim, which is t = t′ either way round.
    let ways: Vec<PutWay> = match &just.into {
        Some(place) => {
            let into = place.named();
            // A define states no sentence for the equation to be put into:
            // the step that wants it written out writes it and cites the
            // define.
            if is_define(into) {
                return fault(format!(
                    "{} puts its equation into {into}, which is a define and no line; a step citing {into} writes the line it gives",
                    step.called()
                ));
            }
            // A reference to nothing is `check_references`'s to report.
            let stated = scope.get(into).filter(|s| known.reads(s))?;
            // Whatever the line says is what the equation may be put into
            // (`Known::says`): a part of it, an equation of a chain, a bound
            // of a range, each in its standard form.
            let says = known.says(stated);
            let own = known.sentence_count(stated);
            let starts = says
                .iter()
                .map(|s| put_into(into, s, &says, own, known))
                .collect();
            vec![PutWay {
                starts,
                aim: claim.clone(),
            }]
        }
        // With no line to put it into, the claim `t = t′`, where t′ is t
        // rewritten: it starts from either side and makes the other.
        None => match claim.children() {
            [t, rewritten] if known.ctx.equations.contains(&claim.notation()) => {
                [(t, rewritten, 0), (rewritten, t, 1)]
                    .into_iter()
                    .map(|(start, aim, side)| PutWay {
                        starts: vec![PutInto {
                            start: start.clone(),
                            into: Some(SubstitutedInto::ClaimSide(side)),
                        }],
                        aim: aim.clone(),
                    })
                    .collect()
            }
            _ => Vec::new(),
        },
    };
    // The first equation, way and start whose putting makes the aim, each
    // read in the standard order (`Known::substituted`).
    let made = equations.iter().find_map(|(equation, from)| {
        let [left, right] = equation.children() else {
            return None;
        };
        ways.iter().find_map(|way| {
            way.starts
                .iter()
                .find(|s| known.substituted(&s.start, &way.aim, left, right))
                .map(|start| (equation, from, way, start))
        })
    });
    let Some((equation, from, way, start)) = made else {
        return fault(match &just.equation {
            Some(_) => format!(
                "{} claims {}, which putting one side of {} for the other does not make",
                step.called(),
                known.print(&claim),
                known.print(&equations[0].0)
            ),
            None => format!(
                "{} is not one side of an equation {} says put for the other",
                known.print(&claim),
                source.as_deref().unwrap_or_default()
            ),
        });
    };
    let [left, right] = equation.children() else {
        return None;
    };
    // An identity element the putting makes and the claim leaves out is
    // dropped from a number, which a line says where the page does not say
    // it once.
    let parts = known.parts(step, library);
    let starts: Vec<Node> = way.starts.iter().map(|s| s.start.clone()).collect();
    let cite = parts.cite(library);
    let unsaid =
        substitution_unsaid(&starts, &way.aim, left, right, &parts.facts, &cite);
    let faults: Vec<String> = unsaid
        .first()
        .map(|left| {
            format!(
                "{} drops an identity element from what the substitution makes, and nothing says {} is a number; a requires line says it",
                step.called(),
                known.print(left)
            )
        })
        .into_iter()
        .collect();
    // Where it is put, read as the page writes the trees: what a backend
    // puts the equation in at.
    // Where the putting makes the claim only as `Known::alike_how` meets the
    // two, an identity element it leaves dropped, `1·x` written `x`, or the
    // claim written turned round, `c ≡ b` of `b ≡ c`, or a listed set's
    // members in another order: the side put for at every place it stands,
    // and how what that makes meets the claim.
    let define_facing = source
        .as_deref()
        .filter(|s| is_define(s))
        .and_then(|s| define_facing(thm, s, equation, source_define.as_ref(), known));
    let line_facing = from
        .as_ref()
        .and_then(|at| facing_of(&at.written, equation, None, known));
    let found = {
        let into = start.into.clone().unwrap_or(SubstitutedInto::Unplaced);
        put_found(&start.start, &way.aim, equation, library, known)
            .map(|(put, meeting)| (put, meeting, start.start.clone()))
            .map(|(put, meeting, start)| Substituted {
                equation: equation.clone(),
                from: from.clone(),
                into: into.clone(),
                place_flips: place_flips(&start, &put, equation, known),
                equation_flips: from
                    .as_ref()
                    .and_then(|at| known.alike_how(equation, &at.written))
                    .map(|m| m.flips)
                    .unwrap_or_default(),
                start,
                put,
                meeting,
                define_facing,
                line_facing,
            })
    };
    Some(SubstitutionReading { faults, found })
}

/// Each calculation row and substitution row of a step, and each of its
/// requires lines, read as the step its reason would be.
pub(super) fn reasons_as_steps(step: &Step, thm: &Theorem, known: &Known) -> Vec<Step> {
    // A row or link stands inside its step, whose requires lines say what
    // it rests on as the step's check reads them: a row dropping `− 0` from
    // F(x) − 0 rests on the step's `requires F(x) ∈ ℝ`.
    let rows = chain_reasons(&step.just, &thm.path, known.rows_met())
        .into_iter()
        .filter_map(|req| {
            let by = req.by.as_ref().ok()?;
            Some(Step {
                requires: step.requires.clone(),
                ..reason_as_step(step, &req, by)
            })
        });
    let requires = step
        .requires
        .iter()
        .filter_map(|req| requires_read_as_step(step, req));
    rows.chain(requires).collect()
}

/// How each `substitute` step, calculation row and requires line makes its
/// claim (`record::Substituted`), as `check_substitutes` read it, by the line
/// of its justification; none for one with a fault, or whose substitution
/// is found only in the standard order or by the claim's other form.
pub fn substitutions(
    thm: &Theorem,
    library: &Library,
    known: &Known,
) -> IndexMap<usize, Substituted> {
    let mut out = IndexMap::new();
    for step in &thm.steps {
        let reasons = reasons_as_steps(step, thm, known);
        for at in iter::once(step.clone()).chain(reasons) {
            let Some(reading) = substitution_reading(&at, thm, library, known) else {
                continue;
            };
            if let (true, Some(found)) = (reading.faults.is_empty(), reading.found) {
                out.insert(at.just.line, found);
            }
        }
    }
    out
}

/// Of each `substitute` step, and each requires line whose reason is one,
/// that takes its equation from a define by cases, the case the equation
/// takes (`CheckedTheorem::define_cases`), as a step citing the define is read
/// (`formulas::case_of`); by the line of the step's justification.
pub fn substitute_cases(
    thm: &Theorem,
    library: &Library,
    known: &Known,
    substituted: &IndexMap<usize, Substituted>,
) -> IndexMap<usize, TakenCase> {
    let wrappers = super::super::formulas::wrappers(library.env);
    let mut out = IndexMap::new();
    for DefineSubstitution { at, equation } in define_substitutions(thm, substituted) {
        let parts = known.parts(&at, library);
        if let Some(taken) = super::super::formulas::case_of(
            &at, equation, &parts, &wrappers, library, known,
        ) {
            out.insert(at.just.line, taken);
        }
    }
    out
}

/// Of each `substitute` step, and each requires line whose reason is one,
/// that takes its equation from a define, how the define's value at the
/// side it names meets the other side (`CheckedTheorem::value_meetings`), as
/// a step citing the define is read (`formulas::value_met`); by the line of
/// the step's justification.
pub fn substitute_values(
    thm: &Theorem,
    library: &Library,
    known: &Known,
    substituted: &IndexMap<usize, Substituted>,
) -> IndexMap<usize, Meeting> {
    let wrappers = super::super::formulas::wrappers(library.env);
    let mut out = IndexMap::new();
    for DefineSubstitution { at, equation } in define_substitutions(thm, substituted) {
        let parts = known.parts(&at, library);
        if let Some(met) = super::super::formulas::value_met(
            equation, &parts, &wrappers, library, known,
        ) {
            out.insert(at.just.line, met);
        }
    }
    out
}

/// A `substitute` step, or a requires line read as one, that takes its
/// equation from a define (`define_substitutions`).
struct DefineSubstitution<'s> {
    /// The step, or the requires line read as a step.
    at: Step,
    /// The equation, as the page writes it (`Substituted::equation`).
    equation: &'s Node,
}

/// Each `substitute` step, and each requires line whose reason is one, that
/// takes its equation from a define of the theorem's, with the equation the
/// checker recorded for it.
fn define_substitutions<'s>(
    thm: &Theorem,
    substituted: &'s IndexMap<usize, Substituted>,
) -> Vec<DefineSubstitution<'s>> {
    let mut out = Vec::new();
    for step in &thm.steps {
        let reasons = step
            .requires
            .iter()
            .filter_map(|req| requires_read_as_step(step, req));
        for at in iter::once(step.clone()).chain(reasons) {
            let Some(recorded) = substituted.get(&at.just.line) else {
                continue;
            };
            let Some(source) = at.just.source.as_ref().map(|s| s.named().to_string())
            else {
                continue;
            };
            if !thm.defines.iter().any(|d| d.label == source) {
                continue;
            }
            out.push(DefineSubstitution {
                at,
                equation: &recorded.equation,
            });
        }
    }
    out
}

/// Each substitution `substituted` records into a line's sentences together
/// whose claim has as many sentences, taken sentence by sentence
/// (`CheckedTheorem::substituted_sentences`): claim sentence k as the line's
/// sentence k with the equation put in, at the places found between the two
/// as the page writes them (`matching::substitution_places`), or at none
/// where the putting leaves the sentence as it is. None of a step where a
/// pair is neither.
pub fn sentence_substitutions(
    thm: &Theorem,
    known: &Known,
    substituted: &IndexMap<usize, Substituted>,
) -> IndexMap<(usize, usize), Substituted> {
    let mut out = IndexMap::new();
    for (line, s) in substituted {
        let SubstitutedInto::Line(at) = &s.into else {
            continue;
        };
        if at.sentence.is_some() || at.part.is_some() || at.implied.is_some() {
            continue;
        }
        let Some(step) = thm.steps.iter().find(|st| st.just.line == *line) else {
            continue;
        };
        let claims: Option<Vec<Node>> = step
            .claim
            .sentences()
            .iter()
            .map(|c| known.read_as_written(c))
            .collect();
        let Some(claims) = claims else {
            continue;
        };
        let scope = known.scope(step);
        let Some(stated) = scope.get(&at.line) else {
            continue;
        };
        let says = known.says(stated);
        let mut sentences: Vec<(usize, Node)> = says
            .iter()
            .filter_map(|said| match said.from {
                SaidFrom::Sentence(k) => Some((k, said.written.clone())),
                _ => None,
            })
            .collect();
        sentences.sort_by_key(|(k, _)| *k);
        if claims.len() < 2 || sentences.len() != claims.len() {
            continue;
        }
        let [left, right] = s.equation.children() else {
            continue;
        };
        let mut each = Vec::new();
        for ((k, start), claim) in sentences.into_iter().zip(&claims) {
            let put = match start.spelt_alike(claim) {
                true => Some(SubstitutionPlaces {
                    turned: s.put.turned,
                    places: Vec::new(),
                }),
                false => matching::substitution_places(&start, claim, left, right),
            };
            let Some(put) = put else {
                each.clear();
                break;
            };
            each.push((
                (*line, k),
                Substituted {
                    equation: s.equation.clone(),
                    from: s.from.clone(),
                    into: SubstitutedInto::Line(FirstAt {
                        line: at.line.clone(),
                        sentence: Some(k),
                        part: None,
                        at_letter: false,
                        written: start.clone(),
                        implied: None,
                        implying: None,
                        pair: None,
                    }),
                    start,
                    put,
                    meeting: Meeting::default(),
                    place_flips: Vec::new(),
                    equation_flips: s.equation_flips.clone(),
                    define_facing: s.define_facing,
                    line_facing: s.line_facing,
                },
            ));
        }
        out.extend(each);
    }
    out
}

/// Each row of a `substitute` step after the first, by its reason's line
/// (`CheckedTheorem::substituted_rows`): the change its reason proves, put
/// into the row above (`SubstitutedInto::RowAbove`) at the places the
/// change's left side stands where the row has its right.
pub fn row_substitutions(
    thm: &Theorem,
    library: &Library,
    known: &Known,
) -> IndexMap<usize, Substituted> {
    thm.steps
        .iter()
        .flat_map(|step| step_row_substitutions(step, thm, library, known))
        .collect()
}

/// Where an equation's one side is put for the other to make `aim` from
/// `start`, read as the page writes the trees (`matching::substitution_places`),
/// and how what that makes meets `aim`: as it stands, or, where the putting
/// makes the aim only as `Known::alike_how` meets the two, an identity
/// element it leaves dropped, `1·x` written `x`, the aim written turned
/// round, `c ≡ b` of `b ≡ c`, or a listed set's members in another order:
/// the side put for at every place it stands. An equation written turned
/// round is first tried as `start` is, turned back, so that the side may be
/// put for at some of its places there too: b = 5 put into `a + b = c + b`
/// makes `c + 5 = a + b`. A place the page writes in
/// another order of the parts of a notation that stands in no order, |BA|
/// for the side |AB|, is a place all the same; a backend turns it first.
pub(super) fn put_found(
    start: &Node,
    aim: &Node,
    equation: &Node,
    library: &Library,
    known: &Known,
) -> Option<(SubstitutionPlaces, Meeting)> {
    let [left, right] = equation.children() else {
        return None;
    };
    matching::substitution_places(start, aim, left, right)
        .map(|put| (put, Meeting::default()))
        .or_else(|| {
            let [first, second] = aim.children() else {
                return None;
            };
            if !known.ctx.equations.contains(&aim.notation()) {
                return None;
            }
            let back = aim.with_children(vec![second.clone(), first.clone()]);
            let put = matching::substitution_places(start, &back, left, right)?;
            Some((put, known.alike_how(&back, aim)?))
        })
        .or_else(|| {
            [(left, right, false), (right, left, true)]
                .into_iter()
                .find_map(|(was, now, turned)| {
                    let mut places = matching::places_of(start, was);
                    if places.is_empty() {
                        places = matching::places_alike(start, was, &library.ctx);
                    }
                    if places.is_empty() {
                        return None;
                    }
                    let made = matching::put_at_places(start, &places, now);
                    let met = known.alike_how(&made, aim)?;
                    Some((SubstitutionPlaces { turned, places }, met))
                })
        })
}

/// Each place of `put` in `start` that writes the side put for in another
/// order of a notation's parts, the side's term first.
pub(super) fn place_flips(
    start: &Node,
    put: &SubstitutionPlaces,
    equation: &Node,
    known: &Known,
) -> Vec<Flip> {
    let [left, right] = equation.children() else {
        return Vec::new();
    };
    let was = match put.turned {
        true => right,
        false => left,
    };
    put.places
        .iter()
        .filter_map(|path| {
            let mut at = start;
            for &k in path {
                at = at.children().get(k)?;
            }
            known.alike_how(was, at)
        })
        .flat_map(|m| m.flips)
        .collect()
}

/// `row_substitutions` of one step, the places found by `put_found`.
pub(super) fn step_row_substitutions(
    step: &Step,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) -> Vec<(usize, Substituted)> {
    let Some(Ok(rows)) =
        proof::substitute_rows(&step.just, &thm.path, known.rows_met())
    else {
        return Vec::new();
    };
    let read = |w: &Written| known.read_as_written(&w.formula().ok()?);
    rows.windows(2)
        .filter_map(|pair| {
            let (above, row) = (&pair[0], &pair[1]);
            let reason = row.reason.as_ref()?;
            let (start, aim, equation) = (
                read(&above.formula)?,
                read(&row.formula)?,
                read(&reason.fact)?,
            );
            let (put, meeting) = put_found(&start, &aim, &equation, library, known)?;
            Some((
                reason.line,
                Substituted {
                    place_flips: place_flips(&start, &put, &equation, known),
                    equation: equation.clone(),
                    from: None,
                    into: SubstitutedInto::RowAbove,
                    start,
                    put,
                    meeting,
                    equation_flips: Vec::new(),
                    define_facing: None,
                    line_facing: None,
                },
            ))
        })
        .collect()
}

/// An obtain reaches a "there is" of the item it names.
///
/// What it claims is that existential's body, which `check_conclusion` does
/// not read. It does read the way there: a definition that gives one only
/// from a line saying n is odd, cited by an obtain that cites no such line,
/// has nothing to unfold.
pub fn check_obtained(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    for step in &thm.steps {
        let just = &step.just;
        let Some(item) = just.cited_item() else {
            continue;
        };
        if !just.head.is(Method::Obtain) {
            continue;
        }
        let Some(groups) = library.groups(&just.item(&item)) else {
            continue;
        };
        let parts = known.parts(step, library);
        // A hypothesis nothing supplies is `check_hypotheses`'s to name; the
        // way to the "there is" fails for it, and saying so again would
        // point at the line the step does cite.
        if !obtains(
            &groups,
            &parts.facts,
            &parts.claims,
            &just.obtained,
            &parts.seed,
            &parts.cite(library),
        ) && unsupplied(step, known, library).is_none()
        {
            report.say(
                &thm.path,
                just.line,
                format!(
                    "{} obtains from {item}, which says there is one only from something the step does not cite",
                    step.called()
                ),
            );
        }
    }
}

/// What an obtain claims is the "there is" it obtains from, with its letters
/// the names obtained: a membership for each name, then the body
/// (`SYNTAX.md`). The "there is" is the line the step names, or what the
/// item it cites gives there. A definition that unfolds gives the existence
/// the step claims, which the elaborator reaches from the claim. The claim's
/// first sentences are the memberships, one for each name: one written
/// `x ∈ S`, `C ⊆ A` or `f : X → Y` is compared with the "there is"'s, and one
/// a notation spells another way is the elaborator's to read. The sentences
/// after them are the body, compared with its parts in any order. Each is
/// compared as one formula (`Known::alike`).
pub fn check_obtained_claims(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    for step in &thm.steps {
        if let Some(read) = obtained_reading(step, thm, library, known) {
            for (line, said) in read.faults {
                report.say(&thm.path, line, said);
            }
        }
    }
}

/// What the checker records of the obtain steps, each by the line of its
/// justification (`obtained_parts`).
pub struct Obtains {
    /// How each step's sentences after its memberships meet the parts of
    /// the "there is" it obtains from (`record::ObtainedPart`).
    pub parts: IndexMap<usize, Vec<ObtainedPart>>,
    /// Of a step that obtains from a line, where on it the "there is"
    /// stands: a sentence, a part of one, or a "for all" read at a block's
    /// letter (`CheckedTheorem::obtained_from`).
    pub from: IndexMap<usize, FirstAt>,
    /// The "there is" each obtain step obtains from, at the step's values
    /// (`CheckedTheorem::obtained_existence`).
    pub existence: IndexMap<usize, Node>,
    /// How each step's memberships meet the "there is"'s
    /// (`CheckedTheorem::obtained_memberships`).
    pub memberships: IndexMap<usize, Vec<Option<Meeting>>>,
}

/// `Obtains` of each obtain step; no parts for a step whose sentences do
/// not meet the "there is" it obtains from.
pub fn obtained_parts(thm: &Theorem, library: &Library, known: &Known) -> Obtains {
    let mut out = Obtains {
        parts: IndexMap::new(),
        from: IndexMap::new(),
        existence: IndexMap::new(),
        memberships: IndexMap::new(),
    };
    for step in &thm.steps {
        let just = &step.just;
        let from_line = just.head.is(Method::Obtain)
            && !just.obtained.is_empty()
            && just.cited_item().is_none();
        if from_line {
            if let Some(LineExistence::Found { at: Some(at), .. }) =
                line_existence(step, library, known)
            {
                out.from.insert(just.line, at);
            }
        }
        let Some(read) = obtained_reading(step, thm, library, known) else {
            continue;
        };
        if read.faults.is_empty() {
            out.parts.insert(just.line, read.parts);
            out.memberships.insert(just.line, read.memberships);
            if let Some(existence) = read.existence {
                out.existence.insert(just.line, existence);
            }
        }
    }
    out
}

/// An obtain step read against the "there is" it obtains from: what is
/// wrong with its claim, by line, and how its sentences meet the parts.
pub(super) struct ObtainedReading {
    pub(super) faults: Vec<(usize, String)>,
    pub(super) parts: Vec<ObtainedPart>,
    /// How each membership claimed meets the one the "there is" gives
    /// (`Obtains::memberships`).
    pub(super) memberships: Vec<Option<Meeting>>,
    /// The "there is" read at the step's values, which the build reads
    /// the obtained letters out of; None where none is found.
    pub(super) existence: Option<Node>,
}

/// The "there is" an obtain that cites no item takes from the line it
/// names (`line_existence`).
enum LineExistence {
    /// The one the line says, and where on the line it stands; None where
    /// no one place on the line states it. `node` is as the line writes it.
    Found { node: Node, at: Option<FirstAt> },
    /// Why the line states no one existence to obtain from.
    Fault(&'static str),
}

/// The line's one "there is" among what it says (`Known::says`): a
/// sentence, a part of one, or a "for all" read at a block's letter; or, of
/// a line of one sentence that says no "there is" in the notations read as
/// one, that sentence, which a part or a function said otherwise is, read
/// on. A fault where the line says none or several. None for a step that
/// names no line, or a line that does not read, which `check_formulas`
/// says.
fn line_existence(
    step: &Step,
    library: &Library,
    known: &Known,
) -> Option<LineExistence> {
    let just = &step.just;
    let stated = just
        .refs
        .first()
        .and_then(|r| known.scope(step).get(r).cloned())?;
    if !known.reads(&stated) {
        return None;
    }
    // Each thing the line says is a "there is" as written, or as a define
    // the step cites at its head reads it, and is kept as the page writes
    // it.
    let cited = known.unfolds_step(step);
    let reading = matching::Reading::with(&library.ctx, &cited);
    let is_existence = |n: &Node| library.ctx.existences.contains(&n.notation());
    let said = known.says(&stated);
    let existences: Vec<&Node> = said
        .iter()
        .filter(|s| {
            is_existence(&s.written)
                || matching::head_read_out(&s.written, reading)
                    .is_some_and(|r| is_existence(&r))
        })
        .map(|s| &s.written)
        .collect();
    let sentences: Vec<&Node> = said
        .iter()
        .filter(|s| matches!(s.from, SaidFrom::Sentence(_)))
        .map(|s| &s.written)
        .collect();
    let one = match (existences.as_slice(), sentences.as_slice()) {
        ([], [one]) | ([one], _) => *one,
        ([], _) => return Some(LineExistence::Fault("says no \"there is\"")),
        _ => {
            return Some(LineExistence::Fault(
                "says more than one \"there is\"; obtain from a line that says one",
            ))
        }
    };
    let unfolds = known.parts(step, library).unfolds.clone();
    Some(LineExistence::Found {
        at: fact_at_through(
            step,
            &just.refs,
            None,
            one,
            unfolds.as_deref(),
            known,
            library,
        ),
        node: one.clone(),
    })
}

/// `check_obtained_claims` of one step; None for a step that is no obtain,
/// or one another check reports or the elaborator reads.
pub(super) fn obtained_reading(
    step: &Step,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) -> Option<ObtainedReading> {
    let mut reading = ObtainedReading {
        faults: Vec::new(),
        parts: Vec::new(),
        memberships: Vec::new(),
        existence: None,
    };
    let just = &step.just;
    if !just.head.is(Method::Obtain) {
        return None;
    }
    if just.obtained.is_empty() {
        return None;
    }
    let names: Vec<&str> = just.obtained.iter().map(String::as_str).collect();
    let existence = match just.cited_item() {
        None => match line_existence(step, library, known)? {
            LineExistence::Found { node, .. } => Some(node),
            LineExistence::Fault(says) => {
                reading.faults.push((
                    just.line,
                    format!(
                        "{} obtains {} from a line, which {says}",
                        step.called(),
                        names.join(", ")
                    ),
                ));
                return Some(reading);
            }
        },
        Some(item) => {
            let name = just.item(&item);
            let groups = library.groups(&name)?;
            // A definition unfolded is its right side at the step's own
            // values: from `n is even ↔ there is k ∈ ℤ with n = 2k`,
            // `def:even n := P` obtains a k with P = 2k.
            if library.item(&name).is_some_and(|i| i.unfolds()) {
                let read = searched(step, Search::Obtains, known, library)?;
                let Built(taken) = &*read else {
                    return None;
                };
                let seed = &taken.binding;
                // The right side where it says "there is", or the one part of
                // it that does: `set-builder`'s "u ∈ X and P(u)" with P a
                // "there is".
                groups
                    .iter()
                    .flat_map(|g| &g.gives)
                    .filter(|g| {
                        g.notation() == BICONDITIONAL && g.children().len() == 2
                    })
                    .map(|g| filled(&g.children()[1], seed, &library.ctx))
                    .find_map(|right| match exhibited(&right, library) {
                        Some(_) => Some(right),
                        None => conjuncts(&right, library)
                            .into_iter()
                            .find(|part| exhibited(part, library).is_some()),
                    })
            } else {
                let read = searched(step, Search::Obtains, known, library)?;
                let Built(taken) = &*read else {
                    return None; // `check_obtained` reports it
                };
                // A sentence that says "there is", or one whose `↔` says it
                // on its right, given its left by a line the step cites:
                // `mod-remainder` obtains q from a mod m = r.
                groups[taken.group]
                    .gives
                    .iter()
                    .map(|g| filled(g, &taken.binding, &library.ctx))
                    .find_map(|g| match (g.notation(), g.children()) {
                        _ if exhibited(&g, library).is_some() => Some(g),
                        (BICONDITIONAL, [_, right])
                            if exhibited(right, library).is_some() =>
                        {
                            Some(right.clone())
                        }
                        _ => None,
                    })
            }
        }
    };
    let existence = existence?;
    reading.existence = Some(existence.clone());
    // The claim and the "there is" are compared as written, a define the
    // step cites read out where they differ (`Parts::unfolds`).
    let unfolds = known.parts(step, library).unfolds.clone();
    let meets = |a: &Node, b: &Node| known.alike_through(a, b, unfolds.as_deref());
    // The letters in the order the "there is" binds them, each the name
    // obtained in its place.
    let mut order: Vec<BoundLevel> = Vec::new();
    let mut taken = 0;
    let mut body = &existence;
    // Where the body stands in the "there is", down each one it is under.
    let mut body_at: Vec<usize> = Vec::new();
    while taken < names.len() {
        let (THERE_IS | THERE_IS_GROUP, Some((level, Some(inner)))) =
            (body.notation(), BoundLevel::of(body))
        else {
            break;
        };
        taken += level.names.len();
        order.push(level);
        body_at.push(body.children().len() - 1);
        body = inner;
    }
    if taken != names.len() {
        // A line or an item that says no "there is" at all where one is
        // left to take has nothing to obtain; another spelling of one, a
        // part or a function, is the elaborator's to read.
        if !library.ctx.existences.contains(&body.notation()) {
            let from = just.cited_item().unwrap_or_else(|| "a line".to_string());
            reading.faults.push((
                just.line,
                format!(
                    "{} obtains {} from {from}, which says no \"there is\" of as many",
                    step.called(),
                    names.join(", ")
                ),
            ));
            return Some(reading);
        }
        return None;
    }
    let mut put = Binding::new();
    for (letter, name) in order.iter().flat_map(|l| l.names).zip(&names) {
        if letter.text() != *name {
            let written = Written::new(*name, &thm.path, just.line);
            let Some(named) = written
                .formula()
                .ok()
                .and_then(|s| known.read_as_written(&s))
            else {
                continue;
            };
            put.insert(letter.text(), named);
        }
    }
    let Some(said) = step
        .claim
        .sentences()
        .iter()
        .map(|s| known.read_as_written(s))
        .collect::<Option<Vec<Node>>>()
    else {
        return None; // `check_formulas` says it does not read
    };
    // Each membership claimed meets the one the "there is" gives, `X ⊆ A`
    // the other form of `X ∈ 𝒫A` and `f : X → Y` of membership in the
    // functions from X to Y; one a notation spells otherwise is the
    // elaborator's to read.
    for (level, claimed) in order.iter().zip(&said) {
        let member = substitute_apart(&level.said(library.env.g), &put, &library.ctx);
        let meeting = meets(claimed, &member);
        let Some(domain) = level.domain else {
            if meeting.is_none() {
                reading.faults.push((
                    step.line,
                    format!(
                        "{} claims {}, and what it obtains says {}",
                        step.called(),
                        known.print(claimed),
                        known.print(&member)
                    ),
                ));
            }
            reading.memberships.push(meeting);
            continue;
        };
        let letter = &level.names[0];
        // The type the "there is" gives a function, in the claim's form.
        let typed = match (claimed.notation(), domain.notation(), domain.children()) {
            (FUNCTION_TYPE, FUNCTIONS_FROM, [from, to]) => {
                let typed = vec![letter.clone(), from.clone(), to.clone()];
                let typed = page::made_by_name(library.env.g, FUNCTION_TYPE, typed);
                Some(substitute_apart(&typed, &put, &library.ctx))
            }
            _ => None,
        };
        let missed = match (&typed, claimed.notation()) {
            (Some(typed), _) => meeting.is_none() && meets(claimed, typed).is_none(),
            (None, MEMBERSHIP) => meeting.is_none(),
            (None, SUBSET) => domain.notation() == POWERSET && meeting.is_none(),
            (None, _) => false,
        };
        reading.memberships.push(meeting);
        if missed {
            // Said as the claim's sentence spells a membership, as `there is
            // X ⊆ A` writes its binder: X ⊆ A, not X ∈ 𝒫A.
            let shown = match (claimed.notation(), domain.children()) {
                (SUBSET, [whole]) => {
                    let part = vec![letter.clone(), whole.clone()];
                    let part = page::made(library.env.g, SUBSET_OF, part);
                    substitute_apart(&part, &put, &library.ctx)
                }
                _ => typed.unwrap_or(member),
            };
            reading.faults.push((
                step.line,
                format!(
                    "{} claims {}, and what it obtains says {}",
                    step.called(),
                    known.print(claimed),
                    known.print(&shown)
                ),
            ));
        }
    }
    let owes: Vec<Node> = conjuncts(body, library)
        .iter()
        .map(|w| substitute_apart(w, &put, &library.ctx))
        .collect();
    // Each part of each sentence after the memberships, with its
    // sentence's place in the claim and its own in the sentence.
    let claimed: Vec<(usize, usize, Node)> = said
        .iter()
        .enumerate()
        .skip(order.len())
        .flat_map(|(s, c)| {
            conjuncts(c, library)
                .into_iter()
                .enumerate()
                .map(move |(p, part)| (s, p, part))
        })
        .collect();
    // Each part meets the first part of the "there is" left that it is
    // alike, the one in its own place first.
    let mut left: Vec<usize> = (0..owes.len()).collect();
    let mut all = true;
    for (k, (sentence, part, c)) in claimed.iter().enumerate() {
        let ahead = left.iter().position(|&o| o == k);
        let found = ahead
            .and_then(|at| Some((at, meets(c, &owes[k])?)))
            .or_else(|| {
                left.iter()
                    .enumerate()
                    .find_map(|(at, &o)| Some((at, meets(c, &owes[o])?)))
            });
        let Some((at, meeting)) = found else {
            all = false;
            break;
        };
        let owed = left.remove(at);
        let ands = &library.ctx.conjunctions;
        let sides = |node: &Node, i: usize| {
            part_at(node, i, ands)
                .filter(|p| p.link.is_none())
                .map(|p| p.sides)
        };
        reading.parts.push(ObtainedPart {
            sentence: *sentence,
            part: *part,
            owed,
            owed_written: owes[owed].clone(),
            claimed: c.clone(),
            meeting,
            part_at: sides(&said[*sentence], *part),
            owed_at: sides(body, owed).map(|s| [body_at.clone(), s].concat()),
        });
    }
    if !all || !left.is_empty() {
        let says: Vec<String> = owes.iter().map(|o| known.print(o)).collect();
        reading.faults.push((
            step.line,
            format!(
                "{} claims other than what it obtains, which says {}",
                step.called(),
                says.join(". ")
            ),
        ));
    }
    Some(reading)
}
