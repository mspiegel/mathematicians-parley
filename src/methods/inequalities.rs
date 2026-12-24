//! Whether an `inequalities` step holds (`METHODS.md`, inequalities): its
//! claim follows by linear arithmetic over an ordered field from what the
//! lines it cites say, each part of them, and the bounds a membership among
//! them implies. The arithmetic is `linear`'s; the proof the build writes of
//! what is decided here is `crate::metamath::calculators`.

use std::collections::BTreeSet;

use num_traits::Zero;

use crate::term::{FloatLabels, Term};

use super::algebra::parts;
use super::field::q;
use super::field::Q;
use super::linear::{self, Contradiction, How};
use crate::rules;
use crate::rules::SPLIT;

/// Whether a plain `inequalities` step's claim follows from `cited`, the
/// lines the step cites, each read with its parts (`algebra::parts`), and
/// `implied`, what a membership among them implies, of which a disequality
/// says nothing to an order (`METHODS.md`, inequalities, What a step does):
/// by a combination that adds the facts as they stand, each once, and the
/// claim's sides the sums of theirs. A disequality taken both ways adds no
/// side. None where the claim is no relation `linear` reads.
pub fn decide(
    claimed: &Term,
    cited: &[Term],
    implied: &[Term],
    labels: &FloatLabels,
) -> Option<bool> {
    // A claim of two facts or more, `0 ≤ e and e ≤ 9`, holds where each
    // does, as the build proves each and joins them.
    let claims = claim_parts(claimed, labels)?;
    let read = Given::of(cited, implied, labels);
    Some(
        claims
            .iter()
            .all(|part| added(&part.term, &part.fact, &read, labels)),
    )
}

/// One fact a claim says.
struct ClaimPart {
    /// The term it is read from.
    term: Term,
    fact: linear::Fact,
}

/// Each fact a claim says; None where one is no relation `linear` reads.
fn claim_parts(claimed: &Term, labels: &FloatLabels) -> Option<Vec<ClaimPart>> {
    parts(claimed)
        .into_iter()
        .filter(|part| !conjoined(part))
        .map(|term| linear::fact(&term, labels).map(|fact| ClaimPart { term, fact }))
        .collect()
}

/// What a plain step adds: the facts, the term each is read from, how many
/// of them, first, the lines the step cites give, and the disequalities a
/// membership among them implies.
struct Given {
    facts: Vec<linear::Fact>,
    said_as: Vec<Term>,
    /// The cited line each fact is of, by its place among them; None for
    /// one a membership implies.
    term_of: Vec<Option<usize>>,
    /// Where each fact a membership implies stands in `implied`, by the
    /// fact's place; None for a cited one.
    implied_of: Vec<Option<usize>>,
    cited: usize,
    apart: Vec<linear::Fact>,
    /// Where each of `apart` stands in `implied`.
    apart_of: Vec<usize>,
}

impl Given {
    /// The facts of the lines `cited`, each part of them, and of `implied`,
    /// what a membership among them implies. A membership's bounds are
    /// offered as facts, but a disequality among them, `k ≠ 0` from
    /// `k ∈ ℕ`, only as a disequality the step may claim.
    fn of(cited: &[Term], implied: &[Term], labels: &FloatLabels) -> Given {
        let mut facts = Vec::new();
        let mut said_as = Vec::new();
        let mut term_of = Vec::new();
        let mut implied_of = Vec::new();
        for (i, held) in cited.iter().enumerate() {
            for said in parts(held) {
                if let Some(fact) = linear::fact(&said, labels) {
                    facts.push(fact);
                    said_as.push(said);
                    term_of.push(Some(i));
                    implied_of.push(None);
                }
            }
        }
        let cited = facts.len();
        let mut apart = Vec::new();
        let mut apart_of = Vec::new();
        for (j, said) in implied.iter().enumerate() {
            match linear::fact(said, labels) {
                Some(fact) if fact.how == How::Ne => {
                    apart.push(fact);
                    apart_of.push(j);
                }
                Some(fact) => {
                    facts.push(fact);
                    said_as.push(said.clone());
                    term_of.push(None);
                    implied_of.push(Some(j));
                }
                None => {}
            }
        }
        Given {
            facts,
            said_as,
            term_of,
            implied_of,
            cited,
            apart,
            apart_of,
        }
    }
}

/// Whether one claim follows from what is given by adding it as it stands
/// (`decide`). Where it adds no cited line, the claim rests on the facts a
/// step takes unwritten alone, `m < m + 1` or `a ≤ a`, and is one step.
fn added(
    part: &Term,
    claim: &linear::Fact,
    given: &Given,
    labels: &FloatLabels,
) -> bool {
    // A disequality is reached by adding nothing: from an order it is a
    // `weakening` row, so a step claims one only as a cited line or a
    // membership's bound says it.
    if claim.how == How::Ne {
        let restates = |f: &linear::Fact| {
            f.how == How::Ne
                && (f.side.minus(&claim.side).is_zero()
                    || f.side.plus(&claim.side).is_zero())
        };
        return given.facts.iter().chain(&given.apart).any(restates);
    }
    accepted(part, claim, given, &given.term_of, labels).is_some()
}

/// The facts and the claim denied, last, which together contradict where
/// the claim follows; and the line each is of, None for the denial.
struct Denied {
    all: Vec<linear::Fact>,
    all_lines: Vec<Option<usize>>,
}

/// `facts` with `claim` denied after them (`Denied`), `lines` saying the
/// line each fact is of.
fn with_denial(
    facts: &[linear::Fact],
    claim: &linear::Fact,
    lines: &[Option<usize>],
) -> Denied {
    let mut all = facts.to_vec();
    all.push(linear::opposite(claim));
    let mut all_lines = lines.to_vec();
    all_lines.resize(all.len(), None);
    Denied { all, all_lines }
}

/// How the facts of `given` and the claim denied, last, contradict where
/// the claim is no disequality, by their places: the first combination of
/// them that adds as they stand (`linear::alike_combinations`, resting on
/// the most of the lines `lines` says each is of) whose sum is the claim
/// (`sums_to`). Where a disequality is among the facts, the one
/// contradiction `linear::contradiction` finds, which takes it both ways.
/// None where no combination is the claim.
fn accepted(
    part: &Term,
    claim: &linear::Fact,
    given: &Given,
    lines: &[Option<usize>],
    labels: &FloatLabels,
) -> Option<Contradiction> {
    let Denied { all, all_lines } = with_denial(&given.facts, claim, lines);
    let found: Vec<Contradiction> = if all.iter().any(|f| f.how == How::Ne) {
        linear::contradiction(&all, &all_lines, true)
            .into_iter()
            .collect()
    } else {
        linear::alike_combinations(&all, &all_lines)
            .found
            .into_iter()
            .map(Contradiction::Combined)
            .collect()
    };
    found
        .into_iter()
        .find(|one| sums_to(part, claim, given, &one.used(), labels))
}

/// Whether the facts of `given` at `used` add to the claim as they stand
/// (`accepted`): as strict as the claim says, equations from equations
/// alone, and the claim's sides the sums of theirs. Facts that add no cited
/// line are what a step takes unwritten, and the claim rests on them alone.
fn sums_to(
    part: &Term,
    claim: &linear::Fact,
    given: &Given,
    used: &BTreeSet<usize>,
    labels: &FloatLabels,
) -> bool {
    let facts = &given.facts;
    if !used.iter().any(|&i| i < given.cited) {
        return true;
    }
    // Lines added as they stand make a sum as strict as the strictest of
    // them: `a < b` gives `a < b`, and `a ≤ b` from it is a `weakening` row.
    let strict = used
        .iter()
        .any(|&i| i < given.cited && facts[i].how == How::Lt);
    if claim.how == How::Le && strict {
        return false;
    }
    // An equation is added from equations: from two orders it is
    // `antisymmetry`.
    let ordered = used
        .iter()
        .any(|&i| i < given.cited && matches!(facts[i].how, How::Le | How::Lt));
    if claim.how == How::Eq && ordered {
        return false;
    }
    let Some(claim_sides) = linear::sides(part, labels) else {
        return false;
    };
    let added: Vec<linear::Sides> = used
        .iter()
        .filter(|&&i| i < facts.len() && facts[i].how != How::Ne)
        .filter_map(|&i| linear::sides(&given.said_as[i], labels))
        .collect();
    linear::sums_sides(&claim_sides, &added)
}

/// Where a fact a step adds comes from (`PartUses`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    /// A fact of a line the step cites, by its place in `cited`.
    Cited(usize),
    /// What a membership among them implies, by its place in `implied`.
    Implied(usize),
}

/// The fact that says a disequality a claim restates (`PartUses::restates`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Restating {
    pub by: Source,
    /// Whether the fact says it the other way round, `b ≠ a` of `a ≠ b`.
    pub turned: bool,
}

/// What one part of a claim that follows rests on (`combined`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PartUses {
    /// The facts its combination adds, as they stand, each once, in order;
    /// none for a disequality, which restates a fact.
    pub uses: Vec<Source>,
    /// The cited disequalities the combination takes both ways, below and
    /// above (`METHODS.md`, inequalities, A disequality splits).
    pub split: Vec<Source>,
    /// For a disequality, the fact that says it.
    pub restates: Option<Restating>,
    /// How the facts and the claim denied contradict, with each fact's
    /// multiple; None for a disequality, which restates a fact.
    pub combination: Option<Weighed<Source>>,
}

/// What a combination adds (`Weighed`): one of the facts, or the claim
/// denied.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Added<F> {
    Fact(F),
    Denied,
}

/// One fact or the claim denied, and its multiple in a combination.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Multiple<F> {
    pub added: Added<F>,
    pub times: Q,
}

/// How the facts a claim rests on and the claim denied contradict
/// (`linear::Contradiction`), each fact named by `F`: one combination, or
/// a disequality taken both ways, a fact's or the claim denied where the
/// claim is an equation, with a combination for each reading, in which the
/// disequality stands for that reading.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Weighed<F> {
    Sum(Vec<Multiple<F>>),
    Split {
        at: Added<F>,
        below: Box<Weighed<F>>,
        above: Box<Weighed<F>>,
    },
}

impl<F> Weighed<F> {
    /// Each fact it takes, in the order `named` names them.
    pub fn facts(&self) -> Vec<&F> {
        fn of<F>(added: &Added<F>) -> Option<&F> {
            match added {
                Added::Fact(f) => Some(f),
                Added::Denied => None,
            }
        }
        match self {
            Weighed::Sum(sum) => sum.iter().filter_map(|m| of(&m.added)).collect(),
            Weighed::Split { at, below, above } => of(at)
                .into_iter()
                .chain(below.facts())
                .chain(above.facts())
                .collect(),
        }
    }

    /// The same with each fact named by `name`; None where one has no name.
    pub fn named<G>(&self, name: &impl Fn(&F) -> Option<G>) -> Option<Weighed<G>> {
        let added = |a: &Added<F>| -> Option<Added<G>> {
            Some(match a {
                Added::Fact(f) => Added::Fact(name(f)?),
                Added::Denied => Added::Denied,
            })
        };
        Some(match self {
            Weighed::Sum(sum) => Weighed::Sum(
                sum.iter()
                    .map(|m| {
                        Some(Multiple {
                            added: added(&m.added)?,
                            times: m.times.clone(),
                        })
                    })
                    .collect::<Option<_>>()?,
            ),
            Weighed::Split { at, below, above } => Weighed::Split {
                at: added(at)?,
                below: Box::new(below.named(name)?),
                above: Box::new(above.named(name)?),
            },
        })
    }
}

/// `found`, each place named by `name`: a fact, or the claim denied. None
/// where a place has no name. Each sum that takes the claim denied is
/// scaled to take it once, so that a fact's multiple is what it is taken at
/// to make the claim; a sum without it, the facts refuting each other, is
/// kept as found.
pub fn weighed<F>(
    found: &Contradiction,
    name: &impl Fn(usize) -> Option<Added<F>>,
) -> Option<Weighed<F>> {
    Some(match found {
        Contradiction::Combined(weights) => {
            let mut named = Vec::new();
            for (&j, w) in weights.iter().filter(|(_, w)| !w.is_zero()) {
                named.push((name(j)?, w.clone()));
            }
            let unit = named
                .iter()
                .find(|(a, _)| matches!(a, Added::Denied))
                .map(|(_, w)| w.clone())
                .unwrap_or_else(|| q(1));
            Weighed::Sum(
                named
                    .into_iter()
                    .map(|(added, w)| Multiple {
                        added,
                        times: w / &unit,
                    })
                    .collect(),
            )
        }
        Contradiction::Split { at, below, above } => Weighed::Split {
            at: name(*at)?,
            below: Box::new(weighed(below, name)?),
            above: Box::new(weighed(above, name)?),
        },
    })
}

/// `found`, over the facts `read` gives and the claim denied after them, by
/// where each fact comes from (`weighed`).
fn by_source(found: &Contradiction, read: &Given) -> Option<Weighed<Source>> {
    let denied = read.facts.len();
    weighed(found, &|j: usize| -> Option<Added<Source>> {
        if j == denied {
            return Some(Added::Denied);
        }
        match (read.term_of.get(j), read.implied_of.get(j)) {
            (Some(Some(i)), _) => Some(Added::Fact(Source::Cited(*i))),
            (_, Some(Some(i))) => Some(Added::Fact(Source::Implied(*i))),
            _ => None,
        }
    })
}

/// What a claim that follows combines (`combined`).
pub struct Combined {
    /// Each part of the claim, in the order `algebra::parts` gives them.
    pub parts: Vec<PartUses>,
    /// The cited facts the combinations use, by their place in `cited`:
    /// those whose atoms are asked to be real (`METHODS.md`, inequalities,
    /// Hypotheses).
    pub cited: BTreeSet<usize>,
}

/// The facts a claim that follows combines (`METHODS.md`, inequalities: an
/// atom is one of the claim or of the facts the step combines). Each of
/// `cited` is a fact of a line the step cites, and `line_of` the line it is
/// of; `implied` is what a membership among them implies. For each part of
/// the claim the combination is `linear::certificate`'s, which rests on the
/// most lines, as the build takes it. None where the claim does not follow,
/// or is no relation `linear` reads.
pub fn combined(
    claimed: &Term,
    cited: &[Term],
    line_of: &[usize],
    implied: &[Term],
    labels: &FloatLabels,
) -> Option<Combined> {
    let claims = claim_parts(claimed, labels)?;
    let read = Given::of(cited, implied, labels);
    // The page's line each fact is of, which a combination rests on.
    let lines: Vec<Option<usize>> = read
        .term_of
        .iter()
        .map(|t| t.and_then(|i| line_of.get(i).copied()))
        .collect();
    let mut out = Combined {
        parts: Vec::new(),
        cited: BTreeSet::new(),
    };
    for part in &claims {
        if part.fact.how == How::Ne {
            out.cited
                .extend(restated_apart(&part.fact, cited, line_of, implied, labels)?);
            out.parts.push(PartUses {
                restates: Some(restating(&part.fact, &read)?),
                ..PartUses::default()
            });
            continue;
        }
        let found = accepted(&part.term, &part.fact, &read, &lines, labels)?;
        let used = found.used();
        let mut uses = PartUses {
            combination: Some(by_source(&found, &read)?),
            ..PartUses::default()
        };
        for &j in &used {
            let source = match (read.term_of.get(j), read.implied_of.get(j)) {
                (Some(Some(i)), _) => Source::Cited(*i),
                (_, Some(Some(i))) => Source::Implied(*i),
                // The claim denied, which the combination is against.
                _ => continue,
            };
            match read.facts[j].how == How::Ne {
                true => uses.split.push(source),
                false => uses.uses.push(source),
            }
        }
        out.cited.extend(
            used.iter()
                .filter_map(|&j| read.term_of.get(j).copied().flatten()),
        );
        out.parts.push(uses);
    }
    Some(out)
}

/// The fact that says a disequality claim, as `added` finds it: a cited
/// one, then one a membership implies. None where none says it.
fn restating(claim: &linear::Fact, read: &Given) -> Option<Restating> {
    let says = |f: &linear::Fact| -> Option<bool> {
        if f.how != How::Ne {
            return None;
        }
        match (
            f.side.minus(&claim.side).is_zero(),
            f.side.plus(&claim.side).is_zero(),
        ) {
            (true, _) => Some(false),
            (false, true) => Some(true),
            (false, false) => None,
        }
    };
    let cited = read.facts.iter().enumerate().find_map(|(j, f)| {
        let turned = says(f)?;
        let by = match (read.term_of[j], read.implied_of[j]) {
            (Some(i), _) => Source::Cited(i),
            (None, Some(i)) => Source::Implied(i),
            (None, None) => return None,
        };
        Some(Restating { by, turned })
    });
    cited.or_else(|| {
        read.apart.iter().zip(&read.apart_of).find_map(|(f, &i)| {
            Some(Restating {
                by: Source::Implied(i),
                turned: says(f)?,
            })
        })
    })
}

/// The cited facts a disequality claim combines, as `combined` gives them:
/// the combination `linear::used_facts` takes against its denial.
fn restated_apart(
    claim: &linear::Fact,
    cited: &[Term],
    line_of: &[usize],
    implied: &[Term],
    labels: &FloatLabels,
) -> Option<BTreeSet<usize>> {
    let mut given = Vec::new();
    // For each fact, the cited fact it is of and the page's line.
    let mut of_cited: Vec<Option<usize>> = Vec::new();
    let mut lines: Vec<Option<usize>> = Vec::new();
    for (i, held) in cited.iter().enumerate() {
        for said in parts(held) {
            if let Some(fact) = linear::fact(&said, labels) {
                given.push(fact);
                of_cited.push(Some(i));
                lines.push(line_of.get(i).copied());
            }
        }
    }
    for said in implied {
        if let Some(fact) = linear::fact(said, labels).filter(|f| f.how != How::Ne) {
            given.push(fact);
            of_cited.push(None);
            lines.push(None);
        }
    }
    given.push(linear::opposite(claim));
    lines.push(None);
    let used = linear::used_facts(&given, &lines, true)?;
    Some(
        used.iter()
            .filter_map(|j| of_cited.get(*j).copied().flatten())
            .collect(),
    )
}

/// Whether a term is a conjunction, which `algebra::parts` takes apart
/// (`rules::SPLIT`).
fn conjoined(term: &Term) -> bool {
    term.label()
        .is_some_and(|l| rules::lookup(SPLIT, l).is_some())
}

/// What a plain step `decide` refuses is told, its claim `shown` and the
/// step by its name (`Step::called`: step 4, or let D2 for a let's
/// reason). A claim that follows from the facts by linear
/// arithmetic, but not by adding them as they stand, is told the move it
/// takes is written as a row (`METHODS.md`, inequalities, Refusals): a
/// disequality from an order is a `weakening` row, and any other move a
/// row naming it, or a chain `transitivity`. Only one that does not follow
/// at all is told so.
pub fn refusal(
    shown: &str,
    step: &str,
    claimed: &Term,
    cited: &[Term],
    implied: &[Term],
    labels: &FloatLabels,
) -> String {
    let given = Given::of(cited, implied, labels);
    let claims = claim_parts(claimed, labels).unwrap_or_default();
    let follows = claims
        .iter()
        .all(|part| follows_linearly(&part.fact, &given));
    if claims.is_empty() || !follows {
        return format!("{shown} does not follow from what {step} cites");
    }
    if claims.iter().any(|part| part.fact.how == How::Ne) {
        return format!(
            "{shown} follows from an order {step} cites by a `weakening` row, and a plain inequalities step only adds its lines as they stand; write the line, then the claim with `weakening` as its reason"
        );
    }
    if claims
        .iter()
        .any(|part| !searched_whole(&part.fact, &given))
    {
        return format!(
            "{shown} may follow from what {step} cites by adding its lines as they stand, but they give more facts than a plain inequalities step tries every way of adding; cite fewer lines, or add them in steps of their own"
        );
    }
    format!(
        "{shown} follows from what {step} cites by a move other than adding its lines as they stand, which is all a plain inequalities step does; write the move as a row that names it, or a chain of lines as `transitivity`"
    )
}

/// Whether the search for the facts of `given` that add to `claim` as they
/// stand (`accepted`) reached its end, which one over too many facts does
/// not (`linear::Alike`).
fn searched_whole(claim: &linear::Fact, given: &Given) -> bool {
    let Denied { all, all_lines } = with_denial(&given.facts, claim, &given.term_of);
    linear::alike_combinations(&all, &all_lines).whole
}

/// Whether `claim` follows from what is given by any combination linear
/// arithmetic finds, whatever multiplies each fact. A disequality follows
/// where either order between its sides does.
fn follows_linearly(claim: &linear::Fact, given: &Given) -> bool {
    if claim.how == How::Ne {
        let below = linear::Fact::new(claim.side.clone(), How::Lt);
        let above = linear::Fact::new(claim.side.scaled(&q(-1)), How::Lt);
        return follows_linearly(&below, given) || follows_linearly(&above, given);
    }
    let Denied { all, all_lines } = with_denial(&given.facts, claim, &[]);
    linear::used_facts(&all, &all_lines, false).is_some()
}
