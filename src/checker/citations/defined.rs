//! Defined functions and the domains asked of them.

use std::{iter, slice};

use super::*;
use crate::checker::formulas::{
    numerals_decide, numerals_place, permuted_domain, says_again, HeldAt,
};
use crate::checker::library::{said_in_scope, Said};
use crate::checker::record::{
    AppliedDomain, Applies, BinderLetter, Cited, ConclusionDomains, DefineSide,
    DomainSaid, MemberBound, MetTrees, RecursionStep, StatedSupply, Substituted,
    SymbolRecursion,
};
use crate::corpus::{proof, DefineLine, HeadArgument, Hypothesis};
use crate::matching::{free_names, DroppedAt, ReadOutAt};
use crate::methods::inequalities::{self, Source};
use crate::methods::membership::{self, Shown, UsedBare};
use crate::methods::terms::term_of_node;
use crate::notations::{
    AT_MOST, DOMAIN, DOMAIN_OF, INTEGER_RANGE, MAP, MATRIX_SIGMA, PAIR, PRODUCT,
    PRODUCT_OVER, SUM, SUM_OVER, THERE_IS,
};
use crate::term::{FloatLabels, Term};
use crate::{citing, matching, sorts, Checked};

/// A defined function by name, with the domain of each argument in order.
#[derive(Clone)]
pub(in crate::checker) struct Defined {
    pub(super) name: String,
    /// The label a line cites it by; None for an import that gives none.
    pub(super) label: Option<String>,
    /// Each argument's domain, as the define writes it; of a function on
    /// pairs, each coordinate's.
    pub(super) domains: Vec<Written>,
    /// The product a function on pairs takes its one argument from, X × Y of
    /// `for (x, y) ∈ X × Y` (`Define::pairs`).
    pub(super) pairs: Option<Written>,
    /// Defined by recursion, whose domain is its step clause's index: the
    /// clause at k + 1 holds for k in the domain, and the base clause for
    /// its one argument.
    pub(super) recursive: bool,
}

impl Defined {
    /// The set each argument the function takes is from: of a function on
    /// pairs the one product, whose members are its arguments.
    fn takes(&self) -> &[Written] {
        match &self.pairs {
            Some(product) => slice::from_ref(product),
            None => &self.domains,
        }
    }

    /// What an application to `args` asks, each value with the set it is to
    /// be in: at a written pair (a, b) each coordinate is asked its own set.
    /// None where the function takes another number of arguments.
    fn asks<'a>(&'a self, args: &'a [Node]) -> Option<Vec<(&'a Node, &'a Written)>> {
        let (values, sets) = match args {
            [pair] if self.pairs.is_some() && pair.notation() == PAIR => {
                (pair.children(), self.domains.as_slice())
            }
            _ => (args, self.takes()),
        };
        (values.len() == sets.len()).then(|| values.iter().zip(sets).collect())
    }
}

/// A cited item's `let f : D → E` asks nothing of a function the citing
/// proof introduces with a type, `let g : X → Y`, whose type is its sort,
/// as a letter's membership is (`READERS.md`, a function's type). Of any
/// other f it asks a fact, which the step names, in its `from` or by a
/// requires line (R1): a function the proof defines has no type until a
/// line says one, `G : [a, b] → ℝ` by `function-into`. A let's reason and
/// its requires lines are asked as a step's requires lines are
/// (`lines_read_as_steps`).
pub fn check_defined_types(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
    scopes: &[FileScope],
) {
    let page = PageDefines::of(thm, known, scopes);
    let unders = lines_read_as_steps(thm, known);
    let steps = thm.steps.iter().map(|s| (s, false));
    let lines = unders.iter().map(|u| (u, true));
    for (step, under) in steps.chain(lines) {
        let letters = super::super::library::introduced(known, step);
        let at = page.at(&letters);
        if let Some(item) = step.just.cited_item().filter(|_| !under) {
            for TypeUnsaid {
                typed,
                define,
                itself,
            } in page.step_types_unsaid(step, library, known)
            {
                let message = match define {
                    Some(label) => unnamed_define(&step.called(), &item, &typed, &label, known),
                    None if itself => format!(
                        "{} cites {item}, which asks for {}, and nothing it cites or requires says it",
                        step.called(),
                        known.print(&typed)
                    ),
                    None => format!(
                        "{} cites {item}, which asks for {}, and nothing it cites or requires says it; a requires line says it, as {}, from a line saying the values on a set holding {}",
                        step.called(),
                        known.print(&typed),
                        values_everywhere(&typed, known),
                        typed.children().get(1).map(|d| known.print(d)).unwrap_or_default()
                    ),
                };
                report.say(&thm.path, step.just.line, message);
            }
        }
        for req in &step.requires {
            let Some((item, _)) = req.cited_item() else {
                continue;
            };
            let name = step.just.item(&item);
            let Some(parts) = requires_parts(step, req, &[], known, library) else {
                continue;
            };
            let cited = CitedItem {
                name: &name,
                stands: &stood_for(&parts, &name, library),
                named: req.refs(),
                step,
            };
            let unsaid = defined_types_unsaid(&parts, &cited, &at, library, known);
            for TypeUnsaid { typed, define, .. } in unsaid {
                let reason = thm
                    .defines
                    .iter()
                    .filter_map(|d| d.reason.as_ref())
                    .any(|reason| reason.line == req.line);
                let of = if reason {
                    "reason under"
                } else {
                    "requires line of"
                };
                let called = format!("the {of} {}", step.called());
                let message = match define {
                    Some(label) => unnamed_define(&called, &item, &typed, &label, known),
                    None => format!(
                        "{called} cites {item}, which asks for {}, and nothing it cites says it",
                        known.print(&typed)
                    ),
                };
                report.say(&thm.path, req.line, message);
            }
        }
    }
}

/// The message for a type a line saying the values gives without the
/// define named beside it (`TypeUnsaid::define`).
fn unnamed_define(
    called: &str,
    item: &str,
    typed: &Node,
    label: &str,
    known: &Known,
) -> String {
    let [f, domain, _] = typed.children() else {
        return format!(
            "{called} cites {item}, which asks for {}, and names a line saying the values without {label}",
            known.print(typed)
        );
    };
    format!(
        "{called} cites {item}, which asks for {}; a line saying the values gives it only with {label}, which makes {} a function on {}, cited too",
        known.print(typed),
        known.print(f),
        known.print(domain)
    )
}

/// A function a define gives of one argument, read: `t(j) = j + 1, for j ∈
/// ℕ` is t with letter j, domain ℕ and rule j + 1.
pub(super) struct DefinedRule {
    pub(super) name: String,
    pub(super) letter: String,
    pub(super) domain: Node,
    pub(super) rule: Node,
}

impl DefinedRule {
    /// The define's function of one argument, read with its argument's
    /// sort; None for a define of anything else. A part that does not read
    /// is a defect.
    pub(super) fn of(d: &DefineLine, known: &Known) -> Checked<Option<DefinedRule>> {
        let Built(DefineParts::One(one)) = define_parts(&d.text) else {
            return Ok(None);
        };
        let [param] = one.params.as_slice() else {
            return Ok(None);
        };
        let local =
            sorts::define_sorts(&one, &known.sorts, known.env.g, &d.path, d.line)?;
        let rule = d.rule(&one.body).formula()?.read(known.env.g, &local)?;
        let domain = known.parse(&d.domain(param).formula()?)?;
        Ok(Some(DefinedRule {
            name: one.name.clone(),
            letter: param.name.clone(),
            domain,
            rule,
        }))
    }

    /// Whether the type `f : D → E` asked of this function is said once
    /// (`SYNTAX.md`, "A define with a parameter also states what its
    /// function is on"): its domain holds D, and its rule at a point of D
    /// by what the page says once, with `letters` the step's, puts its
    /// values in E.
    pub(super) fn typed_once(
        &self,
        domain: &Node,
        codomain: &Node,
        letters: &Introduced,
        known: &Known,
    ) -> bool {
        let Some(into) = (codomain.notation() == NUMBER_SYSTEMS)
            .then(|| System::of_sign(&codomain.text()))
            .flatten()
        else {
            return false;
        };
        let inside = match domain.notation() {
            INTEGER_RANGE => range_system(domain),
            NUMBER_SYSTEMS => System::of_sign(&domain.text()),
            _ => None,
        };
        let holds = known.alike(&self.domain, domain)
            || (self.domain.notation() == NUMBER_SYSTEMS
                && System::of_sign(&self.domain.text())
                    .zip(inside)
                    .is_some_and(|(own, asked)| asked.within(own)));
        let Some(inside) = inside.filter(|_| holds) else {
            return false;
        };
        let mut letters = letters.clone();
        letters.insert(self.letter.clone(), inside);
        // The rule's value at its own parameter: a line speaks of the
        // proof's letters, not of it, so the one rule reads no line
        // (`membership::shown`).
        let given = membership::Facts {
            facts: &[],
            letters,
            ranged: IndexMap::new(),
            typed: &[],
            in_sums: &[],
            shapes: known.shapes(),
            targets: known.targets,
            ctx: known.ctx,
        };
        membership::holds(&self.rule, into, &given)
    }
}

/// The functions the theorem and its file define, read once for every step
/// (`check_defined_types`).
pub(super) struct PageDefines {
    defined: IndexMap<String, Option<DefinedRule>>,
    labels: IndexMap<String, DefineOwn>,
}

impl PageDefines {
    pub(super) fn of(
        thm: &Theorem,
        known: &Known,
        scopes: &[FileScope],
    ) -> PageDefines {
        let defines = proof::in_scope(thm, scopes);
        let functions = defined_functions(&defines);
        let mut labels: IndexMap<String, DefineOwn> = functions
            .iter()
            // A define whose domain does not read is said where it is
            // written (`check_formulas`).
            .filter_map(|d| {
                let [domain] = d.takes() else {
                    return None;
                };
                let own = DefineOwn {
                    label: d.label.clone()?,
                    domain: known.read_as_written(&domain.formula().ok()?)?,
                };
                Some((d.name.clone(), own))
            })
            .collect();
        let mut defined: IndexMap<String, Option<DefinedRule>> =
            functions.into_iter().map(|d| (d.name, None)).collect();
        // Each rule read in this theorem's file: an imported define is read
        // in the file that writes it, and its rule is not this file's to
        // read.
        for d in defines.iter().filter(|d| !d.imported) {
            // A define that does not read is said where it is written, by
            // `check_formulas` of a theorem's and `check_file_defines` of a
            // file's.
            if let Ok(Some(rule)) = DefinedRule::of(d.define, known) {
                defined.insert(rule.name.clone(), Some(rule));
            }
        }
        // A define naming a map, `let g = (t ∈ [a, b] ↦ f(t))`, gives a
        // function on the map's domain as one with an argument does
        // (`SYNTAX.md`, a line saying the values gives the type only beside
        // the define).
        for (name, own) in map_defines(&defines, known) {
            defined.entry(name.clone()).or_insert(None);
            labels.entry(name).or_insert(own);
        }
        PageDefines { defined, labels }
    }

    /// The name of each function the defines give, a map's among them.
    pub(super) fn names(&self) -> BTreeSet<String> {
        self.defined.keys().cloned().collect()
    }

    pub(super) fn at<'a>(&'a self, letters: &'a Introduced) -> DefinedAt<'a> {
        DefinedAt {
            defined: &self.defined,
            labels: &self.labels,
            letters,
        }
    }

    /// `defined_types_unsaid` of the item `step` cites, over what the step
    /// names; none where it cites no item.
    pub(super) fn step_types_unsaid(
        &self,
        step: &Step,
        library: &Library,
        known: &Known,
    ) -> Vec<TypeUnsaid> {
        let Some(item) = step.just.cited_item() else {
            return Vec::new();
        };
        let letters = super::super::library::introduced(known, step);
        let parts = known.parts(step, library);
        let name = step.just.item(&item);
        // An obtain claims the witness, which is no conclusion of the item,
        // so what its letters stand for is read off what it obtains through.
        let mut stands = stood_for(&parts, &name, library);
        if let Some(Built(taken)) =
            searched(step, search_of(step), known, library).as_deref()
        {
            for (letter, value) in &taken.binding {
                stands.entry(*letter).or_insert_with(|| value.clone());
            }
        }
        defined_types_unsaid(
            &parts,
            &CitedItem {
                name: &name,
                stands: &stands,
                named: &step.just.refs,
                step,
            },
            &self.at(&letters),
            library,
            known,
        )
    }
}

/// Each define in `defines` naming a map of one argument, `let g = (t ∈ [a,
/// b] ↦ f(t))`, by its name, with its label and the map's domain, as the
/// define reads where a line cites it (`Known::citing`).
fn map_defines(defines: &[proof::InScope], known: &Known) -> Vec<(String, DefineOwn)> {
    let mut out = Vec::new();
    for s in defines {
        // Only a define naming one term with no argument may name a map;
        // the others are not read here.
        let names_a_term = s.parts.one().is_some_and(|d| d.params.is_empty());
        let (Some(label), true) = (&s.label, names_a_term) else {
            continue;
        };
        let cited = known.citing(slice::from_ref(label));
        let Some(matching::Defined::Term(map)) = cited.get(s.name.as_str()) else {
            continue;
        };
        let (MAP, [_, domain, _]) = (map.notation(), map.children()) else {
            continue;
        };
        let own = DefineOwn {
            label: label.clone(),
            domain: domain.clone(),
        };
        out.push((s.name.clone(), own));
    }
    out
}

/// A define as a line cites it, and the one domain it gives its function.
pub(super) struct DefineOwn {
    pub(super) label: String,
    pub(super) domain: Node,
}

/// The functions the theorem and its file define, each with its rule where
/// it is of one argument, and the letters the page says once at a step.
pub(super) struct DefinedAt<'a> {
    pub(super) defined: &'a IndexMap<String, Option<DefinedRule>>,
    /// Each defined function of one argument whose define a line can cite,
    /// with that define's label and domain.
    pub(super) labels: &'a IndexMap<String, DefineOwn>,
    pub(super) letters: &'a Introduced,
}

/// What says the argument of the application `asked`, in a step whose claim
/// is `claim` and whose facts are `facts`, is in the define's domain: a
/// fact the step has, where a line writes it, or the line introducing the
/// argument where that stands first (`stands_first`); the claim's member, of a
/// claim said of every member; the line introducing the argument; or the
/// index of a sum or a sequence's limit in the claim whose range lies
/// inside the domain. None where none of these says it.
fn domain_said(
    thm: &Theorem,
    step: &Step,
    claim: &Node,
    facts: &[Node],
    asked: ArgAsked<'_>,
    known: &Known,
    library: &Library,
) -> Option<DomainSaid> {
    let ArgAsked { arg, fact } = asked;
    let [_, domain] = fact.children() else {
        return None;
    };
    let unfolds = known.unfolds_step(step);
    let cited = facts.iter().find_map(|f| {
        let meeting = known.alike_through(fact, f, Some(&unfolds))?;
        Some((f, meeting))
    });
    cited
        .and_then(|(f, meeting)| {
            let line = super::super::formulas::fact_placed(step, f, known)?;
            Some((f, line, meeting))
        })
        .map(|(f, line, meeting)| {
            match introduced_placed(thm, step, fact, known)
                .filter(|i| stands_first(fact, i, &line, step, known))
            {
                Some(introduced) => DomainSaid::Introduced(introduced),
                None => {
                    // What the line drops to meet the membership is handed
                    // back for the walk to ask (`Known::used_bare`).
                    let used =
                        super::super::formulas::met_by(f, &meeting.second, known.ctx);
                    known.used_bare(step, &used);
                    DomainSaid::Line {
                        at: line,
                        meeting: Some(meeting),
                    }
                }
            }
        })
        .or_else(|| {
            // The binder that gives the argument, the claim's own or one
            // inside it.
            claim
                .walk()
                .into_iter()
                .find(|n| member_in_domain(n, arg, domain, known))
                .and_then(|n| binder_set(&n, arg))
                .map(|set| DomainSaid::Member { set })
        })
        .or_else(|| {
            introduced_placed(thm, step, fact, known).map(DomainSaid::Introduced)
        })
        .or_else(|| taken_from_placed(thm, step, facts, fact, known, library))
        .or_else(|| index_said(claim, arg, domain, known, library))
        .or_else(|| requires_placed(step, fact, known, library))
}

/// A line the step cites, or the `let` introducing the argument, that says
/// the argument is in `fact`'s set with points taken out, `x ∈ V ∖ {v(0)}`
/// for `x ∈ V`, as the check takes a member from S ∖ C (`member_taken_from`),
/// placed as `domain_said` places a line. None where none says it.
fn taken_from_placed(
    thm: &Theorem,
    step: &Step,
    facts: &[Node],
    fact: &Node,
    known: &Known,
    library: &Library,
) -> Option<DomainSaid> {
    let taken_from = |f: &Node| {
        member_taken_from(f, library).is_some_and(|whole| known.alike(&whole, fact))
    };
    if let Some(at) = facts
        .iter()
        .filter(|f| taken_from(f))
        .find_map(|f| super::super::formulas::fact_placed(step, f, known))
    {
        return Some(DomainSaid::TakenFrom(at));
    }
    let (MEMBERSHIP, [member, _]) = (fact.notation(), fact.children()) else {
        return None;
    };
    // The `let` introducing the argument, which says its set as it stands.
    let scope = known.scope(step);
    thm.hypotheses
        .iter()
        .filter(|h| h.kind == Intro::Let)
        .filter_map(|h| h.label.as_ref())
        .filter_map(|label| scope.get(label).map(|stated| (label, stated)))
        .find_map(|(label, stated)| {
            // Placed by where in the line it is said (`placed`), as every
            // line a step cites is.
            let says = known.says(stated);
            let own = known.sentence_count(stated);
            says.iter()
                .find(|said| {
                    taken_from(&said.written)
                        && said
                            .written
                            .children()
                            .first()
                            .is_some_and(|m| known.alike(m, member))
                })
                .and_then(|said| super::placed(label, said, &says, own))
        })
        .map(DomainSaid::TakenFrom)
}

/// Where the step's own requires lines say `fact`, as a citation's supplier
/// is placed (`Suppliers::in_requires`).
fn requires_placed(
    step: &Step,
    fact: &Node,
    known: &Known,
    library: &Library,
) -> Option<DomainSaid> {
    let suppliers = Suppliers::new(step, &step.just.refs, None, None, known, library);
    match suppliers.in_requires(fact)? {
        SuppliedBy::Line(at) => Some(DomainSaid::Line { at, meeting: None }),
        _ => None,
    }
}

/// Of an argument that is the index of a sum or the letter of a map in
/// `formula` whose range lies inside `domain`, which it is.
fn index_said(
    formula: &Node,
    arg: &Node,
    domain: &Node,
    known: &Known,
    library: &Library,
) -> Option<DomainSaid> {
    let formulas = slice::from_ref(formula);
    let within = index_range_within(formulas, arg, domain, known, &library.ctx);
    if within != Some(true) {
        return None;
    }
    match map_set(formulas, arg) {
        Some(set) => Some(DomainSaid::Member { set }),
        None => sum_range(formulas, arg, known, &library.ctx)
            .map(|range| DomainSaid::SumRange { range }),
    }
}

/// For each reason, by the line it is on, each application of a function a
/// define in scope gives, in its claim and the lines it cites, with what
/// says the argument is in the define's domain
/// (`CheckedTheorem::domains_read`): as `domain_said` finds it, or, where
/// the domain is a number system, the one membership rule putting the
/// argument there (`DomainSaid::Shown`). A step, each requires line read as
/// the step it would be, each calculation or substitute row's reason and
/// each let's reason are reasons. An application none of these places is
/// left out.
pub fn domains_read(
    thm: &Theorem,
    library: &Library,
    known: &Known,
    scopes: &[FileScope],
    reads: &RecordedReads,
    bound: &BoundReads,
) -> IndexMap<usize, Vec<AppliedDomain>> {
    let RecordedReads {
        read_outs,
        defines_read,
    } = reads;
    let functions = defined_functions(&proof::in_scope(thm, scopes));
    let mut out = IndexMap::new();
    for StepReason { step, reason } in &theorem_reasons(thm, known) {
        // Every function a define in scope gives, wherever the reason
        // applies it: the argument is in the domain whatever reads the
        // application. A recursion's functions are functions on their
        // domain, F(1) asking 1 as F(k + 1) asks k + 1.
        let used: Vec<Defined> = functions
            .iter()
            .map(|f| Defined {
                recursive: false,
                ..f.clone()
            })
            .collect();
        let Some(placing) = DomainPlacing::new(thm, step, reason, known, library)
        else {
            continue;
        };
        let mut found = Vec::new();
        // Every application in the claim, not only those a step citing
        // the define evaluates: one under a binder the build reads at the
        // binder's letter, f(t) in `∫(0 to 1) f(t) dt = …   D1`, which
        // the binder's set places; and those in the lines it cites.
        let mut asking = applied(&used, &placing.claim, false, known);
        // A define the reason reads with written out (`defines_read`) is
        // read at its argument, and its value there applies what its rule
        // applies: g(x) of F(x) = f(x) + g(x) in `F(x) ∈ ℝ   membership,
        // from D2, D3`.
        if let Some(names) = defines_read.get(&reason.just.line) {
            let defined = known.citing_step(reason);
            let read: matching::Definitions = defined
                .iter()
                .filter(|(name, _)| names.contains(name))
                .map(|(name, d)| (name.clone(), d.clone()))
                .collect();
            asking.extend(applied_in_values(&placing.claim, &used, &read, known));
        }
        asking.extend(applied_in_cited(reason, &used, known, &library.ctx));
        // A calculation's terms, where a link citing a define reads it
        // at an argument the step's claim does not name: S(n) of
        // `Σ(k = 1 to n) k = S(n)   D1`.
        if reason.just.line == step.just.line && reason.reason_of.is_none() {
            asking.extend(chain_applications(thm, reason, &used, known));
        }
        // What the reason's citation adds by reading defines out to meet
        // what it cites, on either side (`read_outs`): an application the
        // claim or a cited line writes is theirs.
        asking.extend(
            read_outs
                .get(&reason.just.line)
                .into_iter()
                .flatten()
                .cloned(),
        );
        for asked in asking {
            // An argument the reason places by a binder of its claim is
            // placed by each binder that gives it, j of Σ(j = 1 to k + 1)
            // and of Σ(j = 1 to k), since the build reads it under
            // either; any other by its one place.
            let placed: Vec<DomainSaid> = match placing.place(&asked) {
                Some(DomainSaid::Member { .. } | DomainSaid::SumRange { .. }) => {
                    binder_placements(&placing.claim, &asked, known, library)
                }
                other => other.into_iter().collect(),
            };
            for said in placed {
                found.push(AppliedDomain {
                    applies: Applies::Define(asked.label.clone()),
                    binders: binder_letters(&placing.claim, &asked.arg, known),
                    arg: asked.arg.clone(),
                    said,
                });
            }
        }
        // Each map the reason applies, in its claim and the lines it
        // cites, a define naming a map read as that map, its argument
        // placed as a define's is: what `map_domains_unsaid` asks, by
        // the facts it accepts.
        let maps = maps_asked(reason, known, library);
        for fact in &maps.asked {
            let [arg, _] = fact.children() else {
                continue;
            };
            let asked = ArgAsked { arg, fact };
            if let Some(said) = placing.place_argument(asked) {
                found.push(AppliedDomain {
                    applies: Applies::Map,
                    binders: binder_letters(&placing.claim, arg, known),
                    arg: arg.clone(),
                    said,
                });
            }
        }
        // What the reason's meetings read of a map (`bound_read_outs`):
        // its value placed by the binder of the tree it stands in, by the
        // one membership rule with that tree's binders' memberships, or
        // as any argument the reason places.
        for read in bound.maps.get(&reason.just.line).into_iter().flatten() {
            let asked = ArgAsked {
                arg: &read.arg,
                fact: &read.fact,
            };
            let said = binder_placed(asked, &read.tree, known, library)
                .or_else(|| placing.shown_in_tree(asked, &read.tree))
                .or_else(|| placing.place_argument(asked))
                .or_else(|| placing.between_ends(asked, &read.binders))
                .or_else(|| placing.valued_in_tree(asked, &read.tree));
            if let Some(said) = said {
                found.push(AppliedDomain {
                    applies: Applies::Map,
                    binders: read.binders.clone(),
                    arg: read.arg.clone(),
                    said,
                });
            }
        }
        // What an obtain reads out of the "there is" it obtains from,
        // at a letter the "there is" binds: D(x, n) under `there is x ∈
        // ℝ with for all n ∈ ℕ, …`, each placed by the binder there or
        // the one membership rule with the binders' memberships.
        if reason.just.line == step.just.line && reason.reason_of.is_none() {
            let read = super::substitutes::obtained_reading(step, thm, library, known);
            if let Some(tree) = read.and_then(|r| r.existence) {
                found.extend(existence_domains(&tree, &used, &placing, known, library));
                found.extend(obtained_domains(step, &tree, &used, &placing, known));
            }
        }
        // A rule the citation gives, read as a map at its letter, which
        // the item's binder runs over the rule's domain.
        for read in bound.rules.get(&reason.just.line).into_iter().flatten() {
            let letter = Node::name(
                read.domain.sort().held().unwrap_or_else(Sort::none),
                &read.letter,
            );
            found.push(AppliedDomain {
                applies: Applies::Map,
                binders: vec![BinderLetter {
                    letter: read.letter.clone(),
                    set: read.domain.clone(),
                }],
                arg: letter,
                said: DomainSaid::Member {
                    set: read.domain.clone(),
                },
            });
        }
        // An application in a line the reason cites at a letter the line
        // binds, S(n) of `lim(n → ∞) S(n)/n = K`, in the domain by the
        // binder's range.
        for (asked, part) in
            applied_at_bound_in_cited(reason, &used, known, &library.ctx)
        {
            let Some(domain) = asked.says.children().get(1) else {
                continue;
            };
            if let Some(said) = index_said(&part, &asked.arg, domain, known, library) {
                found.push(AppliedDomain {
                    applies: Applies::Define(asked.label.clone()),
                    binders: binder_letters(&part, &asked.arg, known),
                    arg: asked.arg.clone(),
                    said,
                });
            }
        }
        // What the reason's meetings read of a define at a letter their
        // tree binds (`bound_read_outs`): by the binder there, or by the
        // one membership rule with the tree's binders' memberships.
        for read in bound.defines.get(&reason.just.line).into_iter().flatten() {
            let asked = read.asked.asked();
            let said = binder_placed(asked, &read.tree, known, library)
                .or_else(|| placing.shown_in_tree(asked, &read.tree));
            let Some(said) = said else {
                continue;
            };
            found.push(AppliedDomain {
                applies: Applies::Define(read.asked.label.clone()),
                binders: binder_letters(&read.tree, &read.asked.arg, known),
                arg: read.asked.arg.clone(),
                said,
            });
        }
        if !found.is_empty() {
            out.insert(reason.just.line, found);
        }
    }
    // Each hypothesis's applications, where the build reads it by the names
    // its statement writes out, by the hypothesis's line.
    for (line, found) in hypothesis_domains(thm, &functions, known, library) {
        out.entry(line).or_default().extend(found);
    }
    out
}

/// Where each substitution of a function applies it, as `functions_put`
/// reads it.
#[derive(Default)]
pub struct FunctionsPut {
    /// Each application whose argument something places in the function's
    /// own domain, by the line of the substitution
    /// (`CheckedTheorem::functions_put`).
    pub placed: IndexMap<usize, Vec<AppliedDomain>>,
    /// Each application of a map a substitution puts in and the claim writes
    /// as the map's rule there, x + 1 of f(x) with f = (the map sending t ∈
    /// D to t + 1), its argument placed in the map's own set, by the line of
    /// the substitution: the step reads that map as one it cites
    /// (`CheckedTheorem::domains_read`).
    pub maps: IndexMap<usize, Vec<AppliedDomain>>,
    /// Each application whose argument nothing places in the domain of
    /// either function.
    unsaid: Vec<PutUnsaid>,
}

/// A substitution of a function applied where nothing says it has a value.
struct PutUnsaid {
    line: usize,
    /// The step or row, as a report names it.
    called: String,
    function: Node,
    arg: Node,
    /// The membership nothing says, `0 ∈ ℝ ∖ {0}`.
    fact: Node,
}

/// For each substitution that puts another function for f, by the line it
/// is on, each application of f in what it is put into, with what says the
/// argument is in f's domain, D of `let f : D → ℝ`, or `the domain of f`
/// where no line types f, as none does f′, or X where f is one of the
/// permutations of X (`permuted_domain`): the binder that gives it there
/// (`binder_placed`), or what places any argument at the reason
/// (`DomainPlacing::place_argument`).
///
/// Equal functions have one domain, so an argument placed in one the page
/// gives for either function (`domains_given`) is in f's too. An entry
/// speaks of f's own domain, so such an application has none.
pub fn functions_put(
    thm: &Theorem,
    library: &Library,
    known: &Known,
    substituted: [&IndexMap<usize, Substituted>; 2],
) -> FunctionsPut {
    let mut out = FunctionsPut::default();
    for StepReason { step, reason } in &theorem_reasons(thm, known) {
        let line = reason.just.line;
        // A substitute row is recorded as the change it makes to the row above,
        // and its reason as what proves that change, f = g by `substitute f =
        // g`: the first writes the application.
        let recorded: Vec<&Substituted> = substituted
            .iter()
            .filter_map(|by_line| by_line.get(&line))
            .collect();
        if recorded.is_empty() {
            continue;
        }
        // A row holds the requires lines of its step (`Step::requires_under`).
        let mut reason = reason.clone();
        if reason.line != step.line {
            reason.requires = step.requires_under(reason.line).cloned().collect();
        }
        let reason = &reason;
        for s in recorded {
            let [left, right] = s.equation.children() else {
                continue;
            };
            let (function, other) = match s.put.turned {
                false => (left, right),
                true => (right, left),
            };
            let applied_at = s.start.walk().into_iter().filter_map(|node| {
                match (node.notation(), node.children()) {
                    (APPLICATION, [f, arg]) if f.spelt_alike(function) => {
                        Some(arg.clone())
                    }
                    _ => None,
                }
            });
            let mut args: Vec<Node> = Vec::new();
            for arg in applied_at {
                if !args.iter().any(|a| a.spelt_alike(&arg)) {
                    args.push(arg);
                }
            }
            if args.is_empty() {
                continue;
            }
            let Some(placing) = DomainPlacing::new(thm, step, reason, known, library)
            else {
                continue;
            };
            let typed = typed_in_scope(known, step);
            // A function no line types, f′ or f⁽ᵏ⁾, is asked of its own domain.
            let own = |f: &Node| page::made(known.env.g, DOMAIN_OF, vec![f.clone()]);
            let in_reach = types_in_reach(step, reason, known);
            // A permutation of X is a function on X, though no line types it.
            let permuted = |f: &Node| {
                let held = HeldAt {
                    facts: &placing.cited,
                    step,
                    known,
                };
                permuted_domain(f, &in_reach, held, |arg, from| {
                    let fact =
                        page::made(known.env.g, IN, vec![arg.clone(), from.clone()]);
                    placing
                        .place_argument(ArgAsked { arg, fact: &fact })
                        .is_some()
                })
            };
            let domain = domain_typed(function, &typed)
                .or_else(|| permuted(function))
                .unwrap_or_else(|| own(function));
            let mut found: Vec<AppliedDomain> = Vec::new();
            for arg in &args {
                let place = |within: Node| {
                    let fact = page::made(known.env.g, IN, vec![arg.clone(), within]);
                    let asked = ArgAsked { arg, fact: &fact };
                    binder_placed(asked, &s.start, known, library)
                        .or_else(|| placing.place_argument(asked))
                };
                let read_at = match (other.notation(), other.children()) {
                    (MAP, [_, set, _]) if s.meeting.applies_map() => place(set.clone()),
                    _ => None,
                };
                if let Some(said) = read_at {
                    out.maps.entry(line).or_default().push(AppliedDomain {
                        applies: Applies::Map,
                        binders: binder_letters(&s.start, arg, known),
                        arg: arg.clone(),
                        said,
                    });
                }
                // A letter the statement runs over `the domain of f` is asked of
                // that set, which is D said another way; any other argument of D.
                let own_domain = s
                    .start
                    .walk()
                    .into_iter()
                    .filter_map(|n| binder_set(&n, arg))
                    .find(|set| {
                        set.notation() == DOMAIN
                            && set.children().iter().all(|of| of.spelt_alike(function))
                    });
                let within = own_domain.unwrap_or_else(|| domain.clone());
                if let Some(said) = place(within) {
                    found.push(AppliedDomain {
                        applies: Applies::Typed,
                        binders: binder_letters(&s.start, arg, known),
                        arg: arg.clone(),
                        said,
                    });
                    continue;
                }
                let given = [function, other]
                    .into_iter()
                    .flat_map(|f| {
                        domains_given(f, &in_reach).into_iter().chain(permuted(f))
                    })
                    .chain([own(function), own(other)]);
                let mut elsewhere = given.map(place);
                if !elsewhere.any(|said| said.is_some()) {
                    out.unsaid.push(PutUnsaid {
                        line,
                        called: reason.called(),
                        function: function.clone(),
                        arg: arg.clone(),
                        fact: page::made(
                            known.env.g,
                            IN,
                            vec![arg.clone(), domain.clone()],
                        ),
                    });
                }
            }
            if !found.is_empty() {
                out.placed.entry(line).or_default().extend(found);
            }
        }
    }
    out
}

/// D of the line among `typed` saying `f : D → Y`, one-to-one or onto or
/// neither.
fn domain_typed(f: &Node, typed: &[Node]) -> Option<Node> {
    typed
        .iter()
        .find_map(|t| match (t.notation(), t.children()) {
            (typing, [g, domain, _])
                if TYPING.contains(&typing) && g.spelt_alike(f) =>
            {
                Some(domain.clone())
            }
            _ => None,
        })
}

/// Each domain the page gives f where a reason stands: the set a map is
/// over, ℝ of `the function R on ℝ with …`, and D of `f : D → Y` among the
/// types the reason has in reach (`types_in_reach`).
fn domains_given(f: &Node, typed: &[Node]) -> Vec<Node> {
    let map = match (f.notation(), f.children()) {
        (MAP, [_, set, _]) => Some(set.clone()),
        _ => None,
    };
    map.into_iter().chain(domain_typed(f, typed)).collect()
}

/// A step putting one function for another applies the first only where the
/// page says it has a value: `substitute` with f = (the map sending x ∈ ℝ ∖
/// {0} to x + 1) puts nothing for f(0) (`functions_put`).
pub fn check_functions_put(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    let steps = substitutions(thm, library, known);
    let rows = row_substitutions(thm, library, known);
    for u in functions_put(thm, library, known, [&steps, &rows]).unsaid {
        report.say(
            &thm.path,
            u.line,
            format!(
                "{} puts another function for {} at {}, so it needs {}, and nothing it cites or requires says it",
                u.called,
                known.print(&u.function),
                known.print(&u.arg),
                known.print(&u.fact)
            ),
        );
    }
}

/// The entries for what an obtain reads out of the "there is" `tree` it
/// obtains from: each define or map applied at a value holding a letter
/// the tree binds, placed by the binder that gives it (`binder_placed`), or
/// by the one membership rule with the tree's binders' memberships
/// (`DomainPlacing::shown_in_tree`), a map applied read as the tree
/// applies it.
fn existence_domains(
    tree: &Node,
    functions: &[Defined],
    placing: &DomainPlacing<'_>,
    known: &Known,
    library: &Library,
) -> Vec<AppliedDomain> {
    let mut out = Vec::new();
    let mut place = |tree: &Node, applies: Applies, arg: &Node, fact: &Node| {
        let mut bound = BTreeSet::new();
        letters_bound(tree, known.ctx, &mut bound);
        if arg.names().is_disjoint(&bound) {
            return;
        }
        let asked = ArgAsked { arg, fact };
        let said = binder_placed(asked, tree, known, library)
            .or_else(|| placing.shown_in_tree(asked, tree));
        if let Some(said) = said {
            out.push(AppliedDomain {
                applies,
                binders: binder_letters(tree, arg, known),
                arg: arg.clone(),
                said,
            });
        }
    };
    for asked in applied(functions, tree, false, known) {
        place(
            tree,
            Applies::Define(asked.label.clone()),
            &asked.arg,
            &asked.says,
        );
    }
    for node in tree.walk() {
        for matching::MapArgument { value: arg, domain } in
            matching::map_arguments(&node)
        {
            let fact = page::made(known.env.g, IN, vec![arg.clone(), domain]);
            place(tree, Applies::Map, &arg, &fact);
        }
    }
    out
}

/// The entries for the obtain step's claim's applications at a letter it
/// obtains: the letter is in the set the "there is" `tree` runs it over,
/// the obtained letters taken in the order the "there is" binds them, x
/// of `x ∈ ℝ. For all n ∈ ℕ, D(x, n) = …` from `there is x ∈ ℝ with …`.
fn obtained_domains(
    step: &Step,
    tree: &Node,
    functions: &[Defined],
    placing: &DomainPlacing<'_>,
    known: &Known,
) -> Vec<AppliedDomain> {
    let bound: Vec<Node> = tree
        .walk()
        .into_iter()
        .filter(|n| n.notation() == THERE_IS)
        .filter_map(|n| n.children().get(1).cloned())
        .collect();
    let sets: IndexMap<&str, &Node> = step
        .just
        .obtained
        .iter()
        .map(String::as_str)
        .zip(&bound)
        .collect();
    applied(functions, &placing.claim, false, known)
        .into_iter()
        .filter_map(|asked| {
            let set = sets
                .get(asked.arg.text().as_str())
                .filter(|_| asked.arg.is_name())?;
            Some(AppliedDomain {
                applies: Applies::Define(asked.label.clone()),
                binders: binder_letters(&placing.claim, &asked.arg, known),
                arg: asked.arg.clone(),
                said: DomainSaid::Member {
                    set: (*set).clone(),
                },
            })
        })
        .collect()
}

/// The applications each hypothesis writes of a define, by its line, as
/// the build reads the hypothesis with the name before any step
/// (`Elaborator::hypotheses_named`): each argument placed by what holds
/// there, a binder of the hypothesis, the `let` introducing it, or the one
/// membership rule from what the page says once. An argument only a step's
/// lines place is asked of the step that names the hypothesis
/// (`check_stated_domains`), and is left out here.
fn hypothesis_domains(
    thm: &Theorem,
    functions: &[Defined],
    known: &Known,
    library: &Library,
) -> Vec<(usize, Vec<AppliedDomain>)> {
    let Some(first) = thm.steps.first() else {
        return Vec::new();
    };
    let functions: Vec<Defined> =
        functions.iter().filter(|f| !f.recursive).cloned().collect();
    let given = DomainGiven {
        letters: super::super::library::introduced(known, first),
        typed: typed_in_scope(known, first),
    };
    let mut out = Vec::new();
    for h in &thm.hypotheses {
        let mut found = Vec::new();
        for stated in h
            .body(&thm.path)
            .sentences()
            .iter()
            .filter_map(|s| known.read_as_written(s))
        {
            for asked in applied(&functions, &stated, false, known) {
                let ask = asked.asked();
                let said = binder_placed(ask, &stated, known, library)
                    .or_else(|| {
                        introduced_placed(thm, first, ask.fact, known)
                            .map(DomainSaid::Introduced)
                    })
                    .or_else(|| {
                        let members = binder_members(&stated, ask.arg, known);
                        let hand = |used: &[UsedBare]| {
                            known.used_bare_in_statement(h.line, used)
                        };
                        shown_in_domain(ask, &members, &given, &hand, known)
                    });
                if let Some(said) = said {
                    found.push(AppliedDomain {
                        applies: Applies::Define(asked.label.clone()),
                        binders: binder_letters(&stated, &asked.arg, known),
                        arg: asked.arg.clone(),
                        said,
                    });
                }
            }
        }
        if !found.is_empty() {
            out.push((h.line, found));
        }
    }
    out
}

/// What `domains_read` takes of the record already made: the applications
/// each citation reads out (`read_outs`), and the defines each reason is
/// read with written out (`CheckedTheorem::defines_read`), each by the
/// reason's line.
pub(in crate::checker) struct RecordedReads<'r> {
    pub(in crate::checker) read_outs: &'r IndexMap<usize, Vec<Applied>>,
    pub(in crate::checker) defines_read: &'r IndexMap<usize, Vec<String>>,
}

/// Each application of `used` that reading out the defines of `read`
/// where `claim` applies them adds, at the arguments there
/// (`matching::Rule::applied_at`), and that reading those out adds in turn.
/// One the arguments carry in is the claim's.
fn applied_in_values(
    claim: &Node,
    used: &[Defined],
    read: &matching::Definitions,
    known: &Known,
) -> Vec<Applied> {
    let mut out = Vec::new();
    // A define is written in terms of those above it, so the readings end;
    // the depth bounds a file that names something after itself.
    let mut open: Vec<(Node, u8)> = claim
        .walk()
        .into_iter()
        .filter(matching::applies)
        .map(|part| (part.clone(), 0))
        .collect();
    while let Some((part, depth)) = open.pop() {
        let Some((head, values)) = part.children().split_first() else {
            continue;
        };
        let rule = match read.get(head.text().as_str()) {
            Some(matching::Defined::Rule(rule)) if head.is_name() => rule,
            _ => continue,
        };
        let Some(added) = rule.applied_at(values) else {
            continue;
        };
        for a in added {
            out.extend(applied(used, &a, true, known));
            if depth < 8 {
                open.push((a, depth + 1));
            }
        }
    }
    out
}

/// A reason and the step it belongs to (`theorem_reasons`).
pub(super) struct StepReason {
    pub(super) step: Step,
    pub(super) reason: Step,
}

/// Every reason of `thm`, each with its step: each step itself, its
/// requires lines and its calculation or substitute rows read as steps,
/// and each let's reason, read as a requires line of the step below it
/// (`lines_read_as_steps`), whose own claim is that step's.
pub(super) fn theorem_reasons(thm: &Theorem, known: &Known) -> Vec<StepReason> {
    let unders = lines_read_as_steps(thm, known);
    let steps = thm.steps.iter().map(|s| (s, Reasons::StepAndRequires));
    let lets = unders.iter().map(|u| (u, Reasons::Requires));
    let mut out = Vec::new();
    for (step, asking) in steps.chain(lets) {
        if asking == Reasons::StepAndRequires {
            out.push(StepReason {
                step: step.clone(),
                reason: step.clone(),
            });
        }
        for req in step.requires.iter().chain(&proof::chain_reasons(
            &step.just,
            &thm.path,
            known.rows_met(),
        )) {
            if let Ok(by) = &req.by {
                out.push(StepReason {
                    step: step.clone(),
                    reason: proof::reason_as_step(step, req, by),
                });
            }
        }
    }
    out
}

/// For each reason, by its line, the function types it has in reach
/// (`types_in_reach`), as the page writes them
/// (`CheckedTheorem::function_types`).
pub fn function_types(thm: &Theorem, known: &Known) -> IndexMap<usize, Vec<Node>> {
    theorem_reasons(thm, known)
        .into_iter()
        .map(|StepReason { step, reason }| {
            (reason.just.line, types_in_reach(&step, &reason, known))
        })
        .filter(|(_, typed)| !typed.is_empty())
        .collect()
}

/// The function types a reason of `step` has in reach: those the `let` and
/// `obtain` lines in scope give (`typed_in_scope`), those the lines it
/// names write (`cited_line_facts`), and, of a chain's line or a requires
/// line, those the step's requires lines it rests on say
/// (`Step::requires_under`): a chain's line rests on all of them
/// (`RestsOn::requires`).
fn types_in_reach(step: &Step, reason: &Step, known: &Known) -> Vec<Node> {
    let mut typed = typed_in_scope(known, step);
    typed.extend(
        super::cited_line_facts(reason, known)
            .into_iter()
            .filter(types_a_function),
    );
    if reason.line != step.line {
        typed.extend(
            step.requires_under(reason.line)
                .flat_map(|r| r.fact.sentences())
                .filter_map(|s| known.read_as_written(&s))
                .filter(types_a_function),
        );
    }
    typed
}

/// Each letter of `arg` a binder in `formula` gives, with the set it runs
/// over: a "for all"'s domain, a sum's range. A letter two binders give is
/// taken at the outermost, as a reading meets it first.
pub(super) fn binder_letters(
    formula: &Node,
    arg: &Node,
    known: &Known,
) -> Vec<BinderLetter> {
    let names = arg.names();
    let mut out: Vec<BinderLetter> = Vec::new();
    for node in formula.walk() {
        let Some(binder) = letter_run(&node, known) else {
            continue;
        };
        let spoken = names.iter().any(|n| *n == binder.letter);
        if spoken && !out.iter().any(|b| b.letter == binder.letter) {
            out.push(binder);
        }
    }
    out
}

/// The letter a "for all" or a sum over a range binds at `node`, with the
/// set it runs over; None for any other node.
fn letter_run(node: &Node, known: &Known) -> Option<BinderLetter> {
    let set = match (node.notation(), node.children()) {
        (FOR_ALL, [letter, set, _]) if letter.is_name() => set.clone(),
        (_, [k, _, _, _])
            if known.ctx.sums.contains(&node.notation()) && k.is_name() =>
        {
            sum_range(slice::from_ref(node), k, known, known.ctx)?
        }
        _ => return None,
    };
    Some(BinderLetter {
        letter: node.children().first()?.text().to_string(),
        set,
    })
}

/// The letter a sum of matrices or a product over a range binds at `node`,
/// with the range: k in {0, …, n} of `Σ(k = 0 to n) tᵏ·F(k)`; None for any
/// other node, a sum of numbers among them (`letter_run`).
fn unsummed_run(node: &Node, known: &Known) -> Option<BinderLetter> {
    match (node.notation(), node.children()) {
        (MATRIX_SIGMA | PRODUCT, [k, from, to, _]) if k.is_name() => {
            Some(BinderLetter {
                letter: k.text().to_string(),
                set: range_between(from, to, known)?,
            })
        }
        _ => None,
    }
}

/// What places a define's argument in its domain at one reason of a step:
/// its claim, what it reads, the letters and function types in scope, and
/// what the lines it cites say.
struct DomainPlacing<'a> {
    thm: &'a Theorem,
    reason: &'a Step,
    claim: Node,
    parts: Arc<Parts>,
    given: DomainGiven,
    cited: Vec<Node>,
    /// The membership of the member the step's claim gives, where it is
    /// said of every member.
    member: Option<Node>,
    known: &'a Known<'a>,
    library: &'a Library<'a>,
}

impl<'a> DomainPlacing<'a> {
    /// The placing at `reason`, `step` itself or one of its requires lines
    /// or rows read as a step; None where its claim does not read, which
    /// `check_formulas` reports.
    fn new(
        thm: &'a Theorem,
        step: &Step,
        reason: &'a Step,
        known: &'a Known<'a>,
        library: &'a Library<'a>,
    ) -> Option<DomainPlacing<'a>> {
        let claim = known.whole_as_written(&reason.claim)?;
        let parts = known.parts(reason, library);
        let mut letters = super::super::library::introduced(known, step);
        // A claim said of every member of a number system introduces its
        // letter there, k of "for all k ∈ ℕ₀, F(k + 2) = …".
        if let Some((letter, system)) = citing::claimed_member(&claim, known.env.g)
            .and_then(|at| citing::introduction(&at.member, &letters))
        {
            letters.insert(letter, system);
        }
        let given = DomainGiven {
            letters,
            typed: typed_in_scope(known, step),
        };
        // What the lines the reason cites say, which the membership rule
        // reads beside the letters; a letter's own introduction is among the
        // letters, said once, and no line of the reason's.
        // The lines the reason names, its requires lines among them, as the
        // record holds a cited type's terms (`cited_line_facts`).
        let cited = super::cited_line_facts(reason, known);
        // The member the step's own claim gives, which a requires line or
        // row of a step said of every member is read at: x of `for all x ∈
        // L, f(x) ∈ ℝ` for its requires line `f(x) ∈ ℤ`.
        let member = known
            .whole_as_written(&step.claim)
            .and_then(|c| citing::claimed_member(&c, known.env.g))
            .map(|at| at.member.clone());
        Some(DomainPlacing {
            thm,
            reason,
            claim,
            parts,
            given,
            cited,
            member,
            known,
            library,
        })
    }

    /// What says `asked`'s argument is in its domain: what places any
    /// argument (`place_argument`), or the one membership rule with the
    /// define written out (`shown_read_out`). None where none of these says
    /// it.
    fn place(&self, asked: &Applied) -> Option<DomainSaid> {
        self.place_argument(asked.asked())
            .or_else(|| shown_read_out(self.reason, asked, self.known, self.library))
    }

    /// The one membership rule putting an argument in its domain, with the
    /// memberships the binders of `tree` give its letters
    /// (`binder_members`), as the build holds them reading the tree: s at
    /// e(n) under the item's `for all n ∈ ℕ`. None where it does not.
    fn shown_in_tree(&self, asked: ArgAsked<'_>, tree: &Node) -> Option<DomainSaid> {
        let mut facts = self.cited.clone();
        facts.extend(binder_members(tree, asked.arg, self.known));
        let hand = |used: &[UsedBare]| self.known.used_bare(self.reason, used);
        shown_in_domain(asked, &facts, &self.given, &hand, self.known)
    }

    /// Where the domain is a range of integers, what puts the argument, an
    /// integer, between its ends (`DomainSaid::Between`): the bounds implied
    /// by the memberships of the letters of the argument and of the ends, a
    /// binder's of `binders` or a `let`'s. An item asks this of a map given it
    /// for a function on a range, and its own type for the function says it,
    /// so the page writes nothing. None where the bounds do not give it.
    fn between_ends(
        &self,
        asked: ArgAsked<'_>,
        binders: &[BinderLetter],
    ) -> Option<DomainSaid> {
        let known = self.known;
        let domain = asked.fact.children().get(1)?;
        let (INTEGER_RANGE, [first, last]) = (domain.notation(), domain.children())
        else {
            return None;
        };
        let mut members: Vec<Node> = binders
            .iter()
            .map(|b| {
                let letter = Node::name(Sort::of("number"), &b.letter);
                page::made(known.env.g, IN, vec![letter, b.set.clone()])
            })
            .collect();
        let mut facts = members.clone();
        facts.extend(self.cited.iter().cloned());
        // Only what a line says is handed back for the walk to ask: a
        // binder's membership, k ∈ {0 + 1, …, b + 1}, is no line's.
        let hand = |used: &[UsedBare]| {
            let lines: Vec<UsedBare> = used
                .iter()
                .filter(|u| self.cited.iter().any(|c| c.spelt_alike(&u.fact)))
                .cloned()
                .collect();
            known.used_bare(self.reason, &lines);
        };
        let integers = citing::system_member(asked.arg, System::Z, self.library)?;
        let whole = ArgAsked {
            arg: asked.arg,
            fact: &integers,
        };
        shown_in_domain(whole, &facts, &self.given, &hand, known)?;
        let mut letters = asked.fact.names();
        for member in &members {
            letters.extend(member.names());
        }
        for letter in letters {
            let Some(system) = self.given.letters.get(letter.as_str()) else {
                continue;
            };
            if binders.iter().any(|b| b.letter == letter) {
                continue;
            }
            let letter = Node::name(Sort::of("number"), letter.as_str());
            members.push(citing::system_member(&letter, *system, self.library)?);
        }
        let bounds: Vec<MemberBound> = members
            .iter()
            .flat_map(|member| {
                citing::implied_facts(member, known.env, &known.sorts)
                    .into_iter()
                    .filter(|f| f.notation() == ORDER)
                    .map(|bound| MemberBound {
                        member: member.clone(),
                        bound,
                    })
            })
            .collect();
        let labels = FloatLabels::new(IndexMap::new());
        let implied: Vec<Term> = bounds
            .iter()
            .map(|b| term_of_node(&b.bound, known.targets))
            .collect();
        let follows = |low: &Node, high: &Node| {
            let claim =
                page::made(known.env.g, AT_MOST, vec![low.clone(), high.clone()]);
            let claim = term_of_node(&claim, known.targets);
            let found = inequalities::combined(&claim, &[], &[], &implied, &labels)?;
            let [part] = found.parts.as_slice() else {
                return None;
            };
            part.combination.as_ref()?.named(&|source| match source {
                Source::Implied(i) => bounds.get(*i).cloned(),
                Source::Cited(_) => None,
            })
        };
        Some(DomainSaid::Between {
            low: follows(first, asked.arg)?,
            high: follows(asked.arg, last)?,
        })
    }

    /// Where the argument is a function's value and the step supplies the
    /// function's type into the domain, r(y) for r : Y → Z in Z, that type
    /// and what places y in Y, a binder of `tree` or what places any
    /// argument (`DomainSaid::Valued`). None where the step has no such type
    /// or nothing places y.
    fn valued_in_tree(&self, asked: ArgAsked<'_>, tree: &Node) -> Option<DomainSaid> {
        let (known, library) = (self.known, self.library);
        let domain = asked.fact.children().get(1)?;
        let (APPLICATION, [function, at]) =
            (asked.arg.notation(), asked.arg.children())
        else {
            return None;
        };
        let typed = self.given.typed.iter().chain(&self.parts.facts).find(|t| {
            matches!((t.notation(), t.children()), (FUNCTION_TYPE, [f, _, into])
                    if known.alike(f, function) && known.alike(into, domain))
        })?;
        let from = typed.children().get(1)?;
        let suppliers = Suppliers::new(
            self.reason,
            &self.reason.just.refs,
            None,
            None,
            known,
            library,
        );
        let by = match suppliers.by(typed) {
            SuppliedBy::Unstated => return None,
            by => by,
        };
        let fact = page::made(known.env.g, IN, vec![at.clone(), from.clone()]);
        let inner = ArgAsked {
            arg: at,
            fact: &fact,
        };
        let said = binder_placed(inner, tree, known, library)
            .or_else(|| self.shown_in_tree(inner, tree))
            .or_else(|| self.place_argument(inner))?;
        Some(DomainSaid::Valued {
            typed: typed.clone(),
            by,
            at: Box::new(AppliedDomain {
                applies: Applies::Map,
                binders: binder_letters(tree, at, known),
                arg: at.clone(),
                said,
            }),
        })
    }

    /// What says an argument is in a domain, a define's or a map's: a fact
    /// the reason has (`domain_said`), the one membership rule
    /// (`shown_in_domain`), what supplies a cited item's hypothesis
    /// (`supplied_in_domain`), or the member the step's claim gives. None
    /// where none of these says it.
    fn place_argument(&self, asked: ArgAsked<'_>) -> Option<DomainSaid> {
        let (known, library) = (self.known, self.library);
        domain_said(
            self.thm,
            self.reason,
            &self.claim,
            &self.parts.facts,
            asked,
            known,
            library,
        )
        .or_else(|| {
            // The membership of each letter of the argument a binder of the
            // claim gives, as the build holds it under the binder: d(n) for
            // s on ℤ, under `for all n ∈ ℕ`, by d's type and n ∈ ℕ.
            let mut facts = self.cited.clone();
            facts.extend(binder_members(&self.claim, asked.arg, known));
            let hand = |used: &[UsedBare]| known.used_bare(self.reason, used);
            shown_in_domain(asked, &facts, &self.given, &hand, known)
        })
        .or_else(|| supplied_in_domain(self.reason, asked, known, library))
        .or_else(|| {
            let members = binder_members(&self.claim, asked.arg, known);
            Suppliers::new(
                self.reason,
                &self.reason.just.refs,
                None,
                None,
                known,
                library,
            )
            .at_bound_letter(asked.fact, &members)
            .map(DomainSaid::Supplied)
        })
        .or_else(|| {
            let member = self.member.as_ref()?;
            known.alike(member, asked.fact).then(|| {
                DomainSaid::Supplied(SuppliedBy::Bound {
                    letter: asked.arg.text().to_string(),
                })
            })
        })
    }
}

/// An argument asked in a domain and the membership that says it is there,
/// k + 1 and `k + 1 ∈ ℕ₀` (`DomainPlacing::place_argument`).
#[derive(Clone, Copy)]
struct ArgAsked<'a> {
    arg: &'a Node,
    fact: &'a Node,
}

/// Where the domain of the application `asked` is a number system, the one
/// membership rule putting the argument there once the define it applies
/// is written out of it (`DomainSaid::ShownReadOut`), from what the step
/// cites read the same way: s(s(t)) asks s(t) ∈ ℤ, read as (t + 1) mod 10,
/// which a cited line saying t ∈ ℤ gives. Only the define applied is
/// written out, so the cited lines keep the terms the page writes. None
/// where nothing is written out, or the rule does not put it there.
fn shown_read_out(
    step: &Step,
    asked: &Applied,
    known: &Known,
    library: &Library,
) -> Option<DomainSaid> {
    let defined = known.citing_item(slice::from_ref(&asked.label), None);
    let written = known.valued(&asked.says, &defined);
    let (MEMBERSHIP, [read, set]) = (written.notation(), written.children()) else {
        return None;
    };
    if read.by_shape() == asked.arg.by_shape() || set.notation() != NUMBER_SYSTEMS {
        return None;
    }
    let system = System::of_sign(&set.text())?;
    let facts: Vec<Node> = known
        .parts(step, library)
        .facts
        .iter()
        .map(|f| known.valued(f, &defined))
        .collect();
    let mut typed = typed_in_scope(known, step);
    typed.extend(facts.iter().filter(|f| types_a_function(f)).cloned());
    let given = membership::Facts {
        facts: &facts,
        letters: super::super::library::introduced(known, step),
        ranged: IndexMap::new(),
        typed: &typed,
        in_sums: &typed,
        shapes: known.shapes(),
        targets: &library.targets,
        ctx: known.ctx,
    };
    let found = given.bared().shown(read, system)?;
    known.used_bare(step, &found.used);
    let shown = found.shown;
    let mut lines = Vec::new();
    lines_named(&shown, &mut lines);
    let suppliers = Suppliers::new(step, &step.just.refs, None, None, known, library);
    let stated = lines
        .into_iter()
        .map(|fact| StatedSupply {
            by: suppliers.by(&fact),
            fact,
        })
        .collect();
    Some(DomainSaid::ShownReadOut {
        system,
        shown,
        read: read.clone(),
        stated,
    })
}

/// Each line the derivation `shown` names, in order: a membership it
/// states, an equation it puts a term beside, a function's type, a line
/// saying a sum's term at every point.
fn lines_named(shown: &Shown, out: &mut Vec<Node>) {
    match shown {
        Shown::Stated { line } => out.push(line.clone()),
        Shown::Walked { taken, .. } => {
            for part in taken {
                lines_named(&part.shown, out);
            }
        }
        Shown::Whole { parts, .. } => {
            for part in parts {
                lines_named(&part.shown, out);
            }
        }
        Shown::Summed {
            pointwise, body, ..
        } => {
            out.extend(pointwise.iter().cloned());
            if let Some(body) = body {
                lines_named(&body.shown, out);
            }
        }
        Shown::Powered { base, exponent } => {
            lines_named(&base.shown, out);
            lines_named(&exponent.shown, out);
        }
        Shown::Valued { typed, .. } => out.push(typed.clone()),
        // An entry's, a determinant's or a trace's system is said once by
        // the `let` lines of its matrices.
        Shown::Entry { .. } | Shown::Determinant { .. } | Shown::Trace { .. } => {}
        Shown::Cased { value, otherwise } => {
            lines_named(&value.shown, out);
            lines_named(&otherwise.shown, out);
        }
        Shown::Beside {
            equation,
            other_shown,
            ..
        } => {
            out.push(equation.clone());
            lines_named(other_shown, out);
        }
    }
}

/// Which of a step's reasons `read_out_unplaced` asks of.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reasons {
    /// The step's own and its requires lines'.
    StepAndRequires,
    /// Its requires lines' alone: of a let's reason read under the step
    /// below it (`lines_read_as_steps`), whose own citation is that step's.
    Requires,
}

/// `read_out_unplaced_at`, of the reasons `reasons` names.
fn read_out_unplaced(
    thm: &Theorem,
    step: &Step,
    asking: Reasons,
    functions: &[Defined],
    known: &Known,
    library: &Library,
) -> Vec<(usize, Applied)> {
    let defined = functions;
    let functions = unrecursive(functions);
    let mut reasons: Vec<(Step, Option<Cited>)> = Vec::new();
    if asking == Reasons::StepAndRequires {
        reasons.push((step.clone(), cited(step, library, known)));
    }
    for req in step.requires.iter().chain(&proof::chain_reasons(
        &step.just,
        &thm.path,
        known.rows_met(),
    )) {
        if let Ok(by) = &req.by {
            let read = cited_requires(step, req, library, known);
            reasons.push((proof::reason_as_step(step, req, by), read));
        }
    }
    let mut out = Vec::new();
    for (reason, read) in &reasons {
        let Some(read) = read else {
            continue;
        };
        let asked = cited_readings(read, &functions, known);
        if asked.is_empty() {
            continue;
        }
        // What the reason's cited theorem's own statement applies, which
        // `check_cited_domains` asks of it: each mistake reported once.
        let scopes = known.env.scopes;
        let stated =
            cited_statement_applications(thm, reason, defined, scopes, known, library);
        let Some(placing) = DomainPlacing::new(thm, step, reason, known, library)
        else {
            continue;
        };
        for one in asked {
            let owned = stated.iter().any(|s| {
                s.label == one.label && s.arg.by_shape() == one.arg.by_shape()
            });
            // Each application once on its line, however many of the
            // citation's meetings read it out: e := t(k) read out in both
            // hypotheses e is in.
            let again = out.iter().any(|(line, o): &(usize, Applied)| {
                *line == reason.just.line
                    && o.label == one.label
                    && o.arg.by_shape() == one.arg.by_shape()
            });
            if !owned && !again && placing.place(&one).is_none() {
                out.push((reason.just.line, one));
            }
        }
    }
    out
}

/// A define's argument a step reads out with nothing placing it in the
/// domain (`read_out_unplaced_at`) is a defect of the step: the define's
/// rule says nothing outside its domain, so the step owes a line it cites, a
/// `let`, or a membership the page says once.
pub fn check_read_out_domains(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
    scopes: &[FileScope],
) {
    let functions = defined_functions(&proof::in_scope(thm, scopes));
    if functions.is_empty() {
        return;
    }
    // Each step, and each let's reason as a requires line of the step below
    // it (`lines_read_as_steps`).
    for step in &thm.steps {
        let asking = Reasons::StepAndRequires;
        for (line, asked) in
            read_out_unplaced(thm, step, asking, &functions, known, library)
        {
            say_read_out(report, thm, line, "the step", &asked, known);
        }
    }
    for under in lines_read_as_steps(thm, known) {
        let asking = Reasons::Requires;
        for (line, asked) in
            read_out_unplaced(thm, &under, asking, &functions, known, library)
        {
            let called = match under.requires.iter().find(|r| r.line == line) {
                Some(req) => requires_called(&under, req),
                None => under.called(),
            };
            say_read_out(report, thm, line, &called, &asked, known);
        }
    }
}

/// The problem `check_read_out_domains` reports of `asked`, on `line`, of
/// what `called` names.
fn say_read_out(
    report: &mut Report,
    thm: &Theorem,
    line: usize,
    called: &str,
    asked: &Applied,
    known: &Known,
) {
    report.say(
        &thm.path,
        line,
        format!(
            "{called} reads {} out at {} to meet what it cites, so it needs {}, and nothing it cites, a let or a membership said once says it",
            asked.label,
            known.print(&asked.arg),
            known.print(&asked.says)
        ),
    );
}

/// For each line whose reason cites an item, a step's or a requires
/// line's, the applications of defines its citation reads out to meet what
/// it cites (`read_out_applications`): in each conclusion it met the claim
/// with (`Cited::meetings`), each hypothesis a line supplied
/// (`Supplied::meeting`) and each part a reading through ↔ or "if" asks
/// first (`First::meeting`).
pub fn read_outs(
    thm: &Theorem,
    known: &Known,
    scopes: &[FileScope],
    cited: &[Option<Cited>],
    cited_requires: &IndexMap<usize, Cited>,
) -> IndexMap<usize, Vec<Applied>> {
    let functions = unrecursive(&defined_functions(&proof::in_scope(thm, scopes)));
    let on_steps = thm
        .steps
        .iter()
        .zip(cited)
        .filter_map(|(step, c)| Some((step.just.line, c.as_ref()?)));
    let on_requires = cited_requires.iter().map(|(&line, c)| (line, c));
    let mut out: IndexMap<usize, Vec<Applied>> = IndexMap::new();
    for (line, cited) in on_steps.chain(on_requires) {
        let asked = cited_read_outs(cited, &functions, known);
        if !asked.is_empty() {
            out.entry(line).or_default().extend(asked);
        }
    }
    // The proof's end, read out to meet the conclusion as its statement
    // means it (`proof_end_read`): the step's claim is the first tree.
    for step in &thm.steps {
        let asked: Vec<Applied> =
            super::super::formulas::proof_end_read(thm, step, known)
                .into_iter()
                .flatten()
                .flat_map(|e| {
                    read_out_applications(
                        &e.meeting,
                        &e.trees,
                        matching::Tree::First,
                        &functions,
                        known,
                    )
                })
                .collect();
        if !asked.is_empty() {
            out.entry(step.just.line).or_default().extend(asked);
        }
    }
    out
}

/// The applications of `functions` one citation reads out to meet what it
/// cites (`read_out_applications`), in each of its meetings: its
/// conclusions', its supplied hypotheses' and its readings' first parts'.
fn cited_read_outs(
    cited: &Cited,
    functions: &[Defined],
    known: &Known,
) -> Vec<Applied> {
    cited_reads(cited, functions, known)
        .into_iter()
        .filter(|read| !read.bound)
        .map(|read| read.asked)
        .collect()
}

/// `cited_read_outs`, each with its tree, and those at a letter the tree
/// binds too.
fn cited_reads(cited: &Cited, functions: &[Defined], known: &Known) -> Vec<ReadIn> {
    cited_meetings(cited)
        .flat_map(|(m, t)| {
            unfolded_applications(m, t, matching::Tree::Second, functions, known)
        })
        .collect()
}

/// Each meeting of a citation with the trees it met: its conclusions', its
/// supplied hypotheses' and its readings' first parts'.
fn cited_meetings(
    cited: &Cited,
) -> impl Iterator<Item = (&matching::Meeting, &MetTrees)> {
    let concluded = cited.meetings.iter().zip(&cited.met_trees);
    let supplied = cited.supplied.iter().map(|s| (&s.meeting, &s.met_trees));
    let firsts = cited
        .firsts
        .iter()
        .flatten()
        .map(|f| (&f.meeting, &f.met_trees));
    concluded
        .chain(supplied)
        .chain(firsts)
        .filter_map(|(m, t)| m.as_ref().zip(t.as_ref()))
}

/// Each application of `functions` a citation's meetings read out, at no
/// letter its tree binds: wherever it stands, the page's line among them,
/// since reading it out uses its define's rule, which holds only in the
/// domain (`check_read_out_domains`).
fn cited_readings(cited: &Cited, functions: &[Defined], known: &Known) -> Vec<Applied> {
    let mut out = Vec::new();
    for (meeting, trees) in cited_meetings(cited) {
        let (mut item, mut claim) = (trees.item.clone(), trees.claim.clone());
        for ReadOutAt {
            tree: which,
            at,
            unfold,
        } in meeting.read_outs()
        {
            let tree = match which {
                matching::Tree::First => &mut item,
                matching::Tree::Second => &mut claim,
            };
            if let Some(node) = matching::node_at(tree, at) {
                let named: Vec<Defined> = functions
                    .iter()
                    .filter(|f| f.name == unfold.name)
                    .cloned()
                    .collect();
                let mut bound = BTreeSet::new();
                letters_bound(tree, known.ctx, &mut bound);
                out.extend(
                    applied(&named, &map_read(node, known), true, known)
                        .into_iter()
                        .filter(|asked| asked.arg.names().is_disjoint(&bound)),
                );
            }
            *tree = matching::put_at_places(tree, &[at.to_vec()], &unfold.read);
        }
    }
    out
}

/// For each reason, by the line it is on, each application of a define a
/// meeting of it reads out at a letter the meeting's tree binds, with that
/// tree: in a citation's meetings (`cited_reads`), an instantiation's
/// instance against its claim (`Instantiated::meeting`), and the proof's
/// end (`proof_end_read`). Such an argument is said of every value the
/// binder gives it and asks nothing of the page (`SYNTAX.md`); the record
/// places it by the binder, for a backend reading the define there
/// (`domains_read`).
pub fn bound_read_outs(
    thm: &Theorem,
    known: &Known,
    scopes: &[FileScope],
    cited: &[Option<Cited>],
    cited_requires: &IndexMap<usize, Cited>,
    instantiated: &IndexMap<usize, Instantiated>,
) -> BoundReads {
    let functions = unrecursive(&defined_functions(&proof::in_scope(thm, scopes)));
    let mut out: IndexMap<usize, Vec<ReadIn>> = IndexMap::new();
    let mut maps: IndexMap<usize, Vec<MapReadIn>> = IndexMap::new();
    let on_steps = thm
        .steps
        .iter()
        .zip(cited)
        .filter_map(|(step, c)| Some((step.just.line, c.as_ref()?)));
    let on_requires = cited_requires.iter().map(|(&line, c)| (line, c));
    let mut rules: IndexMap<usize, Vec<RuleRead>> = IndexMap::new();
    for (line, cited) in on_steps.chain(on_requires) {
        out.entry(line)
            .or_default()
            .extend(cited_reads(cited, &functions, known));
        maps.entry(line)
            .or_default()
            .extend(cited_trees(cited).flat_map(|trees| map_reads(trees, known)));
        // A rule the citation gives a function letter, which the build
        // writes as a map over the type's domain and reads at the letter
        // the item's binder runs over that domain.
        rules.entry(line).or_default().extend(
            cited
                .supplied
                .iter()
                .filter_map(|s| rule_read(&s.want, cited, known)),
        );
    }
    for (&line, inst) in instantiated {
        out.entry(line).or_default().extend(unfolded_applications(
            &inst.meeting,
            &inst.met_trees,
            matching::Tree::Second,
            &functions,
            known,
        ));
        maps.entry(line)
            .or_default()
            .extend(map_reads(&inst.met_trees, known));
    }
    for step in &thm.steps {
        let ends = super::super::formulas::proof_end_read(thm, step, known);
        for e in ends.into_iter().flatten() {
            out.entry(step.just.line)
                .or_default()
                .extend(unfolded_applications(
                    &e.meeting,
                    &e.trees,
                    matching::Tree::First,
                    &functions,
                    known,
                ));
            maps.entry(step.just.line)
                .or_default()
                .extend(map_reads(&e.trees, known));
        }
    }
    for reads in out.values_mut() {
        reads.retain(|read| read.bound);
    }
    out.retain(|_, reads| !reads.is_empty());
    maps.retain(|_, reads| !reads.is_empty());
    rules.retain(|_, reads| !reads.is_empty());
    BoundReads {
        defines: out,
        maps,
        rules,
    }
}

/// What the meetings of each reason read at a letter their trees bind
/// (`bound_read_outs`), by the reason's line: a define read out, a map
/// read at its value, and a rule a citation gives read at its letter.
pub struct BoundReads {
    pub defines: IndexMap<usize, Vec<ReadIn>>,
    pub maps: IndexMap<usize, Vec<MapReadIn>>,
    pub rules: IndexMap<usize, Vec<RuleRead>>,
}

/// A rule a citation gives a function letter, `x ↦ x·c` for t, read at its
/// letter, which runs over the domain of the type the item asks
/// (`rule_read`).
pub struct RuleRead {
    pub letter: String,
    pub domain: Node,
}

/// The rule the citation's values give the function an item's type `want`
/// is of, `t : X → ℤ` at t := x ↦ x·c, with the type's domain at the
/// values; None where `want` is no function type or its function no rule.
fn rule_read(want: &Node, cited: &Cited, known: &Known) -> Option<RuleRead> {
    let (FUNCTION_TYPE, [f, domain, _]) = (want.notation(), want.children()) else {
        return None;
    };
    let rule = cited.binding.get(&Symbol::of(&f.text()))?;
    if rule.notation() != PROPERTY_OF {
        return None;
    }
    Some(RuleRead {
        letter: rule.text().to_string(),
        domain: substitute_apart(domain, &cited.binding, known.ctx),
    })
}

/// A map a meeting's tree applies, with the membership it asks and the tree
/// (`map_reads`): the map sending t ∈ [a, b] to f′(t), read at x under
/// `for all x ∈ [a, b]`.
pub struct MapReadIn {
    pub arg: Node,
    pub fact: Node,
    pub tree: Node,
    /// Each letter of the argument a binder around the application gives,
    /// the innermost's where several give one letter: k of Σ(k = 0 + 1 to
    /// b + 1) for the t(k − 1) inside it, whatever sum beside it also runs k.
    pub binders: Vec<BinderLetter>,
}

/// The two trees of each meeting a citation records: its conclusions', its
/// supplied hypotheses' and its first parts'.
fn cited_trees(cited: &Cited) -> impl Iterator<Item = &MetTrees> {
    let concluded = cited.met_trees.iter().flatten();
    let supplied = cited.supplied.iter().filter_map(|s| s.met_trees.as_ref());
    let firsts = cited
        .firsts
        .iter()
        .flatten()
        .filter_map(|f| f.met_trees.as_ref());
    concluded.chain(supplied).chain(firsts)
}

/// Each map the item's tree applies at the citation's values (`MapReadIn`),
/// as a meeting reads the map's rule at its value. The claim's own maps are
/// the claim's to place (`maps_asked`).
fn map_reads(trees: &MetTrees, known: &Known) -> Vec<MapReadIn> {
    let mut out = Vec::new();
    maps_read_under(&trees.item, trees, &mut Vec::new(), known, &mut out);
    out
}

/// `map_reads` of `node`, a part of the item's tree, under the binders
/// `around` it, the outermost first.
fn maps_read_under(
    node: &Node,
    trees: &MetTrees,
    around: &mut Vec<BinderLetter>,
    known: &Known,
    out: &mut Vec<MapReadIn>,
) {
    for matching::MapArgument { value: arg, domain } in matching::map_arguments(node) {
        let fact = page::made(known.env.g, IN, vec![arg.clone(), domain]);
        let binders = arg
            .names()
            .iter()
            .filter_map(|n| around.iter().rev().find(|b| b.letter == *n).cloned())
            .collect();
        out.push(MapReadIn {
            arg,
            fact,
            tree: trees.item.clone(),
            binders,
        });
    }
    let bound = letter_run(node, known).or_else(|| {
        let letter = node.children().first().filter(|l| l.is_name())?;
        Some(BinderLetter {
            letter: letter.text().to_string(),
            set: binder_set(node, letter)?,
        })
    });
    let depth = around.len();
    around.extend(bound);
    for child in node.children() {
        maps_read_under(child, trees, around, known, out);
    }
    around.truncate(depth);
}

/// What places `asked`'s argument, a letter `tree` binds, in its domain:
/// the range of the sum or the sequence's limit in `tree` it is the index
/// of (`index_said`), or the set a "for all" in `tree` runs it over that
/// lies inside the domain (`DomainSaid::Member`). None where neither does.
fn binder_placed(
    asked: ArgAsked<'_>,
    tree: &Node,
    known: &Known,
    library: &Library,
) -> Option<DomainSaid> {
    let domain = asked.fact.children().get(1)?;
    if let Some(said) = index_said(tree, asked.arg, domain, known, library) {
        return Some(said);
    }
    tree.walk()
        .into_iter()
        .find(|n| member_in_domain(n, asked.arg, domain, known))
        .and_then(|n| binder_set(&n, asked.arg))
        .map(|set| DomainSaid::Member { set })
}

/// `functions`, each taken as a function on its domain: a recursion's F(1)
/// asks 1 as F(k + 1) asks k + 1.
fn unrecursive(functions: &[Defined]) -> Vec<Defined> {
    functions
        .iter()
        .map(|f| Defined {
            recursive: false,
            ..f.clone()
        })
        .collect()
}

/// The applications `meeting` reads out that the page's tree `page` does
/// not write (`unfolded_applications`), with what each asks of its domain:
/// those at no letter their tree binds.
fn read_out_applications(
    meeting: &matching::Meeting,
    trees: &MetTrees,
    page: matching::Tree,
    functions: &[Defined],
    known: &Known,
) -> Vec<Applied> {
    unfolded_applications(meeting, trees, page, functions, known)
        .into_iter()
        .filter(|read| !read.bound)
        .map(|read| read.asked)
        .collect()
}

/// An application a meeting's reading out adds, with the tree it stands in.
#[derive(Clone)]
pub struct ReadIn {
    pub asked: Applied,
    /// The tree, as the unfolding that added it left it.
    pub tree: Node,
    /// The argument holds a letter the tree binds.
    pub bound: bool,
}

/// `read_out_applications`, each with its tree, and those at a letter the
/// tree binds too. `page` is the tree that is the page's own line, whose
/// applications the line's reading gives (`domains_read`): there, what
/// each unfolding adds (`Unfold::added`), the applications its define's own
/// rule makes. In the other tree, the item at the step's values, also each
/// application read out where the tree as met wrote it.
fn unfolded_applications(
    meeting: &matching::Meeting,
    trees: &MetTrees,
    page: matching::Tree,
    functions: &[Defined],
    known: &Known,
) -> Vec<ReadIn> {
    let (mut item, mut claim) = (trees.item.clone(), trees.claim.clone());
    // The places in the tree that is not the page's an unfolding put a
    // value at.
    let mut read_at: Vec<&[usize]> = Vec::new();
    let mut out = Vec::new();
    for ReadOutAt {
        tree: which,
        at,
        unfold,
    } in meeting.read_outs()
    {
        let own = which != page;
        let tree = match which {
            matching::Tree::First => &mut item,
            matching::Tree::Second => &mut claim,
        };
        // Each leads its own spine. One at a letter the tree binds, y of
        // ∏(y ∈ L) g(y), is said of every value the binder gives it, and
        // asks nothing of one, as in a cited line (`applied_in_cited`).
        let mut bound = BTreeSet::new();
        if own && !read_at.iter().any(|p| at.starts_with(p)) {
            if let Some(node) = matching::node_at(tree, at) {
                letters_bound(tree, known.ctx, &mut bound);
                let led = map_read(node, known);
                out.extend(read_in(functions, &led, tree, &bound, known));
            }
        }
        if own {
            read_at.push(at);
        }
        *tree = matching::put_at_places(tree, &[at.to_vec()], &unfold.read);
        bound.clear();
        letters_bound(tree, known.ctx, &mut bound);
        for added in &unfold.added {
            out.extend(read_in(functions, added, tree, &bound, known));
        }
    }
    out
}

/// What a meeting read a define out of at `node`: a map applied, (z ↦ z) at
/// r(y), reads as its rule there, r(y), whose define is the one read out;
/// anything else stands as it is.
fn map_read(node: &Node, known: &Known) -> Node {
    match node.children().first() {
        Some(f) if f.notation() == MAP => matching::standard(node, known.ctx),
        _ => node.clone(),
    }
}

/// The application `node` of one of `functions`, standing in `tree`, whose
/// binders give the letters `bound`.
fn read_in(
    functions: &[Defined],
    node: &Node,
    tree: &Node,
    bound: &BTreeSet<String>,
    known: &Known,
) -> Vec<ReadIn> {
    applied(functions, node, true, known)
        .into_iter()
        .map(|asked| ReadIn {
            bound: !asked.arg.names().is_disjoint(bound),
            asked,
            tree: tree.clone(),
        })
        .collect()
}

/// Of each step citing a define by recursion, the value it takes and the
/// index the step rule is taken at, as `check_define_citation` reads them
/// (`formulas::recursions_taken`), with what says the index is in the
/// domain: the fact the check found, placed as `domain_said` places one,
/// or the one membership rule putting it there from the lines the step
/// cites (`CheckedTheorem::recursion_steps`).
pub fn recursion_steps(
    thm: &Theorem,
    library: &Library,
    known: &Known,
    recursions: &IndexMap<usize, super::super::formulas::RecursionTaken>,
) -> IndexMap<usize, RecursionStep> {
    let mut out = IndexMap::new();
    for (&line, taken) in recursions {
        let Some(step) = thm.steps.iter().find(|s| s.just.line == line) else {
            continue;
        };
        let Some(label) = step.just.defined.clone() else {
            continue;
        };
        let mut indices = Vec::new();
        for at in &taken.indices {
            let asked = Applied {
                label: label.clone(),
                arg: at.index.clone(),
                says: at.fact.clone(),
            };
            let Some(placed) = index_placed(thm, step, asked, known, library) else {
                break;
            };
            indices.push(placed);
        }
        // A step whose every index is not placed in its domain has no record.
        if indices.len() != taken.indices.len() {
            continue;
        }
        out.insert(
            line,
            RecursionStep {
                name: taken.name.clone(),
                args: taken.args.clone(),
                rule: taken.rule,
                indices,
                calls: taken.calls.clone(),
            },
        );
    }
    out
}

/// The index a step citing a recursion takes a rule at, `asked`, placed in
/// the index's domain: by the fact the check found, placed as
/// `domain_said` places one, or by the one membership rule putting it
/// there from the lines the step cites. None where neither places it.
fn index_placed(
    thm: &Theorem,
    step: &Step,
    asked: Applied,
    known: &Known,
    library: &Library,
) -> Option<AppliedDomain> {
    let claim = known.whole_as_written(&step.claim)?;
    let parts = known.parts(step, library);
    let given = DomainGiven {
        letters: super::super::library::introduced(known, step),
        typed: typed_in_scope(known, step),
    };
    let refs: Vec<&str> = step.just.refs.iter().map(String::as_str).collect();
    let cited = known.lines_say(step, &refs);
    let ask = asked.asked();
    let said = domain_said(thm, step, &claim, &parts.facts, ask, known, library)
        .or_else(|| {
            let hand = |used: &[UsedBare]| known.used_bare(step, used);
            shown_in_domain(ask, &cited, &given, &hand, known)
        })?;
    Some(AppliedDomain {
        applies: Applies::Define(asked.label.clone()),
        binders: binder_letters(&claim, &asked.arg, known),
        arg: asked.arg.clone(),
        said,
    })
}

/// The value a step citing a symbol given by recursion takes, as the
/// citation of the define's item read it, and which side of the claim
/// writes the symbol (`symbol_steps`).
pub struct SymbolStep {
    pub step: RecursionStep,
    pub side: DefineSide,
}

/// A step citing one rule of a symbol given by recursion, as `symbol_steps`
/// read it: the value it takes, or what is wrong where the citation's
/// index or its binding cannot be placed.
pub enum SymbolStepRead {
    Taken(SymbolStep),
    Wrong(String),
}

/// Of each step citing a symbol a define gives by recursion, `f♯⁽¹⁾ = …`
/// citing D1, the value it takes, as `recursion_steps` holds a define's
/// (`CheckedTheorem::recursion_steps`), with the side of the claim that
/// writes the symbol (`CheckedTheorem::define_sides`), by the step's line.
/// The citation of the define's item has read the claim: the rule is the
/// conclusion it took, the side the one its reading faces, the index the
/// value it gave the index's letter, and what puts that in the index's set
/// what supplied the item's `for` condition there. A step citing no
/// symbol's define, or taking more or other than one of its rules, is no
/// symbol step and has none; one taking a rule whose index or binding
/// cannot be placed is Wrong.
pub fn symbol_steps(
    thm: &Theorem,
    library: &Library,
    known: &Known,
    cited: &[Option<Cited>],
    symbols: &IndexMap<String, SymbolRecursion>,
) -> IndexMap<usize, SymbolStepRead> {
    let mut out = IndexMap::new();
    for (step, c) in thm.steps.iter().zip(cited) {
        let Some(c) = c else {
            continue;
        };
        let Some((notation, symbol)) = symbols.iter().find(|(_, s)| s.item == c.item)
        else {
            continue;
        };
        let [concluded] = c.concluded.as_slice() else {
            continue;
        };
        let read =
            symbol_step(thm, step, c, concluded, notation, symbol, known, library);
        out.insert(step.just.line, read);
    }
    out
}

/// `symbol_steps` of a step citing one rule of `symbol`, whose notation is
/// `notation`.
#[allow(clippy::too_many_arguments)]
fn symbol_step(
    thm: &Theorem,
    step: &Step,
    c: &Cited,
    concluded: &Concluded,
    notation: &str,
    symbol: &SymbolRecursion,
    known: &Known,
    library: &Library,
) -> SymbolStepRead {
    let wrong = |what: &str| {
        SymbolStepRead::Wrong(format!(
            "the step cites a rule of {} ({}), and {what}",
            symbol.name, symbol.label
        ))
    };
    let Some(rule) = symbol.recursion.rules.get(concluded.sentence) else {
        return wrong("the citation takes a sentence that is none of its rules");
    };
    let Some(claim) = known.whole_as_written(&step.claim) else {
        return wrong("its claim does not read as written");
    };
    let (side, at) = match c.facings.first() {
        Some(Some(Facing::Turned)) => (DefineSide::Right, 1),
        _ => (DefineSide::Left, 0),
    };
    let Some(written) = claim.children().get(at) else {
        return wrong("its claim has no side the rule's reading faces");
    };
    if *written.notation_name() != *notation {
        return wrong(
            "the side of its claim the rule's reading faces does not write the symbol",
        );
    }
    let Some(index) = written.children().get(1) else {
        return wrong("the symbol its claim writes has no index");
    };
    let mut indices = Vec::new();
    if let [HeadArgument::Step { letter, .. }] = rule.head.as_slice() {
        let Some(value) = c.binding.get(&Symbol::of(letter)) else {
            return wrong(&format!("the citation gives its index {letter} no value"));
        };
        // The `for` condition at the citation's index, `0 ∈ ℕ₀`.
        let membership = vec![value.clone(), symbol.index_set.clone()];
        let says = page::made(known.env.g, IN, membership);
        let asked = Applied {
            label: symbol.label.clone(),
            arg: value.clone(),
            says,
        };
        let Some(placed) = index_placed(thm, step, asked, known, library) else {
            return wrong("nothing it cites puts its index in the index's set");
        };
        indices.push(placed);
    }
    let Some(calls) = symbol.calls.get(concluded.sentence) else {
        return wrong("its rule's calls were not read");
    };
    SymbolStepRead::Taken(SymbolStep {
        step: RecursionStep {
            name: symbol.recursion.names[0].clone(),
            args: vec![index.clone()],
            rule: concluded.sentence,
            indices,
            calls: calls.clone(),
        },
        side,
    })
}

/// What the one membership rule reads a domain's membership with at a
/// step: the letters in scope and the function types in scope.
struct DomainGiven {
    letters: Introduced,
    typed: Vec<Node>,
}

/// Where the domain of the application `asked` is a number system, the one
/// membership rule putting the argument in it from `facts` and what is in
/// scope (`methods::membership::shown`); None otherwise. Each fact it
/// takes with an identity element dropped is handed to `hand`, which
/// hands it back for the reason or the statement's line asking
/// (`Known::used_bare`).
fn shown_in_domain(
    asked: ArgAsked<'_>,
    facts: &[Node],
    given: &DomainGiven,
    hand: &dyn Fn(&[UsedBare]),
    known: &Known,
) -> Option<DomainSaid> {
    let domain = asked.fact.children().get(1)?;
    if domain.notation() != NUMBER_SYSTEMS {
        return None;
    }
    let system = System::of_sign(&domain.text())?;
    // The types in scope, and those among the facts, `e : ℕ → ℤ` a requires
    // line says, as `rule_term_shown` reads them.
    let mut typed = given.typed.clone();
    typed.extend(facts.iter().filter(|f| types_a_function(f)).cloned());
    let read = membership::Facts {
        facts,
        letters: given.letters.clone(),
        ranged: IndexMap::new(),
        typed: &typed,
        in_sums: &typed,
        shapes: known.shapes(),
        targets: known.targets,
        ctx: known.ctx,
    };
    let found = read.bared().shown(asked.arg, system)?;
    hand(&found.used);
    Some(DomainSaid::Shown {
        system,
        shown: found.shown,
    })
}

/// Where the step supplies the domain's membership of the application
/// `asked` as it supplies a cited item's hypothesis (`Suppliers::by`): a
/// cited "for all" read at the step's member among them. None where nothing
/// supplies it.
fn supplied_in_domain(
    step: &Step,
    asked: ArgAsked<'_>,
    known: &Known,
    library: &Library,
) -> Option<DomainSaid> {
    let fact = asked.fact.clone();
    let suppliers = Suppliers::new(step, &step.just.refs, None, None, known, library);
    match suppliers.by(&fact) {
        SuppliedBy::Unstated => None,
        by => Some(DomainSaid::Supplied(by)),
    }
}

/// What places `asked`'s argument by each set a binder in `claim` runs it
/// over: a sum's range or a binder's set, as `binder_placed` reads one, one
/// placing for each set, however many binders run it over that set. Empty
/// where no binder gives it.
fn binder_placements(
    claim: &Node,
    asked: &Applied,
    known: &Known,
    library: &Library,
) -> Vec<DomainSaid> {
    let ask = asked.asked();
    let mut by_set: IndexMap<ByShape, DomainSaid> = IndexMap::new();
    for node in claim.walk() {
        if binder_set(&node, ask.arg).is_none() && !is_sum_over(&node, ask.arg) {
            continue;
        }
        let Some(said) = binder_placed(ask, &node, known, library) else {
            continue;
        };
        let set = match &said {
            DomainSaid::SumRange { range } => range.by_shape(),
            DomainSaid::Member { set } => set.by_shape(),
            _ => continue,
        };
        by_set.entry(set).or_insert(said);
    }
    by_set.into_values().collect()
}

/// `x ∈ S` for each letter x of `arg` a binder of `claim` runs over S
/// (`binder_set`).
fn binder_members(claim: &Node, arg: &Node, known: &Known) -> Vec<Node> {
    let mut out = Vec::new();
    for node in claim.walk() {
        let Some(letter) = node.children().first().filter(|l| l.is_name()) else {
            continue;
        };
        if !arg.names().contains(letter.text().as_str()) {
            continue;
        }
        if let Some(set) = binder_set(&node, letter) {
            out.push(page::made(known.env.g, IN, vec![letter.clone(), set]));
        }
    }
    out
}

/// Whether `node` is a sum over a range whose index is `arg`.
fn is_sum_over(node: &Node, arg: &Node) -> bool {
    matches!((node.notation(), node.children().first()), (SUM, Some(index))
        if index.is_name() && arg.is_name() && index.text() == arg.text())
}

/// The set the binder `node` runs its letter `arg` over: a "for all"'s or a
/// "there is"'s, a map's, or a sum's or product's over a set, the set it
/// writes, `∏(x ∈ L) g(x)`
/// putting x in L as `for all x ∈ L` does. None for any other node, or a letter it does not bind.
fn binder_set(node: &Node, arg: &Node) -> Option<Node> {
    if !arg.is_name() {
        return None;
    }
    let binds = |letter: &Node| letter.is_name() && letter.text() == arg.text();
    match (node.notation(), node.children()) {
        (FOR_ALL | THERE_IS | PRODUCT_OVER | SUM_OVER | MAP, [letter, set, _])
            if binds(letter) =>
        {
            Some(set.clone())
        }
        _ => None,
    }
}

/// Whether `claim` binds `arg` over a set inside `domain` (`binder_set`):
/// the set is the domain, or a range whose number system it is
/// (`range_system`).
pub(super) fn member_in_domain(
    claim: &Node,
    arg: &Node,
    domain: &Node,
    known: &Known,
) -> bool {
    let Some(set) = binder_set(claim, arg) else {
        return false;
    };
    let set = &set;
    let inside = match set.notation() {
        INTEGER_RANGE => range_system(set),
        _ => None,
    };
    known.alike(set, domain)
        || (domain.notation() == NUMBER_SYSTEMS
            && inside.is_some()
            && inside == System::of_sign(&domain.text()))
}

/// The `let` line in scope at `step` that says `fact`, placed in it, as
/// `formulas::fact_placed` places a cited line's: the line that introduces
/// a define's argument, where no line the step cites says it is in the
/// domain.
pub(super) fn introduced_placed(
    thm: &Theorem,
    step: &Step,
    fact: &Node,
    known: &Known,
) -> Option<FirstAt> {
    let scope = known.scope(step);
    let unfolds = known.unfolds_step(step);
    let lets = thm
        .hypotheses
        .iter()
        .filter(|h| h.kind == Intro::Let)
        .filter_map(|h| h.label.clone())
        .chain(
            thm.steps
                .iter()
                .flat_map(|s| &s.openers)
                .filter(|o| o.kind == Intro::Let)
                .map(|o| o.label.clone()),
        );
    lets.into_iter().find_map(|r| {
        let stated = scope.get(r.as_str())?;
        let says = known.says(stated);
        let s = says.iter().filter(|s| !range_system_implied(s)).find(|s| {
            known
                .alike_through(&s.written, fact, Some(&unfolds))
                .is_some()
        })?;
        placed(&r, s, &says, known.sentence_count(stated))
    })
}

/// Whether `said` is the system a range puts its letter in, implied by the
/// range: said once where the range's `let` introduces the letter, and read
/// as the letter's own (`SYNTAX.md`, a letter introduced in a range).
fn range_system_implied(said: &Said) -> bool {
    matches!(
        said.implied,
        Some(i) if matches!(i.rule, citing::Implication::RangeSystem { .. })
    )
}

/// A type an item asks of a defined function that the citation does not
/// give (`defined_types_unsaid`).
pub(super) struct TypeUnsaid {
    /// The type, at what the item's letters stand for.
    pub(super) typed: Node,
    /// The define's label, where a line the citation names says the values
    /// and the define is not named beside it.
    pub(super) define: Option<String>,
    /// Whether the item speaks of the function itself (`speaks_of`), so that
    /// a line saying its values on a part of its domain does not serve.
    pub(super) itself: bool,
}

/// The type a citation asks one of the page's functions to have, read
/// against the lines typing the function.
struct TypeWanted<'a> {
    /// The set the item asks the function on.
    domain: &'a Node,
    /// The set the item asks its values in.
    codomain: &'a Node,
    /// Whether the domain is the item's own letter, which the citation
    /// leaves open.
    domain_open: bool,
    /// Whether the codomain is, likewise.
    codomain_open: bool,
    /// Whether the item speaks of the function itself (`speaks_of`).
    itself: bool,
    /// The defines the citation names, read out where two sets differ.
    unfolds: &'a Unfolds,
    known: &'a Known<'a>,
}

impl TypeWanted<'_> {
    /// Whether the two sets are one, a define the citation names read out.
    fn same(&self, a: &Node, b: &Node) -> bool {
        self.known.alike_through(a, b, Some(self.unfolds)).is_some()
    }

    /// Whether a line typing the function on `own` gives it on the domain:
    /// the same set; or, where only the function's values are asked, a
    /// number system the domain lies inside.
    fn on(&self, own: &Node) -> bool {
        let inside = match self.domain.notation() {
            INTEGER_RANGE => range_system(self.domain),
            NUMBER_SYSTEMS => System::of_sign(&self.domain.text()),
            _ => None,
        };
        self.domain_open
            || self.same(own, self.domain)
            || !self.itself
                && system_named(own)
                    .zip(inside)
                    .is_some_and(|(own, asked)| asked.within(own))
    }

    /// Whether a line putting the function's values in `own` puts them in
    /// the codomain, as a `let` declaring it does (`citing::codomain_reason`),
    /// `step` the one whose `let` lines put one set inside another.
    fn valued(&self, own: &Node, step: &Step) -> bool {
        self.codomain_open || self.same(own, self.codomain) || {
            let ask = PageCodomains {
                known: self.known,
                parts: parts_in_scope(self.known, step),
            };
            codomain_reason(&ask, own, self.codomain).is_some()
        }
    }
}

/// An item a citation names, as `defined_types_unsaid` reads it.
pub(super) struct CitedItem<'a> {
    /// Its full name.
    pub(super) name: &'a str,
    /// What each of its letters stands for in the citation.
    pub(super) stands: &'a Binding,
    /// The lines the citation names.
    pub(super) named: &'a [String],
    /// The step the citation is of, or under.
    pub(super) step: &'a Step,
}

/// Each type the item named asks of a function `at` defines
/// (`check_defined_types`), at what its letters stand for, that no fact of
/// `parts` says and that is not said once of its rule. A line saying the
/// values on the define's own domain gives the type only with the define
/// named beside it in `item.named`: the values say what f gives on D, and the
/// define that f is a function on D, with nothing outside it. Of an item
/// speaking of the function itself (`speaks_of`), values on a part of its
/// domain give no type.
pub(super) fn defined_types_unsaid(
    parts: &Parts,
    item: &CitedItem,
    at: &DefinedAt,
    library: &Library,
    known: &Known,
) -> Vec<TypeUnsaid> {
    let typed = library.function_types(item.name);
    if typed.is_empty() {
        return Vec::new();
    }
    let stands = item.stands;
    let unfolds = known.unfolds_citing(item.named);
    let mut out = Vec::new();
    for t in &typed {
        let letter = t.children()[0].text();
        let Some(v) = stands.get(&letter) else {
            continue;
        };
        if !v.is_name() {
            continue;
        }
        let Some(rule) = at.defined.get(v.text().as_str()) else {
            continue;
        };
        let typed = substitute_apart(t, stands, &library.ctx);
        let itself = speaks_of(item.name, &letter, library);
        let own = at.labels.get(v.text().as_str());
        let on_own = own.is_some_and(|own| {
            known
                .alike_through(&own.domain, &typed.children()[1], Some(&unfolds))
                .is_some()
        });
        let open = |set: &Node| set.is_name() && !stands.contains_key(&set.text());
        let wanted = TypeWanted {
            domain: &typed.children()[1],
            codomain: &typed.children()[2],
            domain_open: open(&t.children()[1]),
            codomain_open: open(&t.children()[2]),
            itself,
            unfolds: &unfolds,
            known,
        };
        let said = parts.facts.iter().any(|fact| {
            let (true, [f, from, to]) =
                (TYPING.contains(&fact.notation()), fact.children())
            else {
                return false;
            };
            f.text() == v.text() && wanted.on(from) && wanted.valued(to, item.step)
        });
        let once = (on_own || !itself)
            && rule.as_ref().is_some_and(|r| {
                r.typed_once(
                    &typed.children()[1],
                    &typed.children()[2],
                    at.letters,
                    known,
                )
            });
        if said || once {
            continue;
        }
        let on_part = itself && !on_own;
        if on_part || !values_said(&typed, &parts.facts, library) {
            out.push(TypeUnsaid {
                typed,
                define: None,
                itself,
            });
            continue;
        }
        // On the define's own domain the type is the function's, which the
        // define gives; on a part of it, the type stands for the values
        // there, which the line says. An import whose define gives no label
        // is named by none.
        let Some(own) = own else {
            continue;
        };
        if on_own && !item.named.contains(&own.label) {
            out.push(TypeUnsaid {
                typed,
                define: Some(own.label.clone()),
                itself,
            });
        }
    }
    out
}

/// A function's type `f : D → E` said of its values, `for all k ∈ D, f(k)
/// ∈ E`, as a message writes it (`values_said`).
pub(super) fn values_everywhere(typed: &Node, known: &Known) -> String {
    match typed.children() {
        [f, domain, codomain] => format!(
            "for all k ∈ {}, {}(k) ∈ {}",
            known.print(domain),
            known.print(f),
            known.print(codomain)
        ),
        _ => known.print(typed),
    }
}

/// Whether a fact says a function's type `f : D → E` of its values, `for
/// all k ∈ D, f(k) ∈ E`, as a step citing a sum's item over a range writes
/// it of a defined function (`tests/elaborator/a-for-all-over-a-range`).
pub(super) fn values_said(typed: &Node, facts: &[Node], library: &Library) -> bool {
    values_fact(typed, facts, library).is_some()
}

/// The fact of `facts` that says a function's type `f : D → E` of its
/// values, `for all k ∈ D, f(k) ∈ E`, or in a number system inside E where
/// E is one, `f(k) ∈ ℤ` for E = ℝ (`values_said`); None where none does.
pub(super) fn values_fact<'f>(
    typed: &Node,
    facts: &'f [Node],
    library: &Library,
) -> Option<&'f Node> {
    let [f, domain, codomain] = typed.children() else {
        return None;
    };
    let none = IndexMap::new();
    facts.iter().find(|fact| {
        let into = narrower_values(fact, codomain).unwrap_or(codomain);
        values_every(f, domain, into, library).is_some_and(|every| {
            matching::alike(fact, &every, &library.ctx, &none, &none)
        })
    })
}

/// The system a "for all" fact puts its values in, where it is a number
/// system inside `codomain`, itself one: ℤ of `for all x ∈ L, f(x) ∈ ℤ`
/// for ℝ. None otherwise.
fn narrower_values<'f>(fact: &'f Node, codomain: &Node) -> Option<&'f Node> {
    let (FOR_ALL, [_, _, body]) = (fact.notation(), fact.children()) else {
        return None;
    };
    let (MEMBERSHIP, [_, into]) = (body.notation(), body.children()) else {
        return None;
    };
    let (Some(small), Some(big)) = (system_of(into), system_of(codomain)) else {
        return None;
    };
    small.within(big).then_some(into)
}

/// The number system `set` names, where it names one.
fn system_of(set: &Node) -> Option<System> {
    (set.notation() == NUMBER_SYSTEMS)
        .then(|| System::of_sign(&set.text()))
        .flatten()
}

/// `for all k ∈ domain, f(k) ∈ into`, as the page writes it.
fn values_every(
    f: &Node,
    domain: &Node,
    into: &Node,
    library: &Library,
) -> Option<Node> {
    let g = library.env.g;
    let k = Node::name(domain.sort().held().unwrap_or_else(Sort::none), "k");
    let value = page::made_as(g, "_(_)", vec![f.clone(), k.clone()])?;
    let member = bound_in(&value, into, g);
    page::made_as(g, "for all _ ∈ _, _", vec![k, domain.clone(), member])
}

/// The functions the defines a theorem may use name (`corpus::in_scope`),
/// each under the name and label the theorem uses.
pub(in crate::checker) fn defined_functions(
    defines: &[crate::corpus::proof::InScope],
) -> Vec<Defined> {
    let mut functions = Vec::new();
    for s in defines {
        let d = s.define;
        match &*s.parts {
            DefineParts::Recursion(r) => {
                for name in &r.names {
                    functions.push(Defined {
                        name: name.clone(),
                        label: s.label.clone(),
                        domains: r
                            .arguments
                            .iter()
                            .map(|a| d.formula(&a.domain))
                            .collect(),
                        pairs: None,
                        recursive: true,
                    });
                }
            }
            DefineParts::One(one) if !one.params.is_empty() => {
                functions.push(Defined {
                    name: s.name.clone(),
                    label: s.label.clone(),
                    domains: one.params.iter().map(|p| d.domain(p)).collect(),
                    pairs: one.pairs.as_ref().map(|product| d.formula(product)),
                    recursive: false,
                });
            }
            _ => {}
        }
    }
    functions
}

/// Whether a requires line claims `f is a function on A`, the one fact a
/// define it names gives without a line saying it.
pub(super) fn claims_function_on(req: &Requires, known: &Known) -> bool {
    known
        .whole_as_written(&req.fact)
        .is_some_and(|claim| claim.notation() == FUNCTION_ON)
}

/// Why `f is a function on A`, said by a requires line or a step from the
/// defines `named`, is not given by one of them: a define gives a function on the one domain it writes,
/// as a map of one argument, which the build proves it on (`define_on`), so
/// f is to be such a function of a define named and A that domain. None
/// where it is, and for a claim of anything else.
pub(super) fn function_on_unshown(
    thm: &Theorem,
    fact: &page::Written,
    named: &[String],
    known: &Known,
    scopes: &[FileScope],
) -> Option<String> {
    let claim = known.whole_as_written(fact)?;
    let (FUNCTION_ON, [function, on]) = (claim.notation(), claim.children()) else {
        return None;
    };
    let defines = proof::in_scope(thm, scopes);
    let given = defined_functions(&defines).into_iter().find_map(|f| {
        let label = f.label.clone()?;
        (f.name == function.text() && named.contains(&label)).then_some((f, label))
    });
    let Some((given, label)) = given else {
        return Some(format!(
            "no define it names gives {}",
            known.print(function)
        ));
    };
    // A sequence by recursion is a map of one argument, its index, on the
    // set the index runs over.
    let [domain] = given.takes() else {
        return Some(format!(
            "{} gives {} of {} arguments, and a function on one domain is a map of one argument",
            label,
            known.print(function),
            given.takes().len()
        ));
    };
    let domain = known.read_as_written(&domain.formula().ok()?)?;
    (!known.alike(&domain, on)).then(|| {
        format!(
            "{} gives {} on {}",
            label,
            known.print(function),
            known.print(&domain)
        )
    })
}

/// One argument a defined function is applied to in a claim, and the fact
/// that says it is in the function's domain, as written: `C ∈ 𝒫A` of M(C)
/// on the parts of A, which a line writing `C ⊆ A` says in its other form.
#[derive(Clone)]
pub(in crate::checker) struct Applied {
    pub(super) label: String,
    pub(super) arg: Node,
    pub(super) says: Node,
}

impl Applied {
    /// The argument with the membership it asks.
    fn asked(&self) -> ArgAsked<'_> {
        ArgAsked {
            arg: &self.arg,
            fact: &self.says,
        }
    }
}

/// The applications whose domains a step citing a define asks. A step whose
/// reason is the define itself evaluates the function where an application
/// is a whole side of its equation, as `s(s(a)) = (s(a) + 1) mod 10`
/// evaluates s at s(a); an application elsewhere in the claim, the s(a)
/// inside, is a term carried as it stands and asks nothing. Any other step
/// citing the define asks of every application in its claim.
pub(super) fn evaluated(
    step: &Step,
    used: &[Defined],
    known: &Known,
    library: &Library,
) -> Vec<Applied> {
    let direct = step.just.head == Head::Define
        && used
            .iter()
            .any(|f| f.label.is_some() && step.just.defined == f.label);
    let Some(claim) = known.whole_as_written(&step.claim) else {
        return Vec::new(); // `check_formulas` says it does not read
    };
    let mut out = if !(direct
        && claim.children().len() == 2
        && library.ctx.equations.contains(&claim.notation()))
    {
        applied(used, &claim, false, known)
    } else {
        claim
            .children()
            .iter()
            .flat_map(|side| applied(used, side, true, known))
            .collect()
    };
    out.extend(applied_in_cited(step, used, known, &library.ctx));
    out
}

/// Each application of the functions `used` in the terms of `step`'s
/// calculation, its first term and each link's; none for a step that is
/// no calculation, or a term that does not read, which `check_formulas`
/// reports.
fn chain_applications(
    thm: &Theorem,
    step: &Step,
    used: &[Defined],
    known: &Known,
) -> Vec<Applied> {
    let Some(Ok(chain)) = proof::chain(&step.just, &thm.path) else {
        return Vec::new();
    };
    let terms = iter::once(&chain.start).chain(chain.lines.iter().map(|l| &l.term));
    terms
        .filter_map(|t| known.whole_as_written(t))
        .flat_map(|t| applied(used, &t, false, known))
        .collect()
}

/// The applications of the functions in the lines a step cites beside
/// their define: a line saying u ∈ I(k), read through the define of I, says
/// u is in what I's rule gives at k, which holds where k is in I's domain,
/// as it does of an application the claim writes. An application at a
/// letter the line binds, q(j) under a sum over j or S(n) in a limit as
/// n → ∞, is said of every value the binder gives it, and asks nothing of
/// one.
pub(super) fn applied_in_cited(
    step: &Step,
    used: &[Defined],
    known: &Known,
    ctx: &Context,
) -> Vec<Applied> {
    let scope = known.scope(step);
    let mut out = Vec::new();
    for r in &step.just.refs {
        if used.iter().any(|f| f.label.as_ref() == Some(r)) {
            continue;
        }
        let Some(stated) = scope.get(r.as_str()) else {
            continue;
        };
        for part in known.sentences(stated) {
            let mut bound = BTreeSet::new();
            letters_bound(&part, ctx, &mut bound);
            out.extend(
                applied(used, &part, false, known)
                    .into_iter()
                    .filter(|asked| asked.arg.names().is_disjoint(&bound)),
            );
        }
    }
    out
}

/// Every letter a binder anywhere in a formula binds, by the places the
/// notation database declares each binder holds its letters in.
pub(in crate::checker) fn letters_bound(
    node: &Node,
    ctx: &Context,
    out: &mut BTreeSet<String>,
) {
    let held = ctx.held_body(node.notation()).held_of(node);
    for at in held {
        if let Some(letter) = node.children().get(at).filter(|c| c.is_name()) {
            out.insert(letter.text().to_string());
        }
    }
    for child in node.children() {
        letters_bound(child, ctx, out);
    }
}

/// Every application of the functions in `claim`, a tree as written, each
/// argument with what says it is in its domain; where `leading`, only an
/// application the claim begins with, as `s(s(a))` begins with the outer s
/// and `f(x) + 1` with f(x).
pub(super) fn applied(
    functions: &[Defined],
    claim: &Node,
    leading: bool,
    known: &Known,
) -> Vec<Applied> {
    let nodes: Vec<Node> = if leading {
        let mut spine = vec![claim.clone()];
        while let Some(first) = spine.last().and_then(|n| n.children().first().cloned())
        {
            spine.push(first);
        }
        spine
    } else {
        claim.walk()
    };
    // A domain that does not read is `check_formulas`'s to report.
    let read = |w: &Written| known.read_as_written(&w.formula().ok()?);
    let (g, sorts) = (known.env.g, &known.sorts);
    let mut out = Vec::new();
    for defined in functions {
        // An import that gives no label is one no line cites.
        let Some(label) = &defined.label else {
            continue;
        };
        for node in &nodes {
            let [function, args @ ..] = node.children() else {
                continue;
            };
            if !matching::applies(node)
                || !function.is_name()
                || function.text() != defined.name
            {
                continue;
            }
            for (arg, domain) in defined.asks(args).into_iter().flatten() {
                // A recursion's step at m asks m; any other argument is its
                // value at 0, which asks nothing.
                let member = if defined.recursive {
                    match (arg.spelling(), arg.children()) {
                        (PLUS, [index, one])
                            if one.notation() == NUMERAL && one.text() == "1" =>
                        {
                            index.clone()
                        }
                        _ => continue,
                    }
                } else {
                    arg.clone()
                };
                let Some(set) = read(domain) else {
                    continue;
                };
                let Ok(says) =
                    page::filled("x ∈ S", g, sorts, &[("x", &member), ("S", &set)])
                else {
                    continue;
                };
                out.push(Applied {
                    label: label.clone(),
                    arg: arg.clone(),
                    says,
                });
            }
        }
    }
    out
}

/// The applications of `used` the lines a step cites besides their defines
/// make at a letter they bind, each with the sentence it stands in: S(n) of
/// a cited `lim(n → ∞) S(n)/n = K`, which `applied_in_cited` leaves to
/// `index_range_within`.
pub(super) fn applied_at_bound_in_cited(
    step: &Step,
    used: &[Defined],
    known: &Known,
    ctx: &Context,
) -> Vec<(Applied, Node)> {
    let scope = known.scope(step);
    let mut out = Vec::new();
    for r in &step.just.refs {
        if used.iter().any(|f| f.label.as_ref() == Some(r)) {
            continue;
        }
        let Some(stated) = scope.get(r.as_str()) else {
            continue;
        };
        for part in known.sentences(stated) {
            let mut bound = BTreeSet::new();
            letters_bound(&part, ctx, &mut bound);
            out.extend(
                applied(used, &part, false, known)
                    .into_iter()
                    .filter(|asked| !asked.arg.names().is_disjoint(&bound))
                    .map(|asked| (asked, part.clone())),
            );
        }
    }
    out
}

/// The applications a step citing a define makes at the index of a sum or
/// the letter of a map, in its claim or a line it cites, whose range is not
/// inside the define's domain, each with that domain: Σ(k = 0 to n) t(k) of
/// a t on ℕ, whose rule says nothing of t(0).
fn indices_outside(
    step: &Step,
    functions: &[Defined],
    known: &Known,
    library: &Library,
) -> Vec<(Applied, Node)> {
    let used: Vec<Defined> = functions
        .iter()
        .filter(|f| f.label.as_ref().is_some_and(|l| step.just.refs.contains(l)))
        .cloned()
        .collect();
    if used.is_empty() {
        return Vec::new();
    }
    let Some(claim) = known.whole_as_written(&step.claim) else {
        return Vec::new();
    };
    let in_claim = evaluated(step, &used, known, library)
        .into_iter()
        .map(|asked| (asked, claim.clone()));
    in_claim
        .chain(applied_at_bound_in_cited(step, &used, known, &library.ctx))
        .filter_map(|(asked, formula)| {
            let domain = asked.says.children().get(1)?.clone();
            let within = index_range_within(
                slice::from_ref(&formula),
                &asked.arg,
                &domain,
                known,
                &library.ctx,
            );
            (within == Some(false)).then_some((asked, domain))
        })
        .collect()
}

/// Whether `arg` is the index of a sum or the letter of a map in `formulas`
/// whose range lies inside `domain`: t(k) in Σ(k = 1 to n) t(k) of a t on ℕ
/// is, and in Σ(k = 0 to n) t(k) is not, as {0, …, n} holds 0; S(n) in
/// lim(n → ∞) S(n)/n = K is where the domain holds ℕ, the set of the map
/// the limit is of. None where `arg` is no such index there, or the range or the
/// domain is no set whose numbers the page says once.
pub(super) fn index_range_within(
    formulas: &[Node],
    arg: &Node,
    domain: &Node,
    known: &Known,
    ctx: &Context,
) -> Option<bool> {
    if !arg.is_name() {
        return None;
    }
    // One set inside another is asked, and a listed set naming letters is
    // inside none by its shape.
    let none = Introduced::new();
    // A map's letter runs over the map's set.
    if let Some(set) = map_set(formulas, arg) {
        let runs = citing::set_system(&set, &none)?;
        let inside = citing::set_system(domain, &none)?;
        return Some(runs.within(inside));
    }
    let range = sum_range(formulas, arg, known, ctx)?;
    let runs = citing::range_system(&range)?;
    let inside = citing::set_system(domain, &none)?;
    Some(runs.within(inside))
}

/// The set a map in `formulas` sends its letter `arg` from, ℕ of the map
/// sending arg ∈ ℕ to S(arg); None where no map there has that letter.
fn map_set(formulas: &[Node], arg: &Node) -> Option<Node> {
    formulas.iter().flat_map(|f| f.walk()).find_map(|n| {
        match (n.notation(), n.children()) {
            (MAP, [letter, set, _])
                if letter.is_name() && letter.text() == arg.text() =>
            {
                Some(set.clone())
            }
            _ => None,
        }
    })
}

/// The range a sum in `formulas` runs its index `arg` over, {a, …, b} of
/// Σ(arg = a to b); None where no sum there has that index.
fn sum_range(
    formulas: &[Node],
    arg: &Node,
    known: &Known,
    ctx: &Context,
) -> Option<Node> {
    let sum = formulas.iter().flat_map(|f| f.walk()).find(|n| {
        ctx.sums.contains(&n.notation())
            && matches!(n.children(), [k, _, _, _] if k.is_name() && k.text() == arg.text())
    })?;
    let [_, from, to, _] = sum.children() else {
        return None;
    };
    range_between(from, to, known)
}

/// The range {from, …, to}.
fn range_between(from: &Node, to: &Node, known: &Known) -> Option<Node> {
    page::filled(
        "{a, …, b}",
        known.env.g,
        &known.sorts,
        &[("a", from), ("b", to)],
    )
    .ok()
}

/// The indices of the sums anywhere in a formula, by the places the
/// notation database declares each sum holds its index in.
pub(super) fn sum_indices(node: &Node, ctx: &Context, out: &mut BTreeSet<String>) {
    if ctx.sums.contains(&node.notation()) {
        let held = ctx.held_body(node.notation()).held_of(node);
        for at in held {
            if let Some(letter) = node.children().get(at).filter(|c| c.is_name()) {
                out.insert(letter.text().to_string());
            }
        }
    }
    for child in node.children() {
        sum_indices(child, ctx, out);
    }
}

/// A define used for what it is has each argument in its domain.
///
/// `define S(m) := Σ(j = 1 to m) j, for m ∈ ℕ` gives S(k + 1) its rule only
/// where k + 1 ∈ ℕ, so a step citing the define, itself or on a calculation
/// line, writes a requires line for each argument's domain it does not
/// otherwise have (`SYNTAX.md`). A built-up argument is no exception, as an
/// item's hypothesis of one is not: what is cited or required says it, with
/// what each of those implies.
pub fn check_define_domains(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
    scopes: &[FileScope],
) {
    let functions = defined_functions(&proof::in_scope(thm, scopes));
    if functions.is_empty() {
        return;
    }
    let needs = |asked: &Applied| known.print(&asked.says);
    for step in &thm.steps {
        let by_define = step.just.defined.is_some() && step.just.cited_item().is_none();
        let unshown = match by_define {
            true => {
                let mut named = step.just.refs.clone();
                named.extend(step.just.defined.clone());
                function_on_unshown(thm, &step.claim, &named, known, scopes)
            }
            false => None,
        };
        if let Some(why) = unshown {
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} claims a function on another domain than its define gives: {why}",
                    step.called()
                ),
            );
        }
        for (asked, domain) in indices_outside(step, &functions, known, library) {
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} applies {} at {}, the index of a sum or a sequence whose range is not inside {}, the domain {} gives it on",
                    step.called(),
                    asked.label,
                    known.print(&asked.arg),
                    known.print(&domain),
                    asked.label),
            );
        }
        for asked in domains_unsaid(step, &functions, known, library) {
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} cites {} at {}, so it needs {}, and nothing it cites or requires says it",
                    step.called(),
                    asked.label,
                    known.print(&asked.arg),
                    needs(&asked)
                ),
            );
        }
        requires_domains(report, thm, step, &functions, known, library);
        for asked in written_at_bound_unsaid(thm, step, &functions, known, library) {
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} writes {} at {}, whose letter the line binds, so it needs {}, and neither the binder nor a line in scope says it",
                    step.called(),
                    asked.label,
                    known.print(&asked.arg),
                    needs(&asked)
                ),
            );
        }
        for asked in written_unsaid(thm, step, &functions, known, library) {
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} writes {} at {}, so it needs {}, and nothing it cites or requires says it",
                    step.called(),
                    asked.label,
                    known.print(&asked.arg),
                    needs(&asked)
                ),
            );
        }
    }
    // A let's reason is read as a requires line of the step below it
    // (`lines_read_as_steps`), and cites a define as one does.
    for under in lines_read_as_steps(thm, known) {
        requires_domains(report, thm, &under, &functions, known, library);
    }
}

/// The terms of `step`'s calculation, as the page writes them; none for a
/// step that is no calculation.
fn chain_terms(thm: &Theorem, step: &Step, known: &Known) -> Vec<Node> {
    let Some(Ok(chain)) = proof::chain(&step.just, &thm.path) else {
        return Vec::new();
    };
    iter::once(&chain.start)
        .chain(chain.lines.iter().map(|l| &l.term))
        .filter_map(|t| known.whole_as_written(t))
        .collect()
}

/// The applications `step` writes, in its claim and its calculation's terms,
/// of a define at a term built of a letter the formula binds, R(K + j) under
/// "for all j ∈ ℕ₀", whose argument nothing puts in the define's domain: the
/// binder says where j lies, and nothing of K + j. It is said as a
/// statement's is (`statement_placed`): by the binders with the membership
/// rule, or by any line in scope, `for all j ∈ ℕ₀, K + j ∈ ℕ`. The letter
/// alone is asked where the step cites the define (`indices_outside`).
fn written_at_bound_unsaid(
    thm: &Theorem,
    step: &Step,
    functions: &[Defined],
    known: &Known,
    library: &Library,
) -> Vec<Applied> {
    // As `written_unsaid`: asked where the line first says it.
    if says_again(step) {
        return Vec::new();
    }
    let functions: Vec<Defined> = functions.iter().map(written_not_unfolded).collect();
    let sentences = |w: &Written| -> Vec<Node> {
        w.sentences()
            .iter()
            .filter_map(|s| known.read_as_written(s))
            .collect()
    };
    let binders = known.env.g.binders();
    let claim = sentences(&step.claim);
    let mut asked: Vec<(Node, Applied)> = Vec::new();
    for part in claim.iter().chain(&chain_terms(thm, step, known)) {
        let free = free_names(part, &binders);
        asked.extend(
            applied(&functions, part, false, known)
                .into_iter()
                .filter(|a| !a.arg.is_name() && !a.arg.names().is_subset(&free))
                .map(|a| (part.clone(), a)),
        );
    }
    if asked.is_empty() {
        return Vec::new();
    }
    let given = DomainGiven {
        letters: super::super::library::introduced(known, step),
        typed: typed_in_scope(known, step),
    };
    let mut lines = claim;
    lines.extend(step.requires.iter().flat_map(|r| sentences(&r.fact)));
    lines.extend(known.scope(step).values().flat_map(|s| known.sentences(s)));
    let at = StatedAt {
        thm,
        step,
        above: None,
        given: &given,
        lines: &lines,
    };
    let hand = |used: &[UsedBare]| known.used_bare(step, used);
    let mut seen: FxIndexSet<ByShape> = FxIndexSet::default();
    asked
        .into_iter()
        .filter(|(part, a)| !statement_placed(&at, part, a, &hand, known, library))
        .map(|(_, a)| a)
        .filter(|a| seen.insert(a.says.by_shape()))
        .collect()
}

/// The applications `step` writes, in its claim and its calculation's terms,
/// of a define it does not cite, whose argument nothing it cites or requires
/// puts in the define's domain. A define's value is said only of its domain
/// (`SYNTAX.md`), so a line writing it elsewhere speaks of nothing. An
/// argument holding a letter the line binds is said of every value the
/// binder gives, and asks nothing here.
fn written_unsaid(
    thm: &Theorem,
    step: &Step,
    functions: &[Defined],
    known: &Known,
    library: &Library,
) -> Vec<Applied> {
    // A claim saying again what lines already say, a restate's or a
    // join's, asked its domains where those lines were written, as it asked
    // its partial operations' conditions there.
    if says_again(step) {
        return Vec::new();
    }
    let mut cited: BTreeSet<String> = step.just.refs.iter().cloned().collect();
    cited.extend(
        chain_links(&step.just, &thm.path)
            .iter()
            .filter_map(|l| l.line.cited())
            .map(String::from),
    );
    let uncited: Vec<Defined> = functions
        .iter()
        .filter(|f| !f.label.as_ref().is_some_and(|l| cited.contains(l)))
        .map(written_not_unfolded)
        .collect();
    if uncited.is_empty() {
        return Vec::new();
    }
    let claim: Vec<Node> = step
        .claim
        .sentences()
        .iter()
        .filter_map(|s| known.read_as_written(s))
        .collect();
    let mut asked = Vec::new();
    for part in claim.iter().chain(&chain_terms(thm, step, known)) {
        asked.extend(applied_at_free(&uncited, part, known));
    }
    // A letter's line in scope says where it lies, once, and so does the
    // step's own claim, as `x ∈ ℝ. −1 = f(x).` does; numerals alone say where
    // a closed argument lies.
    let mut said = said_in_scope(known, step);
    said.extend(claim);
    let placed = |a: &Applied| {
        numerals_decide(&a.says, known, known.targets)
            || numerals_place(&a.says, known, known.targets)
    };
    unsaid_with(step, asked, said, known, library)
        .into_iter()
        .filter(|a| !placed(a))
        .collect()
}

/// A define as a line reads it where it writes the define without citing
/// it: a recursion written, and not unfolded, is a function like any other,
/// so F(3q + 1) asks 3q + 1 of F's domain, where unfolding it at m + 1 asks
/// m.
pub(in crate::checker) fn written_not_unfolded(f: &Defined) -> Defined {
    Defined {
        recursive: false,
        ..f.clone()
    }
}

/// The applications of `functions` in `formula` whose argument holds no
/// letter a binder in the formula holds: `e(i)` in `∏(i ∈ {1, …, 1}) e(i)`
/// is said of every i the product runs over, and is left out.
fn applied_at_free(
    functions: &[Defined],
    formula: &Node,
    known: &Known,
) -> Vec<Applied> {
    let free = free_names(formula, &known.env.g.binders());
    applied(functions, formula, false, known)
        .into_iter()
        .filter(|a| a.arg.names().is_subset(&free))
        .collect()
}

/// What a message calls `req`, a requires line of `step`: a let's reason,
/// which `lines_read_as_steps` reads as the last requires line of the step below the
/// let, by the let it is under, as the page writes no such line; any other
/// by its fact and its step.
fn requires_called(step: &Step, req: &Requires) -> String {
    match (&step.reason_of, step.requires.last()) {
        (Some(ReadAs::Let(label)), Some(last)) if last.line == req.line => {
            format!("the reason under let {label}")
        }
        _ => format!(
            "the requires line {} of {}",
            str::trim(req.fact.text()),
            step.called()
        ),
    }
}

/// `check_define_domains` of `step`'s requires lines: one whose reason is a
/// method or an item is the step it would be, and cites a define as a step
/// does.
fn requires_domains(
    report: &mut Report,
    thm: &Theorem,
    step: &Step,
    functions: &[Defined],
    known: &Known,
    library: &Library,
) {
    for req in &step.requires {
        let Some(as_step) = requires_read_as_step(step, req) else {
            continue;
        };
        for asked in domains_unsaid(&as_step, functions, known, library) {
            report.say(
                &thm.path,
                req.line,
                format!(
                    "{} cites {} at {}, so it needs {}, and nothing it cites or the requires lines above it say it",
                    requires_called(step, req),
                    asked.label,
                    known.print(&asked.arg),
                    known.print(&asked.says)
                ),
            );
        }
    }
}

/// A member of a difference is a member of the set taken from: `x ∈ V ∖
/// {v(0)}` says x ∈ V, as the build reads it (`eldifi`, among its membership
/// lemmas). None for any other fact.
pub(super) fn member_taken_from(fact: &Node, library: &Library) -> Option<Node> {
    let (MEMBERSHIP, [member, set]) = (fact.notation(), fact.children()) else {
        return None;
    };
    let ([from, _], true) = (set.children(), set.spelling() == WITHOUT) else {
        return None;
    };
    Some(page::made(
        library.env.g,
        IN,
        vec![member.clone(), from.clone()],
    ))
}

/// Each application of a define in what a theorem states, as
/// `applications_in_statement` gives them, but for one at an argument
/// holding a letter the statement binds: its binder says where it lies.
pub(super) fn stated_applications(
    functions: &[Defined],
    written: &Written,
    known: &Known,
    library: &Library,
) -> Vec<Applied> {
    applications_in_statement(functions, written, known, library)
        .into_iter()
        .filter(|found| !found.bound)
        .map(|found| found.asked)
        .collect()
}

/// An application a statement writes (`applications_in_statement`).
struct StatedApplication {
    asked: Applied,
    /// Whether its argument holds a letter the statement binds.
    bound: bool,
}

/// Each application of a define in what a theorem states, sentence by
/// sentence, with what says its argument is in the define's domain. A
/// sequence by recursion is not written out by a rule
/// (`sorts::statement_definitions`), and asks nothing here. A sentence that
/// does not read is `check_formulas`'s to report.
fn applications_in_statement(
    functions: &[Defined],
    written: &Written,
    known: &Known,
    library: &Library,
) -> Vec<StatedApplication> {
    let functions: Vec<Defined> =
        functions.iter().filter(|f| !f.recursive).cloned().collect();
    let mut out = Vec::new();
    for stated in written
        .sentences()
        .iter()
        .filter_map(|s| known.read_as_written(s))
    {
        let mut bound = BTreeSet::new();
        letters_bound(&stated, &library.ctx, &mut bound);
        out.extend(applied(&functions, &stated, false, known).into_iter().map(
            |asked| StatedApplication {
                bound: !asked.arg.names().is_disjoint(&bound),
                asked,
            },
        ));
    }
    out
}

/// Where a theorem's statement applies a define it is written out
/// (`METAMATH.md`, a definition from outside the theorem), and the steps
/// speak of the name. A step naming a hypothesis, in its `from` or as the
/// line a substitute is put into, reads it with the name, as its rule at the
/// arguments the hypothesis applies it to, and that holds only where each is
/// in the define's domain. So the step asks it of what it cites or requires,
/// as a step citing the define does (`check_define_domains`): a step naming
/// `|G(m − 1, n)|·x = y`, with G on ℕ₀, asks m − 1 ∈ ℕ₀.
pub fn check_stated_domains(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
    scopes: &[FileScope],
) {
    let functions = defined_functions(&proof::in_scope(thm, scopes));
    if functions.is_empty() {
        return;
    }
    for step in &thm.steps {
        let into = step.just.into.as_ref().map(|p| p.named().to_string());
        let mut asked: Vec<Applied> = Vec::new();
        for label in step.just.refs.iter().chain(into.as_ref()) {
            let hypothesis = thm
                .hypotheses
                .iter()
                .find(|h| h.label.as_deref() == Some(label.as_str()));
            if let Some(h) = hypothesis {
                asked.extend(stated_applications(
                    &functions,
                    &h.body(&thm.path),
                    known,
                    library,
                ));
            }
        }
        for asked in unsaid_by(step, asked, known, library) {
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} reads a hypothesis applying the define {} at {}, which the statement writes out, so it needs {}, and nothing it cites or requires says it",
                    step.called(),
                    asked.label,
                    known.print(&asked.arg),
                    known.print(&asked.says)
                ),
            );
        }
    }
}

/// A theorem stated over a define writes it out (`SYNTAX.md`, "The
/// statement means its define written out"), so a step citing it meets what
/// the theorem asks and concludes, at the step's arguments, only where each
/// argument the statement applies the define to is in its domain:
/// ballot-recurrence asks for the formula at G(m − 1, n), with G on ℕ₀, and
/// a step citing it at m asks m − 1 ∈ ℕ₀. So the step asks it of what it
/// cites or requires, as a step citing the define does
/// (`check_define_domains`). An argument holding a letter the statement
/// binds is left out: its binder says where it lies.
pub fn check_cited_domains(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
    scopes: &[FileScope],
) {
    let functions = defined_functions(&proof::in_scope(thm, scopes));
    if functions.is_empty() {
        return;
    }
    for step in &thm.steps {
        let called = step.called();
        stated_domains(report, thm, step, &called, &functions, known, library);
        requires_stated_domains(report, thm, step, &functions, known, library);
    }
    // A let's reason is read as a requires line of the step below it
    // (`lines_read_as_steps`), and cites a theorem as one does.
    for under in lines_read_as_steps(thm, known) {
        requires_stated_domains(report, thm, &under, &functions, known, library);
    }
}

/// `check_cited_domains` of each of `step`'s requires lines whose reason is
/// an item, read as the step it would be (`requires_read_as_step`).
fn requires_stated_domains(
    report: &mut Report,
    thm: &Theorem,
    step: &Step,
    functions: &[Defined],
    known: &Known,
    library: &Library,
) {
    for req in &step.requires {
        let Some(as_step) = requires_read_as_step(step, req) else {
            continue;
        };
        let called = requires_called(step, req);
        stated_domains(report, thm, &as_step, &called, functions, known, library);
    }
}

/// `check_cited_domains` of one reason, `step`, which `called` names: each
/// application its cited theorem's statement makes at the citation's values
/// (`cited_statement_applications`) whose argument nothing it cites or
/// requires puts in the define's domain.
fn stated_domains(
    report: &mut Report,
    thm: &Theorem,
    step: &Step,
    called: &str,
    functions: &[Defined],
    known: &Known,
    library: &Library,
) {
    let Some(item) = step.just.cited_item() else {
        return;
    };
    let scopes = known.env.scopes;
    let asked =
        cited_statement_applications(thm, step, functions, scopes, known, library);
    if asked.is_empty() {
        return;
    }
    // The kernel reads the argument written out as well, s(s(t)) as s at
    // (t + 1) mod 10, and a membership `membership` builds of that from what
    // the step cites is asked of no line.
    let defined = known.citing_step(step);
    let facts: Vec<Node> = known
        .parts(step, library)
        .facts
        .iter()
        .map(|f| known.valued(f, &defined))
        .collect();
    let asked: Vec<Applied> = asked
        .into_iter()
        .filter(|a| {
            let written = known.valued(&a.says, &defined);
            !built_from(&written, &facts, step, known, library)
        })
        .collect();
    for asked in unsaid_by(step, asked, known, library) {
        report.say(
            &thm.path,
            step.just.line,
            format!(
                "{called} cites {item}, whose statement applies the define {} at {} and is written out, so it needs {}, and nothing it cites or requires says it",
                asked.label,
                known.print(&asked.arg),
                known.print(&asked.says)
            ),
        );
    }
}

/// The applications of the defines a theorem of `step`'s own file is
/// stated over (`sorts::stated_over`) in that theorem's hypotheses and
/// conclusion, at the values `step`'s citation reads (`check_cited_domains`):
/// the statement as its page writes it, the define by name, which the build
/// reads written out. An argument holding a letter the statement binds is
/// left out: its binder says where it lies. Empty for a step citing no such
/// theorem, or whose citation does not read.
fn cited_statement_applications(
    thm: &Theorem,
    step: &Step,
    functions: &[Defined],
    scopes: &[FileScope],
    known: &Known,
    library: &Library,
) -> Vec<Applied> {
    let Some(item) = step.just.cited_item() else {
        return Vec::new();
    };
    let over = sorts::stated_over(thm, scopes, &step.just.item(&item));
    let used: Vec<Defined> = functions
        .iter()
        .filter(|f| !f.recursive && f.label.as_ref().is_some_and(|l| over.contains(l)))
        .cloned()
        .collect();
    if used.is_empty() {
        return Vec::new();
    }
    // A citation that does not read is the citation's own checks' to report.
    let Some(read) = cited(step, library, known) else {
        return Vec::new();
    };
    let Some(Item::Theorem(of)) = library.item(&read.item) else {
        return Vec::new();
    };
    let written: Vec<Written> = of
        .hypotheses
        .iter()
        .map(|h| h.body(&of.path))
        .chain([of.stated()])
        .collect();
    let mut out = Vec::new();
    for w in &written {
        for said in w
            .sentences()
            .iter()
            .filter_map(|s| known.read_as_written(s))
        {
            let mut bound = BTreeSet::new();
            letters_bound(&said, &library.ctx, &mut bound);
            let at = filled(&said, &read.binding, &library.ctx);
            out.extend(
                applied(&used, &at, false, known)
                    .into_iter()
                    .filter(|a| a.arg.names().is_disjoint(&bound)),
            );
        }
    }
    out
}

/// Whether `fact`, a membership in a number system, is one `membership`
/// would build from what `step` cites (`methods::membership::holds`): its
/// parts in the system by the letters, the function types in scope and
/// `facts`, as (t + 1) mod 10 ∈ ℤ is where a cited line says t ∈ ℤ. The
/// build proves such a membership from the same facts.
pub(super) fn built_from(
    fact: &Node,
    facts: &[Node],
    step: &Step,
    known: &Known,
    library: &Library,
) -> bool {
    let (MEMBERSHIP, [term, set]) = (fact.notation(), fact.children()) else {
        return false;
    };
    let Some(system) = (set.notation() == NUMBER_SYSTEMS)
        .then(|| System::of_sign(&set.text()))
        .flatten()
    else {
        return false;
    };
    let mut typed = typed_in_scope(known, step);
    typed.extend(facts.iter().filter(|f| types_a_function(f)).cloned());
    let given = crate::methods::membership::Facts {
        facts,
        letters: super::super::library::introduced(known, step),
        ranged: IndexMap::new(),
        typed: &typed,
        in_sums: &typed,
        shapes: known.shapes(),
        targets: &library.targets,
        ctx: known.ctx,
    };
    let Some(found) = given.bared().shown(term, system) else {
        return false;
    };
    known.used_bare(step, &found.used);
    true
}

/// Every argument a statement's conclusion or one of its hypotheses gives a
/// function a define gives is in the define's domain: a statement speaks
/// only of values the defines give, or it speaks of nothing a reader can
/// read, and a hypothesis about such a value may make the theorem empty in
/// one backend and not in the other. A recursion's applications and those
/// under a binder of the statement are asked as any other.
///
/// What may say it is what stands before the sentence: for the conclusion,
/// the hypotheses and the proof's lines outside a block, as the theorem is
/// the last step carried to its statement (add-last-place states
/// G(m − 1, n), with G on ℕ₀, and a line of its proof says m − 1 ∈ ℕ₀); for
/// a hypothesis, the hypotheses above it and a line of the proof outside a
/// block resting on those alone. Each is read as it stands, or, a "for all"
/// line, at a letter a binder of the sentence runs over a set inside the
/// line's: `for all k ∈ ℕ, 2k − 1 ∈ ℕ` puts 2k − 1 in ℕ₀ under
/// `Σ(k = 1 to n)`. The sentence's own binders, the `let` lines and the one
/// membership rule say it as they say a step's (`statement_placed`). A
/// requires line is no such line: it holds for its own step only.
pub fn check_statement_domains(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
    scopes: &[FileScope],
) {
    let functions = unrecursive(&defined_functions(&proof::in_scope(thm, scopes)));
    if functions.is_empty() {
        return;
    }
    let (Some(first), Some(outermost)) = (thm.steps.first(), outermost(thm)) else {
        return; // `check_last_step` says there is none
    };
    let given = DomainGiven {
        letters: super::super::library::introduced(known, first),
        typed: typed_in_scope(known, first),
    };
    // What a fact is read without is handed back for the statement's line to
    // ask, a hypothesis's or the conclusion's.
    let hand =
        |line: usize| move |used: &[UsedBare]| known.used_bare_in_statement(line, used);
    let top: Vec<&Step> = thm.steps.iter().filter(|s| s.number.depth() == 1).collect();
    let mut above: Vec<String> = Vec::new();
    for h in &thm.hypotheses {
        let before: Vec<&Hypothesis> =
            thm.hypotheses.iter().filter(|o| o.line < h.line).collect();
        let mut lines = sentences_of(&before, thm, known);
        for step in top
            .iter()
            .filter(|s| rests_above(thm, s, &above, known, library))
        {
            lines.extend(sentences_of_step(step, known));
        }
        let at = StatedAt {
            thm,
            step: first,
            above: Some(&above),
            given: &given,
            lines: &lines,
        };
        for (stated, asked) in
            sentence_applications(&functions, &h.body(&thm.path), known)
        {
            if statement_placed(&at, &stated, &asked, &hand(h.line), known, library) {
                continue;
            }
            let label = h
                .label
                .clone()
                .unwrap_or_else(|| "a hypothesis".to_string());
            report.say(
                &thm.path,
                h.line,
                format!(
                    "{label} applies the define {} at {}, so it needs {}, and neither its binders nor a line above it, nor a line of the proof resting only on those, says it",
                    asked.label,
                    known.print(&asked.arg),
                    known.print(&asked.says)
                ),
            );
        }
        if let Some(label) = &h.label {
            above.push(label.clone());
        }
    }
    let mut lines =
        sentences_of(&thm.hypotheses.iter().collect::<Vec<_>>(), thm, known);
    for step in &top {
        lines.extend(sentences_of_step(step, known));
    }
    let at = StatedAt {
        thm,
        step: &outermost,
        above: None,
        given: &given,
        lines: &lines,
    };
    for (stated, asked) in sentence_applications(&functions, &thm.stated(), known) {
        let hand = hand(thm.conclusion_line);
        let said = statement_placed(&at, &stated, &asked, &hand, known, library)
            || (asked
                .arg
                .names()
                .is_disjoint(&letters_bound_in(&stated, library))
                && unsaid_by(&outermost, vec![asked.clone()], known, library)
                    .is_empty());
        if said {
            continue;
        }
        report.say(
            &thm.path,
            thm.conclusion_line,
            format!(
                "the conclusion of {} applies the define {} at {} and is written out, so it needs {}, and neither a hypothesis nor a line of its proof outside a block says it",
                thm.name,
                asked.label,
                known.print(&asked.arg),
                known.print(&asked.says)
            ),
        );
    }
}

/// What a statement's sentence is read against (`statement_placed`): the
/// theorem, the step whose scope gives the `let` lines, the hypotheses a
/// `let` that places an argument must be among, None for any (the
/// conclusion's), what the one membership rule reads with, and the lines
/// that may say an argument's domain, each a sentence as it is read.
struct StatedAt<'a> {
    thm: &'a Theorem,
    step: &'a Step,
    above: Option<&'a [String]>,
    given: &'a DomainGiven,
    lines: &'a [Node],
}

/// Each application of `functions` in each sentence `written` says, with
/// the sentence, as the statement's check asks it (`check_statement_domains`).
fn sentence_applications(
    functions: &[Defined],
    written: &Written,
    known: &Known,
) -> Vec<(Node, Applied)> {
    let mut out = Vec::new();
    for stated in written
        .sentences()
        .iter()
        .filter_map(|s| known.read_as_written(s))
    {
        for asked in applied(functions, &stated, false, known) {
            out.push((stated.clone(), asked));
        }
    }
    out
}

/// The letters a binder of `stated` binds.
fn letters_bound_in(stated: &Node, library: &Library) -> BTreeSet<String> {
    let mut bound = BTreeSet::new();
    letters_bound(stated, &library.ctx, &mut bound);
    bound
}

/// Whether `asked`, an application in `stated`, is in its domain by what
/// `at` reads the sentence against: the sentence's own binders
/// (`binder_placed`), a `let` line in scope (among `at.above` for a
/// hypothesis), the one membership rule with the memberships the binders
/// give, a range's letter in the system the range starts in
/// (`statement_members`), or a line of `at.lines` saying it
/// (`line_says_domain`). What a fact is read without is handed to `hand`
/// (`Known::used_bare`).
fn statement_placed(
    at: &StatedAt<'_>,
    stated: &Node,
    asked: &Applied,
    hand: &dyn Fn(&[UsedBare]),
    known: &Known,
    library: &Library,
) -> bool {
    let ask = asked.asked();
    if binder_placed(ask, stated, known, library).is_some() {
        return true;
    }
    let introduced = introduced_placed(at.thm, at.step, ask.fact, known);
    if introduced.is_some_and(|place| at.above.is_none_or(|a| a.contains(&place.line)))
    {
        return true;
    }
    let members = statement_members(stated, ask.arg, known, library);
    if shown_in_domain(ask, &members, at.given, hand, known).is_some() {
        return true;
    }
    at.lines
        .iter()
        .any(|line| line_says_domain(line, stated, ask, hand, known, library))
}

/// `binder_members`, with each letter a binder runs over a range also in
/// the number system the range starts in, as a `let` over a range puts it
/// (`range_system`): k of `Σ(k = 1 to n)` in ℕ, of `{0, …, n}` in ℕ₀.
fn statement_members(
    stated: &Node,
    arg: &Node,
    known: &Known,
    library: &Library,
) -> Vec<Node> {
    let mut out = binder_members(stated, arg, known);
    let mut runs = binder_letters(stated, arg, known);
    runs.extend(
        stated
            .walk()
            .iter()
            .filter_map(|node| unsummed_run(node, known))
            .filter(|b| arg.names().iter().any(|n| *n == b.letter)),
    );
    for b in runs {
        if b.set.notation() != INTEGER_RANGE {
            continue;
        }
        let letter = Node::name(Sort::of("number"), &b.letter);
        if let Some(member) = range_system(&b.set)
            .and_then(|system| citing::system_member(&letter, system, library))
        {
            out.push(member);
        }
    }
    out
}

/// Whether `line` says the domain membership `ask` asks: `t ∈ T` of the
/// argument with T inside the domain, or `for all x ∈ S, t ∈ T` with t at a
/// letter a binder of `stated` runs over a set inside S being the argument,
/// and T inside the domain (`set_inside`). What the line's term drops to
/// meet the argument is handed to `hand` (`Known::used_bare`).
fn line_says_domain(
    line: &Node,
    stated: &Node,
    ask: ArgAsked<'_>,
    hand: &dyn Fn(&[UsedBare]),
    known: &Known,
    library: &Library,
) -> bool {
    let Some(domain) = ask.fact.children().get(1) else {
        return false;
    };
    // The term met with the argument, and each element it drops, placed in
    // `whole` below `under`, its place there.
    let meets = |term: &Node, whole: &Node, under: &[usize]| {
        let Some(meeting) = known.alike_how(term, ask.arg) else {
            return false;
        };
        let used: Vec<UsedBare> =
            super::super::formulas::met_by(term, &meeting.first, known.ctx)
                .into_iter()
                .map(|u| match u.fact.spelt_alike(term) {
                    true => UsedBare {
                        fact: whole.clone(),
                        drops: u
                            .drops
                            .into_iter()
                            .map(|d| DroppedAt {
                                at: [under, d.at.as_slice()].concat(),
                                ..d
                            })
                            .collect(),
                    },
                    false => u,
                })
                .collect();
        hand(&used);
        true
    };
    match (line.notation(), line.children()) {
        (MEMBERSHIP, [term, set]) => {
            set_inside(set, domain, known) && meets(term, line, &[0])
        }
        (FOR_ALL, [bound, over, body]) => {
            let (MEMBERSHIP, [term, set]) = (body.notation(), body.children()) else {
                return false;
            };
            if !set_inside(set, domain, known) {
                return false;
            }
            binder_letters(stated, ask.arg, known).iter().any(|b| {
                let mut put = Binding::new();
                put.insert(
                    Symbol::of(&bound.text()),
                    Node::name(bound.sort().clone(), &b.letter),
                );
                let at = substitute_apart(term, &put, &library.ctx);
                set_inside(&b.set, over, known) && meets(&at, &at, &[])
            })
        }
        _ => false,
    }
}

/// Whether the set `small` lies inside `big`: the same set, a number system
/// inside another, or a range of integers whose number system is inside a
/// number system (`range_system`).
fn set_inside(small: &Node, big: &Node, known: &Known) -> bool {
    if known.alike(small, big) {
        return true;
    }
    if big.notation() != NUMBER_SYSTEMS {
        return false;
    }
    let Some(big) = System::of_sign(&big.text()) else {
        return false;
    };
    let small = match small.notation() {
        NUMBER_SYSTEMS => System::of_sign(&small.text()),
        INTEGER_RANGE => range_system(small),
        _ => None,
    };
    small.is_some_and(|s| s.within(big))
}

/// Each sentence the hypotheses `hypotheses` say, as it is read.
fn sentences_of(hypotheses: &[&Hypothesis], thm: &Theorem, known: &Known) -> Vec<Node> {
    hypotheses
        .iter()
        .flat_map(|h| {
            h.body(&thm.path)
                .sentences()
                .iter()
                .filter_map(|s| known.read_as_written(s))
                .collect::<Vec<_>>()
        })
        .collect()
}

/// Each sentence `step` claims, as it is read.
fn sentences_of_step(step: &Step, known: &Known) -> Vec<Node> {
    step.claim
        .sentences()
        .iter()
        .filter_map(|s| known.read_as_written(s))
        .collect()
}

/// Whether `step`, a line of the proof outside a block, rests only on the
/// hypotheses `above`: what its justification and its requires lines cite,
/// and each line its citation's hypotheses are supplied from
/// (`Cited::supplied`), are among them, and it proves its claim by no
/// block of steps, which could rest on more.
fn rests_above(
    thm: &Theorem,
    step: &Step,
    above: &[String],
    known: &Known,
    library: &Library,
) -> bool {
    let has_block = thm
        .steps
        .iter()
        .any(|s| s.number != step.number && step.number.contains(&s.number));
    if has_block {
        return false;
    }
    let among = |r: &String| above.contains(r);
    if !step.just.refs.iter().all(among) {
        return false;
    }
    for req in &step.requires {
        let Ok(by) = &req.by else {
            return false;
        };
        if !by.refs.iter().all(among) {
            return false;
        }
    }
    let Some(cited) = cited(step, library, known) else {
        return true;
    };
    cited.supplied.iter().all(|s| match &s.by {
        SuppliedBy::Line(at) | SuppliedBy::SaidOnce(at) => among(&at.line),
        _ => false,
    })
}

/// The last step read as what the proof holds at its outermost level
/// (`check_statement_domains`): its claim, citing the theorem's hypotheses
/// and every unnumbered-depth step, with no requires lines, since a requires
/// line holds for its own step only. A theorem proved `by` a method holds
/// every step in that method's block, so what it holds there is its
/// hypotheses; under a `suffices` line, its hypotheses and the goal, which
/// the line's step, the last, cites. None where the proof has no last step.
pub(super) fn outermost(thm: &Theorem) -> Option<Step> {
    let by_method = thm.steps.first().filter(|s| s.proves_theorem());
    let closing = thm.steps.iter().find(|s| s.number.is_closing());
    let last = match (by_method, closing) {
        (_, Some(closing)) => Some(closing),
        (Some(theorem), None) => Some(theorem),
        (None, None) => thm.steps.iter().rev().find(|s| s.number.depth() == 1),
    }?;
    let held = thm.steps.iter().filter(|s| match by_method {
        None => s.number.depth() == 1,
        Some(_) => s.label.is_some(),
    });
    let mut outermost = last.clone();
    outermost.requires = Vec::new();
    outermost.just.refs = thm
        .hypotheses
        .iter()
        .filter_map(|h| h.label.clone().filter(|l| !l.is_empty()))
        .chain(held.map(Step::reference))
        .collect();
    Some(outermost)
}

/// The entries for the conclusion's applications of the defines in scope,
/// which the last step carried to its statement reads at each argument:
/// each placed as `check_statement_domains` accepts it, one at a letter the
/// conclusion binds among them, R(K + j) under its "for all j ∈ ℕ₀",
/// from what the proof holds at its outermost level (`outermost`), with the
/// last step's reason line, where the carrying is built
/// (`CheckedTheorem::conclusion_domains`).
pub fn conclusion_domains(
    thm: &Theorem,
    known: &Known,
    library: &Library,
    scopes: &[FileScope],
) -> Option<ConclusionDomains> {
    let functions = &defined_functions(&proof::in_scope(thm, scopes));
    let outermost = outermost(thm)?;
    let asked = applications_in_statement(functions, &thm.stated(), known, library);
    let placing = DomainPlacing::new(thm, &outermost, &outermost, known, library)?;
    let found: Vec<AppliedDomain> = asked
        .iter()
        .filter_map(|StatedApplication { asked, .. }| {
            let said = placing.place(asked)?;
            Some(AppliedDomain {
                applies: Applies::Define(asked.label.clone()),
                binders: binder_letters(&placing.claim, &asked.arg, known),
                arg: asked.arg.clone(),
                said,
            })
        })
        .collect();
    (!found.is_empty()).then_some(ConclusionDomains {
        line: outermost.just.line,
        entries: found,
    })
}

/// A requires line whose reason is a method or an item, read as the step it
/// would be (`requires_as_step`), with the requires lines it rests on as
/// its own (`Step::requires_under`): none for a requires line, the let's
/// for a let's reason; None for a reason that is only `from`, which is read
/// from the lines it names, and for one the skeleton reader could not cut,
/// which `check_reason` reports.
pub(super) fn requires_read_as_step(step: &Step, req: &Requires) -> Option<Step> {
    let Ok(by) = &req.by else {
        return None;
    };
    if !matches!(by.head, Head::Method(_) | Head::Item { .. }) {
        return None;
    }
    let mut as_step = reason_as_step(step, req, by);
    as_step.requires = step.requires_under(req.line).cloned().collect();
    Some(as_step)
}

/// What a step citing a define, itself or on a calculation line, needs of
/// each argument's domain and nothing it cites or requires says, with what
/// each of those implies: each application once.
pub(in crate::checker) fn domains_unsaid(
    step: &Step,
    functions: &[Defined],
    known: &Known,
    library: &Library,
) -> Vec<Applied> {
    let links = chain_links(&step.just, &known.thm.path);
    let mut cited: BTreeSet<String> = step.just.refs.iter().cloned().collect();
    cited.extend(
        links
            .iter()
            .filter_map(|l| l.line.cited())
            .map(String::from),
    );
    let used: Vec<Defined> = functions
        .iter()
        .filter(|f| f.label.as_ref().is_some_and(|l| cited.contains(l)))
        .cloned()
        .collect();
    if used.is_empty() {
        return Vec::new();
    }
    let mut asked = evaluated(step, &used, known, library);
    // A calculation's terms between its ends are written on the page as its
    // claim is, q(r² − t²) of `= q(r² − t²)  D2`, and a row evaluates the
    // define at them.
    for term in chain_terms(known.thm, step, known) {
        asked.extend(applied_at_free(&used, &term, known));
    }
    unsaid_by(step, asked, known, library)
}

/// Of the applications `asked`, each whose domain nothing `step` cites or
/// requires says, with what each of those implies: each application once.
pub(super) fn unsaid_by(
    step: &Step,
    asked: Vec<Applied>,
    known: &Known,
    library: &Library,
) -> Vec<Applied> {
    unsaid_with(step, asked, Vec::new(), known, library)
}

/// `unsaid_by`, with `said` taken as said beside what `step` cites and
/// requires.
fn unsaid_with(
    step: &Step,
    asked: Vec<Applied>,
    said: Vec<Node>,
    known: &Known,
    library: &Library,
) -> Vec<Applied> {
    let links = chain_links(&step.just, &known.thm.path);
    let parts = known.parts(step, library);
    let mut facts = parts.facts.clone();
    facts.extend(said);
    let from_links: Vec<String> = links
        .iter()
        .filter_map(|l| l.line.cited())
        .map(String::from)
        .collect();
    let refs: Vec<&str> = from_links.iter().map(String::as_str).collect();
    facts.extend(known.lines_say(step, &refs));
    // A claim said of every member puts the member in its domain, and so
    // does the line a reason read as a step stands under, as its requires
    // lines speak of that line's member (`Known::step_member`).
    facts.extend(
        parts
            .claims
            .iter()
            .filter_map(|c| claimed_member(c, library.env.g))
            .map(|at| at.member)
            .chain(known.step_member(step)),
    );
    let taken: Vec<Node> = facts
        .iter()
        .filter_map(|f| member_taken_from(f, library))
        .collect();
    facts.extend(taken);
    let facts =
        finished(facts, Vec::new(), Binding::new(), library, &known.sorts).facts;
    // A sum's index is in the range the sum runs over, and what holds it is a
    // term of the sum, whose values are a family's (`family_asks`).
    let mut indices: BTreeSet<String> = BTreeSet::new();
    for claim in &parts.claims {
        sum_indices(claim, &library.ctx, &mut indices);
    }
    let mut seen: FxIndexSet<ByShape> = FxIndexSet::default();
    let mut out = Vec::new();
    for asked in asked {
        if !asked.arg.names().is_disjoint(&indices) {
            continue;
        }
        // Compared with the facts as written, the step's defines read out
        // where the two differ.
        let said = facts.iter().any(|f| known.alike_in(f, &asked.says, &parts));
        if said || !seen.insert(asked.says.by_shape()) {
            continue;
        }
        out.push(asked);
    }
    out
}
