//! What supplies an item's hypotheses, and the hypotheses and conclusion checks.

use std::cell::RefCell;
use std::sync::Arc;

use super::*;
use crate::checker::formulas::says_again;
use crate::checker::record::{Besides, MetTrees, OrSide, StatedAt, SuppliedPart};
use crate::citing::{Implication, SaidOnceFact};
use crate::corpus::proof;
use crate::formula::ByShape;
use crate::matching::{expand, Definitions, Meeting, Reading, Unfolds};
use crate::notations::{DISJUNCTION, FUNCTIONS_FROM};
use crate::{citing, matching};

/// Where a fact a citation needs stands, searched in one order for an
/// item's hypothesis (`Cited::supplied`) and for the side a definition is
/// read from (`Cited::firsts`): a line `refs` names; one of the step's
/// requires lines the citation reads, all of them for the step's own and
/// those above it for a citation on the line `below`
/// (`Step::requires_above`), that writes the fact or else implies it; the
/// `let` line in scope that says it once; the said-once walk.
pub(super) struct Suppliers<'a> {
    pub(super) step: &'a Step,
    pub(super) refs: &'a [String],
    pub(super) item: Option<&'a str>,
    /// Of a citation on a requires line, that line's page line: the
    /// requires lines it reads are those above it; None of a step's own
    /// citation, which reads them all.
    pub(super) below: Option<usize>,
    /// The citation's parts as written, its defines read out where a fact
    /// and a line differ (`unfolds`).
    pub(super) parts: Arc<Parts>,
    /// The defines the citation cites: a fact is sought as it is written,
    /// and one of these is read out where it and a line differ
    /// (`matching::Reading`).
    pub(super) unfolds: Unfolds,
    pub(super) known: &'a Known<'a>,
    pub(super) library: &'a Library<'a>,
    /// The member the citation is read at: a requires line's own, "for all
    /// n ∈ ℕ, P" read at n ∈ ℕ (`requires_member`), else the step's, where
    /// the step is read at a member of its claim's "for all"
    /// (`read_at_member`); None where it is read at none.
    member: Option<Node>,
    /// The walks whose parts are being placed (`with_places`), by shape: a
    /// part is not placed by the walk it is part of.
    placing: RefCell<Vec<ByShape>>,
}

/// How a line met a hypothesis (`Suppliers::met`), with the two trees.
pub(super) struct SupplyMet {
    pub(super) meeting: Meeting,
    pub(super) trees: MetTrees,
}

impl<'a> Suppliers<'a> {
    pub(super) fn new(
        step: &'a Step,
        refs: &'a [String],
        item: Option<&'a str>,
        below: Option<usize>,
        known: &'a Known<'a>,
        library: &'a Library<'a>,
    ) -> Suppliers<'a> {
        // The defines the citation cites: the step's own, or a requires
        // line's.
        let defined = known.citing_item(refs, item);
        // A citation on a requires line reads that line's parts, the member
        // a claim's "for all" gives among them (`requires_parts`); one on
        // the step, the step's.
        let parts = below
            .and_then(|line| step.requires.iter().find(|r| r.line == line))
            .and_then(|req| requires_parts(step, req, &[], known, library))
            .map(Arc::new)
            .unwrap_or_else(|| known.parts(step, library));
        // A requires line said of every member is read at its own member;
        // any other is read where its step is.
        let own = below
            .and_then(|line| step.requires.iter().find(|r| r.line == line))
            .and_then(|req| requires_member(step, req, known, library));
        let member = own.or_else(|| {
            read_at_member(step, known, library)
                .then(|| known.step_member(step))
                .flatten()
        });
        Suppliers {
            step,
            refs,
            item,
            below,
            parts,
            unfolds: Unfolds {
                defines: (*defined).clone(),
            },
            known,
            library,
            member,
            placing: RefCell::new(Vec::new()),
        }
    }

    /// The notations, with the citation's defines to read out where two
    /// trees differ.
    fn reading(&self) -> Reading<'_> {
        Reading::with(&self.library.ctx, &self.unfolds)
    }

    /// How the fact the line `by` names met `asked`, the hypothesis at the
    /// citation's values (`Known::alike_how`); of a fact a line implies, how
    /// that fact met it, `H ≠ Q` of a triangle met with the asked `Q ≠ H`;
    /// None where no line writes or implies it.
    pub(super) fn meeting(
        &self,
        asked: &Node,
        by: &SuppliedBy,
        narrowed: Option<&Narrowed>,
    ) -> Option<Meeting> {
        self.met(asked, by, narrowed).map(|met| met.meeting)
    }

    /// `meeting`, with the two trees it is a meeting of: `asked` first, and
    /// the line's fact as the meeting compared it second.
    pub(super) fn met(
        &self,
        asked: &Node,
        by: &SuppliedBy,
        narrowed: Option<&Narrowed>,
    ) -> Option<SupplyMet> {
        // The fact as the line writes it, or, of one the line implies, the
        // implied fact (`FirstAt::written`; what implies it is `implying`).
        let written = match by {
            SuppliedBy::Line(at) | SuppliedBy::SaidOnce(at) => at.written.clone(),
            _ => return None,
        };
        // A line narrowed to the set asked is met over that set.
        let written = match (narrowed, written.children()) {
            (Some(n), [letter, _, body]) if written.notation() == FOR_ALL => {
                written.with_children(vec![letter.clone(), n.to.clone(), body.clone()])
            }
            _ => written,
        };
        // The defines the citation cites read out where the two differ,
        // and the meeting records where (`Meeting::unfolded`).
        let meeting = self
            .known
            .alike_through(asked, &written, Some(&self.unfolds))?;
        Some(SupplyMet {
            meeting,
            trees: MetTrees {
                item: asked.clone(),
                claim: written,
            },
        })
    }

    /// Whether `a` and `b` are alike, a define the citation cites read out
    /// where they differ (`reading`).
    fn alike(&self, a: &Node, b: &Node) -> bool {
        let none = IndexMap::new();
        alike(a, b, self.reading(), &none, &none)
    }

    /// Where `fact`, in its standard form, stands: on a line (`said`), else
    /// as what lines give together or what needs no line (`derived`);
    /// `Unstated` where none of those supplies it.
    pub(super) fn by(&self, fact: &Node) -> SuppliedBy {
        self.said(fact)
            .or_else(|| self.derived(fact))
            .unwrap_or(SuppliedBy::Unstated)
    }

    /// What no one line says but the step gives all the same: the membership
    /// its claim's "for all" gives (`Bound`); a membership a function's type
    /// or a subset carries, each of the two on its line (`Through`); an
    /// equation the same on both sides (`Identity`); an "and" whose parts
    /// stand apart (`Parts`). None where it is none of these.
    pub(super) fn derived(&self, fact: &Node) -> Option<SuppliedBy> {
        let (known, library, ctx) = (self.known, self.library, &self.library.ctx);
        let alike_fact = |n: &Node| self.alike(n, fact);
        // A function's membership of the functions from X to Y, which a line
        // says as its type, `g : X → Y` (`supply::typed_into`).
        if let (MEMBERSHIP, [f, set]) = (fact.notation(), fact.children()) {
            if let (FUNCTIONS_FROM, [from, to]) = (set.notation(), set.children()) {
                let typed = page::made_as(
                    library.env.g,
                    "_ : _ → _",
                    vec![f.clone(), from.clone(), to.clone()],
                );
                if let Some(by) = typed.and_then(|t| self.said(&t)) {
                    return Some(by);
                }
            }
        }
        // The claim's own "for all".
        if let Some(bound) = self.claimed(fact) {
            return Some(bound);
        }
        // Two facts of the step that give it together. A subset's member is
        // also sought where it stands though the step's facts leave it out,
        // `k ∈ {1, …, m}` a block's `let` says, for `k ∈ {1, …, n}` through
        // `{1, …, m} ⊆ {1, …, n}`.
        let facts = &self.parts.facts;
        for carrier in facts {
            let sought = subset_member(carrier, fact, known.ctx);
            for member in facts.iter().chain(sought.as_ref()) {
                let pair = [carrier.clone(), member.clone()];
                let carried = function_values(&pair, known.env, &known.sorts)
                    .iter()
                    .any(&alike_fact)
                    || subset_carries(carrier, member, fact, self.reading())
                    || for_all_carries(carrier, member, fact, self.reading());
                if !carried {
                    continue;
                }
                // The member said by a line, or by the claim's own "for all".
                let member = self.said(member).or_else(|| self.claimed(member));
                if let (Some(c), Some(m)) = (self.said(carrier), member) {
                    return Some(SuppliedBy::Through {
                        carrier: Box::new(c),
                        member: Box::new(m),
                    });
                }
            }
        }
        // An equation whose two sides meet, a define the citation cites
        // read out where they differ (`Meeting::unfolded`): s = (a + b)/2
        // with s := (a + b)/2.
        if ctx.equations.contains(&fact.notation()) {
            if let [lhs, rhs] = fact.children() {
                if let Some(met) = known.alike_through(lhs, rhs, Some(&self.unfolds)) {
                    return Some(SuppliedBy::Identity(met));
                }
            }
        }
        // An "and", part by part.
        let parts = conjuncts(fact, library);
        if parts.len() > 1 {
            let placed: Vec<SuppliedPart> = parts
                .iter()
                .map(|part| {
                    let by = self.by(part);
                    let meeting = match &by {
                        SuppliedBy::Line(at) | SuppliedBy::SaidOnce(at) => {
                            known.alike_how(part, &at.written)
                        }
                        _ => None,
                    };
                    SuppliedPart {
                        fact: part.clone(),
                        by,
                        meeting,
                    }
                })
                .collect();
            if !placed.iter().any(|p| matches!(p.by, SuppliedBy::Unstated)) {
                return Some(SuppliedBy::Parts(placed));
            }
        }
        self.unwritten(fact)
    }

    /// What is asked of a cited item and shown as a partial operation's
    /// condition is, as the search took it (`citing::supply`): numerals
    /// alone deciding it (`Numerals`), and an "or" by either of its sides
    /// (`Either`). None where it is neither.
    pub(super) fn unwritten(&self, fact: &Node) -> Option<SuppliedBy> {
        if citing::numerals_hold(fact, self.known.targets) {
            return Some(SuppliedBy::Numerals {
                apart: citing::numerals_apart(fact, self.known.targets),
            });
        }
        if let (DISJUNCTION, [left, right]) = (fact.notation(), fact.children()) {
            for (side, part) in [(OrSide::Left, left), (OrSide::Right, right)] {
                let by = self.by(part);
                if !matches!(by, SuppliedBy::Unstated) {
                    return Some(SuppliedBy::Either {
                        side,
                        by: Box::new(by),
                    });
                }
            }
        }
        None
    }

    /// `Bound` where `fact` is the membership of the member the citation is
    /// read at (`member`): the step's claim's, a "for all" proved in one line
    /// (`Known::step_member`), or a requires line's said of every member;
    /// None otherwise.
    pub(super) fn claimed(&self, fact: &Node) -> Option<SuppliedBy> {
        let member = self.member.as_ref()?;
        let letter = member.children().first().filter(|l| l.is_name())?;
        self.alike(member, fact).then(|| SuppliedBy::Bound {
            letter: letter.text().to_string(),
        })
    }

    /// `Through` where a line's "for all" gives `fact` at a letter a binder
    /// runs over a set, `members` the memberships the binders give: K + j ∈ ℕ
    /// of "for all j ∈ ℕ₀, K + j ∈ ℕ", under "for all j ∈ ℕ₀". None where no
    /// line does.
    pub(super) fn at_bound_letter(
        &self,
        fact: &Node,
        members: &[Node],
    ) -> Option<SuppliedBy> {
        self.parts.facts.iter().find_map(|carrier| {
            let member = members
                .iter()
                .find(|m| for_all_carries(carrier, m, fact, self.reading()))?;
            let letter = member.children().first()?.text().to_string();
            Some(SuppliedBy::Through {
                carrier: Box::new(self.said(carrier)?),
                member: Box::new(SuppliedBy::Bound { letter }),
            })
        })
    }

    /// Where a requires line the citation reads says `fact`, placed as a
    /// line the step cites is (`requires_at`): a sentence of it, a part, or
    /// what it implies, `[0, 1] ⊆ ℝ` of `[0, 1] ∈ 𝒫ℝ`. None where none does.
    pub(super) fn in_requires(&self, fact: &Node) -> Option<SuppliedBy> {
        let states = |s: &Node, _: &Unfolds| self.alike(s, fact);
        requires_at(
            self.step,
            self.below,
            &self.unfolds.defines,
            &states,
            self.known,
            self.library,
        )
        .map(SuppliedBy::Line)
    }

    /// Where `fact`, in its standard form, stands on a line: one the step
    /// names, a requires line, a `let` line that says it once, or the
    /// said-once walk's reason. None where no line says it.
    pub(super) fn said(&self, fact: &Node) -> Option<SuppliedBy> {
        let (known, library) = (self.known, self.library);
        let unfolds = Some(&self.unfolds);
        // A line that states the fact, or, of a "there is", its body at a
        // witness.
        let line = fact_at_through(
            self.step, self.refs, self.item, fact, unfolds, known, library,
        )
        .or_else(|| {
            witnessed_at(
                self.step,
                self.refs,
                self.item,
                fact,
                &self.parts.facts,
                known,
                library,
            )
        });
        let once = || said_once_at(self.step, self.item, fact, unfolds, known, library);
        // A membership both a line the step cites and a letter's
        // introduction give is taken from the one standing first on the
        // page.
        if let Some(at) = line {
            let introduced =
                once().filter(|o| stands_first(fact, o, &at, self.step, known));
            if let Some(introduced) = introduced {
                return Some(SuppliedBy::SaidOnce(introduced));
            }
            return Some(SuppliedBy::Line(at));
        }
        if let Some(by) = self.in_requires(fact) {
            return Some(by);
        }
        if let Some(line) = once() {
            return Some(SuppliedBy::SaidOnce(line));
        }
        // A membership the said-once walk gives, for its reason. Of those
        // alike, the one spelt as the fact is: `m + 1 ∈ ℕ₀` itself, not
        // `1·(m + 1) ∈ ℕ₀`, which `alike` reads the same but whose reason is
        // another term's.
        let walked = self
            .parts
            .said_once
            .iter()
            .filter(|s| self.alike(&s.fact, fact))
            .min_by_key(|s| !s.fact.spelt_alike(fact))?;
        Some(SuppliedBy::Walked(self.with_places(walked)?))
    }

    /// `walked`, each part its reason takes from a line placed
    /// (`SaidOnceFact::stated`); None where the walk is being placed
    /// already, whose part a line, a type or a subset must then give.
    fn with_places(&self, walked: &SaidOnceFact) -> Option<SaidOnceFact> {
        let shape = walked.fact.by_shape();
        if self.placing.borrow().contains(&shape) {
            return None;
        }
        self.placing.borrow_mut().push(shape);
        let stated = walked
            .stated
            .iter()
            .map(|part| StatedAt {
                by: citing::system_member(&part.term, part.system, self.library)
                    .map_or(SuppliedBy::Unstated, |m| self.by(&m)),
                ..part.clone()
            })
            .collect();
        let place = |fact: &Node| match self.said(fact) {
            Some(SuppliedBy::Line(at)) => Some(at),
            _ => None,
        };
        let beside = Besides::of(&walked.shown, &place).map(Box::new);
        self.placing.borrow_mut().pop();
        Some(SaidOnceFact {
            stated,
            beside,
            ..walked.clone()
        })
    }
}

/// Whether `step` is read at a member of its claim's "for all"
/// (`CheckedTheorem::at_member`). An instantiation is where it reads a
/// letter its line binds at the claim's own (`open_at_claim`), which asks
/// only of the guard that letter's membership, so it is taken as read here.
pub(super) fn read_at_member(step: &Step, known: &Known, library: &Library) -> bool {
    if step.just.head.is(Method::Instantiate) {
        return true;
    }
    let claims: Option<Vec<Node>> = step
        .claim
        .sentences()
        .iter()
        .map(|s| known.read_as_written(s))
        .collect();
    claims.is_some_and(|claims| citing::at_a_member(step, &claims, library).is_some())
}

/// Whether `carrier`, a "for all x ∈ A, P(x)", and `member`, `t ∈ A`, give
/// `fact`, `P(t)`.
pub(super) fn for_all_carries(
    carrier: &Node,
    member: &Node,
    fact: &Node,
    reading: Reading<'_>,
) -> bool {
    let none = IndexMap::new();
    let ctx = reading.ctx;
    let same = |a: &Node, b: &Node| alike(a, b, reading, &none, &none);
    let ([x, domain, body], [t, within]) = (carrier.children(), member.children())
    else {
        return false;
    };
    if carrier.notation() != FOR_ALL
        || member.notation() != MEMBERSHIP
        || !same(domain, within)
    {
        return false;
    }
    let mut at = Binding::new();
    at.insert(Symbol::of(&x.text()), t.clone());
    same(&substitute_apart(body, &at, ctx), fact)
}

/// The membership `subset`, `A ⊆ B` in either form (`library::part_pair`),
/// carries to `fact`, `t ∈ B`: `t ∈ A`. None where `subset` is no subset or
/// `fact` no membership.
pub(super) fn subset_member(subset: &Node, fact: &Node, ctx: &Context) -> Option<Node> {
    let SetPart { small, .. } = super::super::library::part_pair(subset, ctx)?;
    match (fact.notation(), fact.children()) {
        (MEMBERSHIP, [point, _]) => {
            Some(fact.with_children(vec![point.clone(), small]))
        }
        _ => None,
    }
}

/// Whether `subset`, `A ⊆ B` in either form (`library::part_pair`), and
/// `member`, `k ∈ A`, give `fact`, `k ∈ B`.
pub(super) fn subset_carries(
    subset: &Node,
    member: &Node,
    fact: &Node,
    reading: Reading<'_>,
) -> bool {
    let none = IndexMap::new();
    let same = |a: &Node, b: &Node| alike(a, b, reading, &none, &none);
    let Some(SetPart { small, big }) =
        super::super::library::part_pair(subset, reading.ctx)
    else {
        return false;
    };
    match (member.children(), fact.children()) {
        ([point, within], [value, wider]) => {
            member.notation() == MEMBERSHIP
                && fact.notation() == MEMBERSHIP
                && same(within, &small)
                && same(wider, &big)
                && same(point, value)
        }
        _ => false,
    }
}

/// What `taken` concludes, each sentence counted across the item's groups,
/// `before` being the sentences of the groups ahead of the one it takes.
pub(super) fn across_groups(taken: &Taken, before: usize) -> Vec<Concluded> {
    taken
        .concluded
        .iter()
        .map(|c| Concluded {
            sentence: before + c.sentence,
            ..*c
        })
        .collect()
}

/// What a step citing an item, other than to obtain, makes each of its
/// letters, as the matcher reads the citation (`taken`): the values it
/// writes and what its claim and lines fix. None where the step cites no
/// item, or no group of it concludes the claim.
pub fn bound_there(step: &Step, library: &Library, known: &Known) -> Option<Binding> {
    if step.just.head.is(Method::Obtain) {
        return None;
    }
    step.just.cited_item()?;
    let read = searched(step, Search::Takes, known, library)?;
    let Built(taken) = &*read else {
        return None;
    };
    Some(taken.binding.clone())
}

/// The hypotheses of the item a step cites that nothing it names supplies,
/// or None where they are supplied or the step cites no item.
pub(super) fn unsupplied(
    step: &Step,
    known: &Known,
    library: &Library,
) -> Option<Vec<String>> {
    let item = step.just.cited_item()?;
    // A pointer that resolves to nothing is `check_citations`'s.
    let groups = library.groups(&step.just.item(&item))?;
    let parts = known.parts(step, library);
    let takes = !searched(step, Search::Takes, known, library)?.is_declined();
    let alone = || searched(step, Search::Alone, known, library);
    missing_hypotheses(&groups, &parts, takes, &alone, library)
}

/// The hypotheses of an item that a citation's facts do not supply, as the
/// item writes them; None where every one is supplied, or where a group of
/// the item asks for nothing. A step's citation and a requires line's are
/// asked the same way. `takes` is whether a group covers the claim
/// (`Search::Takes`), and `alone` the group whose conclusions alone do
/// (`Search::Alone`), asked only where it is wanted.
pub(super) fn missing_hypotheses(
    groups: &[Group],
    parts: &Parts,
    takes: bool,
    alone: &dyn Fn() -> Option<Arc<Route<Taken>>>,
    library: &Library,
) -> Option<Vec<String>> {
    // The hypotheses are supplied under the binding the claim fixes as well,
    // where a property is fixed only by what it is said of in the claim:
    // count-step's P(k + 1) is `a(k + 1) = 0` because the claim counts the i
    // with a(i) = 0. A group the citation takes has them supplied.
    if !parts.claims.is_empty() && takes {
        return None;
    }
    // Where the claim is what a group concludes, the hypotheses missing are
    // those of that group nothing supplies under what the claim fixes, and
    // not every hypothesis it has: floor-between's x ∈ ℝ at x := A + N is
    // said once, and only k ∈ ℤ at k := ⌊A⌋ + N is not supplied.
    let alone = (!parts.claims.is_empty()).then(alone).flatten();
    if let Some(Built(alone)) = alone.as_deref() {
        // Each is said at what the claim fixes, in the page's notation, so
        // that `P or Q` with P := 2 = P reads `2 = P or Q` and does not
        // seem to name the proof's own P; and at what the citation writes,
        // which fixes a letter the conclusion does not hold: c := m.
        let mut fixed = parts.seed.clone();
        for (name, value) in &alone.binding {
            fixed.insert(*name, value.clone());
        }
        // Each is asked of the facts at that same binding: a letter left free
        // would let `c ∈ D` at c := t, D := A meet any membership, 1 ∈ ℕ,
        // and `r > 0` at r := 1 meet no fact though 1 > 0 is said once.
        let group = &groups[alone.group];
        let unmet: Vec<String> = group
            .asked()
            .filter(|tree| !supplied_alone(tree, group, parts, &fixed, library))
            .map(|tree| library.env.g.print(&filled(tree, &fixed, &library.ctx)))
            .collect();
        if !unmet.is_empty() {
            return Some(unmet);
        }
    }
    let mut missing = None;
    for group in groups.iter() {
        if group.wants.is_empty() {
            return None;
        }
        let trees: Vec<Node> = group.asked().cloned().collect();
        let variables = group.letters(&trees);
        // Where a binder applies a function or a property to what it binds,
        // that is what decides it, here as in the conclusion.
        let mut sites = Sites::new();
        for t in &trees {
            binding_sites(t, &library.ctx, &[], &mut sites);
        }
        if supply(
            &trees,
            &parts.facts,
            &parts.seed,
            &variables,
            &parts.cite(library),
            &sites,
            false,
        )
        .is_some()
        {
            return None;
        }
        // Each under what the citation writes for its letters: `c := m`
        // shows gcd(m, 3), not the item's gcd(c, 3). Those the facts supply
        // one at a time are left out, as 2 ∈ ℤ at d := 2 is, which is said
        // once; where every one is supplied alone and not all together, all
        // are named.
        let print = |tree: &Node| {
            library
                .env
                .g
                .print(&filled(tree, &parts.seed, &library.ctx))
        };
        let unmet: Vec<String> = trees
            .iter()
            .filter(|tree| !supplied_alone(tree, group, parts, &parts.seed, library))
            .map(print)
            .collect();
        missing = Some(if unmet.is_empty() {
            trees.iter().map(print).collect()
        } else {
            unmet
        });
    }
    missing
}

/// The search `how` of the item a step cites, over the step's parts, made
/// once however many checks ask it (`Known::searches`). None where the step
/// cites no item or the item has no groups, which `check_citations`
/// reports.
pub fn searched(
    step: &Step,
    how: Search,
    known: &Known,
    library: &Library,
) -> Option<Arc<Route<Taken>>> {
    let item = step.just.item(&step.just.cited_item()?);
    let groups = library.groups(&item)?;
    let parts = known.parts(step, library);
    let key = (
        Arc::as_ptr(&parts) as usize,
        Arc::as_ptr(&groups) as usize,
        how,
    );
    let made = known.searches.get_or_make(&key, || {
        Arc::new(match how {
            Search::Takes => taken(
                &groups,
                &parts.claims,
                &parts.facts,
                &parts.seed,
                &parts.cite(library),
            ),
            Search::Obtains => obtained(
                &groups,
                &parts.facts,
                &parts.claims,
                &step.just.obtained,
                &parts.seed,
                &parts.cite(library),
            ),
            Search::Alone => concluded_alone(&groups, &parts, library),
        })
    });
    Some(made)
}

/// `searched` for what the step's method reads: an obtain obtains, and
/// every other citation takes.
pub(super) fn search_of(step: &Step) -> Search {
    if step.just.head.is(Method::Obtain) {
        Search::Obtains
    } else {
        Search::Takes
    }
}

/// The group whose conclusion the claim is, read from the claim and the
/// values the citation gives, with what that fixes; its hypotheses are not
/// asked. Declined where no conclusion of the item is the claim.
pub(super) fn concluded_alone(
    groups: &[Group],
    parts: &Parts,
    library: &Library,
) -> Route<Taken> {
    let gives_only: Vec<Group> = groups
        .iter()
        .map(|g| Group {
            wants: Vec::new(),
            gives: g.gives.clone(),
            functions: g.functions.clone(),
            identities: g.identities.clone(),
            defines: g.defines,
        })
        .collect();
    taken(
        &gives_only,
        &parts.claims,
        &parts.facts,
        &parts.seed,
        &parts.cite(library),
    )
}

/// Whether the citation's facts supply one hypothesis on its own, under the
/// binding the claim fixed.
pub(super) fn supplied_alone(
    want: &Node,
    group: &Group,
    parts: &Parts,
    binding: &Binding,
    library: &Library,
) -> bool {
    let trees = [want.clone()];
    let variables = group.letters(&trees);
    let mut sites = Sites::new();
    binding_sites(want, &library.ctx, &[], &mut sites);
    supply(
        &trees,
        &parts.facts,
        binding,
        &variables,
        &parts.cite(library),
        &sites,
        false,
    )
    .is_some()
}

/// Every way the step's facts supply the hypotheses of the item it cites, as
/// the facts each way uses; None where that cannot be said, because the step
/// cites nothing that has hypotheses to supply.
///
/// This is `unsupplied` searched to the end rather than to the first way, by
/// both of its routes: the claim taking a group of the item, and a search
/// with nothing fixed. A way is the facts it took, each once, though a fact
/// the binding has pinned may supply two hypotheses.
pub(super) fn ways_supplied(
    step: &Step,
    known: &Known,
    library: &Library,
) -> Option<Vec<Vec<Node>>> {
    let item = step.just.cited_item()?;
    let groups = library.groups(&step.just.item(&item))?;
    let parts = known.parts(step, library);
    let mut out: Vec<Vec<Node>> = Vec::new();
    let took = |path: &[usize]| -> Vec<Node> {
        let distinct: BTreeSet<usize> = path.iter().copied().collect();
        distinct
            .into_iter()
            .map(|i| parts.facts[i].clone())
            .collect()
    };
    // A step whose claim the item concludes is supplied by the ways that
    // conclude it: the item's letters are what matching its conclusion
    // against the claim fixes, and its hypotheses are supplied under that.
    // Its hypotheses searched alone would bind the letters to anything the
    // facts hold, which is not what the step does and, with few pairs
    // written, is a search over every arrangement of the facts. An `obtain`
    // claims the body of what the item concludes, not the conclusion, and
    // is supplied by its hypotheses alone.
    if !parts.claims.is_empty() && !step.just.head.is(Method::Obtain) {
        taken_ways(
            &groups,
            &parts.claims,
            &parts.facts,
            &parts.seed,
            &parts.cite(library),
            &mut |path| out.push(took(path)),
        );
        return Some(out);
    }
    for group in groups.iter() {
        if group.wants.is_empty() {
            return None;
        }
        let trees: Vec<Node> = group.asked().cloned().collect();
        let variables = group.letters(&trees);
        let mut sites = Sites::new();
        for t in &trees {
            binding_sites(t, &library.ctx, &[], &mut sites);
        }
        let mut record = |path: &[usize], _: &Binding| out.push(took(path));
        let mut ways = Ways {
            path: Vec::new(),
            found: &mut record,
        };
        let mut used = vec![false; parts.facts.len()];
        let _ = search(
            &trees,
            &parts.facts,
            &mut used,
            &parts.seed,
            &variables,
            &parts.cite(library),
            &sites,
            false,
            false,
            Some(&mut ways),
        );
    }
    Some(out)
}

/// The two lists say the same things in the same order, facts being the
/// same when they are spelt the same.
pub(super) fn lists_spelt_alike(one: &[Node], other: &[Node]) -> bool {
    one.len() == other.len() && one.iter().zip(other).all(|(a, b)| a.spelt_alike(b))
}

/// Every fact of `some` is among `all`, as many times as it is in `some`,
/// facts being the same when they are spelt the same.
pub(super) fn within(some: &[Node], all: &[Node]) -> bool {
    let mut left: FxIndexMap<ByShape, usize> = FxIndexMap::default();
    for f in all {
        *left.entry(f.by_shape()).or_default() += 1;
    }
    some.iter().all(|f| match left.get_mut(&f.by_shape()) {
        Some(n) if *n > 0 => {
            *n -= 1;
            true
        }
        _ => false,
    })
}

/// A citation supplies the hypotheses of what it cites.
///
/// They come from the lines named in `from` and from the `requires` lines,
/// each of which states one fact. A cited line supplies every sentence of
/// its claim, because a claim of several sentences is their conjunction.
///
/// The item is read as a pattern and the facts are ground, so a citation
/// that writes no instantiation is checked the same way as one that does.
/// Where an instantiation is written it seeds the binding, which makes it
/// checked rather than taken on trust.
pub fn check_hypotheses(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    for step in &thm.steps {
        if let Some(missing) = unsupplied(step, known, library) {
            let them = if missing.len() == 1 { "it" } else { "them" };
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} cites {}, which asks for {}, and what it cites does not supply {them}",
                    step.called(),
                    step.just.cited_item().unwrap_or_default(),
                    missing.join("; ")
                ),
            );
        }
        // A restate carries no requires line (`SYNTAX.md`, `restate`), so it
        // reads a map at a value only where the line it names, or the page
        // once, says the value is in the domain; a step that needs a line
        // saying so is an algebra step.
        let restates = step.just.head.is(Method::Restate);
        for asked in map_domains_unsaid(step, known, library) {
            let said = match restates {
                true => format!(
                    "{} reads a map at a value, which asks for {}, and nothing the step names says it; a restate carries no requires line, so it is an algebra step, with a requires line saying it",
                    step.called(),
                    known.print(&asked)
                ),
                false => format!(
                    "{} reads a map at a value, which asks for {}, and nothing the step names says it; a requires line says it",
                    step.called(),
                    known.print(&asked)
                ),
            };
            report.say(&thm.path, step.just.line, said);
        }
        for asked in map_types_unsaid(step, known, library) {
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} cites {}, which asks for {}, and nothing the step names says it; a requires line says it",
                    step.called(),
                    step.just.cited_item().unwrap_or_default(),
                    known.print(&asked)
                ),
            );
        }
    }
}

/// What a map read at a value asks: that the value is in the map's domain,
/// where the step's claim or a line it cites applies a map, as the rule is
/// the map's value only there (`SYNTAX.md`, a map). A value holding a letter
/// a binder around it binds is said of every member, and asks nothing of
/// one. Each membership asked and not among the step's facts, those the
/// page says once included.
pub fn map_domains_unsaid(step: &Step, known: &Known, library: &Library) -> Vec<Node> {
    let MapsAsked { member, asked } = maps_asked(step, known, library);
    if asked.is_empty() {
        return Vec::new();
    }
    let parts = known.parts(step, library);
    let mut seen: FxIndexSet<ByShape> = FxIndexSet::default();
    asked
        .into_iter()
        .filter(|a| !parts.facts.iter().chain(&member).any(|f| known.alike(f, a)))
        .filter(|a| seen.insert(a.by_shape()))
        .collect()
}

/// What the maps a step applies ask (`maps_asked`): each `value ∈ domain`,
/// and the membership of the member a claim said of every member gives,
/// which the step holds.
pub(super) struct MapsAsked {
    pub(super) member: Option<Node>,
    pub(super) asked: Vec<Node>,
}

/// Each `value ∈ domain` the maps `step` applies ask, in its claim and the
/// lines it cites, a name the step cites a define of read as the map it
/// names, with the member its claim's "for all" gives (`MapsAsked`). In
/// the claim, a map's define the step does not cite is read too
/// (`with_maps`); a line it cites was asked that where it was written.
pub(super) fn maps_asked(step: &Step, known: &Known, library: &Library) -> MapsAsked {
    // A claim said of every member is read at the member, whose letter
    // the step's own: g(x) in "for all x ∈ (a, b), g(x) = f(x)" asks that
    // x be in g's domain, as the step's block would.
    let mut member: Option<Node> = None;
    let claimed: Option<Node> = known.whole_as_written(&step.claim).map(|claim| {
        match claimed_member(&claim, library.env.g) {
            Some(citing::ReadAtMember { member: at, body }) => {
                member = Some(at.clone());
                body
            }
            None => claim,
        }
    });
    let scope = known.scope(step);
    let cited = known.citing_step(step);
    let mut cited_lines: Vec<Node> = Vec::new();
    for r in &step.just.refs {
        if let Some(stated) = scope.get(r) {
            cited_lines.extend(known.says(stated).iter().map(|s| s.written.clone()));
        }
    }
    // A name the step cites a define of is the map it names, g(x) with
    // g := (t ∈ [a, b] ↦ f(t)) a map read at x.
    let mut asked: Vec<Node> = Vec::new();
    // A claim saying again what lines already say asked its maps' domains
    // where those lines were written (`says_again`).
    if let Some(claim) = claimed.as_ref().filter(|_| !says_again(step)) {
        let node = expand(claim, &with_maps(&cited, known));
        maps_applied(&node, &mut Vec::new(), library, &mut asked);
    }
    for node in &cited_lines {
        let node = expand(node, &cited);
        maps_applied(&node, &mut Vec::new(), library, &mut asked);
    }
    MapsAsked { member, asked }
}

/// `cited`, the defines a step cites, with every define in scope that names
/// a map: a map written at a value, p(n) with p := (t ∈ ℕ ↦ t + 1), is read
/// at n whether or not the step cites p's define, as a function's define
/// written is (`SYNTAX.md`, a define written).
fn with_maps(cited: &Definitions, known: &Known) -> Definitions {
    let labels: Vec<String> = proof::in_scope(known.thm, known.env.scopes)
        .into_iter()
        .filter_map(|s| s.label)
        .collect();
    let mut out = cited.clone();
    for (name, defined) in known.citing(&labels).iter() {
        let is_map =
            matches!(defined, matching::Defined::Term(node) if node.notation() == MAP);
        if is_map && !out.contains_key(name) {
            out.insert(name.clone(), defined.clone());
        }
    }
    out
}

/// Each `value ∈ domain` a map applied in `node` asks, where the value holds
/// no letter of `bound`, the letters the binders around it hold.
pub(super) fn maps_applied(
    node: &Node,
    bound: &mut Vec<String>,
    library: &Library,
    out: &mut Vec<Node>,
) {
    for matching::MapArgument { value: at, domain } in matching::map_arguments(node) {
        if at.names().iter().all(|n| !bound.iter().any(|b| b == n)) {
            out.push(page::made(library.env.g, IN, vec![at, domain]));
        }
    }
    let held: Vec<String> = library
        .ctx
        .binders
        .get(&node.notation())
        .map(|b| {
            b.held_of(node)
                .into_iter()
                .filter_map(|at| node.children().get(at))
                .filter(|v| v.is_name())
                .map(|v| v.text().to_string())
                .collect()
        })
        .unwrap_or_default();
    let depth = bound.len();
    bound.extend(held);
    for child in node.children() {
        maps_applied(child, bound, library, out);
    }
    bound.truncate(depth);
}

/// The types an item's `let f : X → Y` lines ask of what a citation gives
/// its function letters, where it gives a map: the map is a function on the
/// domain it writes, said once, but what it sends each member to is the
/// step's to say, as `requires (the map sending y ∈ ℝ to y + 1) : ℝ → ℝ:
/// mun:function-into, from 1` does (`SYNTAX.md`, a map). A letter given as
/// a letter has its own type in scope, which the citation reads
/// (`typed_seed`). Each type asked and not among the step's lines.
pub(super) fn map_types_unsaid(
    step: &Step,
    known: &Known,
    library: &Library,
) -> Vec<Node> {
    let Some(item) = step.just.cited_item() else {
        return Vec::new();
    };
    let name = step.just.item(&item);
    let typed = library.function_types(&name);
    if typed.is_empty() {
        return Vec::new();
    }
    let parts = known.parts(step, library);
    // An obtain takes its item's letters by the "there is" it reads, not by a
    // conclusion it claims.
    let mut stands = parts.seed.clone();
    if let Some(Built(taken)) =
        searched(step, search_of(step), known, library).as_deref()
    {
        for (letter, value) in &taken.binding {
            stands.entry(*letter).or_insert_with(|| value.clone());
        }
    }
    // A map, or a derivative f′ or f^(n): a function with no type of its
    // own in scope. A rule a binder's letter fills is read otherwise.
    let typeless = |v: &Node| {
        v.notation() == MAP
            || matches!(&*v.notation_name(), "derivative" | "nth-derivative")
    };
    let given_a_map = |t: &Node| {
        t.children()
            .first()
            .and_then(|f| stands.get(&f.text()))
            .is_some_and(typeless)
    };
    typed
        .iter()
        .filter(|t| given_a_map(t))
        .map(|t| substitute_apart(t, &stands, &library.ctx))
        .filter(|asked| !parts.facts.iter().any(|f| known.alike(f, asked)))
        .collect()
}

/// A citation's claim is what the item concludes, under the binding its
/// hypotheses fixed.
pub fn check_conclusion(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    for step in &thm.steps {
        let just = &step.just;
        if !just.head.is_item() {
            continue;
        }
        let head = just.head.to_string();
        let Some(groups) = library.groups(&just.item(&head)) else {
            continue;
        };
        let parts = known.parts(step, library);
        if parts.claims.is_empty() {
            continue;
        }
        // A claim that is what the item concludes, where only a hypothesis
        // is not supplied, is said once, by `check_hypotheses`, which names
        // the hypothesis.
        let found =
            |how| searched(step, how, known, library).is_some_and(|r| !r.is_declined());
        let hypotheses_said =
            || found(Search::Alone) && unsupplied(step, known, library).is_some();
        if !found(Search::Takes) && !hypotheses_said() {
            // A claim that is the conclusion with an identity element dropped
            // from something not said to be a number is told that, and not
            // that it is something else.
            let unsaid = identities_unsaid(
                &groups,
                &parts.claims,
                &parts.facts,
                &parts.seed,
                &parts.cite(library),
            );
            // A claim the item concludes from a "there is" whose witness
            // nothing named puts in its set is told which membership.
            let witnesses = || {
                witnesses_unsaid(
                    &groups,
                    &parts.claims,
                    &parts.facts,
                    &parts.seed,
                    &parts.cite(library),
                )
            };
            // A claim a define's map gives at a point no line it cites puts
            // in the map's domain is told which membership.
            let points = || {
                points_unplaced(
                    &groups,
                    &parts.claims,
                    &parts.seed,
                    &parts.cite(library),
                )
            };
            let said = match unsaid.first() {
                Some(left) => format!(
                    "{} drops an identity element from what {head} concludes, and nothing says {} is a number; a requires line says it",
                    step.called(),
                    known.print(left)
                ),
                None => match witnesses().first() {
                    Some(member) => format!(
                        "{} reads what {head} concludes from a \"there is\", and nothing it names says {}",
                        step.called(),
                        known.print(member)
                    ),
                    None => match points().first() {
                        Some(member) => format!(
                            "{} reads the map {head} gives at a point, and nothing it cites says {}",
                            step.called(),
                            known.print(member)
                        ),
                        None => format!(
                            "{} claims something that {head} does not conclude",
                            step.called()
                        ),
                    },
                },
            };
            report.say(&thm.path, just.line, said);
        }
    }
}

/// Whether `fact`, which a letter's introduction `introduced` and a line the
/// step cites, `cited`, both give, is taken from the introduction: a
/// membership the page says once there, above the cited line. Of two lines
/// giving one membership the one standing first on the page gives it.
pub(super) fn stands_first(
    fact: &Node,
    introduced: &FirstAt,
    cited: &FirstAt,
    step: &Step,
    known: &Known,
) -> bool {
    said_once_membership(fact, introduced)
        && stands_before(known, step, introduced, cited)
}

/// Whether `fact`, where its introduction `at` gives it, is a membership the
/// page says once there (`SYNTAX.md`, a membership is said once): the
/// letter's in the set its line names, or in a number system holding that
/// one, the system a range puts it in among them. A bound or another fact a
/// `let` implies, 1 ≤ k of `let k ∈ ℕ`, is not, and is cited; nor is Y ∈
/// 𝒫A of a line that says Y ⊆ A, which writes no membership.
fn said_once_membership(fact: &Node, at: &FirstAt) -> bool {
    let said = match at.implied {
        None => at.written.notation() == MEMBERSHIP,
        Some(Implication::WiderSystem | Implication::RangeSystem { .. }) => true,
        Some(_) => false,
    };
    fact.notation() == MEMBERSHIP && said
}

/// Whether the line `a` places a fact on stands above the line `b` does, on
/// the page of `step`'s theorem; false where either is not found.
fn stands_before(known: &Known, step: &Step, a: &FirstAt, b: &FirstAt) -> bool {
    let scope = known.scope(step);
    let page = |at: &FirstAt| scope.get(&at.line).and_then(|s| s.line());
    match (page(a), page(b)) {
        (Some(a), Some(b)) => a < b,
        _ => false,
    }
}
