//! Whether a citation's claim is what the item it cites concludes.

use std::collections::BTreeSet;
use std::slice;

use crate::formula::page::conjoined;
use crate::formula::{walk, ByShape, Node};
use indexmap::IndexMap;

use super::parts::BoundLevel;
use crate::matching::{
    alike, alike_top, binding_sites, identities_dropped, match_every_way, match_tree,
    property_said, put_everywhere, substitute_apart, Binding, FxIndexSet, Reading,
};
use crate::notations::{PROPERTY_OF, THERE_IS, THERE_IS_GROUP};
use crate::outcome::{Built, Route};

use super::asked::filled;
use super::library::{conjuncts, either_way, readings, Cite, Group, Library, Way};
use super::once::{a_number, Introduced};
use super::parts::bound_in;
use super::supply::{
    body_reading, parts_alike, search, supplier, supply, unwitnessed, written_alike,
    ExistsLetter, Sites, Ways,
};
use crate::matching;
use crate::notations::NUMBER_SYSTEMS;

/// Every sentence of the claim takes a reading of the conclusion, and what
/// those readings ask for is then supplied by the facts: the binding they
/// were supplied under, or None where no reading is.
///
/// It backtracks, because a sentence can fit a reading whose requirement
/// the step does not meet while another reading's it does.
///
/// Given `ways`, it does not stop at the first way that works: every way of
/// supplying what a reading asks first is followed, as well as the first,
/// and each complete way is handed to `ways.found` with the facts it took,
/// those taken first included; it gives back None having tried everything.
///
/// `chosen` holds, sentence by sentence, the candidate each sentence of the
/// claim took, for the way it gives back. `as_written`, which says of each
/// candidate whether it is its conjunct turned round, takes only a
/// candidate that is not, met by the claim spelt alike, and facts that
/// state the hypotheses as written (`search`).
#[allow(clippy::too_many_arguments)]
fn take(
    claims: &[Node],
    candidates: &[(Node, Vec<Node>)],
    binding: &Binding,
    used: &[Node],
    need: &[Node],
    given: &[Node],
    variables: &BTreeSet<String>,
    free: &BTreeSet<String>,
    library: &Cite,
    sites: &Sites,
    as_written: Option<&[bool]>,
    mut ways: Option<&mut Ways>,
    chosen: &mut Vec<usize>,
) -> Option<Binding> {
    let Some((claim, later)) = claims.split_first() else {
        let mut all = need.to_vec();
        all.extend(used.iter().cloned());
        let mut marks = vec![false; given.len()];
        return search(
            &all,
            given,
            &mut marks,
            binding,
            variables,
            library,
            sites,
            true,
            as_written.is_some(),
            ways,
        );
    };
    for (taking, (cand, first)) in candidates.iter().enumerate() {
        if as_written.is_some_and(|turned| turned[taking]) {
            continue;
        }
        // What a property stands for is decided inside the braces, so a
        // requirement holding them is matched before the claim that uses it;
        // where the claim holds them itself, `t ∈ {2n : n ∈ ℤ}` for set-image,
        // the claim decides it, and the requirement is supplied after, a
        // "there is" from a line saying its body at a value as any is.
        let holds = |x: &[Node]| walk(x).iter().any(|y| sites.contains(&y.id()));
        let starts: Vec<Start> = if holds(first) && !holds(slice::from_ref(cand)) {
            supplied_first(first, given, binding, variables, library, sites)
        } else {
            vec![Start {
                path: Vec::new(),
                binding: binding.clone(),
            }]
        };
        // The claim is fitted every way it fits, so that the facts decide
        // which way it is the conclusion (`claim_matched`). Where it fits no
        // way as the binding stands, what the reading asks first is supplied
        // first and the claim fitted under that: a claim that drops an
        // identity element, "4 divides a" for congruent-mod's "n divides
        // a − b", is the conclusion only once a line saying a ≡ 0 (mod 4)
        // has put b at 0 (`SYNTAX.md`, "An identity element goes without
        // saying"). The element is the line's, never supposed.
        let fitted = |starts: &[Start]| -> Vec<(usize, Binding)> {
            starts
                .iter()
                .enumerate()
                .flat_map(|(i, s)| {
                    claim_matched(cand, claim, &s.binding, variables, sites, library)
                        .into_iter()
                        .map(move |found| (i, found))
                })
                .collect()
        };
        let mut found_ways = fitted(&starts);
        let mut starts = starts;
        if found_ways.is_empty()
            && !first.is_empty()
            && starts.len() == 1
            && starts[0].path.is_empty()
        {
            starts = supplied_first(first, given, binding, variables, library, sites);
            found_ways = fitted(&starts);
        }
        let tries: Vec<(&Start, Binding)> = found_ways
            .into_iter()
            .map(|(i, b)| (&starts[i], b))
            .collect();
        for (start, found) in tries {
            if !identities_on_numbers(cand, claim, &found, given, library) {
                continue;
            }
            // Read as written, the claim is the conclusion at the binding,
            // spelt alike: not turned, its places not swapped.
            if as_written.is_some() && !written_alike(cand, claim, &found, library) {
                continue;
            }
            // A part of a set the claim writes as the conclusion does.
            if !parts_alike(cand, claim, &found, library) {
                continue;
            }
            // A letter the item binds, the k of Σ(k = a to b), is matched
            // afresh in each hypothesis, which may say the same over another
            // letter (`METAMATH.md`), as `Taken::of` keeps only the free.
            let mut found = found;
            found.retain(|name, _| free.contains(name.as_str()));
            let seen: FxIndexSet<ByShape> = used.iter().map(Node::by_shape).collect();
            let mut more = used.to_vec();
            more.extend(
                first
                    .iter()
                    .filter(|f| !seen.contains(&f.by_shape()))
                    .cloned(),
            );
            let at = ways.as_deref().map_or(0, |w| w.path.len());
            if let Some(w) = ways.as_deref_mut() {
                w.path.extend(&start.path);
            }
            chosen.push(taking);
            let done = take(
                later,
                candidates,
                &found,
                &more,
                need,
                given,
                variables,
                free,
                library,
                sites,
                as_written,
                ways.as_deref_mut(),
                chosen,
            );
            if let Some(w) = ways.as_deref_mut() {
                w.path.truncate(at);
            }
            if done.is_some() {
                return done;
            }
            chosen.pop();
        }
    }
    None
}

/// Every binding under which one conjunct of the claim is the candidate, a
/// conjunct of the item's conclusion; none where it is not.
///
/// Every way and not the first, since the claim may fit more than one way
/// and the facts decide which: "S, R, T are collinear" fits "T, R, S" with
/// T := S as well as with T := T, and `{a, b} ⊆ S` fits `{v, w} ⊆ S` with
/// a := v and with a := w.
///
/// A candidate applying a property the binding already holds, `P(u)` with P
/// decided inside the braces, says the property's body, and where that body
/// is a conjunction the claim may take any conjunct of it, as it may of a
/// conclusion written out: `k ∈ T` from `u ∈ {S ⊆ X : k ∈ S and …}`.
fn claim_matched(
    cand: &Node,
    claim: &Node,
    binding: &Binding,
    variables: &BTreeSet<String>,
    sites: &Sites,
    library: &Cite,
) -> Vec<Binding> {
    let ctx = library.reading();
    let found = match_every_way(cand, claim, binding, variables, sites, ctx);
    if !found.is_empty() {
        return found;
    }
    let Some(said) = property_said(cand, binding, variables, &ctx) else {
        return Vec::new();
    };
    let parts = conjuncts(&said, library);
    if parts.len() < 2 {
        return Vec::new();
    }
    // The body is the citing page's, and its letters are the page's even
    // where one is spelt as a letter of the item: only the item's letters
    // the property is applied to are matched. The page's X in `X ∈ S`, with
    // the item's X bound to {1, …, X}, is the page's X.
    let applied_to: BTreeSet<String> = cand.children()[1]
        .names()
        .into_iter()
        .filter(|n| variables.contains(n))
        .collect();
    parts
        .iter()
        .flat_map(|part| match_every_way(part, claim, binding, &applied_to, sites, ctx))
        .collect()
}

/// Whether every identity element the match of `cand` against `claim`
/// dropped leaves a number by what the facts say, a membership the page
/// says once among them (`said_once`): an identity law holds of a number,
/// and that is a `requires` line where the page does not say it once
/// (`SYNTAX.md`, "An identity element goes without saying").
fn identities_on_numbers(
    cand: &Node,
    claim: &Node,
    binding: &Binding,
    given: &[Node],
    library: &Cite,
) -> bool {
    unnumbered(cand, claim, binding, given, library).is_empty()
}

/// What an identity element the match of `cand` against `claim` dropped
/// leaves, where the facts do not say it is a number.
fn unnumbered(
    cand: &Node,
    claim: &Node,
    binding: &Binding,
    given: &[Node],
    library: &Cite,
) -> Vec<Node> {
    let ctx = library.reading();
    let instance = filled(cand, binding, &ctx);
    let dropped = identities_dropped(&instance, claim, &ctx);
    not_numbers(dropped, &instance, claim, given, library)
}

/// Of what dropping identity elements left, `dropped`, those the facts do
/// not say are numbers, with the letters `instance` and `claim` bind.
pub fn not_numbers(
    dropped: Vec<Node>,
    instance: &Node,
    claim: &Node,
    given: &[Node],
    library: &Cite,
) -> Vec<Node> {
    let ctx = library.reading();
    if dropped.is_empty() {
        return dropped;
    }
    // A letter the claim or the instance binds over a set of numbers, for
    // all of it or for some, is said to be in its number system by its
    // binder, as a `let` over that set says it (`set_system`): x of "for
    // all x ∈ ℝ ∖ {0}" is in ℝ. What is left is spelt in the instance's
    // letters where the two bind different ones.
    let mut letters = Introduced::new();
    for fact in given {
        if let Some((letter, system)) = super::once::introduction(fact, &letters) {
            letters.insert(letter, system);
        }
    }
    let mut bound = Introduced::new();
    for node in claim.walk().into_iter().chain(instance.walk()) {
        if let [name, set, _] = node.children() {
            let binds = library.ctx.existences.contains(&node.notation())
                || library.every.contains(&node.notation());
            if binds && name.is_name() {
                if let Some(system) = super::once::set_system(set, &letters) {
                    bound.insert(name.text().to_string(), system);
                }
            }
        }
    }
    dropped
        .into_iter()
        .filter(|left| {
            !a_number(left, given, &bound, library.library)
                && !given.iter().any(|f| {
                    library.members.contains(&f.notation())
                        && matches!(f.children(), [term, set]
                            if set.notation() == NUMBER_SYSTEMS
                                && alike(term, left, ctx, &IndexMap::new(), &IndexMap::new()))
                })
        })
        .collect()
}

/// What a `substitute` leaves unsaid to be a number: where `aim` is reached
/// from one of `starts` only by putting the equation `left = right` in at
/// every place and dropping an identity element that makes (`matching::
/// substituted_in`), what each dropped element leaves and `facts` do not
/// say is a number (`SYNTAX.md`, "An identity element goes without saying":
/// a substitute and the line it makes). Empty where the claim is reached
/// with nothing dropped, or not reached at all, which the step's own check
/// reports.
pub fn substitution_unsaid(
    starts: &[Node],
    aim: &Node,
    left: &Node,
    right: &Node,
    facts: &[Node],
    library: &Cite,
) -> Vec<Node> {
    let ctx = library.reading();
    // Each read in the standard spelling, as whether the substitution holds
    // was decided (`Known::substituted`): ε > |x| is |x| < ε.
    let s = |n: &Node| matching::standard(n, &ctx);
    let (aim, left, right) = (&s(aim), &s(left), &s(right));
    let starts: Vec<Node> = starts.iter().map(s).collect();
    // What dropping an element leaves is asked first, wherever in the term
    // the element stands: C(m, k)·1·1^k is C(m, k)·1^k only where C(m, k)
    // is a number, and a fit at some places would pass over that.
    for start in &starts {
        for (was, now) in [(left, right), (right, left)] {
            let made = put_everywhere(start, was, now, &ctx);
            if alike(&made, aim, ctx, &IndexMap::new(), &IndexMap::new()) {
                let left_over = unnumbered(&made, aim, &Binding::new(), facts, library);
                if !left_over.is_empty() {
                    return left_over;
                }
                // A place the side stands at only once an identity element
                // is dropped, Σ + 0 for Σ, drops it there, before the putting.
                let at_sites = if dropped_at_sites(start, was, ctx) {
                    vec![now.clone()]
                } else {
                    Vec::new()
                };
                let left_over = not_numbers(at_sites, start, aim, facts, library);
                if !left_over.is_empty() {
                    return left_over;
                }
            }
        }
    }
    Vec::new()
}

/// Whether a place in `start` that `was` stands at, as `put_everywhere`
/// finds the places, is `was` only once an identity element is dropped:
/// what is put there is then what is left of the place.
fn dropped_at_sites(start: &Node, was: &Node, ctx: Reading<'_>) -> bool {
    // A place written as `was` is written is the place itself, and drops
    // nothing (`matching::put_places`).
    if start.spelt_alike(was) {
        return false;
    }
    let inside = |c: &Node| matching::put_places(c, was, was, &ctx).is_some();
    if start.children().iter().any(inside) {
        return start
            .children()
            .iter()
            .any(|c| dropped_at_sites(c, was, ctx));
    }
    alike_top(start, was, ctx) && !identities_dropped(start, was, &ctx).is_empty()
}

/// What a calculation link leaves unsaid to be a number, where it is what
/// one of `says`, the sentences of the line it cites, says only once an
/// identity element is dropped: each dropped element's leftover that
/// `facts` do not say is a number. A link has no requires line, so a drop
/// from what the page does not say once is a step of its own (`SYNTAX.md`,
/// "An identity element goes without saying"). Empty where a sentence is
/// the link as written, or none is the link at all.
pub fn link_unsaid(
    link: &Node,
    says: &[Node],
    facts: &[Node],
    library: &Cite,
) -> Vec<Node> {
    let ctx = library.reading();
    let none = IndexMap::new();
    // A line saying the link as it stands, or the other way round, drops
    // nothing: `t + 0 = t` is `t = t + 0` read from its right.
    let as_it_stands = |s: &Node| {
        identities_dropped(s, link, &ctx).is_empty()
            && alike(s, link, ctx, &none, &none)
    };
    if says
        .iter()
        .flat_map(|s| either_way(s, library))
        .any(|s| as_it_stands(&s))
    {
        return Vec::new();
    }
    for said in says {
        if alike(said, link, ctx, &none, &none) {
            return unnumbered(said, link, &Binding::new(), facts, library);
        }
    }
    Vec::new()
}

/// What a claim the item concludes once its identity elements are dropped
/// leaves unsaid to be a number, where that is why no group takes it: each
/// claim matched against each conclusion the groups offer under the seed,
/// and what the first match that drops an element leaves and the facts do
/// not say is a number. Empty where no match drops one.
pub fn identities_unsaid(
    groups: &[Group],
    claims: &[Node],
    facts: &[Node],
    seed: &Binding,
    library: &Cite,
) -> Vec<Node> {
    each_match(groups, claims, seed, library, &mut |at| {
        unnumbered(at.candidate, at.claim, &at.found, facts, library)
    })
}

/// A claim matched against a conclusion an item offers (`each_match`).
struct Matched<'m> {
    offer: &'m Offer,
    /// The conclusion, as one candidate of the offer.
    candidate: &'m Node,
    /// What the reading of the conclusion asks first.
    first: &'m [Node],
    /// Which way the conclusion is read.
    way: Way,
    claim: &'m Node,
    found: Binding,
}

/// Each claim matched against each conclusion the groups offer under the
/// seed, and the first thing `left` finds left unsaid at a match; empty
/// where it finds nothing at any.
fn each_match(
    groups: &[Group],
    claims: &[Node],
    seed: &Binding,
    library: &Cite,
    left: &mut dyn FnMut(Matched) -> Vec<Node>,
) -> Vec<Node> {
    let (whole, split) = (whole_claim(claims, library), split_claims(claims, library));
    for of in groups {
        let offer = Offer::of(of, library);
        for claim in offer.claims_read(&whole, &split) {
            for ((candidate, first), &way) in offer.candidates.iter().zip(&offer.ways) {
                let Some(found) = match_tree(
                    candidate,
                    claim,
                    seed,
                    &offer.variables,
                    &offer.sites,
                    &library.ctx,
                ) else {
                    continue;
                };
                let unsaid = left(Matched {
                    offer: &offer,
                    candidate,
                    first,
                    way,
                    claim,
                    found,
                });
                if !unsaid.is_empty() {
                    return unsaid;
                }
            }
        }
    }
    Vec::new()
}

/// What a claim the item concludes from a "there is" leaves unsaid of the
/// witness, where that is why no group takes it: each claim matched against
/// each conclusion the groups offer under the seed, the "there is" its
/// reading asks first matched by its body against each fact, as `supply`
/// matches it, and the witness's membership of its set where no fact says
/// it (`unwitnessed`), `m² ∈ ℤ` for `3 divides p² + q²` from `p² + q² =
/// 3m²`. Empty where no such reading leaves one.
pub fn witnesses_unsaid(
    groups: &[Group],
    claims: &[Node],
    facts: &[Node],
    seed: &Binding,
    library: &Cite,
) -> Vec<Node> {
    each_match(groups, claims, seed, library, &mut |at| {
        let sites = &at.offer.sites;
        for exists in at.first {
            if !library.ctx.existences.contains(&exists.notation()) {
                continue;
            }
            let read = body_reading(exists, &at.found, &at.offer.variables, library);
            for fact in facts {
                let Some(got) = match_tree(
                    read.body,
                    fact,
                    &read.inside,
                    &read.seen,
                    sites,
                    &library.ctx,
                ) else {
                    continue;
                };
                let unsaid: Vec<Node> =
                    unwitnessed(exists, &got, facts, &read.seen, library, sites)
                        .into_iter()
                        .filter_map(|ExistsLetter { name, domain }| {
                            let value = got.get(&name.text())?;
                            let set = substitute_apart(domain, &got, &library.ctx);
                            Some(bound_in(value, &set, library.env.g))
                        })
                        .collect();
                if !unsaid.is_empty() {
                    return unsaid;
                }
            }
        }
        Vec::new()
    })
}

/// The membership a claim a define's map gives at a point asks, where that
/// is why no group takes it: each claim matched against each reading at a
/// point the groups offer under the seed (`Way::AtAPoint`), and what that
/// reading asks first at the match, `c ∈ {x ∈ ℝ : x > 0}` for `f♭(c) =
/// f(c)/2`. Empty where no reading at a point is the claim.
pub fn points_unplaced(
    groups: &[Group],
    claims: &[Node],
    seed: &Binding,
    library: &Cite,
) -> Vec<Node> {
    each_match(groups, claims, seed, library, &mut |at| {
        if at.way != Way::AtAPoint {
            return Vec::new();
        }
        at.first
            .iter()
            .map(|member| filled(member, &at.found, &library.ctx))
            .collect()
    })
}

/// A binding to match a claim under: one way of supplying what a reading
/// asks first, and the facts that way took.
struct Start {
    path: Vec<usize>,
    binding: Binding,
}

/// Every way the facts supply what a reading asks first.
fn supplied_first(
    first: &[Node],
    given: &[Node],
    binding: &Binding,
    variables: &BTreeSet<String>,
    library: &Cite,
    sites: &Sites,
) -> Vec<Start> {
    // Every way, not the first: a line of two sentences supplies the
    // braces from either, and the claim decides which (`set-image` from
    // t ∈ {2n : n ∈ ℤ}. t ∈ {3n : n ∈ ℤ}. claiming t = 3n).
    let mut starts: Vec<Start> = Vec::new();
    let mut record = |path: &[usize], binding: &Binding| {
        starts.push(Start {
            path: path.to_vec(),
            binding: binding.clone(),
        });
    };
    let mut every = Ways {
        path: Vec::new(),
        found: &mut record,
    };
    let mut marks = vec![false; given.len()];
    let _ = search(
        first,
        given,
        &mut marks,
        binding,
        variables,
        library,
        sites,
        false,
        false,
        Some(&mut every),
    );
    starts
}

/// The group of an item a citation takes, by its place among the item's
/// groups, and what the item's letters stand for there.
pub struct Taken {
    pub group: usize,
    /// Only the letters free in the group's statement, and the point a
    /// reading at a point is taken at (`Group::given_letters`). The search also binds
    /// a letter a "there is" or a "for all" of the item binds itself, to the
    /// value that gave it, and that letter stands for nothing at the
    /// citation: the s of `there is s ∈ S` is still the conclusion's own s.
    pub binding: Binding,
    /// The letters `binding` leaves out, each with the value the search gave
    /// it: where a "there is" was supplied, the witness a line names for it.
    pub bound: Binding,
    /// The conclusion of the group each sentence of the claim takes, in the
    /// claim's order; none for an obtain, which takes the group's "there
    /// is" whole.
    pub concluded: Vec<Concluded>,
    /// What each reading taken asks a fact to state first, in the item's
    /// letters (`readings`), by the reading's place in `concluded`, each
    /// taken apart at its "and"s; an obtain's one reading for the "there
    /// is". The facts that state it are `first_facts`.
    pub asks_first: Vec<Vec<Node>>,
    /// For an obtain, the sentence of the group that says the "there is",
    /// by its place among the group's sentences.
    pub obtained: Option<usize>,
}

/// One conclusion of an item a sentence of a claim takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Concluded {
    /// The conclusion, by its place among its group's sentences.
    pub sentence: usize,
    /// Which way it is read (`readings`).
    pub way: Way,
    /// Where the reading is an "and", the part of it that met the claim's
    /// sentence, counted from 0 left to right with every conjunction taken
    /// apart (`conjuncts`); None where the reading is one part.
    pub part: Option<usize>,
}

impl Taken {
    fn of(
        group: usize,
        mut binding: Binding,
        concluded: Vec<Concluded>,
        of: &Group,
        library: &Cite,
    ) -> Taken {
        let free = of.given_letters(library);
        let mut bound = binding.clone();
        bound.retain(|name, _| !free.contains(name.as_str()));
        binding.retain(|name, _| free.contains(name.as_str()));
        Taken {
            group,
            binding,
            bound,
            concluded,
            asks_first: Vec::new(),
            obtained: None,
        }
    }

    /// The facts that state what the readings taken ask first, as `facts`
    /// read them (`supplier`): the side a definition is unfolded from.
    /// Looked up only when asked, since a search takes far more readings
    /// than a record keeps.
    pub fn first_facts(
        &self,
        groups: &[Group],
        facts: &[Node],
        library: &Cite,
    ) -> Vec<Node> {
        let Some(group) = groups.get(self.group) else {
            return Vec::new();
        };
        let mut trees = group.gives.clone();
        trees.extend(group.asked().cloned());
        let variables = group.letters(&trees);
        let mut sites = Sites::new();
        for t in &trees {
            binding_sites(t, &library.ctx, &[], &mut sites);
        }
        self.asks_first
            .iter()
            .flat_map(|asks| {
                first_facts(asks, facts, &self.binding, &variables, library, &sites)
            })
            .filter_map(|first| first.fact)
            .collect()
    }

    /// `first_facts` of each reading, by its place in `concluded`, each with
    /// what the reading asks first at the citation's values: the
    /// definition's side as the item writes it, the binding put in, which
    /// the fact that states it, a line's own, is met with.
    pub fn first_pairs(
        &self,
        groups: &[Group],
        facts: &[Node],
        library: &Cite,
    ) -> Vec<Vec<FirstFact>> {
        let Some(group) = groups.get(self.group) else {
            return Vec::new();
        };
        let mut trees = group.gives.clone();
        trees.extend(group.asked().cloned());
        let variables = group.letters(&trees);
        let mut sites = Sites::new();
        for t in &trees {
            binding_sites(t, &library.ctx, &[], &mut sites);
        }
        self.asks_first
            .iter()
            .map(|asks| {
                first_facts(asks, facts, &self.binding, &variables, library, &sites)
            })
            .collect()
    }
}

impl Taken {
    /// Each hypothesis of the group taken, with the fact that states it
    /// under the binding the search found (`supplier`), in the group's
    /// order; None where no fact does, as a hypothesis the citation's values
    /// make true. Looked up only when asked, as `first_facts` is.
    pub fn supplying_facts(
        &self,
        groups: &[Group],
        facts: &[Node],
        library: &Cite,
    ) -> Vec<Supplying> {
        let Some(group) = groups.get(self.group) else {
            return Vec::new();
        };
        let mut trees = group.gives.clone();
        trees.extend(group.asked().cloned());
        let variables = group.letters(&trees);
        let mut sites = Sites::new();
        for t in &trees {
            binding_sites(t, &library.ctx, &[], &mut sites);
        }
        group
            .wants
            .iter()
            .map(|want| {
                let fact = supplier(
                    &want.tree,
                    facts,
                    &self.binding,
                    &variables,
                    library,
                    &sites,
                );
                Supplying {
                    want: want.tree.clone(),
                    fact: fact.cloned(),
                    at: Some(want.at),
                }
            })
            .collect()
    }
}

/// A fact a citation must supply, and what supplies it where that is
/// already found.
pub struct Supplying {
    /// The fact as the item asks it, in the item's letters.
    pub want: Node,
    /// The fact that states it under the citation's binding (`supplier`);
    /// None where it is still to be looked for.
    pub fact: Option<Node>,
    /// Where the item writes it, for a hypothesis of an item; None for a
    /// fact that is none, a value's domain or an exhibit's.
    pub at: Option<super::library::HypothesisAt>,
}

impl Supplying {
    /// A fact that is no item's hypothesis, to be looked for.
    pub fn sought(want: Node) -> Supplying {
        Supplying {
            want,
            fact: None,
            at: None,
        }
    }
}

/// Each of `firsts` at the binding the search found, with the fact that
/// states it there (`supplier`); none where no fact does, as a part the
/// citation's values make true. A fact stating two parts is kept once.
fn first_facts(
    firsts: &[Node],
    facts: &[Node],
    binding: &Binding,
    variables: &BTreeSet<String>,
    library: &Cite,
    sites: &Sites,
) -> Vec<FirstFact> {
    let none = IndexMap::new();
    let mut out: Vec<FirstFact> = Vec::new();
    for first in firsts {
        let fact = supplier(first, facts, binding, variables, library, sites);
        let again = fact.is_some_and(|fact| {
            out.iter().any(|f| {
                f.fact
                    .as_ref()
                    .is_some_and(|f| alike(f, fact, &library.ctx, &none, &none))
            })
        });
        if !again {
            out.push(FirstFact {
                asked: filled(first, binding, &library.ctx),
                fact: fact.cloned(),
            });
        }
    }
    out
}

/// A part of what a reading asks first, at the citation's values, and the
/// fact that states it (`first_facts`).
#[derive(Clone, Debug)]
pub struct FirstFact {
    /// The part as the item writes it, the binding put in.
    pub asked: Node,
    /// The fact that states it; None where none does.
    pub fact: Option<Node>,
}

/// Whether one group of an item's conclusions covers what is claimed.
pub fn concludes(
    groups: &[Group],
    claims: &[Node],
    facts: &[Node],
    seed: &Binding,
    library: &Cite,
) -> bool {
    !taken(groups, claims, facts, seed, library).is_declined()
}

/// The first group of an item's conclusions that covers what is claimed,
/// with the binding the claim and the facts fix; declined where no group
/// does.
///
/// Within a group, a reading whose hypotheses the facts state as written is
/// taken before one whose facts state them turned or with places swapped:
/// "T ≠ R" from "R is between S and T" is between-apart's T ≠ R, and not
/// its S ≠ R at S := T, which asks R between T and S.
pub fn taken(
    groups: &[Group],
    claims: &[Node],
    facts: &[Node],
    seed: &Binding,
    library: &Cite,
) -> Route<Taken> {
    let (whole, split) = (whole_claim(claims, library), split_claims(claims, library));
    for (group, of) in groups.iter().enumerate() {
        let offer = Offer::of(of, library);
        let take_read = |as_written: Option<&[bool]>, chosen: &mut Vec<usize>| {
            take(
                offer.claims_read(&whole, &split),
                &offer.candidates,
                seed,
                &[],
                &offer.need,
                facts,
                &offer.variables,
                &offer.free,
                library,
                &offer.sites,
                as_written,
                None,
                chosen,
            )
        };
        let mut chosen = Vec::new();
        let found = take_read(Some(&offer.turned), &mut chosen).or_else(|| {
            chosen.clear();
            take_read(None, &mut chosen)
        });
        if let Some(binding) = found {
            let concluded = chosen
                .iter()
                .map(|&c| Concluded {
                    sentence: offer.from[c],
                    way: offer.ways[c],
                    part: offer.parts[c],
                })
                .collect();
            let mut taken =
                Taken::of(group, binding, concluded, &groups[group], library);
            taken.asks_first = chosen
                .iter()
                .map(|&c| offer.candidates[c].1.clone())
                .collect();
            return Built(taken);
        }
    }
    Route::no("no group of the item concludes the claim from the facts named")
}

/// Every way the facts let a group of the item conclude the claim, as the
/// facts each way takes, by index, handed to `found`.
///
/// This is `taken` searched to the end rather than to the first way, over
/// every group: each reading the claim may take, each way the facts supply
/// what that reading asks first, and each way they supply the rest.
pub fn taken_ways(
    groups: &[Group],
    claims: &[Node],
    facts: &[Node],
    seed: &Binding,
    library: &Cite,
    found: &mut dyn FnMut(&[usize]),
) {
    let (whole, split) = (whole_claim(claims, library), split_claims(claims, library));
    let mut record = |path: &[usize], _: &Binding| found(path);
    for of in groups {
        let offer = Offer::of(of, library);
        let mut ways = Ways {
            path: Vec::new(),
            found: &mut record,
        };
        let _ = take(
            offer.claims_read(&whole, &split),
            &offer.candidates,
            seed,
            &[],
            &offer.need,
            facts,
            &offer.variables,
            &offer.free,
            library,
            &offer.sites,
            None,
            Some(&mut ways),
            &mut Vec::new(),
        );
    }
}

/// The claim as a group of an item takes it, one part to each conclusion
/// the citation records (`Taken::concluded`): conjunct by conjunct, except
/// where the group concludes one statement letter, which stands for the
/// claim whole (`Offer::claims_read`).
pub fn claims_taken(group: &Group, claims: &[Node], library: &Library) -> Vec<Node> {
    match concludes_letter(group) {
        true => whole_claim(claims, library),
        false => split_claims(claims, library),
    }
}

/// Whether the group concludes one statement letter and nothing else: a
/// conclusion is a sentence, so one that is a bare letter of the item's is
/// a statement letter.
fn concludes_letter(group: &Group) -> bool {
    let mut trees = group.gives.clone();
    trees.extend(group.asked().cloned());
    let variables = group.letters(&trees);
    matches!(group.gives.as_slice(), [one]
        if one.is_name() && variables.contains(one.text().as_str()))
}

/// A claim conjunct by conjunct, as a conclusion is offered: `u ∈ Y and
/// u ∈ Z` is the two facts a reading gives.
fn split_claims(claims: &[Node], library: &Library) -> Vec<Node> {
    claims.iter().flat_map(|c| conjuncts(c, library)).collect()
}

/// A claim of several sentences as the one formula they make, their
/// conjunction (`SYNTAX.md`): what a statement letter stands for.
fn whole_claim(claims: &[Node], library: &Library) -> Vec<Node> {
    match claims {
        [_, _, ..] => conjoined(library.env.g, claims.to_vec())
            .into_iter()
            .collect(),
        _ => claims.to_vec(),
    }
}

impl Offer {
    /// The claims as this group reads them: conjunct by conjunct, as its
    /// conclusion is offered, except where the group concludes one statement
    /// letter, which stands for the claim whole however many conjuncts it
    /// has: iff-from-left's Q at Q := 0 ≤ x and x < 1.
    fn claims_read<'c>(&self, whole: &'c [Node], split: &'c [Node]) -> &'c [Node] {
        if self.letter {
            whole
        } else {
            split
        }
    }
}

/// What one group of an item offers a claim, read once for every way of
/// taking it.
struct Offer {
    /// Whether the group concludes one statement letter and nothing else.
    letter: bool,
    /// Each conjunct of each reading of a conclusion, either way round, with
    /// what that reading asks first.
    candidates: Vec<(Node, Vec<Node>)>,
    /// The conclusion each candidate is read from, by its place among the
    /// group's sentences.
    from: Vec<usize>,
    /// Which way that conclusion is read for each candidate.
    ways: Vec<Way>,
    /// Of a reading that is an "and", the part each candidate is.
    parts: Vec<Option<usize>>,
    /// Whether each candidate is its conjunct turned round (`either_way`).
    turned: Vec<bool>,
    /// The group's hypotheses, conjunct by conjunct.
    need: Vec<Node>,
    /// The item's letters, which the claim and the facts bind.
    variables: BTreeSet<String>,
    /// Of those, the ones free in the item's statements, and the point of
    /// each reading at a point (`Group::given_letters`): a letter it binds,
    /// a sum's index, is matched afresh wherever it is bound.
    free: BTreeSet<String>,
    /// Where a property or function the item binds is applied.
    sites: Sites,
}

impl Offer {
    fn of(group: &Group, library: &Cite) -> Offer {
        let gives = &group.gives;
        let mut candidates: Vec<(Node, Vec<Node>)> = Vec::new();
        let mut from = Vec::new();
        let mut ways = Vec::new();
        let mut parts = Vec::new();
        let mut turned_round = Vec::new();
        let mut sites = Sites::new();
        for (sentence, concl) in gives.iter().enumerate() {
            binding_sites(concl, &library.ctx, &[], &mut sites);
            for reading in readings(concl, group, library) {
                let first: Vec<Node> = reading
                    .first
                    .iter()
                    .flat_map(|e| conjuncts(e, library))
                    .collect();
                let claimed = conjuncts(&reading.claimed, library);
                let several = claimed.len() > 1;
                for (part, c) in claimed.iter().enumerate() {
                    for (round, turned) in
                        either_way(c, library).into_iter().enumerate()
                    {
                        candidates.push((turned, first.clone()));
                        from.push(sentence);
                        ways.push(reading.way);
                        parts.push(several.then_some(part));
                        turned_round.push(round > 0);
                    }
                }
            }
        }
        let need: Vec<Node> =
            group.asked().flat_map(|t| conjuncts(t, library)).collect();
        for t in group.asked() {
            binding_sites(t, &library.ctx, &[], &mut sites);
        }
        let mut trees = gives.clone();
        trees.extend(group.asked().cloned());
        let mut variables = group.letters(&trees);
        variables.extend(group.points(library));
        let free = group.given_letters(library);
        Offer {
            letter: concludes_letter(group),
            candidates,
            from,
            ways,
            parts,
            turned: turned_round,
            need,
            variables,
            free,
            sites,
        }
    }
}

/// Whether the item gives a "there is" from what the step names.
///
/// An obtain claims the body of what the item says there is, which
/// `concludes` does not read. What it does read is the way to the
/// existential: an item that gives one only from a line saying n is odd
/// needs that line as surely as it needs any other.
pub fn obtains(
    groups: &[Group],
    facts: &[Node],
    claims: &[Node],
    names: &[String],
    seed: &Binding,
    library: &Cite,
) -> bool {
    !obtained(groups, facts, claims, names, seed, library).is_declined()
}

/// The first group of an item that gives a "there is" from the facts, with
/// the binding the facts fix; declined where none does.
///
/// The facts supply the group's hypotheses as well as what the reading asks
/// first, so that every letter the item says the "there is" of is bound: the
/// x of `lim(n → ∞) x(n) = L` is fixed by that hypothesis alone. A letter the
/// citation gives no value and no line fixes, the n of odd-part's `let n ∈
/// ℕ`, is fixed first by what the step claims of the names it obtains,
/// `names` in the order the "there is" binds them (`fixed_by_claim`): the
/// facts put many things in ℕ, the page's 2 among them, and only the claim
/// says which one the "there is" is of.
pub fn obtained(
    groups: &[Group],
    facts: &[Node],
    claims: &[Node],
    names: &[String],
    seed: &Binding,
    library: &Cite,
) -> Route<Taken> {
    for (group, of) in groups.iter().enumerate() {
        let gives = &of.gives;
        let asked: Vec<Node> = of.asked().flat_map(|t| conjuncts(t, library)).collect();
        for (sentence, concl) in gives.iter().enumerate() {
            let mut sites = Sites::new();
            binding_sites(concl, &library.ctx, &[], &mut sites);
            for t in &asked {
                binding_sites(t, &library.ctx, &[], &mut sites);
            }
            for reading in readings(concl, of, library) {
                let target = reading.claimed;
                // The "there is" is the reading's target or a part of it, and
                // may be a property the definition applies, which the line
                // the step cites decides.
                let first: Vec<Node> = reading
                    .first
                    .iter()
                    .flat_map(|e| conjuncts(e, library))
                    .collect();
                let mut need = first.clone();
                need.extend(asked.iter().cloned());
                let variables = of.letters(&need);
                // The claim fixes the letters of the "there is" too, A, B, f
                // and g of fixed-part's, which asks nothing: the item's
                // letters its function-type lines give and no hypothesis
                // names.
                let mut said = need.clone();
                said.push(target.clone());
                let claimed = of.letters(&said);
                // The claim may write an equation of the body turned round,
                // `g′(ξ) = f′(ξ)`, and which way it is read decides what f and
                // g are: the facts say which.
                let ways =
                    fixed_by_claim(&target, claims, names, seed, &claimed, library);
                let found = ways.into_iter().find_map(|fixed| {
                    let mut start = seed.clone();
                    for (name, value) in fixed {
                        start.entry(name).or_insert(value);
                    }
                    supply(&need, facts, &start, &variables, library, &sites, false)
                });
                if let Some(binding) = found {
                    if conjuncts(&target, library)
                        .iter()
                        .any(|part| existential(part, &binding, library))
                    {
                        let mut taken = Taken::of(
                            group,
                            binding,
                            Vec::new(),
                            &groups[group],
                            library,
                        );
                        taken.asks_first = vec![first];
                        taken.obtained = Some(sentence);
                        return Built(taken);
                    }
                }
            }
        }
    }
    Route::no("no group of the item gives a \"there is\" from the facts named")
}

/// What an obtain's claim fixes of the item's letters: the claim says the
/// body of the "there is" with the names obtained for its bound letters, so
/// the parts of the body are supplied by the sentences of the claim, each
/// by its own, each bound letter standing for the name obtained in its
/// place, and what that gives the item's own letters is kept. The bound
/// letters are fixed before the claim is read, because an equation reads
/// either way round: `L(i) = |T|` read against `u = E(s)` with s free
/// would give E := L at s := i, where s is T. One for each way round the
/// body's equations may be read (`either_way`), as the item writes them
/// first, and always one at least: empty where the item gives no "there is"
/// written as one, or the claim says something else, which
/// `check_obtained_claims` reports.
fn fixed_by_claim(
    target: &Node,
    claims: &[Node],
    names: &[String],
    seed: &Binding,
    variables: &BTreeSet<String>,
    library: &Cite,
) -> Vec<Binding> {
    let said: Vec<Node> = claims.iter().flat_map(|c| conjuncts(c, library)).collect();
    let mut fixed = vec![Binding::new()];
    for part in conjuncts(target, library) {
        // The letters each level binds, in order, and the body under the last.
        let mut bound: Vec<&Node> = Vec::new();
        let mut body = &part;
        while let (THERE_IS | THERE_IS_GROUP, Some((level, Some(inner)))) =
            (body.notation(), BoundLevel::of(body))
        {
            if level.names.iter().any(|letter| !letter.is_name()) {
                break;
            }
            bound.extend(level.names);
            body = inner;
        }
        if bound.is_empty() || bound.len() < names.len() {
            continue;
        }
        let mut start = seed.clone();
        for (letter, name) in bound.iter().zip(names) {
            start.insert(letter.text(), Node::name(letter.sort().clone(), name));
        }
        let bound: BTreeSet<String> =
            bound.iter().map(|l| l.text().to_string()).collect();
        let mut open = variables.clone();
        open.extend(bound.iter().cloned());
        let mut ways: Vec<Vec<Node>> = vec![Vec::new()];
        for piece in conjuncts(body, library) {
            let facings = either_way(&piece, library);
            ways = facings
                .iter()
                .flat_map(|facing| {
                    ways.iter().map(move |way| {
                        let mut way = way.clone();
                        way.push(facing.clone());
                        way
                    })
                })
                .collect();
        }
        let found: Vec<Binding> = ways
            .iter()
            .filter_map(|pieces| {
                supply(pieces, &said, &start, &open, library, &Sites::new(), false)
            })
            .map(|binding| {
                binding
                    .into_iter()
                    .filter(|(name, _)| {
                        variables.contains(name.as_str())
                            && !bound.contains(name.as_str())
                            && !seed.contains_key(name)
                    })
                    .collect()
            })
            .collect();
        if found.is_empty() {
            continue;
        }
        fixed = found
            .iter()
            .flat_map(|more: &Binding| {
                fixed.iter().map(move |had| {
                    let mut both = had.clone();
                    for (name, value) in more {
                        both.entry(*name).or_insert_with(|| value.clone());
                    }
                    both
                })
            })
            .collect();
    }
    fixed
}

/// Whether one part of what a definition says is a "there is", with a
/// property it applies read as what the binding says the property is.
fn existential(part: &Node, binding: &Binding, library: &Cite) -> bool {
    let mut part = part.clone();
    if library.ctx.props.contains_key(&part.notation())
        && part.children().len() == 2
        && part.children()[0].is_name()
    {
        let Some(stands) = binding.get(&part.children()[0].text()) else {
            return false;
        };
        if stands.notation() != PROPERTY_OF {
            return false;
        }
        let terms: Binding = binding
            .iter()
            .filter(|(_, v)| v.notation() != PROPERTY_OF)
            .map(|(k, v)| (*k, v.clone()))
            .collect();
        let arg = substitute_apart(&part.children()[1], &terms, &library.ctx);
        let mut at = Binding::new();
        at.insert(stands.text(), arg);
        part = substitute_apart(&stands.children()[0], &at, &library.ctx);
    }
    library.ctx.existences.contains(&part.notation())
}
