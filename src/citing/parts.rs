//! What a citation supplies and claims, as the search reads them.

use indexmap::IndexMap;

use crate::checker::record::{Besides, StatedAt};
use crate::checker::shapes::{Shape, Shapes};
use crate::corpus::{Head, Method, ReadAs, Step};
use crate::formula::grammar::{sort_in_full, Grammar};
use crate::formula::notation_id::NotationId;
use crate::formula::symbol::Symbol;
use crate::formula::{page, Binds, Node, Sort, Sorts, Whole};
use std::collections::BTreeSet;
use std::sync::Arc;

use crate::matching::{substitute_apart_by, substitute_apart_from, Binding, Unfolds};
use crate::methods::membership::{Shown, UsedBare};
use crate::notations::{
    FOR_ALL, FOR_ALL_GROUPS, FUNCTION_TYPE, IN, INTEGER_RANGE, IS_A_GROUP, MEMBERSHIP,
    NUMBER_SYSTEMS, POWERSET, PROPERTY_OF, REAL_MATRICES, REAL_VECTORS, THERE_IS,
    THERE_IS_GROUP, THERE_IS_SOME,
};
use crate::outcome::Built;
use crate::rules;
use crate::sorts::{types_a_function, Env, TYPING};

use super::conclude::taken;
use super::library::{with_parts, Cite, Group, Library};
use crate::matching;

/// A claim "for all k ∈ X, P" read at a member k.
pub struct ReadAtMember {
    /// The membership k ∈ X, X ∈ 𝒫A of "for all X ⊆ A", which the step has
    /// as a fact.
    pub member: Node,
    /// P, which the step claims of the member.
    pub body: Node,
}

/// A claim "for all k ∈ X, P" read at a member: the membership k ∈ X, which
/// the step then has as a fact, and P, which it then claims (`SYNTAX.md`, a
/// step said of every member). Which reading a citation takes is read off the
/// item, not tried: an item whose conclusions say no "for all" anywhere is
/// applied at a member, and one whose conclusions say one, as `upper-bound`
/// unfolds to one, is read as written. A define says one equation, and is
/// read at a member.
pub fn at_a_member(
    step: &Step,
    claims: &[Node],
    library: &Library,
) -> Option<ReadAtMember> {
    let [claim] = claims else {
        return None;
    };
    // An `assume` of the statement read as the step it would be is read at
    // a member of its "for all", which its requires lines speak of.
    if matches!(step.reason_of, Some(ReadAs::Assume(_))) {
        return claimed_member(claim, library.env.g);
    }
    let just = &step.just;
    // `membership`, `algebra` and `inequalities` each prove one fact, so a
    // "for all" they claim is proved at a member.
    let one_fact = [Method::Membership, Method::Algebra, Method::Inequalities];
    if one_fact.iter().any(|m| just.head.is(*m)) {
        return claimed_member(claim, library.env.g);
    }
    // A define says what its name is equal to, never a "for all", so a
    // step citing one for a "for all" is read at a member.
    if just.head != Head::Define {
        if !just.head.is_item() {
            return None;
        }
        let item = library.item(&just.item(&just.head.to_string()))?;
        if item.says_for_all() {
            return None;
        }
    }
    claimed_member(claim, library.env.g)
}

/// The citation's seed with what the citing proof says a function of the
/// item maps between. The item's `let f : D → E` asks for nothing a line
/// writes, but where f stands for a function a line in scope types, D and E
/// are that type's sets: without them, `x ∈ D` would be met by any
/// membership of x, 5 ∈ ℕ among them, for a function on {0, …, 1}. What f
/// stands for is what the citation names it, or else what the citation
/// takes it to be. A function no line in scope types, one the proof
/// defines, has the sets of a cited line that types it. `ours` is the function types the lines in scope at the
/// citing step say, `v : {0, …, n} → V`, as the citing tool reads them.
pub fn typed_seed(parts: &mut Parts, name: &str, ours: &[Node], library: &Library) {
    let typed = library.function_types(name);
    if typed.is_empty() {
        return;
    }
    let stands = stood_for(parts, name, library);
    let groups = library.groups(name);
    // A letter the item's conclusions name is fixed by the claim; one only
    // its hypotheses name may be met by a line with a set the let does not
    // say, as `x ∈ D` by k ∈ ℤ, said once.
    let concluded = |letter: &str| {
        groups.iter().flat_map(|g| g.iter()).any(|g| {
            g.gives
                .iter()
                .any(|n| n.walk().iter().any(|m| m.is_name() && m.text() == letter))
        })
    };
    let typing = |node: &Node, f: &str| {
        TYPING.contains(&node.notation())
            && node.children().first().is_some_and(|g| g.text() == f)
    };
    for t in &typed {
        let [f, d, e] = t.children() else {
            continue;
        };
        // A term the item's function stands for, f′ or f⁽ᵏ⁾, has no let: its
        // sets are those of the line the step cites that says its type.
        let Some(v) = stands.get(&f.text()) else {
            continue;
        };
        let types_it = |fact: &Node| match v.is_name() {
            true => typing(fact, &v.text()),
            false => {
                TYPING.contains(&fact.notation())
                    && fact.children().first().is_some_and(|g| {
                        let none = IndexMap::new();
                        matching::alike(g, v, &library.ctx, &none, &none)
                    })
            }
        };
        // A line the step cites that types the function says its sets where
        // the item's statement says f's type, and matching the item against
        // it fixes them: F : A → C cited fixes the codomain C whatever F's
        // let says, for `f : X → Y is one-to-one ↔ …`. An item whose
        // statement names no type of f, as `f(x) ∈ E` does not, matches the
        // cited line against nothing, and its sets are the let's: else `x ∈
        // D` would be met by k ∈ ℤ, said once, for a function on {1, …, n}.
        let named = groups.iter().flat_map(|g| g.iter()).any(|g| {
            g.asked()
                .chain(&g.gives)
                .any(|n| n.walk().iter().any(|m| typing(m, &f.text())))
        });
        let cited = parts.facts.iter().any(types_it);
        if named && cited {
            continue;
        }
        // A function the proof defines has no let to type it: its sets are
        // those of the line the step cites that says its type, `g : D → ℝ`.
        let by_let = ours
            .iter()
            .find(|s| v.is_name() && s.children()[0].text() == v.text());
        let by_line = || parts.facts.iter().find(|fact| types_it(fact));
        let Some(said) = by_let.or_else(by_line).cloned() else {
            continue;
        };
        for (letter, set) in [(d, &said.children()[1]), (e, &said.children()[2])] {
            // Where the citation already makes the item's set another, the
            // function is not v over v's own domain but its rule over that
            // set, a product over a part of the domain, and the let says
            // nothing of the set.
            let elsewhere = concluded(&letter.text())
                && stands.get(&letter.text()).is_some_and(|s| {
                    !matching::alike(
                        s,
                        set,
                        &library.ctx,
                        &IndexMap::new(),
                        &IndexMap::new(),
                    )
                });
            if letter.is_name()
                && !parts.seed.contains_key(&letter.text())
                && !elsewhere
            {
                parts.seed.insert(letter.text(), set.clone());
            }
        }
    }
}

/// The citation's seed with the sizes of each matrix and vector of the item
/// as the citing proof's lets give them. The item's `let A be an n × n
/// matrix over ℝ` asks for `A ∈ the n × n matrices over ℝ`, which the
/// page's own let says once; where A stands for a letter of the page, n is
/// that letter's size, which no claim about A, `det(A·B) = …`, writes.
pub fn shaped_seed(parts: &mut Parts, name: &str, shapes: &Shapes, library: &Library) {
    if shapes.letters.is_empty() {
        return;
    }
    let held: Vec<(Node, Shape)> = library
        .shapes_said(name)
        .iter()
        .map(|want| &want.tree)
        .filter(|n| n.notation() == MEMBERSHIP)
        .filter_map(|n| match n.children() {
            [x, set] if x.is_name() => Some((x.clone(), Shape::held_by(set)?)),
            _ => None,
        })
        .collect();
    if held.is_empty() {
        return;
    }
    // What the claim alone fixes: the sizes are what the hypotheses lack, so
    // a search that supplies them too would find nothing.
    let stands = concluded_for(parts, name, library);
    for (x, theirs) in held {
        let Some(ours) = stands
            .get(&x.text())
            .filter(|v| v.is_name())
            .and_then(|v| shapes.letters.get(v.text().as_str()))
        else {
            continue;
        };
        let sizes = [
            (Some(theirs.rows()), Some(ours.rows())),
            (Some(theirs.columns()), Some(ours.columns())),
        ];
        for (letter, size) in sizes {
            let (Some(letter), Some(size)) = (letter, size) else {
                continue;
            };
            if letter.is_name() && !parts.seed.contains_key(&letter.text()) {
                parts.seed.insert(letter.text(), size.clone());
            }
        }
    }
}

/// What each letter of the item named stands for where the citation's claim
/// is what the item concludes, nothing it asks for being supplied: what
/// the citation names it, or else what the claim makes it.
fn concluded_for(parts: &Parts, name: &str, library: &Library) -> Binding {
    let mut stands = parts.seed.clone();
    let Some(groups) = library.groups(name) else {
        return stands;
    };
    let gives_only: Vec<Group> = groups
        .iter()
        .map(|g| Group {
            wants: Vec::new(),
            gives: g.gives.clone(),
            functions: g.functions.clone(),
            defines: g.defines,
        })
        .collect();
    let cite = parts.cite(library);
    if let Built(t) =
        taken(&gives_only, &parts.claims, &parts.facts, &parts.seed, &cite)
    {
        for (letter, value) in t.binding {
            stands.entry(letter).or_insert(value);
        }
    }
    stands
}

/// What each letter of the item named stands for in a citation: what the
/// citation names it, or else what the citation takes it to be.
pub fn stood_for(parts: &Parts, name: &str, library: &Library) -> Binding {
    let mut stands = parts.seed.clone();
    if let Some(groups) = &library.groups(name) {
        let cite = parts.cite(library);
        let taken = taken(groups, &parts.claims, &parts.facts, &parts.seed, &cite);
        if let Built(t) = taken {
            for (letter, value) in t.binding {
                stands.entry(letter).or_insert(value);
            }
        }
    }
    stands
}

/// What a citation supplies, what it claims, and what it says its variables
/// stand for.
pub struct Parts {
    pub facts: Vec<Node>,
    pub claims: Vec<Node>,
    pub seed: Binding,
    /// The memberships the said-once walk adds to `facts`, each with why
    /// the walk gives it (`once::said_once`).
    pub said_once: Vec<SaidOnceFact>,
    /// The defines the citation cites, where its parts keep them by name
    /// and a match reads one out where the item asks for what it names
    /// (`matching::Reading`).
    pub unfolds: Option<Arc<Unfolds>>,
}

impl Parts {
    /// The library as this citation reads it, with its defines (`Cite`).
    pub fn cite<'l, 'a>(&'l self, library: &'l Library<'a>) -> Cite<'l, 'a> {
        Cite {
            library,
            unfolds: self.unfolds.as_deref(),
        }
    }
}

/// A membership no line states that the page says once, `k + 1 ∈ ℕ₀` of a
/// k in ℕ₀, and why.
#[derive(Clone, Debug)]
pub struct SaidOnceFact {
    /// The membership, in the standard order.
    pub fact: Node,
    pub reason: super::once::OnceReason,
    /// Each part the walk took from a line (`OnceReason::Stated`), with the
    /// system the line puts it in, in the order the walk took them; where
    /// each stands is the checker's to record (`Suppliers::with_places`),
    /// and `Unstated` as the walk makes it.
    pub stated: Vec<StatedAt>,
    /// How the one membership rule derives the fact
    /// (`methods::membership::shown`), each of `stated` a part it took as
    /// it stands, with how that part is shown.
    pub shown: Shown,
    /// Where `shown` holds the fact beside an equation, that equation and
    /// where the page states it and the other side, as the checker places
    /// them (`Suppliers::with_places`); None as the walk makes it.
    pub beside: Option<Box<Besides>>,
    /// Each fact `shown` takes with an identity element dropped, which the
    /// checker's one walk asks what each element leaves of
    /// (`membership::BaredFacts::used`).
    pub used: Vec<UsedBare>,
}

/// The parts of a citation from the facts as read: each with its parts, what
/// a membership implies, and what a function's type says at a point, each
/// read with the citing theorem's `sorts`, each as written: a fit reads it
/// in the standard spelling (`matching::match_tree`).
pub fn finished(
    facts: Vec<Node>,
    claims: Vec<Node>,
    seed: Binding,
    library: &Library,
    sorts: &Sorts,
) -> Parts {
    let mut facts = with_parts(&facts, library);
    let implied: Vec<Node> = facts
        .iter()
        .flat_map(|f| implied_facts(f, library.env, sorts))
        .collect();
    facts.extend(implied);
    let valued = function_values(&facts, library.env, sorts);
    let implied: Vec<Node> = valued
        .iter()
        .flat_map(|f| implied_facts(f, library.env, sorts))
        .collect();
    facts.extend(valued);
    facts.extend(implied);
    Parts {
        facts,
        claims,
        seed,
        said_once: Vec::new(),
        unfolds: None,
    }
}

/// What a claim "for all k ∈ X, P" gives a step that proves it in one line:
/// the membership k ∈ X, and P. "for all X ⊆ A" is built as "for all X ∈
/// 𝒫A" and gives X ∈ 𝒫A. None for any other claim.
pub fn claimed_member(claim: &Node, g: &Grammar) -> Option<ReadAtMember> {
    let (FOR_ALL, [letter, domain, body]) = (claim.notation(), claim.children()) else {
        return None;
    };
    Some(ReadAtMember {
        member: bound_in(letter, domain, g),
        body: body.clone(),
    })
}

/// Whether a fact speaks of a letter the claim's leading "for all" binds,
/// x of `f′(x) ∈ ℝ` under "for all x ∈ (a, b) ∖ {c}": free in the fact,
/// and not the x a "for all x ∈ ℝ" of its own holds. `binders` are the
/// binding notations (`matching::free_names`).
pub fn speaks_of_claim_letter(
    claim: &Node,
    fact: &Node,
    binders: &matching::FxIndexMap<NotationId, Binds>,
) -> bool {
    let mut body = claim;
    let mut bound = Vec::new();
    while let (FOR_ALL, [letter, _, inner]) = (body.notation(), body.children()) {
        bound.push(letter.text().to_string());
        body = inner;
    }
    let free = matching::free_names(fact, binders);
    bound.iter().any(|b| free.contains(b))
}

/// The fact under the claim's leading "for all" binders, x² ≥ 0 as "for
/// all x ∈ [0, 1], x² ≥ 0".
pub fn under_claim_binders(claim: &Node, fact: &Node) -> Node {
    match (claim.notation(), claim.children()) {
        (FOR_ALL, [letter, set, inner]) => claim.with_children(vec![
            letter.clone(),
            set.clone(),
            under_claim_binders(inner, fact),
        ]),
        _ => fact.clone(),
    }
}

/// The fact under those of the claim's leading "for all" binders down to
/// the last whose letter it speaks of: 1 + x² ≠ 0 as "for all x ∈ ℝ, 1 + x²
/// ≠ 0" of a claim "for all x ∈ ℝ, for all ε > 0, …". The fact itself
/// where it speaks of none.
pub fn under_binders_named(
    claim: &Node,
    fact: &Node,
    binders: &matching::FxIndexMap<NotationId, Binds>,
) -> Node {
    match (claim.notation(), claim.children()) {
        (FOR_ALL, [letter, set, inner])
            if speaks_of_claim_letter(claim, fact, binders) =>
        {
            claim.with_children(vec![
                letter.clone(),
                set.clone(),
                under_binders_named(inner, fact, binders),
            ])
        }
        _ => fact.clone(),
    }
}

/// What a binder says of the letter it binds, `x ∈ S`, at the letter and
/// the domain: "for all X ⊆ A" is built as "for all X ∈ 𝒫A", and says X ∈
/// 𝒫A. The tree is built, not read from text, so a letter of any sort is
/// put in it: "there is f : X → Y with …" asks `f ∈ (the functions
/// from X to Y)`, which no reading of `x ∈ S` with x a function gives, since
/// `_ ∈ _` reads a term on its left.
pub fn bound_in(letter: &Node, domain: &Node, g: &Grammar) -> Node {
    page::made(g, IN, vec![letter.clone(), domain.clone()])
}

/// What a quantifier binds at once: one letter over a set, `x ∈ S`, or a
/// group and its identity, over no set.
#[derive(Clone, Copy)]
pub struct BoundLevel<'n> {
    /// The letters, in the order written: one, or a group and its identity.
    pub names: &'n [Node],
    /// The set the one letter is over; None for a group.
    pub domain: Option<&'n Node>,
}

impl<'n> BoundLevel<'n> {
    /// What a quantifier binds first, and what it says of that; None for a
    /// node that is no quantifier over a set or over groups. "There is s ∈
    /// S" says nothing more.
    pub fn of(node: &'n Node) -> Option<(BoundLevel<'n>, Option<&'n Node>)> {
        let kids = node.children();
        let (names, domain, inner) = match (node.notation(), kids) {
            (THERE_IS | FOR_ALL, [_, domain, inner]) => {
                (&kids[..1], Some(domain), Some(inner))
            }
            (THERE_IS_SOME, [_, domain]) => (&kids[..1], Some(domain), None),
            (THERE_IS_GROUP | FOR_ALL_GROUPS, [_, _, inner]) => {
                (&kids[..2], None, Some(inner))
            }
            _ => return None,
        };
        Some((BoundLevel { names, domain }, inner))
    }

    /// What it says of its letters: `x ∈ S`, or `G is a group with operation
    /// · and identity e`.
    pub fn said(&self, g: &Grammar) -> Node {
        match self.domain {
            Some(domain) => bound_in(&self.names[0], domain, g),
            None => page::made_by_name(g, IS_A_GROUP, self.names.to_vec()),
        }
    }
}

/// Whether `said` says only what a letter ranges over, one of `letters`:
/// `x ∈ S`, or `G is a group with operation · and identity e`.
pub fn says_range(said: &Node, letters: &BTreeSet<String>) -> bool {
    matches!(said.notation(), MEMBERSHIP | IS_A_GROUP)
        && said
            .children()
            .first()
            .is_some_and(|t| letters.contains(t.text().as_str()))
}

fn template(said: &'static str, env: Env, sorts: &Sorts) -> Node {
    page::template(said, env.g, sorts).unwrap_or_else(|p| {
        panic!("the notation database no longer reads {said:?}, which a membership implies: {p}")
    })
}

/// What "P, Q, R form a triangle" says of its points: P ≠ Q, Q ≠ R and
/// P ≠ R, the differences its definition opens with, so that a line citing
/// a triangle has them as it has a membership's wider sets. None for any
/// other fact.
fn triangle_apart(fact: &Node, env: Env, sorts: &Sorts) -> Option<Vec<Node>> {
    if fact.notation() != NotationId::of("forms-a-triangle")
        || fact.children().len() != 3
    {
        return None;
    }
    let mut local = sorts.without_names();
    for letter in ["P", "Q"] {
        local.insert(letter.into(), Sort::of("point"));
    }
    let binders = env.g.binders();
    let c = &fact.children();
    let apart = |one: &Node, other: &Node| {
        let put = Binding::from([
            (Symbol::of("P"), one.clone()),
            (Symbol::of("Q"), other.clone()),
        ]);
        substitute_apart_by(&template("P ≠ Q", env, &local), &put, &binders)
    };
    Some(vec![
        apart(&c[0], &c[1]),
        apart(&c[1], &c[2]),
        apart(&c[0], &c[2]),
    ])
}

/// What a subset says of its members (`SYNTAX.md`, What a cited line says):
/// `A ⊆ B`, read in its standard form `A ∈ 𝒫B` (`rules::PARTS`), says
/// "for all x ∈ A, x ∈ B", its letter kept apart from the names A and B
/// hold and from `apart`, the names the line saying it uses: "with any
/// letter the line does not use", so that a "for all x" the line writes
/// beside the subset is the only sentence an instantiation `x := t` fits.
/// None for any other fact.
pub fn subset_members(
    fact: &Node,
    apart: &BTreeSet<String>,
    env: Env,
    sorts: &Sorts,
    ctx: &matching::Context,
) -> Option<Node> {
    let fact = matching::standard(fact, ctx);
    let (MEMBERSHIP, [part, power]) = (fact.notation(), fact.children()) else {
        return None;
    };
    let (POWERSET, [whole]) = (power.notation(), power.children()) else {
        return None;
    };
    let mut local = sorts.without_names();
    // Where A does not say what it holds, x is read as a number; where it
    // does, x is that, so both sets have their sorts in full: B may be a set
    // of functions too.
    local.insert("x".into(), Sort::of("number"));
    local.insert("A".into(), sort_in_full(env.g, part));
    local.insert("B".into(), sort_in_full(env.g, whole));
    let put = Binding::from([
        (Symbol::of("A"), part.clone()),
        (Symbol::of("B"), whole.clone()),
    ]);
    Some(substitute_apart_from(
        &template("for all x ∈ A, x ∈ B", env, &local),
        &put,
        &env.g.binders(),
        apart,
    ))
}

/// What a function's type and a membership of its domain say together: the
/// value there is in the codomain. `let a : {1, …, n} → ℝ` and `let k ∈ {1,
/// …, n}`, cited together, say a(k) ∈ ℝ (`READERS.md`, a function's type
/// cited for its values).
pub fn function_values(facts: &[Node], env: Env, sorts: &Sorts) -> Vec<Node> {
    let mut out = Vec::new();
    for typed in facts {
        if !types_a_function(typed) {
            continue;
        }
        let (function, domain, codomain) = (
            &typed.children()[0],
            &typed.children()[1],
            &typed.children()[2],
        );
        for member in facts {
            if member.notation() != MEMBERSHIP
                || member.children().len() != 2
                || !member.children()[1].spelt_alike(domain)
            {
                continue;
            }
            let point = &member.children()[0];
            // A rule, as a defined function standing alone is read, takes
            // the point into its hole: g = (x ↦ f(x)) on L gives f(k) ∈ U
            // where g(k) ∈ U would be written.
            if function.notation() == PROPERTY_OF {
                let mut put = Binding::new();
                put.insert(function.text(), point.clone());
                let value = substitute_apart_by(
                    &function.children()[0],
                    &put,
                    &env.g.binders(),
                );
                if let Some(said) =
                    page::made_as(env.g, "_ ∈ _", vec![value, codomain.clone()])
                {
                    out.push(said);
                }
                continue;
            }
            // A letter a binder introduces has no sort of its own yet, and
            // takes what the function's domain holds.
            let from_type = match function.sort().full() {
                Some(Whole::Function(domain, _)) => Sort::whole((**domain).clone()),
                _ => None,
            };
            let at = match (point.sort().full(), from_type) {
                (None, Some(domain)) => domain,
                _ => point.sort().clone(),
            };
            let mut local = sorts.without_names();
            local.insert("f".into(), function.sort().clone());
            local.insert("x".into(), at);
            local.insert("S".into(), codomain.sort().clone());
            let Ok(said) = page::template("f(x) ∈ S", env.g, &local) else {
                continue;
            };
            let mut put = Binding::new();
            put.insert("f".into(), function.clone());
            put.insert("x".into(), point.clone());
            put.insert("S".into(), codomain.clone());
            out.push(substitute_apart_by(&said, &put, &env.g.binders()));
        }
    }
    out
}

/// What a function's type, `f : X → Y`, says as a membership: f is among
/// the functions from X to Y, which "there is f : X → Y with …" runs over
/// (`notation functions-from`), so a line giving f its type supplies an
/// exhibit of f. None for any other fact.
pub fn type_said_otherwise(fact: &Node, library: &Library) -> Option<Node> {
    if fact.notation() != FUNCTION_TYPE {
        return None;
    }
    let [f, from, to] = fact.children() else {
        return None;
    };
    let set = page::made_as(
        library.env.g,
        "the functions from _ to _",
        vec![from.clone(), to.clone()],
    )
    .expect("the database declares the functions from _ to _");
    Some(bound_in(f, &set, library.env.g))
}

/// What a membership fact also says, by the tables in `rules`, which the
/// elaborator reads as well.
///
/// `k ∈ ℕ` also says k ∈ ℤ, k ∈ ℝ and the rest, and k ≥ 1 and k ≠ 0
/// (`SYNTAX.md`, what a membership line says). A fact in one of two forms
/// says nothing more: a comparison reads `C ⊆ A` as `C ∈ 𝒫A`, its standard
/// spelling (`rules::OTHER_FORMS`). Anything else says only itself: a range is no number system, and the letter a
/// range let introduces is whole as a membership said once (`once`).
/// What a function's type into a number system says of every wider one:
/// `h : X → ℕ` says `h : X → ℤ` and `h : X → ℝ`, as `rules::INSIDE` puts
/// ℕ inside each (`SYNTAX.md`). A type into the real matrices, or vectors,
/// of a size says the type into the complex ones of that size, as a real
/// number is complex. None for any other fact.
fn wider_types(fact: &Node, env: Env) -> Option<Vec<Node>> {
    let (FUNCTION_TYPE, [f, from, to]) = (fact.notation(), fact.children()) else {
        return None;
    };
    let complex = match to.notation() {
        REAL_MATRICES => Some("the _ × _ matrices over ℂ"),
        REAL_VECTORS => Some("the vectors of _ complex numbers"),
        _ => None,
    };
    if let Some(pattern) = complex {
        let set = page::made_as(env.g, pattern, to.children().to_vec())?;
        let typed =
            page::made(env.g, fact.spelling(), vec![f.clone(), from.clone(), set]);
        return Some(vec![typed]);
    }
    if to.notation() != NUMBER_SYSTEMS {
        return None;
    }
    let small = rules::system_of(&to.text())?;
    let wider = rules::INSIDE
        .iter()
        .filter(|i| i.small == small)
        .filter_map(|i| rules::SYSTEM_OF.iter().find(|(_, label)| *label == i.big))
        .map(|(sign, _)| {
            let set = template(sign, env, &Sorts::new());
            page::made(env.g, fact.spelling(), vec![f.clone(), from.clone(), set])
        })
        .collect();
    Some(wider)
}

/// What `x ∈ {a, …, b}` says of x besides itself: a ≤ x and x ≤ b
/// (`rules::RANGE_BOUNDS`).
fn range_bounds(fact: &Node, env: Env, sorts: &Sorts) -> Vec<(Node, &'static str)> {
    let [term, range] = fact.children() else {
        return Vec::new();
    };
    let [from, to] = range.children() else {
        return Vec::new();
    };
    let mut local = sorts.without_names();
    for letter in ["x", "a", "b"] {
        local.insert(letter.into(), Sort::of("number"));
    }
    let put = Binding::from([
        (Symbol::of("x"), term.clone()),
        (Symbol::of("a"), from.clone()),
        (Symbol::of("b"), to.clone()),
    ]);
    let binders = env.g.binders();
    rules::RANGE_BOUNDS
        .iter()
        .map(|(form, lemma)| {
            let bound =
                substitute_apart_by(&template(form, env, &local), &put, &binders);
            (bound, *lemma)
        })
        .collect()
}

/// The rule by which a fact implies another it does not write
/// (`implied_by`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Implication {
    /// The fact written in its other form, `C ⊆ A` as `C ∈ 𝒫A`, by the
    /// form's row of `rules::OTHER_FORMS`, which names each build's lemma.
    OtherForm { form: &'static rules::SaidOtherwise },
    /// Two vertices of a triangle apart, `P ≠ Q`: the places, counted from
    /// 0 among the triangle's three as the line writes them, of the vertex
    /// on the left and the one on the right.
    TriangleApart { first: usize, second: usize },
    /// A function's type with a wider number system as its codomain.
    WiderCodomain,
    /// A bound of a range, `a ≤ x` or `x ≤ b` of `x ∈ {a, …, b}`, by the
    /// lemma (`rules::RANGE_BOUNDS`).
    RangeBound { lemma: &'static str },
    /// The number system a range puts its member in, `x ∈ ℕ₀` of `x ∈ {0,
    /// …, b}`: ℕ from 1, ℕ₀ from 0 and ℤ from anywhere, by the row's lemma
    /// (`rules::RANGE_WITHIN`).
    RangeSystem { lemma: &'static str },
    /// A membership of a wider number system, `x ∈ ℝ` of `x ∈ ℤ`.
    WiderSystem,
    /// What a membership of a number system says of its term, `x > 0` of
    /// `x ∈ ℕ`, by the lemma (`rules::IMPLIED`).
    SystemFact { lemma: &'static str },
    /// The type a sentence about a function writes with it, `f : A → B` of
    /// `f : A → B is one-to-one`, by the lemma (`rules::TYPED_BY`).
    FunctionType { lemma: &'static str },
}

pub fn implied_facts(fact: &Node, env: Env, sorts: &Sorts) -> Vec<Node> {
    implied_by(fact, env, sorts)
        .into_iter()
        .map(|(implied, _)| implied)
        .collect()
}

/// The type a sentence about a function writes with it, `f : A → B` of `f
/// : A → B is one-to-one`, with the lemma, where its notation is one
/// `rules::TYPED_BY` names. None for any other sentence.
fn function_type_of(fact: &Node, g: &Grammar) -> Option<(Node, &'static str)> {
    let name = fact.notation_name();
    let &(_, lemma) = rules::TYPED_BY.iter().find(|(n, _)| **n == *name)?;
    let typed = g.notations.iter().find(|n| {
        n.name == rules::FUNCTION_TYPE && n.holes.len() == fact.children().len()
    })?;
    let node = Node::of(
        typed.spelling(),
        Sort::of(&typed.yields),
        fact.children().to_vec(),
    );
    Some((node, lemma))
}

/// `term ∈ S`, S the number system the page writes `sign`: a membership is
/// `x ∈ S` with the number system at S, read as the system that fills it
/// whatever the page's S is.
fn membership_in(term: &Node, sign: &'static str, env: Env, sorts: &Sorts) -> Node {
    let mut local = sorts.without_names();
    local.insert("x".into(), Sort::of("number"));
    let set = template(sign, env, &local);
    let mut systems = local.clone();
    systems.insert("S".into(), set.sort().clone());
    let put = Binding::from([(Symbol::of("x"), term.clone()), (Symbol::of("S"), set)]);
    substitute_apart_by(&template("x ∈ S", env, &systems), &put, &env.g.binders())
}

/// `implied_facts`, each with the rule that gives it.
pub fn implied_by(fact: &Node, env: Env, sorts: &Sorts) -> Vec<(Node, Implication)> {
    if let Some((typed, lemma)) = function_type_of(fact, env.g) {
        return vec![(typed, Implication::FunctionType { lemma })];
    }
    if let Some(apart) = triangle_apart(fact, env, sorts) {
        // In the order `triangle_apart` gives them: P ≠ Q, Q ≠ R, P ≠ R.
        let pairs = [(0, 1), (1, 2), (0, 2)];
        return apart
            .into_iter()
            .zip(pairs)
            .map(|(a, (first, second))| {
                (a, Implication::TriangleApart { first, second })
            })
            .collect();
    }
    if let Some(wider) = wider_types(fact, env) {
        return wider
            .into_iter()
            .map(|w| (w, Implication::WiderCodomain))
            .collect();
    }
    let both = fact.children().len() == 2;
    if fact.notation() == MEMBERSHIP
        && both
        && fact.children()[1].notation() == INTEGER_RANGE
    {
        let mut said: Vec<(Node, Implication)> = range_bounds(fact, env, sorts)
            .into_iter()
            .map(|(bound, lemma)| (bound, Implication::RangeBound { lemma }))
            .collect();
        // The least system the range lies in, and every one holding it, as
        // a line saying that system says them (`WiderSystem`).
        if let Some(row) = super::once::range_row(&fact.children()[1]) {
            let least = rules::System::of_label(row.system);
            for (sign, label) in rules::SYSTEM_OF {
                let wider = rules::System::of_label(label);
                if wider.is_some() && rules::System::maybe_within(least, wider) {
                    let member = membership_in(&fact.children()[0], sign, env, sorts);
                    said.push((member, Implication::RangeSystem { lemma: row.lemma }));
                }
            }
        }
        return said;
    }
    if fact.notation() != MEMBERSHIP
        || !both
        || fact.children()[1].notation() != NUMBER_SYSTEMS
    {
        return Vec::new();
    }
    let term = fact.children()[0].clone();
    let system = rules::System::of_sign(&fact.children()[1].text());
    let mut local = sorts.without_names();
    local.insert("x".into(), Sort::of("number"));
    let binders = env.g.binders();
    // Each says one thing of x, `x ∈ ℝ` or `x ≥ 0`.
    let mut said: Vec<(Node, Implication)> = rules::SYSTEM_OF
        .iter()
        .filter(|(_, big)| {
            let big = rules::System::of_label(big);
            big.is_some() && big != system && rules::System::maybe_within(system, big)
        })
        .map(|(sign, _)| {
            (
                membership_in(&term, sign, env, sorts),
                Implication::WiderSystem,
            )
        })
        .collect();
    let put = Binding::from([(Symbol::of("x"), term)]);
    said.extend(rules::implied(system.map(rules::System::label)).iter().map(
        |rules::ImpliedFact { form, lemma }| {
            let fact =
                substitute_apart_by(&template(form, env, &local), &put, &binders);
            (fact, Implication::SystemFact { lemma })
        },
    ));
    said
}
