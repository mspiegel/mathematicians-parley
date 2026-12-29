//! Sets in Lean: a set of the things a theorem's sets hold is `Set α`, and
//! the page's operations on sets are Mathlib's on `Set`.
//!
//! The members of every set a theorem leaves open are one type `α`, as
//! set.mm's sets all hold sets; 𝒫A's members are `Set α`. A function from
//! one such set to another is a function `α → α` with the fact that it
//! maps the one into the other beside it (`statement`).

use std::slice;

use super::algebra::at_least;
use super::doc::bridges::BridgeModule;
use super::doc::forms::PERMUTATIONS;
use super::doc::{CountForm, LeanType, Source, TermKind};
use super::expr::{
    letter_type, listed_set, relation_of, set_type, system_of, witnessed,
    FunctionTypes, LetterType, MapTypes, Members, Pointwise, Printed, System, Writer,
};
use super::templates::Num;
use super::theorem::symbols;
use crate::citing::finite::{is_finite, FiniteSets, SaidFinite};
use crate::citing::things::{ThingTypes, ThingsOf};
use crate::citing::{bounds, finite};
use crate::formula::{Node, Sort, Sorts, Whole};
use crate::notations;
use crate::notations::{
    ADDITIVE, APPLICATION, APPLICATION_TO_SEVERAL, BY_CASES, CARDINALITY,
    CLOSED_INTERVAL, COMPOSITION, COSET, DOMAIN, ELEMENT_IN_RING, EMPTY_SET, EQUALITY,
    FINITE, GROUP_INVERSE, GROUP_OPERATION, GROUP_POWER, GROUP_RING, IMAGE,
    INDEXED_INTERSECTION, INDEXED_UNION, INTEGER_RANGE, LISTED_FOUR, LISTED_THREE,
    LISTED_TWO, MAP, MEMBERSHIP, MULTIPLICATIVE, NUMBER_SYSTEMS, OPEN_INTERVAL, PAIR,
    POWERSET, PRODUCT_SET, RING_ONE, RING_PRODUCT, RING_SUM, RING_ZERO, SET_BUILDER,
    SET_IMAGE, SET_OPERATIONS, SINGLETON, SUBGROUP, THE_ONE_SUCH_THAT,
};
use crate::outcome::Route;

/// The inverse of a map on its domain, in the bridges: Mathlib's
/// `Function.invFunOn`, over the nonempty type each statement's things are
/// of.
pub const INVERSE: &str = "LeanBridges.Functions.inverse";

/// The one member of a set a property holds of, in the bridges: Hilbert's
/// choice of a member with the property.
pub(super) const THE: &str = "LeanBridges.Reasoning.the";

/// f = g of functions on sets, one domain and one value at each point.
pub const SAME_FUNCTION: &str = "LeanBridges.Functions.SameFunction";

/// f = h from f = g and g = h, of functions on sets.
pub(super) const SAME_FUNCTION_TRANS: &str = "LeanBridges.Functions.SameFunction.trans";

/// f = f on a set, the same function on the same domain.
const SAME_FUNCTION_REFL: &str = "LeanBridges.Functions.SameFunction.refl";

/// g : D → Y of a function whose definition gives its domain.
const HAS_TYPE: &str = "LeanBridges.Functions.HasType";

pub(super) use super::doc::forms::{FUNCTIONS_FROM, HELD_TO};

/// The page name of the group whose ring a term is an element of, G of 𝔽₂[G],
/// as the checker's sort of it says; None for any other term.
fn ring_of(node: &Node) -> Option<String> {
    match node.sort().full()? {
        Whole::RingElement(Some(group)) => Some(group.to_string()),
        _ => None,
    }
}

/// One side of an equation between functions: the function, and the set it
/// is defined on (`Writer::function_equality`).
struct FunctionSide {
    function: Printed,
    domain: Printed,
}

/// A function's domain by its own definition, and the set a line says it is
/// a function on (`Writer::own_domain`).
pub struct OwnDomain {
    /// The set its definition gives.
    pub own: Printed,
    /// The set the line says.
    pub said: Printed,
}

impl OwnDomain {
    /// "g is a function on D": `A = D`.
    pub fn equation(self) -> Route<Printed> {
        relation_of("=", self.own, self.said)
    }

    /// "g : D → Y": `HasType g A D Y`.
    pub fn typed(self, function: Printed, codomain: Printed) -> Printed {
        Printed::applied(
            HAS_TYPE,
            Source::Bridge(BridgeModule::Functions),
            vec![function, self.own, self.said, codomain],
            LeanType::Prop,
        )
    }
}

/// The arguments of `HasType g A D Y`; None of any other statement.
pub(super) fn has_type_args(says: &Printed) -> Option<&[super::doc::Arg]> {
    match &says.kind {
        TermKind::App { head, args, .. } if matches!(&head.kind, TermKind::Const(c) if c.name == HAS_TYPE) => {
            Some(args)
        }
        _ => None,
    }
}

/// Whether a set as Lean writes it is all of its type, `(Set.univ : Set ℝ)`.
pub(super) fn is_univ(set: &Printed) -> bool {
    let inner = match &set.kind {
        TermKind::Cast { inner, .. } => inner,
        _ => set,
    };
    matches!(&inner.kind, TermKind::Const(c) if c.name == "Set.univ")
}

/// Whether Lean states an equation of two functions on sets, `SameFunction
/// f g A B` (`Writer::function_equality`), which turns and chains by the
/// bridge's `.symm` and `.trans`.
pub(super) fn is_same_function(stated: &Printed) -> bool {
    match &stated.kind {
        TermKind::App { head, .. } => {
            matches!(&head.kind, TermKind::Const(c) if c.name == SAME_FUNCTION)
        }
        TermKind::Paren(inner) => is_same_function(inner),
        _ => false,
    }
}

/// The two domains an equation of functions on sets says are one, the A and
/// B of `SameFunction f g A B`, f's first.
pub(super) struct SameDomain<'a> {
    pub of_left: &'a Printed,
    pub of_right: &'a Printed,
}

/// The domains `stated` says are one, where it is an equation of functions
/// on sets (`is_same_function`).
pub(super) fn same_domain(stated: &Printed) -> Option<SameDomain<'_>> {
    use super::doc::Arg::Explicit;
    match &stated.kind {
        TermKind::Paren(inner) => same_domain(inner),
        TermKind::App { args, .. } if is_same_function(stated) => {
            let [_, _, Explicit(of_left), Explicit(of_right)] = args.as_slice() else {
                return None;
            };
            Some(SameDomain { of_left, of_right })
        }
        _ => None,
    }
}

/// The proof of an equation Lean states with one term on both sides,
/// `stated`: `rfl`, and of two functions on a set, `SameFunction f f A A`
/// (`Writer::function_equality`), the bridge's `SameFunction.refl f A`.
pub(super) fn identity_proof(stated: &Printed) -> Printed {
    if let TermKind::App { args, .. } = &stated.kind {
        if let (
            true,
            [super::doc::Arg::Explicit(f), _, super::doc::Arg::Explicit(set), _],
        ) = (is_same_function(stated), args.as_slice())
        {
            return Printed::applied(
                SAME_FUNCTION_REFL,
                Source::Bridge(BridgeModule::Functions),
                vec![f.clone(), set.clone()],
                LeanType::Prop,
            );
        }
    }
    Printed::constant("rfl", Source::Core, LeanType::Prop)
}

/// `{x : T | body}`: the members of type `ty` the body holds of, `letter`
/// standing for each.
pub(super) fn set_of(letter: &str, ty: LeanType, body: Printed) -> Printed {
    Printed::of(
        TermKind::Bound {
            form: super::doc::BoundForm::SetOf,
            letter: letter.to_string(),
            letter_ty: ty.clone(),
            body: Box::new(body),
        },
        LeanType::Set(Box::new(ty)),
    )
}

/// A count of a set in this form: a natural number, or in ℕ∞.
pub(crate) fn count_of(set: Printed, form: CountForm) -> Printed {
    let ty = match form {
        CountForm::Natural => LeanType::Num(Num::Nat),
        CountForm::Extended => LeanType::ENat,
    };
    Printed::of(
        TermKind::Count {
            set: Box::new(set),
            form,
        },
        ty,
    )
}

/// Whether a term counts, somewhere, a set not among `finite`: a count the
/// writer takes in ℕ∞. A count is of its own set: what that set's own
/// definition counts, |S| of {S ∈ 𝒫X : |S| = j}, is of a letter bound
/// there, which the set's writer counts by its binder.
pub fn counts_in_extended(finite: &FiniteSets, node: &Node) -> bool {
    if node.notation() == CARDINALITY {
        return node
            .children()
            .first()
            .is_none_or(|set| !is_finite(finite, set));
    }
    node.children()
        .iter()
        .any(|c| counts_in_extended(finite, c))
}

/// The parts `Writer::map_claim` writes for a line of this notation about
/// a map f from A to B, each with `_f`, `_A` and `_B` for those; None for
/// any other notation.
pub fn map_claim_parts(notation: &str) -> Option<&'static [&'static str]> {
    match notation {
        "function-type" => Some(&["Set.MapsTo _f _A _B"]),
        "one-to-one" => Some(&["Set.MapsTo _f _A _B", "Set.InjOn _f _A"]),
        "onto" => Some(&["Set.MapsTo _f _A _B", "Set.SurjOn _f _A _B"]),
        "one-to-one-onto" => Some(&[
            "Set.MapsTo _f _A _B",
            "Set.InjOn _f _A",
            "Set.SurjOn _f _A _B",
        ]),
        _ => None,
    }
}

/// The Lean type the sorts give a letter that is a set, a member of one or
/// a map between sets, its things of the type variable `things` gives it;
/// None for any other letter.
pub fn set_type_in(
    sorts: Option<&Sorts>,
    things: &ThingTypes,
    name: &str,
) -> Option<LetterType> {
    let ty = sorts.and_then(|s| s.get(name)).and_then(set_letter_type)?;
    Some(match ty {
        LetterType::Map { from, to } => LetterType::Map {
            from: from
                .into_iter()
                .map(|m| m.with_things(things.var(&ThingsOf::From(name.to_string()))))
                .collect(),
            to: to.with_things(things.var(&ThingsOf::To(name.to_string()))),
        },
        LetterType::Set(m) => {
            LetterType::Set(m.with_things_of(&things.things_of_letter(name)))
        }
        LetterType::Member(m) => {
            LetterType::Member(m.with_things_of(&things.things_of_letter(name)))
        }
        LetterType::Property(m) => {
            LetterType::Property(m.with_things_of(&things.things_of_letter(name)))
        }
        other => other,
    })
}

/// `a if c, b otherwise` as the notation's template writes it of numbers,
/// `@ite _ c (Classical.propDecidable c) a b`, the condition decided
/// classically; of the type `a` is.
pub fn decided_cases(c: Printed, a: Printed, b: Printed) -> Printed {
    let decided = Printed::applied(
        "Classical.propDecidable",
        Source::Mathlib,
        vec![c.clone()],
        LeanType::Prop,
    );
    let ty = a.ty.clone();
    let args = [
        Printed::of(TermKind::Elided, LeanType::Universe),
        c,
        decided,
        a,
        b,
    ];
    Printed {
        kind: TermKind::App {
            head: Box::new(Printed::head("ite", Source::Core)),
            args: args.into_iter().map(super::doc::Arg::Explicit).collect(),
            explicit: true,
        },
        ty,
    }
}

/// The Lean type of a letter of this sort where it is a set, a member of
/// one or a map between sets, its things of the first type variable; None
/// for any other sort.
pub fn set_letter_type(sort: &Sort) -> Option<LetterType> {
    match sort.full()? {
        Whole::Set(_) => Members::of_set(sort.full()?).map(LetterType::Set),
        Whole::Open => Some(LetterType::Member(Members::Things(0))),
        Whole::Property(inner) => Members::of(inner).map(LetterType::Property),
        Whole::Function(from, to) => {
            Some(LetterType::map(Members::of(from)?, Members::of(to)?))
        }
        _ => None,
    }
}

impl Writer<'_> {
    /// What the members of a set term are; None for a term that is no set
    /// this writer has a type for.
    pub fn members_of(&self, node: &Node) -> Option<Members> {
        if node.is_name() {
            return match self.letters.get(node.text().as_str()) {
                Some(LetterType::Set(m)) => Some(m.clone()),
                // A member of a set of sets, the t of t ∈ 𝒫A, is a set.
                Some(LetterType::Member(Members::Sets(m))) => Some((**m).clone()),
                // A group, or a subgroup of it, holds the group's elements.
                Some(LetterType::Group) => {
                    Some(Members::Elements(node.text().to_string()))
                }
                Some(LetterType::Subgroup(g)) => Some(Members::Elements(g.clone())),
                _ => None,
            };
        }
        // The plane, a line and a ray hold points, which are complex numbers.
        if matches!(&*node.notation_name(), "plane" | "line" | "ray") {
            return Some(Members::Numbers(Num::Complex));
        }
        match node.notation() {
            // gH holds elements of g's group.
            COSET => self.member_kind(node.children().first()?),
            // 𝔽₂[G] holds sums of G's elements.
            GROUP_RING => Some(Members::GroupRing(
                node.children().first()?.text().to_string(),
            )),
            SET_OPERATIONS | SET_BUILDER => {
                let first = match node.notation() {
                    SET_BUILDER => node.children().get(1)?,
                    _ => node.children().first()?,
                };
                self.set_members(first).or_else(|| {
                    node.children().get(1).and_then(|c| self.set_members(c))
                })
            }
            POWERSET => self
                .set_members(node.children().first()?)
                .map(|m| Members::Sets(Box::new(m))),
            // X × Y holds pairs of what X and Y hold.
            PRODUCT_SET => {
                let [x, y] = node.children() else {
                    return None;
                };
                Some(Members::Pairs {
                    first: Box::new(self.set_members(x)?),
                    second: Box::new(self.set_members(y)?),
                })
            }
            // The functions from X to Y hold functions on X.
            notations::FUNCTIONS_FROM => {
                let [from, to] = node.children() else {
                    return None;
                };
                Some(Members::Maps {
                    on: Box::new(self.set_term(from).built()?),
                    from: Box::new(self.set_members(from)?),
                    to: Box::new(self.set_members(to)?),
                })
            }
            // The permutations of X hold functions on X into X.
            notations::PERMUTATIONS => {
                let [on] = node.children() else {
                    return None;
                };
                let members = self.set_members(on)?;
                Some(Members::Maps {
                    on: Box::new(self.set_term(on).built()?),
                    from: Box::new(members.clone()),
                    to: Box::new(members),
                })
            }
            SINGLETON | LISTED_TWO | LISTED_THREE | LISTED_FOUR => node
                .children()
                .iter()
                .find_map(|c| self.member_kind(c))
                .or_else(|| {
                    node.children()
                        .iter()
                        .find_map(|c| self.as_function_member(c))
                })
                .or_else(|| self.numbers_held(node.children()))
                .or_else(|| self.sets_of_nothing(node.children())),
            // {E(s) : s ∈ Y} holds what E(s) is.
            SET_IMAGE => {
                let inner = self.set_image_inner(node)?;
                let term = node.children().first()?;
                inner
                    .member_kind(term)
                    .or_else(|| inner.numbers_held(slice::from_ref(term)))
            }
            // [a, b] and (a, b) hold real numbers.
            CLOSED_INTERVAL | OPEN_INTERVAL => Some(Members::Numbers(Num::Real)),
            // ⋃(x ∈ S) T and ⋂(x ∈ S) T hold what each T does, x a member
            // of S.
            INDEXED_UNION | INDEXED_INTERSECTION => {
                let [x, s, t] = node.children() else {
                    return None;
                };
                let mut inner = self.with_letters(self.letters.clone());
                inner
                    .letters
                    .insert(x.text().to_string(), self.set_members(s)?.letter());
                inner.set_members(t)
            }
            // A preimage holds what the map takes, an image what it gives.
            IMAGE => match self.preimage_of(node) {
                Some(f) => match self.letters.get(f.text().as_str()) {
                    Some(ty @ LetterType::Map { .. }) => Some(ty.map_of_one()?.from),
                    Some(ty) => Some(Members::Numbers(ty.of_one()?.from)),
                    None => None,
                },
                None => {
                    match self.letters.get(node.children().first()?.text().as_str()) {
                        Some(LetterType::Map { to, .. }) => Some(to.clone()),
                        Some(ty) => Some(Members::Numbers(ty.of_one()?.to)),
                        None => None,
                    }
                }
            },
            // The domain of f holds what f takes.
            DOMAIN => {
                let [f] = node.children() else {
                    return None;
                };
                self.taken_by(f)
            }
            // A map into sets applied, f(x) of f : A → 𝒫A, holds what each
            // of the sets it gives does.
            APPLICATION => {
                match self.letters.get(node.children().first()?.text().as_str()) {
                    Some(LetterType::Map {
                        to: Members::Sets(m),
                        ..
                    }) => Some((**m).clone()),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// What a set term holds, as `members_of` says, or for a number system
    /// standing as a set, ℤ of ℝ ∖ ℤ, its numbers. A number system alone is
    /// left out of `members_of`, where `x ∈ ℤ` is read as a letter's type.
    pub fn set_members(&self, node: &Node) -> Option<Members> {
        // A range, {a, …, b}, holds integers.
        if node.notation() == INTEGER_RANGE {
            return Some(Members::Numbers(Num::Int));
        }
        if let Some(Route::Built(ty)) = self.matrix_letter(node) {
            return Some(Members::Matrices(Box::new(ty.lean_type())));
        }
        self.members_of(node).or_else(|| {
            (node.notation() == NUMBER_SYSTEMS)
                .then(|| system_of(node))
                .flatten()
                .map(|s| Members::Numbers(set_type(s)))
        })
    }

    /// Numbers of the least type that holds all these terms, where every
    /// one is a number; None otherwise.
    fn numbers_held(&self, terms: &[Node]) -> Option<Members> {
        let mut at = Num::Int;
        for t in terms {
            if !self.is_number(t) {
                return None;
            }
            at = at.max(self.carrier(t).built()?);
        }
        Some(Members::Numbers(at))
    }

    /// A set of numbers written as a set of numbers of type `at`: a listed
    /// one with each member at that type, and any other as `set_term`
    /// writes it, where its members are already of that type.
    pub fn numbers_at(&self, set: &Node, at: Num) -> Route<Printed> {
        let listed = matches!(
            set.notation(),
            SINGLETON | LISTED_TWO | LISTED_THREE | LISTED_FOUR
        );
        // A narrower number system among wider numbers, ℚ among the reals:
        // the numbers its membership says are in it, as `in_system` writes
        // x ∈ ℚ of a real, `{x : ℝ | ∃ m : ℚ, (m : ℝ) = x}`.
        if let Some(system) = (set.notation() == NUMBER_SYSTEMS)
            .then(|| system_of(set))
            .flatten()
            .filter(|s| set_type(*s) < at)
        {
            let wide = self.num_type(at);
            let (narrow, positive) = match system {
                System::Type(n) => (self.num_type(n), false),
                System::Positive => (LeanType::Num(Num::Nat), true),
                System::NonNegative => (LeanType::Num(Num::Nat), false),
            };
            let m = Printed::letter("m", narrow.clone());
            let x = Printed::letter("x", wide.clone());
            let said = relation_of("=", Printed::cast(m.clone(), wide.clone()), x);
            let guard = positive
                .then(|| relation_of("<", Printed::numeral("0", narrow.clone()), m));
            let says = match (said, guard) {
                (Route::Built(s), None) => witnessed("m".to_string(), narrow, None, s),
                (Route::Built(s), Some(Route::Built(g))) => {
                    witnessed("m".to_string(), narrow, Some(g), s)
                }
                (Route::Declined(d), _) | (_, Some(Route::Declined(d))) => {
                    return Route::Declined(d)
                }
            };
            return Route::Built(set_of("x", wide, says));
        }
        if !listed {
            return match self.set_members(set) {
                Some(Members::Numbers(n)) if n == at => self.set_term(set),
                _ => Route::no(format!("a set of other than {} numbers", at.lean())),
            };
        }
        let mut members = Vec::new();
        for c in set.children() {
            match self.number_fixed(c, at) {
                Route::Built(p) => members.push(p),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        let of = LeanType::Set(Box::new(self.num_type(at)));
        Route::Built(Printed::cast(listed_set(members, of.clone()), of))
    }

    /// A member of a set of these, as Lean writes it: a number at the
    /// set's type, or a term as `set_term` writes it.
    pub fn element_term(&self, node: &Node, members: &Members) -> Route<Printed> {
        match (members, super::expr::pair_coordinates(node)) {
            (Members::Numbers(n), _) => self.number_fixed(node, *n),
            // A pair written out, each coordinate at the pairs' types.
            (Members::Pairs { first, second }, Some(pair)) => {
                self.pair_term(pair, &[(**first).clone(), (**second).clone()])
            }
            // A function as a member of a set of functions.
            (Members::Maps { .. }, _) => self.function_member(node),
            // ∅ as a member of a set of sets, a set of what those hold.
            (Members::Sets(_), _) if node.notation() == EMPTY_SET => {
                Route::Built(super::expr::empty_of_type(members.member_type()))
            }
            _ => self.set_term(node),
        }
    }

    /// A term given for a letter that is a member of a set: a function as a
    /// member of a set of functions, and any other as a set's member is
    /// written.
    pub fn member_given(&self, node: &Node) -> Route<Printed> {
        self.function_member(node)
    }

    /// A function as a member of a set of functions: a letter that is one of
    /// a set's members as it stands, and any other function f with domain X
    /// held to X, `heldTo f X`, the one Lean function the set has for it.
    fn function_member(&self, node: &Node) -> Route<Printed> {
        let composed = node.notation() == COMPOSITION && self.map_types(node).is_some();
        if self.member_map(node).is_some() || !(composed || self.is_function(node)) {
            return self.set_term(node);
        }
        let printed = match self.map_term(node).filter(|_| composed) {
            Some(composition) => Route::Built(composition),
            None => self.function_printed(node),
        };
        held_to(printed, self.the_domain(node))
    }

    /// A function f as a member of a set of functions on X, `on`, where the
    /// statement says of f no more than that: the f of "f ∈ the permutations
    /// of X" in the definition of one. Held to X, as `function_member` holds
    /// a function whose domain is known.
    pub fn member_on(&self, node: &Node, on: &Node) -> Route<Printed> {
        match self.the_domain(node) {
            Route::Declined(_) if self.member_map(node).is_none() && node.is_name() => {
                held_to(self.function_printed(node), self.set_term(on))
            }
            _ => self.function_member(node),
        }
    }

    /// What a term that is a member of a set of functions takes and gives: a
    /// letter σ of one, or a value j(g) of a map into one. None for any other
    /// term.
    pub(super) fn member_map(&self, f: &Node) -> Option<MapTypes> {
        match self.member_of_functions(f)? {
            Members::Maps { from, to, .. } => Some(MapTypes {
                from: (**from).clone(),
                to: (**to).clone(),
            }),
            _ => None,
        }
    }

    /// Whether a term is a member of a set of functions, which Lean writes as
    /// it stands (`function_member`).
    pub fn is_member_map(&self, f: &Node) -> bool {
        self.member_map(f).is_some()
    }

    /// The functions the term is one of, as `member_map` finds it.
    fn member_of_functions(&self, f: &Node) -> Option<&Members> {
        let functions = |m: &'_ Members| matches!(m, Members::Maps { .. });
        if let (APPLICATION, [map, _]) = (f.notation(), f.children()) {
            return match self.letters.get(map.text().as_str()) {
                Some(LetterType::Map { to, .. }) if map.is_name() => {
                    Some(to).filter(|to| functions(to))
                }
                _ => None,
            };
        }
        match self.letters.get(f.text().as_str()) {
            Some(LetterType::Member(m)) if f.is_name() => {
                Some(m).filter(|m| functions(m))
            }
            _ => None,
        }
    }

    /// What a map between sets takes and gives: a letter's, a member's of a
    /// set of functions, or a composition's, g ∘ f from what f takes to what
    /// g gives. None for any other term.
    pub fn map_types(&self, f: &Node) -> Option<MapTypes> {
        if let (COMPOSITION, [outer, inner]) = (f.notation(), f.children()) {
            return Some(MapTypes {
                from: self.map_types(inner)?.from,
                to: self.map_types(outer)?.to,
            });
        }
        let letter = self.letters.get(f.text().as_str()).filter(|_| f.is_name());
        letter
            .and_then(LetterType::map_of_one)
            .or_else(|| self.member_map(f))
    }

    /// A map as a member of the functions on its domain, the w of `{w}`:
    /// None for a term that is no map, or one no line gives a domain.
    fn as_function_member(&self, f: &Node) -> Option<Members> {
        let MapTypes { from, to } = self.map_types(f)?;
        Some(Members::Maps {
            on: Box::new(self.the_domain(f).built()?),
            from: Box::new(from),
            to: Box::new(to),
        })
    }

    /// What kind of member a term is: a letter of a set's members, or a set
    /// itself, a member of a set of sets.
    pub fn member_kind(&self, node: &Node) -> Option<Members> {
        if node.is_name() {
            match self.letters.get(node.text().as_str()) {
                Some(LetterType::Member(m)) => return Some(m.clone()),
                Some(LetterType::Identity(g)) => {
                    return Some(Members::Elements(g.clone()))
                }
                _ => {}
            }
        }
        // A pair is a member of the pairs of its coordinates' kinds.
        if let Some(pair) = super::expr::pair_coordinates(node) {
            let [first, second] = self.pair_types(pair, pair).built()?;
            return Some(Members::Pairs {
                first: Box::new(first),
                second: Box::new(second),
            });
        }
        // The one member of A a property holds of is a member of A.
        if let (THE_ONE_SUCH_THAT, [_, set, _]) = (node.notation(), node.children()) {
            return self.set_members(set);
        }
        // A value by cases is a member of what its first value is.
        if node.notation() == BY_CASES {
            return self.member_kind(node.children().first()?);
        }
        // a·b and a⁻¹ in a group are elements of it.
        if matches!(node.notation(), GROUP_OPERATION | GROUP_INVERSE) {
            return node.children().iter().find_map(|c| self.member_kind(c));
        }
        // So of 𝔽₂[G]: x + y and x·y of its elements, its 1 and 0, and an
        // element of G standing in it, by the group the checker's sort names.
        if matches!(
            node.notation(),
            RING_SUM | RING_PRODUCT | RING_ONE | RING_ZERO | ELEMENT_IN_RING
        ) {
            return ring_of(node).map(Members::GroupRing);
        }
        // gⁿ is an element of g's group.
        if node.notation() == GROUP_POWER {
            return self.member_kind(node.children().first()?);
        }
        if let Some(LetterType::Map { to, .. }) = node
            .children()
            .first()
            .and_then(|f| self.letters.get(f.text().as_str()))
        {
            // Of several arguments, a member of what it gives where that is
            // no number, which the number writer writes (`applied_to_several`).
            match node.notation() {
                APPLICATION => return Some(to.clone()),
                APPLICATION_TO_SEVERAL if !matches!(to, Members::Numbers(_)) => {
                    return Some(to.clone())
                }
                _ => {}
            }
        }
        // So is σ(x) of σ, a member of a set of functions.
        if node.notation() == APPLICATION {
            if let Some(map) = node.children().first().and_then(|f| self.member_map(f))
            {
                return Some(map.to);
            }
        }
        // g⁻¹(y) is a member of the set g maps from.
        let inverse = node.children().first().and_then(|f| self.inverted(f));
        if let Some(map) = inverse
            .and_then(|g| self.letters.get(g.text().as_str()))
            .and_then(LetterType::map_of_one)
        {
            if node.notation() == APPLICATION {
                return Some(map.from);
            }
        }
        self.members_of(node).map(|m| Members::Sets(Box::new(m)))
    }

    /// A set, a member of one, or a map, as Lean writes it.
    pub fn set_term(&self, node: &Node) -> Route<Printed> {
        // A set of matrices of one size is all of their Lean type.
        if let Some(Route::Built(ty)) = self.matrix_letter(node) {
            return Route::Built(Printed::cast(
                Printed::head("Set.univ", Source::Mathlib),
                LeanType::Set(Box::new(ty.lean_type())),
            ));
        }
        if node.is_name() {
            let name = super::names::letter(&node.text());
            return match self.letters.get(node.text().as_str()) {
                Some(
                    ty @ (LetterType::Set(_)
                    | LetterType::Member(_)
                    | LetterType::Map { .. }
                    | LetterType::Function { .. }),
                ) => Route::Built(Printed::letter(name, ty.lean_type())),
                // A group standing as a set is all of its elements; its
                // identity is Lean's 1 of it; a subgroup as a set is its
                // elements.
                Some(LetterType::Group) => {
                    let of = LeanType::Set(Box::new(LeanType::Elements(
                        node.text().to_string(),
                    )));
                    Route::Built(Printed::cast(
                        Printed::head("Set.univ", Source::Mathlib),
                        of,
                    ))
                }
                Some(LetterType::Identity(g)) => Route::Built(Printed::cast(
                    Printed::numeral("1", LeanType::Elements(g.clone())),
                    LeanType::Elements(g.clone()),
                )),
                Some(LetterType::Subgroup(g)) => Route::Built(Printed::cast(
                    Printed::letter(name, LeanType::Subgroup(g.clone())),
                    LeanType::Set(Box::new(LeanType::Elements(g.clone()))),
                )),
                _ => Route::no(format!("{} is no set, member or map", node.text())),
            };
        }
        // The plane is every point, and the line through two points and the
        // ray from the first through the second are the sets the bridges
        // define (`Geometry.line`, `Geometry.ray`).
        let of_points = LeanType::Set(Box::new(LeanType::Num(Num::Complex)));
        match &*node.notation_name() {
            "plane" => {
                return Route::Built(Printed::cast(
                    Printed::head("Set.univ", Source::Mathlib),
                    of_points,
                ))
            }
            which @ ("line" | "ray") => {
                if node.children().len() != 2 {
                    return Route::no(format!("{which} of other than two points"));
                }
                let mut p = Vec::new();
                for point in node.children() {
                    match self.number_fixed(point, Num::Complex) {
                        Route::Built(x) => p.push(x),
                        Route::Declined(d) => return Route::Declined(d),
                    }
                }
                let name = match which {
                    "line" => "LeanBridges.Geometry.line",
                    _ => "LeanBridges.Geometry.ray",
                };
                return Route::Built(Printed::applied(
                    name,
                    Source::Bridge(BridgeModule::Geometry),
                    p,
                    of_points,
                ));
            }
            _ => {}
        }
        // a·b, a⁻¹ and gH of a group: Mathlib's `*`, `⁻¹`, and the left
        // coset.
        match node.notation() {
            GROUP_OPERATION => {
                let p = match self.set_parts(node, 2) {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let ty = p[0].ty.clone();
                return Route::Built(Printed {
                    kind: TermKind::Infix {
                        op: super::doc::Op::TIMES,
                        lhs: Box::new(p[0].clone()),
                        rhs: Box::new(p[1].clone()),
                    },
                    ty,
                });
            }
            GROUP_INVERSE => {
                let p = match self.set_parts(node, 1) {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let ty = p[0].ty.clone();
                return Route::Built(Printed {
                    kind: TermKind::Postfix {
                        mark: super::doc::PostfixMark::Inverse,
                        inner: Box::new(p[0].clone()),
                    },
                    ty,
                });
            }
            // 𝔽₂[G] is all of its Lean type.
            GROUP_RING => {
                let Some(members) = self.members_of(node) else {
                    return Route::no("the ring of no group");
                };
                return Route::Built(Printed::cast(
                    Printed::head("Set.univ", Source::Mathlib),
                    LeanType::Set(Box::new(members.member_type())),
                ));
            }
            RING_SUM | RING_PRODUCT => {
                let p = match self.set_parts(node, 2) {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let ty = p[0].ty.clone();
                return Route::Built(Printed {
                    kind: TermKind::Infix {
                        op: match node.notation() {
                            RING_SUM => super::doc::Op::PLUS,
                            _ => super::doc::Op::TIMES,
                        },
                        lhs: Box::new(p[0].clone()),
                        rhs: Box::new(p[1].clone()),
                    },
                    ty,
                });
            }
            // The ring's 1 and 0, told their type, which a numeral beside
            // nothing else gives Lean no other way.
            RING_ONE | RING_ZERO => {
                let Some(group) = ring_of(node) else {
                    return Route::no("a 1 or 0 of a ring no line names");
                };
                let numeral = match node.notation() {
                    RING_ONE => "1",
                    _ => "0",
                };
                let ty = LeanType::GroupRing(group);
                return Route::Built(Printed::cast(
                    Printed::numeral(numeral, ty.clone()),
                    ty,
                ));
            }
            ELEMENT_IN_RING => {
                let Some(group) = ring_of(node) else {
                    return Route::no("an element of a ring no line names");
                };
                let p = match self.set_parts(node, 1) {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                };
                return Route::Built(Printed::applied(
                    super::expr::ELEMENT_OF_RING,
                    Source::Bridge(BridgeModule::GroupRings),
                    p,
                    LeanType::GroupRing(group),
                ));
            }
            // gⁿ is `g ^ n` with n an integer, whatever system the page puts
            // it in, so that a power has one form.
            GROUP_POWER => {
                let [base, exponent] = node.children() else {
                    return Route::no("a power of other than two parts");
                };
                let base = match self.set_term(base) {
                    Route::Built(base) => base,
                    declined => return declined,
                };
                // Lean reads `g ^ -n` as no term: its `^` binds tighter than
                // its negation.
                let exponent = match self.number_fixed(exponent, Num::Int) {
                    Route::Built(e) => at_least(e, 76),
                    declined => return declined,
                };
                let ty = base.ty.clone();
                return Route::Built(Printed {
                    kind: TermKind::Infix {
                        op: super::doc::Op::POWER,
                        lhs: Box::new(base),
                        rhs: Box::new(exponent),
                    },
                    ty,
                });
            }
            // gH is the image of H under h ↦ g·h, as Mathlib's left coset
            // g • H is defined, written so that no scope need be opened.
            COSET => {
                let p = match self.set_parts(node, 2) {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let ty = p[1].ty.clone();
                let section = Printed {
                    kind: TermKind::Section {
                        op: super::doc::Op::TIMES,
                        left: Box::new(p[0].clone()),
                    },
                    ty: None,
                };
                return relation_of(
                    "''",
                    section,
                    super::expr::as_argument(p[1].clone()),
                )
                .map(|whole| Printed { ty, ..whole });
            }
            // F(x) if x ∈ A, G(x) otherwise, of things: as the notation's
            // template writes it of numbers, the condition decided
            // classically.
            BY_CASES => {
                let [first, condition, otherwise] = node.children() else {
                    return Route::no("a define by cases of other than three parts");
                };
                let (a, b) = match (self.set_term(first), self.set_term(otherwise)) {
                    (Route::Built(a), Route::Built(b)) => (a, b),
                    (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                        return Route::Declined(d)
                    }
                };
                return self.formula(condition).map(|c| decided_cases(c, a, b));
            }
            _ => {}
        }
        // A number system standing as a set: all of its type, or for the
        // page's ℕ and ℕ₀ the integers above and from 0, so that a map from
        // them into ℤ, or a set of them an integer is said to be in, has
        // one type in and out.
        if let Some(system) = (node.notation() == NUMBER_SYSTEMS)
            .then(|| system_of(node))
            .flatten()
        {
            let int = LeanType::Num(Num::Int);
            let Some(order) = system.order() else {
                let of = LeanType::Set(Box::new(LeanType::Num(letter_type(system))));
                return Route::Built(Printed::cast(
                    Printed::head("Set.univ", Source::Mathlib),
                    of,
                ));
            };
            let n = Printed::letter("n", int.clone());
            return relation_of(order, Printed::numeral("0", int.clone()), n)
                .map(|bound| set_of("n", int, bound));
        }
        let parts = |want: usize| self.set_parts(node, want);
        match node.notation() {
            SET_OPERATIONS => {
                // Of sets of numbers, both at the wider of their types: ℝ ∖
                // {2} is `Set.univ \ ({2} : Set ℝ)`.
                let numbers: Option<Num> = node
                    .children()
                    .iter()
                    .map(|c| match self.set_members(c) {
                        Some(Members::Numbers(n)) => Some(n),
                        _ => None,
                    })
                    .collect::<Option<Vec<Num>>>()
                    .and_then(|ns| ns.into_iter().max());
                let p = match numbers {
                    Some(at) => {
                        let mut out = Vec::new();
                        for c in node.children() {
                            match self.numbers_at(c, at) {
                                Route::Built(x) => out.push(x),
                                Route::Declined(d) => return Route::Declined(d),
                            }
                        }
                        out
                    }
                    None => match parts(2) {
                        Route::Built(p) => p,
                        Route::Declined(d) => return Route::Declined(d),
                    },
                };
                // Lean's ∪ binds at 65 and ∩ and \ at 70, and reads no ∩
                // beside a \ unbracketed, so an operation inside another is
                // bracketed whatever it is.
                let op = match &*node.spelling().text() {
                    "∪" => "∪",
                    "∩" => "∩",
                    "∖" => "\\",
                    other => return Route::no(format!("the set operation {other}")),
                };
                let Some(op) = super::doc::Op::of(op) else {
                    return Route::no(format!("the set operation {op}"));
                };
                let inside = |p: &Printed| match p.prec() <= op.prec {
                    true => super::tactics::bracket(p.clone()),
                    false => p.clone(),
                };
                Route::Built(Printed {
                    kind: TermKind::Infix {
                        op,
                        lhs: Box::new(inside(&p[0])),
                        rhs: Box::new(inside(&p[1])),
                    },
                    ty: p[0].ty.clone(),
                })
            }
            // X × Y, the pairs from X and Y: Mathlib's `X ×ˢ Y`, each side
            // bracketed where it is an operation itself.
            PRODUCT_SET => {
                let p = match parts(2) {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let Some(op) = super::doc::Op::of("×ˢ") else {
                    return Route::no("the product of two sets");
                };
                let inside = |p: &Printed| match p.prec() <= op.prec {
                    true => super::tactics::bracket(p.clone()),
                    false => p.clone(),
                };
                let ty = match self.members_of(node) {
                    Some(m) => Some(LeanType::Set(Box::new(m.member_type()))),
                    None => return Route::no("a product of sets with no Lean type"),
                };
                Route::Built(Printed {
                    kind: TermKind::Infix {
                        op,
                        lhs: Box::new(inside(&p[0])),
                        rhs: Box::new(inside(&p[1])),
                    },
                    ty,
                })
            }
            // (a, b), a pair: each coordinate of its type (`pair_types`).
            PAIR => {
                let Some(pair) = super::expr::pair_coordinates(node) else {
                    return Route::no("a pair of other than two coordinates");
                };
                match self.pair_types(pair, pair) {
                    Route::Built(types) => self.pair_term(pair, &types),
                    Route::Declined(d) => Route::Declined(d),
                }
            }
            // [a, b] and (a, b), the reals from a to b, ends in or out.
            interval @ (CLOSED_INTERVAL | OPEN_INTERVAL) => {
                let [from, to] = node.children() else {
                    return Route::no("an interval of other than two ends");
                };
                let lean = match interval {
                    CLOSED_INTERVAL => "Set.Icc",
                    _ => "Set.Ioo",
                };
                match (
                    self.number_fixed(from, Num::Real),
                    self.number_fixed(to, Num::Real),
                ) {
                    (Route::Built(a), Route::Built(b)) => {
                        let of = LeanType::Set(Box::new(LeanType::Num(Num::Real)));
                        Route::Built(Printed::cast(
                            Printed::applied(
                                lean,
                                Source::Mathlib,
                                vec![a, b],
                                of.clone(),
                            ),
                            of,
                        ))
                    }
                    (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                        Route::Declined(d)
                    }
                }
            }
            // {a, …, b}, the integers from a to b.
            INTEGER_RANGE => {
                let [from, to] = node.children() else {
                    return Route::no("a range of other than two ends");
                };
                match (
                    self.number_fixed(from, Num::Int),
                    self.number_fixed(to, Num::Int),
                ) {
                    (Route::Built(a), Route::Built(b)) => {
                        let of = LeanType::Set(Box::new(LeanType::Num(Num::Int)));
                        Route::Built(Printed::cast(
                            Printed::applied(
                                "Set.Icc",
                                Source::Mathlib,
                                vec![a, b],
                                of.clone(),
                            ),
                            of,
                        ))
                    }
                    (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                        Route::Declined(d)
                    }
                }
            }
            POWERSET => match parts(1) {
                Route::Built(p) => {
                    // 𝒫∅ says nothing of what ∅ holds, which Lean must be
                    // told: `𝒫 (∅ : Set α)` (`empty_told`).
                    let inner = match node.children().first() {
                        Some(c) if c.notation() == EMPTY_SET => self.empty_told(),
                        _ => p[0].clone(),
                    };
                    let ty = inner.ty.clone().map(|t| LeanType::Set(Box::new(t)));
                    Route::Built(Printed {
                        kind: TermKind::Prefix {
                            mark: super::doc::PrefixMark::Powerset,
                            inner: Box::new(inner),
                        },
                        ty,
                    })
                }
                Route::Declined(d) => Route::Declined(d),
            },
            EMPTY_SET => Route::Built(Printed::head("∅", Source::Core)),
            SINGLETON | LISTED_TWO | LISTED_THREE | LISTED_FOUR => {
                // Ascribed its type, which Lean cannot take from a member
                // alone: `{u, w}` of things of α is `({u, w} : Set α)`.
                let Some(members) = self.members_of(node) else {
                    return Route::no("a listed set of members with no Lean type");
                };
                self.listed(node, &members)
            }
            IMAGE if self.preimage_of(node).is_some() => self.preimage(node),
            // f[{1, 2}] of a function on numbers: the set at the type the
            // function takes, which may be wider than its own members'.
            IMAGE
                if matches!(
                    node.children()
                        .first()
                        .and_then(|f| self.letters.get(f.text().as_str())),
                    Some(LetterType::Function { .. })
                ) =>
            {
                let [f, set] = node.children() else {
                    return Route::no("an image of other than a map and a set");
                };
                let Some(FunctionTypes { from, .. }) = self
                    .letters
                    .get(f.text().as_str())
                    .and_then(LetterType::of_one)
                else {
                    return Route::no("an image under no function of one argument");
                };
                match self.numbers_at(set, from) {
                    Route::Built(s) => {
                        self.image_within(f, &s).map(|p| self.image_typed(node, p))
                    }
                    Route::Declined(d) => Route::Declined(d),
                }
            }
            IMAGE => match (node.children(), parts(2)) {
                ([f, _], Route::Built(p)) => self
                    .image_within(f, &p[1])
                    .map(|p| self.image_typed(node, p)),
                (_, Route::Built(_)) => {
                    Route::no("an image of other than a map and a set")
                }
                (_, Route::Declined(d)) => Route::Declined(d),
            },
            SET_BUILDER => self.set_builder(node),
            // ⋃(x ∈ S) T, the union of T as x runs over S: `⋃ x ∈ S, T`;
            // ⋂(x ∈ S) T, the intersection, `⋂ x ∈ S, T`, which over an
            // empty S is everything of T's type, as the notation reads it.
            name @ (INDEXED_UNION | INDEXED_INTERSECTION) => {
                let [x, s, t] = node.children() else {
                    return Route::no("a union of other than three parts");
                };
                let Some(over) = self.set_members(s) else {
                    return Route::no("a union over a set with no Lean type");
                };
                let mut inner = self.with_letters(self.letters.clone());
                inner.letters.insert(x.text().to_string(), over.letter());
                match (self.set_term(s), inner.set_term(t)) {
                    (Route::Built(a), Route::Built(b)) => {
                        let ty = b.ty.clone();
                        let set = Box::new(a);
                        let form = match name {
                            INDEXED_UNION => super::doc::BoundForm::Union { set },
                            _ => super::doc::BoundForm::Inter { set },
                        };
                        Route::Built(Printed {
                            kind: TermKind::Bound {
                                form,
                                letter: super::names::letter(&x.text()),
                                letter_ty: over.letter().lean_type(),
                                body: Box::new(b),
                            },
                            ty,
                        })
                    }
                    (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                        Route::Declined(d)
                    }
                }
            }
            SET_IMAGE => self.set_image(node),
            APPLICATION => self.map_applied(node),
            APPLICATION_TO_SEVERAL => self.member_applied_to_several(node),
            notations::FUNCTIONS_FROM => self.functions_set(node),
            notations::PERMUTATIONS => self.permutations_set(node),
            DOMAIN => match node.children() {
                [f] => self.the_domain(f),
                _ => Route::no("the domain of other than one function"),
            },
            THE_ONE_SUCH_THAT => self.description(node),
            other => Route::no(format!("{} as a set", other.name())),
        }
    }

    /// What a function takes: a map letter's members, a function letter's
    /// numbers, or the members of the set a map given by its values runs
    /// over. None for anything else.
    fn taken_by(&self, f: &Node) -> Option<Members> {
        if let (MAP, [_, set, _]) = (f.notation(), f.children()) {
            return self.set_members(set);
        }
        // Functions combined at each point take what the first takes, as
        // every function they combine does (`pointwise_applied`).
        if let Some(p) = Pointwise::of(f) {
            return self.taken_by(p.functions().first()?);
        }
        // A symbol a define gives by recursion takes what the function in
        // its slot does.
        if let Some(applied) = self.symbol_applied(f) {
            return self.taken_by(applied.slot);
        }
        match self.letters.get(f.text().as_str()) {
            Some(ty @ LetterType::Map { .. }) => Some(ty.map_of_one()?.from),
            Some(ty @ LetterType::Function { .. }) => {
                Some(Members::Numbers(ty.of_one()?.from))
            }
            _ => self.member_map(f).map(|m| m.from),
        }
    }

    /// `the x ∈ A such that P`, the one member of A that P holds of: the
    /// bridges' `the A (fun x => P)` (`Reasoning.lean`), of the type A's
    /// members are, its letter's type found by Lean from A's.
    pub fn description(&self, node: &Node) -> Route<Printed> {
        let [x, set, body] = node.children() else {
            return Route::no(
                "a description of other than a letter, a set and a property",
            );
        };
        let Some(members) = self.set_members(set) else {
            return Route::no("a description over a set with no Lean type");
        };
        let over = match self.set_term(set) {
            Route::Built(s) => s,
            Route::Declined(d) => return Route::Declined(d),
        };
        let mut inner = self.with_letters(self.letters.clone());
        inner.letters.insert(x.text().to_string(), members.letter());
        let property = match inner.formula(body) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        let property = Printed {
            kind: TermKind::Lambda {
                letters: vec![super::names::letter(&x.text())],
                body: Box::new(property),
            },
            ty: Some(LeanType::Fun {
                from: Box::new(members.member_type()),
                to: Box::new(LeanType::Prop),
            }),
        };
        Route::Built(Printed::applied(
            THE,
            Source::Bridge(BridgeModule::Reasoning),
            vec![over, super::tactics::bracket(property)],
            members.member_type(),
        ))
    }

    /// `the domain of f`: the set f is defined on (`domain_of`), or the set
    /// a map given by its values runs over. A define's function no line
    /// types has a set of its own beside it, held as its domain (`items`).
    pub fn the_domain(&self, f: &Node) -> Route<Printed> {
        if let (MAP, [_, set, _]) = (f.notation(), f.children()) {
            return self.set_term(set);
        }
        // Functions combined at each point are defined where each function
        // they combine is: `D ∩ E` of two, f's own beside a number.
        if let Some(p) = Pointwise::of(f) {
            return match p.functions().as_slice() {
                [one] => self.the_domain(one),
                [first, second] => {
                    match (self.the_domain(first), self.the_domain(second)) {
                        (Route::Built(d), Route::Built(e)) => {
                            let Some(op) = super::doc::Op::of("∩") else {
                                return Route::no("the set operation ∩");
                            };
                            let inside = |p: Printed| match p.prec() <= op.prec {
                                true => super::tactics::bracket(p),
                                false => p,
                            };
                            Route::Built(Printed {
                                ty: d.ty.clone(),
                                kind: TermKind::Infix {
                                    op,
                                    lhs: Box::new(inside(d)),
                                    rhs: Box::new(inside(e)),
                                },
                            })
                        }
                        (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                            Route::Declined(d)
                        }
                    }
                }
                _ => Route::no("a combination at each point of no function"),
            };
        }
        // g ∘ f is defined where f is, and a member of the functions from X
        // on X.
        if let (COMPOSITION, [_, inner]) = (f.notation(), f.children()) {
            return self.the_domain(inner);
        }
        if let Some(Members::Maps { on, .. }) = self.member_of_functions(f) {
            return Route::Built((**on).clone());
        }
        // A symbol a define gives by recursion: the second half of the pair
        // its define's function gives at its index (`symbol_pair`).
        if self.symbol_applied(f).is_some() {
            let ty = self
                .taken_by(f)
                .map(|m| LeanType::Set(Box::new(m.member_type())));
            return self
                .symbol_pair(f)
                .map(|pair| symbols::half(pair, symbols::Half::Domain, ty));
        }
        match self.domain_of(&f.text()) {
            Some(d) => Route::Built(d),
            None => Route::no(format!(
                "the domain of {}, which no line types",
                self.grammar.print(f)
            )),
        }
    }

    /// The functions from X to Y as a set: the bridges' `functions_from X
    /// Y`, those that take X into Y and have one value everywhere off X. A
    /// page's function has values on X alone, so each of these is one
    /// function of the page's, and the set has as many members as the
    /// page's, X empty among them.
    fn functions_set(&self, node: &Node) -> Route<Printed> {
        let [from, to] = node.children() else {
            return Route::no("the functions from other than two sets");
        };
        let Some(members) = self.members_of(node) else {
            return Route::no("the functions between sets with no Lean type");
        };
        match (self.set_term(from), self.set_term(to)) {
            (Route::Built(x), Route::Built(y)) => Route::Built(Printed::applied(
                FUNCTIONS_FROM,
                Source::Bridge(BridgeModule::Functions),
                vec![x, y],
                LeanType::Set(Box::new(members.member_type())),
            )),
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        }
    }

    /// The permutations of X as a set: functions on X, as the functions
    /// from X to Y are, that take X one-to-one onto X, the
    /// bridges' `permutations X`.
    fn permutations_set(&self, node: &Node) -> Route<Printed> {
        let [set] = node.children() else {
            return Route::no("the permutations of other than one set");
        };
        let Some(members) = self.members_of(node) else {
            return Route::no("the permutations of a set with no Lean type");
        };
        self.set_term(set).map(|x| {
            Printed::applied(
                PERMUTATIONS,
                Source::Bridge(BridgeModule::Functions),
                vec![x],
                LeanType::Set(Box::new(members.member_type())),
            )
        })
    }

    /// The map letter whose inverse an image is taken under, the f of
    /// f⁻¹[Z]; None for any other image.
    fn preimage_of<'n>(&self, node: &'n Node) -> Option<&'n Node> {
        self.inverted(node.children().first()?)
    }

    /// The map letter a term is the inverse of, the g of g⁻¹; None for any
    /// other term.
    fn inverted<'n>(&self, node: &'n Node) -> Option<&'n Node> {
        let [g] = node.children() else {
            return None;
        };
        let inverse = node.notation() == notations::INVERSE
            && matches!(
                self.letters.get(g.text().as_str()),
                Some(LetterType::Map { .. } | LetterType::Function { .. })
            );
        inverse.then_some(g)
    }

    /// f[Y], what f sends the members of Y in its domain D to, as set.mm
    /// takes it: `f '' (D ∩ Y)`. Lean's f is total, and its image of all of
    /// Y would hold values the page's f does not have.
    fn image_within(&self, f: &Node, set: &Printed) -> Route<Printed> {
        let Some(domain) = self.domain_of(&f.text()) else {
            return Route::no(format!(
                "an image under {}, whose domain no line gives",
                f.text()
            ));
        };
        // The function is a term of the notation, not text, so that a
        // value put for its letter, the citing page's F for an item's f,
        // stands in its place.
        let function = Printed {
            kind: TermKind::Letter(super::names::letter(&f.text())),
            ty: None,
        };
        let within =
            match relation_of("∩", super::expr::as_argument(domain), set.clone()) {
                Route::Built(w) => w,
                Route::Declined(d) => return Route::Declined(d),
            };
        relation_of("''", function, super::tactics::bracket(within)).map(|whole| {
            Printed {
                ty: set.ty.clone(),
                ..whole
            }
        })
    }

    /// The set a map or function is defined on, as Lean writes it: the one
    /// a line gives it, or for a function given between number systems,
    /// all of its type; None for any other letter.
    pub fn domain_of(&self, f: &str) -> Option<Printed> {
        if let Some(d) = self.domains.get(f) {
            return Some(d.clone());
        }
        match self.letters.get(f).and_then(LetterType::of_one) {
            Some(FunctionTypes { from, .. }) if from != Num::Nat => {
                let of = LeanType::Set(Box::new(LeanType::Num(from)));
                Some(Printed::cast(
                    Printed::head("Set.univ", Source::Mathlib),
                    of,
                ))
            }
            _ => None,
        }
    }

    /// f⁻¹[Z], what f sends into Z, taken within f's domain A as set.mm
    /// takes it: `A ∩ f ⁻¹' Z`.
    fn preimage(&self, node: &Node) -> Route<Printed> {
        let (Some(f), Some(z)) = (self.preimage_of(node), node.children().get(1))
        else {
            return Route::no("a preimage of other than a map and a set");
        };
        let Some(domain) = self.domain_of(&f.text()) else {
            return Route::no(format!(
                "a preimage under {}, whose domain no line gives",
                f.text()
            ));
        };
        match self.set_term(z) {
            Route::Built(z) => {
                let ty = domain.ty.clone();
                let function = Printed {
                    kind: TermKind::Letter(super::names::letter(&f.text())),
                    ty: None,
                };
                let sent =
                    match relation_of("⁻¹'", function, super::expr::as_argument(z)) {
                        Route::Built(s) => s,
                        Route::Declined(d) => return Route::Declined(d),
                    };
                relation_of("∩", super::expr::as_argument(domain), sent)
                    .map(|whole| Printed { ty, ..whole })
            }
            Route::Declined(d) => Route::Declined(d),
        }
    }

    /// Each part of a set term, written as a set's, where it has `want`.
    fn set_parts(&self, node: &Node, want: usize) -> Route<Vec<Printed>> {
        if node.children().len() != want {
            return Route::no(format!(
                "{} of {} parts",
                node.notation_name(),
                node.children().len()
            ));
        }
        let mut out = Vec::new();
        for c in node.children() {
            match self.set_term(c) {
                Route::Built(p) => out.push(p),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        Route::Built(out)
    }

    /// {t ∈ X : P(t)}, `{t ∈ X | P t}`: the letter a member of X's, and
    /// the condition read with it.
    fn set_builder(&self, node: &Node) -> Route<Printed> {
        let [letter, set, body] = node.children() else {
            return Route::no("a set-builder of other than three parts");
        };
        self.set_built(letter, set, body)
    }

    /// The set of the members `letter` of `set` that meet `body`, as a
    /// set-builder writes it, and as a sum over a condition runs over it.
    pub(crate) fn set_built(
        &self,
        letter: &Node,
        set: &Node,
        body: &Node,
    ) -> Route<Printed> {
        let Some(members) = self.set_members(set) else {
            return Route::no("a set-builder over a set with no Lean type");
        };
        let mut inner = self.with_letters(self.letters.clone());
        inner
            .letters
            .insert(letter.text().to_string(), members.letter());
        inner.wholes.shift_remove(&*letter.text());
        // The letter bound here is a set of its own, finite where its
        // binder makes it so, S of {S ∈ 𝒫X : …} of a finite X, as a "for
        // all" over the set binds it (`citing::finite::bound_letter`).
        let bound = finite::key(letter);
        inner.finite.shift_remove(&bound);
        if let Some(why) = finite::bound_letter(&self.finite, letter, set) {
            inner.finite.insert(bound, why);
        }
        // A member of ℕ, ℕ₀ or a range from 0 or 1 is in that system, as a
        // letter a line puts there is.
        let system = match super::expr::system_of(set) {
            Some(s) => Some(s),
            None if set.notation() == INTEGER_RANGE => {
                Some(super::expr::range_letter_system(set))
            }
            None => None,
        };
        if let Some(
            s @ (super::expr::System::Positive | super::expr::System::NonNegative),
        ) = system
        {
            inner.introduce(&letter.text(), s);
        }
        let condition = match inner.formula(body) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        let name = super::names::letter(&letter.text());
        // Over a number system, the numbers of its type: {n ∈ ℤ : P(n)} is
        // `{n : ℤ | P n}`, and the page's ℕ and ℕ₀, integers here as
        // `set_term` writes them, add that n is above or from 0.
        if let Some(system) = (set.notation() == NUMBER_SYSTEMS)
            .then(|| system_of(set))
            .flatten()
        {
            let ty = LeanType::Num(set_type(system));
            let body = match system.order() {
                Some(order) => {
                    let bound = match relation_of(
                        order,
                        Printed::numeral("0", ty.clone()),
                        Printed::letter(name.clone(), ty.clone()),
                    ) {
                        Route::Built(b) => b,
                        Route::Declined(d) => return Route::Declined(d),
                    };
                    match relation_of("∧", bound, condition) {
                        Route::Built(b) => b,
                        Route::Declined(d) => return Route::Declined(d),
                    }
                }
                None => condition,
            };
            return Route::Built(set_of(&name, ty, body));
        }
        let domain = match self.set_term(set) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        let ty = domain.ty.clone();
        let Some(LeanType::Set(member)) = ty.clone() else {
            return Route::no("a set-builder over a set with no type of members");
        };
        Route::Built(Printed {
            kind: TermKind::Bound {
                form: super::doc::BoundForm::SetOfMember {
                    set: Box::new(domain),
                },
                letter: name,
                letter_ty: *member,
                body: Box::new(condition),
            },
            ty,
        })
    }

    /// The writer a set-image's term is read with, {E(s) : s ∈ Y}: its
    /// letter a member of Y's kind. None where Y is no set this writer has
    /// a type for.
    fn set_image_inner(&self, node: &Node) -> Option<Writer<'_>> {
        let [_, letter, set] = node.children() else {
            return None;
        };
        let members = self.set_members(set)?;
        let mut inner = self.with_letters(self.letters.clone());
        inner
            .letters
            .insert(letter.text().to_string(), members.letter());
        Some(inner)
    }

    /// {E(s) : s ∈ Y}, what E(s) is as s runs over Y: Mathlib's image of the
    /// function s ↦ E(s), `(fun s => E s) '' Y`.
    fn set_image(&self, node: &Node) -> Route<Printed> {
        let [term, letter, set] = node.children() else {
            return Route::no("a set-image of other than three parts");
        };
        let (Some(inner), Some(members)) =
            (self.set_image_inner(node), self.members_of(node))
        else {
            return Route::no("a set-image over a set with no Lean type");
        };
        // The letter is told the type of the set it runs over, which its
        // body alone may not fix: n of {p·n : n ∈ ℕ} is a natural number.
        let Some(over) = self.set_members(set) else {
            return Route::no("a set-image over a set with no Lean type");
        };
        match (inner.element_term(term, &members), self.set_term(set)) {
            (Route::Built(t), Route::Built(y)) => {
                let rule = Printed::of(
                    TermKind::Quantified {
                        quant: super::doc::Quant::Fun,
                        letter: super::names::letter(&letter.text()),
                        letter_ty: over.letter().lean_type(),
                        guard: None,
                        body: Box::new(t),
                        bounded: false,
                    },
                    LeanType::Fun {
                        from: Box::new(over.letter().lean_type()),
                        to: Box::new(members.member_type()),
                    },
                );
                relation_of("''", rule, super::expr::as_argument(y)).map(|whole| {
                    Printed {
                        ty: Some(LeanType::Set(Box::new(members.member_type()))),
                        ..whole
                    }
                })
            }
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        }
    }

    /// f(x) of a map: its value, a member of the set it maps into.
    fn map_applied(&self, node: &Node) -> Route<Printed> {
        let [f, x] = node.children() else {
            return Route::no("a map applied to other than one argument");
        };
        // g⁻¹(y): the thing in g's domain that g sends to y.
        if let Some(g) = self.inverted(f) {
            let Some(domain) = self.domains.get(g.text().as_str()) else {
                return Route::no(format!(
                    "{}⁻¹, whose domain no line gives",
                    g.text()
                ));
            };
            let from = self
                .letters
                .get(g.text().as_str())
                .map(LetterType::lean_type);
            let letter = Printed {
                kind: TermKind::Letter(super::names::letter(&g.text())),
                ty: from,
            };
            let domain = domain.clone();
            return self.set_term(x).map(|p| {
                let ty = domain.ty.clone();
                Printed {
                    kind: TermKind::App {
                        head: Box::new(Printed::head(
                            INVERSE,
                            Source::Bridge(BridgeModule::Functions),
                        )),
                        args: [letter, domain, p]
                            .into_iter()
                            .map(super::doc::Arg::Explicit)
                            .collect(),
                        explicit: false,
                    },
                    ty,
                }
            });
        }
        let Some(map) = self.map_term(f) else {
            return Route::no(format!("{} applied, which is no map", f.text()));
        };
        let (from, to) = match self
            .letters
            .get(f.text().as_str())
            .and_then(LetterType::map_of_one)
            .or_else(|| self.member_map(f))
        {
            Some(MapTypes { from, to }) => (Some(from), Some(to.member_type())),
            None => (None, None),
        };
        // A map from numbers, v : ℕ₀ → V, takes a number, v(0), and one from
        // pairs a pair.
        let argument = match from {
            Some(takes) => self.element_term(x, &takes),
            None => self.set_term(x),
        };
        argument.map(|p| Printed {
            kind: TermKind::App {
                head: Box::new(map),
                args: vec![super::doc::Arg::Explicit(p)],
                explicit: false,
            },
            ty: to,
        })
    }

    /// A map as Lean writes it applied: a map letter, g ∘ f of maps,
    /// `(g ∘ f)`, or g⁻¹ of a map letter whose domain a line gives, the
    /// bridges' `inverse g D`; None for anything else.
    pub fn map_term(&self, f: &Node) -> Option<Printed> {
        if let Some(g) = self.inverted(f) {
            let domain = self.domains.get(g.text().as_str())?.clone();
            let g_ty = self.letters.get(g.text().as_str());
            let letter = Printed {
                kind: TermKind::Letter(super::names::letter(&g.text())),
                ty: g_ty.map(LetterType::lean_type),
            };
            // g⁻¹ takes what g gives back to what g takes.
            let ty = match g_ty.and_then(LetterType::map_of_one) {
                Some(MapTypes { from, to }) => {
                    Some(LetterType::map(to, from).lean_type())
                }
                None => g_ty.map(LetterType::lean_type),
            };
            return Some(Printed {
                kind: TermKind::App {
                    head: Box::new(Printed::head(
                        INVERSE,
                        Source::Bridge(BridgeModule::Functions),
                    )),
                    args: [letter, domain]
                        .into_iter()
                        .map(super::doc::Arg::Explicit)
                        .collect(),
                    explicit: false,
                },
                ty,
            });
        }
        if f.is_name() {
            return match self.letters.get(f.text().as_str()) {
                Some(
                    ty @ (LetterType::Map { .. }
                    | LetterType::Member(Members::Maps { .. })),
                ) => Some(Printed::letter(
                    super::names::letter(&f.text()),
                    ty.lean_type(),
                )),
                _ => None,
            };
        }
        match (f.notation(), f.children()) {
            (APPLICATION, _) if self.member_map(f).is_some() => {
                self.set_term(f).built().map(super::tactics::bracket)
            }
            (COMPOSITION, [g, inner]) => {
                let (outer, inner) = (self.map_term(g)?, self.map_term(inner)?);
                let ty = outer.ty.clone();
                let composed = Printed {
                    kind: TermKind::Infix {
                        op: super::doc::Op::COMPOSE,
                        lhs: Box::new(outer),
                        rhs: Box::new(inner),
                    },
                    ty: ty.clone(),
                };
                Some(Printed {
                    kind: TermKind::Paren(Box::new(composed)),
                    ty,
                })
            }
            _ => None,
        }
    }

    /// What a map between sets is: `f : A → B` is `Set.MapsTo f A B`, and
    /// one-to-one and onto add `Set.InjOn f A` and `Set.SurjOn f A B`, each
    /// a part of a conjunction a hypothesis is taken apart by. None where
    /// the node says none of these of a map letter.
    pub fn map_claim(&self, node: &Node) -> Option<Route<Printed>> {
        let parts = map_claim_parts(&node.notation_name())?;
        let [f, from, to] = node.children() else {
            return None;
        };
        // A function whose definition gives its domain, f′: its type is
        // `formula`'s to write (`own_domain`), and that it is one-to-one or
        // onto has no form that says its domain.
        match self.own_domain(f, from) {
            Route::Built(None) => {}
            Route::Built(Some(_)) if parts.len() == 1 => return None,
            Route::Built(Some(_)) => {
                return Some(Route::no(
                    "a function whose definition gives its domain, said to be one-to-one or onto",
                ))
            }
            Route::Declined(d) => return Some(Route::Declined(d)),
        }
        // A map between sets, or a function between number systems, whose
        // sets are all of its types; or maps between sets composed, g ∘ f,
        // as `map_term` writes them.
        let composed = match f.is_name() {
            true => None,
            false => Some(self.map_term(f)?),
        };
        if composed.is_none()
            && self.member_map(f).is_none()
            && !matches!(
                self.letters.get(f.text().as_str()),
                Some(LetterType::Map { .. } | LetterType::Function { .. })
            )
        {
            return None;
        }
        // f : ℤ → ℤ alone is said by f's Lean type, as `formula` writes it.
        let function = matches!(
            self.letters.get(f.text().as_str()),
            Some(LetterType::Function { .. })
        );
        if function && parts.len() == 1 {
            return None;
        }
        let (a, b) = match (self.set_term(from), self.set_term(to)) {
            (Route::Built(a), Route::Built(b)) => (a, b),
            (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                return Some(Route::Declined(d))
            }
        };
        let map = composed.unwrap_or_else(|| Printed {
            kind: TermKind::Letter(super::names::letter(&f.text())),
            ty: self
                .letters
                .get(f.text().as_str())
                .map(LetterType::lean_type),
        });
        let mut claims: Vec<Printed> = Vec::new();
        for part in parts {
            let mut words = part.split_whitespace();
            let Some(head) = words.next() else {
                continue;
            };
            let args: Vec<Printed> = words
                .map(|w| match w {
                    "_f" => map.clone(),
                    "_A" => a.clone(),
                    _ => b.clone(),
                })
                .collect();
            claims.push(Printed::applied(
                head,
                Source::Mathlib,
                args,
                LeanType::Prop,
            ));
        }
        if let [one] = claims.as_slice() {
            return Some(Route::Built(one.clone()));
        }
        super::expr::joined(super::doc::Op::AND, claims, 36).map(Route::Built)
    }

    /// Whether a term counts, somewhere, a set no line says is finite, |A|
    /// or |A| + 1: a count in ℕ∞.
    pub fn counts(&self, node: &Node) -> bool {
        counts_in_extended(&self.finite, node)
    }

    /// Whether a relation that counts a set is one ℕ∞ says as the page
    /// does (`citing::finite::said_in_extended`), its letters in ℕ or ℕ₀
    /// those the page puts there (written `↑m.toNat` there, `count_term`).
    pub fn said_in_extended(&self, node: &Node) -> bool {
        finite::said_in_extended(node, &|l| bounds::BoundsAsk::natural_letter(self, l))
    }

    /// The sets the checker records finite are the ones this writer counts
    /// as natural numbers.
    pub fn finite_from(&mut self, said: &SaidFinite) {
        self.finite = said.sets.clone();
        self.finite_only_by = said.only_by.clone();
    }

    /// The writer a hypothesis is written with: one counting as finite only
    /// what the other hypotheses make finite, where the line may not vouch
    /// for itself. `|X| = m` written with `X.ncard` would hold of every
    /// infinite X too where m is 0; `X.encard = m` says X has m elements.
    /// None where the line vouches for every set it makes finite.
    pub fn without_line(&self, line: &Node) -> Option<Writer<'_>> {
        let only = self.finite_only_by.get(&finite::key(line))?;
        let mut out = self.with_letters(self.letters.clone());
        out.finite.retain(|s, _| !only.contains(s));
        Some(out)
    }

    /// |A| of a set a line says is finite: the natural number `A.ncard`.
    /// None for any other term.
    pub fn finite_count(&self, node: &Node) -> Option<Route<Printed>> {
        let [set] = node.children() else {
            return None;
        };
        let finite = node.notation() == CARDINALITY && is_finite(&self.finite, set);
        // ∅ counted is told it is a set of things, which nothing else in
        // |∅| = 0 gives Lean.
        if finite && set.notation() == EMPTY_SET {
            return Some(Route::Built(count_of(
                self.empty_told(),
                CountForm::Natural,
            )));
        }
        finite.then(|| self.set_term(set).map(|s| count_of(s, CountForm::Natural)))
    }

    /// ∅ told what it holds, `(∅ : Set α)`: what `empty_of` says, or the
    /// things of the first type variable.
    fn empty_told(&self) -> Printed {
        let of = match &self.empty_of {
            Some(m) => Members::Sets(Box::new(m.clone())).member_type(),
            None => LeanType::Set(Box::new(LeanType::Things(0))),
        };
        super::expr::empty_of_type(of)
    }

    /// A count as Lean's `Set.encard` gives it, in ℕ∞, where an infinite
    /// set counts as ∞ as set.mm's ♯ counts it +∞: |A| is `A.encard`; a
    /// numeral, a letter of ℕ or ℕ₀, or a count of a finite set,
    /// `A.ncard`, is cast up; and + and · are ℕ∞'s. Subtraction declines:
    /// ℕ∞'s stops at 0, where the page's does not.
    pub fn count_term(&self, node: &Node) -> Route<Printed> {
        // A number of ℕ, the type ℕ∞ holds, cast up.
        if !self.counts(node) {
            return match self.number_fixed(node, Num::Nat) {
                Route::Built(p) => Route::Built(Printed::cast(
                    Printed::cast(p, LeanType::Num(Num::Nat)),
                    LeanType::ENat,
                )),
                Route::Declined(d) => Route::Declined(d),
            };
        }
        if node.notation() == CARDINALITY {
            let [set] = node.children() else {
                return Route::no("a count of other than one set");
            };
            // ∅ counted is told it is a set of things, which nothing else
            // in |∅| = 0 gives Lean.
            if set.notation() == EMPTY_SET {
                return Route::Built(count_of(self.empty_told(), CountForm::Extended));
            }
            return self.set_term(set).map(|s| count_of(s, CountForm::Extended));
        }
        let op = match (node.notation(), &*node.spelling().text()) {
            (ADDITIVE, "+") => "+",
            (MULTIPLICATIVE, "·") => "*",
            (_, other) => {
                return Route::no(format!(
                    "{other} of a count, which ℕ∞ does not compute as the page does"
                ))
            }
        };
        let [a, b] = node.children() else {
            return Route::no("an operation on a count of other than two parts");
        };
        let Some(op) = super::doc::Op::of(op) else {
            return Route::no(format!("the operation {op} on counts"));
        };
        match (self.count_term(a), self.count_term(b)) {
            (Route::Built(a), Route::Built(b)) => {
                Route::Built(Printed::infix(op, a, b, LeanType::ENat))
            }
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        }
    }

    /// An equation or order between counts, |A| = 2 or 1 ≤ |A|, both sides
    /// in ℕ∞; None where neither side counts a set.
    pub fn count_relation(&self, node: &Node) -> Option<Route<Printed>> {
        let [a, b] = node.children() else {
            return None;
        };
        if !self.counts(a) && !self.counts(b) {
            return None;
        }
        if let Some(said) = self.count_equals_number(node) {
            return Some(said);
        }
        let op = node.spelling().text().to_string();
        Some(match (self.count_term(a), self.count_term(b)) {
            (Route::Built(a), Route::Built(b)) => relation_of(&op, a, b),
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        })
    }

    /// |S| = j of a set S not known finite and a number j no natural number
    /// of ℕ∞'s: the count is a natural number that is j, `∃ m : ℕ, S.encard
    /// = m ∧ (m : ℤ) = j`, as set.mm's (♯‘S) = j is false of an infinite S
    /// and of a j no count is. None for any other relation; an order is not
    /// said so, since j ≤ |S| holds of an infinite S, ♯ being +∞ there.
    fn count_equals_number(&self, node: &Node) -> Option<Route<Printed>> {
        let [a, b] = node.children() else {
            return None;
        };
        let bare = |n: &Node| n.notation() == CARDINALITY && self.counts(n);
        let (count, number, count_first) = match (bare(a), bare(b)) {
            (true, false) if !self.counts(b) => (a, b, true),
            (false, true) if !self.counts(a) => (b, a, false),
            _ => return None,
        };
        if node.notation() != EQUALITY
            || finite::natural_beside_count(number, &|l| {
                bounds::BoundsAsk::natural_letter(self, l)
            })
        {
            return None;
        }
        let at = match self.carrier(number) {
            Route::Built(n) => n,
            Route::Declined(d) => return Some(Route::Declined(d)),
        };
        let (count, number) =
            match (self.count_term(count), self.number_fixed(number, at)) {
                (Route::Built(c), Route::Built(n)) => (c, n),
                (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                    return Some(Route::Declined(d))
                }
            };
        let m = super::expr::witness_letter(node);
        let nat = LeanType::Num(Num::Nat);
        let letter = Printed::letter(m.clone(), nat.clone());
        let cast = Printed::cast(letter.clone(), self.num_type(at));
        let equation = match count_first {
            true => relation_of("=", cast, number),
            false => relation_of("=", number, cast),
        };
        let counted = relation_of("=", count, Printed::cast(letter, LeanType::ENat));
        Some(match (counted, equation) {
            (Route::Built(c), Route::Built(e)) => {
                Route::Built(witnessed(m, nat, Some(c), e))
            }
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        })
    }

    /// A count in a number system, |A| ∈ ℕ: some natural number is the
    /// count, and for the page's ℕ, which starts at 1, one above 0. None
    /// where the term counts no set.
    pub fn count_in_system(&self, x: &Node, set: &Node) -> Option<Route<Printed>> {
        if !self.counts(x) {
            return None;
        }
        let count = match self.count_term(x) {
            Route::Built(p) => p,
            Route::Declined(d) => return Some(Route::Declined(d)),
        };
        let m = super::expr::witness_letter(x);
        let nat = LeanType::Num(Num::Nat);
        let letter = Printed::letter(m.clone(), nat.clone());
        let above = match system_of(set) {
            Some(super::expr::System::Positive) => Some(relation_of(
                "<",
                Printed::numeral("0", nat.clone()),
                letter.clone(),
            )),
            // A count is in ℤ, or in any wider system, exactly where it is
            // some natural number: ∞ is in none of them, as set.mm's ♯ of
            // an infinite set is in none.
            Some(super::expr::System::NonNegative | super::expr::System::Type(_)) => {
                None
            }
            None => {
                return Some(Route::no("a count in a set that is no number system"))
            }
        };
        let said = relation_of("=", Printed::cast(letter, LeanType::ENat), count);
        Some(match (above, said) {
            (None, Route::Built(s)) => Route::Built(witnessed(m, nat, None, s)),
            (Some(Route::Built(a)), Route::Built(s)) => {
                Route::Built(witnessed(m, nat, Some(a), s))
            }
            (Some(Route::Declined(d)), _) | (_, Route::Declined(d)) => {
                Route::Declined(d)
            }
        })
    }

    /// H is a subgroup of G. Of a letter Lean types `Subgroup G` its type
    /// says it, so the claim is `True`; of any other set of G's elements, as
    /// "for all H ⊆ G, if H is a subgroup of G …" binds one, it is the
    /// bridges' `IsSubgroup`. None for any other claim.
    pub fn subgroup_claim(&self, node: &Node) -> Option<Route<Printed>> {
        if node.notation() != SUBGROUP {
            return None;
        }
        let [h, g] = node.children() else {
            return None;
        };
        let typed = matches!(self.letters.get(h.text().as_str()),
            Some(LetterType::Subgroup(of)) if *of == *g.text());
        if typed {
            return Some(Route::Built(Printed::truth()));
        }
        Some(self.set_term(h).map(|set| {
            Printed::applied(
                super::expr::IS_SUBGROUP,
                Source::Bridge(super::doc::bridges::BridgeModule::Groups),
                vec![set],
                LeanType::Prop,
            )
        }))
    }

    /// An image as Lean writes it, typed as a set of what its map gives,
    /// `f '' Y : Set β` of f : α → β, and not of what the map takes.
    fn image_typed(&self, image: &Node, printed: Printed) -> Printed {
        Printed {
            ty: self
                .members_of(image)
                .map(|m| LeanType::Set(Box::new(m.member_type()))),
            ..printed
        }
    }

    /// X is finite: `X.Finite`, and ∅ told what it holds, `(∅ : Set α)`,
    /// which nothing else there gives Lean.
    pub fn finite(&self, node: &Node) -> Option<Route<Printed>> {
        if node.notation() != FINITE {
            return None;
        }
        let [set] = node.children() else {
            return None;
        };
        let written = match set.notation() == EMPTY_SET {
            true => Route::Built(self.empty_told()),
            false => self.set_term(set),
        };
        Some(match written {
            Route::Built(s) => Route::Built(Printed::of(
                TermKind::Field {
                    inner: Box::new(s),
                    field: "Finite".to_string(),
                },
                LeanType::Prop,
            )),
            Route::Declined(d) => Route::Declined(d),
        })
    }

    /// A listed set, {u, w}, of members of the type given, ascribed it, which
    /// Lean cannot take from a member alone: `({u, w} : Set α)`.
    fn listed(&self, node: &Node, members: &Members) -> Route<Printed> {
        let mut listed = Vec::new();
        for c in node.children() {
            match self.element_term(c, members) {
                Route::Built(p) => listed.push(p),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        let of = LeanType::Set(Box::new(self.members_type(members)));
        Route::Built(Printed::cast(listed_set(listed, of.clone()), of))
    }

    /// The type of such members here: numbers of the type an item is
    /// general in are of K.
    fn members_type(&self, members: &Members) -> LeanType {
        match members {
            Members::Numbers(n) => self.num_type(*n),
            other => other.member_type(),
        }
    }

    /// What a listed set of ∅ alone holds, {∅}, which its members do not
    /// say: in a theorem whose sets hold things, of one type α, sets of
    /// those; and so in one with no letters, 𝒫∅ = {∅}, whose ∅ holds the
    /// things of α as ∅ counted alone does (`empty_told`). None where a
    /// member is anything but ∅, or the letters hold only numbers.
    pub fn sets_of_nothing(&self, members: &[Node]) -> Option<Members> {
        let empties = members.iter().all(|m| m.notation() == EMPTY_SET);
        let things = self.letters.is_empty()
            || self.letters.values().any(|t| t.things_vars().contains(&0));
        (empties && things).then(|| Members::Sets(Box::new(Members::Things(0))))
    }

    /// A set where what it holds is known from elsewhere: a listed set at
    /// those members, {∅} as `({∅} : Set (Set ℤ))`; any other as the writer
    /// writes it.
    pub fn listed_as(&self, node: &Node, members: &Members) -> Route<Printed> {
        match node.notation() {
            SINGLETON | LISTED_TWO | LISTED_THREE | LISTED_FOUR => {
                self.listed(node, members)
            }
            _ => self.set_term(node),
        }
    }

    /// x ∈ S of a set S this writer has a type for: `x ∈ S`.
    pub fn set_membership(&self, x: &Node, set: &Node) -> Option<Route<Printed>> {
        // A set whose members say no type, ∅ or {∅}, holds what x is, so
        // x ∈ ∅ is of x's type.
        let empty = set.notation() == EMPTY_SET;
        let listed = matches!(
            set.notation(),
            EMPTY_SET | SINGLETON | LISTED_TWO | LISTED_THREE | LISTED_FOUR
        );
        if let Some(pair) =
            super::expr::pair_coordinates(x).filter(|_| listed && !empty)
        {
            return Some(self.pair_in_listed(pair, set));
        }
        let members = self.members_of(set).or_else(|| {
            listed
                .then(|| {
                    self.member_kind(x)
                        .or_else(|| self.numbers_held(slice::from_ref(x)))
                })
                .flatten()
        })?;
        // ∅ is told its type, which nothing else in `t ∈ ∅` gives Lean, and
        // so is a listed set whose members give none, {∅}.
        let set_term = match (empty, listed) {
            (true, _) => Route::Built(super::expr::empty_of_type(LeanType::Set(
                Box::new(members.member_type()),
            ))),
            (false, true) => self.listed(set, &members),
            (false, false) => self.set_term(set),
        };
        Some(match (self.element_term(x, &members), set_term) {
            (Route::Built(a), Route::Built(b)) => relation_of("∈", a, b),
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        })
    }

    /// A pair of numbers in a set listed by pairs, (1, 2) ∈ {(3, 4), (1, 5)}:
    /// each coordinate in the least type holding it in the pair and in every
    /// member, both sides given their type, `((1, 2) : ℤ × ℤ) ∈ ({(3, 4),
    /// (1, 5)} : Set (ℤ × ℤ))`.
    fn pair_in_listed(&self, pair: [&Node; 2], set: &Node) -> Route<Printed> {
        let mut members = Vec::new();
        for m in set.children() {
            match super::expr::pair_coordinates(m) {
                Some(c) => members.push(c),
                None => return Route::no("a pair in a set listed by other than pairs"),
            }
        }
        // Each coordinate's numbers in the widest type any member's take.
        let mut types = match self.pair_types(pair, pair) {
            Route::Built(t) => t,
            Route::Declined(d) => return Route::Declined(d),
        };
        for m in &members {
            let each = match self.pair_types(pair, *m) {
                Route::Built(t) => t,
                Route::Declined(d) => return Route::Declined(d),
            };
            for (t, e) in types.iter_mut().zip(each) {
                if let (Members::Numbers(a), Members::Numbers(b)) = (&*t, &e) {
                    *t = Members::Numbers((*a).max(*b));
                }
            }
        }
        let ty = super::expr::pair_type(&types);
        let mut listed = Vec::new();
        for m in members {
            match self.pair_term(m, &types) {
                Route::Built(p) => listed.push(p),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        let x = match self.pair_term(pair, &types) {
            Route::Built(p) => Printed::cast(p, ty.clone()),
            Route::Declined(d) => return Route::Declined(d),
        };
        let set_ty = LeanType::Set(Box::new(ty));
        let listed =
            Printed::cast(super::expr::listed_set(listed, set_ty.clone()), set_ty);
        relation_of("∈", x, listed)
    }

    /// A relation between two sets, A = B or A ⊆ B, or two members of one,
    /// x = u; None where neither side is a set or a member this writer has a
    /// type for.
    pub fn set_relation(&self, node: &Node, op: &str) -> Option<Route<Printed>> {
        let [a, b] = node.children() else {
            return None;
        };
        // A number system compared as a set, ℤ ⊆ ℤ, is one here. Members
        // that are numbers, f(c) of f into a set of numbers, are compared as
        // numbers are, and members that are matrices, F(k) of F into a set
        // of matrices, as matrices are (`matrix_relation`).
        let not_number = |m: Members| {
            (!matches!(m, Members::Numbers(_) | Members::Matrices(_))).then_some(m)
        };
        // Two pairs written out are compared coordinate by coordinate, each
        // at the type that holds it on both sides (`Writer::pair_types`).
        if super::expr::pair_coordinates(a).is_some()
            && super::expr::pair_coordinates(b).is_some()
        {
            return None;
        }
        self.set_members(a)
            .or_else(|| self.set_members(b))
            .or_else(|| self.member_kind(a).and_then(not_number))
            .or_else(|| self.member_kind(b).and_then(not_number))?;
        // Two sets of numbers are compared at the wider of their types,
        // {1, 2} ⊆ ℝ in ℝ.
        if let (Some(Members::Numbers(m)), Some(Members::Numbers(n))) =
            (self.set_members(a), self.set_members(b))
        {
            let at = m.max(n);
            return Some(match (self.numbers_at(a, at), self.numbers_at(b, at)) {
                (Route::Built(a), Route::Built(b)) => relation_of(op, a, b),
                (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
            });
        }
        Some(match (self.side_term(a, b), self.side_term(b, a)) {
            (Route::Built(a), Route::Built(b)) => relation_of(op, a, b),
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        })
    }

    /// f = g between two functions of one argument: one domain, on which
    /// they agree (`SYNTAX.md`), `SameFunction f g A B` with A and B their
    /// domains (`the_domain`), as the Lean functions are total; one bridge
    /// predicate, which turns by `.symm` as an equation does. Of two
    /// functions on the whole of their type, `f = g`. None where either
    /// side is no function.
    pub fn function_equality(&self, node: &Node) -> Option<Route<Printed>> {
        let [f, g] = node.children() else {
            return None;
        };
        if node.notation() != EQUALITY {
            return None;
        }
        // Beside a member of a set of functions, each is written as one.
        let mapped = |side: &Node| {
            self.member_map(side).is_some()
                || self.is_function(side)
                || (side.notation() == COMPOSITION && self.map_types(side).is_some())
        };
        if mapped(f)
            && mapped(g)
            && (self.member_map(f).is_some() || self.member_map(g).is_some())
        {
            return Some(match (self.function_member(f), self.function_member(g)) {
                (Route::Built(f), Route::Built(g)) => relation_of("=", f, g),
                (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
            });
        }
        if !self.is_function(f) || !self.is_function(g) {
            return None;
        }
        let sides = [f, g].map(|side| {
            match (self.function_printed(side), self.the_domain(side)) {
                (Route::Built(function), Route::Built(domain)) => {
                    Route::Built(FunctionSide { function, domain })
                }
                (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
            }
        });
        let [left, right] = match sides {
            [Route::Built(l), Route::Built(r)] => [l, r],
            [Route::Declined(d), _] | [_, Route::Declined(d)] => {
                return Some(Route::Declined(d))
            }
        };
        if left.function.ty != right.function.ty {
            return Some(Route::no("an equation between functions of two types"));
        }
        if is_univ(&left.domain) && is_univ(&right.domain) {
            return Some(relation_of("=", left.function, right.function));
        }
        Some(Route::Built(Printed::applied(
            SAME_FUNCTION,
            Source::Bridge(BridgeModule::Functions),
            vec![left.function, right.function, left.domain, right.domain],
            LeanType::Prop,
        )))
    }

    /// The domain a function's own definition gives it, where a line says
    /// it is a function on `set` and Lean writes that set otherwise: f′'s
    /// `{c | f is differentiable at c}`, of "f′ : D → ℝ". None for a letter,
    /// whose domain is what its line says, and where the two are one set but
    /// for their bound letters. None too of functions combined at each point,
    /// f + g, whose domain is the common part of the sets the letters' own
    /// lines say.
    pub fn own_domain(&self, f: &Node, set: &Node) -> Route<Option<OwnDomain>> {
        if f.is_name() || Pointwise::of(f).is_some() || !self.is_function(f) {
            return Route::Built(None);
        }
        match (self.the_domain(f), self.set_term(set)) {
            (Route::Built(own), Route::Built(said)) => {
                let [a, b] = [&own, &said].map(super::doc::forms::bound_renamed);
                let one = super::doc::forms::written_alike(&a, &b);
                Route::Built((!one).then_some(OwnDomain { own, said }))
            }
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        }
    }

    /// Whether a term is a function of one argument: a letter typed as one,
    /// a map given by its values, or a symbol a define gives by recursion
    /// with such a function in its slot, `f♯⁽ᵏ⁾`.
    pub fn is_function(&self, f: &Node) -> bool {
        if f.notation() == MAP {
            return true;
        }
        if let Some(applied) = self.symbol_applied(f) {
            return self.is_function(applied.slot);
        }
        if let Some(p) = Pointwise::of(f) {
            return p.functions().iter().all(|g| self.is_function(g));
        }
        f.is_name()
            && match self.letters.get(f.text().as_str()) {
                Some(ty @ LetterType::Function { .. }) => ty.of_one().is_some(),
                Some(ty @ LetterType::Map { .. }) => ty.map_of_one().is_some(),
                _ => false,
            }
    }

    /// One side of a relation between sets: a listed set whose members give
    /// no type, {∅}, holds what the other side does, as Lean's `F ⊆ {∅}`
    /// reads it; any other set as the writer writes it.
    fn side_term(&self, side: &Node, other: &Node) -> Route<Printed> {
        let listed = matches!(
            side.notation(),
            SINGLETON | LISTED_TWO | LISTED_THREE | LISTED_FOUR
        );
        match (
            listed && self.members_of(side).is_none(),
            self.set_members(other),
        ) {
            (true, Some(m)) => self.listed(side, &m),
            _ => self.set_term(side),
        }
    }

    /// For all t ∈ S, or there is t ∈ S, of a set S: `∀ t ∈ S, …`, the letter
    /// a member of S's; None where S is no set this writer has a type for.
    /// For all sets X, P: `∀ X : Set α, P`. The notation binds a set of the
    /// things the statement's sets of its type hold (`things`), as `let X be
    /// a set` lets one. The letter bound here is a set of its own, finite
    /// only where the body says so.
    pub fn quantified_over_sets(&self, letter: &Node, body: &Node) -> Route<Printed> {
        if !letter.is_name() {
            return Route::no("for all sets of a term that is no letter");
        }
        let ty =
            LetterType::Set(Members::Things(self.things.of_letter(&letter.text())));
        let mut inner = self.with_letters(self.letters.clone());
        inner.letters.insert(letter.text().to_string(), ty.clone());
        inner.finite.shift_remove(&finite::key(letter));
        let body = match inner.formula(body) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        Route::Built(Printed::of(
            super::doc::TermKind::Quantified {
                quant: super::doc::Quant::ForAll,
                letter: super::names::letter(&letter.text()),
                letter_ty: ty.lean_type(),
                guard: None,
                body: Box::new(body),
                bounded: false,
            },
            LeanType::Prop,
        ))
    }

    /// What ∅ holds of a letter a line puts in it, which ∅ does not say, by
    /// what these say of the letter: the x of "x ∈ A" is a member of A, of
    /// f(x) of what f takes, and of x = y what y is. None where they say
    /// none of these.
    pub fn held_as_used(&self, letter: &Node, said: &[&Node]) -> Option<Members> {
        let is_letter = |n: &Node| n.is_name() && n.text() == letter.text();
        said.iter().flat_map(|n| n.walk()).find_map(|n| {
            match (n.notation(), n.children()) {
                (MEMBERSHIP, [x, s]) if is_letter(x) => self.members_of(s),
                (APPLICATION, [f, x]) if is_letter(x) => self.taken_by(f),
                (EQUALITY, [x, y]) if is_letter(x) => self.member_kind(y),
                (EQUALITY, [x, y]) if is_letter(y) => self.member_kind(x),
                _ => None,
            }
        })
    }

    pub fn quantified_over_set(
        &self,
        letter: &Node,
        set: &Node,
        body: &Node,
        exists: bool,
    ) -> Option<Route<Printed>> {
        // ∅, which holds no one type, holds what the body puts the letter
        // in: x of "for all x ∈ ∅, x ∈ A" is one of A's members.
        let empty = set.notation() == EMPTY_SET;
        if empty && self.empty_of.is_none() {
            let held = self.held_as_used(letter, &[body])?;
            let mut w = self.with_letters(self.letters.clone());
            w.empty_of = Some(held);
            return w.quantified_over_set(letter, set, body, exists);
        }
        let members = match self.members_of(set) {
            Some(m) => m,
            None if empty => self.empty_of.clone()?,
            None => return None,
        };
        // ∅ told what it holds, `(∅ : Set α)`, which nothing else in the
        // quantifier gives Lean.
        let domain = match self.set_term(set) {
            Route::Built(_) if empty => super::expr::empty_of_type(LeanType::Set(
                Box::new(members.letter().lean_type()),
            )),
            Route::Built(p) => p,
            Route::Declined(d) => return Some(Route::Declined(d)),
        };
        let mut inner = self.with_letters(self.letters.clone());
        inner
            .letters
            .insert(letter.text().to_string(), members.letter());
        // The letter bound here is a set of its own, whatever a set of its
        // name outside is: finite where its binder makes it so
        // (`citing::finite::bound_letter`), and not otherwise.
        let name = finite::key(letter);
        inner.finite.shift_remove(&name);
        if let Some(why) = finite::bound_letter(&self.finite, letter, set) {
            inner.finite.insert(name, why);
        }
        let body = match inner.formula(body) {
            Route::Built(p) => p,
            Route::Declined(d) => return Some(Route::Declined(d)),
        };
        // A quantifier whose guard is the membership, written `∀ t ∈ S, …`:
        // a binder the writer's comparisons and instances read as one.
        let name = super::names::letter(&letter.text());
        let letter_ty = members.letter().lean_type();
        let member = Printed::letter(name.clone(), letter_ty.clone());
        let guard = match super::expr::relation_of("∈", member, domain) {
            Route::Built(g) => g,
            Route::Declined(d) => return Some(Route::Declined(d)),
        };
        Some(Route::Built(Printed::of(
            super::doc::TermKind::Quantified {
                quant: match exists {
                    true => super::doc::Quant::Exists,
                    false => super::doc::Quant::ForAll,
                },
                letter: name,
                letter_ty,
                guard: Some(Box::new(guard)),
                body: Box::new(body),
                bounded: true,
            },
            LeanType::Prop,
        )))
    }
}

/// The function `f` held to its domain `on`, `heldTo f X`.
fn held_to(f: Route<Printed>, on: Route<Printed>) -> Route<Printed> {
    match (f, on) {
        (Route::Built(f), Route::Built(on)) => {
            let ty = f.ty.clone();
            Route::Built(Printed {
                ty,
                ..Printed::applied(
                    HELD_TO,
                    Source::Bridge(BridgeModule::Functions),
                    vec![f, on],
                    LeanType::Prop,
                )
            })
        }
        (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
    }
}
