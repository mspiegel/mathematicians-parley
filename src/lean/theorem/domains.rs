//! A citation that gives an item's function a function whose own definition
//! gives its domain, `f := f′`. The item is stated on the set it takes its
//! function on, D, and the page's lines on the domain f′ has, `{c | f is
//! differentiable at c}`; the line that says `f′ : D → ℝ` says the two are
//! one set, and the item's lines and its claim are taken across by it.

use super::super::doc::{self, forms, Arg, TacticArg};
use super::super::expr::Printed;
use super::super::{sets, tactics as t};
use super::conversions::ascribed;
use super::headers::fields;
use super::proved::Proved;
use super::terms::ProofSays;
use super::Proof;
use crate::checker::record::{Cited, Supplied, SuppliedBy};
use crate::notations::{FUNCTION_ON, FUNCTION_TYPE};
use crate::outcome::Route;

/// That a function's own domain is the set a line says it is a function on.
pub(super) struct DomainShown {
    /// The set its definition gives, and the one the line says.
    sets: sets::OwnDomain,
    /// The proof that they are equal, `s11.1`.
    proof: Printed,
}

impl DomainShown {
    /// The statement with the function's own domain written as the set the
    /// line says.
    fn written_across(&self, says: &Printed) -> Printed {
        if forms::alike(says, &self.sets.own) {
            return self.sets.said.clone();
        }
        let mut out = says.clone();
        for c in out.children_mut() {
            *c = self.written_across(c);
        }
        out
    }
}

/// The parts of `HasType g A D Y`.
struct HasTypeParts<'p> {
    function: &'p Printed,
    said: &'p Printed,
    codomain: &'p Printed,
}

impl<'p> HasTypeParts<'p> {
    /// None of any other statement.
    fn of(says: &'p Printed) -> Option<HasTypeParts<'p>> {
        match sets::has_type_args(says)? {
            [Arg::Explicit(function), _, Arg::Explicit(said), Arg::Explicit(codomain)] => {
                Some(HasTypeParts {
                    function,
                    said,
                    codomain,
                })
            }
            _ => None,
        }
    }

    /// Whether `says` is its second half, `Set.MapsTo g D Y`.
    fn maps_to(&self, says: &Printed) -> bool {
        let maps = Printed::applied(
            "Set.MapsTo",
            doc::Source::Mathlib,
            vec![
                self.function.clone(),
                self.said.clone(),
                self.codomain.clone(),
            ],
            doc::LeanType::Prop,
        );
        forms::alike(&maps, says)
    }
}

/// `by simpa only [e, …] using proof`, each e the equation of a function's
/// two domains.
fn taken_across(shown: &[DomainShown], proof: Printed) -> doc::Proof {
    doc::Proof::By(t::call(
        "simpa",
        vec![
            TacticArg::Only,
            t::rules(shown.iter().map(|d| d.proof.clone()).collect()),
            TacticArg::Using(proof),
        ],
    ))
}

impl Proof<'_> {
    /// For each function the citation gives whose definition gives its
    /// domain, what the line that supplies its type shows of that domain.
    pub(super) fn domains_shown(&self, cited: &Cited) -> Route<Vec<DomainShown>> {
        let mut out = Vec::new();
        for s in &cited.supplied {
            let (SuppliedBy::Line(at) | SuppliedBy::SaidOnce(at)) = &s.by else {
                continue;
            };
            let (FUNCTION_TYPE | FUNCTION_ON, [f, set, ..]) =
                (at.written.notation(), at.written.children())
            else {
                continue;
            };
            let sets = match self.writer.own_domain(f, set) {
                Route::Built(Some(sets)) => sets,
                Route::Built(None) => continue,
                Route::Declined(d) => return Route::Declined(d),
            };
            let proof = match self.line_proof(&s.by) {
                Route::Built(ProofSays { proof, says }) => {
                    match sets::has_type_args(&says) {
                        Some(_) => fields(proof, &["1"]),
                        None => proof,
                    }
                }
                Route::Declined(d) => return Route::Declined(d),
            };
            out.push(DomainShown { sets, proof });
        }
        Route::Built(out)
    }

    /// The proof of `wanted`, an item's hypothesis, from the line that
    /// supplies it, where that line is said on a function's own domain.
    /// None where it is not.
    pub(super) fn supplied_across(
        &self,
        s: &Supplied,
        wanted: &Printed,
        shown: &[DomainShown],
    ) -> Option<Printed> {
        if shown.is_empty() {
            return None;
        }
        let ProofSays { proof, says } = self.line_proof(&s.by).built()?;
        if HasTypeParts::of(&says).is_some_and(|parts| parts.maps_to(wanted)) {
            return Some(fields(proof, &["2"]));
        }
        let across = across_all(shown, &says);
        if across == says {
            return None;
        }
        let taken = t::by_term(taken_across(shown, proof));
        if forms::alike(&across, wanted) {
            return Some(taken);
        }
        self.proof_meeting(ascribed(taken, across.clone()), &across, wanted)
            .map(Proved::term)
    }

    /// The proof of a claim said on a function's own domain from the item's
    /// sentence, which `says` it on the set the item takes the function on.
    /// None where the claim is not so said.
    pub(super) fn closed_across(
        &self,
        term: &Printed,
        says: &Printed,
        claim: &Printed,
        shown: &[DomainShown],
    ) -> Option<doc::Proof> {
        let typed = HasTypeParts::of(claim).filter(|parts| parts.maps_to(says));
        if let Some(parts) = typed {
            let domain = shown
                .iter()
                .find(|d| forms::alike(&d.sets.said, parts.said))?;
            return Some(doc::Proof::Term(super::super::expr::anonymous(vec![
                domain.proof.clone(),
                term.clone(),
            ])));
        }
        let across = across_all(shown, claim);
        if across == *claim {
            return None;
        }
        let met = match forms::alike(says, &across) {
            true => term.clone(),
            false => ascribed(
                self.proof_meeting(term.clone(), says, &across)?.term(),
                across,
            ),
        };
        Some(taken_across(shown, met))
    }
}

/// The statement with each function's own domain written as the set its line
/// says.
fn across_all(shown: &[DomainShown], says: &Printed) -> Printed {
    shown
        .iter()
        .fold(says.clone(), |p, domain| domain.written_across(&p))
}
