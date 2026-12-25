//! Terms the checker took as one where the page writes them apart, each
//! pair equal by algebra with no facts (`CheckedTheorem::equal_by_algebra`):
//! two sizes of matrices, (n + 1) − 1 and n, and the arguments of two
//! values of a function a step took as one, n + 1 − 1 and n of f(n + 1 − 1)
//! and f(n). A step that writes both is decided with every such term
//! written as its pair's first, and its proof carried back by the equations
//! between them, each shown by `normal` as one polynomial.

use super::*;
use crate::checker::record::EqualByAlgebra;
use crate::formula::Node;
use crate::metamath::state::{fit, Binding};
use crate::metamath::tables::{Leaf, Row};
use crate::notations::{APPLICATION, APPLICATION_TO_SEVERAL};

/// Whether `node` is a function's value at its arguments, g(1) or
/// G(a, n).
fn is_value(node: &Node) -> bool {
    [APPLICATION, APPLICATION_TO_SEVERAL].contains(&node.notation())
}

/// One pair of the record as the build writes it: `other` is written as
/// `one`.
#[derive(Clone, Debug)]
pub struct Respelling {
    one: Rpn,
    other: Rpn,
    /// Of two values of a function, their arguments written apart: the
    /// pairs the values' equation is carried from. Empty for two sizes,
    /// whose equation is one of polynomials.
    arguments: Vec<Respelling>,
    /// The variables of the letters the pair names that a term around it
    /// binds, the index of Σ(k = 1 to n) u(k + 1 − 1). Such a pair is met at
    /// whatever letter the term binds there, and its equation is proved
    /// inside the binder, where the letter's membership is in hand
    /// (`closed_respelt`). Empty for a pair of letters in scope.
    bound: Vec<String>,
}

/// A line a step cites, as it is written and as it is respelt
/// (`equals_written_out`).
struct LineRespelt {
    cite: String,
    claim: Rpn,
    spelt: Rpn,
}

/// The pairs a step is decided with, and the equations that carry it back:
/// `other = one` and `one = other` of each, under the step's scope.
#[derive(Clone)]
pub(in crate::metamath) struct Respelt {
    pub pairs: Vec<Respelling>,
    pub equations: Facts,
}

/// What carries a term across the pairs of a step: the equations proved
/// under its scope, and each pair proved where the walk meets it.
fn across(pairs: &[Respelling]) -> Leaf {
    let bound: Vec<Respelling> = pairs
        .iter()
        .filter(|p| !p.bound.is_empty())
        .cloned()
        .collect();
    Leaf::Rows(vec![Row::Held, Row::Respelt(bound)])
}

impl<'a> Elaborator<'a> {
    /// The record's pairs as the build writes them, each whose letters are
    /// all bound here. A pair is an identity of its letters, so it holds
    /// wherever it can be written, and one whose letter is not yet bound,
    /// j of an induction's base, is written in no line here.
    fn respellings(&mut self) -> Checked<Vec<Respelling>> {
        let taken = &self.checked.equal_by_algebra;
        let sizes = taken.sizes.clone();
        let values = match self.reason_line {
            Some(line) => taken.values_at(line).to_vec(),
            None => Vec::new(),
        };
        let mut out = Vec::with_capacity(sizes.len() + values.len());
        for pair in &sizes {
            if self.names_in_scope(&pair.one) && self.names_in_scope(&pair.other) {
                // A size that is a function's value, g(0 + 1) beside g(1),
                // is one by its arguments, as two values are.
                let arguments = match is_value(&pair.one) && is_value(&pair.other) {
                    true => self.arguments_apart(pair)?,
                    false => Vec::new(),
                };
                out.push(self.respelling(pair, arguments)?);
            }
        }
        for pair in &values {
            out.push(self.value_respelling(pair)?);
        }
        Ok(out)
    }

    /// Two values of a function as the build writes them, each letter a
    /// term around the values binds written as the variable its binder has.
    fn value_respelling(&mut self, pair: &EqualByAlgebra) -> Checked<Respelling> {
        // A name of the library's, exp of exp(0·x), is no letter: a letter is
        // bound where the pair is out of scope without it.
        let names: BTreeSet<String> = pair
            .one
            .names()
            .iter()
            .chain(pair.other.names().iter())
            .map(|n| n.to_string())
            .collect();
        let letters: Vec<String> = names
            .iter()
            .filter(|name| {
                let others: Vec<String> =
                    names.iter().filter(|n| n != name).cloned().collect();
                [&pair.one, &pair.other]
                    .iter()
                    .any(|side| !self.in_scope_here(side, &mut others.clone()))
            })
            .cloned()
            .collect();
        self.names_kept(|me| {
            let mut bound = Vec::with_capacity(letters.len());
            for name in letters {
                let variable = me.binder_var(&name)?;
                me.names.insert(name, t!(variable, "cv"));
                bound.push(variable);
            }
            let arguments = me.arguments_apart(pair)?;
            Ok(Respelling {
                bound,
                ..me.respelling(pair, arguments)?
            })
        })
    }

    /// `pair` with each letter it has bound read as the one `term` binds
    /// there, `side` of the pair being `term` so read. None where `term` is
    /// no such reading of it.
    fn respelling_at(
        &self,
        pair: &Respelling,
        side: &Rpn,
        term: &Term,
    ) -> Option<Respelling> {
        if pair.bound.is_empty() {
            return (*side == self.rpn(term)).then(|| pair.clone());
        }
        let letters: Vec<Term> = pair
            .bound
            .iter()
            .map(|v| self.to_term(&t!(v.as_str())))
            .collect();
        let open: BTreeSet<Symbol> =
            letters.iter().filter_map(Term::variable_symbol).collect();
        let met = fit(&self.to_term(side), term, &Binding::new(), &open)?;
        let read = |written: &Rpn| {
            let term = letters.iter().fold(self.to_term(written), |term, letter| {
                let now = letter.variable_symbol().and_then(|v| met.get(&v));
                match now {
                    Some(now) => self.restated(
                        &term,
                        &t!(self.rpn(letter), "cv"),
                        &t!(self.rpn(now), "cv"),
                    ),
                    None => term,
                }
            });
            self.rpn(&term)
        };
        Some(Respelling {
            one: read(&pair.one),
            other: read(&pair.other),
            arguments: pair
                .arguments
                .iter()
                .map(|a| Respelling {
                    one: read(&a.one),
                    other: read(&a.other),
                    arguments: Vec::new(),
                    bound: Vec::new(),
                })
                .collect(),
            bound: Vec::new(),
        })
    }

    /// ( scope -> one = other ), the two a pair under a binder at the letter
    /// bound where the walk stands (`Row::Respelt`), proved there. None
    /// where they are no pair.
    pub(in crate::metamath) fn closed_respelt(
        &mut self,
        one: &Term,
        other: &Term,
        pairs: &[Respelling],
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Route<Proof>>> {
        let sides = [(one, other), (other, one)];
        let met = pairs.iter().find_map(|pair| {
            sides.iter().find_map(|(from, to)| {
                self.respelling_at(pair, &pair.other, from)
                    .filter(|here| here.one == self.rpn(to))
            })
        });
        let Some(here) = met else {
            return Ok(None);
        };
        let equations = match self.respelt_equations(&[here], scope, facts)? {
            Built(equations) => equations,
            Declined(d) => return Ok(Some(Declined(d))),
        };
        self.leaf(&Leaf::Rows(vec![Row::Held]), one, other, scope, &equations)
    }

    /// Each pair of arguments two values of one function are written apart
    /// at, as the build writes it.
    fn arguments_apart(&mut self, pair: &EqualByAlgebra) -> Checked<Vec<Respelling>> {
        let mut arguments = Vec::new();
        for (one, other) in pair.one.children().iter().zip(pair.other.children()) {
            if !one.spelt_alike(other) {
                let argument = EqualByAlgebra {
                    one: one.clone(),
                    other: other.clone(),
                };
                arguments.push(self.respelling(&argument, Vec::new())?);
            }
        }
        Ok(arguments)
    }

    /// `pair` as the build writes it, carried from `arguments`.
    fn respelling(
        &mut self,
        pair: &EqualByAlgebra,
        arguments: Vec<Respelling>,
    ) -> Checked<Respelling> {
        Ok(Respelling {
            one: self.term(&pair.one)?,
            other: self.term(&pair.other)?,
            arguments,
            bound: Vec::new(),
        })
    }

    /// `term` with each part a pair writes as its `other` written as its
    /// `one`. A chain of pairs, a as b and b as c, is followed to its end.
    pub(in crate::metamath) fn as_paired(
        &self,
        term: &Term,
        pairs: &[Respelling],
    ) -> Term {
        let mut now = term.clone();
        for _ in 0..=pairs.len() {
            let next = self.as_paired_once(&now, pairs);
            if self.rpn(&next) == self.rpn(&now) {
                break;
            }
            now = next;
        }
        now
    }

    fn as_paired_once(&self, term: &Term, pairs: &[Respelling]) -> Term {
        let met = pairs
            .iter()
            .find_map(|p| self.respelling_at(p, &p.other, term));
        if let Some(pair) = met {
            return self.to_term(&pair.one);
        }
        if term.variable().is_some() || term.children().is_empty() {
            return term.clone();
        }
        let kids = term
            .children()
            .iter()
            .map(|c| self.as_paired_once(c, pairs))
            .collect();
        term.with_children(kids)
    }

    /// The equations between the pairs, both ways round, known under
    /// `scope` beside `facts`: of two sizes or two arguments, as one
    /// polynomial; of two values, carried from their arguments' equations.
    /// One whose letters a term binds is proved where it is met.
    fn respelt_equations(
        &mut self,
        pairs: &[Respelling],
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Facts>> {
        let out = facts.copy();
        for pair in pairs.iter().filter(|p| p.bound.is_empty()) {
            let proof = match pair.arguments.is_empty() {
                true => {
                    let mut w = Work::plain(scope, facts);
                    take!(self.same_polynomial(&mut w, &pair.other, &pair.one)?)
                }
                false => {
                    let arguments =
                        take!(self.respelt_equations(&pair.arguments, scope, facts)?);
                    take!(self.respelt_carried_class(
                        &pair.other,
                        &pair.one,
                        scope,
                        &Respelt {
                            pairs: Vec::new(),
                            equations: arguments
                        }
                    )?)
                }
            };
            let turned = pf!(self.b; scope, pair.other, pair.one, proof, "eqcomd");
            self.know(&out, t!(&pair.other, &pair.one, "wceq"), proof);
            self.know(&out, t!(&pair.one, &pair.other, "wceq"), turned);
        }
        Ok(Built(out))
    }

    /// A proof of `said` made one of `want`, the same claim with terms of
    /// the record's pairs written otherwise, by the equations between them
    /// (`Row::Held`).
    pub(in crate::metamath) fn respelt_carried(
        &mut self,
        proof: &Proof,
        said: &Rpn,
        want: &Rpn,
        scope: &Rpn,
        respelt: &Respelt,
    ) -> Checked<Route<Proof>> {
        if said == want {
            return Ok(Built(proof.clone()));
        }
        let across = take!(self.respelt_carried_class(said, want, scope, respelt)?);
        Ok(Built(
            pf!(self.b; scope, said, want, proof, across, "mpbid"),
        ))
    }

    /// ( scope -> said = want ), or ( scope -> ( said <-> want ) ) of two
    /// claims: the two the same but for terms of the record's pairs written
    /// otherwise, by the equations between them (`Row::Held`).
    pub(in crate::metamath) fn respelt_carried_class(
        &mut self,
        said: &Rpn,
        want: &Rpn,
        scope: &Rpn,
        respelt: &Respelt,
    ) -> Checked<Route<Proof>> {
        let (from, to) = (self.to_term(said), self.to_term(want));
        self.congruence(
            &from,
            &to,
            scope,
            &respelt.equations,
            None,
            &across(&respelt.pairs),
        )
    }

    /// The claim and the lines a step cites with each term of the record's
    /// pairs written as its pair's first, each cited line laid down so and
    /// carried across by `respelt_carried`, and the pairs kept in how the
    /// lines were read (`LinesRead::respelt`). None where the step writes
    /// nothing apart from its pair; declined where what it writes is not
    /// carried across.
    pub(super) fn equals_written_out(
        &mut self,
        refs: &[String],
        out: &WrittenOut,
        scope: &Rpn,
    ) -> Checked<Option<Route<WrittenOut>>> {
        let pairs = self.respellings()?;
        let term_out = self.rpn(&self.as_paired(&self.to_term(&out.term), &pairs));
        let mut respelt_lines = Vec::new();
        for r in refs {
            let Some(line) = self.line_written(r, &out.lines) else {
                continue;
            };
            let spelt = self.rpn(&self.as_paired(&self.to_term(&line.claim), &pairs));
            if spelt != line.claim {
                respelt_lines.push(LineRespelt {
                    cite: r.clone(),
                    claim: line.claim,
                    spelt,
                });
            }
        }
        // Two sizes the record takes as one are one wherever the step meets
        // a size, a define's domain among them, so a step with such a pair
        // in scope is decided respelt by it even where neither its claim
        // nor a line it cites writes the pair apart.
        let sizes_here = self
            .checked
            .equal_by_algebra
            .sizes
            .iter()
            .any(|p| self.names_in_scope(&p.one) && self.names_in_scope(&p.other));
        if term_out == out.term && respelt_lines.is_empty() && !sizes_here {
            return Ok(None);
        }
        Ok(Some(self.equals_laid_down(
            out,
            term_out,
            respelt_lines,
            pairs,
            scope,
        )?))
    }

    /// `equals_written_out` of a step that writes something apart from its
    /// pair: the claim `term_out`, and each line of `respelt` carried to
    /// how it is respelt.
    fn equals_laid_down(
        &mut self,
        out: &WrittenOut,
        term_out: Rpn,
        respelt: Vec<LineRespelt>,
        pairs: Vec<Respelling>,
        scope: &Rpn,
    ) -> Checked<Route<WrittenOut>> {
        let equations = take!(self.respelt_equations(&pairs, scope, &out.facts)?);
        let respelling = Respelt { pairs, equations };
        let (facts_out, lines_out) = (out.facts.copy(), out.lines.copy());
        for line in respelt {
            let held = self.carried(&line.cite, &out.facts, &out.lines);
            let proof = take!(self.respelt_carried(
                &held,
                &line.claim,
                &line.spelt,
                scope,
                &respelling
            )?);
            self.know(&facts_out, line.spelt.clone(), proof.clone());
            let kept = out.lines.get(&line.cite).expect("a line cited");
            lines_out.set(line.cite, kept.restated(line.spelt, proof));
        }
        Ok(Built(WrittenOut {
            term: term_out,
            facts: facts_out,
            lines: lines_out,
            read: LinesRead {
                respelt: Some(respelling),
                ..out.read.clone()
            },
        }))
    }
}
