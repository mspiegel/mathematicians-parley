//! What an algebra step leaves unsaid, relations and orders.

use super::super::record::{
    Absolute, AlgebraMade, Combination, Combined, MatricesCombined, MatrixCombined,
    NonzeroBy, NotZero, OneByOneRead, PiecesTakenOut, Rescaled, RowAndColumn, Scaled,
    TurnedOneByOne,
};
use super::group_words::group_made;
use super::ring_words::ring_made;
use super::*;
use crate::checker::equal_by_algebra::{values_as_one, ValuesAsOne};
use crate::checker::record::EqualByAlgebra;
use crate::checker::shapes::{Shape, WrittenAt};
use crate::formula::node::walk;
use crate::methods::matrix_algebra::{
    Atom, Between, MatrixTaken, OneByOneMet, Side, Words,
};
use std::{iter, slice};

use crate::checker::record::PageReading;
use crate::citing::finite::FiniteSets;
use crate::citing::NonzeroHow;
use crate::citing::{finite, Implication};
use crate::formula::grammar::Grammar;
use crate::formula::node::ByShape;
use crate::formula::page;
use crate::matching::Defined;
use crate::methods::field::{Poly, Q};
use crate::methods::pairs::Coordinate;
use crate::methods::{field, matrix_algebra, matrix_membership, pairs};
use crate::notations::{
    DIVIDED, IDENTITY_MATRIX, MATRIX_DIFFERENCE, MATRIX_PRODUCT, MATRIX_SUM, MINUS,
    ONE_BY_ONE_PRODUCT, PLUS, POWER, SCALAR_TIMES_MATRIX, TIMES, TRANSPOSE,
    UNARY_MINUS,
};
use crate::outcome::Route;
use crate::sorts::introduction::Entries;
use crate::term::Rpn;
use crate::{citing, matching, rules};
use num_traits::{One, Signed};

/// An `algebra` claim as the method decides it: the claim and its lines
/// read, the cited lines fact by fact, and the verdict.
pub(super) struct AlgebraDecided {
    pub(super) read: ClosureRead,
    /// The cited lines' facts one by one, which the verdict's `combined`
    /// counts among.
    pub(super) facts: Vec<Node>,
    pub(super) verdict: algebra::Verdict,
    /// Whether the step reads its sums as linear
    /// (`field::says_something_linear`).
    pub(super) linear: bool,
    /// Of a claim that two pairs differ, the coordinate a cited difference
    /// shows them apart at (`algebra::apart_at`).
    pub(super) pair_apart: Option<Coordinate>,
    /// The claim, then the facts, as decided: with identity elements
    /// dropped (`matching::bare`) and each function value written as the
    /// first of its function at arguments equal by algebra
    /// (`values_as_one`); and the arguments found one.
    pub(super) as_one: ValuesAsOne,
}

/// Whether a step reads its sums as linear: where some term of its claim
/// or of the facts it cites is linear in something, as the build reads them
/// (`field::says_something_linear`).
pub(super) fn reads_sums_linearly(
    claimed: &Node,
    facts: &[Node],
    known: &Known,
    targets: &Targets,
) -> bool {
    let labels = FloatLabels::new(IndexMap::new());
    iter::once(claimed).chain(facts).any(|n| {
        let term = term_of_node(&matching::bare(n, known.ctx), targets);
        field::says_something_linear(&term, &labels)
    })
}

/// The `algebra` decision of one claim; None where the claim does not read.
pub(super) fn algebra_decided(
    at: &ClosureClaim,
    known: &Known,
    targets: &Targets,
) -> Option<AlgebraDecided> {
    let mut read = at.read(known, targets, false)?;
    read.read_at_member(known);
    let labels = FloatLabels::new(IndexMap::new());
    // The cited lines fact by fact, so that a line saying several things,
    // in sentences or joined by "and", asks only of the ones combined. Each
    // is decided with its identity elements dropped, as the claim is
    // (`SYNTAX.md`, "An identity element goes without saying"): F(0 + 1) and
    // F(1) are one atom. So are two values of a function at arguments equal
    // by algebra, f(n + 1 − 1) and f(n) (`values_as_one`). The matrix reader
    // is handed them with their identity elements dropped too, A^(2 + 0)
    // the square of A.
    let ctx = &known.ctx;
    let facts: Vec<Node> = read.lines.iter().flat_map(|n| known.conjuncts(n)).collect();
    let bare: Vec<Node> = iter::once(&read.claimed)
        .chain(&facts)
        .map(|n| matching::bare(n, ctx))
        .collect();
    let as_one = values_as_one(&bare, targets);
    let claimed = term_of_node(&as_one.nodes[0], targets);
    let cited: Vec<Term> = as_one.nodes[1..]
        .iter()
        .map(|n| term_of_node(n, targets))
        .collect();
    let linear = reads_sums_linearly(&read.claimed, &facts, known, targets);
    // A claim relating matrices or vectors, or of numbers with a 1 × 1
    // product in it, is read by its notations, the matrices never reordered
    // (`METHODS.md`, Matrices).
    let reader = matrix_algebra::Reader::new(ctx, targets);
    let verdict = match reader.decide(&bare[0], &bare[1..]) {
        Route::Built(verdict) => verdict,
        Route::Declined(_) => {
            field::reading_sums(linear, || algebra::decide(&claimed, &cited, &labels))
        }
    };
    let pair_apart = pairs::relation(&claimed)
        .filter(|p| p.apart)
        .and_then(|p| algebra::apart_at(&p, &cited, &labels));
    Some(AlgebraDecided {
        read,
        facts,
        verdict,
        linear,
        pair_apart,
        as_one,
    })
}

/// How each `algebra` equation is the sum of the equations it cites, by
/// the line its reason is on (`CheckedTheorem::combinations`): a step's, a
/// requires line's, and a calculation's or a substitution's row, as
/// `cleared` keys them.
pub fn combinations(thm: &Theorem, known: &Known, library: &Library) -> Combinations {
    let mut out = Combinations {
        made: IndexMap::new(),
        met: IndexMap::new(),
        one_by_one: IndexMap::new(),
    };
    let carried = thm.carried_requires();
    for step in &thm.steps {
        if made_by_equations(&step.just) {
            let whole = ClosureClaim::step(step);
            let found = combination_at(thm, &step.just, &whole, known, library);
            out.take(step.just.line, found);
        }
    }
    // A requires line of a let or an `assume` is one of the step it would
    // be, and a row is a step's alone.
    for step in thm.steps.iter().chain(&carried) {
        let rows = row_reasons(thm, step, known);
        let claims = step
            .requires
            .iter()
            .map(|req| (req, ClosureClaim::requires(step, req)))
            .chain(rows.iter().map(|req| (req, ClosureClaim::row(step, req))));
        for (req, at) in claims {
            let Ok(by) = &req.by else {
                continue;
            };
            if !made_by_equations(by) {
                continue;
            }
            out.take(by.line, combination_at(thm, by, &at, known, library));
        }
    }
    out
}

/// Whether a reason is a method that makes its claim of the equations it
/// cites, which the record says how (`combinations`).
fn made_by_equations(by: &Justification) -> bool {
    [Method::Algebra, Method::GroupAlgebra, Method::RingAlgebra]
        .iter()
        .any(|m| by.head.is(*m))
}

/// The reasons of a step's calculation rows and substitution rows, each
/// read as the requires line it is (`ChainLine::reason`).
fn row_reasons(thm: &Theorem, step: &Step, known: &Known) -> Vec<Requires> {
    let substituted: Vec<Requires> =
        match substitute_rows(&step.just, &thm.path, known.rows_met()) {
            Some(Ok(rows)) => rows.into_iter().filter_map(|r| r.reason).collect(),
            _ => Vec::new(),
        };
    chain_links(&step.just, &thm.path)
        .into_iter()
        .filter_map(|link| link.line.reason)
        .chain(substituted)
        .collect()
}

/// How `algebra` finds one claim is made of the lines it cites
/// (`MadeReading`), each fact it takes placed where it stands
/// (`order_fact`) and each multiplier written as a term of the page's
/// (`multiplier_node`); None where the claim does not hold by algebra.
fn combination_at(
    thm: &Theorem,
    by: &Justification,
    at: &ClosureClaim,
    known: &Known,
    library: &Library,
) -> Option<CombinationFound> {
    if by.head.is(Method::GroupAlgebra) {
        return Some(CombinationFound {
            made: AlgebraMade::Group(group_made(thm, at, known, library)?),
            met: Vec::new(),
            one_by_one: None,
        });
    }
    if by.head.is(Method::RingAlgebra) {
        return Some(CombinationFound {
            made: AlgebraMade::Ring(ring_made(thm, at, known, library)?),
            met: Vec::new(),
            one_by_one: None,
        });
    }
    let targets = &library.targets;
    let AlgebraDecided {
        read,
        facts,
        verdict: algebra::Verdict::Holds { made, .. },
        linear,
        as_one,
        ..
    } = algebra_decided(at, known, targets)?
    else {
        return None;
    };
    // The page's line each fact is of, as `combined_order` counts them.
    let mut line_of: Vec<usize> = Vec::new();
    for (said, &line) in read.lines.iter().zip(&read.line_of) {
        line_of.extend(iter::repeat_n(line, known.conjuncts(said).len()));
    }
    // Each term the step writes, as `decide` read it, by its polynomial
    // atom: what a multiplier is written in.
    let labels = FloatLabels::new(IndexMap::new());
    let mut atoms: IndexMap<Rpn, Node> = IndexMap::new();
    for part in walk(&as_one.nodes) {
        let atom = term_of_node(&part, targets).rpn(&labels);
        atoms.entry(atom).or_insert(part);
    }
    // A 1 × 1 piece read as a number is an atom of a multiplier, written as
    // the piece as it is held.
    let g = known.env.g;
    let one_by_one = match &made {
        algebra::Made::Matrices(m) if !m.one_by_one.is_empty() => {
            for (atom, word) in &m.one_by_one.held {
                atoms.insert(atom.clone(), word_node(word, g)?);
            }
            Some(one_by_one_read(&m.one_by_one, g)?)
        }
        _ => None,
    };
    let claimed = term_of_node(&as_one.nodes[0], targets);
    let made = MadeReading {
        thm,
        at,
        known,
        library,
        facts: &facts,
        line_of: &line_of,
        atoms: &atoms,
        linear,
        claimed: &read.claimed,
    }
    .made(&made, &claimed)?;
    Some(CombinationFound {
        made,
        met: as_one.met,
        one_by_one,
    })
}

/// A product of matrix atoms as a term of the page's: the atoms left to
/// right, a turned one transposed, joined by the matrix product, and by the
/// 1 × 1 product last where the whole is 1 × 1 (`OneByOneRead`). None of
/// the empty word.
fn word_node(word: &[Atom], g: &Grammar) -> Option<Node> {
    let (last, before) = word.split_last()?;
    let one_by_one = word.first()?.opens_one() && last.closes_one() && word.len() > 1;
    let last = atom_node(last, g);
    let Some(front) = before
        .iter()
        .map(|a| atom_node(a, g))
        .reduce(|a, b| page::made_by_name(g, MATRIX_PRODUCT, vec![a, b]))
    else {
        return Some(last);
    };
    let joined = match one_by_one {
        true => ONE_BY_ONE_PRODUCT,
        false => MATRIX_PRODUCT,
    };
    Some(page::made_by_name(g, joined, vec![front, last]))
}

/// The row and the column an equation between matrices is taken into a
/// number between, as terms of the page's (`word_node`); None for the
/// empty word, where nothing multiplies.
fn row_and_column(between: &Between, g: &Grammar) -> RowAndColumn {
    RowAndColumn {
        row: word_node(&between.row, g),
        column: word_node(&between.column, g),
    }
}

/// A matrix atom as a term of the page's: the part as written, transposed
/// where the atom is turned.
fn atom_node(atom: &Atom, g: &Grammar) -> Node {
    match atom.turned {
        true => page::made_by_name(g, TRANSPOSE, vec![atom.node.clone()]),
        false => atom.node.clone(),
    }
}

/// What reading a step met of 1 × 1 products, as the record says it.
fn one_by_one_read(met: &OneByOneMet, g: &Grammar) -> Option<OneByOneRead> {
    let held = met
        .held
        .values()
        .map(|w| word_node(w, g))
        .collect::<Option<Vec<Node>>>()?;
    let mut turned = Vec::new();
    for t in &met.turned {
        turned.push(TurnedOneByOne {
            met: word_node(&t.met, g)?,
            held: word_node(&t.held, g)?,
        });
    }
    let mut taken_out = Vec::new();
    for t in &met.taken {
        taken_out.push(PiecesTakenOut {
            word: word_node(&t.word, g)?,
            pieces: t
                .pieces
                .iter()
                .map(|p| word_node(p, g))
                .collect::<Option<Vec<Node>>>()?,
            rest: word_node(&t.rest, g),
        });
    }
    Some(OneByOneRead {
        held,
        turned,
        taken_out,
    })
}

/// What `combination_at` finds of one `algebra` claim.
struct CombinationFound {
    /// How the claim is made of the lines it cites.
    made: AlgebraMade,
    /// The function values the claim was decided with as one
    /// (`values_as_one`).
    met: Vec<EqualByAlgebra>,
    /// How the claim read its 1 × 1 products as numbers, where it met one.
    one_by_one: Option<OneByOneRead>,
}

/// What `combinations` finds of a theorem's `algebra` claims.
pub struct Combinations {
    /// How each claim is made, by the line its reason is on.
    pub made: IndexMap<usize, AlgebraMade>,
    /// The function values each claim was decided with as one
    /// (`values_as_one`), by the same line.
    pub met: IndexMap<usize, Vec<EqualByAlgebra>>,
    /// How each claim that met a 1 × 1 product read it, by the same line.
    pub one_by_one: IndexMap<usize, OneByOneRead>,
}

impl Combinations {
    /// `found`, made at `line`, taken in.
    fn take(&mut self, line: usize, found: Option<CombinationFound>) {
        let Some(found) = found else {
            return;
        };
        self.made.insert(line, found.made);
        if !found.met.is_empty() {
            self.met.insert(line, found.met);
        }
        if let Some(one_by_one) = found.one_by_one {
            self.one_by_one.insert(line, one_by_one);
        }
    }
}

/// What `combination_at` reads a combination with: the claim's place, the
/// facts `decide` was given and the page's line each is of, and the terms
/// the step writes by their polynomial atoms.
struct MadeReading<'a> {
    thm: &'a Theorem,
    at: &'a ClosureClaim<'a>,
    known: &'a Known<'a>,
    library: &'a Library<'a>,
    facts: &'a [Node],
    line_of: &'a [usize],
    atoms: &'a IndexMap<Rpn, Node>,
    linear: bool,
    /// The claim as the page writes it, whose sides size an identity a
    /// multiplier of a cited equation of numbers writes.
    claimed: &'a Node,
}

impl MadeReading<'_> {
    /// `made`, of the claim `claimed` as `decide` read it, put in the
    /// record's terms.
    fn made(&self, made: &algebra::Made, claimed: &Term) -> Option<AlgebraMade> {
        match made {
            algebra::Made::Sum(sum) => Some(AlgebraMade::Sum(self.sum(sum)?)),
            algebra::Made::Rescaled { line, part, by } => {
                let fact = self.equation(*line, *part)?;
                let cited = self.read(&fact);
                let labels = FloatLabels::new(IndexMap::new());
                // The cited denial's equation as the claim's times a number.
                let back = field::reading_sums(self.linear, || {
                    match algebra::decide(
                        cited.children().first()?,
                        &[claimed.children().first()?.clone()],
                        &labels,
                    ) {
                        algebra::Verdict::Holds {
                            made: algebra::Made::Sum(sum),
                            ..
                        } => Some(sum),
                        _ => None,
                    }
                });
                let algebra::Sum { reading, terms } = back?;
                let [one] = terms.as_slice() else {
                    return None;
                };
                Some(AlgebraMade::Rescaled(Rescaled {
                    fact: self.placed(*line, &fact)?,
                    by: self.written(&field::constant(by.clone()))?,
                    back: Scaled {
                        reading,
                        multiplier: self.written(&one.multiplier)?,
                    },
                }))
            }
            algebra::Made::Pairs(each) => {
                let pairs = pairs::relation(claimed)?;
                let mut out = Vec::new();
                for (c, one) in each {
                    let coordinate = match pairs.apart {
                        true => pairs.denial(*c),
                        false => pairs.equation(*c),
                    };
                    out.push((*c, self.made(one, &coordinate)?));
                }
                Some(AlgebraMade::Pairs(out))
            }
            algebra::Made::Matrices(made) => {
                let g = self.known.env.g;
                let mut terms = Vec::new();
                for t in &made.taken {
                    let fact = self.equation(t.line, 0)?;
                    terms.push(MatrixCombined {
                        fact: self.placed(t.line, &fact)?,
                        multiplier: self.matrix_written(t, &fact)?,
                        side: t.side,
                        cleared: self.factor_written(&t.cleared)?,
                        transposed: t.transposed,
                        into_number: t.between.as_ref().map(|b| row_and_column(b, g)),
                    });
                }
                Some(AlgebraMade::Matrices(MatricesCombined {
                    terms,
                    cleared: self.factor_written(&made.cleared)?,
                }))
            }
        }
    }

    /// A matrix multiplier as a term of the page's: a number where it has
    /// no matrix in it, and otherwise a sum of products of the atoms the
    /// step writes, each times its number, the identity sized by the side
    /// of `fact` it multiplies, transposed where `taken` is. A number atom
    /// that is a 1 × 1 piece is written as the piece as held. None where a
    /// number atom is one the step does not write, or the term does not
    /// read back as the multiplier.
    fn matrix_written(&self, taken: &MatrixTaken, fact: &Node) -> Option<Node> {
        let g = self.known.env.g;
        let m = &taken.multiplier;
        let by_word = m.by_word();
        if by_word.keys().all(Vec::is_empty) {
            let p = by_word.values().next()?;
            return self.read_back(self.number_written(p)?, m);
        }
        let mut out: Option<Node> = None;
        for (word, p) in &by_word {
            let product = match word.is_empty() {
                true => self.identity_beside(fact, taken)?,
                false => word_node(word, g)?,
            };
            let negative = out.is_some() && p.terms.values().all(Signed::is_negative);
            let size = match negative {
                true => p.scaled(&field::q(-1)),
                false => p.clone(),
            };
            let term = match size == field::one() {
                true => product,
                false => page::made_by_name(
                    g,
                    SCALAR_TIMES_MATRIX,
                    vec![self.number_written(&size)?, product],
                ),
            };
            out = Some(match (out, negative) {
                (None, _) => term,
                (Some(sum), true) => {
                    page::made_by_name(g, MATRIX_DIFFERENCE, vec![sum, term])
                }
                (Some(sum), false) => {
                    page::made_by_name(g, MATRIX_SUM, vec![sum, term])
                }
            });
        }
        self.read_back(out?, m)
    }

    /// A factor an equation's difference was cleared by
    /// (`matrix_algebra::Cleared`), as a term of the page's: Some(None)
    /// where it is 1, and None where an atom of it is one the step does
    /// not write.
    fn factor_written(&self, factor: &Poly) -> Option<Option<Node>> {
        match *factor == field::one() {
            true => Some(None),
            false => self.number_written(factor).map(Some),
        }
    }

    /// A number a matrix multiplier writes, its atoms as the step writes
    /// them or as a 1 × 1 piece is held, its sums read as the step reads
    /// them; read back with the matrix multiplier it is in.
    fn number_written(&self, p: &Poly) -> Option<Node> {
        field::reading_sums(self.linear, || {
            polynomial_node(p, self.atoms, self.known.env.g)
        })
    }

    /// `node`, where it reads back as the matrix multiplier `m`, as
    /// `matrix_algebra::Reader` reads a side.
    fn read_back(&self, node: Node, m: &Words) -> Option<Node> {
        let reader = matrix_algebra::Reader::new(self.known.ctx, &self.library.targets);
        let read = reader.side(&node);
        (read.over == m.times(&Words::number(&read.under))).then_some(node)
    }

    /// The identity a multiplier writes, as many rows as `fact`'s side has
    /// where it multiplies on the left, and as many columns on the right,
    /// rows and columns swapped where `taken` transposes `fact`; of a cited
    /// equation of numbers, the claim's size, which the multiplier then
    /// has. The shapes are checked before (`check_shapes`), which reports a
    /// misfit; None where neither is a matrix.
    fn identity_beside(&self, fact: &Node, taken: &MatrixTaken) -> Option<Node> {
        let at = WrittenAt {
            path: &self.thm.path,
            line: self.at.line,
        };
        let shape_of = |relation: &Node| match relation.children() {
            [left, _] => self.known.shapes().of(left, self.known.shape_reading(), at),
            _ => Ok(None),
        };
        let shape = match shape_of(fact) {
            Ok(None) => shape_of(self.claimed),
            found => found,
        };
        let Ok(Some(Shape { rows, columns, .. })) = shape else {
            return None;
        };
        let size = match (taken.side, taken.transposed) {
            (Side::Left, false) | (Side::Right, true) => rows,
            (Side::Right, false) | (Side::Left, true) => columns,
        };
        Some(page::made_by_name(
            self.known.env.g,
            IDENTITY_MATRIX,
            vec![size.clone(), size],
        ))
    }

    fn sum(&self, sum: &algebra::Sum) -> Option<Combination> {
        let mut terms = Vec::new();
        for t in &sum.terms {
            let fact = self.equation(t.line, t.part)?;
            terms.push(Combined {
                fact: self.placed(t.line, &fact)?,
                multiplier: self.written(&t.multiplier)?,
            });
        }
        Some(Combination {
            reading: sum.reading,
            linear: self.linear,
            terms,
        })
    }

    /// The relation `decide` took of fact `line`, by its place among
    /// `algebra::parts` of it (`combined_fact`).
    fn equation(&self, line: usize, part: usize) -> Option<Node> {
        combined_fact(
            self.facts.get(line)?,
            part,
            self.known,
            &self.library.targets,
        )
    }

    /// Where `fact`, of fact `line`, stands (`order_fact`).
    fn placed(&self, line: usize, fact: &Node) -> Option<OrderFact> {
        let of = *self.line_of.get(line)?;
        order_fact(self.thm, self.at, of, fact, self.known, self.library)
    }

    /// A polynomial as a term of the page's (`multiplier_node`), its sums
    /// read as the step reads them.
    fn written(&self, p: &Poly) -> Option<Node> {
        field::reading_sums(self.linear, || {
            multiplier_node(p, self.atoms, self.known.env.g, &self.library.targets)
        })
    }

    /// A fact as `decide` read it, its identity elements dropped.
    fn read(&self, fact: &Node) -> Term {
        term_of_node(&matching::bare(fact, self.known.ctx), &self.library.targets)
    }
}

/// The equation a combination takes of a fact, by its place among
/// `algebra::parts` of the fact as `decide` reads it: the fact itself, or
/// one link of a chain the fact writes, y = z of x = y = z.
fn combined_fact(
    fact: &Node,
    part: usize,
    known: &Known,
    targets: &Targets,
) -> Option<Node> {
    if part == 0 {
        return Some(fact.clone());
    }
    let labels = FloatLabels::new(IndexMap::new());
    let read = |n: &Node| term_of_node(&matching::bare(n, known.ctx), targets);
    let wanted = algebra::parts(&read(fact))
        .into_iter()
        .nth(part)?
        .rpn(&labels);
    page::chain_links(known.env.g, fact)?
        .into_iter()
        .find(|link| read(link).rpn(&labels) == wanted)
}

/// A polynomial as a term of the page's: its terms in the order a
/// polynomial is written (`field::order`), each a coefficient times
/// powers of the atoms, an atom as the step writes it (`atoms`). None where
/// an atom is one the step does not write, or the term does not read back
/// as the polynomial.
fn multiplier_node(
    p: &Poly,
    atoms: &IndexMap<Rpn, Node>,
    grammar: &Grammar,
    targets: &Targets,
) -> Option<Node> {
    let node = polynomial_node(p, atoms, grammar)?;
    let labels = FloatLabels::new(IndexMap::new());
    let read = field::read(&term_of_node(&node, targets), &labels);
    (read.over == p.times(&read.under)).then_some(node)
}

/// A polynomial as a term of the page's, as `multiplier_node` writes it,
/// not read back. None where an atom is one `atoms` does not hold, or the
/// polynomial is nought.
pub(super) fn polynomial_node(
    p: &Poly,
    atoms: &IndexMap<Rpn, Node>,
    grammar: &Grammar,
) -> Option<Node> {
    let mut terms: Vec<_> = p.terms.iter().collect();
    terms.sort_by_key(|(m, _)| field::order(m));
    let mut out: Option<Node> = None;
    for (monomial, weight) in terms {
        let size = weight.abs();
        let mut factors: Vec<Node> = Vec::new();
        if !size.is_one() || monomial.is_empty() {
            factors.push(rational_node(&size, grammar));
        }
        for (atom, k) in monomial {
            let base = atoms.get(atom)?.clone();
            factors.push(match k {
                1 => base,
                _ => page::made_by_name(
                    grammar,
                    POWER,
                    vec![base, Node::numeral(&k.to_string())],
                ),
            });
        }
        let term = factors
            .into_iter()
            .reduce(|a, b| page::made(grammar, TIMES, vec![a, b]))?;
        out = Some(match (out, weight.is_negative()) {
            (None, false) => term,
            (None, true) => page::made_by_name(grammar, UNARY_MINUS, vec![term]),
            (Some(sum), false) => page::made(grammar, PLUS, vec![sum, term]),
            (Some(sum), true) => page::made(grammar, MINUS, vec![sum, term]),
        });
    }
    out
}

/// A positive rational as a term of the page's: a numeral, or the quotient
/// of two.
fn rational_node(value: &Q, grammar: &Grammar) -> Node {
    let top = Node::numeral(&value.numer().to_string());
    match value.is_integer() {
        true => top,
        false => page::made(
            grammar,
            DIVIDED,
            vec![top, Node::numeral(&value.denom().to_string())],
        ),
    }
}

/// The parts each `algebra` and `inequalities` reason divides by, with
/// why each is not zero, by the line the reason is on
/// (`CheckedTheorem::cleared`): a step's, a requires line's, and a
/// calculation's or a substitution's row, read as the requires line it is
/// (`ChainLine::reason`). Of a claim that holds, the divisors of the
/// relations its check reads (`divided_at`), each taken apart as `nonzero`
/// finds it not zero; a part nothing says is not zero is left out, as the
/// check reports it.
pub fn cleared(
    thm: &Theorem,
    known: &Known,
    library: &Library,
) -> IndexMap<usize, Vec<super::super::record::NotZero>> {
    let mut out = IndexMap::new();
    for step in &thm.steps {
        let whole = ClosureClaim::step(step);
        let mut parts = match &step.just.head {
            h if h.is(Method::Algebra) => {
                divided_at(Method::Algebra, &whole, known, library)
            }
            // A step with rows is its rows'.
            h if h.is(Method::Inequalities) && step.just.rows.is_empty() => {
                divided_at(Method::Inequalities, &whole, known, library)
            }
            h if h.is(Method::Inequalities) => rows_divided(thm, step, known, library),
            _ => Vec::new(),
        };
        merge_divisors(&mut parts, walked_divisors(&whole, known, library), known);
        if !parts.is_empty() {
            out.insert(step.just.line, parts);
        }
        // A calculation's rows and a substitution's, each by the line its
        // reason is on.
        let rows = row_reasons(thm, step, known);
        let claims = step
            .requires
            .iter()
            .map(|req| (req, ClosureClaim::requires(step, req)))
            .chain(rows.iter().map(|req| (req, ClosureClaim::row(step, req))));
        for (req, at) in claims {
            let Ok(by) = &req.by else {
                continue;
            };
            let method = [Method::Algebra, Method::Inequalities]
                .into_iter()
                .find(|&m| req.is(m));
            let mut parts = match method {
                Some(method) => divided_at(method, &at, known, library),
                None => Vec::new(),
            };
            merge_divisors(&mut parts, walked_divisors(&at, known, library), known);
            if !parts.is_empty() {
                out.insert(by.line, parts);
            }
        }
    }
    // The reason under a define that says a kind, read as the requires line
    // it is checked as, under the step after the define (`held_by_lines`).
    for d in &thm.defines {
        let Ok(Some(kinded)) = d.kinded(&thm.path, &known.env.g.members) else {
            continue;
        };
        let (Some(after), Some(reason)) = (thm.step_after(d.line), d.reason.as_ref())
        else {
            continue;
        };
        let under = reason.under(d, after, kinded.shown.fact.clone());
        let Some(req) = under.requires.last() else {
            continue;
        };
        if let Ok(by) = &req.by {
            let at = ClosureClaim::requires(&under, req);
            let parts = walked_divisors(&at, known, library);
            if !parts.is_empty() {
                out.insert(by.line, parts);
            }
        }
    }
    out
}

/// The divisor of each quotient in the terms a reason's claim and what it
/// rests on write, as its check reads them, the step's own requires lines
/// among them (`MembershipIn::stated`), each taken apart as `nonzero` finds
/// it not zero: what the said-once walk asks of a quotient's divisor where
/// it puts a term in a number system (`citing::reason`).
fn walked_divisors(
    at: &ClosureClaim,
    known: &Known,
    library: &Library,
) -> Vec<NotZero> {
    let targets = &library.targets;
    let Some(read) = at.read(known, targets, true) else {
        return Vec::new();
    };
    let held = MembershipIn::of(at, &read, known);
    let quotients: Vec<Node> = iter::once(&read.claimed)
        .chain(&read.lines)
        .chain(&held.stated)
        .flat_map(|n| n.walk())
        .filter(|n| n.spelling() == DIVIDED && n.children().len() == 2)
        .collect();
    nonzero_in(at, &quotients, known, library)
}

/// `parts` with each of `more` not already among them, by its term.
pub(super) fn merge_divisors(
    parts: &mut Vec<NotZero>,
    more: Vec<NotZero>,
    known: &Known,
) {
    for m in more {
        if !parts.iter().any(|p| known.alike(&p.term, &m.term)) {
            parts.push(m);
        }
    }
}

/// `cleared` of one claim, by `method`, `algebra` or `inequalities`:
/// the relations its check reads, the claim and the cited facts the
/// method combines (`algebra_unsaid`, `inequalities_unsaid`).
pub(super) fn divided_at(
    method: Method,
    at: &ClosureClaim,
    known: &Known,
    library: &Library,
) -> Vec<super::super::record::NotZero> {
    let targets = &library.targets;
    let relations = match method {
        Method::Algebra => {
            let Some(AlgebraDecided {
                read,
                facts,
                verdict: algebra::Verdict::Holds { combined, .. },
                ..
            }) = algebra_decided(at, known, targets)
            else {
                return Vec::new();
            };
            let mut relations = vec![read.claimed.clone()];
            relations.extend(
                combined
                    .iter()
                    .filter_map(|&i| facts.get(i))
                    .filter(|n| algebra_relation(n))
                    .cloned(),
            );
            relations
        }
        _ => {
            let Some(mut read) = at.read(known, targets, false) else {
                return Vec::new();
            };
            read.read_at_member(known);
            let read = read.bare(known);
            let Some(relations) = inequalities_relations(&read, known, targets) else {
                return Vec::new();
            };
            relations
        }
    };
    nonzero_parts(at, &relations, known, library)
}

/// `cleared` of an `inequalities` step with rows: the relation each row
/// writes, as `check_inequality_rows` reads the rows.
fn rows_divided(
    thm: &Theorem,
    step: &Step,
    known: &Known,
    library: &Library,
) -> Vec<NotZero> {
    let Some(Ok(written)) = rows(&step.just, &thm.path) else {
        return Vec::new();
    };
    let mut relations = Vec::new();
    for row in &written {
        let Ok(node) = row.formula.formula().and_then(|s| known.parse(&s)) else {
            return Vec::new(); // `check_inequality_rows` reports it
        };
        relations.push(node);
    }
    nonzero_parts(&ClosureClaim::step(step), &relations, known, library)
}

/// Each divisor of the sides of `relations`, taken apart as `nonzero`
/// finds it not zero, with how: what says it is read with the
/// disequalities of the requires lines above kept, as `membership` reads a
/// divisor's `≠ 0` (`ClosureClaim::read`).
fn nonzero_parts(
    at: &ClosureClaim,
    relations: &[Node],
    known: &Known,
    library: &Library,
) -> Vec<NotZero> {
    let targets = &library.targets;
    let sides: Vec<Node> = relations
        .iter()
        .flat_map(relation_sides)
        .flat_map(|side| coordinates_of(side, targets))
        .cloned()
        .collect();
    nonzero_in(at, &sides, known, library)
}

/// The divisors a side writes: those of its numbers, and the c of a matrix
/// or vector divided by c (`matrix_algebra::divisors_in`).
fn divisors_of_side(side: &Node) -> Vec<Node> {
    let mut out = methods_membership::Parts::of(side).divisors;
    out.extend(matrix_algebra::divisors_in(side));
    out
}

/// Each divisor of the terms `sides`, taken apart as `nonzero` finds it not
/// zero, with how (`nonzero_parts`).
fn nonzero_in(
    at: &ClosureClaim,
    sides: &[Node],
    known: &Known,
    library: &Library,
) -> Vec<NotZero> {
    nonzero_bound_in(at, sides, &citing::Introduced::new(), known, library)
}

/// `nonzero_in`, with the letters `bound` puts in number systems beside
/// those in scope: the letters a formula the sides stand in binds.
pub(super) fn nonzero_bound_in(
    at: &ClosureClaim,
    sides: &[Node],
    bound: &citing::Introduced,
    known: &Known,
    library: &Library,
) -> Vec<NotZero> {
    let targets = &library.targets;
    let Some(mut with_unequal) = at.read(known, targets, true) else {
        return Vec::new();
    };
    with_unequal.read_at_member(known);
    let held = MembershipIn::of(at, &with_unequal, known);
    let mut given = held.given(targets, known);
    given
        .letters
        .extend(bound.iter().map(|(name, system)| (name.clone(), *system)));
    let mut out: Vec<NotZero> = Vec::new();
    {
        for side in sides {
            for d in divisors_of_side(side) {
                for (term, how) in methods_membership::nonzero_how(&d, &given)
                    .into_iter()
                    .flatten()
                {
                    if out.iter().any(|o| known.alike(&o.term, &term)) {
                        continue;
                    }
                    let by = match how {
                        NonzeroHow::Stated(line) => {
                            let Some(by) = stated_nonzero_by(
                                line, None, at, &held, known, library,
                            ) else {
                                continue;
                            };
                            by
                        }
                        NonzeroHow::Absolute { line, way } => {
                            let Some(by) = stated_nonzero_by(
                                line,
                                Some(way),
                                at,
                                &held,
                                known,
                                library,
                            ) else {
                                continue;
                            };
                            by
                        }
                        NonzeroHow::Numerals => NonzeroBy::Numerals,
                        NonzeroHow::Positive(shown) => {
                            let stated_at = match shown.as_held() {
                                methods_membership::Shown::Stated { line } => {
                                    super::rows::stated_place(
                                        at, &held, line, known, library,
                                    )
                                }
                                _ => None,
                            };
                            NonzeroBy::Positive { shown, stated_at }
                        }
                    };
                    out.push(NotZero { term, by });
                }
            }
        }
    }
    out
}

/// A divisor's ≠ 0 read from `line`, a fact the claim rests on, with how it
/// meets the divisor where it speaks of an absolute value (`absolute`):
/// the line it is read from, itself where a line states it or the fact
/// implying it, and where the page writes that. None where no line held
/// says it.
fn stated_nonzero_by(
    line: &Node,
    absolute: Option<Absolute>,
    at: &ClosureClaim,
    held: &MembershipIn,
    known: &Known,
    library: &Library,
) -> Option<NonzeroBy> {
    let k = held
        .stated
        .iter()
        .position(|s| known.alike(s, line))
        .or_else(|| {
            held.stated.iter().position(|s| {
                implied_facts(s, known.env, &known.sorts)
                    .iter()
                    .any(|i| known.alike(i, line))
            })
        })?;
    // `with_unequal` is `ClosureClaim::read`'s, so every line it holds has
    // its place.
    let place = held.stated_in[k].clone()?;
    Some(NonzeroBy::Stated {
        line: line.clone(),
        from: held.stated[k].clone(),
        place: super::rows::stated_place(at, held, &held.stated[k], known, library),
        at: place,
        absolute,
    })
}

/// What an `algebra` step that holds combines, as `algebra_unsaid` asks of
/// it.
pub(super) struct Combines<'a> {
    /// The cited lines' facts one by one.
    pub(super) facts: &'a [Node],
    /// The facts the verdict combined, by their place among `facts`.
    pub(super) combined: &'a [usize],
    /// Whether the step reads its sums as linear
    /// (`field::says_something_linear`).
    pub(super) linear: bool,
    /// The function values the step was decided with as one
    /// (`values_as_one`): each is asked of as it was read.
    pub(super) as_one: &'a ValuesAsOne,
}

/// What an `algebra` step that holds leaves unsaid of its hypotheses
/// (`METHODS.md`, algebra): every atom of its claim and of the cited lines
/// it combines is a number, said once or by a line the step names, and
/// every divisor they write other than a numeral is not zero by such a
/// line. None where both are said. A sum the step reads as linear is no
/// atom: its parts are asked of (`linear_atoms`).
pub(super) fn algebra_unsaid(
    at: &ClosureClaim,
    read: &ClosureRead,
    combines: &Combines,
    known: &Known,
    targets: &Targets,
) -> Option<String> {
    let Combines {
        facts,
        combined,
        linear,
        as_one,
    } = combines;
    let held = MembershipIn::of(at, read, known).bare(known);
    let given = held.given(targets, known);
    let mut relations = vec![as_one.read(&read.claimed)];
    relations.extend(
        combined
            .iter()
            .filter_map(|&i| facts.get(i))
            .filter(|n| algebra_relation(n))
            .map(|n| as_one.read(n)),
    );
    for relation in &relations {
        // A 1 × 1 product is a number whose entries its matrices' `let`
        // lines say, as a matrix side's are: it asks what its operands, as
        // matrix sides, ask.
        let mut written: Vec<Node> = sides_of(relation).into_iter().cloned().collect();
        let operands: Vec<Node> = written
            .iter()
            .flat_map(matrix_algebra::one_by_one_operands)
            .collect();
        written.extend(operands);
        // A matrix side asks of each function's value it writes that the
        // value is a matrix of its size, as a number side asks of its atoms
        // (`matrix_membership::value_held`).
        let unsaid_value = written
            .iter()
            .flat_map(matrix_algebra::matrix_atoms)
            .find(|a| !matrix_membership::value_held(a, &given));
        if let Some(value) = unsaid_value {
            return Some(unsaid_matrix_value(&value, known));
        }
        // A matrix side divided by a number asks that it is not 0, as a
        // divisor of numbers does.
        if let Some(unsaid) = written
            .iter()
            .flat_map(matrix_algebra::divisors_in)
            .find_map(|d| methods_membership::unsaid_part(&d, &given))
        {
            return Some(format!(
                "nothing says {} ≠ 0, which this step needs to divide by it",
                known.print(&unsaid)
            ));
        }
        // A matrix side asks of the numbers it is multiplied by.
        let numbers: Vec<Node> = written
            .iter()
            .flat_map(matrix_algebra::numbers_in)
            .collect();
        let sides = numbers
            .iter()
            .flat_map(|side| coordinates_of(side, targets));
        for side in sides {
            let parts = methods_membership::Parts::of(side);
            let atoms: Vec<Node> = parts
                .atoms
                .iter()
                .filter(|a| !matrix_algebra::is_one_by_one(a))
                .flat_map(|a| match linear {
                    true => linear_atoms(a, known, targets),
                    false => vec![a.clone()],
                })
                .collect();
            if let Some(atom) = atoms
                .iter()
                .find(|a| !methods_membership::atom_held(a, System::C, &given))
            {
                return Some(unsaid_number(
                    atom,
                    at,
                    known,
                    "∈ ℝ or ∈ ℂ",
                    "nothing says",
                ));
            }
            if let Some(unsaid) = parts
                .divisors
                .iter()
                .find_map(|d| methods_membership::unsaid_part(d, &given))
            {
                return Some(format!(
                    "nothing says {} ≠ 0, which this step needs to divide by it",
                    known.print(&unsaid)
                ));
            }
        }
    }
    None
}

/// The message for a function's value an `algebra` step treats as a matrix
/// and nothing says is one: `nothing says F(k − 1) ∈ the n × n matrices
/// over ℂ, which this step needs`, the set the function's values are in
/// (`Shapes::values`).
fn unsaid_matrix_value(value: &Node, known: &Known) -> String {
    let set = match value
        .children()
        .first()
        .and_then(|f| known.shapes().values.get(f.text().as_str()))
    {
        Some(Shape {
            rows,
            columns,
            entries,
        }) => {
            let over = match entries {
                Entries::Real => "ℝ",
                Entries::Complex => "ℂ",
            };
            format!(
                " ∈ the {} × {} matrices over {over}",
                known.print(rows),
                known.print(columns)
            )
        }
        _ => " a matrix".to_string(),
    };
    format!(
        "nothing says {}{set}, which this step needs",
        known.print(value)
    )
}

/// What a step reading its sums as linear asks of `atom` (`METHODS.md`, A
/// finite sum is linear): of a sum the build splits (`field::linear_sum`),
/// each atom of its summand free of the sum's letter, and the sum of each
/// one holding it, Σ(k = 1 to n) w(k) of Σ(k = 1 to n) w(k)·P, which is a
/// number at each index as a sum's membership is; of any other atom, the
/// atom.
pub(super) fn linear_atoms(atom: &Node, known: &Known, targets: &Targets) -> Vec<Node> {
    let Some(sum) = methods_membership::Summed::of(atom) else {
        return vec![atom.clone()];
    };
    let labels = FloatLabels::new(IndexMap::new());
    let term = term_of_node(&matching::bare(atom, known.ctx), targets);
    if field::linear_sum(&term, &labels).is_none() {
        return vec![atom.clone()];
    }
    let [index, start, end, _] = atom.children() else {
        return vec![atom.clone()];
    };
    methods_membership::Parts::of(sum.body)
        .atoms
        .into_iter()
        .map(|part| match part.names().contains(sum.index) {
            true => atom.with_children(vec![
                index.clone(),
                start.clone(),
                end.clone(),
                part,
            ]),
            false => part,
        })
        .collect()
}

/// What an `inequalities` step that holds leaves unsaid of its hypotheses
/// (`METHODS.md`, inequalities): every atom of its claim and of the facts
/// the step combines (`inequalities::combined`), not of every sentence a
/// cited line says, is a real number, said once or by a line the step
/// names, and a divisor that is not a numeral is not zero by such a line.
/// None where both are said.
pub(super) fn inequalities_unsaid(
    at: &ClosureClaim,
    read: &ClosureRead,
    known: &Known,
    targets: &Targets,
) -> Option<String> {
    let relations = inequalities_relations(read, known, targets)?;
    real_unsaid(at, read, &relations, known, targets)
}

/// The relations an `inequalities` claim's hypotheses are asked of: the
/// claim's parts, and the facts of the cited lines the method combines
/// (`inequalities::combined`); None where it combines none to the claim.
/// `read` is the claim read as the method decides it, its identity
/// elements dropped (`ClosureRead::bare`).
pub(super) fn inequalities_relations(
    read: &ClosureRead,
    known: &Known,
    targets: &Targets,
) -> Option<Vec<Node>> {
    let labels = FloatLabels::new(IndexMap::new());
    // The cited lines fact by fact, so that a line saying several things
    // asks only of the ones combined.
    let mut facts: Vec<Node> = Vec::new();
    let mut line_of: Vec<usize> = Vec::new();
    for (said, &line) in read.lines.iter().zip(&read.line_of) {
        for part in known.conjuncts(said) {
            facts.push(part);
            line_of.push(line);
        }
    }
    let implied: Vec<Term> = facts
        .iter()
        .flat_map(|part| implied_facts(part, known.env, &known.sorts))
        .chain(read.member_implies(known))
        .map(|n| term_of_node(&n, targets))
        .collect();
    let terms: Vec<Term> = facts.iter().map(|n| term_of_node(n, targets)).collect();
    let claimed = term_of_node(&read.claimed, targets);
    let used = inequalities::combined(&claimed, &terms, &line_of, &implied, &labels)?;
    Some(
        known
            .conjuncts(&read.claimed)
            .into_iter()
            .chain(used.cited.iter().filter_map(|&i| facts.get(i).cloned()))
            .collect(),
    )
}

/// What `relations` leave unsaid of an order's hypotheses (`METHODS.md`,
/// inequalities, Hypotheses): every atom of their sides a real number, and
/// every divisor that is not a numeral not zero, each said once or by a line
/// the step names. None where both are said.
pub(super) fn real_unsaid(
    at: &ClosureClaim,
    read: &ClosureRead,
    relations: &[Node],
    known: &Known,
    targets: &Targets,
) -> Option<String> {
    unsaid_of(at, read, relations, known, targets).map(|u| match &u {
        Unsaid::Real(atom) => unsaid_number(atom, at, known, "∈ ℝ", "nothing says"),
        Unsaid::Nonzero(_) => u.said(known),
    })
}

/// The message for an atom a method needs to be a number and nothing says
/// is one: a point is never one, which no line can say, so a point is told
/// that the step treats it as a number (`METHODS.md`, Rows: each row's atoms
/// are real); any other atom is told what is not said of it, `systems`
/// being "∈ ℝ" or "∈ ℝ or ∈ ℂ" and `nothing` how the message opens.
pub(super) fn unsaid_number(
    atom: &Node,
    at: &ClosureClaim,
    known: &Known,
    systems: &str,
    nothing: &str,
) -> String {
    let point = atom.is_name()
        && super::super::library::points_introduced(known, at.step)
            .contains(atom.text().as_str());
    if point {
        format!(
            "this step treats {} as a number, and it is a point",
            known.print(atom)
        )
    } else {
        format!(
            "{nothing} {} {systems}, which this step needs",
            known.print(atom)
        )
    }
}

/// What an order's relations need of a term that nothing says.
pub(super) enum Unsaid {
    /// An atom of a side, which has to be a real number.
    Real(Node),
    /// A divisor, or the part of one, which has to be other than 0.
    Nonzero(Node),
}

impl Unsaid {
    pub(super) fn said(&self, known: &Known) -> String {
        self.told(known, "nothing says")
    }

    /// The message, opening with `nothing`: "nothing says", or "nothing
    /// above says" where a line below says it.
    pub(super) fn told(&self, known: &Known, nothing: &str) -> String {
        match self {
            Unsaid::Real(atom) => {
                format!("{nothing} {} ∈ ℝ, which this step needs", known.print(atom))
            }
            Unsaid::Nonzero(part) => format!(
                "{nothing} {} ≠ 0, which this step needs to divide by it",
                known.print(part)
            ),
        }
    }
}

/// `real_unsaid`, naming the term and what it needs.
pub(super) fn unsaid_of(
    at: &ClosureClaim,
    read: &ClosureRead,
    relations: &[Node],
    known: &Known,
    targets: &Targets,
) -> Option<Unsaid> {
    let held = MembershipIn::of(at, read, known).bare(known);
    let given = held.given(targets, known);
    for relation in relations {
        for side in relation_sides(relation) {
            let parts = methods_membership::Parts::of(side);
            if let Some(atom) = parts
                .atoms
                .iter()
                .find(|a| !methods_membership::atom_held(a, System::R, &given))
            {
                return Some(Unsaid::Real(atom.clone()));
            }
            if let Some(unsaid) = parts
                .divisors
                .iter()
                .find_map(|d| methods_membership::unsaid_part(d, &given))
            {
                return Some(Unsaid::Nonzero(unsaid));
            }
        }
    }
    None
}

/// A relation of `=`, `≠`, `<`, `≤`, `>` or `≥` as the page writes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Rel {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Rel {
    pub(super) fn of(node: &Node) -> Option<Rel> {
        // A disequality is the negation of an equation (`Related::of`): a
        // record declares `_ ≠ _` the negation of `_ = _`.
        match node.spelling() {
            EQUALS => Some(Rel::Eq),
            LESS => Some(Rel::Lt),
            AT_MOST => Some(Rel::Le),
            GREATER => Some(Rel::Gt),
            AT_LEAST => Some(Rel::Ge),
            _ => None,
        }
    }

    pub(super) fn up(self) -> bool {
        matches!(self, Rel::Lt | Rel::Le)
    }

    pub(super) fn down(self) -> bool {
        matches!(self, Rel::Gt | Rel::Ge)
    }

    /// set.mm's label for the relation read going up, `>` as `<`: `wceq`,
    /// `cle` or `clt`, as the rules compose a chain (`rules::link_composed`).
    /// None for `≠`, which no chain joins by.
    fn going_up(self) -> Option<&'static str> {
        match self {
            Rel::Eq => Some("wceq"),
            Rel::Le | Rel::Ge => Some("cle"),
            Rel::Lt | Rel::Gt => Some("clt"),
            Rel::Ne => None,
        }
    }

    /// The same relation read from its right side: `a < b` is `b > a`.
    pub(super) fn converse(self) -> Rel {
        match self {
            Rel::Eq => Rel::Eq,
            Rel::Ne => Rel::Ne,
            Rel::Lt => Rel::Gt,
            Rel::Le => Rel::Ge,
            Rel::Gt => Rel::Lt,
            Rel::Ge => Rel::Le,
        }
    }
}

/// One relation between two terms, its sides as the page writes them, and
/// the formula it is read from.
#[derive(Clone, Debug)]
pub(super) struct Related {
    pub(super) left: Node,
    pub(super) right: Node,
    pub(super) rel: Rel,
    pub(super) said: Node,
    /// Whether the line it is taken from writes it; one the line says
    /// without writing it has no written orientation (`METHODS.md`,
    /// inequalities, the first row).
    pub(super) written: bool,
    /// Whether it is read from the right side of the formula it is taken
    /// from (`turned`).
    pub(super) turned: bool,
}

impl Related {
    /// A formula that is one relation; None for any other, a conjunction of
    /// two among them. `a ≠ b` is read as the negation of `a = b`.
    pub(super) fn of(node: &Node) -> Option<Related> {
        if let (LOGICAL_NOT, [inner]) = (node.notation(), node.children()) {
            let equation = Related::of(inner).filter(|e| e.rel == Rel::Eq)?;
            return Some(Related {
                rel: Rel::Ne,
                said: node.clone(),
                ..equation
            });
        }
        let rel = Rel::of(node)?;
        let [left, right] = node.children() else {
            return None;
        };
        Some(Related {
            left: left.clone(),
            right: right.clone(),
            rel,
            said: node.clone(),
            written: true,
            turned: false,
        })
    }

    /// The link read from its right side, from the same formula.
    pub(super) fn turned(&self) -> Related {
        Related {
            left: self.right.clone(),
            right: self.left.clone(),
            rel: self.rel.converse(),
            said: self.said.clone(),
            written: self.written,
            turned: !self.turned,
        }
    }

    /// Whether this says what `other` says, as written or read from its
    /// right side.
    pub(super) fn says(&self, other: &Related, known: &Known) -> bool {
        let same = |a: &Related, b: &Related| {
            a.rel == b.rel
                && known.alike(&a.left, &b.left)
                && known.alike(&a.right, &b.right)
        };
        same(self, other) || same(self, &other.turned())
    }

    /// Whether this says what `other` says, written the same way round: a
    /// row's relation as it stands (`METHODS.md`, inequalities, Rows), where
    /// turning an order round is a `restate` row of its own.
    pub(super) fn says_as_written(&self, other: &Related, known: &Known) -> bool {
        self.rel == other.rel
            && known.alike(&self.left, &other.left)
            && known.alike(&self.right, &other.right)
    }
}

/// The relation a chain of these links gives (`METHODS.md`, transitivity),
/// as a calculation's: `=` where every link is `=`, and otherwise the order
/// it goes, strict where a link is. None for a chain going both ways.
pub(super) fn chain_rel(links: &[Related]) -> Option<Rel> {
    let up = links.iter().any(|l| l.rel.up());
    let down = links.iter().any(|l| l.rel.down());
    if up && down {
        return None;
    }
    // Each link read going up, `b > a` as `a < b`, composed as a chain going
    // up composes (`rules::link_composed`), from `=`, which leaves whatever
    // follows it as it is.
    let joined = links.iter().try_fold("wceq", |above, l| {
        rules::link_composed(above, l.rel.going_up()?)
    })?;
    Some(match (joined, down) {
        ("cle", false) => Rel::Le,
        ("clt", false) => Rel::Lt,
        ("cle", true) => Rel::Ge,
        ("clt", true) => Rel::Gt,
        _ => Rel::Eq,
    })
}

/// Whether `term` starts `link`, as written or, for an equation, from its
/// right side.
pub(super) fn starts(term: &Node, link: &Related, known: &Known) -> bool {
    known.alike(term, &link.left) || known.alike(term, &link.right)
}

/// Each relation of `=`, `≠`, `<`, `≤`, `>` or `≥` the line `r` in a step's
/// scope says (`Known::says`), as written: the line's own, or of a line
/// saying several things, `0 < x and x < 1`, each of them, an equation of a
/// chain and a bound a membership or a range gives among them, each with
/// whether the line writes it.
pub(super) fn line_relations(step: &Step, r: &str, known: &Known) -> Vec<Related> {
    let Some(stated) = known.scope(step).get(r).cloned() else {
        return Vec::new();
    };
    let mut out: Vec<Related> = Vec::new();
    for said in known.says(&stated).iter() {
        let Some(mut related) = Related::of(&said.written) else {
            continue;
        };
        related.written = said.from.is_written();
        if !out.iter().any(|o| known.alike(&o.said, &related.said)) {
            out.push(related);
        }
    }
    out
}

/// A define of a theorem names something new, and names a thing.
///
/// Its name is no letter the theorem introduces, by a `let` or an `obtain`,
/// and no other define's of the theorem: a name stands for one thing, so a
/// line saying x says which x. And what it names is a number, a set or a
/// map, never a statement, as a statement is nothing for the name to equal
/// (`SYNTAX.md`, a define).
pub fn check_define_names(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    scopes: &[FileScope],
) {
    let letters = introduced(thm, known);
    let mut named: IndexMap<String, usize> = IndexMap::new();
    for d in &thm.defines {
        let Built(said) = define_parts(&d.text) else {
            continue;
        };
        for name in said.names() {
            if letters.contains(&name) {
                report.say(
                    &thm.path,
                    d.line,
                    format!(
                        "define {} names {name}, which theorem {} already introduces",
                        d.label, thm.name
                    ),
                );
            } else if let Some(at) = named.get(&name) {
                report.say(
                    &thm.path,
                    d.line,
                    format!("{name} is already defined at line {at}"),
                );
            }
            named.entry(name).or_insert(d.line);
        }
        let Some(name) = define_named(thm, &d.label, scopes) else {
            continue;
        };
        let defined = known.citing(slice::from_ref(&d.label));
        // A function's value is a thing as the name is: Q(x) = x < 1 is a
        // statement of x, and no function.
        if let Some(Defined::Rule(rule)) = defined.get(&name) {
            if rule.body.sort().is("formula") {
                report.say(
                    &thm.path,
                    d.line,
                    format!(
                        "define {} says each value of {name} is {}, a statement, and a define names a thing: a number, a set or a map",
                        d.label,
                        known.print(&rule.body)
                    ),
                );
            }
        }
        if let Some(Defined::Term(term)) = defined.get(&name) {
            if term.sort().is("formula") {
                report.say(
                    &thm.path,
                    d.line,
                    format!(
                        "define {} says {name} is {}, a statement, and a define names a thing: a number, a set or a map",
                        d.label,
                        known.print(term)
                    ),
                );
            }
        }
    }
}

/// The equation a define of a name says, `e = ⌊A + 1/2⌋ − A` of `let e =
/// ⌊A + 1/2⌋ − A`, as a link citing it reads it (`SYNTAX.md`, a step may
/// cite a define); None where `r` carries no define of a name standing for
/// a term.
pub(in crate::checker) fn define_equation(
    thm: &Theorem,
    step: &Step,
    r: &str,
    known: &Known,
) -> Option<Node> {
    let name = define_named(thm, r, known.env.scopes)?;
    let defined = known.citing(&[r.to_string()]);
    let Some(Defined::Term(term)) = defined.get(&name) else {
        return None;
    };
    let named = Written::new(&name, &thm.path, step.just.line)
        .formula()
        .ok()?;
    let named = known.read_as_written(&named)?;
    Some(made(known.env.g, EQUALS, vec![named, term.clone()]))
}

/// A define of a function cited among a chain's lines, as a calculation's
/// link citing it is read: an equation between the term the line before
/// ends at and the one the line after starts from, which the define makes
/// one. Each such equation the neighbouring lines' terms give, the claim's
/// first and last terms standing for the lines at the ends; none where `r`
/// is no define.
pub(super) fn define_applied(
    thm: &Theorem,
    step: &Step,
    r: &str,
    known: &Known,
) -> Vec<Related> {
    if !thm.defines.iter().any(|d| d.label == r) {
        return Vec::new();
    }
    let refs = &step.just.refs;
    let Some(at) = refs.iter().position(|x| x == r) else {
        return Vec::new();
    };
    let claim = known
        .whole_as_written(&step.claim)
        .as_ref()
        .and_then(Related::of);
    let terms_of = |i: Option<usize>, end: fn(&Related) -> Node| -> Vec<Node> {
        match i.and_then(|i| refs.get(i)) {
            Some(other) => line_relations(step, other, known)
                .iter()
                .flat_map(|l| [l.left.clone(), l.right.clone()])
                .collect(),
            None => claim.iter().map(end).collect(),
        }
    };
    let before = terms_of(at.checked_sub(1), |c| c.left.clone());
    let after = terms_of(Some(at + 1), |c| c.right.clone());
    let unfolds = known.unfolds_citing(slice::from_ref(&r.to_string()));
    let mut out = Vec::new();
    for one in &before {
        for other in &after {
            let met = known.alike_through(one, other, Some(&unfolds));
            if met.is_some_and(|m| m.reads_out_define()) {
                let said = made(known.env.g, EQUALS, vec![one.clone(), other.clone()]);
                out.extend(Related::of(&said));
            }
        }
    }
    out
}

/// What the line `r` in a step's scope says (`Known::says`), as written.
pub(super) fn cited_says(step: &Step, r: &str, known: &Known) -> Vec<Node> {
    let Some(stated) = known.scope(step).get(r).cloned() else {
        return Vec::new();
    };
    known
        .says(&stated)
        .iter()
        .map(|s| s.written.clone())
        .collect()
}

/// The lines a step cites, each as one link, in the order cited
/// (`METHODS.md`, transitivity): a line's relation, or of a line saying
/// several, the one of them that meets its neighbours, which is to be one
/// only. A define of a name says its equation besides any kind of number it
/// gives. The first line with no such relation reported.
pub(super) fn cited_links(
    thm: &Theorem,
    step: &Step,
    known: &Known,
    method: &str,
) -> Checked<Vec<Related>> {
    let number = &step.number;
    let mut each: Vec<Vec<Related>> = Vec::new();
    for r in &step.just.refs {
        let mut said: Vec<Related> = line_relations(step, r, known)
            .into_iter()
            .filter(|l| l.rel != Rel::Ne)
            .collect();
        said.extend(
            define_equation(thm, step, r, known)
                .as_ref()
                .and_then(Related::of),
        );
        if said.is_empty() {
            said = define_applied(thm, step, r, known);
        }
        if said.is_empty() {
            // A membership is what a requires line takes from a line, where
            // the page does not say it once.
            let membership = cited_says(step, r, known).iter().any(|c| {
                c.notation() == MEMBERSHIP
                    && super::super::citations::membership_said_once(c, step, known)
                        .is_none()
            });
            let instead = if membership {
                ", and a membership it states is taken by a requires line"
            } else {
                ""
            };
            return Err(Problem::new(
                &thm.path,
                step.just.line,
                format!(
                    "step {number} cites {r} by {method}, and {r} states no relation of =, <, ≤, > or ≥{instead}"
                ),
            ));
        }
        each.push(said);
    }
    // Where a line says several relations, the claim decides
    // (`METHODS.md`, transitivity): the one taken from each line is the one
    // making a chain from the claim's first term to its last.
    if each.iter().any(|said| said.len() > 1) {
        let reaching = reaching_claim(thm, step, &each, known);
        match reaching.as_slice() {
            [one] => return Ok(one.clone()),
            [_, _, ..] => {
                return Err(Problem::new(
                    &thm.path,
                    step.just.line,
                    format!(
                        "step {number} cites lines by {method} that say several relations, and more than one choice of them reaches the claim"
                    ),
                ));
            }
            [] => {}
        }
    }
    let meets = |a: &Related, b: &Related| {
        starts(&a.left, b, known) || starts(&a.right, b, known)
    };
    let mut out: Vec<Related> = Vec::new();
    for (i, said) in each.iter().enumerate() {
        if let [one] = said.as_slice() {
            out.push(one.clone());
            continue;
        }
        let fits: Vec<&Related> = said
            .iter()
            .filter(|s| match out.last() {
                Some(before) => meets(before, s),
                None => each
                    .get(i + 1)
                    .is_some_and(|next| next.iter().any(|n| meets(s, n))),
            })
            .collect();
        let [one] = fits.as_slice() else {
            return Err(Problem::new(
                &thm.path,
                step.just.line,
                format!(
                    "step {number} cites {} by {method}, which says several relations, and not just one of them meets the lines it is cited with",
                    step.just.refs[i]
                ),
            ));
        };
        out.push((*one).clone());
    }
    Ok(out)
}

/// Each choice of one relation from each cited line, `each` in the order
/// cited, whose chain reaches the step's claim; none where the claim does
/// not read or no choice reaches it. Choices whose relations are the same
/// formulas are one.
pub(super) fn reaching_claim(
    thm: &Theorem,
    step: &Step,
    each: &[Vec<Related>],
    known: &Known,
) -> Vec<Vec<Related>> {
    let Some(claim) = known
        .whole_as_written(&step.claim)
        .as_ref()
        .and_then(Related::of)
    else {
        return Vec::new();
    };
    let mut choices: Vec<Vec<Related>> = vec![Vec::new()];
    for said in each {
        choices = choices
            .into_iter()
            .flat_map(|before| {
                said.iter().map(move |one| {
                    let mut next = before.clone();
                    next.push(one.clone());
                    next
                })
            })
            .collect();
    }
    let mut out: Vec<Vec<Related>> = Vec::new();
    for choice in choices {
        let Ok(chained) = chain_of(thm, step, &choice, known) else {
            continue;
        };
        if !claim.says(&chained, known) {
            continue;
        }
        let seen = out.iter().any(|o| {
            o.iter()
                .zip(&choice)
                .all(|(a, b)| known.alike(&a.said, &b.said))
        });
        if !seen {
            out.push(choice);
        }
    }
    out
}

/// The relation each line a `transitivity` step cites gives its chain, as
/// written, with where it stands in the line and whether the chain reads it
/// from its right side, by the line of each step's justification
/// (`CheckedTheorem::links`), a requires line naming it by its own line; a
/// step whose lines make no chain has none, and is among the theorem's
/// problems.
pub fn transitivity_links(
    thm: &Theorem,
    known: &Known,
    library: &Library,
) -> IndexMap<usize, Chain> {
    let defines = define_labels(thm, known.env.scopes);
    steps_by(thm, Method::Transitivity)
        .iter()
        .filter_map(|s| {
            let links = cited_links(thm, s, known, "transitivity").ok()?;
            let chain = faced(thm, s, &links, known).ok()?;
            let each = links.iter().zip(&chain).zip(&s.just.refs);
            let linked = each
                .enumerate()
                .map(|(i, ((link, read), r))| {
                    let define_met = defines
                        .contains(r.as_str())
                        .then(|| define_equation_meeting(&link.said, r, known))
                        .flatten()
                        .flatten();
                    ChainLink {
                        said: link.said.clone(),
                        at: order_line(thm, s, r, &link.said, known, library),
                        turned: read.turned,
                        joint: match i.checked_sub(1).map(|before| &chain[before]) {
                            Some(before) => known
                                .alike_how(&before.right, &read.left)
                                .unwrap_or_default(),
                            None => Meeting::default(),
                        },
                        define_facing: defines
                            .contains(r.as_str())
                            .then(|| {
                                define_link_facing(
                                    thm,
                                    s,
                                    r,
                                    &link.said,
                                    define_met.as_ref(),
                                    known,
                                )
                            })
                            .flatten(),
                        define_met,
                    }
                })
                .collect();
            let met = chain_ends_met(thm, s, &links, known)?;
            let same = |a: &Node, b: &Node| known.print(a) == known.print(b);
            let as_written = chain.windows(2).all(|w| same(&w[0].right, &w[1].left))
                && [&met.first, &met.last]
                    .iter()
                    .all(|e| same(&e.claim, &e.end));
            let falls = chain.iter().any(|l| matches!(l.rel, Rel::Gt | Rel::Ge));
            let ends = super::super::record::ChainEnds {
                first: met.first.meeting,
                last: met.last.meeting,
            };
            Some((
                s.just.line,
                Chain {
                    links: linked,
                    claim_turned: met.claim_turned,
                    as_written,
                    falls,
                    ends,
                },
            ))
        })
        .collect()
}

/// How a `transitivity` step's chain's ends meet its claim's sides
/// (`chain_ends_met`).
pub(super) struct ChainEndsMet {
    /// Whether the claim runs from the chain's last right side, written the
    /// other way round.
    pub claim_turned: bool,
    pub first: EndMet,
    pub last: EndMet,
}

/// One end of a chain and the claim's side it meets.
pub(super) struct EndMet {
    /// The claim's side, as written.
    pub claim: Node,
    /// The chain's term at that end, as the cited line writes it.
    pub end: Node,
    /// How the two meet (`Known::alike_how`), the claim's side the first
    /// tree: n·1 met with n drops 1 from the second.
    pub meeting: Meeting,
}

/// How the chain `links` of the `transitivity` step `s` meets its claim at
/// each end. The claim runs from the chain's first left side, or from its
/// last right side, written the other way round. None where the step does
/// not read as a chain.
pub(super) fn chain_ends_met(
    thm: &Theorem,
    s: &Step,
    links: &[Related],
    known: &Known,
) -> Option<ChainEndsMet> {
    let ends = chain_of(thm, s, links, known).ok()?;
    let claim = Related::of(&known.whole_as_written(&s.claim)?)?;
    let claim_turned = !known.alike(&claim.left, &ends.left);
    let (left, right) = match claim_turned {
        false => (claim.left, claim.right),
        true => (claim.right, claim.left),
    };
    Some(ChainEndsMet {
        claim_turned,
        first: end_met(left, ends.left, known),
        last: end_met(right, ends.right, known),
    })
}

/// The claim's side `claim` and the chain's end `end`, with how they meet.
fn end_met(claim: Node, end: Node, known: &Known) -> EndMet {
    EndMet {
        meeting: known.alike_how(&claim, &end).unwrap_or_default(),
        claim,
        end,
    }
}

/// What each order step rests on (`CheckedTheorem::orders`), by the line of
/// its justification: each plain `inequalities` step and each requires line
/// whose reason is `inequalities`, the combination the checker decided it by
/// (`inequalities::combined`); each step with rows, the line its first row
/// writes out; each requires line naming one manipulation, the line it
/// manipulates. One with a fact that stands nowhere a backend can name it
/// is left out.
pub fn order_steps(
    thm: &Theorem,
    known: &Known,
    library: &Library,
) -> IndexMap<usize, OrderStep> {
    let mut out = IndexMap::new();
    let carried = thm.carried_requires();
    for step in &thm.steps {
        if step.just.head.is(Method::Inequalities) {
            let recorded = match step.just.rows.is_empty() {
                true => combined_order(thm, &ClosureClaim::step(step), known, library),
                false => rows_order(thm, step, known, library),
            };
            if let Some(order) = recorded {
                out.insert(step.just.line, order);
            }
        }
        requires_orders(thm, step, known, library, &mut out);
    }
    for step in &carried {
        requires_orders(thm, step, known, library, &mut out);
    }
    out
}

/// The order each requires line of `step` records, a manipulation's or an
/// `inequalities` line's, by its line, into `out`.
fn requires_orders(
    thm: &Theorem,
    step: &Step,
    known: &Known,
    library: &Library,
    out: &mut IndexMap<usize, OrderStep>,
) {
    for req in &step.requires {
        let recorded = match req.is(Method::Inequalities) {
            true => {
                combined_order(thm, &ClosureClaim::requires(step, req), known, library)
            }
            false => manipulation_order(thm, step, req, known, library),
        };
        if let Some(order) = recorded {
            out.insert(req.line, order);
        }
    }
}

/// A fact a membership among an order step's facts implies
/// (`combined_order`), with the rule, and the fact it is implied by, by its
/// place; None for the member a claim said of every member is read at.
pub(super) struct ImpliedFact {
    pub(super) node: Node,
    pub(super) rule: Implication,
    pub(super) from: Option<usize>,
}

/// What a plain order claim rests on, read as `inequalities_hold` reads it
/// to decide it: each fact of the lines it cites, part by part, and what a
/// membership among them, or the member it is read at, implies.
pub(super) fn combined_order(
    thm: &Theorem,
    at: &ClosureClaim,
    known: &Known,
    library: &Library,
) -> Option<OrderStep> {
    let targets = &library.targets;
    let mut read = at.read(known, targets, false)?;
    read.read_at_member(known);
    let mut facts: Vec<Node> = Vec::new();
    let mut line_of: Vec<usize> = Vec::new();
    for (said, &line) in read.lines.iter().zip(&read.line_of) {
        for part in known.conjuncts(said) {
            facts.push(part);
            line_of.push(line);
        }
    }
    let mut implied: Vec<ImpliedFact> = Vec::new();
    for (i, part) in facts.iter().enumerate() {
        for (node, rule) in citing::implied_by(part, known.env, &known.sorts) {
            implied.push(ImpliedFact {
                node,
                rule,
                from: Some(i),
            });
        }
    }
    if let Some(member) = &read.member {
        for (node, rule) in citing::implied_by(member, known.env, &known.sorts) {
            implied.push(ImpliedFact {
                node,
                rule,
                from: None,
            });
        }
    }
    // Decided on the claim and the facts with their identity elements
    // dropped, as `inequalities_hold` decides it; each fact is placed as the
    // page writes it.
    let labels = FloatLabels::new(IndexMap::new());
    let bare_term = |n: &Node| term_of_node(&matching::bare(n, known.ctx), targets);
    let terms: Vec<Term> = facts.iter().map(bare_term).collect();
    let implied_terms: Vec<Term> = implied.iter().map(|i| bare_term(&i.node)).collect();
    let fact_of = |source: inequalities::Source| -> Option<OrderFact> {
        match source {
            inequalities::Source::Cited(i) => {
                order_fact(thm, at, line_of[i], &facts[i], known, library)
            }
            // What a fact implies stands where the fact does, with the rule.
            inequalities::Source::Implied(j) => {
                let one = &implied[j];
                let Some(i) = one.from else {
                    return Some(OrderFact::Member {
                        implied: one.rule,
                        written: one.node.clone(),
                    });
                };
                match order_fact(thm, at, line_of[i], &facts[i], known, library)? {
                    OrderFact::Line(source) => Some(OrderFact::Line(FirstAt {
                        written: one.node.clone(),
                        implied: Some(one.rule),
                        implying: Some(Box::new(source.written.clone())),
                        ..source
                    })),
                    OrderFact::Define(define) => Some(OrderFact::Kind {
                        define,
                        implied: one.rule,
                        written: one.node.clone(),
                    }),
                    _ => None,
                }
            }
        }
    };
    let mut sentences = Vec::new();
    for sentence in &read.sentences {
        let claimed = bare_term(sentence);
        let combined = inequalities::combined(
            &claimed,
            &terms,
            &line_of,
            &implied_terms,
            &labels,
        )?;
        // A define the step cites is read written out, its name its value,
        // so its equation stands among what every part adds.
        let defines: Vec<OrderFact> = at
            .refs
            .iter()
            .filter(|r| thm.defines.iter().any(|d| d.label == **r))
            .map(|r| OrderFact::Define(r.clone()))
            .collect();
        let mut parts = Vec::new();
        for part in combined.parts {
            let restates = match part.restates {
                Some(r) => Some(OrderRestated {
                    by: fact_of(r.by)?,
                    turned: r.turned,
                }),
                None => None,
            };
            let mut uses: Vec<OrderFact> =
                part.uses.into_iter().map(fact_of).collect::<Option<_>>()?;
            for d in &defines {
                let named = |f: &OrderFact| matches!((f, d), (OrderFact::Define(a), OrderFact::Define(b)) if a == b);
                if !uses.iter().any(named) {
                    uses.push(d.clone());
                }
            }
            let combination = match &part.combination {
                Some(c) => Some(c.named(&|s: &inequalities::Source| fact_of(*s))?),
                None => None,
            };
            parts.push(OrderPart {
                uses,
                split: part.split.into_iter().map(fact_of).collect::<Option<_>>()?,
                restates,
                weakened: None,
                combination,
            });
        }
        sentences.push(parts);
    }
    Some(OrderStep { sentences })
}

/// Where `fact`, of the line `line` among what `at` reads (`ClosureRead::
/// line_of`), stands: a sentence or part of a cited line, a cited define's
/// equation, or a requires line above. None where it stands in none of
/// those as one sentence.
pub(super) fn order_fact(
    thm: &Theorem,
    at: &ClosureClaim,
    line: usize,
    fact: &Node,
    known: &Known,
    library: &Library,
) -> Option<OrderFact> {
    if let Some(r) = at.refs.get(line) {
        if thm.defines.iter().any(|d| d.label == *r) {
            return Some(OrderFact::Define(r.clone()));
        }
    }
    line_fact(at, line, fact, known, library).map(OrderFact::Line)
}

/// Where `fact`, which the line at `line` among `at`'s lines says
/// (`ClosureRead::line_of`), stands in it: a cited line's sentence or part,
/// or a requires line above the step. None where the line does not say it.
pub(super) fn line_fact(
    at: &ClosureClaim,
    line: usize,
    fact: &Node,
    known: &Known,
    library: &Library,
) -> Option<FirstAt> {
    let Some(r) = at.refs.get(line) else {
        let above = at.above.get(line - at.refs.len())?;
        return super::super::citations::fact_in_requires(
            at.refs, above, fact, known, library,
        );
    };
    // The line is read with every define the step cites written out, as
    // the step reads it; it is looked in first.
    let mut refs = vec![r.clone()];
    refs.extend(at.refs.iter().filter(|o| *o != r).cloned());
    super::super::citations::fact_at(at.step, &refs, None, fact, known, library)
        .filter(|found| found.line == *r)
}

/// What an `inequalities` step with rows rests on: the line its first row
/// writes out, and, where its last row weakens an order to a disequality,
/// which way the order runs.
pub(super) fn rows_order(
    thm: &Theorem,
    step: &Step,
    known: &Known,
    library: &Library,
) -> Option<OrderStep> {
    let written = rows(&step.just, &thm.path)?.ok()?;
    let RowReason::Cited(r) = &written.first()?.reason else {
        return None;
    };
    let read = rows_related(&written, known)?;
    // The relation of the line the first row writes out, as
    // `check_inequality_rows` finds it.
    let said = line_relations(step, r, known).into_iter().find(|line| {
        line.says_as_written(&read[0], known)
            || (!line.written && line.says(&read[0], known))
    })?;
    let first = order_line(thm, step, r, &said.said, known, library)?;
    let weakened = match (written.last().map(|w| &w.reason), read.as_slice()) {
        (Some(RowReason::Weakening), [.., above, last]) if last.rel == Rel::Ne => {
            Some(weakened_of(above.rel)?)
        }
        _ => None,
    };
    // Rows from a disequality turn it round and nothing more: the claim is
    // the line, turned where an odd number of rows turns it.
    if read[0].rel == Rel::Ne {
        let turns = written
            .iter()
            .filter(|w| matches!(w.reason, RowReason::Restate))
            .count();
        return Some(OrderStep {
            sentences: vec![vec![OrderPart {
                uses: Vec::new(),
                split: Vec::new(),
                restates: Some(OrderRestated {
                    by: first,
                    turned: turns % 2 == 1,
                }),
                weakened: None,
                combination: None,
            }]],
        });
    }
    Some(OrderStep {
        sentences: vec![vec![OrderPart {
            uses: vec![first],
            split: Vec::new(),
            restates: None,
            weakened,
            combination: None,
        }]],
    })
}

/// What a requires line naming one manipulation, `requires q ≠ 0:
/// weakening, from 2.1`, rests on: the relation of the line it cites that
/// the manipulation makes its fact of, as `check_requires_manipulations`
/// finds it. None of any other requires line.
pub(super) fn manipulation_order(
    thm: &Theorem,
    step: &Step,
    req: &Requires,
    known: &Known,
    library: &Library,
) -> Option<OrderStep> {
    let read = manipulation_read(thm, step, req, known, &library.targets)?;
    let weakened = match (&read.reason, read.fact.rel) {
        (RowReason::Weakening, Rel::Ne) => Some(weakened_of(read.from.rel)?),
        _ => None,
    };
    let from = order_line(thm, step, &read.cited, &read.from.said, known, library)?;
    Some(OrderStep {
        sentences: vec![vec![OrderPart {
            uses: vec![from],
            split: Vec::new(),
            restates: None,
            weakened,
            combination: None,
        }]],
    })
}

/// An `inequalities` step's rows, each read as the single relation it is
/// (`check_inequality_rows`); None where one does not read as one.
fn rows_related(written: &[Row], known: &Known) -> Option<Vec<Related>> {
    written
        .iter()
        .map(|row| {
            let node = known.parse(&row.formula.formula().ok()?).ok()?;
            Related::of(&node)
        })
        .collect()
}

/// A requires line naming one manipulation, read as
/// `check_requires_manipulations` reads it (`manipulation_read`).
struct ManipulationRead {
    /// The manipulation, as the row it would be.
    reason: RowReason,
    /// The line's fact.
    fact: Related,
    /// The label of the one line it cites.
    cited: String,
    /// The relation of that line the manipulation makes the fact of.
    from: Related,
}

/// The requires line `req` of `step` read as one manipulation of the line
/// it cites; None of any other requires line, and of one whose fact is no
/// manipulation of that line (`check_requires_manipulations` reports it).
fn manipulation_read(
    thm: &Theorem,
    step: &Step,
    req: &Requires,
    known: &Known,
    targets: &Targets,
) -> Option<ManipulationRead> {
    let Ok(by) = &req.by else {
        return None;
    };
    let Head::Manipulation(made) = &by.head else {
        return None;
    };
    let [cited] = req.lines() else {
        return None;
    };
    let reason = made.as_row(&thm.path, req.line);
    let fact = Related::of(&known.whole_as_written(&req.fact)?)?;
    let term = match &reason {
        RowReason::Adding(t) | RowReason::Multiplying(t) => {
            Some(reason_term(&t.clone(), known).ok()?)
        }
        _ => None,
    };
    let from = line_relations(step, cited, known)
        .into_iter()
        .find(|line| {
            row_follows(line, &fact, &reason, term.as_ref(), known, targets)
        })?;
    Some(ManipulationRead {
        reason,
        fact,
        cited: cited.clone(),
        from,
    })
}

/// The notations whose parts stand in no order that each `inequalities`
/// row after the first and the row above write in more than one order, by
/// the row's line; and that each requires line naming one manipulation
/// and the relation it is made of write so, by the requires line
/// (`CheckedTheorem::rows_commuted`).
pub fn rows_commuted(
    thm: &Theorem,
    known: &Known,
    targets: &Targets,
) -> IndexMap<usize, Vec<String>> {
    let mut out = IndexMap::new();
    let carried = thm.carried_requires();
    for step in thm.steps.iter().chain(&carried) {
        if let Some(Ok(written)) = rows(&step.just, &thm.path) {
            if let Some(read) = rows_related(&written, known) {
                for (i, row) in written.iter().enumerate().skip(1) {
                    let pair = [read[i - 1].said.clone(), read[i].said.clone()];
                    out.insert(row.line, targets.written_in_other_orders(&pair));
                }
            }
        }
        for req in &step.requires {
            if let Some(read) = manipulation_read(thm, step, req, known, targets) {
                let pair = [read.from.said, read.fact.said];
                out.insert(req.line, targets.written_in_other_orders(&pair));
            }
        }
    }
    out
}

/// Where the relation `said` of the line `r` a step cites stands: the
/// line's sentence or part, or a define's equation.
pub(super) fn order_line(
    thm: &Theorem,
    step: &Step,
    r: &str,
    said: &Node,
    known: &Known,
    library: &Library,
) -> Option<OrderFact> {
    if thm.defines.iter().any(|d| d.label == r) {
        return Some(OrderFact::Define(r.to_string()));
    }
    let r = r.to_string();
    super::super::citations::fact_at(
        step,
        slice::from_ref(&r),
        None,
        said,
        known,
        library,
    )
    .map(OrderFact::Line)
}

/// Which way the strict order a disequality is weakened from runs, read
/// from its left side; None of an order that is not strict.
pub(super) fn weakened_of(rel: Rel) -> Option<Weakened> {
    match rel {
        Rel::Lt => Some(Weakened::Below),
        Rel::Gt => Some(Weakened::Above),
        _ => None,
    }
}

/// How each `antisymmetry` step's two lines make its equation
/// (`CheckedTheorem::antisymmetric`), by the line of its justification: the
/// line that says the claim's left side is at most its right, and the line
/// that says the converse, as `check_antisymmetry` pairs them, a requires
/// line naming it by its own line. One citing a define is left out.
pub fn antisymmetries(
    thm: &Theorem,
    known: &Known,
    library: &Library,
) -> IndexMap<usize, Antisymmetric> {
    steps_by(thm, Method::Antisymmetry)
        .iter()
        .filter_map(|step| {
            let links = cited_links(thm, step, known, "antisymmetry").ok()?;
            let ([one, other], [r1, r2]) =
                (links.as_slice(), step.just.refs.as_slice())
            else {
                return None;
            };
            let claim = Related::of(&known.whole_as_written(&step.claim)?)?;
            // Each read from below: `b ≥ a` is `a ≤ b`.
            let low = |l: &Related| match l.rel {
                Rel::Ge => l.right.clone(),
                _ => l.left.clone(),
            };
            let (below, above) = match known.alike(&low(one), &claim.left) {
                true => ((one, r1), (other, r2)),
                false => ((other, r2), (one, r1)),
            };
            let at = |(link, r): (&Related, &String)| -> Option<FirstAt> {
                if thm.defines.iter().any(|d| d.label == *r) {
                    return None;
                }
                super::super::citations::fact_at(
                    step,
                    slice::from_ref(r),
                    None,
                    &link.said,
                    known,
                    library,
                )
            };
            Some((
                step.just.line,
                Antisymmetric {
                    below: at(below)?,
                    above: at(above)?,
                },
            ))
        })
        .collect()
}

/// The chain a `transitivity` step's lines make, each line's right side the
/// next one's left side, written the same way. A line may be read from
/// either side, an order as its converse (`b > a` is `a < b`), and the chain
/// goes one way as its lines are read. The link from the first left side to
/// the last right side, or the defect.
pub(super) fn chain_of(
    thm: &Theorem,
    step: &Step,
    links: &[Related],
    known: &Known,
) -> Checked<Related> {
    let number = &step.number;
    let defect = |message: String| Problem::new(&thm.path, step.just.line, message);
    let chain = faced(thm, step, links, known)?;
    let Some(rel) = chain_rel(&chain) else {
        return Err(defect(format!(
            "step {number} chains orders going up and going down, which say nothing of its ends"
        )));
    };
    // The skeleton refuses a `transitivity` with no `from`, and a reader
    // that asks for the chain after it gets the same defect.
    let (Some(first), Some(last)) = (chain.first(), chain.last()) else {
        return Err(defect(format!("step {number} chains no lines")));
    };
    Ok(Related {
        left: first.left.clone(),
        right: last.right.clone(),
        rel,
        said: last.said.clone(),
        written: true,
        turned: false,
    })
}

/// The links of a `transitivity` step's chain, each read the way the chain
/// goes (`chain_of`): its right side the next one's left side.
pub(super) fn faced(
    thm: &Theorem,
    step: &Step,
    links: &[Related],
    known: &Known,
) -> Checked<Vec<Related>> {
    let number = &step.number;
    let defect = |message: String| Problem::new(&thm.path, step.just.line, message);
    let mut chain: Vec<Related> = Vec::new();
    for (i, link) in links.iter().enumerate() {
        let link = match chain.last() {
            None => {
                // The first line faces the way the next line takes it.
                let next = links.get(i + 1);
                let turn = next.is_some_and(|n| {
                    !starts(&link.right, n, known) && starts(&link.left, n, known)
                });
                if turn {
                    link.turned()
                } else {
                    link.clone()
                }
            }
            // A side written as the last line ends is the one it meets, before
            // a side that is one with it only read: c/1 meets the c/1 of c =
            // c/1, not the c it reads as.
            Some(before) if before.right.spelt_alike(&link.left) => link.clone(),
            Some(before) if before.right.spelt_alike(&link.right) => link.turned(),
            Some(before) if known.alike(&before.right, &link.left) => link.clone(),
            Some(before) if known.alike(&before.right, &link.right) => link.turned(),
            Some(before) => {
                return Err(defect(format!(
                    "the lines step {number} chains do not meet: {} ends at {}, and {} starts from {}; a middle term is written the same way in both",
                    step.just.refs[i - 1],
                    known.print(&before.right),
                    step.just.refs[i],
                    known.print(&link.left)
                )));
            }
        };
        chain.push(link);
    }
    Ok(chain)
}

/// Each claim the theorem proves by `method`, as a step: a step whose
/// justification names it, and a requires line whose reason does, read as
/// the step it would be (`requires_as_step`), its justification on the
/// requires line. A reason the reader could not cut is `check_citations`'s
/// to report, and one matching no production `check_justification_form`'s;
/// neither has a reading, so neither is taken.
fn steps_by(thm: &Theorem, method: Method) -> Vec<Step> {
    let mut out = Vec::new();
    for step in &thm.steps {
        if step.just.head.is(method) {
            out.push(step.clone());
        }
        for req in step.requires.iter().filter(|r| r.is(method)) {
            if let Ok(at) = requires_as_step(step, req) {
                out.push(at);
            }
        }
    }
    out.retain(|s| s.just.unproduced.is_none());
    out
}

/// A `transitivity` step (`METHODS.md`, transitivity): the lines it cites
/// make a chain in the order cited, and the claim is the chain's first term
/// related to its last by the chain's relation, written either way round.
/// Where a link is an order, every atom of the chain is real.
pub fn check_transitivity(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    targets: &Targets,
) {
    // A justification matching no production has no chain, and
    // `check_justification_form` says so.
    for step in thm
        .steps
        .iter()
        .filter(|s| s.just.head.is(Method::Transitivity) && s.just.unproduced.is_none())
    {
        let checked = cited_links(thm, step, known, "transitivity")
            .and_then(|links| chain_of(thm, step, &links, known).map(|c| (links, c)));
        let (links, chained) = match checked {
            Ok(both) => both,
            Err(defect) => {
                report.problems.push(defect);
                continue;
            }
        };
        let Some(claim) = known.whole_as_written(&step.claim) else {
            continue; // `check_formulas` says it does not read
        };
        let reached = Related::of(&claim).is_some_and(|c| c.says(&chained, known));
        if !reached {
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} claims {}, and the chain it cites gives {} {} {}",
                    step.called(),
                    step.claim_text(),
                    known.print(&chained.left),
                    sign(chained.rel),
                    known.print(&chained.right)
                ),
            );
            continue;
        }
        if chained.rel != Rel::Eq {
            report_unreal(report, thm, step, &claim, &links, known, targets);
        }
    }
}

/// A calculation claims its chain's first term related to its last by the
/// chain's relation: `=` where every link is `=`, the way the chain goes
/// where a link is an order, strict where one is, and `≡ (mod n)` where a
/// link is a congruence (`SYNTAX.md`, calculation). A chain of `=` and `>`
/// claims `>`, not `≥`.
pub fn check_calculation_claims(report: &mut Report, thm: &Theorem, known: &Known) {
    for step in &thm.steps {
        let links = chain_links(&step.just, &thm.path);
        let Some(chained) = chain_claim(&links, known) else {
            continue;
        };
        let chained = match chained {
            ChainClaim::Ends(node) => node,
            ChainClaim::BothWays => {
                report.say(
                    &thm.path,
                    step.just.line,
                    format!(
                        "{} chains orders going up and going down, which say nothing of its ends",
                        step.called()
                    ),
                );
                continue;
            }
        };
        let Some(claim) = known.whole_as_written(&step.claim) else {
            continue; // `check_formulas` says it does not read
        };
        if !known.alike(&claim, &chained) {
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} claims {}, and its chain gives {}",
                    step.called(),
                    step.claim_text(),
                    known.print(&chained)
                ),
            );
        }
    }
}

/// Of each "if P then Q" the page writes, the sets P makes finite within Q
/// (`citing::finite::finite_under`).
pub fn finite_under(page: &PageReading) -> IndexMap<ByShape, FiniteSets> {
    finite::finite_under(page.entries().map(|(_, node)| node))
}

/// How each calculation's ends meet the step's claim, by the line of its
/// justification: `{a, b} = {k(m² − n²), 2kmn}` of a chain from {a, b} to
/// {2kmn, k(m² − n²)} is met with its listed members permuted.
pub fn calculation_meetings(thm: &Theorem, known: &Known) -> IndexMap<usize, Meeting> {
    let mut out = IndexMap::new();
    for step in &thm.steps {
        let links = chain_links(&step.just, &thm.path);
        let Some(ChainClaim::Ends(chained)) = chain_claim(&links, known) else {
            continue;
        };
        let Some(claim) = known.whole_as_written(&step.claim) else {
            continue;
        };
        if let Some(met) = known.alike_how(&claim, &chained) {
            out.insert(step.just.line, met);
        }
    }
    out
}

/// The terms of each calculation as its rows read them, by the line of its
/// justification (`CheckedTheorem::calculation_terms`); none for one whose
/// terms each read as they do alone, or do not read.
pub fn calculation_terms(thm: &Theorem, known: &Known) -> IndexMap<usize, Vec<Node>> {
    let mut out = IndexMap::new();
    for step in &thm.steps {
        let links = chain_links(&step.just, &thm.path);
        let read = |w: &Written| known.parse(w.sentences().first()?).ok();
        let terms: Option<Vec<Node>> = links
            .first()
            .map(|l| &l.from)
            .into_iter()
            .chain(links.iter().map(|l| &l.line.term))
            .map(read)
            .collect();
        let read = terms.and_then(|t| page::chain_terms(known.env.g, &known.sorts, &t));
        if let Some(read) = read {
            out.insert(step.just.line, read);
        }
    }
    out
}

/// Where the first row of each `substitute` step with rows stands in the
/// line it cites, and how its last row meets the claim, by the line of the
/// step's justification (`CheckedTheorem::substitute_ends`), as
/// `check_substitute_rows` reads the rows. A step whose first row no line
/// says or whose last row does not meet the claim is left out; that check
/// reports it.
pub fn substitute_row_ends(
    thm: &Theorem,
    known: &Known,
) -> IndexMap<usize, super::super::record::RowEnds> {
    let mut out = IndexMap::new();
    for step in &thm.steps {
        let just = &step.just;
        if !just.head.is(Method::Substitute) || just.equation.is_some() {
            continue;
        }
        let Some(Ok(rows)) = substitute_rows(just, &thm.path, known.rows_met()) else {
            continue;
        };
        let (Some(first), Some(last)) = (rows.first(), rows.last()) else {
            continue;
        };
        let read = |w: &Written| known.read_as_written(&w.formula().ok()?);
        let (Some(start), Some(ends), Some(claim)) = (
            read(&first.formula),
            read(&last.formula),
            known.whole_as_written(&step.claim),
        ) else {
            continue;
        };
        let scope = known.scope(step);
        let mut first_at = None;
        let mut first_met = None;
        if let Some(stated) = scope.get(&first.cite) {
            let unfolds = known.unfolds_step(step);
            let says = known.says(stated);
            if let Some(s) = says.iter().find(|s| {
                known
                    .alike_through(&s.written, &start, Some(&unfolds))
                    .is_some()
            }) {
                first_at = super::super::citations::placed(
                    &first.cite,
                    s,
                    &says,
                    known.sentence_count(stated),
                );
                first_met = known.alike_through(&s.written, &start, Some(&unfolds));
            }
        }
        if let Some(last) = known.alike_how(&ends, &claim) {
            out.insert(
                just.line,
                super::super::record::RowEnds {
                    first: first_at,
                    first_met,
                    last,
                },
            );
        }
    }
    out
}

/// A `substitute` step's rows start from what the line the first row cites
/// says, written out, and end on the claim (`GRAMMAR.md`, substitute rows),
/// or on the claim in its other form (`rules::OTHER_FORMS`);
/// what each row after the first changes is its reason's to prove, which
/// `check_link_reasons` asks. A `substitute` writing no equation and no rows
/// says nothing.
pub fn check_substitute_rows(report: &mut Report, thm: &Theorem, known: &Known) {
    for step in &thm.steps {
        let just = &step.just;
        if !just.head.is(Method::Substitute) || just.equation.is_some() {
            continue;
        }
        if just.source.is_none() && just.rows.is_empty() {
            report.say(
                &thm.path,
                just.line,
                format!(
                    "{} substitutes nothing: it writes its equation, `substitute e (line L)`, or its rows below it",
                    step.called()
                ),
            );
            continue;
        }
        let rows = match substitute_rows(just, &thm.path, known.rows_met()) {
            None => continue,
            Some(Err(p)) => {
                report.say(&p.path, p.line, p.message);
                continue;
            }
            Some(Ok(rows)) => rows,
        };
        let read = |w: &Written| known.read_as_written(&w.formula().ok()?);
        let (Some(first), Some(last)) = (rows.first(), rows.last()) else {
            continue;
        };
        if let Some(written) = read(&first.formula) {
            let said = known.lines_say(step, &[first.cite.as_str()]);
            let unfolds = known.unfolds_step(step);
            if !said
                .iter()
                .any(|s| known.alike_through(s, &written, Some(&unfolds)).is_some())
            {
                report.say(
                    &thm.path,
                    first.line,
                    format!(
                        "the first row of {} writes {}, which {} does not say",
                        step.called(),
                        first.formula,
                        first.cite
                    ),
                );
            }
        }
        let (Some(ends), Some(claim)) =
            (read(&last.formula), known.whole_as_written(&step.claim))
        else {
            continue; // `check_formulas` says it does not read
        };
        // The last row may write the claim in its other form, which is
        // the claim in its standard form (`rules::OTHER_FORMS`).
        if !known.alike(&ends, &claim) {
            report.say(
                &thm.path,
                last.line,
                format!(
                    "the last row of {} writes {}, and the step claims {}",
                    step.called(),
                    last.formula,
                    step.claim_text()
                ),
            );
        }
    }
}
