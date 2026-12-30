//! `ring algebra` (`METAMATH.md`, "What the methods build"): each side of
//! the claim is taken to the sum `methods::ring_algebra` reads it as, by the
//! lemmas of `ring-words.bridge`. A sum is `( A + ( B + 0 ) )`, its terms in
//! one order and each once. A term is a product of the ring bracketed to the
//! left, each run of elements of the group in it one element, whose word
//! `groups` takes apart. The moves the record names are then made in each
//! word, the leftmost first, as the checker made them.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::slice;

use indexmap::IndexMap;

use super::groups::{spelt, word_term, Equal, Factor, Factors, Within, Worded};
use super::*;
use crate::checker::record::{ElementMoved, EquationUsed, RingMade};
use crate::formula::symbol::Symbol;
use crate::formula::{Node, Whole};
use crate::metamath::reading::structure_of;
use crate::methods::field::{self, Poly};
use crate::methods::group_algebra::written_out;

/// What stands before and after the group in the term of its ring,
/// `( ( Z/nZ ` 2 ) MndRing G )`.
const RING_OPENS: [&str; 3] = ["c2", "czn", "cfv"];
const RING_CLOSES: [&str; 2] = ["cmnring", "co"];

/// The ring 𝔽₂[G] a step works in.
struct InRing<'s> {
    g: Within<'s>,
    ring: Rpn,
    /// Each member met, with its proof that it is one: a sum's rests on
    /// those of its parts, which many sums share.
    held: RefCell<IndexMap<Rpn, Proof>>,
}

impl InRing<'_> {
    fn part(&self, label: &str) -> Rpn {
        t!(&self.ring, label, "cfv")
    }

    fn plus(&self, a: &Rpn, b: &Rpn) -> Rpn {
        t!(a, b, self.part("cplusg"), "co")
    }

    fn times(&self, a: &Rpn, b: &Rpn) -> Rpn {
        t!(a, b, self.part("cmulr"), "co")
    }

    /// The map that takes an element of the group to it in the ring.
    fn units(&self) -> Rpn {
        t!("c2", "czn", "cfv", self.g.part("cbs"), "cuvc", "co")
    }

    fn element(&self, x: &Rpn) -> Rpn {
        t!(x, self.units(), "cfv")
    }

    fn zero(&self) -> Rpn {
        self.part("c0g")
    }
}

/// One factor of a product.
#[derive(Clone)]
enum Piece {
    /// A product of elements of the group, not the identity.
    Word(Factors),
    /// An element of the ring the reading does not take apart.
    Atom(Rpn),
}

/// A product of the ring, no two words side by side; with no piece, the one.
type Product = Vec<Piece>;

fn piece_term(piece: &Piece, r: &InRing) -> Rpn {
    match piece {
        Piece::Word(word) => r.element(&word_term(word, &r.g)),
        Piece::Atom(x) => x.clone(),
    }
}

fn product_term(product: &[Piece], r: &InRing) -> Rpn {
    product
        .iter()
        .map(|p| piece_term(p, r))
        .reduce(|a, b| r.times(&a, &b))
        .unwrap_or_else(|| r.element(&word_term(&[], &r.g)))
}

fn sum_term(terms: &[Product], r: &InRing) -> Rpn {
    terms
        .iter()
        .rev()
        .fold(r.zero(), |sum, p| r.plus(&product_term(p, r), &sum))
}

/// A term taken to a product.
struct Multiplied {
    product: Product,
    /// ( scope -> term = product )
    proof: Proof,
}

/// A term taken to a sum.
struct Summed {
    terms: Vec<Product>,
    /// ( scope -> term = sum )
    proof: Proof,
}

/// What a move leaves of the element it passes, h.
enum Leaves {
    Itself,
    ItsInverse,
    /// Another word k.
    Word(Factors),
}

/// A cited line that moves one element past another.
struct Moving {
    /// The element that moves, to the first power or, where it leaves
    /// another word, its inverse's.
    mover: Factor,
    past: Factor,
    leaves: Leaves,
    /// ( scope -> ( mover past ) = ( k mover ) )
    proof: Proof,
}

/// A factor's exponent where it is a numeral.
fn numeral(exponent: &Poly) -> Option<i64> {
    exponent.constant_value()?.to_integer().to_i64()
}

fn integer(k: i64) -> Poly {
    field::constant(field::q(k))
}

impl Elaborator<'_> {
    /// The claim of a `ring algebra` step, proved as the checker recorded it
    /// is made.
    pub(super) fn ring_combined(
        &mut self,
        made: &RingMade,
        out: &WrittenOut,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let g = take!(self.within_group(made.group.as_str(), scope, facts)?);
        let r = InRing {
            ring: t!("c2", "czn", "cfv", &g.group, "cmnring", "co"),
            g,
            held: RefCell::default(),
        };
        let mut moves = Vec::new();
        for moved in &made.moves {
            moves.push(take!(self.moving(moved, &r, out)?));
        }
        let Sides { left, right } = self.equation_sides(&out.term);
        let of_left = take!(self.moved_sum(&left, &moves, &r)?);
        let of_right = take!(self.moved_sum(&right, &moves, &r)?);
        let end = sum_term(&of_right.terms, &r);
        let opens = match &made.used {
            Some(used) => {
                take!(self.equation_once(used, &of_left, &end, &moves, &r, out)?)
            }
            None => self.b.ap(
                "eqidd",
                &binds! {"ph" => scope, "A" => sum_term(&of_left.terms, &r)},
                &[],
            ),
        };
        if made.used.is_none() && sum_term(&of_left.terms, &r) != end {
            return Ok(Route::no("two sides the checker read as one sum"));
        }
        let start = sum_term(&of_left.terms, &r);
        let across = self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => &left, "B" => &start, "C" => &end},
            &[&of_left.proof, &opens],
        );
        Ok(Built(self.b.ap(
            "eqtr4d",
            &binds! {"ph" => scope, "A" => &left, "B" => &end, "C" => &right},
            &[&across, &of_right.proof],
        )))
    }

    /// ( scope -> `term` e. `set` ), for a set that is a group in scope or
    /// the ring of one (`METHODS.md`, membership): by the group's closure
    /// laws, and the ring's. None where the set is neither.
    pub(super) fn element_member(
        &mut self,
        term: &Term,
        set: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Route<Proof>>> {
        let Some(structure) = structure_of(set) else {
            return Ok(None);
        };
        let tokens = structure.tokens();
        let of_ring = tokens
            .strip_prefix(RING_OPENS.map(Symbol::of).as_slice())
            .and_then(|rest| rest.strip_suffix(RING_CLOSES.map(Symbol::of).as_slice()));
        let group = of_ring.map_or_else(|| structure.clone(), Rpn::from);
        let g = match self.within_structure(group, scope, facts)? {
            Built(g) => g,
            // Nothing says it is a group.
            Declined(_) => return Ok(None),
        };
        if of_ring.is_none() {
            return self.element_held(&self.rpn(term), &g).map(Some);
        }
        let r = InRing {
            ring: structure,
            g,
            held: RefCell::default(),
        };
        self.ring_element_held(term, &r).map(Some)
    }

    /// ( scope -> term e. ( Base ` ring ) ), by what the term is built from.
    fn ring_element_held(&mut self, term: &Term, r: &InRing) -> Checked<Route<Proof>> {
        let whole = self.rpn(term);
        let kids: Vec<Rpn> = term.children().iter().map(|k| self.rpn(k)).collect();
        let scope = r.g.scope;
        match (term.label(), kids.as_slice()) {
            _ if whole == r.zero() => self.ring_sum_held(&[], r),
            _ if whole == r.part("cur") => {
                let one = r.element(&r.g.part("c0g"));
                let is_element = self.b.ap(
                    "rwone",
                    &binds! {"ph" => scope, "G" => &r.g.group},
                    &[&r.g.is_group],
                );
                let held = take!(self.ring_product_held(&[], r)?);
                Ok(Built(self.b.ap(
                    "eqeltrd",
                    &binds! {"ph" => scope, "A" => &whole, "B" => &one, "C" => r.part("cbs")},
                    &[&is_element, &held],
                )))
            }
            (Some("co"), [a, b, op])
                if *op == r.part("cplusg") || *op == r.part("cmulr") =>
            {
                let first = take!(self.ring_element_held(&term.children()[0], r)?);
                let second = take!(self.ring_element_held(&term.children()[1], r)?);
                let closed = match *op == r.part("cplusg") {
                    true => "rwadd",
                    false => "rwmul",
                };
                Ok(Built(self.b.ap(
                    closed,
                    &binds! {"ph" => scope, "G" => &r.g.group, "U" => a, "V" => b},
                    &[&r.g.is_group, &first, &second],
                )))
            }
            (Some("cfv"), [x, units]) if *units == r.units() => {
                let held = take!(self.element_held(x, &r.g)?);
                Ok(Built(self.b.ap(
                    "rwel",
                    &binds! {"ph" => scope, "G" => &r.g.group, "A" => x},
                    &[&r.g.is_group, &held],
                )))
            }
            _ => {
                let said = self.to_term(&t!(&whole, r.part("cbs"), "wcel"));
                self.settle(&said, scope, &r.g.said, 3)
            }
        }
    }

    /// ( scope -> `from` = `to` ) by the cited equation the record uses
    /// once: its two sides multiplied and taken to sums, `from` with both
    /// added is `to`.
    fn equation_once(
        &mut self,
        used: &EquationUsed,
        from: &Summed,
        to: &Rpn,
        moves: &[Moving],
        r: &InRing,
        out: &WrittenOut,
    ) -> Checked<Route<Proof>> {
        let scope = r.g.scope;
        let mut equal = take!(self.equation_cited(used, &r.g, out)?);
        // An equation of the group is one of its ring.
        let lifted = !matches!(used.left.sort().full(), Some(Whole::RingElement(_)))
            && !matches!(used.right.sort().full(), Some(Whole::RingElement(_)));
        if lifted {
            let units = r.units();
            equal = Equal {
                proof: self.b.ap(
                    "fveq2d",
                    &binds! {"ph" => scope, "A" => &equal.from, "B" => &equal.to, "F" => &units},
                    &[&equal.proof],
                ),
                from: r.element(&equal.from),
                to: r.element(&equal.to),
            };
        }
        let u = take!(self.moved_sum(&equal.from, moves, r)?);
        let v = take!(self.moved_sum(&equal.to, moves, r)?);
        let (mut a, mut b) = (sum_term(&u.terms, r), sum_term(&v.terms, r));
        let first = self.b.ap(
            "eqtr3d",
            &binds! {"ph" => scope, "A" => &equal.from, "B" => &a, "C" => &equal.to},
            &[&u.proof, &equal.proof],
        );
        let mut proof = self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => &a, "B" => &equal.to, "C" => &b},
            &[&first, &v.proof],
        );
        let op = r.part("cmulr");
        let mut multiplier = |by: &Node| -> Checked<Rpn> {
            let term = self.term(by)?;
            Ok(match lifted {
                true => r.element(&term),
                false => term,
            })
        };
        let before = used.before.as_ref().map(&mut multiplier).transpose()?;
        let after = used.after.as_ref().map(&mut multiplier).transpose()?;
        if let Some(by) = before {
            proof = self.b.ap(
                "oveq2d",
                &binds! {"ph" => scope, "A" => &a, "B" => &b, "C" => &by, "F" => &op},
                &[&proof],
            );
            (a, b) = (r.times(&by, &a), r.times(&by, &b));
        }
        if let Some(by) = after {
            proof = self.b.ap(
                "oveq1d",
                &binds! {"ph" => scope, "A" => &a, "B" => &b, "C" => &by, "F" => &op},
                &[&proof],
            );
            (a, b) = (r.times(&a, &by), r.times(&b, &by));
        }
        let u = take!(self.moved_sum(&a, moves, r)?);
        let v = take!(self.moved_sum(&b, moves, r)?);
        let (su, sv) = (sum_term(&u.terms, r), sum_term(&v.terms, r));
        let first = self.b.ap(
            "eqtr3d",
            &binds! {"ph" => scope, "A" => &a, "B" => &su, "C" => &b},
            &[&u.proof, &proof],
        );
        let one = self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => &su, "B" => &b, "C" => &sv},
            &[&first, &v.proof],
        );
        // from = from + ( u + v ) = to
        let both = take!(self.sums_added(&u.terms, &v.terms, r)?);
        let all = take!(self.sums_added(&from.terms, &both.terms, r)?);
        if sum_term(&all.terms, r) != *to {
            return Ok(Route::no("an equation the checker found to make the claim"));
        }
        let x = sum_term(&from.terms, r);
        let d = sum_term(&both.terms, r);
        let put = self.b.ap(
            "oveq2d",
            &binds! {"ph" => scope, "A" => r.plus(&su, &sv), "B" => &d, "C" => &x, "F" => r.part("cplusg")},
            &[&both.proof],
        );
        let added = self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => r.plus(&x, &r.plus(&su, &sv)), "B" => r.plus(&x, &d), "C" => to},
            &[&put, &all.proof],
        );
        let x_held = take!(self.ring_sum_held(&from.terms, r)?);
        let u_held = take!(self.ring_sum_held(&u.terms, r)?);
        Ok(Built(self.b.ap(
            "rwonce",
            &binds! {"ph" => scope, "G" => &r.g.group, "X" => &x, "U" => &su, "V" => &sv, "Y" => to},
            &[&r.g.is_group, &x_held, &u_held, &one, &added],
        )))
    }

    // --- sums -----------------------------------------------------------

    /// `term` taken to its sum, with every element moved that a move moves.
    fn moved_sum(
        &mut self,
        term: &Rpn,
        moves: &[Moving],
        r: &InRing,
    ) -> Checked<Route<Summed>> {
        let of = take!(self.ring_summed(&self.to_term(term), r)?);
        if moves.is_empty() {
            return Ok(Built(of));
        }
        let middle = sum_term(&of.terms, r);
        let moved = take!(self.sum_moved(&of.terms, moves, r)?);
        Ok(Built(self.sum_after(term, &middle, of.proof, moved, r)))
    }

    /// `whole` = `middle` by `first`, and `middle` the sum `then` gives it.
    fn sum_after(
        &self,
        whole: &Rpn,
        middle: &Rpn,
        first: Proof,
        then: Summed,
        r: &InRing,
    ) -> Summed {
        let end = sum_term(&then.terms, r);
        Summed {
            proof: self.b.ap(
                "eqtrd",
                &binds! {"ph" => r.g.scope, "A" => whole, "B" => middle, "C" => &end},
                &[&first, &then.proof],
            ),
            terms: then.terms,
        }
    }

    /// ( scope -> `term` = `term` )
    fn ring_itself(&self, term: &Rpn, r: &InRing) -> Proof {
        self.b
            .ap("eqidd", &binds! {"ph" => r.g.scope, "A" => term}, &[])
    }

    /// `term` taken to its sum, read as `ring_algebra::SumReader` reads it.
    fn ring_summed(&mut self, term: &Term, r: &InRing) -> Checked<Route<Summed>> {
        let whole = self.rpn(term);
        let kids: Vec<Rpn> = term.children().iter().map(|k| self.rpn(k)).collect();
        let scope = r.g.scope;
        match (term.label(), kids.as_slice()) {
            _ if whole == r.zero() => Ok(Built(Summed {
                terms: Vec::new(),
                proof: self.ring_itself(&whole, r),
            })),
            _ if whole == r.part("cur") => {
                let proof = self.b.ap(
                    "rwone",
                    &binds! {"ph" => scope, "G" => &r.g.group},
                    &[&r.g.is_group],
                );
                let product = Product::new();
                self.one_term(&whole, Multiplied { product, proof }, r)
            }
            (Some("co"), [a, b, op])
                if *op == r.part("cplusg") || *op == r.part("cmulr") =>
            {
                let first = take!(self.ring_summed(&term.children()[0], r)?);
                let second = take!(self.ring_summed(&term.children()[1], r)?);
                let (sa, sb) = (sum_term(&first.terms, r), sum_term(&second.terms, r));
                let sides = self.b.ap(
                    "oveq12d",
                    &binds! {"ph" => scope, "A" => a, "B" => &sa, "C" => b, "D" => &sb, "F" => op},
                    &[&first.proof, &second.proof],
                );
                let (middle, joined) = match *op == r.part("cplusg") {
                    true => (
                        r.plus(&sa, &sb),
                        self.sums_added(&first.terms, &second.terms, r)?,
                    ),
                    false => (
                        r.times(&sa, &sb),
                        self.sums_multiplied(&first.terms, &second.terms, r)?,
                    ),
                };
                Ok(Built(self.sum_after(
                    &whole,
                    &middle,
                    sides,
                    take!(joined),
                    r,
                )))
            }
            (Some("cfv"), [x, units]) if *units == r.units() => {
                let Worded { word, proof } =
                    take!(self.worded(&term.children()[0], &r.g)?);
                let proof = self.b.ap(
                    "fveq2d",
                    &binds! {"ph" => scope, "A" => x, "B" => word_term(&word, &r.g), "F" => units},
                    &[&proof],
                );
                let product = product_of(word);
                self.one_term(&whole, Multiplied { product, proof }, r)
            }
            _ => {
                let proof = self.ring_itself(&whole, r);
                let product = vec![Piece::Atom(whole.clone())];
                self.one_term(&whole, Multiplied { product, proof }, r)
            }
        }
    }

    /// `whole`, the product `of`, as a sum of one term.
    fn one_term(
        &mut self,
        whole: &Rpn,
        of: Multiplied,
        r: &InRing,
    ) -> Checked<Route<Summed>> {
        let term = product_term(&of.product, r);
        let held = take!(self.ring_product_held(&of.product, r)?);
        let proof = self.b.ap(
            "rwsum",
            &binds! {"ph" => r.g.scope, "G" => &r.g.group, "X" => &term},
            &[&r.g.is_group, &held],
        );
        let terms = vec![of.product];
        let sum = Summed { terms, proof };
        Ok(Built(self.sum_after(whole, &term, of.proof, sum, r)))
    }

    /// ( scope -> product e. ( Base ` ring ) )
    fn ring_product_held(
        &mut self,
        product: &[Piece],
        r: &InRing,
    ) -> Checked<Route<Proof>> {
        let term = product_term(product, r);
        if let Some(proof) = r.held.borrow().get(&term) {
            return Ok(Built(proof.clone()));
        }
        let scope = r.g.scope;
        let of_word = |me: &mut Self, word: &[Factor]| -> Checked<Route<Proof>> {
            let held = take!(me.word_held(word, &r.g)?);
            Ok(Built(me.b.ap(
                "rwel",
                &binds! {"ph" => scope, "G" => &r.g.group, "A" => word_term(word, &r.g)},
                &[&r.g.is_group, &held],
            )))
        };
        let proof = match product {
            [] => take!(of_word(self, &[])?),
            [Piece::Word(word)] => take!(of_word(self, word)?),
            [Piece::Atom(x)] => {
                let said = self.to_term(&t!(x, r.part("cbs"), "wcel"));
                take!(self.settle(&said, scope, &r.g.said, 3)?)
            }
            [front @ .., last] => {
                let last = slice::from_ref(last);
                let first = take!(self.ring_product_held(front, r)?);
                let second = take!(self.ring_product_held(last, r)?);
                self.b.ap(
                    "rwmul",
                    &binds! {"ph" => scope, "G" => &r.g.group, "U" => product_term(front, r), "V" => product_term(last, r)},
                    &[&r.g.is_group, &first, &second],
                )
            }
        };
        r.held.borrow_mut().insert(term, proof.clone());
        Ok(Built(proof))
    }

    /// ( scope -> sum e. ( Base ` ring ) )
    fn ring_sum_held(
        &mut self,
        terms: &[Product],
        r: &InRing,
    ) -> Checked<Route<Proof>> {
        let term = sum_term(terms, r);
        if let Some(proof) = r.held.borrow().get(&term) {
            return Ok(Built(proof.clone()));
        }
        let scope = r.g.scope;
        let proof = match terms {
            [] => self.b.ap(
                "rwzero",
                &binds! {"ph" => scope, "G" => &r.g.group},
                &[&r.g.is_group],
            ),
            [first, rest @ ..] => {
                let a = take!(self.ring_product_held(first, r)?);
                let s = take!(self.ring_sum_held(rest, r)?);
                self.b.ap(
                    "rwadd",
                    &binds! {"ph" => scope, "G" => &r.g.group, "U" => product_term(first, r), "V" => sum_term(rest, r)},
                    &[&r.g.is_group, &a, &s],
                )
            }
        };
        r.held.borrow_mut().insert(term, proof.clone());
        Ok(Built(proof))
    }

    /// The sum of two sums: their terms in one order, and one both have
    /// gone.
    fn sums_added(
        &mut self,
        a: &[Product],
        b: &[Product],
        r: &InRing,
    ) -> Checked<Route<Summed>> {
        let (scope, group) = (r.g.scope, &r.g.group);
        let (sa, sb) = (sum_term(a, r), sum_term(b, r));
        let ([x, rest_a @ ..], [y, rest_b @ ..]) = (a, b) else {
            // One of them is 0.
            if a.is_empty() {
                let held = take!(self.ring_sum_held(b, r)?);
                let proof = self.b.ap(
                    "rwsum0",
                    &binds! {"ph" => scope, "G" => group, "X" => &sb},
                    &[&r.g.is_group, &held],
                );
                let terms = b.to_vec();
                return Ok(Built(Summed { terms, proof }));
            }
            let held = take!(self.ring_sum_held(a, r)?);
            let ends = self.b.ap(
                "rwsum",
                &binds! {"ph" => scope, "G" => group, "X" => &sa},
                &[&r.g.is_group, &held],
            );
            let proof = self.b.ap(
                "eqcomd",
                &binds! {"ph" => scope, "A" => &sa, "B" => r.plus(&sa, &sb)},
                &[&ends],
            );
            let terms = a.to_vec();
            return Ok(Built(Summed { terms, proof }));
        };
        let (tx, ty) = (product_term(x, r), product_term(y, r));
        let s_and_u = |me: &mut Self, s: &[Product], u: &[Product]| {
            let s_held = take!(me.ring_sum_held(s, r)?);
            Ok(Built([s_held, take!(me.ring_sum_held(u, r)?)]))
        };
        let mut binds = binds! {"ph" => scope, "G" => group};
        let (first, then, lemma, [s, u]) = match tx.cmp(&ty) {
            Ordering::Less => (Some((x, "A")), (rest_a, b), "rwless", [rest_a, b]),
            Ordering::Greater => (Some((y, "C")), (a, rest_b), "rwmore", [a, rest_b]),
            Ordering::Equal => (None, (rest_a, rest_b), "rwsame", [rest_a, rest_b]),
        };
        let rest = take!(self.sums_added(then.0, then.1, r)?);
        binds.extend(binds! {
            "S" => sum_term(s, r), "U" => sum_term(u, r), "V" => sum_term(&rest.terms, r)
        });
        let [s_held, u_held]: [Proof; 2] = take!(s_and_u(self, s, u)?);
        let proof = match first {
            Some((term, letter)) => {
                binds.extend(binds! {letter => product_term(term, r)});
                let held = take!(self.ring_product_held(term, r)?);
                let of = match letter {
                    "A" => [&r.g.is_group, &held, &s_held, &u_held, &rest.proof],
                    _ => [&r.g.is_group, &s_held, &held, &u_held, &rest.proof],
                };
                self.b.ap(lemma, &binds, &of)
            }
            None => {
                binds.extend(binds! {"A" => &tx});
                let held = take!(self.ring_product_held(x, r)?);
                let of = [&r.g.is_group, &held, &s_held, &u_held, &rest.proof];
                self.b.ap(lemma, &binds, &of)
            }
        };
        let first = first.map(|(term, _)| term.clone());
        let terms = first.into_iter().chain(rest.terms).collect();
        Ok(Built(Summed { terms, proof }))
    }

    /// The product of two sums: each term of the first times the second.
    fn sums_multiplied(
        &mut self,
        a: &[Product],
        b: &[Product],
        r: &InRing,
    ) -> Checked<Route<Summed>> {
        let (scope, group) = (r.g.scope, &r.g.group);
        let sb = sum_term(b, r);
        let u_held = take!(self.ring_sum_held(b, r)?);
        let Some((x, rest)) = a.split_first() else {
            let proof = self.b.ap(
                "rwnone1",
                &binds! {"ph" => scope, "G" => group, "X" => &sb},
                &[&r.g.is_group, &u_held],
            );
            let terms = Vec::new();
            return Ok(Built(Summed { terms, proof }));
        };
        let one = take!(self.term_times_sum(x, b, r)?);
        let others = take!(self.sums_multiplied(rest, b, r)?);
        let all = take!(self.sums_added(&one.terms, &others.terms, r)?);
        let x_held = take!(self.ring_product_held(x, r)?);
        let rest_held = take!(self.ring_sum_held(rest, r)?);
        let proof = self.b.ap(
            "rwleft",
            &binds! {
                "ph" => scope, "G" => group, "A" => product_term(x, r), "S" => sum_term(rest, r),
                "U" => &sb, "B" => sum_term(&one.terms, r), "V" => sum_term(&others.terms, r),
                "W" => sum_term(&all.terms, r)
            },
            &[
                &r.g.is_group,
                &x_held,
                &rest_held,
                &u_held,
                &one.proof,
                &others.proof,
                &all.proof,
            ],
        );
        let terms = all.terms;
        Ok(Built(Summed { terms, proof }))
    }

    /// One term times a sum.
    fn term_times_sum(
        &mut self,
        x: &[Piece],
        b: &[Product],
        r: &InRing,
    ) -> Checked<Route<Summed>> {
        let (scope, group) = (r.g.scope, &r.g.group);
        let tx = product_term(x, r);
        let x_held = take!(self.ring_product_held(x, r)?);
        let Some((y, rest)) = b.split_first() else {
            let proof = self.b.ap(
                "rwnone2",
                &binds! {"ph" => scope, "G" => group, "X" => &tx},
                &[&r.g.is_group, &x_held],
            );
            let terms = Vec::new();
            return Ok(Built(Summed { terms, proof }));
        };
        let one = take!(self.products_joined(x, y, r)?);
        let others = take!(self.term_times_sum(x, rest, r)?);
        let single = slice::from_ref(&one.product);
        let all = take!(self.sums_added(single, &others.terms, r)?);
        let y_held = take!(self.ring_product_held(y, r)?);
        let rest_held = take!(self.ring_sum_held(rest, r)?);
        let proof = self.b.ap(
            "rwright",
            &binds! {
                "ph" => scope, "G" => group, "A" => product_term(y, r), "S" => sum_term(rest, r),
                "U" => &tx, "B" => product_term(&one.product, r),
                "V" => sum_term(&others.terms, r), "W" => sum_term(&all.terms, r)
            },
            &[
                &r.g.is_group,
                &y_held,
                &rest_held,
                &x_held,
                &one.proof,
                &others.proof,
                &all.proof,
            ],
        );
        let terms = all.terms;
        Ok(Built(Summed { terms, proof }))
    }

    // --- products -------------------------------------------------------

    /// `whole` = `middle` by `first`, and `middle` the product `then` gives
    /// it.
    fn product_after(
        &self,
        whole: &Rpn,
        middle: &Rpn,
        first: Proof,
        then: Multiplied,
        r: &InRing,
    ) -> Multiplied {
        let end = product_term(&then.product, r);
        Multiplied {
            proof: self.b.ap(
                "eqtrd",
                &binds! {"ph" => r.g.scope, "A" => whole, "B" => middle, "C" => &end},
                &[&first, &then.proof],
            ),
            product: then.product,
        }
    }

    /// The product of two products, taken to one: the second put after the
    /// first a piece at a time.
    fn products_joined(
        &mut self,
        a: &[Piece],
        b: &[Piece],
        r: &InRing,
    ) -> Checked<Route<Multiplied>> {
        let (scope, group) = (r.g.scope, &r.g.group);
        let Some((last, front)) = b.split_last().filter(|_| !a.is_empty()) else {
            // One of them is the one.
            let (rest, lemma) = match b.is_empty() {
                true => (a, "rwid2"),
                false => (b, "rwid1"),
            };
            let held = take!(self.ring_product_held(rest, r)?);
            return Ok(Built(Multiplied {
                proof: self.b.ap(
                    lemma,
                    &binds! {"ph" => scope, "G" => group, "X" => product_term(rest, r)},
                    &[&r.g.is_group, &held],
                ),
                product: rest.to_vec(),
            }));
        };
        if front.is_empty() {
            return self.piece_put(a, last, r);
        }
        let last = slice::from_ref(last);
        let before = take!(self.products_joined(a, front, r)?);
        let tv = product_term(&before.product, r);
        let (ta, tf, tl) = (
            product_term(a, r),
            product_term(front, r),
            product_term(last, r),
        );
        let a_held = take!(self.ring_product_held(a, r)?);
        let front_held = take!(self.ring_product_held(front, r)?);
        let last_held = take!(self.ring_product_held(last, r)?);
        let moved = self.b.ap(
            "rwput",
            &binds! {"ph" => scope, "G" => group, "X" => &ta, "Y" => &tf, "Z" => &tl, "V" => &tv},
            &[
                &r.g.is_group,
                &a_held,
                &front_held,
                &last_held,
                &before.proof,
            ],
        );
        let ended = take!(self.products_joined(&before.product, last, r)?);
        Ok(Built(self.product_after(
            &r.times(&ta, &product_term(b, r)),
            &r.times(&tv, &tl),
            moved,
            ended,
            r,
        )))
    }

    /// A product, not the one, with one piece put after it: a word joins the
    /// word it ends on.
    fn piece_put(
        &mut self,
        product: &[Piece],
        with: &Piece,
        r: &InRing,
    ) -> Checked<Route<Multiplied>> {
        let (scope, group) = (r.g.scope, &r.g.group);
        let Some((last, front)) = product.split_last() else {
            return Ok(Route::no("a piece put after no product"));
        };
        let (Piece::Word(w), Piece::Word(v)) = (last, with) else {
            let longer: Product = product.iter().chain([with]).cloned().collect();
            let term = product_term(&longer, r);
            return Ok(Built(Multiplied {
                proof: self.ring_itself(&term, r),
                product: longer,
            }));
        };
        let (tw, tv) = (word_term(w, &r.g), word_term(v, &r.g));
        let joined = take!(self.words_joined(w, v, &r.g)?);
        let w_held = take!(self.word_held(w, &r.g)?);
        let v_held = take!(self.word_held(v, &r.g)?);
        let one = self.b.ap(
            "rwprod",
            &binds! {"ph" => scope, "G" => group, "A" => &tw, "B" => &tv, "C" => word_term(&joined.word, &r.g)},
            &[&r.g.is_group, &w_held, &v_held, &joined.proof],
        );
        let end = product_of(joined.word);
        if front.is_empty() {
            return Ok(Built(Multiplied {
                product: end,
                proof: one,
            }));
        }
        let (tf, te) = (product_term(front, r), product_term(&end, r));
        let (last, with) = (slice::from_ref(last), slice::from_ref(with));
        let front_held = take!(self.ring_product_held(front, r)?);
        let last_held = take!(self.ring_product_held(last, r)?);
        let with_held = take!(self.ring_product_held(with, r)?);
        let (tl, ti) = (product_term(last, r), product_term(with, r));
        let put = self.b.ap(
            "rwjoin",
            &binds! {"ph" => scope, "G" => group, "X" => &tf, "Y" => &tl, "Z" => &ti, "V" => &te},
            &[&r.g.is_group, &front_held, &last_held, &with_held, &one],
        );
        let ended = take!(self.products_joined(front, &end, r)?);
        Ok(Built(self.product_after(
            &r.times(&product_term(product, r), &ti),
            &r.times(&tf, &te),
            put,
            ended,
            r,
        )))
    }

    // --- moves ----------------------------------------------------------

    /// A cited line of the record as a move, which its equation multiplied
    /// says of two words.
    fn moving(
        &mut self,
        moved: &ElementMoved,
        r: &InRing,
        out: &WrittenOut,
    ) -> Checked<Route<Moving>> {
        let equal = take!(self.equation_multiplied(&moved.used, &r.g, out)?);
        let from = take!(self.worded(&self.to_term(&equal.from), &r.g)?);
        let to = take!(self.worded(&self.to_term(&equal.to), &r.g)?);
        let ([mover, past], Some((_, becomes))) =
            (from.word.as_slice(), to.word.split_last())
        else {
            return Ok(Route::no("a line the checker found to move an element"));
        };
        let (wa, wb) = (word_term(&from.word, &r.g), word_term(&to.word, &r.g));
        let first = self.b.ap(
            "eqtr3d",
            &binds! {"ph" => r.g.scope, "A" => &equal.from, "B" => &wa, "C" => &equal.to},
            &[&from.proof, &equal.proof],
        );
        let proof = self.b.ap(
            "eqtrd",
            &binds! {"ph" => r.g.scope, "A" => &wa, "B" => &equal.to, "C" => &wb},
            &[&first, &to.proof],
        );
        let leaves = match becomes {
            [one] if one.element == past.element && one.exponent == past.exponent => {
                Leaves::Itself
            }
            [one]
                if one.element == past.element
                    && one.exponent == past.exponent.scaled(&field::q(-1)) =>
            {
                Leaves::ItsInverse
            }
            _ => Leaves::Word(becomes.to_vec()),
        };
        Ok(Built(Moving {
            mover: mover.clone(),
            past: past.clone(),
            leaves,
            proof,
        }))
    }

    /// Each term of a sum with its elements moved, and the sum of those.
    fn sum_moved(
        &mut self,
        terms: &[Product],
        moves: &[Moving],
        r: &InRing,
    ) -> Checked<Route<Summed>> {
        let Some((x, rest)) = terms.split_first() else {
            return Ok(Built(Summed {
                terms: Vec::new(),
                proof: self.ring_itself(&r.zero(), r),
            }));
        };
        let one = take!(self.product_moved(x, moves, r)?);
        let one = take!(self.one_term(&product_term(x, r), one, r)?);
        let others = take!(self.sum_moved(rest, moves, r)?);
        let (tx, ts) = (product_term(x, r), sum_term(rest, r));
        let (sx, ss) = (sum_term(&one.terms, r), sum_term(&others.terms, r));
        let sides = self.b.ap(
            "oveq12d",
            &binds! {"ph" => r.g.scope, "A" => &tx, "B" => &sx, "C" => &ts, "D" => &ss, "F" => r.part("cplusg")},
            &[&one.proof, &others.proof],
        );
        let all = take!(self.sums_added(&one.terms, &others.terms, r)?);
        Ok(Built(self.sum_after(
            &r.plus(&tx, &ts),
            &r.plus(&sx, &ss),
            sides,
            all,
            r,
        )))
    }

    fn product_moved(
        &mut self,
        product: &[Piece],
        moves: &[Moving],
        r: &InRing,
    ) -> Checked<Route<Multiplied>> {
        let whole = product_term(product, r);
        match product {
            [] | [Piece::Atom(_)] => Ok(Built(Multiplied {
                product: product.to_vec(),
                proof: self.ring_itself(&whole, r),
            })),
            [Piece::Word(word)] => {
                let moved = take!(self.word_moved(word, moves, &r.g)?);
                let (a, b) = (word_term(word, &r.g), word_term(&moved.word, &r.g));
                Ok(Built(Multiplied {
                    proof: self.b.ap(
                        "fveq2d",
                        &binds! {"ph" => r.g.scope, "A" => &a, "B" => &b, "F" => r.units()},
                        &[&moved.proof],
                    ),
                    product: product_of(moved.word),
                }))
            }
            [front @ .., last] => {
                let last = slice::from_ref(last);
                let first = take!(self.product_moved(front, moves, r)?);
                let second = take!(self.product_moved(last, moves, r)?);
                let (a, b) = (product_term(front, r), product_term(last, r));
                let (c, d) = (
                    product_term(&first.product, r),
                    product_term(&second.product, r),
                );
                let sides = self.b.ap(
                    "oveq12d",
                    &binds! {"ph" => r.g.scope, "A" => &a, "B" => &c, "C" => &b, "D" => &d, "F" => r.part("cmulr")},
                    &[&first.proof, &second.proof],
                );
                let joined =
                    take!(self.products_joined(&first.product, &second.product, r)?);
                Ok(Built(self.product_after(
                    &whole,
                    &r.times(&c, &d),
                    sides,
                    joined,
                    r,
                )))
            }
        }
    }

    /// A word with every element moved past those a move moves it past, the
    /// leftmost first, as `ring_algebra::Moves::word` does.
    fn word_moved(
        &mut self,
        word: &[Factor],
        moves: &[Moving],
        g: &Within,
    ) -> Checked<Route<Worded>> {
        let whole = word_term(word, g);
        let mut so_far = Worded {
            word: word.to_vec(),
            proof: self.word_itself(&whole, g),
        };
        loop {
            let mut next = None;
            'found: for at in 1..so_far.word.len() {
                for one in moves {
                    let [p, q] = [&so_far.word[at - 1], &so_far.word[at]];
                    if p.element != one.mover.element || q.element != one.past.element {
                        continue;
                    }
                    if let Built(moved) = self.pair_moved(one, p, q, g)? {
                        next = Some((at - 1, moved));
                        break 'found;
                    }
                }
            }
            let Some((at, moved)) = next else {
                return Ok(Built(so_far));
            };
            let middle = word_term(&so_far.word, g);
            let then = take!(self.pair_replaced(&so_far.word, at, moved, g)?);
            so_far = self.word_after(&whole, &middle, so_far.proof, then, g);
        }
    }

    /// `word` with the two factors at `at` replaced by what `pair` takes
    /// their product to.
    fn pair_replaced(
        &mut self,
        word: &[Factor],
        at: usize,
        pair: Worded,
        g: &Within,
    ) -> Checked<Route<Worded>> {
        let front = &word[..at];
        let mut out = match front.is_empty() {
            true => pair,
            false => {
                let (p, q) = (&word[at..=at], &word[at + 1..=at + 1]);
                let joined = take!(self.words_joined(front, &pair.word, g)?);
                take!(self.after_front(front, p, q, pair, joined, g)?)
            }
        };
        for (k, next) in word.iter().enumerate().skip(at + 2) {
            let next = slice::from_ref(next);
            let (before, tn) = (word_term(&word[..k], g), word_term(next, g));
            let to = word_term(&out.word, g);
            let sides = self.b.ap(
                "oveq1d",
                &binds! {"ph" => g.scope, "A" => &before, "B" => &to, "C" => &tn, "F" => g.part("cplusg")},
                &[&out.proof],
            );
            let joined = take!(self.words_joined(&out.word, next, g)?);
            out = self.word_after(
                &g.times(&before, &tn),
                &g.times(&to, &tn),
                sides,
                joined,
                g,
            );
        }
        Ok(Built(out))
    }

    /// ( ( front p ) q ) as `joined`, which `front` and the product `pair`
    /// takes ( p q ) to come to.
    fn after_front(
        &mut self,
        front: &[Factor],
        p: &[Factor],
        q: &[Factor],
        pair: Worded,
        joined: Worded,
        g: &Within,
    ) -> Checked<Route<Worded>> {
        let x_held = take!(self.word_held(front, g)?);
        let p_held = take!(self.word_held(p, g)?);
        let q_held = take!(self.word_held(q, g)?);
        let proof = self.b.ap(
            "gwmid",
            &binds! {
                "ph" => g.scope, "G" => &g.group, "X" => word_term(front, g), "Y" => word_term(p, g),
                "Z" => word_term(q, g), "W" => word_term(&pair.word, g), "V" => word_term(&joined.word, g)
            },
            &[
                &g.is_group,
                &x_held,
                &p_held,
                &q_held,
                &pair.proof,
                &joined.proof,
            ],
        );
        let word = joined.word;
        Ok(Built(Worded { word, proof }))
    }

    /// The product of two factors with the first moved past the second;
    /// declined where the line says nothing of their exponents, as
    /// `ring_algebra::Move::applied` has it.
    fn pair_moved(
        &mut self,
        one: &Moving,
        p: &Factor,
        q: &Factor,
        g: &Within,
    ) -> Checked<Route<Worded>> {
        let (m, n) = (p.n(), q.n());
        let by = |k: i64, of: &Factor| Factor {
            exponent: integer(k),
            ..of.clone()
        };
        let mut binds = binds! {
            "ph" => g.scope, "G" => &g.group, "A" => &p.element, "B" => &q.element, "N" => &n, "M" => &m
        };
        let n_held = self.whole_held(&n, g)?;
        let k = numeral(&p.exponent);
        let becomes = match &one.leaves {
            Leaves::Itself => {
                let a = take!(self.element_held(&p.element, g)?);
                let b = take!(self.element_held(&q.element, g)?);
                let m_held = self.whole_held(&m, g)?;
                let of = [&g.is_group, &a, &b, &m_held, &n_held, &one.proof];
                return Ok(Built(Worded {
                    word: vec![q.clone(), p.clone()],
                    proof: self.b.ap("gwcomm", &binds, &of),
                }));
            }
            Leaves::ItsInverse => {
                let Some(k) = k else {
                    return Ok(Route::no("a power moved whose exponent is a letter"));
                };
                let a = take!(self.element_held(&p.element, g)?);
                let b = take!(self.element_held(&q.element, g)?);
                let j = spelt(&integer(k.div_euclid(2)));
                let j_held = self.whole_held(&j, g)?;
                binds.extend(binds! {"J" => &j});
                let mut w = self.group_exponents(g);
                let twice = t!(&j, "c2", "cmul", "co");
                if k % 2 == 0 {
                    let whole = take!(self.same_polynomial(&mut w, &twice, &m)?);
                    let of =
                        [&g.is_group, &a, &b, &j_held, &n_held, &one.proof, &whole];
                    return Ok(Built(Worded {
                        word: vec![q.clone(), p.clone()],
                        proof: self.b.ap("gweven", &binds, &of),
                    }));
                }
                let whole = t!(&twice, "c1", "caddc", "co");
                let whole = take!(self.same_polynomial(&mut w, &whole, &m)?);
                let turned = Factor {
                    exponent: q.exponent.scaled(&field::q(-1)),
                    ..q.clone()
                };
                let l = turned.n();
                let negated =
                    take!(self.same_polynomial(&mut w, &t!(&n, "cneg"), &l)?);
                binds.extend(binds! {"L" => &l});
                let of = [
                    &g.is_group,
                    &a,
                    &b,
                    &j_held,
                    &n_held,
                    &one.proof,
                    &whole,
                    &negated,
                ];
                return Ok(Built(Worded {
                    word: vec![turned, p.clone()],
                    proof: self.b.ap("gwodd", &binds, &of),
                }));
            }
            Leaves::Word(becomes) => becomes,
        };
        let (Some(k), Some(sign)) = (k, numeral(&one.mover.exponent)) else {
            return Ok(Route::no("a power moved whose exponent is a letter"));
        };
        let raised = becomes.len() == 1
            || numeral(&q.exponent)
                .is_some_and(|n| written_out(n, becomes.len()).is_some());
        if k.signum() != sign || !raised {
            return Ok(Route::no("a power the line does not say how to move"));
        }
        // One of them past q, and what it leaves before it.
        let mover = slice::from_ref(&one.mover);
        let (ta, tk) = (word_term(mover, g), word_term(becomes, g));
        let a_held = take!(self.word_held(mover, g)?);
        let b_held = take!(self.element_held(&q.element, g)?);
        let k_held = take!(self.word_held(becomes, g)?);
        let past = self.b.ap(
            "gwpast",
            &binds! {"ph" => g.scope, "G" => &g.group, "A" => &ta, "B" => &q.element, "K" => &tk, "N" => &n},
            &[
                &g.is_group,
                &a_held,
                &b_held,
                &k_held,
                &n_held,
                &one.proof,
            ],
        );
        let powered = take!(self.word_powered(becomes, &q.exponent, g)?);
        let (tq, power) = (word_term(slice::from_ref(q), g), g.power(&n, &tk));
        let to = word_term(&powered.word, g);
        let sides = self.b.ap(
            "oveq1d",
            &binds! {"ph" => g.scope, "A" => &power, "B" => &to, "C" => &ta, "F" => g.part("cplusg")},
            &[&powered.proof],
        );
        let joined = take!(self.words_joined(&powered.word, mover, g)?);
        let left = self.word_after(
            &g.times(&power, &ta),
            &g.times(&to, &ta),
            sides,
            joined,
            g,
        );
        let moved =
            self.word_after(&g.times(&ta, &tq), &g.times(&power, &ta), past, left, g);
        if k == sign {
            return Ok(Built(moved));
        }
        // The others stay before it.
        let rest = by(k - sign, p);
        let rest = slice::from_ref(&rest);
        let joined = take!(self.words_joined(rest, mover, g)?);
        let (tr, tp) = (word_term(rest, g), word_term(slice::from_ref(p), g));
        let apart = self.b.ap(
            "eqcomd",
            &binds! {"ph" => g.scope, "A" => g.times(&tr, &ta), "B" => &tp},
            &[&joined.proof],
        );
        let sides = self.b.ap(
            "oveq1d",
            &binds! {"ph" => g.scope, "A" => &tp, "B" => g.times(&tr, &ta), "C" => &tq, "F" => g.part("cplusg")},
            &[&apart],
        );
        let joined = take!(self.words_joined(rest, &moved.word, g)?);
        let q = slice::from_ref(q);
        let then = take!(self.after_front(rest, mover, q, moved, joined, g)?);
        Ok(Built(self.word_after(
            &g.times(&tp, &tq),
            &g.times(&g.times(&tr, &ta), &tq),
            sides,
            then,
            g,
        )))
    }
}

/// An element of the ring that is a word of the group: no piece where the
/// word is the identity.
fn product_of(word: Factors) -> Product {
    match word.is_empty() {
        true => Product::new(),
        false => vec![Piece::Word(word)],
    }
}
