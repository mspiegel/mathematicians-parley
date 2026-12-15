//! Algebra between matrices (`METAMATH.md`, "Algebra between matrices").
//! Each cited equation is multiplied as the checker recorded; every
//! product is multiplied out into a sum of words, products of matrices
//! the step does not take apart; and the claim is then taken entry by
//! entry, where it is an identity of numbers that the number engine
//! proves.

use super::*;
use crate::checker::record::{MatrixCombined, Side};
use crate::checker::shapes::Shape;
use crate::sorts::introduction::Entries;

/// The numbers a step's matrices hold, by the shapes the checker records:
/// real where every matrix the step writes is real, complex otherwise. A
/// real matrix in a complex step is held as a complex one (`gmcress`), and
/// every law is the field's own: `gmamudi` over ℝ, its twin `gmcamudi`
/// over ℂ.
#[derive(Clone, Copy, PartialEq)]
enum Field {
    Real,
    Complex,
}

impl Field {
    /// The set of the field's numbers, RR or CC.
    fn numbers(self) -> &'static str {
        match self {
            Field::Real => "cr",
            Field::Complex => "cc",
        }
    }

    /// The field as a ring, RRfld or CCfld.
    fn ring(self) -> &'static str {
        match self {
            Field::Real => "crefld",
            Field::Complex => "ccnfld",
        }
    }

    /// The law `real` names, over this field: its complex twin is `gmc`
    /// where the real one is `gm`, and `gmvalcn` for `gmvalre`.
    fn lemma(self, real: &str) -> String {
        match (self, real) {
            (Field::Real, _) => real.to_string(),
            (Field::Complex, "gmvalre") => "gmvalcn".to_string(),
            (Field::Complex, _) => format!("gmc{}", real.trim_start_matches("gm")),
        }
    }
}

/// `op`, an operation's head, with the complex field written as the real
/// one: the term the build writes over ℂ as the real ring builds it.
fn over_reals(op: &Rpn) -> Rpn {
    let real = Symbol::of(Field::Real.ring());
    let tokens: Vec<Symbol> = op
        .tokens()
        .iter()
        .map(|t| match t.as_ref() == Field::Complex.ring() {
            true => real,
            false => *t,
        })
        .collect();
    tokens.into()
}

/// The entries of a matrix, `( rows X. cols )`.
#[derive(Clone, PartialEq)]
struct Domain {
    rows: Rpn,
    cols: Rpn,
}

/// A matrix term held in a set of matrices (`matrix_in_space`).
pub(in crate::metamath) struct SpaceHeld {
    /// `( numbers ^m ( rows X. cols ) )`.
    pub space: Rpn,
    /// ( scope -> term e. space ).
    pub proof: Proof,
}

impl Domain {
    fn set(&self) -> Rpn {
        t!(&self.rows, &self.cols, "cxp")
    }

    /// `( numbers ^m ( rows X. cols ) )`.
    fn space(&self, field: Field) -> Rpn {
        t!(field.numbers(), self.set(), "cmap", "co")
    }
}

/// How a matrix term is built, as far as the engine takes it apart.
#[derive(Clone)]
enum Form {
    Sum(Box<Held>, Box<Held>),
    Difference(Box<Held>, Box<Held>),
    /// A number times a matrix.
    Scaled(Box<Scalar>, Box<Held>),
    Product(Box<Held>, Box<Held>),
    /// A square matrix to a numeral's power.
    Power(u32, Box<Held>),
    Identity,
    Zero,
    /// A letter: a matrix whose entries are numbers of their own.
    Letter,
}

/// A number multiplying a matrix, and ( scope -> number e. numbers ), in
/// the step's field.
#[derive(Clone)]
struct Scalar {
    number: Rpn,
    member: Proof,
}

/// A matrix term, its entries, how it is built, the field it is held in,
/// and ( scope -> term e. ( numbers ^m domain ) ).
#[derive(Clone)]
struct Held {
    term: Rpn,
    domain: Domain,
    field: Field,
    form: Form,
    proof: Proof,
}

impl Held {
    /// ( term e. ( numbers ^m domain ) ), what `proof` proves under scope.
    fn membership(&self) -> Rpn {
        t!(&self.term, self.domain.space(self.field), "wcel")
    }
}

/// The parts of `if ( condition , value , otherwise )`.
struct Cases {
    condition: Rpn,
    value: Rpn,
    otherwise: Rpn,
}

/// The parts of a map of two arguments, `( row e. rows , column e. columns
/// |-> value )`: a matrix a define writes entry by entry, read out.
struct EntryMap<'t> {
    row: &'t Term,
    column: &'t Term,
    rows: &'t Term,
    columns: &'t Term,
    value: &'t Term,
}

/// The parts of a matrix with a row and a column removed, `( row (
/// subMat1 ` of ) column )`.
struct Minor {
    row: Rpn,
    of: Rpn,
    column: Rpn,
}

/// The parts of a square matrix with a column replaced, `( ( of ( rows
/// matRepV R ) column ) ` index )`.
struct Replaced {
    of: Rpn,
    /// The vector put in its place.
    column: Rpn,
    /// The number of the column replaced.
    index: Rpn,
}

/// The parts of a matrix's inverse, `( ( invr ` ( size Mat R ) ) ` of )`.
struct Inverse {
    of: Rpn,
    /// The numbers of its rows and of its columns, ( 1 ... n ).
    size: Rpn,
}

/// ( scope -> from = to.term ), for the `from` the caller holds.
struct Rewritten {
    to: Held,
    proof: Proof,
}

/// A matrix's entry at the entry letter as a number term, and
/// ( inner -> ( matrix ` z ) = value ).
struct Entry {
    value: Rpn,
    proof: Proof,
}

/// Where entries are taken: the scope with `z e. set` added, the letter's
/// term `z`, and ( inner -> z e. set ).
struct EntryAt {
    outer: Rpn,
    inner: Rpn,
    member: Rpn,
    z: Rpn,
    set: Rpn,
    held: Proof,
}

/// A cited equation as the claim's entries use it.
enum Piece {
    /// ( scope -> from = to ), both multiplied out.
    Matrices { from: Held, to: Held, proof: Proof },
    /// ( scope -> a = b ) between numbers, multiplying a matrix.
    Numbers {
        a: Rpn,
        b: Rpn,
        proof: Proof,
        times: Held,
    },
}

/// The children of `t` where it is `label` applied.
fn applied<'t>(t: &'t Term, label: &str) -> Option<&'t [Term]> {
    (t.variable().is_none() && t.label() == Some(label)).then(|| t.children())
}

/// The value of a numeral from 0 to 9, as set.mm spells it.
fn digit(term: &Rpn) -> Option<u32> {
    match term.tokens() {
        [one] if one.as_ref() == "cc0" => Some(0),
        [one] => one
            .strip_prefix('c')?
            .parse()
            .ok()
            .filter(|d| (1..=9).contains(d)),
        _ => None,
    }
}

/// `( ring maMul <. m , n , o >. )`.
fn product_of(field: Field, m: &Rpn, n: &Rpn, o: &Rpn) -> Rpn {
    t!(field.ring(), m, n, o, "cotp", "cmmul", "co")
}

/// `( .g ` ( mulGrp ` ( m Mat ring ) ) )`.
fn power_of(field: Field, m: &Rpn) -> Rpn {
    t!(m, field.ring(), "cmat", "co", "cmgp", "cfv", "cmg", "cfv")
}

/// `( 1r ` ( m Mat RRfld ) )`, the identity the page's notation builds
/// whatever the step's field: its entries are 0 and 1.
fn identity_of(m: &Rpn) -> Rpn {
    t!(m, "crefld", "cmat", "co", "cur", "cfv")
}

/// `( ( rows X. cols ) X. { c } )`, a number as a matrix of one entry.
fn constant(domain: &Domain, c: &Rpn) -> Rpn {
    t!(domain.set(), c, "csn", "cxp")
}

fn entry_of(z: &Rpn, matrix: &Rpn) -> Rpn {
    t!(z, matrix, "cfv")
}

/// `( 1 ... 1 )`, the one column of a vector and the one row of its
/// transpose.
fn one_to_one() -> Rpn {
    t!("c1", "c1", "cfz", "co")
}

impl<'a> Elaborator<'a> {
    /// ( scope -> left = right ) between matrices, from the cited
    /// equations each multiplied as the checker recorded (`made`). The
    /// step is worked over ℂ, where the build writes every matrix
    /// operation; a real matrix is raised into it.
    pub(super) fn matrices_combined(
        &mut self,
        made: &[MatrixCombined],
        out: &WrittenOut,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let field = Field::Complex;
        let Sides { left, right } = self.equation_sides(&out.term);
        let whole_left = take!(self.matrix_held(&left, field, scope, facts)?);
        let whole_right = take!(self.matrix_held(&right, field, scope, facts)?);
        let ends_left = take!(self.expanded(&whole_left, scope, facts)?);
        let ends_right = take!(self.expanded(&whole_right, scope, facts)?);
        let mut pieces: Vec<Piece> = Vec::new();
        for one in made {
            pieces.push(take!(self.matrix_piece(one, field, out, scope, facts)?));
        }
        let domain = whole_left.domain.clone();
        if whole_right.domain != domain {
            return Ok(Route::no("matrices of two sizes said equal"));
        }
        let mut spelt: Vec<Term> = vec![self.to_term(&out.term)];
        for p in &pieces {
            match p {
                Piece::Matrices { from, to, .. } => {
                    spelt.push(self.to_term(&from.term));
                    spelt.push(self.to_term(&to.term));
                }
                Piece::Numbers { a, b, times, .. } => {
                    spelt.push(self.to_term(a));
                    spelt.push(self.to_term(b));
                    spelt.push(self.to_term(&times.term));
                }
            }
        }
        let seen: Vec<&Term> = spelt.iter().collect();
        let Some(letter) = self.unheld(&seen) else {
            return Ok(Route::no("no letter left to name an entry"));
        };
        let z_label = self.rpn(&letter);
        let set = domain.set();
        let (l, r) = (&ends_left.to, &ends_right.to);
        let entries = take!(self.frames_kept(|el| {
            el.entries_alike(l, r, &pieces, &letter, &set, scope, facts)
        })?);
        let fn_left = self.b.ap(
            &field.lemma("gmfn"),
            &binds! {"ph" => scope, "X" => &l.term, "A" => &set},
            &[&l.proof],
        );
        let fn_right = self.b.ap(
            &field.lemma("gmfn"),
            &binds! {"ph" => scope, "X" => &r.term, "A" => &set},
            &[&r.proof],
        );
        let alike = self.b.ap(
            "eqfnfvd",
            &binds! {"ph" => scope, "x" => &z_label, "A" => &set, "F" => &l.term, "G" => &r.term},
            &[&fn_left, &fn_right, &entries],
        );
        Ok(Built(self.b.ap(
            "3eqtr4d",
            &binds! {"ph" => scope, "A" => &l.term, "B" => &r.term, "C" => &left, "D" => &right},
            &[&alike, &ends_left.proof, &ends_right.proof],
        )))
    }

    /// One cited equation as the claim uses it: an equation between
    /// matrices multiplied on its side and multiplied out, or one between
    /// numbers beside the matrix it multiplies.
    fn matrix_piece(
        &mut self,
        one: &MatrixCombined,
        field: Field,
        out: &WrittenOut,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Piece>> {
        let OrderFact::Line(at) = &one.fact else {
            return Ok(Route::no(
                "an equation between matrices other than a cited line's",
            ));
        };
        let written = self.term(&at.written)?;
        let node = match &out.read.respelt {
            Some(respelt) => self.as_paired(&self.to_term(&written), &respelt.pairs),
            None => self.to_term(&written),
        };
        let Some([a, b]) = applied(&node, "wceq").map(|c| [&c[0], &c[1]]) else {
            return Ok(Route::no("a cited fact that is no equation"));
        };
        let (a, b) = (self.rpn(a), self.rpn(b));
        let cited = take!(self.cited_fact(&at.line, &node, scope, facts, &out.lines)?);
        let number = self.term(&one.multiplier)?;
        let held_times = self.matrix_held(&number, field, scope, facts)?;
        let ha = self.matrix_held(&a, field, scope, facts)?;
        let (ha, times) = match (ha, held_times) {
            (Built(ha), Built(times)) => (ha, times),
            (Declined(_), Built(times)) => {
                let times = take!(self.expanded(&times, scope, facts)?).to;
                return Ok(Built(Piece::Numbers {
                    a,
                    b,
                    proof: cited,
                    times,
                }));
            }
            (Built(ha), Declined(_)) => {
                let hb = take!(self.matrix_held(&b, field, scope, facts)?);
                let member = self.membership(&number, field.numbers(), scope, facts)?;
                let c = Scalar { number, member };
                let pa = take!(self.scaled_held(c.clone(), &ha, scope)?);
                let pb = take!(self.scaled_held(c.clone(), &hb, scope)?);
                let multiplied = self.b.ap(
                    "oveq2d",
                    &binds! {"ph" => scope, "A" => &a, "B" => &b, "C" => constant(&ha.domain, &c.number), "F" => t!("cmul", "cof")},
                    &[&cited],
                );
                return self.multiplied_piece(&pa, &pb, multiplied, scope, facts);
            }
            (Declined(d), Declined(_)) => return Ok(Declined(d)),
        };
        let hb = take!(self.matrix_held(&b, field, scope, facts)?);
        let (pa, pb, op, sides) = match one.side {
            Side::Left => (
                take!(self.product_held(&times, &ha, scope)?),
                take!(self.product_held(&times, &hb, scope)?),
                product_of(
                    field,
                    &times.domain.rows,
                    &times.domain.cols,
                    &ha.domain.cols,
                ),
                "oveq2d",
            ),
            Side::Right => (
                take!(self.product_held(&ha, &times, scope)?),
                take!(self.product_held(&hb, &times, scope)?),
                product_of(field, &ha.domain.rows, &ha.domain.cols, &times.domain.cols),
                "oveq1d",
            ),
        };
        let multiplied = self.b.ap(
            sides,
            &binds! {"ph" => scope, "A" => &a, "B" => &b, "C" => &times.term, "F" => &op},
            &[&cited],
        );
        self.multiplied_piece(&pa, &pb, multiplied, scope, facts)
    }

    /// From ( scope -> pa = pb ), the cited equation multiplied, the same
    /// with both sides multiplied out.
    fn multiplied_piece(
        &mut self,
        pa: &Held,
        pb: &Held,
        multiplied: Proof,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Piece>> {
        let ra = take!(self.expanded(pa, scope, facts)?);
        let rb = take!(self.expanded(pb, scope, facts)?);
        let proof = self.b.ap(
            "3eqtr3d",
            &binds! {"ph" => scope, "A" => &pa.term, "B" => &pb.term, "C" => &ra.to.term, "D" => &rb.to.term},
            &[&multiplied, &ra.proof, &rb.proof],
        );
        Ok(Built(Piece::Matrices {
            from: ra.to,
            to: rb.to,
            proof,
        }))
    }

    /// ( ( scope /\ z e. set ) -> ( left ` z ) = ( right ` z ) ): each
    /// side's entry as a number term, each cited equation's at the same
    /// entry, and the number engine to show the claim's the sum of theirs.
    #[allow(clippy::too_many_arguments)]
    fn entries_alike(
        &mut self,
        left: &Held,
        right: &Held,
        pieces: &[Piece],
        letter: &Term,
        set: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let (inner, known) = self.fixed(scope, facts, letter, &self.to_term(set))?;
        let z = t!(self.rpn(letter), "cv");
        let member = t!(&z, set, "wcel");
        let held = self
            .b
            .ap("simpr", &binds! {"ph" => scope, "ps" => &member}, &[]);
        let at = EntryAt {
            outer: scope.clone(),
            inner: inner.clone(),
            member,
            z: z.clone(),
            set: set.clone(),
            held,
        };
        let atoms: RefCell<IndexMap<Rpn, Proof>> = RefCell::default();
        let le = take!(self.entry(left, &at, &atoms)?);
        let re = take!(self.entry(right, &at, &atoms)?);
        let mut equalities: Vec<(Rpn, Rpn, Proof)> = Vec::new();
        let mut multiples: Vec<(Rpn, Rpn, Proof, Rpn)> = Vec::new();
        for p in pieces {
            match p {
                Piece::Matrices { from, to, proof } => {
                    let lifted =
                        self.lifted(proof, &t!(&from.term, &to.term, "wceq"), &at);
                    let (fz, tz) = (entry_of(&z, &from.term), entry_of(&z, &to.term));
                    let at_z = self.b.ap(
                        "fveq1d",
                        &binds! {"ph" => &inner, "F" => &from.term, "G" => &to.term, "A" => &z},
                        &[&lifted],
                    );
                    let ef = take!(self.entry(from, &at, &atoms)?);
                    let et = take!(self.entry(to, &at, &atoms)?);
                    let proof = self.b.ap(
                        "3eqtr3d",
                        &binds! {"ph" => &inner, "A" => &fz, "B" => &tz, "C" => &ef.value, "D" => &et.value},
                        &[&at_z, &ef.proof, &et.proof],
                    );
                    equalities.push((ef.value, et.value, proof));
                }
                Piece::Numbers { a, b, proof, times } => {
                    let lifted = self.lifted(proof, &t!(a, b, "wceq"), &at);
                    let et = take!(self.entry(times, &at, &atoms)?);
                    multiples.push((a.clone(), b.clone(), lifted, et.value));
                }
            }
        }
        let known = known.copy();
        for (atom, proof) in atoms.borrow().iter() {
            self.know(&known, t!(atom, "cc", "wcel"), proof.clone());
        }
        let mut w = Work::new(Spec {
            scope: inner.clone(),
            facts: known.clone(),
            apart: true,
            written: Some(known.clone()),
            atoms,
        });
        let (lv, rv) = (&le.value, &re.value);
        let equal = if equalities.is_empty() && multiples.is_empty() {
            take!(self.same_polynomial(&mut w, lv, rv)?)
        } else {
            let mut vanishing: Vec<Vanishing> = Vec::new();
            for (a, b, proof) in equalities {
                let gap = t!(&a, &b, "cmin", "co");
                let vanishes =
                    take!(self.gap_vanishing(&a, &b, &proof, &inner, &known)?);
                vanishing.push(Vanishing {
                    term: gap,
                    proof: vanishes,
                });
            }
            for (a, b, proof, times) in multiples {
                let gap = t!(&a, &b, "cmin", "co");
                let vanishes =
                    take!(self.gap_vanishing(&a, &b, &proof, &inner, &known)?);
                let times_cc = take!(self.in_cc(&times, &inner, &known)?);
                vanishing.push(
                    self.multiple_vanishing(&gap, &vanishes, &times, &times_cc, &inner),
                );
            }
            let Vanishing {
                term: total,
                proof: sums,
            } = self.vanishing_sum(&vanishing, &inner);
            let whole = t!(lv, rv, "cmin", "co");
            let alike = take!(self.same_polynomial(&mut w, &total, &whole)?);
            let reached = self.b.ap(
                "eqtr3d",
                &binds! {"ph" => &inner, "A" => &total, "B" => &whole, "C" => "cc0"},
                &[&alike, &sums],
            );
            let lv_cc = take!(self.in_cc(lv, &inner, &known)?);
            let rv_cc = take!(self.in_cc(rv, &inner, &known)?);
            let turn = self.b.ap(
                "subeq0ad",
                &binds! {"ph" => &inner, "A" => lv, "B" => rv},
                &[&lv_cc, &rv_cc],
            );
            self.b.ap(
                "mpbid",
                &binds! {"ph" => &inner, "ps" => t!(&whole, "cc0", "wceq"), "ch" => t!(lv, rv, "wceq")},
                &[&reached, &turn],
            )
        };
        Ok(Built(self.b.ap(
            "3eqtr4d",
            &binds! {"ph" => &inner, "A" => lv, "B" => rv, "C" => entry_of(&z, &left.term), "D" => entry_of(&z, &right.term)},
            &[&equal, &le.proof, &re.proof],
        )))
    }

    /// ( scope -> ( a - b ) = 0 ) from ( scope -> a = b ).
    fn gap_vanishing(
        &mut self,
        a: &Rpn,
        b: &Rpn,
        equal: &Proof,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let a_cc = take!(self.in_cc(a, scope, facts)?);
        let b_cc = take!(self.in_cc(b, scope, facts)?);
        let turn = self.b.ap(
            "subeq0ad",
            &binds! {"ph" => scope, "A" => a, "B" => b},
            &[&a_cc, &b_cc],
        );
        Ok(Built(self.b.ap(
            "mpbird",
            &binds! {"ph" => scope, "ps" => t!(a, b, "cmin", "co", "cc0", "wceq"), "ch" => t!(a, b, "wceq")},
            &[equal, &turn],
        )))
    }

    /// ( inner -> claim ) from ( outer -> claim ).
    fn lifted(&self, proof: &Proof, claim: &Rpn, at: &EntryAt) -> Proof {
        self.b.ap(
            "adantr",
            &binds! {"ph" => &at.outer, "ps" => claim, "ch" => &at.member},
            &[proof],
        )
    }

    /// The entry of a multiplied-out matrix at the entry letter: a sum's
    /// is the sum of the entries (`gmofaddval`), a number times a matrix's
    /// the number times the entry (`gmofmulval`), the zero matrix's 0, and a
    /// word's is an atom of its own, real by `gmvalre`, whose membership of
    /// ℂ is laid in `atoms`.
    fn entry(
        &mut self,
        h: &Held,
        at: &EntryAt,
        atoms: &RefCell<IndexMap<Rpn, Proof>>,
    ) -> Checked<Route<Entry>> {
        let inner = &at.inner;
        let here = entry_of(&at.z, &h.term);
        match &h.form {
            Form::Sum(a, b) | Form::Difference(a, b) => {
                let (label, op) = match h.form {
                    Form::Sum(..) => ("gmofaddval", "caddc"),
                    _ => ("gmofsubval", "cmin"),
                };
                let fin = take!(self.finite_range(&at.set, inner)?);
                let pa = self.lifted(&a.proof, &a.membership(), at);
                let pb = self.lifted(&b.proof, &b.membership(), at);
                let law = self.b.ap(
                    &h.field.lemma(label),
                    &binds! {"ph" => inner, "A" => &at.set, "X" => &a.term, "Y" => &b.term, "W" => &at.z},
                    &[&fin, &pa, &pb, &at.held],
                );
                let parts =
                    t!(entry_of(&at.z, &a.term), entry_of(&at.z, &b.term), op, "co");
                let ea = take!(self.entry(a, at, atoms)?);
                let eb = take!(self.entry(b, at, atoms)?);
                let value = t!(&ea.value, &eb.value, op, "co");
                let both = self.b.ap(
                    "oveq12d",
                    &binds! {"ph" => inner, "A" => entry_of(&at.z, &a.term), "B" => &ea.value, "C" => entry_of(&at.z, &b.term), "D" => &eb.value, "F" => op},
                    &[&ea.proof, &eb.proof],
                );
                let proof = self.b.ap(
                    "eqtrd",
                    &binds! {"ph" => inner, "A" => &here, "B" => &parts, "C" => &value},
                    &[&law, &both],
                );
                Ok(Built(Entry { value, proof }))
            }
            Form::Scaled(c, of) => {
                let fin = take!(self.finite_range(&at.set, inner)?);
                let member = self.lifted(
                    &c.member,
                    &t!(&c.number, h.field.numbers(), "wcel"),
                    at,
                );
                let of_held = self.lifted(&of.proof, &of.membership(), at);
                let law = self.b.ap(
                    &h.field.lemma("gmofmulval"),
                    &binds! {"ph" => inner, "A" => &at.set, "C" => &c.number, "Y" => &of.term, "W" => &at.z},
                    &[&fin, &member, &of_held, &at.held],
                );
                let eo = take!(self.entry(of, at, atoms)?);
                let parts = t!(&c.number, entry_of(&at.z, &of.term), "cmul", "co");
                let value = t!(&c.number, &eo.value, "cmul", "co");
                let times = self.b.ap(
                    "oveq2d",
                    &binds! {"ph" => inner, "A" => entry_of(&at.z, &of.term), "B" => &eo.value, "C" => &c.number, "F" => "cmul"},
                    &[&eo.proof],
                );
                let proof = self.b.ap(
                    "eqtrd",
                    &binds! {"ph" => inner, "A" => &here, "B" => &parts, "C" => &value},
                    &[&law, &times],
                );
                Ok(Built(Entry { value, proof }))
            }
            Form::Zero => Ok(Built(Entry {
                value: t!("cc0"),
                proof: self.b.ap(
                    "gmzeroval",
                    &binds! {"ph" => inner, "A" => &at.set, "W" => &at.z},
                    &[&at.held],
                ),
            })),
            Form::Power(..) => Ok(Route::no("a power not multiplied out")),
            Form::Product(..) | Form::Identity | Form::Letter => {
                let held = self.lifted(&h.proof, &h.membership(), at);
                let value = self.b.ap(
                    &h.field.lemma("gmvalre"),
                    &binds! {"ph" => inner, "X" => &h.term, "A" => &at.set, "W" => &at.z},
                    &[&held, &at.held],
                );
                let complex = match h.field {
                    Field::Real => self.b.ap(
                        "recnd",
                        &binds! {"ph" => inner, "A" => &here},
                        &[&value],
                    ),
                    Field::Complex => value,
                };
                atoms.borrow_mut().insert(here.clone(), complex);
                let proof =
                    self.b
                        .ap("eqidd", &binds! {"ph" => inner, "A" => &here}, &[]);
                Ok(Built(Entry { value: here, proof }))
            }
        }
    }

    /// ( scope -> set e. Fin ), for a range ( 1 ... n ) or a product of
    /// two such.
    fn finite_range(&self, set: &Rpn, scope: &Rpn) -> Checked<Route<Proof>> {
        let term = self.to_term(set);
        if let Some([m, n, op]) = applied(&term, "co").map(|c| [&c[0], &c[1], &c[2]]) {
            if op.label() == Some("cfz") {
                return Ok(Built(self.b.ap(
                    "fzfid",
                    &binds! {"ph" => scope, "M" => self.rpn(m), "N" => self.rpn(n)},
                    &[],
                )));
            }
        }
        let Some([a, b]) = applied(&term, "cxp").map(|c| [&c[0], &c[1]]) else {
            return Ok(Route::no("matrix entries indexed by no range"));
        };
        let (a, b) = (self.rpn(a), self.rpn(b));
        let fa = take!(self.finite_range(&a, scope)?);
        let fb = take!(self.finite_range(&b, scope)?);
        let law = self.b.ap("xpfi", &binds! {"A" => &a, "B" => &b}, &[]);
        Ok(Built(self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => t!(&a, "cfn", "wcel"), "ch" => t!(&b, "cfn", "wcel"), "th" => t!(set, "cfn", "wcel")},
            &[&fa, &fb, &law],
        )))
    }

    /// `matrix_as_written`, and a letter held at its sizes written as the
    /// record's pairs' firsts where the step being decided is written so
    /// (`Elaborator::respelling`): B of `let B be an n + n × n + n matrix`
    /// in ( RR ^m ( ( 1 ... ( 2 x. n ) ) X. ( 1 ... ( 2 x. n ) ) ) ). A
    /// term built of parts is written with its sizes so already.
    fn matrix_held(
        &mut self,
        term: &Rpn,
        field: Field,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Held>> {
        let held = take!(self.matrix_as_written(term, field, scope, facts)?);
        let Some(respelt) = self
            .respelling
            .clone()
            .filter(|_| matches!(held.form, Form::Letter))
        else {
            return Ok(Built(held));
        };
        let respelt_range = |me: &Self, range: &Rpn| {
            me.rpn(&me.as_paired(&me.to_term(range), &respelt.pairs))
        };
        let to = Domain {
            rows: respelt_range(self, &held.domain.rows),
            cols: respelt_range(self, &held.domain.cols),
        };
        if to == held.domain {
            return Ok(Built(held));
        }
        let sets = take!(self.respelt_carried_class(
            &held.domain.set(),
            &to.set(),
            scope,
            &respelt.equations
        )?);
        let spaces = self.b.ap(
            "oveq2d",
            &binds! {"ph" => scope, "A" => held.domain.set(), "B" => to.set(), "C" => held.field.numbers(), "F" => "cmap"},
            &[&sets],
        );
        let proof = self.b.ap(
            "eleqtrd",
            &binds! {"ph" => scope, "A" => &held.term, "B" => held.domain.space(held.field), "C" => to.space(held.field)},
            &[&held.proof, &spaces],
        );
        Ok(Built(Held {
            domain: to,
            proof,
            ..held
        }))
    }

    /// A matrix term taken apart as `Form` says, each part held in the
    /// step's field. A matrix built in a way the engine does not take
    /// apart, and a product or a power over another field, decline.
    fn matrix_as_written(
        &mut self,
        term: &Rpn,
        field: Field,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Held>> {
        let t = self.to_term(term);
        if let Some([condition, value, otherwise]) =
            applied(&t, "cif").map(|c| [&c[0], &c[1], &c[2]])
        {
            let cases = Cases {
                condition: self.rpn(condition),
                value: self.rpn(value),
                otherwise: self.rpn(otherwise),
            };
            return self.cases_held(term, &cases, field, scope, facts);
        }
        if let Some([of]) = applied(&t, "ctpos").map(|c| [&c[0]]) {
            return self.transpose_held(term, &self.rpn(of), field, scope, facts);
        }
        if let Some([x, y, op]) = applied(&t, "co").map(|c| [&c[0], &c[1], &c[2]]) {
            let (x, y) = (self.rpn(x), self.rpn(y));
            if op.label() == Some("cgsu") {
                return self.sigma_held(term, &x, &y, field, scope, facts);
            }
            if let Some([inner]) = applied(op, "cof").map(|c| [&c[0]]) {
                match inner.label() {
                    Some("caddc") | Some("cmin") => {
                        let a = take!(self.matrix_held(&x, field, scope, facts)?);
                        let b = take!(self.matrix_held(&y, field, scope, facts)?);
                        return if inner.label() == Some("caddc") {
                            self.sum_held(&a, &b, scope)
                        } else {
                            self.difference_held(&a, &b, scope)
                        };
                    }
                    Some("cmul") => {
                        let xt = self.to_term(&x);
                        let Some([_, single]) =
                            applied(&xt, "cxp").map(|c| [&c[0], &c[1]])
                        else {
                            return Ok(Route::no(
                                "a product of maps that is no number times a matrix",
                            ));
                        };
                        let Some([c]) = applied(single, "csn").map(|c| [&c[0]]) else {
                            return Ok(Route::no(
                                "a product of maps that is no number times a matrix",
                            ));
                        };
                        let number = self.rpn(c);
                        let member =
                            self.membership(&number, field.numbers(), scope, facts)?;
                        let of = take!(self.matrix_held(&y, field, scope, facts)?);
                        return self.scaled_held(Scalar { number, member }, &of, scope);
                    }
                    _ => {}
                }
            }
            if let Some([ring, sizes, _]) =
                applied(op, "co").map(|c| [&c[0], &c[1], &c[2]])
            {
                if applied(sizes, "cotp").is_some() {
                    if field == Field::Complex
                        && ring.label() == Some(Field::Real.ring())
                    {
                        return self.raised_held(term, scope, facts);
                    }
                    if field == Field::Real
                        && ring.label() == Some(Field::Complex.ring())
                    {
                        let twin = t!(&x, &y, over_reals(&self.rpn(op)), "co");
                        return self.lowered_held(term, &twin, scope, facts);
                    }
                    if ring.label() != Some(field.ring()) {
                        return Ok(Route::no("a product over another field"));
                    }
                    let a = take!(self.matrix_held(&x, field, scope, facts)?);
                    let b = take!(self.matrix_held(&y, field, scope, facts)?);
                    return self.product_held(&a, &b, scope);
                }
            }
            if self.rpn(op).tokens().last().map(|l| l.as_ref()) == Some("cfv")
                && self.rpn(op).has("cmg")
            {
                let of = take!(self.matrix_held(&y, field, scope, facts)?);
                if field == Field::Complex
                    && self.rpn(op) == power_of(Field::Real, &of.domain.rows)
                {
                    return self.raised_held(term, scope, facts);
                }
                if field == Field::Real
                    && self.rpn(op) == power_of(Field::Complex, &of.domain.rows)
                {
                    let twin = t!(&x, &y, over_reals(&self.rpn(op)), "co");
                    return self.lowered_held(term, &twin, scope, facts);
                }
                if self.rpn(op) != power_of(field, &of.domain.rows) {
                    return Ok(Route::no("a power over another field"));
                }
                return match digit(&x) {
                    Some(k) => self.power_held(k, &of, scope),
                    None => self.power_word(&x, &of, scope, facts),
                };
            }
            if let Some(of) = applied(op, "cfv")
                .filter(|c| c[1].label() == Some("csmat"))
                .map(|c| &c[0])
            {
                let minor = Minor {
                    row: x,
                    of: self.rpn(of),
                    column: y,
                };
                return self.minor_held(term, &minor, field, scope, facts);
            }
            return Ok(Route::no(
                "a matrix built in a way algebra does not take apart",
            ));
        }
        if let Some([domain, single]) = applied(&t, "cxp").map(|c| [&c[0], &c[1]]) {
            if let (Some([rows, cols]), Some(["cc0"])) = (
                applied(domain, "cxp").map(|c| [&c[0], &c[1]]),
                applied(single, "csn").map(|c| [c[0].label().unwrap_or_default()]),
            ) {
                return self.zero_held(&self.rpn(rows), &self.rpn(cols), field, scope);
            }
        }
        if let Some([ring, unit]) = applied(&t, "cfv").map(|c| [&c[0], &c[1]]) {
            if unit.label() == Some("cur") {
                let Some([m, over, _]) =
                    applied(ring, "co").map(|c| [&c[0], &c[1], &c[2]])
                else {
                    return Ok(Route::no(
                        "the unit of something other than square matrices",
                    ));
                };
                if over.label() != Some("crefld") {
                    return Ok(Route::no(
                        "an identity matrix the page's notation does not build",
                    ));
                }
                let m = self.rpn(m);
                let fin = take!(self.finite_range(&m, scope)?);
                let real =
                    self.b
                        .ap("gmat1clr", &binds! {"ph" => scope, "M" => &m}, &[&fin]);
                let domain = Domain {
                    rows: m.clone(),
                    cols: m,
                };
                let proof = self.raised(real, term, &domain, field, scope);
                return Ok(Built(Held {
                    term: term.clone(),
                    domain,
                    field,
                    form: Form::Identity,
                    proof,
                }));
            }
        }
        if let Some([x, f]) = applied(&t, "cfv").map(|c| [&c[0], &c[1]]) {
            if let Some([m, ring]) = applied(f, "cfv")
                .filter(|c| c[1].label() == Some("cinvr"))
                .and_then(|c| applied(&c[0], "co"))
                .filter(|c| c[2].label() == Some("cmat"))
                .map(|c| [&c[0], &c[1]])
            {
                if field == Field::Complex && ring.label() == Some(Field::Real.ring()) {
                    return self.raised_held(term, scope, facts);
                }
                if field == Field::Real && ring.label() == Some(Field::Complex.ring()) {
                    let twin = t!(self.rpn(x), over_reals(&self.rpn(f)), "cfv");
                    return self.lowered_held(term, &twin, scope, facts);
                }
                if ring.label() != Some(field.ring()) {
                    return Ok(Route::no("an inverse over another field"));
                }
                let inverse = Inverse {
                    of: self.rpn(x),
                    size: self.rpn(m),
                };
                return self.inverse_held(term, &inverse, field, scope, facts);
            }
            if let Some([m, ring, _]) = applied(f, "co")
                .filter(|c| c[2].label() == Some("cmadu"))
                .map(|c| [&c[0], &c[1], &c[2]])
            {
                if field == Field::Complex && ring.label() == Some(Field::Real.ring()) {
                    return self.raised_held(term, scope, facts);
                }
                if field == Field::Real && ring.label() == Some(Field::Complex.ring()) {
                    let twin = t!(self.rpn(x), over_reals(&self.rpn(f)), "cfv");
                    return self.lowered_held(term, &twin, scope, facts);
                }
                if ring.label() != Some(field.ring()) {
                    return Ok(Route::no("an adjugate over another field"));
                }
                let of = take!(self.matrix_held(&self.rpn(x), field, scope, facts)?);
                let m = self.rpn(m);
                if of.domain.rows != m || of.domain.cols != m {
                    return Ok(Route::no("an adjugate of a matrix of another size"));
                }
                let fin = take!(self.finite_range(&m, scope)?);
                let proof = self.b.ap(
                    &field.lemma("gmadjcl"),
                    &binds! {"ph" => scope, "M" => &m, "X" => &of.term},
                    &[&fin, &of.proof],
                );
                return Ok(Built(Held {
                    term: term.clone(),
                    domain: of.domain,
                    field,
                    form: Form::Letter,
                    proof,
                }));
            }
            if let Some([of, column, op]) = applied(f, "co")
                .filter(|c| {
                    applied(&c[2], "co")
                        .is_some_and(|o| o[2].label() == Some("cmatrepV"))
                })
                .map(|c| [&c[0], &c[1], &c[2]])
            {
                let ring = applied(op, "co").map(|o| o[1].label());
                // set.mm has the closure of a column replaced over ℝ alone: a
                // complex step holds it as a real one raised, and a real
                // step written over ℂ as its real twin.
                if field == Field::Complex {
                    return self.raised_held(term, scope, facts);
                }
                if ring == Some(Some(Field::Complex.ring())) {
                    let twin = t!(self.rpn(x), over_reals(&self.rpn(f)), "cfv");
                    return self.lowered_held(term, &twin, scope, facts);
                }
                let replaced = Replaced {
                    of: self.rpn(of),
                    column: self.rpn(column),
                    index: self.rpn(x),
                };
                return self.replaced_held(term, &replaced, scope, facts);
            }
            let f = self.rpn(f);
            let function = self
                .names
                .iter()
                .find(|(_, r)| **r == f)
                .map(|(k, _)| k.clone());
            if let Some(function) = function {
                return self.value_held(term, &function, field, scope, facts);
            }
        }
        let letter = self
            .names
            .iter()
            .find(|(_, r)| *r == term)
            .map(|(k, _)| k.clone());
        if let Some([row, column, rows, columns, value]) =
            applied(&t, "cmpo").map(|c| [&c[0], &c[1], &c[2], &c[3], &c[4]])
        {
            let map = EntryMap {
                row,
                column,
                rows,
                columns,
                value,
            };
            return self.map_held(term, &map, field, scope, facts);
        }
        let Some(letter) = letter else {
            return Ok(Route::no(
                "a matrix built in a way algebra does not take apart",
            ));
        };
        let Some(space) = self.sets.get(&letter).map(|s| s.set.clone()) else {
            return self.defined_held(term, field, scope, facts);
        };
        let st = self.to_term(&space);
        let Some([numbers, entries, _]) =
            applied(&st, "co").map(|c| [&c[0], &c[1], &c[2]])
        else {
            return Ok(Route::no("a letter that is no matrix"));
        };
        let own = match numbers.label() {
            Some("cr") => Field::Real,
            Some("cc") if field == Field::Complex => Field::Complex,
            Some("cc") => return Ok(Route::no("a complex matrix in a real step")),
            _ => return Ok(Route::no("a letter that is no matrix")),
        };
        let Some([rows, cols]) = applied(entries, "cxp").map(|c| [&c[0], &c[1]]) else {
            return Ok(Route::no("a letter that is no matrix"));
        };
        let domain = Domain {
            rows: self.rpn(rows),
            cols: self.rpn(cols),
        };
        let Some(proof) = self.introduced_held(term, &letter, &space, scope, facts)?
        else {
            return Ok(Route::no("a matrix letter whose let line is not in hand"));
        };
        let proof = match own {
            Field::Real => self.raised(proof, term, &domain, field, scope),
            Field::Complex => proof,
        };
        Ok(Built(Held {
            term: term.clone(),
            domain,
            field,
            form: Form::Letter,
            proof,
        }))
    }

    /// A matrix with a row and a column removed, ( I ( subMat1 ` A ) J ) of
    /// A in ( numbers ^m ( ( 1 ... M ) X. ( 1 ... N ) ) ): one row and one
    /// column fewer (`smatrcl`), from M and N in ℕ and I and J in range,
    /// a word algebra does not take apart.
    fn minor_held(
        &mut self,
        term: &Rpn,
        minor: &Minor,
        field: Field,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Held>> {
        let of = take!(self.matrix_held(&minor.of, field, scope, facts)?);
        let upper = |me: &Self, range: &Rpn| {
            let t = me.to_term(range);
            applied(&t, "co")
                .filter(|c| c[0].label() == Some("c1") && c[2].label() == Some("cfz"))
                .map(|c| me.rpn(&c[1]))
        };
        let (Some(m), Some(n)) =
            (upper(self, &of.domain.rows), upper(self, &of.domain.cols))
        else {
            return Ok(Route::no("a minor of a matrix not indexed from 1"));
        };
        let m_nat = self.membership(&m, "cn", scope, facts)?;
        let n_nat = self.membership(&n, "cn", scope, facts)?;
        let (Some(row), Some(column)) = (
            self.index_held(&minor.row, &of.domain.rows, scope, facts)?,
            self.index_held(&minor.column, &of.domain.cols, scope, facts)?,
        ) else {
            return Ok(Route::no(
                "a minor whose row or column no fact puts in range",
            ));
        };
        let named = self.b.ap("eqid", &binds! {"A" => term}, &[]);
        let proof = self.b.ap(
            "smatrcl",
            &binds! {
                "ph" => scope,
                "S" => term,
                "K" => &minor.row,
                "A" => &minor.of,
                "L" => &minor.column,
                "M" => &m,
                "N" => &n,
                "B" => t!(field.numbers()),
            },
            &[&named, &m_nat, &n_nat, &row, &column, &of.proof],
        );
        let less_one = |size: &Rpn| t!("c1", t!(size, "c1", "cmin", "co"), "cfz", "co");
        Ok(Built(Held {
            term: term.clone(),
            domain: Domain {
                rows: less_one(&m),
                cols: less_one(&n),
            },
            field,
            form: Form::Letter,
            proof,
        }))
    }

    /// A real square matrix with a column replaced by a real vector, over
    /// ℝ: of its size (`gmarepvcl`), from the matrix's membership, the
    /// vector's `let` line and the index in range. The vector is an n × 1
    /// matrix, and the term holds its column read out as a map on the rows,
    /// ( u e. rows |-> ( u b 1 ) ). A word algebra does not take apart.
    fn replaced_held(
        &mut self,
        term: &Rpn,
        replaced: &Replaced,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Held>> {
        let of = take!(self.matrix_held(&replaced.of, Field::Real, scope, facts)?);
        if of.domain.rows != of.domain.cols {
            return Ok(Route::no(
                "a column replaced in a matrix that is not square",
            ));
        }
        let rows = of.domain.rows.clone();
        let rt = self.to_term(&rows);
        let Some(n) = applied(&rt, "co")
            .filter(|c| c[0].label() == Some("c1") && c[2].label() == Some("cfz"))
            .map(|c| self.rpn(&c[1]))
        else {
            return Ok(Route::no(
                "a column replaced in a matrix not indexed from 1",
            ));
        };
        let Some(vector) = self.column_vector(&replaced.column, &rows) else {
            return Ok(Route::no(
                "a column replaced by no vector's column read out on its rows",
            ));
        };
        let column_space = t!("cr", t!(&rows, one_to_one(), "cxp"), "cmap", "co");
        let letter = self
            .names
            .iter()
            .find(|(_, r)| **r == vector)
            .map(|(k, _)| k.clone());
        let Some(letter) = letter else {
            return Ok(Route::no("a column replaced by a vector no letter names"));
        };
        let Some(held) =
            self.introduced_held(&vector, &letter, &column_space, scope, facts)?
        else {
            return Ok(Route::no("a vector whose real let line is not in hand"));
        };
        let Some(in_range) = self.index_held(&replaced.index, &rows, scope, facts)?
        else {
            return Ok(Route::no(
                "a column replaced whose number no fact puts in range",
            ));
        };
        let space = of.domain.space(Field::Real);
        let law = self.b.ap(
            "gmarepvcl",
            &binds! {"M" => &replaced.of, "C" => &vector, "K" => &replaced.index, "N" => &n, "u" => "vu"},
            &[],
        );
        let proof = self.b.ap(
            "syl3anc",
            &binds! {
                "ph" => scope,
                "ps" => t!(&replaced.of, &space, "wcel"),
                "ch" => t!(&vector, &column_space, "wcel"),
                "th" => t!(&replaced.index, &rows, "wcel"),
                "ta" => t!(term, &space, "wcel"),
            },
            &[&of.proof, &held, &in_range, &law],
        );
        Ok(Built(Held {
            term: term.clone(),
            domain: of.domain,
            field: Field::Real,
            form: Form::Letter,
            proof,
        }))
    }

    /// The vector b whose column `map` reads out on `rows`, where `map` is
    /// ( u e. rows |-> ( u b 1 ) ), as `column-replaced` builds it.
    fn column_vector(&self, map: &Rpn, rows: &Rpn) -> Option<Rpn> {
        let t = self.to_term(map);
        let [row, over, value] = applied(&t, "cmpt")? else {
            return None;
        };
        let [at, column, vector] = applied(value, "co")? else {
            return None;
        };
        let at = self.rpn(at);
        let read_at_row = at == t!(self.rpn(row), "cv");
        (self.rpn(over) == *rows && read_at_row && self.rpn(column) == t!("c1"))
            .then(|| self.rpn(vector))
    }

    /// The transpose `tpos A` of A in ( numbers ^m ( rows X. cols ) ): in
    /// ( numbers ^m ( cols X. rows ) ) (`tposmap`), a word algebra does not
    /// take apart.
    fn transpose_held(
        &mut self,
        term: &Rpn,
        of: &Rpn,
        field: Field,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Held>> {
        let of = take!(self.matrix_held(of, field, scope, facts)?);
        let domain = Domain {
            rows: of.domain.cols.clone(),
            cols: of.domain.rows.clone(),
        };
        let law = self.b.ap(
            "tposmap",
            &binds! {
                "A" => &of.term,
                "B" => t!(field.numbers()),
                "I" => &of.domain.rows,
                "J" => &of.domain.cols,
            },
            &[],
        );
        let proof = self.b.ap(
            "syl",
            &binds! {
                "ph" => scope,
                "ps" => of.membership(),
                "ch" => t!(term, domain.space(field), "wcel"),
            },
            &[&of.proof, &law],
        );
        Ok(Built(Held {
            term: term.clone(),
            domain,
            field,
            form: Form::Letter,
            proof,
        }))
    }

    /// The inverse of a square matrix A whose determinant a fact says is
    /// not 0: of A's size (`gminvcl`, from `matunit`), a word algebra does
    /// not take apart.
    fn inverse_held(
        &mut self,
        term: &Rpn,
        inverse: &Inverse,
        field: Field,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Held>> {
        let of = take!(self.matrix_held(&inverse.of, field, scope, facts)?);
        let m = &inverse.size;
        if of.domain.rows != *m || of.domain.cols != *m {
            return Ok(Route::no("an inverse of a matrix of another size"));
        }
        let determinant = t!(&of.term, m, field.ring(), "cmdat", "co", "cfv");
        let Some(nonzero) = self.held(facts, &t!(&determinant, "cc0", "wne"), scope)?
        else {
            return Ok(Route::no(
                "an inverse whose determinant no fact says is not 0",
            ));
        };
        let fin = take!(self.finite_range(m, scope)?);
        let proof = self.b.ap(
            &field.lemma("gminvcl"),
            &binds! {"ph" => scope, "M" => m, "X" => &of.term},
            &[&fin, &of.proof, &nonzero],
        );
        Ok(Built(Held {
            term: term.clone(),
            domain: of.domain,
            field,
            form: Form::Letter,
            proof,
        }))
    }

    /// A map of two arguments on finite sets, `( x e. A , y e. S |-> F )`,
    /// held as a matrix whose entries are F, a word algebra does not take
    /// apart: F in the field's numbers where x is in A and y in S
    /// (`gmmpocl`).
    fn map_held(
        &mut self,
        term: &Rpn,
        map: &EntryMap,
        field: Field,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Held>> {
        // The lemma keeps its letters out of the scope. Where the scope
        // spells one, as the define's own equation does, the map is held
        // over letters nothing holds and renamed back, as a sum's is
        // (`sigma_held`).
        let t = self.to_term(term);
        let spelt = [map.row, map.column]
            .iter()
            .any(|l| self.rpn(l).alone().is_some_and(|l| scope.has(l)));
        if spelt {
            let (Some(row), Some(column)) = (map.row.variable(), map.column.variable())
            else {
                return Ok(Route::no("a map's argument is no letter"));
            };
            let letters = [Symbol::of(row), Symbol::of(column)];
            let Some(put) = self.unheld_for(letters, &[&self.to_term(scope), &t])
            else {
                return Ok(Route::no("no letter is left to map over"));
            };
            let moved = self.rpn(&t.substitute(&put));
            let held = take!(self.matrix_held(&moved, field, scope, facts)?);
            let space = held.domain.space(field);
            let said = t!(&moved, &space, "wcel");
            let want = t!(term, &space, "wcel");
            let Some(across) = self.renaming_apart(&said, &want)? else {
                return Ok(Route::no("the map does not rename back"));
            };
            let turned = pf!(self.b; t!(&said, &want, "wb"), scope, across, "a1i");
            let proof = pf!(self.b; scope, said, want, held.proof, turned, "mpbid");
            return Ok(Built(Held {
                term: term.clone(),
                proof,
                ..held
            }));
        }
        let rows = self.rpn(map.rows);
        let columns = self.rpn(map.columns);
        let value = self.rpn(map.value);
        let fin_rows = take!(self.finite_range(&rows, scope)?);
        let fin_columns = take!(self.finite_range(&columns, scope)?);
        let each = self.frames_kept(|me| {
            let (row, row_facts) = me.fixed(scope, facts, map.row, map.rows)?;
            let (inner, lifted) =
                me.fixed(&row, &row_facts, map.column, map.columns)?;
            me.membership(&value, field.numbers(), &inner, &lifted)
        })?;
        let proof = self.b.ap(
            &field.lemma("gmmpocl"),
            &binds! {
                "ph" => scope,
                "A" => &rows,
                "S" => &columns,
                "x" => self.rpn(map.row),
                "y" => self.rpn(map.column),
                "F" => &value
            },
            &[&fin_rows, &fin_columns, &each],
        );
        Ok(Built(Held {
            term: term.clone(),
            domain: Domain {
                rows,
                cols: columns,
            },
            field,
            form: Form::Letter,
            proof,
        }))
    }

    /// A sum of square matrices, `( ( M Mat ring ) gsum ( i e. A |-> X ) )`,
    /// held as a word of its own, which algebra does not take apart: each
    /// term held where i is in A (`gmsigmacl`).
    fn sigma_held(
        &mut self,
        term: &Rpn,
        ring: &Rpn,
        map: &Rpn,
        field: Field,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Held>> {
        let rt = self.to_term(ring);
        let Some([m, over, _]) = applied(&rt, "co").map(|c| [&c[0], &c[1], &c[2]])
        else {
            return Ok(Route::no(
                "a sum in something other than a ring of matrices",
            ));
        };
        if field == Field::Complex && over.label() == Some(Field::Real.ring()) {
            return self.raised_held(term, scope, facts);
        }
        if field == Field::Real && over.label() == Some(Field::Complex.ring()) {
            let twin = t!(over_reals(ring), map, "cgsu", "co");
            return self.lowered_held(term, &twin, scope, facts);
        }
        if over.label() != Some(field.ring()) {
            return Ok(Route::no("a sum of matrices over another field"));
        }
        let mt = self.to_term(map);
        let Some([index, range, summand]) =
            applied(&mt, "cmpt").map(|c| [&c[0], &c[1], &c[2]])
        else {
            return Ok(Route::no("a sum of matrices of no map"));
        };
        // The lemma keeps its index out of the scope. Where the scope spells
        // it, as a cited line summing over the same letter does, the sum is
        // held over a letter nothing holds and renamed back, as a sum of
        // numbers is (`summed_terms`).
        let letter = self.rpn(index);
        let t = self.to_term(term);
        if letter.alone().is_some_and(|l| scope.has(l)) {
            let Some(name) = index.variable() else {
                return Ok(Route::no("a sum's index is no letter"));
            };
            let Some(fresh) = self.unheld(&[&self.to_term(scope), &t]) else {
                return Ok(Route::no("no letter is left to sum over"));
            };
            let mut put = IndexMap::new();
            put.insert(Symbol::of(name), fresh);
            let moved = self.rpn(&t.substitute(&put));
            let held = take!(self.matrix_held(&moved, field, scope, facts)?);
            let space = held.domain.space(field);
            let said = t!(&moved, &space, "wcel");
            let want = t!(term, &space, "wcel");
            let Some(across) = self.renaming_apart(&said, &want)? else {
                return Ok(Route::no("the sum does not rename back"));
            };
            let turned = pf!(self.b; t!(&said, &want, "wb"), scope, across, "a1i");
            let proof = pf!(self.b; scope, said, want, held.proof, turned, "mpbid");
            return Ok(Built(Held {
                term: term.clone(),
                proof,
                ..held
            }));
        }
        let m = self.rpn(m);
        let range_rpn = self.rpn(range);
        let summand_rpn = self.rpn(summand);
        let fin_m = take!(self.finite_range(&m, scope)?);
        let fin_a = take!(self.finite_range(&range_rpn, scope)?);
        let each = take!(self.frames_kept(|me| {
            let (inner, lifted) = me.fixed(scope, facts, index, range)?;
            let held = take!(me.matrix_held(&summand_rpn, field, &inner, &lifted)?);
            Ok(Built(held.proof))
        })?);
        let proof = self.b.ap(
            &field.lemma("gmsigmacl"),
            &binds! {"ph" => scope, "M" => &m, "A" => &range_rpn, "i" => self.rpn(index), "S" => &summand_rpn},
            &[&fin_m, &fin_a, &each],
        );
        Ok(Built(Held {
            term: term.clone(),
            domain: Domain {
                rows: m.clone(),
                cols: m,
            },
            field,
            form: Form::Letter,
            proof,
        }))
    }

    /// `if ( condition , value , otherwise )`, a define by cases read out,
    /// held as a word of its own where both values are held at one size:
    /// the value under its condition, which may be what puts it there, B(k)
    /// where k is in B's domain, and the other under its denial
    /// (`ifclda`).
    fn cases_held(
        &mut self,
        term: &Rpn,
        cases: &Cases,
        field: Field,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Held>> {
        let Cases {
            condition,
            value,
            otherwise,
        } = cases;
        let denied = t!(condition, "wn");
        let held = self.frames_kept(|me| {
            let (inner, lifted) = me.widen(scope, facts, condition, None);
            me.matrix_held(value, field, &inner, &lifted)
        })?;
        let held = take!(held);
        let other = self.frames_kept(|me| {
            let (inner, lifted) = me.widen(scope, facts, &denied, None);
            me.matrix_held(otherwise, field, &inner, &lifted)
        })?;
        let other = take!(other);
        if held.domain != other.domain {
            return Ok(Route::no("a matrix by cases of two sizes"));
        }
        let proof = self.b.ap(
            "ifclda",
            &binds! {"ph" => scope, "ps" => condition, "A" => value, "B" => otherwise,
            "C" => held.domain.space(field)},
            &[&held.proof, &other.proof],
        );
        Ok(Built(Held {
            term: term.clone(),
            domain: held.domain,
            field,
            form: Form::Letter,
            proof,
        }))
    }

    /// ( scope -> term e. ( numbers ^m ( rows X. cols ) ) ) for a matrix
    /// term built from others, which `membership` claims of a set of
    /// matrices (`METHODS.md`): held by the engine in the set's field, at
    /// the set's size.
    pub(in crate::metamath) fn matrix_member(
        &mut self,
        term: &Rpn,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let field = match self
            .to_term(system)
            .children()
            .first()
            .and_then(Term::label)
        {
            Some("cc") => Field::Complex,
            Some("cr") => Field::Real,
            _ => return Ok(Route::no("a set of matrices over neither ℝ nor ℂ")),
        };
        let held = take!(self.matrix_held(term, field, scope, facts)?);
        if held.membership() != t!(term, system, "wcel") {
            return Ok(Route::no("a matrix held at a size other than its set's"));
        }
        Ok(Built(held.proof))
    }

    /// A matrix term held in the set of matrices of its own size and its
    /// entries' numbers, `numbers` RR or CC: what an entry of a matrix
    /// built from others, (t·P − Q)(x, y) or B(k)(x, y), is a value of
    /// (`Shown::Entry`). Declined where the engine does not hold the term.
    pub(in crate::metamath) fn matrix_in_space(
        &mut self,
        term: &Rpn,
        numbers: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<SpaceHeld>> {
        let field = match self.to_term(numbers).label() {
            Some("cc") => Field::Complex,
            Some("cr") => Field::Real,
            _ => return Ok(Route::no("a matrix over neither ℝ nor ℂ")),
        };
        let held = take!(self.matrix_held(term, field, scope, facts)?);
        Ok(Built(SpaceHeld {
            space: held.domain.space(field),
            proof: held.proof,
        }))
    }

    /// ( scope -> sum_ u e. rows ( u M u ) e. numbers ) for a square matrix
    /// term the engine holds with entries in `numbers`, RR or CC: its trace,
    /// a finite sum of its diagonal entries (`gmtrcl`, `gmctrcl`).
    pub(in crate::metamath) fn trace_in_numbers(
        &mut self,
        matrix: &Rpn,
        numbers: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let field = match self.to_term(numbers).label() {
            Some("cc") => Field::Complex,
            Some("cr") => Field::Real,
            _ => return Ok(Route::no("a trace in neither ℝ nor ℂ")),
        };
        let held = take!(self.matrix_held(matrix, field, scope, facts)?);
        let m = &held.domain.rows;
        if held.domain.cols != *m {
            return Ok(Route::no("a trace of a matrix that is not square"));
        }
        let fin = take!(self.finite_range(m, scope)?);
        // The lemma holds outside any context, as the trace binds a letter
        // the scope may hold, and the step's two facts give its antecedent.
        let closed = self.b.ap(
            &field.lemma("gmtrcl"),
            &binds! {"M" => m, "X" => &held.term},
            &[],
        );
        let finite = t!(m, "cfn", "wcel");
        let within = t!(held.term, held.domain.space(field), "wcel");
        let traced = t!(
            m,
            t!(t!("vu", "cv"), t!("vu", "cv"), held.term, "co"),
            "vu",
            "csu"
        );
        let said = t!(traced, numbers, "wcel");
        Ok(Built(self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => &finite, "ch" => &within, "th" => &said},
            &[&fin, &held.proof, &closed],
        )))
    }

    /// Whether the engine holds `term` itself: anything but a value of a
    /// function the page names, B(k), which the engine asks of the number
    /// procedure (`value_held`), and so cannot be handed it in turn.
    pub(in crate::metamath) fn engine_takes(&self, term: &Rpn) -> bool {
        let t = self.to_term(term);
        match applied(&t, "cfv").map(|c| self.rpn(&c[1])) {
            Some(f) => !self.names.values().any(|r| *r == f),
            None => true,
        }
    }

    /// Whether `system` is a set of matrices, `( numbers ^m ( rows X. cols
    /// ) )`, that the engine holds a term built from matrices in.
    pub(in crate::metamath) fn holds_matrices(&self, system: &Rpn) -> bool {
        let s = self.to_term(system);
        applied(&s, "co").is_some_and(|c| {
            c[2].label() == Some("cmap")
                && matches!(c[0].label(), Some("cc" | "cr"))
                && applied(&c[1], "cxp").is_some()
        })
    }

    /// A value of a function the page types into a set of matrices,
    /// `B(k)` of `B : {0, …, n} → the n × n matrices over ℂ`, held as a
    /// word of its own at the size the checker records its values have
    /// (`Shapes::values`).
    fn value_held(
        &mut self,
        term: &Rpn,
        function: &str,
        field: Field,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Held>> {
        let Some(Shape {
            rows,
            columns,
            entries,
        }) = self.checked.shapes.values.get(function).cloned()
        else {
            return Ok(Route::no("a value of a function into no set of matrices"));
        };
        let own = match (entries, field) {
            (Entries::Real, _) => Field::Real,
            (Entries::Complex, Field::Complex) => Field::Complex,
            (Entries::Complex, Field::Real) => {
                return Ok(Route::no("a complex matrix in a real step"))
            }
        };
        let domain = Domain {
            rows: t!("c1", self.term(&rows)?, "cfz", "co"),
            cols: t!("c1", self.term(&columns)?, "cfz", "co"),
        };
        // A function's value is a matrix by the lines the step names, as
        // the checker's rule reads them (`matrix_membership::value_held`):
        // a line saying so; one typing the function, read at the point, B(k)
        // of B : {0, …, n} → the n × n matrices over ℂ or F(k − 1) of `for
        // all k ∈ ℤ, F(k) ∈ …`; or a cited equation putting it beside a
        // matrix, G(k) of G(k) = t^k·F(k − 1) (`beside_held`).
        // A function whose values are real matrices may be typed into the
        // complex ones, E : {0, …, n − 1} → the n × n matrices over ℂ with
        // E(k) the identity, and a line saying E(k) is a complex matrix
        // holds it in a complex step as it stands.
        let space = domain.space(own);
        let claim = t!(term, &space, "wcel");
        let stated = match self.held(facts, &claim, scope)? {
            Some(p) => Some(p),
            None if own == Field::Real && field == Field::Complex => {
                let wide = t!(term, domain.space(field), "wcel");
                match self.held(facts, &wide, scope)? {
                    Some(p) => {
                        return Ok(Built(Held {
                            term: term.clone(),
                            domain,
                            field,
                            form: Form::Letter,
                            proof: p,
                        }))
                    }
                    None => None,
                }
            }
            None => None,
        };
        let proof = match stated {
            Some(p) => p,
            None => match self.function_value(term, &space, scope, facts)? {
                Some(valued) => valued,
                None => take!(self.beside_held(term, own, &space, scope, facts)?),
            },
        };
        let proof = match own {
            Field::Real => self.raised(proof, term, &domain, field, scope),
            Field::Complex => proof,
        };
        Ok(Built(Held {
            term: term.clone(),
            domain,
            field,
            form: Form::Letter,
            proof,
        }))
    }

    /// The zero matrix with `rows` and `cols`, ( ( rows X. cols ) X. { 0 } ),
    /// in its set (`gmzerocl`).
    fn zero_held(
        &mut self,
        rows: &Rpn,
        cols: &Rpn,
        field: Field,
        scope: &Rpn,
    ) -> Checked<Route<Held>> {
        let domain = Domain {
            rows: rows.clone(),
            cols: cols.clone(),
        };
        let fin = take!(self.finite_range(&domain.set(), scope)?);
        let proof = self.b.ap(
            &field.lemma("gmzerocl"),
            &binds! {"ph" => scope, "A" => domain.set()},
            &[&fin],
        );
        Ok(Built(Held {
            term: t!(domain.set(), t!("cc0", "csn"), "cxp"),
            domain,
            field,
            form: Form::Zero,
            proof,
        }))
    }

    /// ( scope -> term e. space ) by a cited equation putting `term` beside
    /// a matrix of that space, G(k) of G(k) = t^k·F(k − 1): the other side
    /// held, with the equation set aside so that t = u and u = t end, and
    /// carried to `term` (`eqeltrd`, `eqeltrrd`). Declined where no such
    /// equation is in hand.
    fn beside_held(
        &mut self,
        term: &Rpn,
        field: Field,
        space: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        for (equation, proof) in facts.entries() {
            let e = self.to_term(&equation);
            let (Some("wceq"), [left, right]) = (e.label(), e.children()) else {
                continue;
            };
            let (left, right) = (self.rpn(left), self.rpn(right));
            let (other, lemma) = if left == *term {
                (right, "eqeltrd")
            } else if right == *term {
                (left, "eqeltrrd")
            } else {
                continue;
            };
            let rest = facts.filtered(|k, _| *k != equation);
            let Built(held) = self.matrix_held(&other, field, scope, &rest)? else {
                continue;
            };
            if held.domain.space(field) != *space {
                continue;
            }
            let (a, b) = match lemma {
                "eqeltrd" => (term, &other),
                _ => (&other, term),
            };
            return Ok(Built(self.b.ap(
                lemma,
                &binds! {"ph" => scope, "A" => a, "B" => b, "C" => space},
                &[&proof, &held.proof],
            )));
        }
        Ok(Route::no(
            "no cited equation puts the value beside a matrix",
        ))
    }

    /// A matrix letter a define names rather than a let line, held by the
    /// define's equation in the scope: O of `let O = the n × n zero
    /// matrix`, or E of `let E(x, y) = …, for x ∈ {1, …, n}, y ∈ {1, …,
    /// m}`, E = ( x e. A , y e. S |-> F ). What the equation says it is,
    /// held as a matrix, is carried to the letter (`eqeltrd`). Declined
    /// where the scope holds no such equation.
    fn defined_held(
        &mut self,
        term: &Rpn,
        field: Field,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Held>> {
        let conjuncts = Facts::new();
        let whole = pf!(self.b; scope, "id");
        self.know_conjuncts(&conjuncts, scope, &whole, scope);
        let equation = conjuncts.entries().into_iter().find(|(claim, _)| {
            let c = self.to_term(claim);
            c.label() == Some("wceq") && self.rpn(&c.children()[0]) == *term
        });
        let Some((claim, named)) = equation else {
            return Ok(Route::no(
                "a matrix letter with neither a let line nor a define's equation in scope",
            ));
        };
        let map = self.rpn(&self.to_term(&claim).children()[1]);
        let held = take!(self.matrix_held(&map, field, scope, facts)?);
        let space = held.domain.space(field);
        let proof = self.b.ap(
            "eqeltrd",
            &binds! {"ph" => scope, "A" => term, "B" => &map, "C" => &space},
            &[&named, &held.proof],
        );
        Ok(Built(Held {
            term: term.clone(),
            domain: held.domain,
            field,
            form: Form::Letter,
            proof,
        }))
    }

    /// ( scope -> term e. ( numbers ^m domain ) ) in `field`, from the same
    /// over the reals: unchanged in a real step, and by `gmcress` in a
    /// complex one, a real number being a complex one.
    fn raised(
        &self,
        real: Proof,
        term: &Rpn,
        domain: &Domain,
        field: Field,
        scope: &Rpn,
    ) -> Proof {
        match field {
            Field::Real => real,
            Field::Complex => self.b.ap(
                "gmcress",
                &binds! {"ph" => scope, "X" => term, "A" => domain.set()},
                &[&real],
            ),
        }
    }

    /// A matrix the page builds over ℝ, R·R or adj(R), in a complex step:
    /// held over ℝ and raised, a word of its own as a letter is, since its
    /// operations are the real ring's and not the step's.
    fn raised_held(
        &mut self,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Held>> {
        let real = take!(self.matrix_held(term, Field::Real, scope, facts)?);
        let proof = self.raised(real.proof, term, &real.domain, Field::Complex, scope);
        Ok(Built(Held {
            term: term.clone(),
            domain: real.domain,
            field: Field::Complex,
            form: Form::Letter,
            proof,
        }))
    }

    /// A matrix built over ℂ, as the build writes every operation, held in
    /// the real matrices: `twin`, the same term with its head written over
    /// ℝ, held over ℝ by the real ring's closure law, and carried to `term`
    /// by the rule of `rules::STANDARD` saying the two are one where the
    /// matrices are real.
    fn lowered_held(
        &mut self,
        term: &Rpn,
        twin: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Held>> {
        let real = take!(self.matrix_held(twin, Field::Real, scope, facts)?);
        let Some((body, alike)) =
            self.asking_rule(&self.to_term(twin), scope, facts)?
        else {
            return Ok(Route::no(
                "no rule writes the real ring's term over ℂ where its matrices are real",
            ));
        };
        if self.rpn(&body) != *term {
            return Ok(Route::no(
                "the rule writes the real ring's term over ℂ otherwise",
            ));
        }
        let space = real.domain.space(Field::Real);
        let proof = self.b.ap(
            "eqeltrrd",
            &binds! {"ph" => scope, "A" => twin, "B" => term, "C" => &space},
            &[&alike, &real.proof],
        );
        Ok(Built(Held {
            term: term.clone(),
            domain: real.domain,
            field: Field::Real,
            form: Form::Letter,
            proof,
        }))
    }

    fn sum_held(&self, a: &Held, b: &Held, scope: &Rpn) -> Checked<Route<Held>> {
        self.pointwise_held("gmofaddcl", "caddc", a, b, scope)
    }

    fn difference_held(&self, a: &Held, b: &Held, scope: &Rpn) -> Checked<Route<Held>> {
        self.pointwise_held("gmofsubcl", "cmin", a, b, scope)
    }

    /// a + b or a − b, entry by entry, held by `label`.
    fn pointwise_held(
        &self,
        label: &str,
        op: &str,
        a: &Held,
        b: &Held,
        scope: &Rpn,
    ) -> Checked<Route<Held>> {
        if a.domain != b.domain {
            return Ok(Route::no("matrices of two sizes added"));
        }
        let fin = take!(self.finite_range(&a.domain.set(), scope)?);
        let proof = self.b.ap(
            &a.field.lemma(label),
            &binds! {"ph" => scope, "A" => a.domain.set(), "X" => &a.term, "Y" => &b.term},
            &[&fin, &a.proof, &b.proof],
        );
        let form = match op {
            "caddc" => Form::Sum(Box::new(a.clone()), Box::new(b.clone())),
            _ => Form::Difference(Box::new(a.clone()), Box::new(b.clone())),
        };
        Ok(Built(Held {
            term: t!(&a.term, &b.term, op, "cof", "co"),
            domain: a.domain.clone(),
            field: a.field,
            form,
            proof,
        }))
    }

    fn scaled_held(&self, c: Scalar, of: &Held, scope: &Rpn) -> Checked<Route<Held>> {
        let set = of.domain.set();
        let fin = take!(self.finite_range(&set, scope)?);
        let proof = self.b.ap(
            &of.field.lemma("gmofmulcl"),
            &binds! {"ph" => scope, "A" => &set, "C" => &c.number, "Y" => &of.term},
            &[&fin, &c.member, &of.proof],
        );
        Ok(Built(Held {
            term: t!(
                constant(&of.domain, &c.number),
                &of.term,
                "cmul",
                "cof",
                "co"
            ),
            domain: of.domain.clone(),
            field: of.field,
            form: Form::Scaled(Box::new(c), Box::new(of.clone())),
            proof,
        }))
    }

    fn product_held(&self, a: &Held, b: &Held, scope: &Rpn) -> Checked<Route<Held>> {
        if a.domain.cols != b.domain.rows {
            return Ok(Route::no("matrices whose sizes do not fit multiplied"));
        }
        let (m, n, o) = (&a.domain.rows, &a.domain.cols, &b.domain.cols);
        let fm = take!(self.finite_range(m, scope)?);
        let fnn = take!(self.finite_range(n, scope)?);
        let fo = take!(self.finite_range(o, scope)?);
        let proof = self.b.ap(
            &a.field.lemma("gmamuclr"),
            &binds! {"ph" => scope, "M" => m, "N" => n, "O" => o, "X" => &a.term, "Y" => &b.term},
            &[&fm, &fnn, &fo, &a.proof, &b.proof],
        );
        Ok(Built(Held {
            term: t!(&a.term, &b.term, product_of(a.field, m, n, o), "co"),
            domain: Domain {
                rows: m.clone(),
                cols: o.clone(),
            },
            field: a.field,
            form: Form::Product(Box::new(a.clone()), Box::new(b.clone())),
            proof,
        }))
    }

    fn power_held(&self, k: u32, of: &Held, scope: &Rpn) -> Checked<Route<Held>> {
        if of.domain.rows != of.domain.cols {
            return Ok(Route::no("a power of a matrix that is not square"));
        }
        let m = &of.domain.rows;
        let fin = take!(self.finite_range(m, scope)?);
        let exponent = numerals::spell(k);
        let natural = self.b.ap(
            "a1i",
            &binds! {"ph" => t!(&exponent, "cn0", "wcel"), "ps" => scope},
            &[&numerals::nn0(&self.b, k)],
        );
        let proof = self.b.ap(
            &of.field.lemma("gmpowcl"),
            &binds! {"ph" => scope, "M" => m, "K" => &exponent, "X" => &of.term},
            &[&fin, &natural, &of.proof],
        );
        Ok(Built(Held {
            term: t!(&exponent, &of.term, power_of(of.field, m), "co"),
            domain: of.domain.clone(),
            field: of.field,
            form: Form::Power(k, Box::new(of.clone())),
            proof,
        }))
    }

    /// A square matrix to a power that is no numeral, A^k, held as a word
    /// of its own: its exponent in ℕ₀ as the page's lines show it.
    fn power_word(
        &mut self,
        exponent: &Rpn,
        of: &Held,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Held>> {
        if of.domain.rows != of.domain.cols {
            return Ok(Route::no("a power of a matrix that is not square"));
        }
        let m = &of.domain.rows;
        let fin = take!(self.finite_range(m, scope)?);
        let natural = self.membership(exponent, "cn0", scope, facts)?;
        let proof = self.b.ap(
            &of.field.lemma("gmpowcl"),
            &binds! {"ph" => scope, "M" => m, "K" => exponent, "X" => &of.term},
            &[&fin, &natural, &of.proof],
        );
        Ok(Built(Held {
            term: t!(exponent, &of.term, power_of(of.field, m), "co"),
            domain: of.domain.clone(),
            field: of.field,
            form: Form::Letter,
            proof,
        }))
    }

    /// ( scope -> h = h ).
    fn unchanged(&self, h: &Held, scope: &Rpn) -> Rewritten {
        Rewritten {
            to: h.clone(),
            proof: self
                .b
                .ap("eqidd", &binds! {"ph" => scope, "A" => &h.term}, &[]),
        }
    }

    /// ( scope -> a = c ) from ( scope -> a = b ) and ( scope -> b = c ).
    fn then(
        &self,
        a: &Rpn,
        first: Rewritten,
        second: Rewritten,
        scope: &Rpn,
    ) -> Rewritten {
        let proof = self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => a, "B" => &first.to.term, "C" => &second.to.term},
            &[&first.proof, &second.proof],
        );
        Rewritten {
            to: second.to,
            proof,
        }
    }

    /// A matrix multiplied out: every product of sums distributed, every
    /// number taken out of a product, every power written as products, and
    /// every product of words associated to the right.
    fn expanded(
        &mut self,
        h: &Held,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Rewritten>> {
        match &h.form {
            Form::Letter | Form::Identity | Form::Zero => {
                Ok(Built(self.unchanged(h, scope)))
            }
            Form::Sum(a, b) | Form::Difference(a, b) => {
                let op = match h.form {
                    Form::Sum(..) => "caddc",
                    _ => "cmin",
                };
                let ra = take!(self.expanded(a, scope, facts)?);
                let rb = take!(self.expanded(b, scope, facts)?);
                let to = take!(self.pointwise_held(
                    if op == "caddc" {
                        "gmofaddcl"
                    } else {
                        "gmofsubcl"
                    },
                    op,
                    &ra.to,
                    &rb.to,
                    scope,
                )?);
                let proof = self.b.ap(
                    "oveq12d",
                    &binds! {"ph" => scope, "A" => &a.term, "B" => &ra.to.term, "C" => &b.term, "D" => &rb.to.term, "F" => t!(op, "cof")},
                    &[&ra.proof, &rb.proof],
                );
                Ok(Built(Rewritten { to, proof }))
            }
            Form::Scaled(c, of) => {
                let r = take!(self.expanded(of, scope, facts)?);
                let to = take!(self.scaled_held((**c).clone(), &r.to, scope)?);
                let proof = self.b.ap(
                    "oveq2d",
                    &binds! {"ph" => scope, "A" => &of.term, "B" => &r.to.term, "C" => constant(&of.domain, &c.number), "F" => t!("cmul", "cof")},
                    &[&r.proof],
                );
                Ok(Built(Rewritten { to, proof }))
            }
            Form::Product(a, b) => {
                let ra = take!(self.expanded(a, scope, facts)?);
                let rb = take!(self.expanded(b, scope, facts)?);
                let op =
                    product_of(h.field, &a.domain.rows, &a.domain.cols, &b.domain.cols);
                let inner = take!(self.product_held(&ra.to, &rb.to, scope)?);
                let parts = self.b.ap(
                    "oveq12d",
                    &binds! {"ph" => scope, "A" => &a.term, "B" => &ra.to.term, "C" => &b.term, "D" => &rb.to.term, "F" => &op},
                    &[&ra.proof, &rb.proof],
                );
                let first = Rewritten {
                    to: inner.clone(),
                    proof: parts,
                };
                let second = take!(self.multiplied(&ra.to, &rb.to, scope)?);
                Ok(Built(self.then(&h.term, first, second, scope)))
            }
            Form::Power(k, of) => {
                let m = &of.domain.rows;
                let fin = take!(self.finite_range(m, scope)?);
                if *k == 0 {
                    let proof = self.b.ap(
                        &of.field.lemma("gmpow0"),
                        &binds! {"ph" => scope, "M" => m, "X" => &of.term},
                        &[&fin, &of.proof],
                    );
                    let unit = identity_of(m);
                    let to = take!(self.matrix_held(&unit, of.field, scope, facts)?);
                    return Ok(Built(Rewritten { to, proof }));
                }
                let below = take!(self.power_held(k - 1, of, scope)?);
                let product = take!(self.product_held(&below, of, scope)?);
                let lower = numerals::spell(k - 1);
                let natural = self.b.ap(
                    "a1i",
                    &binds! {"ph" => t!(&lower, "cn0", "wcel"), "ps" => scope},
                    &[&numerals::nn0(&self.b, k - 1)],
                );
                let next = self.b.ap(
                    &of.field.lemma("gmpowp1"),
                    &binds! {"ph" => scope, "M" => m, "K" => &lower, "X" => &of.term},
                    &[&fin, &natural, &of.proof],
                );
                let successor = t!(&lower, "c1", "caddc", "co");
                let exponent = numerals::spell(*k);
                let counted = self.b.ap(
                    "a1i",
                    &binds! {"ph" => t!(&successor, &exponent, "wceq"), "ps" => scope},
                    &[&self.b.step(&format!("{}p1e{}", k - 1, k))],
                );
                let renamed = self.b.ap(
                    "oveq1d",
                    &binds! {"ph" => scope, "A" => &successor, "B" => &exponent, "C" => &of.term, "F" => power_of(of.field, m)},
                    &[&counted],
                );
                let proof = self.b.ap(
                    "eqtr3d",
                    &binds! {"ph" => scope, "A" => t!(&successor, &of.term, power_of(of.field, m), "co"), "B" => &h.term, "C" => &product.term},
                    &[&renamed, &next],
                );
                let first = Rewritten {
                    to: product.clone(),
                    proof,
                };
                let second = take!(self.expanded(&product, scope, facts)?);
                Ok(Built(self.then(&h.term, first, second, scope)))
            }
        }
    }

    /// p · q for p and q multiplied out, multiplied out in turn: a sum on
    /// either side distributed (`gmamudi`, `gmamudir`), a difference first
    /// written as a sum (`gmofsubneg`), a number taken out (`gmamuvs1`,
    /// `gmamuvs2`), the identity dropped (`gmamulid`, `gmamurid`), and a
    /// product on the left associated to the right (`gmamuass`).
    fn multiplied(
        &mut self,
        p: &Held,
        q: &Held,
        scope: &Rpn,
    ) -> Checked<Route<Rewritten>> {
        let whole = take!(self.product_held(p, q, scope)?);
        let (m, n, o) = (&p.domain.rows, &p.domain.cols, &q.domain.cols);
        let field = p.field;
        let op = product_of(field, m, n, o);
        let fm = take!(self.finite_range(m, scope)?);
        let fnn = take!(self.finite_range(n, scope)?);
        let fo = take!(self.finite_range(o, scope)?);
        let sizes = binds! {"ph" => scope, "M" => m, "N" => n, "O" => o};
        match (&p.form, &q.form) {
            (_, Form::Sum(u, v)) => {
                let mut binds = sizes.clone();
                binds.extend(binds! {"X" => &p.term, "Y" => &u.term, "Z" => &v.term});
                let law = self.b.ap(
                    &field.lemma("gmamudir"),
                    &binds,
                    &[&fm, &fnn, &fo, &p.proof, &u.proof, &v.proof],
                );
                let pu = take!(self.product_held(p, u, scope)?);
                let pv = take!(self.product_held(p, v, scope)?);
                let spread = take!(self.sum_held(&pu, &pv, scope)?);
                let first = Rewritten {
                    to: spread,
                    proof: law,
                };
                let second = take!(self.sum_multiplied(p, u, p, v, scope)?);
                Ok(Built(self.then(&whole.term, first, second, scope)))
            }
            (Form::Sum(u, v), _) => {
                let mut binds = sizes.clone();
                binds.extend(binds! {"X" => &u.term, "Y" => &v.term, "Z" => &q.term});
                let law = self.b.ap(
                    &field.lemma("gmamudi"),
                    &binds,
                    &[&fm, &fnn, &fo, &u.proof, &v.proof, &q.proof],
                );
                let uq = take!(self.product_held(u, q, scope)?);
                let vq = take!(self.product_held(v, q, scope)?);
                let spread = take!(self.sum_held(&uq, &vq, scope)?);
                let first = Rewritten {
                    to: spread,
                    proof: law,
                };
                let second = take!(self.sum_multiplied(u, q, v, q, scope)?);
                Ok(Built(self.then(&whole.term, first, second, scope)))
            }
            (_, Form::Difference(u, v)) => {
                let summed = take!(self.as_sum(q, u, v, scope)?);
                let moved = self.b.ap(
                    "oveq2d",
                    &binds! {"ph" => scope, "A" => &q.term, "B" => &summed.to.term, "C" => &p.term, "F" => &op},
                    &[&summed.proof],
                );
                let to = take!(self.product_held(p, &summed.to, scope)?);
                let first = Rewritten { to, proof: moved };
                let second = take!(self.multiplied(p, &summed.to, scope)?);
                Ok(Built(self.then(&whole.term, first, second, scope)))
            }
            (Form::Difference(u, v), _) => {
                let summed = take!(self.as_sum(p, u, v, scope)?);
                let moved = self.b.ap(
                    "oveq1d",
                    &binds! {"ph" => scope, "A" => &p.term, "B" => &summed.to.term, "C" => &q.term, "F" => &op},
                    &[&summed.proof],
                );
                let to = take!(self.product_held(&summed.to, q, scope)?);
                let first = Rewritten { to, proof: moved };
                let second = take!(self.multiplied(&summed.to, q, scope)?);
                Ok(Built(self.then(&whole.term, first, second, scope)))
            }
            (_, Form::Scaled(c, u)) => {
                let mut binds = sizes.clone();
                binds.extend(binds! {"X" => &p.term, "C" => &c.number, "Z" => &u.term});
                let law = self.b.ap(
                    &field.lemma("gmamuvs2"),
                    &binds,
                    &[&fm, &fnn, &fo, &p.proof, &c.member, &u.proof],
                );
                self.scaled_multiplied(&whole, law, c, p, u, scope)
            }
            (Form::Scaled(c, u), _) => {
                let mut binds = sizes.clone();
                binds.extend(binds! {"C" => &c.number, "Y" => &u.term, "Z" => &q.term});
                let law = self.b.ap(
                    &field.lemma("gmamuvs1"),
                    &binds,
                    &[&fm, &fnn, &fo, &c.member, &u.proof, &q.proof],
                );
                self.scaled_multiplied(&whole, law, c, u, q, scope)
            }
            (_, Form::Identity) => {
                let proof = self.b.ap(
                    &field.lemma("gmamurid"),
                    &binds! {"ph" => scope, "M" => m, "N" => n, "X" => &p.term},
                    &[&fm, &fnn, &p.proof],
                );
                Ok(Built(Rewritten {
                    to: p.clone(),
                    proof,
                }))
            }
            (Form::Identity, _) => {
                let proof = self.b.ap(
                    &field.lemma("gmamulid"),
                    &binds! {"ph" => scope, "M" => m, "N" => o, "X" => &q.term},
                    &[&fm, &fo, &q.proof],
                );
                Ok(Built(Rewritten {
                    to: q.clone(),
                    proof,
                }))
            }
            (_, Form::Zero) => {
                let mut binds = sizes.clone();
                binds.extend(binds! {"X" => &p.term});
                let law = self.b.ap(
                    &field.lemma("gmamurz"),
                    &binds,
                    &[&fm, &fnn, &fo, &p.proof],
                );
                let to = take!(self.zero_held(m, o, field, scope)?);
                Ok(Built(Rewritten { to, proof: law }))
            }
            (Form::Zero, _) => {
                let mut binds = sizes.clone();
                binds.extend(binds! {"Z" => &q.term});
                let law = self.b.ap(
                    &field.lemma("gmamulz"),
                    &binds,
                    &[&fm, &fnn, &fo, &q.proof],
                );
                let to = take!(self.zero_held(m, o, field, scope)?);
                Ok(Built(Rewritten { to, proof: law }))
            }
            (Form::Power(..), _) | (_, Form::Power(..)) => {
                Ok(Route::no("a power not multiplied out"))
            }
            (Form::Product(a, b), _) => {
                let last = &q.domain.cols;
                let fp = take!(self.finite_range(last, scope)?);
                let (am, an, ao) = (&a.domain.rows, &a.domain.cols, &b.domain.cols);
                let fam = take!(self.finite_range(am, scope)?);
                let fan = take!(self.finite_range(an, scope)?);
                let fao = take!(self.finite_range(ao, scope)?);
                let law = self.b.ap(
                    &field.lemma("gmamuass"),
                    &binds! {"ph" => scope, "M" => am, "N" => an, "O" => ao, "P" => last, "X" => &a.term, "Y" => &b.term, "Z" => &q.term},
                    &[&fam, &fan, &fao, &fp, &a.proof, &b.proof, &q.proof],
                );
                let bq = take!(self.product_held(b, q, scope)?);
                let to = take!(self.product_held(a, &bq, scope)?);
                let first = Rewritten { to, proof: law };
                let rest = take!(self.multiplied(b, q, scope)?);
                let a_rest = take!(self.product_held(a, &rest.to, scope)?);
                let moved = self.b.ap(
                    "oveq2d",
                    &binds! {"ph" => scope, "A" => &bq.term, "B" => &rest.to.term, "C" => &a.term, "F" => product_of(field, am, an, last)},
                    &[&rest.proof],
                );
                let second = Rewritten {
                    to: a_rest.clone(),
                    proof: moved,
                };
                let joined = self.then(&whole.term, first, second, scope);
                let third = take!(self.multiplied(a, &rest.to, scope)?);
                Ok(Built(self.then(&whole.term, joined, third, scope)))
            }
            (Form::Letter, _) => Ok(Built(self.unchanged(&whole, scope))),
        }
    }

    /// ( scope -> ( a·b + c·d ) = ( r + s ) ), each product multiplied out.
    fn sum_multiplied(
        &mut self,
        a: &Held,
        b: &Held,
        c: &Held,
        d: &Held,
        scope: &Rpn,
    ) -> Checked<Route<Rewritten>> {
        let ab = take!(self.product_held(a, b, scope)?);
        let cd = take!(self.product_held(c, d, scope)?);
        let r = take!(self.multiplied(a, b, scope)?);
        let s = take!(self.multiplied(c, d, scope)?);
        let to = take!(self.sum_held(&r.to, &s.to, scope)?);
        let proof = self.b.ap(
            "oveq12d",
            &binds! {"ph" => scope, "A" => &ab.term, "B" => &r.to.term, "C" => &cd.term, "D" => &s.to.term, "F" => t!("caddc", "cof")},
            &[&r.proof, &s.proof],
        );
        Ok(Built(Rewritten { to, proof }))
    }

    /// From `law`, ( scope -> whole = c·(u·v) ): c·(u·v) with u·v
    /// multiplied out.
    fn scaled_multiplied(
        &mut self,
        whole: &Held,
        law: Proof,
        c: &Scalar,
        u: &Held,
        v: &Held,
        scope: &Rpn,
    ) -> Checked<Route<Rewritten>> {
        let uv = take!(self.product_held(u, v, scope)?);
        let taken = take!(self.scaled_held(c.clone(), &uv, scope)?);
        let first = Rewritten {
            to: taken,
            proof: law,
        };
        let r = take!(self.multiplied(u, v, scope)?);
        let to = take!(self.scaled_held(c.clone(), &r.to, scope)?);
        let proof = self.b.ap(
            "oveq2d",
            &binds! {"ph" => scope, "A" => &uv.term, "B" => &r.to.term, "C" => constant(&uv.domain, &c.number), "F" => t!("cmul", "cof")},
            &[&r.proof],
        );
        let second = Rewritten { to, proof };
        Ok(Built(self.then(&whole.term, first, second, scope)))
    }

    /// ( scope -> ( u − v ) = ( u + −1·v ) ), for `h` the difference
    /// (`gmofsubneg`).
    fn as_sum(
        &self,
        h: &Held,
        u: &Held,
        v: &Held,
        scope: &Rpn,
    ) -> Checked<Route<Rewritten>> {
        let set = h.domain.set();
        let fin = take!(self.finite_range(&set, scope)?);
        let proof = self.b.ap(
            &h.field.lemma("gmofsubneg"),
            &binds! {"ph" => scope, "A" => &set, "X" => &u.term, "Y" => &v.term},
            &[&fin, &u.proof, &v.proof],
        );
        let minus_one = t!("c1", "cneg");
        let member = self.b.ap(
            "a1i",
            &binds! {"ph" => t!(&minus_one, h.field.numbers(), "wcel"), "ps" => scope},
            &[&self.b.step(match h.field {
                Field::Real => "neg1rr",
                Field::Complex => "neg1cn",
            })],
        );
        let negated = take!(self.scaled_held(
            Scalar {
                number: minus_one,
                member
            },
            v,
            scope
        )?);
        let to = take!(self.sum_held(u, &negated, scope)?);
        Ok(Built(Rewritten { to, proof }))
    }
}
