//! Lean terms and propositions as trees.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use super::file::Lookup;
use super::tactic::{Proof, Tactic, TacticRef};
use crate::lean::names;
use crate::lean::templates::{Num, Scalars};

/// A Lean type a term has.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LeanType {
    /// A number type.
    Num(Num),
    /// The number type an item's general letters range over, `K`.
    General,
    /// The natural numbers with ∞, a count of any set: `ℕ∞`.
    ENat,
    /// A proposition.
    Prop,
    /// Sets of members of a type.
    Set(Box<LeanType>),
    /// The type variable numbered, α, β, ….
    Things(usize),
    /// The elements of the group of that page name.
    Elements(String),
    /// The elements of 𝔽₂[G], the ring of sums modulo 2 of elements of the
    /// group of that page name: Mathlib's `MonoidAlgebra (ZMod 2) G`.
    GroupRing(String),
    /// Functions from one type to another.
    Fun {
        from: Box<LeanType>,
        to: Box<LeanType>,
    },
    /// A type of any universe, what a group's carrier is: `Type*`.
    Universe,
    /// The type a formula binds for a group's elements, `Type u`.
    Carrier(Level),
    /// Mathlib's group on the type of this name.
    GroupOn(String),
    /// The subgroups of the group of that page name.
    Subgroup(String),
    /// Pairs of a member of the one type and one of the other, `ℤ × ℝ`.
    Prod(Box<LeanType>, Box<LeanType>),
    /// Unordered pairs of members of a type, `Sym2 α`: the two ends of a
    /// graph's edge.
    Sym2(Box<LeanType>),
    /// Matrices whose rows and columns are the members of two finite sets
    /// of integers, the page's own numbers: `Matrix (Finset.Icc 1 n)
    /// (Finset.Icc 1 m) ℝ`. A vector is one of one column, `Finset.Icc 1
    /// 1`.
    Matrix {
        rows: Box<Term>,
        columns: Box<Term>,
        entries: Scalars,
    },
}

impl LeanType {
    /// The type with the group `theirs` in it made `ours`.
    pub fn with_group(&self, theirs: &str, ours: &str) -> LeanType {
        let theirs_in_lean = names::letter(theirs);
        let named = |g: &String| match names::letter(g) == theirs_in_lean {
            true => ours.to_string(),
            false => g.clone(),
        };
        let inner = |t: &LeanType| Box::new(t.with_group(theirs, ours));
        match self {
            LeanType::Elements(g) => LeanType::Elements(named(g)),
            LeanType::GroupRing(g) => LeanType::GroupRing(named(g)),
            LeanType::Subgroup(g) => LeanType::Subgroup(named(g)),
            LeanType::GroupOn(g) => LeanType::GroupOn(names::letter(&named(g))),
            LeanType::Set(t) => LeanType::Set(inner(t)),
            LeanType::Sym2(t) => LeanType::Sym2(inner(t)),
            LeanType::Prod(a, b) => LeanType::Prod(inner(a), inner(b)),
            LeanType::Fun { from, to } => LeanType::Fun {
                from: inner(from),
                to: inner(to),
            },
            other => other.clone(),
        }
    }

    /// The type with each group a letter of `given` names made the group
    /// put for that letter.
    fn with_groups_put(&self, given: &BTreeMap<String, Term>) -> LeanType {
        let mut out = self.clone();
        for (letter, value) in given {
            if let Some(group) = value.as_group() {
                out = out.with_group(letter, group);
            }
        }
        out
    }

    /// A matrix's type with each index set `Finset.Icc (1 : ℤ) 1`, a
    /// sample's (`Term::placeholder`); any other type as it is.
    pub fn at_size_one(&self) -> LeanType {
        let int = LeanType::Num(Num::Int);
        let one = || Term::cast(Term::numeral("1", int.clone()), int.clone());
        let range = || {
            Box::new(Term::applied(
                "Finset.Icc",
                Source::Mathlib,
                vec![one(), Term::numeral("1", int.clone())],
                LeanType::Set(Box::new(int.clone())),
            ))
        };
        match self {
            LeanType::Matrix { entries, .. } => LeanType::Matrix {
                rows: range(),
                columns: range(),
                entries: *entries,
            },
            other => other.clone(),
        }
    }

    /// The type with the general number type `K` made `at`: K itself, and
    /// where `at` is a number type, a matrix's entries of K.
    pub fn at_general(&self, at: &LeanType) -> LeanType {
        match (self, at) {
            (LeanType::General, _) => at.clone(),
            (
                LeanType::Matrix {
                    rows,
                    columns,
                    entries: Scalars::General(_),
                },
                LeanType::Num(n),
            ) => LeanType::Matrix {
                rows: rows.clone(),
                columns: columns.clone(),
                entries: Scalars::Of(*n),
            },
            (other, _) => other.clone(),
        }
    }

    /// Whether it is made of a type an item leaves for its citation to
    /// give, a type variable `α` or the general number type `K`: `Set α`
    /// is, `Set ℤ` is not.
    pub fn open(&self) -> bool {
        match self {
            LeanType::Things(_) | LeanType::General => true,
            LeanType::Matrix { entries, .. } => matches!(entries, Scalars::General(_)),
            LeanType::Set(inner) | LeanType::Sym2(inner) => inner.open(),
            LeanType::Fun { from: a, to: b } | LeanType::Prod(a, b) => {
                a.open() || b.open()
            }
            _ => false,
        }
    }

    /// Whether it is `ty`, or is made of it, as `Set (Set α)` is of `Set
    /// α`.
    pub fn contains(&self, ty: &LeanType) -> bool {
        self == ty
            || match self {
                LeanType::Set(inner) | LeanType::Sym2(inner) => inner.contains(ty),
                LeanType::Fun { from: a, to: b } | LeanType::Prod(a, b) => {
                    a.contains(ty) || b.contains(ty)
                }
                _ => false,
            }
    }

    /// Whether Lean reads it alike wherever it is written: no item's
    /// general type, type variable, or group named by the page.
    pub fn fixed(&self) -> bool {
        match self {
            LeanType::Num(_) | LeanType::ENat | LeanType::Prop => true,
            LeanType::Set(inner) | LeanType::Sym2(inner) => inner.fixed(),
            LeanType::Fun { from: a, to: b } | LeanType::Prod(a, b) => {
                a.fixed() && b.fixed()
            }
            LeanType::General
            | LeanType::Things(_)
            | LeanType::Elements(_)
            | LeanType::GroupRing(_)
            | LeanType::Universe
            | LeanType::Carrier(_)
            | LeanType::GroupOn(_)
            | LeanType::Subgroup(_)
            | LeanType::Matrix { .. } => false,
        }
    }
}

/// Where a constant a term names comes from, which is what a file that
/// names it imports.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Source {
    /// Lean itself.
    Core,
    /// Mathlib.
    Mathlib,
    /// A bridge module of `corpus/lean-bridges/`.
    Bridge(super::bridges::BridgeModule),
    /// A module of the generated library, by its full name.
    Item(String),
}

/// The universe the groups of one declaration are in, those a formula
/// binds and those a `let` line gives alike, so that what is said for all
/// groups is said of each group the page names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Level {
    /// `u`, any universe, of a declaration whose statement has a group or a
    /// type variable: whoever cites it has a type that gives u.
    Any,
    /// `0`, of a declaration whose proof alone has groups. Lean refuses a
    /// universe variable the statement does not write.
    Zero,
}

impl Level {
    /// The level as Lean text.
    pub fn text(self) -> &'static str {
        match self {
            Level::Any => "u",
            Level::Zero => "0",
        }
    }
}

/// A constant, by its full Lean name, and where it comes from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstRef {
    pub name: String,
    pub source: Source,
    /// The universe it is cited at, `foo.{u}`, where its statement says
    /// something of all groups or of some: no argument tells Lean which.
    pub level: Option<Level>,
}

/// Which side of an infix operator chains without brackets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Assoc {
    Left,
    Right,
    Neither,
}

/// An infix operator: its symbol, how tightly it binds, and which side
/// chains.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Op {
    pub symbol: &'static str,
    pub prec: u32,
    pub assoc: Assoc,
}

impl Op {
    /// Composition of functions, `g ∘ f`.
    pub const COMPOSE: Op = Op {
        symbol: "∘",
        prec: 90,
        assoc: Assoc::Right,
    };

    /// Equality, `a = b`.
    pub const EQUALS: Op = Op {
        symbol: "=",
        prec: 50,
        assoc: Assoc::Neither,
    };

    /// Conjunction, `a ∧ b`.
    pub const AND: Op = Op {
        symbol: "∧",
        prec: 35,
        assoc: Assoc::Right,
    };

    /// An order, `a ≤ b`.
    pub const AT_MOST: Op = Op {
        symbol: "≤",
        prec: 50,
        assoc: Assoc::Neither,
    };

    /// Addition, `a + b`.
    pub const PLUS: Op = Op {
        symbol: "+",
        prec: 65,
        assoc: Assoc::Left,
    };

    /// Division, `a / b`.
    pub const DIVIDE: Op = Op {
        symbol: "/",
        prec: 70,
        assoc: Assoc::Left,
    };

    /// Subtraction, `a - b`.
    pub const MINUS: Op = Op {
        symbol: "-",
        prec: 65,
        assoc: Assoc::Left,
    };

    /// A power, `a ^ b`.
    pub const POWER: Op = Op {
        symbol: "^",
        prec: 75,
        assoc: Assoc::Right,
    };

    /// A number times a matrix, `c • A`: Lean declares `•` `infixr:73`.
    pub const SMUL: Op = Op {
        symbol: "•",
        prec: 73,
        assoc: Assoc::Right,
    };

    /// Multiplication, `a * b`, a group's operation too.
    pub const TIMES: Op = Op {
        symbol: "*",
        prec: 70,
        assoc: Assoc::Left,
    };

    /// Lean's infix operator of that symbol; None for any other text.
    pub fn of(symbol: &str) -> Option<Op> {
        let (symbol, prec, assoc): (&'static str, u32, Assoc) = match symbol {
            "↔" => ("↔", 20, Assoc::Neither),
            "→" => ("→", 25, Assoc::Right),
            "∨" => ("∨", 30, Assoc::Right),
            "∧" => return Some(Op::AND),
            "=" => return Some(Op::EQUALS),
            "≠" => ("≠", 50, Assoc::Neither),
            "<" => ("<", 50, Assoc::Neither),
            ">" => (">", 50, Assoc::Neither),
            "≤" => return Some(Op::AT_MOST),
            "≥" => ("≥", 50, Assoc::Neither),
            "∣" => ("∣", 50, Assoc::Neither),
            "∈" => ("∈", 50, Assoc::Neither),
            "∉" => ("∉", 50, Assoc::Neither),
            "⊆" => ("⊆", 50, Assoc::Neither),
            "⊂" => ("⊂", 50, Assoc::Neither),
            "≡" => ("≡", 50, Assoc::Neither),
            "+" => return Some(Op::PLUS),
            "-" => return Some(Op::MINUS),
            "∪" => ("∪", 65, Assoc::Left),
            "*" => return Some(Op::TIMES),
            "•" => return Some(Op::SMUL),
            "/" => return Some(Op::DIVIDE),
            "%" => ("%", 70, Assoc::Left),
            "∩" => ("∩", 70, Assoc::Left),
            // Lean declares `\` `infix:70`: `A \ B \ C` does not parse.
            "\\" => ("\\", 70, Assoc::Neither),
            "^" => ("^", 75, Assoc::Right),
            // `f '' s` and `f ⁻¹' s`, Mathlib's image and preimage of a set.
            "''" => ("''", 80, Assoc::Left),
            "⁻¹'" => ("⁻¹'", 80, Assoc::Left),
            // Mathlib's product of two sets, `infixr:82`.
            "×ˢ" => ("×ˢ", 82, Assoc::Right),
            "∘" => return Some(Op::COMPOSE),
            _ => return None,
        };
        Some(Op {
            symbol,
            prec,
            assoc,
        })
    }

    /// The least precedence each side needs to stand unbracketed.
    pub fn needs(self) -> SideNeeds {
        let (lhs, rhs) = match self.assoc {
            Assoc::Left => (self.prec, self.prec + 1),
            Assoc::Right => (self.prec + 1, self.prec),
            Assoc::Neither => (self.prec + 1, self.prec + 1),
        };
        SideNeeds { lhs, rhs }
    }
}

/// The least precedence each side of an infix operator needs to stand
/// unbracketed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SideNeeds {
    /// What the term before the operator needs.
    pub lhs: u32,
    /// What the term after the operator needs.
    pub rhs: u32,
}

/// How a count of a set is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CountForm {
    /// A natural number, of a set known finite: `A.ncard`.
    Natural,
    /// In ℕ∞, as set.mm's ♯ counts: `A.encard`.
    Extended,
}

/// A binder of one letter: a quantifier, or `fun`, which makes a function
/// of its body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quant {
    ForAll,
    Exists,
    Fun,
}

/// A notation that binds one letter over a body (`TermKind::Bound`), with
/// what the letter runs over, which stands outside its scope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BoundForm {
    /// `∑ k ∈ set, body` or `∏ k ∈ set, body`, and over a finite set `∑ᶠ`,
    /// `∏ᶠ`; `need` is the precedence `set` stands at.
    BigOp {
        product: bool,
        finite: bool,
        set: Box<Term>,
        need: u32,
    },
    /// `{x : T | body}`.
    SetOf,
    /// `{x ∈ set | body}`.
    SetOfMember { set: Box<Term> },
    /// `⋃ x ∈ set, body`.
    Union { set: Box<Term> },
    /// `⋂ x ∈ set, body`.
    Inter { set: Box<Term> },
}

impl BoundForm {
    /// What the letter runs over.
    pub fn over(&self) -> Vec<&Term> {
        match self {
            BoundForm::BigOp { set, .. }
            | BoundForm::SetOfMember { set }
            | BoundForm::Union { set }
            | BoundForm::Inter { set } => vec![&**set],
            BoundForm::SetOf => Vec::new(),
        }
    }

    /// What the letter runs over, to change in place.
    pub fn over_mut(&mut self) -> Vec<&mut Term> {
        match self {
            BoundForm::BigOp { set, .. }
            | BoundForm::SetOfMember { set }
            | BoundForm::Union { set }
            | BoundForm::Inter { set } => vec![&mut **set],
            BoundForm::SetOf => Vec::new(),
        }
    }
}

/// The brackets a list of terms stands between (`TermKind::Listed`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Brackets {
    /// `⟨a, b⟩`.
    Angle,
    /// `{a, b}`.
    Brace,
    /// `(a, b)`, a pair.
    Round,
}

/// A mark Lean writes before a term (`TermKind::Prefix`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrefixMark {
    /// `𝒫 X`, the subsets of X.
    Powerset,
}

/// A mark Lean writes after a term (`TermKind::Postfix`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PostfixMark {
    /// `g⁻¹`, the inverse.
    Inverse,
}

/// An argument a function or a declaration is applied to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Arg {
    /// By its place.
    Explicit(Term),
    /// By the binder's name, `(x := v)`.
    Named { name: String, value: Term },
}

impl Arg {
    /// Whether the argument is a `fun`, bracketed or not.
    pub fn is_fun(&self) -> bool {
        let (Arg::Explicit(t) | Arg::Named { value: t, .. }) = self;
        let mut t = t;
        while let TermKind::Paren(inner) = &t.kind {
            t = inner;
        }
        matches!(
            t.kind,
            TermKind::Quantified {
                quant: Quant::Fun,
                ..
            } | TermKind::Lambda { .. }
        )
    }

    /// The argument with a template's holes filled (`Term::instantiate`).
    fn instantiate(&self, args: &[Term]) -> Option<Arg> {
        Some(match self {
            Arg::Explicit(t) => Arg::Explicit(t.instantiate(args)?),
            Arg::Named { name, value } => Arg::Named {
                name: name.clone(),
                value: value.instantiate(args)?,
            },
        })
    }
}

/// What a sample names a letter it binds. It is none of the letters a
/// placeholder writes (`Term::placeholder`), so a sample binds none of those.
pub const SAMPLE_LETTER: &str = "x";

/// A Lean term or proposition, with its type where the writer knows it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Term {
    pub kind: TermKind,
    pub ty: Option<LeanType>,
}

/// What a term is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TermKind {
    /// A letter, as Lean names it.
    Letter(String),
    /// A constant.
    Const(ConstRef),
    /// A numeral, as written.
    Numeral(String),
    /// A function or constant applied to arguments; `explicit` where every
    /// argument is given, `@ite _ c …`.
    App {
        head: Box<Term>,
        args: Vec<Arg>,
        explicit: bool,
    },
    /// A hole of a template, numbered from 1, which `Term::instantiate`
    /// fills; none stands in a term the writer finishes.
    Hole(usize),
    /// `_`: an argument Lean finds itself.
    Elided,
    /// `?_`: a goal left for the tactics after, as in `refine ⟨w, ?_⟩`.
    Open,
    /// A term between two marks, `⌊x⌋` or `‖x‖`.
    Enclosed {
        open: &'static str,
        close: &'static str,
        inner: Box<Term>,
    },
    /// `a ≡ b [ZMOD n]`.
    ModEq {
        a: Box<Term>,
        b: Box<Term>,
        n: Box<Term>,
    },
    /// Two terms joined by an infix operator.
    Infix {
        op: Op,
        lhs: Box<Term>,
        rhs: Box<Term>,
    },
    /// `¬ p`.
    Not(Box<Term>),
    /// `-x`.
    Neg(Box<Term>),
    /// `(x : T)`: the term at a type, its own or one it is cast to.
    Cast { inner: Box<Term>, to: LeanType },
    /// A count of a set, in the form it is written.
    Count { set: Box<Term>, form: CountForm },
    /// `n.toNat`.
    ToNat(Box<Term>),
    /// `x.f`: a field or projection, `.Finite`, `.mp`, `.2`.
    Field { inner: Box<Term>, field: String },
    /// `∃ x : T, body`, `∀ x : T, g → body`: a quantifier over a letter of
    /// a type, with a condition on it where there is one.
    Quantified {
        quant: Quant,
        letter: String,
        letter_ty: LeanType,
        guard: Option<Box<Term>>,
        body: Box<Term>,
        /// Written `∀ x ∈ S, body` and `∃ x ∈ S, body`: the guard is
        /// `x ∈ S`, which Lean reads as `∀ x, x ∈ S → body` and
        /// `∃ x, x ∈ S ∧ body`, one term either way.
        bounded: bool,
    },
    /// A notation binding one letter over a body (`BoundForm`): a sum or
    /// product, an integral, a set-builder. What the letter runs over, a
    /// range, a set or an integral's two ends, is the form's and stands
    /// outside its scope; the body inside.
    Bound {
        form: BoundForm,
        letter: String,
        letter_ty: LeanType,
        body: Box<Term>,
    },
    /// Terms listed between brackets: an anonymous constructor `⟨a, b⟩`, or
    /// a set listed by its members `{a, b}`.
    Listed {
        brackets: Brackets,
        items: Vec<Term>,
    },
    /// `show says proof`: a term saying `says`, proved by `proof`.
    Show { says: Box<Term>, proof: Box<Term> },
    /// `(proof : says)`: a proof given the statement it is taken as.
    Ascribed { proof: Box<Term>, says: Box<Term> },
    /// A mark before a term, `𝒫 X`.
    Prefix { mark: PrefixMark, inner: Box<Term> },
    /// A mark after a term, `g⁻¹`.
    Postfix { mark: PostfixMark, inner: Box<Term> },
    /// `(g * ·)`: the function the operator makes of its left side.
    Section { op: Op, left: Box<Term> },
    /// `fun a hyp => body`: a function of these letters, whose types Lean
    /// finds from where it stands, as the proof part of `⟨…⟩` takes them.
    Lambda {
        letters: Vec<String>,
        body: Box<Term>,
    },
    /// `if hyp : cond then yes else no`: `proof` names the proof of `cond` in
    /// `yes` and `no`.
    DependentIf {
        proof: String,
        cond: Box<Term>,
        yes: Box<Term>,
        no: Box<Term>,
    },
    /// A bracket no precedence asks for, kept where the writer writes one.
    Paren(Box<Term>),
    /// A proof standing as a term, `by t`, as the proof part of `⟨w, by t⟩`
    /// or an argument `(by norm_num)`.
    By(Box<super::tactic::Proof>),
}

impl Term {
    /// A node of this kind and type.
    pub fn of(kind: TermKind, ty: LeanType) -> Term {
        Term { kind, ty: Some(ty) }
    }

    /// A letter of a type, as Lean names it.
    pub fn letter(name: impl Into<String>, ty: LeanType) -> Term {
        Term::of(TermKind::Letter(name.into()), ty)
    }

    /// A numeral of a type, as written.
    pub fn numeral(digits: impl Into<String>, ty: LeanType) -> Term {
        Term::of(TermKind::Numeral(digits.into()), ty)
    }

    /// `True`.
    pub fn truth() -> Term {
        Term::of(
            TermKind::Const(ConstRef {
                name: "True".to_string(),
                source: Source::Core,
                level: None,
            }),
            LeanType::Prop,
        )
    }

    /// Whether the term is `True`.
    pub fn is_truth(&self) -> bool {
        matches!(&self.kind, TermKind::Const(c) if c.name == "True")
    }

    /// A constant, standing alone.
    pub fn constant(name: &str, source: Source, ty: LeanType) -> Term {
        Term::of(
            TermKind::Const(ConstRef {
                name: name.to_string(),
                source,
                level: None,
            }),
            ty,
        )
    }

    /// A constant as a function some notation applies, whose own type no
    /// part of the writer reads.
    pub fn head(name: &str, source: Source) -> Term {
        Term {
            kind: TermKind::Const(ConstRef {
                name: name.to_string(),
                source,
                level: None,
            }),
            ty: None,
        }
    }

    /// A constant applied to arguments by place.
    pub fn applied(name: &str, source: Source, args: Vec<Term>, ty: LeanType) -> Term {
        let head = Term::head(name, source);
        Term::of(
            TermKind::App {
                head: Box::new(head),
                args: args.into_iter().map(Arg::Explicit).collect(),
                explicit: false,
            },
            ty,
        )
    }

    /// Two terms joined by an infix operator.
    pub fn infix(op: Op, lhs: Term, rhs: Term, ty: LeanType) -> Term {
        Term::of(
            TermKind::Infix {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
            ty,
        )
    }

    /// The term with the type the writer knows it has, where the node it
    /// was made as did not say one: a template filled, whose type is the
    /// one its notation yields there.
    pub fn typed(mut self, ty: LeanType) -> Term {
        if self.ty.is_none() {
            self.ty = Some(ty);
        }
        self
    }

    /// The term at a type: `(x : T)`.
    pub fn cast(inner: Term, to: LeanType) -> Term {
        Term::of(
            TermKind::Cast {
                inner: Box::new(inner),
                to: to.clone(),
            },
            to,
        )
    }

    /// Every node of the tree, this one first.
    pub fn walk(&self) -> Vec<&Term> {
        let mut out = vec![self];
        let mut i = 0;
        while i < out.len() {
            let node = out[i];
            out.extend(node.children());
            i += 1;
        }
        out
    }

    /// Whether the term holds a letter or a constant, a function or a
    /// lemma's name: a term of numerals alone holds neither, and Lean's
    /// arithmetic on numerals works it out.
    pub fn lettered(&self) -> bool {
        self.walk()
            .iter()
            .any(|n| matches!(n.kind, TermKind::Letter(_) | TermKind::Const(_)))
    }

    /// The terms directly inside this one.
    pub fn children(&self) -> Vec<&Term> {
        match &self.kind {
            TermKind::By(_)
            | TermKind::Letter(_)
            | TermKind::Const(_)
            | TermKind::Numeral(_)
            | TermKind::Hole(_)
            | TermKind::Elided
            | TermKind::Open => Vec::new(),
            TermKind::Enclosed { inner, .. } => vec![&**inner],
            TermKind::ModEq { a, b, n } => vec![&**a, &**b, &**n],
            TermKind::App { head, args, .. } => {
                let mut out = vec![&**head];
                out.extend(args.iter().map(|a| match a {
                    Arg::Explicit(t) => t,
                    Arg::Named { value, .. } => value,
                }));
                out
            }
            TermKind::Infix { lhs, rhs, .. } => vec![&**lhs, &**rhs],
            TermKind::Not(t)
            | TermKind::Neg(t)
            | TermKind::ToNat(t)
            | TermKind::Paren(t) => {
                vec![&**t]
            }
            TermKind::Cast { inner, .. } => vec![&**inner],
            TermKind::Count { set, .. } => vec![&**set],
            TermKind::Field { inner, .. } => vec![&**inner],
            TermKind::Quantified { guard, body, .. } => {
                let mut out: Vec<&Term> = guard.iter().map(|g| &**g).collect();
                out.push(body);
                out
            }
            TermKind::Bound { form, body, .. } => {
                let mut out = form.over();
                out.push(body);
                out
            }
            TermKind::Lambda { body, .. } => vec![&**body],
            TermKind::Listed { items, .. } => items.iter().collect(),
            TermKind::Show { says, proof } => vec![&**says, &**proof],
            TermKind::Ascribed { proof, says } => vec![&**proof, &**says],
            TermKind::Prefix { inner, .. } | TermKind::Postfix { inner, .. } => {
                vec![&**inner]
            }
            TermKind::Section { left, .. } => vec![&**left],
            TermKind::DependentIf { cond, yes, no, .. } => vec![&**cond, &**yes, &**no],
        }
    }

    /// The terms directly inside this one, to change in place.
    pub fn children_mut(&mut self) -> Vec<&mut Term> {
        match &mut self.kind {
            TermKind::By(_)
            | TermKind::Letter(_)
            | TermKind::Const(_)
            | TermKind::Numeral(_)
            | TermKind::Hole(_)
            | TermKind::Elided
            | TermKind::Open => Vec::new(),
            TermKind::Enclosed { inner, .. }
            | TermKind::Cast { inner, .. }
            | TermKind::Field { inner, .. } => vec![&mut **inner],
            TermKind::ModEq { a, b, n } => vec![&mut **a, &mut **b, &mut **n],
            TermKind::App { head, args, .. } => {
                let mut out = vec![&mut **head];
                out.extend(args.iter_mut().map(|a| match a {
                    Arg::Explicit(t) => t,
                    Arg::Named { value, .. } => value,
                }));
                out
            }
            TermKind::Infix { lhs, rhs, .. } => vec![&mut **lhs, &mut **rhs],
            TermKind::Not(t)
            | TermKind::Neg(t)
            | TermKind::ToNat(t)
            | TermKind::Paren(t) => {
                vec![&mut **t]
            }
            TermKind::Count { set, .. } => vec![&mut **set],
            TermKind::Quantified { guard, body, .. } => {
                let mut out: Vec<&mut Term> =
                    guard.iter_mut().map(|g| &mut **g).collect();
                out.push(body);
                out
            }
            TermKind::Bound { form, body, .. } => {
                let mut out = form.over_mut();
                out.push(body);
                out
            }
            TermKind::Lambda { body, .. } => vec![&mut **body],
            TermKind::Listed { items, .. } => items.iter_mut().collect(),
            TermKind::Show { says, proof } => vec![&mut **says, &mut **proof],
            TermKind::Ascribed { proof, says } => vec![&mut **proof, &mut **says],
            TermKind::Prefix { inner, .. } | TermKind::Postfix { inner, .. } => {
                vec![&mut **inner]
            }
            TermKind::Section { left, .. } => vec![&mut **left],
            TermKind::DependentIf { cond, yes, no, .. } => {
                vec![&mut **cond, &mut **yes, &mut **no]
            }
        }
    }

    /// The constants of Lean's or Mathlib's this node names: its own, and
    /// those its printed form names through Lean's resolution of a field,
    /// `A.ncard` for `Set.ncard`.
    pub fn named(&self) -> Vec<super::file::Lookup> {
        let name = match &self.kind {
            TermKind::Const(c) => match c.source {
                Source::Core | Source::Mathlib => c.name.as_str(),
                Source::Bridge(_) | Source::Item(_) => return Vec::new(),
            },
            TermKind::Count { form, .. } => match form {
                CountForm::Natural => "Set.ncard",
                CountForm::Extended => "Set.encard",
            },
            TermKind::Field { field, .. } if field == "Finite" => "Set.Finite",
            TermKind::Quantified {
                letter_ty: LeanType::GroupOn(_),
                ..
            } => "Group",
            _ => return Vec::new(),
        };
        vec![Lookup::Const(name.to_string())]
    }

    /// The node's own syntax with each term inside it a letter, `a ≡ a
    /// [ZMOD a]` of a congruence: what Lean is asked the modules of. None
    /// for a node whose syntax is Lean's own, or that only names (`named`).
    pub fn sample(&self) -> Option<String> {
        match &self.kind {
            TermKind::Letter(_)
            | TermKind::Const(_)
            | TermKind::Numeral(_)
            | TermKind::Hole(_)
            | TermKind::Elided
            | TermKind::Open
            | TermKind::By(_)
            | TermKind::Paren(_)
            | TermKind::Count { .. }
            | TermKind::Field { .. }
            | TermKind::ToNat(_) => None,
            // An application is its function's syntax, Lean's own: a sample
            // of it asks only the instances its arguments' types take, where
            // the function is Lean's or Mathlib's.
            TermKind::App {
                head,
                args,
                explicit,
            } => {
                let TermKind::Const(c) = &head.kind else {
                    return None;
                };
                if !matches!(c.source, Source::Core | Source::Mathlib) {
                    return None;
                }
                let sample = Term {
                    kind: TermKind::App {
                        head: head.clone(),
                        args: args
                            .iter()
                            .map(|a| match a {
                                Arg::Explicit(t) => Arg::Explicit(Term::placeholder(t)),
                                Arg::Named { name, value } => Arg::Named {
                                    name: name.clone(),
                                    value: Term::placeholder(value),
                                },
                            })
                            .collect(),
                        explicit: *explicit,
                    },
                    ty: self.ty.clone(),
                };
                Some(sample.text())
            }
            _ => {
                let mut sample = self.clone();
                for c in sample.children_mut() {
                    *c = Term::placeholder(c);
                }
                sample.name_letters_as_samples();
                Some(sample.text())
            }
        }
    }

    /// Names each letter the node itself binds as a sample names one, so
    /// that two nodes apart only in their letters are one sample.
    fn name_letters_as_samples(&mut self) {
        match &mut self.kind {
            TermKind::Quantified { letter, .. } | TermKind::Bound { letter, .. } => {
                *letter = SAMPLE_LETTER.to_string();
            }
            TermKind::Lambda { letters, .. } => {
                for (k, letter) in letters.iter_mut().enumerate() {
                    *letter = format!("{SAMPLE_LETTER}{k}");
                }
            }
            TermKind::DependentIf { proof, .. } => {
                *proof = SAMPLE_LETTER.to_string();
            }
            _ => {}
        }
    }

    /// What stands for a term inside a sample: `(sorry : T)` of its type,
    /// so that Lean elaborates the sample as the file does, with the
    /// instances its types take; `by skip` for a proof; a letter where the
    /// type is not one a sample can write.
    fn placeholder(term: &Term) -> Term {
        match (&term.kind, &term.ty) {
            (TermKind::By(_), _) => Term {
                kind: TermKind::By(Box::new(Proof::By(Tactic::Call {
                    tactic: TacticRef::Mathlib("skip"),
                    args: Vec::new(),
                }))),
                ty: None,
            },
            // A name that stands for a type, `ℝ` of `Collinear ℝ s`, is its
            // own sample: the instances that follow from it are what Lean is
            // asked of.
            (TermKind::Const(_), None) => term.clone(),
            (_, Some(ty)) if ty.fixed() => {
                Term::cast(Term::letter("sorry", ty.clone()), ty.clone())
            }
            // A matrix at sizes the page names: the same at size 1, since
            // what Lean makes of `*` and the rest is the index types' kind,
            // not their sizes, and a sample names no letter.
            (_, Some(ty @ LeanType::Matrix { .. })) => {
                let sized = ty.at_size_one();
                Term::cast(Term::letter("sorry", sized.clone()), sized)
            }
            _ => Term::letter("a", LeanType::Prop),
        }
    }

    /// Whether the tree writes the type `ty` somewhere, in a cast or as a
    /// bound letter's type.
    pub fn writes_type(&self, ty: &LeanType) -> bool {
        self.has(|k| match k {
            TermKind::Cast { to, .. } => to.contains(ty),
            TermKind::Quantified { letter_ty, .. } => letter_ty.contains(ty),
            _ => false,
        })
    }

    /// The term with each letter `given` names put for by the term it
    /// gives, as a citation gives an item's letters values. A letter bound
    /// inside the term is left as it is where a quantifier binds it, and a
    /// binder whose letter a value names is renamed first
    /// (`binders_clear_of`).
    pub fn substituted(&self, given: &BTreeMap<String, Term>) -> Term {
        let mut out = self.binders_clear_of(given.values());
        out = out.with_groups_in_types(given);
        out.substitute(given);
        out
    }

    /// The term with each binder whose letter one of `values` names given
    /// a fresh letter, as Lean renames a bound variable a value would
    /// otherwise be captured by: `∃ m, 0 ≤ m ∧ m = n` with `m` put for `n`
    /// is `∃ m', 0 ≤ m' ∧ m' = m`, not `∃ m, 0 ≤ m ∧ m = m`.
    pub fn binders_clear_of<'a>(
        &self,
        values: impl IntoIterator<Item = &'a Term>,
    ) -> Term {
        let mut named = BTreeSet::new();
        for v in values {
            v.free_letters_into(&mut Vec::new(), &mut named);
        }
        let mut out = self.clone();
        if named.is_empty() {
            return out;
        }
        let mut used = named.clone();
        self.letters_into(&mut used);
        out.clear_binders(&named, &mut used);
        out
    }

    /// The letters free in the term: those no binder inside it binds where
    /// they stand, `bound` naming the binders already passed.
    fn free_letters_into(&self, bound: &mut Vec<String>, out: &mut BTreeSet<String>) {
        let enter = |bound: &mut Vec<String>, letters: &[&String]| {
            bound.extend(letters.iter().map(|l| (*l).clone()));
            letters.len()
        };
        let scoped: (Vec<&Term>, Vec<&Term>, Vec<&String>) = match &self.kind {
            TermKind::Letter(l) => {
                if !bound.contains(l) {
                    out.insert(l.clone());
                }
                return;
            }
            TermKind::Quantified {
                letter,
                guard,
                body,
                ..
            } => {
                let mut inside = vec![&**body];
                inside.extend(guard.as_deref());
                (Vec::new(), inside, vec![letter])
            }
            TermKind::Bound {
                letter, form, body, ..
            } => (form.over(), vec![&**body], vec![letter]),
            TermKind::Lambda { letters, body } => {
                (Vec::new(), vec![&**body], letters.iter().collect())
            }
            TermKind::DependentIf {
                proof,
                cond,
                yes,
                no,
            } => (vec![&**cond], vec![&**yes, &**no], vec![proof]),
            _ => {
                for c in self.children() {
                    c.free_letters_into(bound, out);
                }
                return;
            }
        };
        let (outside, inside, letters) = scoped;
        for t in outside {
            t.free_letters_into(bound, out);
        }
        let added = enter(bound, &letters);
        for t in inside {
            t.free_letters_into(bound, out);
        }
        bound.truncate(bound.len() - added);
    }

    /// Every letter the term names, free or bound.
    fn letters_into(&self, out: &mut BTreeSet<String>) {
        for t in self.walk() {
            match &t.kind {
                TermKind::Letter(l)
                | TermKind::Quantified { letter: l, .. }
                | TermKind::Bound { letter: l, .. }
                | TermKind::DependentIf { proof: l, .. } => {
                    out.insert(l.clone());
                }
                TermKind::Lambda { letters, .. } => out.extend(letters.iter().cloned()),
                _ => {}
            }
        }
    }

    fn clear_binders(&mut self, named: &BTreeSet<String>, used: &mut BTreeSet<String>) {
        match &mut self.kind {
            TermKind::Quantified {
                letter,
                guard,
                body,
                ..
            } if named.contains(letter.as_str()) => {
                let new = fresh_letter(letter, used);
                if let Some(g) = guard {
                    g.rename_free(letter, &new);
                }
                body.rename_free(letter, &new);
                *letter = new;
            }
            TermKind::Bound { letter, body, .. } if named.contains(letter.as_str()) => {
                let new = fresh_letter(letter, used);
                body.rename_free(letter, &new);
                *letter = new;
            }
            TermKind::Lambda { letters, body } => {
                for l in letters.iter_mut() {
                    if named.contains(l.as_str()) {
                        let new = fresh_letter(l, used);
                        body.rename_free(l, &new);
                        *l = new;
                    }
                }
            }
            TermKind::DependentIf { proof, yes, no, .. }
                if named.contains(proof.as_str()) =>
            {
                let new = fresh_letter(proof, used);
                yes.rename_free(proof, &new);
                no.rename_free(proof, &new);
                *proof = new;
            }
            _ => {}
        }
        for c in self.children_mut() {
            c.clear_binders(named, used);
        }
    }

    /// The node's own types, not those of what is inside it, with the
    /// groups `given` puts for letters.
    fn put_groups_in_types(&mut self, given: &BTreeMap<String, Term>) {
        if let Some(ty) = &mut self.ty {
            *ty = ty.with_groups_put(given);
        }
        match &mut self.kind {
            TermKind::Cast { to, .. } => *to = to.with_groups_put(given),
            TermKind::Quantified { letter_ty, .. }
            | TermKind::Bound { letter_ty, .. } => {
                *letter_ty = letter_ty.with_groups_put(given)
            }
            _ => {}
        }
    }

    /// The letter of a group the term is, `G` of type `Type u`.
    fn as_group(&self) -> Option<&str> {
        match (&self.kind, &self.ty) {
            (
                TermKind::Letter(group),
                Some(LeanType::Universe | LeanType::Carrier(_)),
            ) => Some(group),
            _ => None,
        }
    }

    /// The term with each group `given` puts for a letter put in the types
    /// that name the letter too, `(1 : K)` made `(1 : G)`: a type is no
    /// term, so putting terms for letters does not reach it. A letter bound
    /// inside is left as it is there.
    pub fn with_groups_in_types(&self, given: &BTreeMap<String, Term>) -> Term {
        let groups: BTreeMap<String, Term> = given
            .iter()
            .filter(|(_, value)| value.as_group().is_some())
            .map(|(letter, value)| (letter.clone(), value.clone()))
            .collect();
        let mut out = self.clone();
        if !groups.is_empty() {
            out.put_groups(&groups);
        }
        out
    }

    fn put_groups(&mut self, groups: &BTreeMap<String, Term>) {
        self.put_groups_in_types(groups);
        let mut inner = groups.clone();
        if let TermKind::Quantified { letter, .. } = &self.kind {
            inner.remove(letter);
        }
        for c in self.children_mut() {
            c.put_groups(&inner);
        }
    }

    /// The term with the letter `from` written `to` wherever it is free.
    fn rename_free(&mut self, from: &str, to: &str) {
        let renamed = Term::letter(to, LeanType::Universe);
        self.put_groups_in_types(&BTreeMap::from([(from.to_string(), renamed)]));
        match &mut self.kind {
            TermKind::Letter(l) if l == from => {
                *l = to.to_string();
                return;
            }
            TermKind::Quantified { letter, .. } if letter == from => return,
            TermKind::Lambda { letters, .. } if letters.iter().any(|l| l == from) => {
                return
            }
            TermKind::Bound { letter, form, .. } if letter == from => {
                for o in form.over_mut() {
                    o.rename_free(from, to);
                }
                return;
            }
            TermKind::DependentIf { proof, cond, .. } if proof == from => {
                cond.rename_free(from, to);
                return;
            }
            _ => {}
        }
        for c in self.children_mut() {
            c.rename_free(from, to);
        }
    }

    fn substitute(&mut self, given: &BTreeMap<String, Term>) {
        if let TermKind::Letter(name) = &self.kind {
            if let Some(value) = given.get(name) {
                *self = value.clone();
            }
            return;
        }
        if let TermKind::Quantified { letter, .. } = &self.kind {
            if given.contains_key(letter) {
                let mut inner = given.clone();
                inner.remove(letter);
                self.substitute_children(&inner);
                return;
            }
        }
        // A function's letters are its own in its body.
        if let TermKind::Lambda { letters, body } = &mut self.kind {
            let mut inner = given.clone();
            for l in letters.iter() {
                inner.remove(l.as_str());
            }
            body.substitute(&inner);
            return;
        }
        // The proof an `if` names is its own in its branches.
        if let TermKind::DependentIf {
            proof,
            cond,
            yes,
            no,
        } = &mut self.kind
        {
            cond.substitute(given);
            let mut inner = given.clone();
            inner.remove(proof.as_str());
            yes.substitute(&inner);
            no.substitute(&inner);
            return;
        }
        // What a bound letter runs over is outside its scope, its body
        // inside.
        if let TermKind::Bound {
            letter, form, body, ..
        } = &mut self.kind
        {
            for o in form.over_mut() {
                o.substitute(given);
            }
            let mut inner = given.clone();
            inner.remove(letter.as_str());
            body.substitute(&inner);
            return;
        }
        self.substitute_children(given);
    }

    fn substitute_children(&mut self, given: &BTreeMap<String, Term>) {
        match &mut self.kind {
            TermKind::By(_)
            | TermKind::Letter(_)
            | TermKind::Const(_)
            | TermKind::Numeral(_)
            | TermKind::Hole(_)
            | TermKind::Elided
            | TermKind::Open => {}
            TermKind::App { head, args, .. } => {
                head.substitute(given);
                for a in args {
                    match a {
                        Arg::Explicit(t) => t.substitute(given),
                        Arg::Named { value, .. } => value.substitute(given),
                    }
                }
            }
            TermKind::Infix { lhs, rhs, .. } => {
                lhs.substitute(given);
                rhs.substitute(given);
            }
            TermKind::Not(t)
            | TermKind::Neg(t)
            | TermKind::ToNat(t)
            | TermKind::Paren(t) => t.substitute(given),
            TermKind::Cast { inner, .. }
            | TermKind::Field { inner, .. }
            | TermKind::Enclosed { inner, .. } => inner.substitute(given),
            TermKind::Count { set, .. } => set.substitute(given),
            TermKind::ModEq { a, b, n } => {
                a.substitute(given);
                b.substitute(given);
                n.substitute(given);
            }
            TermKind::Quantified { guard, body, .. } => {
                if let Some(g) = guard {
                    g.substitute(given);
                }
                body.substitute(given);
            }
            TermKind::Bound { form, body, .. } => {
                for o in form.over_mut() {
                    o.substitute(given);
                }
                body.substitute(given);
            }
            TermKind::Lambda { body, .. } => body.substitute(given),
            TermKind::Listed { .. }
            | TermKind::Show { .. }
            | TermKind::Ascribed { .. }
            | TermKind::Prefix { .. }
            | TermKind::Postfix { .. }
            | TermKind::Section { .. } => {
                for c in self.children_mut() {
                    c.substitute(given);
                }
            }
            TermKind::DependentIf { cond, yes, no, .. } => {
                cond.substitute(given);
                yes.substitute(given);
                no.substitute(given);
            }
        }
    }

    /// The term with the parts of each notation Lean writes in one order
    /// that the page reads in any, `dist a b`, `Sbtw ℝ a b c`, a set of
    /// three points, a triangle, the two factors of a side's test, put in
    /// the order of their text: |AB| and |BA| are `dist A B` alike, whether
    /// the page or a template wrote them, so that every line of a theorem
    /// agrees on one form. A citation that puts an item's letters in
    /// another order is turned by the notation's lemmas.
    pub fn in_one_order(&self) -> Term {
        let mut out = self.clone();
        out.order_parts();
        out
    }

    fn order_parts(&mut self) {
        for child in self.children_mut() {
            child.order_parts();
        }
        let key = |t: &Term| t.text();
        match &mut self.kind {
            TermKind::App { head, args, .. } => {
                let TermKind::Const(c) = &head.kind else {
                    return;
                };
                let name = c.name.clone();
                let term_at = |args: &Vec<Arg>, k: usize| match args.get(k) {
                    Some(Arg::Explicit(t)) => Some(t.clone()),
                    _ => None,
                };
                // The places in `args` that stand in no order, as a group.
                let group: &[usize] = match (name.as_str(), args.len()) {
                    ("dist", 2) => &[0, 1],
                    ("Sbtw", 4) => &[1, 3],
                    ("LeanBridges.Geometry.Triangle", 3) => &[0, 1, 2],
                    ("Collinear", 2) => {
                        if let Some(Arg::Explicit(Term {
                            kind: TermKind::Listed { items, .. },
                            ..
                        })) = args.get_mut(1)
                        {
                            items.sort_by_cached_key(|t| t.text());
                        }
                        return;
                    }
                    _ => return,
                };
                let mut held: Vec<Term> =
                    group.iter().filter_map(|&k| term_at(args, k)).collect();
                if held.len() != group.len() {
                    return;
                }
                held.sort_by_cached_key(key);
                for (&k, t) in group.iter().zip(held) {
                    args[k] = Arg::Explicit(t);
                }
            }
            // The two sides' parts of "on the same side": a product of two
            // imaginary parts.
            TermKind::Infix { op, lhs, rhs } if op.symbol == "*" => {
                let imaginary = |t: &Term| {
                    matches!(&t.kind, TermKind::App { head, .. }
                        if matches!(&head.kind, TermKind::Const(c) if c.name == "Complex.im"))
                };
                if imaginary(lhs) && imaginary(rhs) && lhs.text() > rhs.text() {
                    mem::swap(lhs, rhs);
                }
            }
            _ => {}
        }
    }

    /// A template's tree with hole i filled by `args[i − 1]`; None where a
    /// hole has no argument.
    pub fn instantiate(&self, args: &[Term]) -> Option<Term> {
        let kind = match &self.kind {
            TermKind::Hole(i) => return args.get(i.checked_sub(1)?).cloned(),
            TermKind::By(_)
            | TermKind::Letter(_)
            | TermKind::Const(_)
            | TermKind::Numeral(_)
            | TermKind::Elided
            | TermKind::Open => self.kind.clone(),
            TermKind::App {
                head,
                args: given,
                explicit,
            } => TermKind::App {
                head: Box::new(head.instantiate(args)?),
                args: given
                    .iter()
                    .map(|a| a.instantiate(args))
                    .collect::<Option<Vec<Arg>>>()?,
                explicit: *explicit,
            },
            TermKind::Infix { op, lhs, rhs } => TermKind::Infix {
                op: *op,
                lhs: Box::new(lhs.instantiate(args)?),
                rhs: Box::new(rhs.instantiate(args)?),
            },
            TermKind::Not(t) => TermKind::Not(Box::new(t.instantiate(args)?)),
            TermKind::Neg(t) => TermKind::Neg(Box::new(t.instantiate(args)?)),
            TermKind::ToNat(t) => TermKind::ToNat(Box::new(t.instantiate(args)?)),
            TermKind::Paren(t) => TermKind::Paren(Box::new(t.instantiate(args)?)),
            TermKind::Cast { inner, to } => TermKind::Cast {
                inner: Box::new(inner.instantiate(args)?),
                to: to.clone(),
            },
            TermKind::Count { set, form } => TermKind::Count {
                set: Box::new(set.instantiate(args)?),
                form: *form,
            },
            TermKind::Field { inner, field } => TermKind::Field {
                inner: Box::new(inner.instantiate(args)?),
                field: field.clone(),
            },
            TermKind::Enclosed { open, close, inner } => TermKind::Enclosed {
                open,
                close,
                inner: Box::new(inner.instantiate(args)?),
            },
            TermKind::ModEq { a, b, n } => TermKind::ModEq {
                a: Box::new(a.instantiate(args)?),
                b: Box::new(b.instantiate(args)?),
                n: Box::new(n.instantiate(args)?),
            },
            TermKind::Quantified {
                quant,
                letter,
                letter_ty,
                guard,
                body,
                bounded,
            } => TermKind::Quantified {
                quant: *quant,
                letter: letter.clone(),
                letter_ty: letter_ty.clone(),
                guard: match guard {
                    Some(g) => Some(Box::new(g.instantiate(args)?)),
                    None => None,
                },
                body: Box::new(body.instantiate(args)?),
                bounded: *bounded,
            },
            TermKind::Bound {
                form,
                letter,
                letter_ty,
                body,
            } => {
                let filled = |t: &Term| t.instantiate(args).map(Box::new);
                let form = match form {
                    BoundForm::BigOp {
                        product,
                        finite,
                        set,
                        need,
                    } => BoundForm::BigOp {
                        product: *product,
                        finite: *finite,
                        set: filled(set)?,
                        need: *need,
                    },
                    BoundForm::SetOf => BoundForm::SetOf,
                    BoundForm::SetOfMember { set } => {
                        BoundForm::SetOfMember { set: filled(set)? }
                    }
                    BoundForm::Union { set } => BoundForm::Union { set: filled(set)? },
                    BoundForm::Inter { set } => BoundForm::Inter { set: filled(set)? },
                };
                TermKind::Bound {
                    form,
                    letter: letter.clone(),
                    letter_ty: letter_ty.clone(),
                    body: Box::new(body.instantiate(args)?),
                }
            }
            TermKind::Lambda { letters, body } => TermKind::Lambda {
                letters: letters.clone(),
                body: Box::new(body.instantiate(args)?),
            },
            TermKind::Listed { brackets, items } => TermKind::Listed {
                brackets: *brackets,
                items: items
                    .iter()
                    .map(|i| i.instantiate(args))
                    .collect::<Option<Vec<Term>>>()?,
            },
            TermKind::Show { says, proof } => TermKind::Show {
                says: Box::new(says.instantiate(args)?),
                proof: Box::new(proof.instantiate(args)?),
            },
            TermKind::Ascribed { proof, says } => TermKind::Ascribed {
                proof: Box::new(proof.instantiate(args)?),
                says: Box::new(says.instantiate(args)?),
            },
            TermKind::Prefix { mark, inner } => TermKind::Prefix {
                mark: *mark,
                inner: Box::new(inner.instantiate(args)?),
            },
            TermKind::Postfix { mark, inner } => TermKind::Postfix {
                mark: *mark,
                inner: Box::new(inner.instantiate(args)?),
            },
            TermKind::Section { op, left } => TermKind::Section {
                op: *op,
                left: Box::new(left.instantiate(args)?),
            },
            TermKind::DependentIf {
                proof,
                cond,
                yes,
                no,
            } => TermKind::DependentIf {
                proof: proof.clone(),
                cond: Box::new(cond.instantiate(args)?),
                yes: Box::new(yes.instantiate(args)?),
                no: Box::new(no.instantiate(args)?),
            },
        };
        // A set a template lists, `{_1, _2, _3}`, is of the type its members
        // are, which the filled holes give.
        let ty = match (&kind, &self.ty) {
            (
                TermKind::Listed {
                    brackets: Brackets::Brace,
                    items,
                },
                None,
            ) => items
                .first()
                .and_then(|first| first.ty.clone())
                .filter(|t| items.iter().all(|i| i.ty.as_ref() == Some(t)))
                .map(|t| LeanType::Set(Box::new(t))),
            _ => self.ty.clone(),
        };
        Some(Term { kind, ty })
    }

    /// The term with the types of the group `theirs`, an item's, made those
    /// of `ours`, the group a citation gives it: `(H : Set G)` as `(H : Set
    /// P)`.
    pub fn with_group(&self, theirs: &str, ours: &str) -> Term {
        let mut out = self.clone();
        out.ty = out.ty.map(|ty| ty.with_group(theirs, ours));
        match &mut out.kind {
            TermKind::Cast { to, .. } => *to = to.with_group(theirs, ours),
            TermKind::Quantified { letter_ty, .. } => {
                *letter_ty = letter_ty.with_group(theirs, ours)
            }
            _ => {}
        }
        for c in out.children_mut() {
            *c = c.with_group(theirs, ours);
        }
        out
    }

    /// The term with each group it binds in the universe `level`: an
    /// item's statement as the declaration citing it says it.
    pub fn at_level(&self, level: Level) -> Term {
        let mut out = self.clone();
        if let TermKind::Quantified {
            letter_ty: LeanType::Carrier(at),
            ..
        } = &mut out.kind
        {
            *at = level;
        }
        for c in out.children_mut() {
            *c = c.at_level(level);
        }
        out
    }

    /// Whether it binds a group, `∀ K : Type u, ∀ _ : Group K, …`.
    pub fn binds_group(&self) -> bool {
        self.has(|k| {
            matches!(
                k,
                TermKind::Quantified {
                    letter_ty: LeanType::Carrier(_),
                    ..
                }
            )
        })
    }

    /// Whether the node itself, not what is inside it, names the universe
    /// `u`.
    pub fn names_level(&self) -> bool {
        match &self.kind {
            TermKind::Quantified { letter_ty, .. } => {
                *letter_ty == LeanType::Carrier(Level::Any)
            }
            TermKind::Const(c) => c.level == Some(Level::Any),
            _ => false,
        }
    }

    /// The term with an item's general number type, `K`, made the type a
    /// citation gives it.
    pub fn with_general(&self, at: LeanType) -> Term {
        let mut out = self.clone();
        out.set_general(&at);
        out
    }

    fn set_general(&mut self, at: &LeanType) {
        if let Some(ty) = &self.ty {
            self.ty = Some(ty.at_general(at));
        }
        if let TermKind::Cast { to, .. } = &mut self.kind {
            *to = to.at_general(at);
        }
        match &mut self.kind {
            TermKind::App { head, args, .. } => {
                head.set_general(at);
                for a in args {
                    match a {
                        Arg::Explicit(t) => t.set_general(at),
                        Arg::Named { value, .. } => value.set_general(at),
                    }
                }
            }
            TermKind::Infix { lhs, rhs, .. } => {
                lhs.set_general(at);
                rhs.set_general(at);
            }
            TermKind::Not(t)
            | TermKind::Neg(t)
            | TermKind::ToNat(t)
            | TermKind::Paren(t) => t.set_general(at),
            TermKind::Cast { inner, .. }
            | TermKind::Field { inner, .. }
            | TermKind::Enclosed { inner, .. } => inner.set_general(at),
            TermKind::Count { set, .. } => set.set_general(at),
            TermKind::ModEq { a, b, n } => {
                a.set_general(at);
                b.set_general(at);
                n.set_general(at);
            }
            TermKind::Quantified { guard, body, .. } => {
                if let Some(g) = guard {
                    g.set_general(at);
                }
                body.set_general(at);
            }
            TermKind::Bound { form, body, .. } => {
                for o in form.over_mut() {
                    o.set_general(at);
                }
                body.set_general(at);
            }
            TermKind::Lambda { body, .. } => body.set_general(at),
            TermKind::Listed { .. }
            | TermKind::Show { .. }
            | TermKind::Ascribed { .. }
            | TermKind::Prefix { .. }
            | TermKind::Postfix { .. }
            | TermKind::Section { .. } => {
                for c in self.children_mut() {
                    c.set_general(at);
                }
            }
            TermKind::DependentIf { cond, yes, no, .. } => {
                cond.set_general(at);
                yes.set_general(at);
                no.set_general(at);
            }
            TermKind::By(_)
            | TermKind::Letter(_)
            | TermKind::Const(_)
            | TermKind::Numeral(_)
            | TermKind::Hole(_)
            | TermKind::Elided
            | TermKind::Open => {}
        }
    }

    /// Whether some node of the tree is of a kind `of` holds of.
    pub fn has(&self, of: impl Fn(&TermKind) -> bool) -> bool {
        self.walk().into_iter().any(|t| of(&t.kind))
    }

    /// Whether the tree takes a whole number to ℕ somewhere, `n.toNat`.
    pub fn has_to_nat(&self) -> bool {
        self.has(|k| matches!(k, TermKind::ToNat(_)))
    }

    /// Whether the tree counts a set in this form somewhere, `A.encard`.
    pub fn has_count(&self, form: CountForm) -> bool {
        self.has(|k| matches!(k, TermKind::Count { form: f, .. } if *f == form))
    }

    /// Whether the tree casts something to another type somewhere, `(n : ℚ)`
    /// of an integer n; an ascription of a term to its own type is none.
    pub fn has_cast(&self) -> bool {
        self.has(|k| matches!(k, TermKind::Cast { inner, to } if inner.ty.as_ref() != Some(to)))
    }

    /// Whether the tree casts something to `ty` somewhere, `(x : ℝ)`.
    pub fn has_cast_to(&self, ty: &LeanType) -> bool {
        self.has(|k| matches!(k, TermKind::Cast { to, .. } if to == ty))
    }

    /// Whether the tree names the constant `name`.
    pub fn names(&self, name: &str) -> bool {
        self.constants().iter().any(|c| c.name == name)
    }

    /// The same tree with no node's type kept, a bound letter's among them:
    /// two terms Lean writes alike compare equal whatever types the writer
    /// knew of their parts.
    pub fn untyped(&self) -> Term {
        let mut out = self.clone();
        out.clear_types();
        out
    }

    fn clear_types(&mut self) {
        self.ty = None;
        if let TermKind::Quantified { letter_ty, .. }
        | TermKind::Bound { letter_ty, .. } = &mut self.kind
        {
            *letter_ty = LeanType::General;
        }
        for c in self.children_mut() {
            c.clear_types();
        }
    }

    /// The constants the tree names.
    pub fn constants(&self) -> Vec<&ConstRef> {
        self.walk()
            .into_iter()
            .filter_map(|t| match &t.kind {
                TermKind::Const(c) => Some(c),
                _ => None,
            })
            .collect()
    }
}

/// A letter not among `used`, made from `letter` by priming it, as Lean
/// writes a renamed bound variable; it joins `used`.
pub fn fresh_letter(letter: &str, used: &mut BTreeSet<String>) -> String {
    let mut new = format!("{letter}'");
    while used.contains(&new) {
        new.push('\'');
    }
    used.insert(new.clone());
    new
}
