//! The elaborator's rule tables: which set.mm lemma does each job.
//!
//! This is data, not code. Given the shape of what is wanted, a table names
//! the set.mm lemma that answers it: which lemma lifts an equation through
//! each constructor, which carries a membership from one number system to
//! another or through an operation, what a closed numeral is, and the
//! spellings in which set.mm and the page say one thing two ways.
//!
//! Growth goes here first. A pilot that meets a new difference between the
//! page and set.mm adds an entry, and the gate checks that every label here
//! is one set.mm has (`every_label`).
//!
//! No table is searched for a lemma that fits. A fact the page never writes
//! comes from the checker's record or the shared rules, and where set.mm
//! words that fact otherwise, `PHRASINGS` names the one lemma that turns
//! it into set.mm's wording.
//!
//! Where a table is looked up by key it is a slice searched in order; where
//! a table is walked, the order written is what the walk sees. Either way
//! the order is part of what a proof comes out as, so an entry is not moved
//! without a reason.

use std::fmt::{self, Debug, Formatter};

use num_rational::BigRational;
/// The digits and the constant set.mm names each by.
use num_traits::Signed;

pub const NUMERALS: [(&str, &str); 10] = [
    ("0", "cc0"),
    ("1", "c1"),
    ("2", "c2"),
    ("3", "c3"),
    ("4", "c4"),
    ("5", "c5"),
    ("6", "c6"),
    ("7", "c7"),
    ("8", "c8"),
    ("9", "c9"),
];

/// The constant set.mm names a digit by.
pub fn numeral_label(digit: u32) -> Option<&'static str> {
    NUMERALS.get(digit as usize).map(|(_, label)| *label)
}

/// The value of a digit's constant.
pub fn digit_of(label: &str) -> Option<u32> {
    NUMERALS
        .iter()
        .position(|(_, l)| *l == label)
        .map(|at| at as u32)
}

// Which lemma rewrites a subterm, by what encloses it and which hole it sits
// in. The tree decides; nothing is searched for. A claim may change in more
// than one place at once — the claim of an induction holds its variable
// several times — so the lemma is chosen by which operands change together
// as well as by what encloses them.
pub const CONGRUENCE: &[(&str, &[usize], &str)] = &[
    ("co", &[0], "oveq1d"),
    ("co", &[1], "oveq2d"),
    ("co", &[0, 1], "oveq12d"),
    ("co", &[2], "oveqd"),
    ("wbr", &[0], "breq1d"),
    ("wbr", &[1], "breq2d"),
    ("wbr", &[0, 1], "breq12d"),
    ("cfv", &[0], "fveq2d"),
    ("cfv", &[1], "fveq1d"),
    ("cfv", &[0, 1], "fveq12d"),
    // A pair, as the state of a define by recursion holds its values.
    ("cop", &[0], "opeq1d"),
    ("cop", &[1], "opeq2d"),
    ("cop", &[0, 1], "opeq12d"),
    // A triple, as a product of matrices holds the sizes it is taken at.
    ("cotp", &[0], "oteq1d"),
    ("cotp", &[1], "oteq2d"),
    ("cotp", &[2], "oteq3d"),
    ("cotp", &[0, 1, 2], "oteq123d"),
    ("wceq", &[0], "eqeq1d"),
    ("wceq", &[1], "eqeq2d"),
    ("wceq", &[0, 1], "eqeq12d"),
    ("wne", &[0], "neeq1d"),
    ("wne", &[1], "neeq2d"),
    ("wne", &[0, 1], "neeq12d"),
    ("wcel", &[0], "eleq1d"),
    ("wcel", &[1], "eleq2d"),
    ("wcel", &[0, 1], "eleq12d"),
    ("csu", &[0], "sumeq1d"),
    ("cprod", &[0], "prodeq1d"),
    // An integral's two ends, its letter first among what it holds. set.mm
    // has the two ends at once in deduction form, and each alone only
    // closed; `proved.mm` gives each alone as the others are.
    ("cdit", &[1], "gditgeq1d"),
    ("cdit", &[2], "gditgeq2d"),
    ("cdit", &[1, 2], "ditgeq12d"),
    ("cpw", &[0], "pweqd"),
    ("csn", &[0], "sneqd"),
    ("cneg", &[0], "negeqd"),
    // A transpose, (A·B)ᵀ with its product written over another field.
    ("ctpos", &[0], "tposeqd"),
    ("crn", &[0], "rneqd"),
    // A domain, as the sign of a permutation is built: pmSgn of its own.
    ("cdm", &[0], "dmeqd"),
    // A function given by recursion, whose step is a map of two arguments:
    // the rules of g⁽ᵏ⁾ hold g, which a "for all g" binds.
    ("cmpo", &[4], "mpoeq3dv"),
    ("cfrecs", &[2], "gfrecseq3d"),
    ("cun", &[0], "uneq1d"),
    ("cun", &[1], "uneq2d"),
    ("cun", &[0, 1], "uneq12d"),
    // A pair, as the two ends of an edge.
    ("cpr", &[0], "preq1d"),
    ("cpr", &[1], "preq2d"),
    ("cpr", &[0, 1], "preq12d"),
    ("cdif", &[0], "difeq1d"),
    ("cdif", &[1], "difeq2d"),
    ("cdif", &[0, 1], "difeq12d"),
    ("cin", &[0], "ineq1d"),
    ("cin", &[1], "ineq2d"),
    ("cin", &[0, 1], "ineq12d"),
    // A constant map, as a scalar times a matrix holds its scalar.
    ("cxp", &[0], "xpeq1d"),
    ("cxp", &[1], "xpeq2d"),
    ("cxp", &[0, 1], "xpeq12d"),
    ("wss", &[0], "sseq1d"),
    ("wss", &[1], "sseq2d"),
    ("wss", &[0, 1], "sseq12d"),
    ("wfn", &[0], "fneq1d"),
    ("wfn", &[1], "fneq2d"),
    ("wfn", &[0, 1], "fneq12d"),
    ("wa", &[0], "anbi1d"),
    ("wa", &[1], "anbi2d"),
    ("wa", &[0, 1], "anbi12d"),
    ("w3a", &[0], "3anbi1d"),
    ("w3a", &[1], "3anbi2d"),
    ("w3a", &[2], "3anbi3d"),
    ("w3a", &[0, 1], "3anbi12d"),
    ("w3a", &[0, 2], "3anbi13d"),
    ("w3a", &[1, 2], "3anbi23d"),
    ("w3a", &[0, 1, 2], "3anbi123d"),
    ("wo", &[0], "orbi1d"),
    ("wo", &[1], "orbi2d"),
    ("wo", &[0, 1], "orbi12d"),
    ("wb", &[0], "bibi1d"),
    ("wb", &[1], "bibi2d"),
    ("wb", &[0, 1], "bibi12d"),
    ("wn", &[0], "notbid"),
    // A universal over an `if ... then` changes both sides at once when the
    // name it binds stands on each of them.
    ("wi", &[0], "imbi1d"),
    ("wi", &[1], "imbi2d"),
    ("wi", &[0, 1], "imbi12d"),
    ("wral", &[0], "ralbidv"),
    ("wrex", &[0], "rexbidv"),
    // Over a domain spelt another way, as a defined name read as the set it
    // names; `congruence` takes these by name, since they order their
    // variables apart from the rest.
    ("wral", &[2], "raleqdv"),
    ("wrex", &[2], "rexeqdv"),
    ("wral", &[0, 2], "raleqbidv"),
    ("wrex", &[0, 2], "rexeqbidv"),
    ("crab", &[0], "rabbidva"),
    ("crab", &[2], "rabeqdv"),
    ("crab", &[0, 2], "rabeqbidv"),
    // A supremum of a set spelt another way, as a define's argument read.
    ("csup", &[0], "supeq1d"),
    ("cmpt", &[1], "mpteq1d"),
    // A map whose domain and rule change at once, as one written over the
    // index a recursion's step names.
    ("cmpt", &[1, 2], "mpteq12dv"),
    ("ciun", &[1], "iuneq1d"),
    // A function against the map its define names, and a rule by cases in
    // any of its three parts; given by name too.
    ("wf", &[2], "feq1d"),
    ("wf1o", &[2], "f1oeq1d"),
    // An image, in its function, its set, or both.
    ("cima", &[0], "imaeq1d"),
    ("cima", &[1], "imaeq2d"),
    ("cima", &[0, 1], "imaeq12d"),
    // A restriction, in its function, its set, or both, as "f is continuous
    // on D" holds f.
    ("cres", &[0], "reseq1d"),
    ("cres", &[1], "reseq2d"),
    ("cres", &[0, 1], "reseq12d"),
    ("cif", &[0], "ifbieq12d"),
    ("cif", &[1], "ifbieq12d"),
    ("cif", &[2], "ifbieq12d"),
    ("cif", &[0, 1], "ifbieq12d"),
    ("cif", &[0, 2], "ifbieq12d"),
    ("cif", &[1, 2], "ifbieq12d"),
    ("cif", &[0, 1, 2], "ifbieq12d"),
    // And the same over every set there is, which a `let X be a set`
    // quantifies and the subsets proof inducts under.
    ("wal", &[0], "albidv"),
];

pub fn congruence(label: &str, slots: &[usize]) -> Option<&'static str> {
    CONGRUENCE
        .iter()
        .find(|(l, s, _)| *l == label && *s == slots)
        .map(|(_, _, lemma)| *lemma)
}

// An equation of functions carried into the statement that one is
// one-to-one, or onto: set.mm states these two closed, with no deduction
// form for `CONGRUENCE`, so the elaborator puts the equation's scope in
// front of the law by `syl`.
pub const FUNCTION_LAWS: &[(&str, &str)] = &[("wf1", "f1eq1"), ("wfo", "foeq1")];

/// The closed law carrying a change of the function, its third place, into
/// `label`'s statement, where `FUNCTION_LAWS` has one.
pub fn function_law(label: &str, slots: &[usize]) -> Option<&'static str> {
    FUNCTION_LAWS
        .iter()
        .find(|(l, _)| *l == label && slots == [2])
        .map(|(_, law)| *law)
}

// A function's type whose domain, codomain or function changes, in any of
// the three: each law takes the three equations, function first, then
// domain, then codomain.
pub const TYPE_LAWS: &[(&str, &str)] = &[
    ("wf", "feq123d"),
    ("wf1", "f1eq123d"),
    ("wfo", "foeq123d"),
    ("wf1o", "f1oeq123d"),
];

/// The law carrying equations of the domain, codomain and function into
/// `label`'s statement of a function's type, where `TYPE_LAWS` has one.
pub fn type_law(label: &str) -> Option<&'static str> {
    lookup(TYPE_LAWS, label)
}

/// The constructors that take a function, operation or relation as an
/// operand.
pub const WRAPS: [&str; 3] = ["co", "wbr", "cfv"];

// Lifting a closed biconditional through one level of a term. The deduction
// forms `congruence` uses take the scope as an antecedent; these take
// nothing, which is what a renaming needs.
pub const RENAMED: &[(&str, usize, &str)] = &[
    ("wa", 0, "anbi1i"),
    ("wa", 1, "anbi2i"),
    ("wi", 0, "imbi1i"),
    ("wi", 1, "imbi2i"),
    ("wb", 0, "bibi1i"),
    ("wb", 1, "bibi2i"),
    ("wo", 0, "orbi1i"),
    ("wo", 1, "orbi2i"),
    ("wn", 0, "notbii"),
];

pub fn renamed(label: &str, slot: usize) -> Option<&'static str> {
    RENAMED
        .iter()
        .find(|(l, s, _)| *l == label && *s == slot)
        .map(|(_, _, lemma)| *lemma)
}

/// A constructor that binds a letter, and what the elaborator knows of it:
/// where its parts stand among its parts as set.mm orders them, the closed
/// lemmas changing each, and which of the ways of renaming or walking a
/// bound letter take it. None of the lemmas leans on ax-13; the `w` on a
/// letter lemma's name is set.mm's version that does not.
pub struct Binder {
    pub label: &'static str,
    /// Where its letter stands; None for a binder the table places no
    /// letter of.
    pub letter: Option<usize>,
    /// Where the set its letter runs over stands, for a binder the renaming
    /// of every letter a term binds walks (`walked`) over a set.
    pub domain: Option<usize>,
    /// Where its body stands, for a binder the renaming of every letter a
    /// term binds walks (`walked`); None for one it does not.
    pub body: Option<usize>,
    /// Changes the letter, given the bodies tied at x = y. A map of two
    /// arguments, a matrix a define writes entry by entry, is renamed in
    /// both its letters at once through the rule with the first renamed
    /// (`class_alpha`).
    pub letter_lemma: &'static str,
    /// Changes the body, the letter kept, for a binder the renaming walks.
    pub body_lemma: Option<&'static str>,
    /// Changes the set the letter runs over: none for a description, whose
    /// lemma set.mm keeps in a mathbox.
    pub domain_lemma: Option<&'static str>,
    /// Whether two formulas it builds are renamed one into the other part
    /// by part (`renaming`): the body by `body_lemma`, then the letter by
    /// `letter_lemma`. A change carried under it keeps its letter apart
    /// from the scope, and a definition whose right side it heads takes
    /// the letter it binds.
    pub renamed_by_parts: bool,
    /// Whether two of it over other letters, with bodies that differ
    /// otherwise too, are both moved to one letter nothing holds and walked
    /// there (`over_spare_letter`), at `letter`.
    pub over_spare_letter: bool,
    /// Whether it builds a class, two of which differing in the letter
    /// they bind are one by `letter_lemma` (`class_renamed`). A map in a
    /// theorem the subsets proof cites binds `o` where the define it is
    /// compared with binds `l`, and those are one class; so are a defined
    /// sum's rule over `i` and the same sum a line writes over `j`.
    pub class: bool,
}

pub const BINDERS: &[Binder] = &[
    Binder {
        label: "wral",
        letter: Some(1),
        domain: Some(2),
        body: Some(0),
        letter_lemma: "cbvralvw",
        body_lemma: Some("ralbii"),
        domain_lemma: Some("raleqi"),
        renamed_by_parts: true,
        over_spare_letter: true,
        class: false,
    },
    Binder {
        label: "wrex",
        letter: Some(1),
        domain: Some(2),
        body: Some(0),
        letter_lemma: "cbvrexvw",
        body_lemma: Some("rexbii"),
        domain_lemma: Some("rexeqi"),
        renamed_by_parts: true,
        over_spare_letter: true,
        class: false,
    },
    Binder {
        label: "wal",
        letter: Some(1),
        domain: None,
        body: Some(0),
        letter_lemma: "cbvalvw",
        body_lemma: Some("albii"),
        domain_lemma: None,
        renamed_by_parts: true,
        over_spare_letter: false,
        class: false,
    },
    Binder {
        label: "wex",
        letter: Some(1),
        domain: None,
        body: Some(0),
        letter_lemma: "cbvexvw",
        body_lemma: Some("exbii"),
        domain_lemma: None,
        renamed_by_parts: false,
        over_spare_letter: false,
        class: false,
    },
    Binder {
        label: "crab",
        letter: Some(1),
        domain: Some(2),
        body: Some(0),
        letter_lemma: "cbvrabv",
        body_lemma: Some("rabbii"),
        domain_lemma: Some("rabeqi"),
        renamed_by_parts: false,
        over_spare_letter: true,
        class: true,
    },
    Binder {
        label: "crio",
        letter: Some(1),
        domain: Some(2),
        body: Some(0),
        letter_lemma: "cbvriotavw",
        body_lemma: Some("riotabiia"),
        domain_lemma: None,
        renamed_by_parts: false,
        over_spare_letter: true,
        class: true,
    },
    Binder {
        label: "cmpt",
        letter: Some(0),
        domain: Some(1),
        body: Some(2),
        letter_lemma: "cbvmptv",
        body_lemma: Some("mpteq2ia"),
        domain_lemma: Some("mpteq1i"),
        renamed_by_parts: false,
        over_spare_letter: true,
        class: true,
    },
    Binder {
        label: "csu",
        letter: Some(2),
        domain: Some(0),
        body: Some(1),
        letter_lemma: "cbvsumv",
        body_lemma: Some("sumeq2i"),
        domain_lemma: Some("sumeq1i"),
        renamed_by_parts: false,
        over_spare_letter: true,
        class: true,
    },
    Binder {
        label: "cmpo",
        letter: None,
        domain: None,
        body: None,
        letter_lemma: "cbvmpov",
        body_lemma: None,
        domain_lemma: None,
        renamed_by_parts: false,
        over_spare_letter: false,
        class: true,
    },
    Binder {
        label: "cprod",
        letter: Some(2),
        domain: Some(0),
        body: Some(1),
        letter_lemma: "cbvprodv",
        body_lemma: Some("prodeq2i"),
        domain_lemma: Some("prodeq1i"),
        renamed_by_parts: false,
        over_spare_letter: true,
        class: true,
    },
    Binder {
        label: "ciun",
        letter: None,
        domain: None,
        body: None,
        letter_lemma: "cbviunv",
        body_lemma: None,
        domain_lemma: None,
        renamed_by_parts: false,
        over_spare_letter: false,
        class: true,
    },
    Binder {
        label: "ciin",
        letter: None,
        domain: None,
        body: None,
        letter_lemma: "cbviinv",
        body_lemma: None,
        domain_lemma: None,
        renamed_by_parts: false,
        over_spare_letter: false,
        class: true,
    },
    Binder {
        label: "cdit",
        letter: Some(0),
        domain: None,
        body: None,
        letter_lemma: "cbvditgv",
        body_lemma: None,
        domain_lemma: None,
        renamed_by_parts: false,
        over_spare_letter: true,
        class: true,
    },
];

/// The binder `label` builds, where `BINDERS` has it.
pub fn binder(label: &str) -> Option<&'static Binder> {
    BINDERS.iter().find(|b| b.label == label)
}

/// A binder as a renaming of every letter a term binds meets it
/// (`Elaborator::letters_renamed`), one whose letter, body and body lemma
/// `BINDERS` holds: where its letter, the set its letter runs over and its
/// body stand, and the closed lemmas changing each.
#[derive(Clone, Copy)]
pub struct Walked {
    pub label: &'static str,
    pub letter: usize,
    pub domain: Option<usize>,
    pub body: usize,
    pub letter_lemma: &'static str,
    pub body_lemma: &'static str,
    pub domain_lemma: Option<&'static str>,
}

/// The binder `label` builds, where the renaming of every letter a term
/// binds walks it (`Walked`).
pub fn walked(label: &str) -> Option<Walked> {
    let b = binder(label)?;
    Some(Walked {
        label: b.label,
        letter: b.letter?,
        domain: b.domain,
        body: b.body?,
        letter_lemma: b.letter_lemma,
        body_lemma: b.body_lemma?,
        domain_lemma: b.domain_lemma,
    })
}

// A conditional class carried across a change in any one of its parts,
// closed: the parts left alone are given as themselves.
pub const IF_LIFT: &[(&str, usize, &str)] = &[
    ("cif", 0, "ifbieq12i"),
    ("cif", 1, "ifbieq12i"),
    ("cif", 2, "ifbieq12i"),
];

// The lemma that changes what a class binding a letter (`Binder::class`)
// says of each member, its letter kept, closed: where one binder sits
// inside another, the inner is
// renamed first and carried up through the outer by this, and the outer
// renamed after.
pub const CLASS_BODY: &[(&str, &str)] = &[
    ("cmpt", "mpteq2ia"),
    ("csu", "sumeq2i"),
    ("cprod", "prodeq2i"),
    ("ciun", "iuneq2i"),
    ("ciin", "iineq2i"),
];

// The lemmas that carry a change into an indexed sum's or product's term,
// under its letter's membership of the range, in deduction form: the term
// alone, and the range and the term together.
pub const INDEXED_BODY: &[(&str, (&str, &str))] = &[
    ("csu", ("sumeq2dv", "sumeq12dv")),
    ("cprod", ("prodeq2dv", "prodeq12dv")),
];

// A statement about classes carried across one class spelt with other bound
// letters, closed, by the predicate and the place: `eqeq1i` makes `A = B`
// into ( A = C <-> B = C ). What a renaming of the letters a class binds
// inside a statement is lifted through.
pub const PREDICATE_LIFT: &[(&str, usize, &str)] = &[
    ("wceq", 0, "eqeq1i"),
    ("wceq", 1, "eqeq2i"),
    ("wcel", 0, "eleq1i"),
    ("wcel", 1, "eleq2i"),
    ("wss", 0, "sseq1i"),
    ("wss", 1, "sseq2i"),
    ("wbr", 0, "breq1i"),
    ("wbr", 1, "breq2i"),
    ("wfn", 0, "fneq1i"),
    ("wf", 0, "feq2i"),
    ("wf", 1, "gfeq3i"),
    ("wf", 2, "feq1i"),
    ("wf1", 2, "gf1eq1i"),
    ("wfo", 2, "gfoeq1i"),
];

// Carrying an equality of two classes up through one place of a term,
// closed, by the constructor and the place: what two terms spelling one
// class with different bound letters inside are shown equal by. The places
// are the kernel term's, in the order its constructor takes them.
pub const CLASS_LIFT: &[(&str, usize, &str)] = &[
    ("cdif", 0, "difeq1i"),
    ("cdif", 1, "difeq2i"),
    ("crn", 0, "rneqi"),
    ("cfv", 0, "fveq2i"),
    ("cfv", 1, "fveq1i"),
    ("cfrecs", 2, "gfrecseq3i"),
    ("cdm", 0, "dmeqi"),
    ("cun", 0, "uneq1i"),
    ("cun", 1, "uneq2i"),
    ("cin", 0, "ineq1i"),
    ("cin", 1, "ineq2i"),
    ("co", 0, "oveq1i"),
    ("co", 1, "oveq2i"),
    ("cpw", 0, "pweqi"),
    ("csn", 0, "sneqi"),
    ("cima", 0, "imaeq1i"),
    ("cima", 1, "imaeq2i"),
    ("cres", 0, "reseq1i"),
    ("cres", 1, "reseq2i"),
];

// A binder's domain changed, its body kept, closed.
pub const DOMAIN: &[(&str, &str)] = &[
    ("wral", "raleqi"),
    ("wrex", "rexeqi"),
    ("cmpt", "mpteq1i"),
    ("crab", "rabeqi"),
];

/// Look a label up in a table of pairs.
pub fn lookup<V: Copy>(table: &[(&str, V)], key: &str) -> Option<V> {
    table.iter().find(|(k, _)| *k == key).map(|(_, v)| *v)
}

/// How a biconditional was joined to what follows it: through an
/// implication, through a biconditional, or through a biconditional a lemma
/// states the other way round from the way a step reaches it.
///
/// The last is no label, so a statement built from it would not spell,
/// which is what stops a second antecedent being folded past one read this
/// way.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Join {
    Implies,
    Iff,
    Turned,
}

// Which lemma discharges one thing a lemma asked, by how that thing was
// joined to what follows it and whether the lemma is still bare. The first
// is composed with the lemma itself; every later one is applied to what the
// last already deduced.
pub fn discharge(join: Join, bare: bool) -> &'static str {
    match (join, bare) {
        (Join::Implies, true) => "syl",
        (Join::Implies, false) => "mpd",
        (Join::Iff, true) => "sylib",
        (Join::Iff, false) => "mpbid",
        (Join::Turned, true) => "sylibr",
        (Join::Turned, false) => "mpbird",
    }
}

// A claim `P → Q` from a biconditional between P and Q: the lemma taking it
// from left to right, then the one from right to left.
pub const ONE_WAY: (&str, &str) = ("biimpd", "biimprd");

// Instantiating a universal, by the binder: the lemma, the variable it names
// the domain by, and the domain where the binder names none. A restricted
// universal wants its term in the set it runs over, and an unrestricted one
// wants it only to be a set.
pub struct Instance {
    pub lemma: &'static str,
    pub domain_var: &'static str,
    pub domain: Option<&'static str>,
}

pub const INSTANCES: &[(&str, Instance)] = &[
    (
        "wral",
        Instance {
            lemma: "rspcv",
            domain_var: "B",
            domain: None,
        },
    ),
    (
        "wal",
        Instance {
            lemma: "spcgv",
            domain_var: "V",
            domain: Some("cvv"),
        },
    ),
];

// Which transitivity folds one link of a calculation into the run above it,
// by what each of the two claims is. Two relations in a row are folded by
// `ORDER_FOLDING`, which asks for the relations themselves.
pub const FOLDING: &[((&str, &str), &str)] = &[
    (("wceq", "wceq"), "eqtrd"),
    (("wceq", "wbr"), "eqbrtrd"),
    (("wbr", "wceq"), "breqtrd"),
];

pub fn folding(first: &str, second: &str) -> Option<&'static str> {
    FOLDING
        .iter()
        .find(|((a, b), _)| *a == first && *b == second)
        .map(|(_, lemma)| *lemma)
}

/// How two order links in a row fold into one.
pub struct OrderFold {
    /// The relation of the run above.
    pub above: &'static str,
    /// The relation of the link.
    pub link: &'static str,
    /// The transitivity that folds them, which asks that the three terms be
    /// real, before the two links.
    pub lemma: &'static str,
    /// The same transitivity over ℝ*, whose memberships each link gives
    /// (`lerelxr`, `ltrelxr`), taking its hypotheses in the same order.
    pub extended: &'static str,
    /// The relation they fold into.
    pub folded: &'static str,
}

/// The set.mm theorem that an order relates only extended reals, by the
/// order's label: `<_ C_ ( RR* X. RR* )`.
pub const ORDER_FIELD: &[(&str, &str)] = &[("cle", "lerelxr"), ("clt", "ltrelxr")];

// ≤ then ≤ is ≤, and a < anywhere makes it <.
pub const ORDER_FOLDING: &[OrderFold] = &[
    OrderFold {
        above: "cle",
        link: "cle",
        lemma: "letrd",
        extended: "xrletrd",
        folded: "cle",
    },
    OrderFold {
        above: "clt",
        link: "clt",
        lemma: "lttrd",
        extended: "xrlttrd",
        folded: "clt",
    },
    OrderFold {
        above: "clt",
        link: "cle",
        lemma: "ltletrd",
        extended: "xrltletrd",
        folded: "clt",
    },
    OrderFold {
        above: "cle",
        link: "clt",
        lemma: "lelttrd",
        extended: "xrlelttrd",
        folded: "clt",
    },
];

/// How a run whose relation is `above` folds a link whose relation is
/// `link`; None where no transitivity does.
pub fn order_folding(above: &str, link: &str) -> Option<&'static OrderFold> {
    ORDER_FOLDING
        .iter()
        .find(|fold| fold.above == above && fold.link == link)
}

/// The relation a run whose relation is `above` and a link whose relation is
/// `link` make together, each `wceq`, `cle` or `clt`, a chain going up: two
/// equations an equation, an equation beside an order that order
/// (`FOLDING`), and two orders what `ORDER_FOLDING` folds them into. None
/// for any other pair.
pub fn link_composed(above: &str, link: &str) -> Option<&'static str> {
    const ORDERS: [&str; 2] = ["cle", "clt"];
    match (above, link) {
        ("wceq", "wceq") => Some("wceq"),
        ("wceq", order) | (order, "wceq") => ORDERS.into_iter().find(|o| *o == order),
        (above, link) => order_folding(above, link).map(|fold| fold.folded),
    }
}

// A fact that conjoins several things says each of them, and the steps below
// cite them one at a time: an `obtain` hands over one body saying that q is
// positive, that x is p over q, and that nothing divides both.
pub const SPLIT: &[(&str, &[&str])] = &[
    ("wa", &["simpl", "simpr"]),
    ("w3a", &["simp1", "simp2", "simp3"]),
];
// And the other direction: what conjoins a proof of each part into a proof
// of the whole. `SPLIT` is read where a fact is taken apart and this where a
// goal is put together, and both are asked by label so that a shape neither
// names is left alone.
pub const JOIN: &[(&str, &str)] = &[("wa", "jca"), ("w3a", "3jca")];

// What closes an induction, by the set the name inducted on runs over, and
// where that lemma starts. The two have the same six hypotheses in the same
// order and differ only in the set and the base, so choosing between them is
// choosing a label. Which one a proof wants is not the text's to say twice:
// `let n ∈ ℕ₀` already says it, and `starting at` is checked against it.
pub const INDUCTION: &[(&str, (&str, &str))] =
    &[("cn", ("nnindd", "c1")), ("cn0", ("nn0indd", "cc0"))];

// How set.mm names that a digit belongs to a number system, by the system.
// The label is the digit and this suffix throughout — `2z`, `1nn`, `0re` —
// so what a system needs here is how its name is spelt in that label and
// nothing else.
pub const SYSTEMS: &[(&str, &str)] = &[
    ("cc", "cn"),
    ("cr", "re"),
    ("cz", "z"),
    ("cn", "nn"),
    ("cn0", "nn0"),
    ("cq", "q"),
];
// The lemma that puts a sum, difference, product or power in a number system
// from its parts being there, by operator and system; a power's exponent is
// in ℕ₀ whatever the system. A compound's membership is built from its
// atoms' this way, so an atom's is the step's own line where it wrote one.
// set.mm states ℚ's in closed form, `( ( A e. QQ /\ B e. QQ ) -> ... )`,
// and the others in deduction form; the elaborator applies either.
pub const CLOSED: &[((&str, &str), &str)] = &[
    (("caddc", "cc"), "addcld"),
    (("cmin", "cc"), "subcld"),
    (("cmul", "cc"), "mulcld"),
    (("cexp", "cc"), "expcld"),
    (("caddc", "cr"), "readdcld"),
    (("cmin", "cr"), "resubcld"),
    (("cmul", "cr"), "remulcld"),
    (("cexp", "cr"), "reexpcld"),
    (("caddc", "cz"), "zaddcld"),
    (("cmin", "cz"), "zsubcld"),
    (("cmul", "cz"), "zmulcld"),
    (("cexp", "cz"), "zexpcld"),
    (("caddc", "cn"), "nnaddcld"),
    (("cmul", "cn"), "nnmulcld"),
    (("cexp", "cn"), "nnexpcld"),
    (("caddc", "cn0"), "nn0addcld"),
    (("cmul", "cn0"), "nn0mulcld"),
    (("cexp", "cn0"), "nn0expcld"),
    (("caddc", "cq"), "qaddcl"),
    (("cmin", "cq"), "qsubcl"),
    (("cmul", "cq"), "qmulcl"),
    (("cexp", "cq"), "qexpcl"),
];

pub fn closed(op: &str, system: &str) -> Option<&'static str> {
    CLOSED
        .iter()
        .find(|((o, s), _)| *o == op && *s == system)
        .map(|(_, lemma)| *lemma)
}

pub const NEGATED: &[(&str, &str)] = &[
    ("cc", "negcld"),
    ("cr", "renegcld"),
    ("cz", "znegcld"),
    ("cq", "qnegcl"),
];
// A quotient asks a third thing of its parts, that the divisor is not zero,
// so it is closed only where the caller says how that is shown.
pub const DIVIDED: &[(&str, &str)] =
    &[("cc", "divcld"), ("cr", "redivcld"), ("cq", "qdivcl")];

/// An operation whose value is a whole number when its parts are in the
/// systems named, whatever system its parts are asked in: the lemma says
/// the value is in ℕ₀, and a bridge carries it to the system wanted.
pub struct Whole {
    /// The operation's constant, at the head of the term.
    pub op: &'static str,
    /// The closed lemma, `( ( A e. X /\ B e. Y ) -> ( A op B ) e. NN0 )`.
    pub lemma: &'static str,
    /// The left part.
    pub left: WholePart,
    /// The right part.
    pub right: WholePart,
}

/// A part of a `Whole` operation, as its lemma asks it.
pub struct WholePart {
    /// The lemma's variable for the part, `N` of `bccl`.
    pub var: &'static str,
    /// The system the lemma asks the part in, `cn0`.
    pub system: &'static str,
}

// A binomial coefficient of a whole number and an integer, the greatest
// common divisor and least common multiple of two integers, and an integer
// modulo a natural number.
pub const WHOLE: &[Whole] = &[
    Whole {
        op: "cbc",
        lemma: "bccl",
        left: WholePart {
            var: "N",
            system: "cn0",
        },
        right: WholePart {
            var: "K",
            system: "cz",
        },
    },
    Whole {
        op: "cgcd",
        lemma: "gcdcl",
        left: WholePart {
            var: "M",
            system: "cz",
        },
        right: WholePart {
            var: "N",
            system: "cz",
        },
    },
    Whole {
        op: "clcm",
        lemma: "lcmcl",
        left: WholePart {
            var: "M",
            system: "cz",
        },
        right: WholePart {
            var: "N",
            system: "cz",
        },
    },
    Whole {
        op: "cmo",
        lemma: "zmodcl",
        left: WholePart {
            var: "A",
            system: "cz",
        },
        right: WholePart {
            var: "B",
            system: "cn",
        },
    },
];

// Which number sets lie inside which, each with the lemma saying so of a
// member (`SYNTAX.md`: a line said of every member of a set says it of every
// member of a set inside that one). One table, read by the checker and the
// elaborator alike, and declared rather than searched.
pub const SYSTEM_OF: &[(&str, &str)] = &[
    ("ℕ", "cn"),
    ("ℕ₀", "cn0"),
    ("ℤ", "cz"),
    ("ℚ", "cq"),
    ("ℝ", "cr"),
    ("ℂ", "cc"),
];

pub fn system_of(sign: &str) -> Option<&'static str> {
    lookup(SYSTEM_OF, sign)
}

/// A number system, the six set.mm names and the page writes as ℕ, ℕ₀, ℤ,
/// ℚ, ℝ and ℂ. The tables here are written in set.mm's labels, which the
/// gate holds to set.mm (`labels`), and a system is read from and spelt as
/// its label; code that asks what a system is, rather than spells a term
/// with it, holds one of these.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum System {
    N,
    N0,
    Z,
    Q,
    R,
    C,
}

impl System {
    /// set.mm's label for it: `cn`, `cn0`, `cz`, `cq`, `cr`, `cc`.
    pub fn label(self) -> &'static str {
        match self {
            System::N => "cn",
            System::N0 => "cn0",
            System::Z => "cz",
            System::Q => "cq",
            System::R => "cr",
            System::C => "cc",
        }
    }

    /// The page's sign for it: ℕ, ℕ₀, ℤ, ℚ, ℝ, ℂ.
    pub fn sign(self) -> &'static str {
        match self {
            System::N => "ℕ",
            System::N0 => "ℕ₀",
            System::Z => "ℤ",
            System::Q => "ℚ",
            System::R => "ℝ",
            System::C => "ℂ",
        }
    }

    /// Whether a rational value is a member, by `METHODS.md`'s tests on a
    /// closed number's value.
    pub fn admits(self, value: &BigRational) -> bool {
        match self {
            System::N => value.is_integer() && value.is_positive(),
            System::N0 => value.is_integer() && !value.is_negative(),
            System::Z => value.is_integer(),
            System::Q | System::R | System::C => true,
        }
    }

    /// The system set.mm's label names; None for any other label.
    pub fn of_label(label: &str) -> Option<System> {
        match label {
            "cn" => Some(System::N),
            "cn0" => Some(System::N0),
            "cz" => Some(System::Z),
            "cq" => Some(System::Q),
            "cr" => Some(System::R),
            "cc" => Some(System::C),
            _ => None,
        }
    }

    /// The system the page's sign names, `ℝ`; None for any other text
    /// (`SYSTEM_OF`).
    pub fn of_sign(sign: &str) -> Option<System> {
        system_of(sign).and_then(System::of_label)
    }

    /// `within` where either may be no number system, a set the page wrote
    /// that is none of them: two such are one as far as the table is
    /// concerned, as `within_path` has them.
    pub fn maybe_within(small: Option<System>, big: Option<System>) -> bool {
        match (small, big) {
            (Some(small), Some(big)) => small.within(big),
            (None, None) => true,
            _ => false,
        }
    }

    /// Whether every member of this system is one of `big` (`WITHIN`): a
    /// system is within itself.
    pub fn within(self, big: System) -> bool {
        self == big
            || lookup(WITHIN, self.label()).is_some_and(|row| {
                row.iter().any(|(middle, _)| {
                    System::of_label(middle).is_some_and(|m| m.within(big))
                })
            })
    }
}

pub const WITHIN: &[(&str, &[(&str, &str)])] = &[
    (
        "cn",
        &[
            ("cn0", "nnnn0"),
            ("cz", "nnz"),
            ("cq", "nnq"),
            ("cr", "nnre"),
            ("cc", "nncn"),
        ],
    ),
    ("cn0", &[("cz", "nn0z"), ("cr", "nn0re"), ("cc", "nn0cn")]),
    ("cz", &[("cq", "zq"), ("cr", "zre"), ("cc", "zcn")]),
    ("cq", &[("cr", "qre"), ("cc", "qcn")]),
    ("cr", &[("cc", "recn")]),
];

/// One number system inside another, said of the systems themselves: the
/// smaller, the larger, and the lemma that says so.
pub struct Inside {
    pub small: &'static str,
    pub big: &'static str,
    pub lemma: &'static str,
}

// Every pair `WITHIN` reaches, directly or by way of another system, said
// of the sets: what carries a function's type to a wider codomain, h : X →
// ℝ from h : X → ℕ by `fssd` (`SYNTAX.md`, a line giving a function's type).
pub const INSIDE: &[Inside] = &[
    Inside {
        small: "cn",
        big: "cn0",
        lemma: "nnssnn0",
    },
    Inside {
        small: "cn",
        big: "cz",
        lemma: "nnssz",
    },
    Inside {
        small: "cn",
        big: "cq",
        lemma: "nnssq",
    },
    Inside {
        small: "cn",
        big: "cr",
        lemma: "nnssre",
    },
    Inside {
        small: "cn",
        big: "cc",
        lemma: "nnsscn",
    },
    Inside {
        small: "cn0",
        big: "cz",
        lemma: "nn0ssz",
    },
    Inside {
        small: "cn0",
        big: "cq",
        lemma: "nn0ssq",
    },
    Inside {
        small: "cn0",
        big: "cr",
        lemma: "nn0ssre",
    },
    Inside {
        small: "cn0",
        big: "cc",
        lemma: "nn0sscn",
    },
    Inside {
        small: "cz",
        big: "cq",
        lemma: "zssq",
    },
    Inside {
        small: "cz",
        big: "cr",
        lemma: "zssre",
    },
    Inside {
        small: "cz",
        big: "cc",
        lemma: "zsscn",
    },
    Inside {
        small: "cq",
        big: "cr",
        lemma: "qssre",
    },
    Inside {
        small: "cq",
        big: "cc",
        lemma: "qsscn",
    },
    Inside {
        small: "cr",
        big: "cc",
        lemma: "ax-resscn",
    },
];

/// What carries a function's type to a codomain its own is inside.
pub const WIDER_TYPE: &str = "fssd";

/// A number system that is the integers from a numeral on, as a series runs
/// its letter over it: the system, the numeral, and the lemma that says the
/// two are one set, NN = ( ZZ>= ` 1 ).
pub struct UpperIntegers {
    pub system: &'static str,
    pub start: &'static str,
    pub lemma: &'static str,
}

pub const UPPER_INTEGERS: &[UpperIntegers] = &[
    UpperIntegers {
        system: "cn",
        start: "c1",
        lemma: "nnuz",
    },
    UpperIntegers {
        system: "cn0",
        start: "cc0",
        lemma: "nn0uz",
    },
];

/// Something else a membership says of its term (`IMPLIED`).
pub struct ImpliedFact {
    /// The fact as the page writes it, with x for the term, `x ≥ 1`.
    pub form: &'static str,
    /// The lemma that says it, `nnge1`.
    pub lemma: &'static str,
}

// What else a membership says of its term, as the page writes it with x for
// the term, and the lemma that says it (`SYNTAX.md`, what a membership line
// says).
pub const IMPLIED: &[(&str, &[ImpliedFact])] = &[
    (
        "cn",
        &[
            ImpliedFact {
                form: "x ≥ 1",
                lemma: "nnge1",
            },
            ImpliedFact {
                form: "x > 0",
                lemma: "nngt0",
            },
            ImpliedFact {
                form: "x ≠ 0",
                lemma: "nnne0",
            },
        ],
    ),
    (
        "cn0",
        &[ImpliedFact {
            form: "x ≥ 0",
            lemma: "nn0ge0",
        }],
    ),
];

pub fn implied(system: Option<&str>) -> &'static [ImpliedFact] {
    system.and_then(|s| lookup(IMPLIED, s)).unwrap_or(&[])
}

// The notations that say something of a function with its type, `f : A →
// B is one-to-one`, and so say the type `f : A → B` too: the notation, and
// the lemma that says it.
pub const TYPED_BY: &[(&str, &str)] = &[
    ("one-to-one", "f1f"),
    ("onto", "fof"),
    ("one-to-one-onto", "f1of"),
];

/// The notation that writes a function's type alone, `f : A → B`.
pub const FUNCTION_TYPE: &str = "function-type";

// What a membership of a range {a, …, b} says of its term besides itself, as
// the page writes it with x for the term, and the lemma that says it
// (`SYNTAX.md`, a line saying a term is in a range says its bounds).
pub const RANGE_BOUNDS: &[(&str, &str)] = &[("a ≤ x", "elfzle1"), ("x ≤ b", "elfzle2")];

/// One fact the page may write in two forms: a line of the first form also
/// says the second, and the lemma says it.
#[derive(PartialEq, Eq)]
pub struct SaidOtherwise {
    /// The form a line writes, in the page's notation.
    pub written: &'static str,
    /// What that line also says.
    pub also: &'static str,
    /// The lemma from the first to the second. Where its antecedent is a
    /// conjunction whose first part is a membership, as `gsspw`'s set is a
    /// set and `glineon`'s point is a complex number, the build settles that
    /// part from the facts (`implied`).
    pub lemma: &'static str,
    /// Mathlib's lemma from the first to the second; None where Lean writes
    /// the two alike, as `X ⊆ S` is `X ∈ Set.powerset S` by definition, so
    /// a proof of either is a proof of the other.
    pub lean: Option<&'static str>,
    /// Whether the second form is the standard spelling of the first, as two
    /// trees are compared in (`matching::standardized`): `x ∈ 𝒫S` of `x ⊆
    /// S`, and "P ∈ line AB" of "P is on line AB".
    pub to_standard: bool,
}

/// The two forms, `x ⊆ S as x ∈ 𝒫S`: what a checker's record says of a
/// fact carried to its other form.
impl Debug for SaidOtherwise {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{} as {}", self.written, self.also)
    }
}

/// A family of facts written in two forms, with the sorts of the letters
/// its forms are written in.
pub struct OtherForms {
    pub letters: &'static [FormLetter],
    pub forms: &'static [SaidOtherwise],
    /// The set.mm lemma saying the two forms are one, `↔`, for a letter
    /// bound where they stand: the build crosses by it under a "for all"
    /// where the record notes the other form there (`Row::OtherForm`), and
    /// by the forms' own lemmas at the top of a fact.
    pub both_ways: &'static str,
    /// The notation of the phrase define the forms are written in, where
    /// one is: the family is read only by a grammar that holds the phrase,
    /// since without it no line can write the forms.
    pub phrase: Option<&'static str>,
}

/// The notation `define on-line` in `corpus/stdlib/geometry.proof` makes,
/// "P is on line AB", by the name a phrase define's notation takes.
pub const ON_LINE_PHRASE: &str = "stdlib/geometry/on-line";

/// A letter a family of other forms is written in, and its sort.
#[derive(Debug)]
pub struct FormLetter {
    pub name: &'static str,
    /// The sort's name, as `Sort::of` reads it.
    pub sort: &'static str,
}

/// A part of a set is a member of its power set, and the other way round.
pub const PARTS: OtherForms = OtherForms {
    both_ways: "elpwg",
    phrase: None,
    letters: &[
        FormLetter {
            name: "x",
            sort: "set",
        },
        FormLetter {
            name: "S",
            sort: "set",
        },
    ],
    forms: &[
        SaidOtherwise {
            written: "x ⊆ S",
            also: "x ∈ 𝒫S",
            lemma: "gsspw",
            lean: None,
            to_standard: true,
        },
        SaidOtherwise {
            written: "x ∈ 𝒫S",
            also: "x ⊆ S",
            lemma: "elpwi",
            lean: None,
            to_standard: false,
        },
    ],
};

/// A point on line AB is a member of line AB, the set, and the other way
/// round, and so is a point not on it (`def:stdlib/geometry/line`).
pub const ON_LINE: OtherForms = OtherForms {
    both_ways: "glinel",
    phrase: Some(ON_LINE_PHRASE),
    letters: &[
        FormLetter {
            name: "P",
            sort: "point",
        },
        FormLetter {
            name: "A",
            sort: "point",
        },
        FormLetter {
            name: "B",
            sort: "point",
        },
    ],
    forms: &[
        SaidOtherwise {
            written: "P is on line AB",
            also: "P ∈ line AB",
            lemma: "glineel",
            lean: None,
            to_standard: true,
        },
        SaidOtherwise {
            written: "P ∈ line AB",
            also: "P is on line AB",
            lemma: "glineon",
            lean: None,
            to_standard: false,
        },
        SaidOtherwise {
            written: "P is not on line AB",
            also: "P ∉ line AB",
            lemma: "glinenel",
            lean: None,
            to_standard: true,
        },
        SaidOtherwise {
            written: "P ∉ line AB",
            also: "P is not on line AB",
            lemma: "glinenon",
            lean: None,
            to_standard: false,
        },
    ],
};

/// Every fact the page may write in two forms, each line of one answering
/// for the other. The checker reads the forms, the elaborator the lemmas.
pub const OTHER_FORMS: &[&OtherForms] = &[&PARTS, &ON_LINE];

/// A system a range lies inside, from the numeral it starts at
/// (`RANGE_WITHIN`).
pub struct RangeWithin {
    /// The system, by its set.mm label.
    pub system: &'static str,
    /// The numeral the range must start at, by its label; None for any.
    pub first: Option<&'static str>,
    /// set.mm's lemma putting a member of the range in the system.
    pub lemma: &'static str,
    /// Mathlib's lemma taking a member's lower bound, `a ≤ k` of `k ∈
    /// Finset.Icc a b`, to the bound Lean writes the system's membership as,
    /// from the numeral's own: `0 < k` from `0 < 1`, `0 ≤ k` from `0 ≤ 0`.
    /// None for ℤ, whose membership Lean's type gives.
    pub lean: Option<&'static str>,
}

// A range lies inside ℕ from 1 and ℕ₀ from 0, and inside ℤ from anywhere.
// The checker reads what a member of a range is from it, and so do the
// elaborator and the Lean writer.
pub const RANGE_WITHIN: &[RangeWithin] = &[
    RangeWithin {
        system: "cn",
        first: Some("c1"),
        lemma: "elfznn",
        lean: Some("lt_of_lt_of_le"),
    },
    RangeWithin {
        system: "cn0",
        first: Some("cc0"),
        lemma: "elfznn0",
        lean: Some("le_trans"),
    },
    RangeWithin {
        system: "cz",
        first: None,
        lemma: "elfzelz",
        lean: None,
    },
];

/// An interval a letter may be introduced in, and what puts its member in a
/// number system (`SYNTAX.md`, a membership said once). The checker reads
/// the notation and the system, the elaborator the operation, the system,
/// the lemma and the ends.
pub struct IntervalWithin {
    /// The notation the page writes the interval in.
    pub notation: &'static str,
    /// The interval's operation, as set.mm names it: `cioo` for (a, b).
    pub operation: &'static str,
    /// The number system the interval lies in.
    pub system: &'static str,
    /// The lemma putting a member of the interval in `system`: of the
    /// membership alone, `( x e. I -> x e. system )`, where `ends` is None;
    /// of the two ends in `ends` and the membership, in that order,
    /// `( ( a e. ends /\ b e. ends /\ x e. I ) -> x e. system )`, where it
    /// is a system.
    pub lemma: &'static str,
    /// The number system the lemma asks each end be in, or None where it
    /// asks nothing of them. (a, b) is in ℝ whatever its ends; [a, b] is
    /// in ℝ* only, unless its ends are real.
    pub ends: Option<&'static str>,
}

/// The intervals a letter may be introduced in, each inside ℝ: the checker
/// reads what a member of one is from it, and so does the elaborator.
pub const INTERVAL_WITHIN: &[IntervalWithin] = &[
    IntervalWithin {
        notation: "open-interval",
        operation: "cioo",
        system: "cr",
        lemma: "elioore",
        ends: None,
    },
    IntervalWithin {
        notation: "closed-interval",
        operation: "cicc",
        system: "cr",
        lemma: "geliccre",
        ends: Some("cr"),
    },
];

/// The lemmas carrying a member of `small` into `big`, by labels, in order;
/// empty where the two are one; None where the table does not put `small`
/// inside `big`. A direct entry is taken over a longer way: set.mm says
/// ℕ ⊆ ℝ as `nnre`, and ℕ₀ ⊆ ℚ only by way of ℤ.
///
/// A system is None where the page wrote a set that is none of them, and two
/// such are one as far as the table is concerned, as the reference
/// implementation has them.
pub fn within_path(
    small: Option<&str>,
    big: Option<&str>,
) -> Option<Vec<&'static str>> {
    if small == big {
        return Some(Vec::new());
    }
    let row = small.and_then(|s| lookup(WITHIN, s)).unwrap_or(&[]);
    if let Some(direct) = big.and_then(|b| lookup(row, b)) {
        return Some(vec![direct]);
    }
    for (middle, lemma) in row {
        if let Some(rest) = within_path(Some(middle), big) {
            let mut out = vec![*lemma];
            out.extend(rest);
            return Some(out);
        }
    }
    None
}

/// What a term built from numerals alone is spelt with: the digits, the
/// decimal that joins them, and the operations `arithmetic` reads.
pub fn numeric(label: &str) -> bool {
    digit_of(label).is_some()
        || matches!(
            label,
            "cdc" | "co" | "caddc" | "cmin" | "cmul" | "cdiv" | "cexp" | "cneg"
        )
}

// A whole number set.mm writes in ℕ₀ is in these by the closed lemma each
// names, which asks the number's own fact and not one in a scope.
pub const FROM_NN0: &[(&str, Option<&str>)] = &[
    ("cn0", None),
    ("cz", Some("nn0zi")),
    ("cr", Some("nn0rei")),
    ("cc", Some("nn0cni")),
];

/// A fact as set.mm phrases it where the page and the record say it
/// otherwise, and the one lemma that respells it (`Elaborator::rephrased`).
pub struct Phrasing {
    /// The wanted fact's head: `wcel`, `wss`, `wne`, `wn`.
    pub wants: &'static str,
    /// The head of the part the fact keys by: a membership's set (`cuz`,
    /// `crp`, `cfn`), a disequality's right side (`cc0`, `c0`), a
    /// relation's relation (`cle`), what a negation denies (`wa`), an
    /// equation's left side (`cpr`).
    pub set: Option<&'static str>,
    /// For a set applied to an argument, the argument: `c1` of ℤ≥1.
    pub at: Option<&'static str>,
    /// For a membership, what the member applies: the operation `cfz` of a
    /// range in Fin, the function `cabs` of |x| in ℝ.
    pub member: Option<&'static str>,
    /// The lemma, and whether the wanted fact is its left side, read
    /// backwards from the right.
    pub lemma: &'static str,
    pub backwards: bool,
}

// Each fact set.mm phrases its own way, most particular first: n ∈ ℤ≥m
// is n ∈ ℤ with m ≤ n, as an item says it (n ∈ ℤ with 1 < n for ℤ≥2), A ∈
// ℝ with 0 < A is A ∈ ℝ+, X ∈ 𝒫A is X ⊆ A, a ≠ b is ¬ a = b, and the
// one-point range and the singleton hold their point. A natural number is
// not 0, above 0 and at least 1, and one in ℕ₀ at least 0, as the one
// membership rule reads a divisor in ℕ (`NonzeroHow::Positive`); ≤ holds
// where < does. A range is finite, and so is a set
// a line counts by a number in ℕ₀ (`citing::finite::FiniteBy::Counted`).
// "Not both a = 0 and b = 0" holds where a ≠ 0, and a pair is the pair the
// other way round (`rules::LISTED`, a listed set in no order). A subgroup
// is inside its group's base set. The absolute value of a complex number
// is real, and a Bernoulli polynomial's value at one is complex. A map that
// sends no two points to one place is one-to-one, and so a bijection onto
// its range, which is the set {E(s) : s ∈ Y} the page writes. A function
// from A to B is a member of the functions from A to B.
pub const PHRASINGS: &[Phrasing] = &[
    Phrasing {
        wants: "wcel",
        set: Some("cuz"),
        at: Some("c2"),
        member: None,
        lemma: "eluz2b1",
        backwards: true,
    },
    Phrasing {
        wants: "wcel",
        set: Some("cuz"),
        at: None,
        member: None,
        lemma: "eluz2",
        backwards: true,
    },
    // After the general row, which `settle` takes first: a cited item's
    // hypothesis n ∈ ℕ or n ∈ ℕ₀ reaches ℤ≥1 or ℤ≥0 by these
    // (`Elaborator::item_phrased`, the rows of a shape in order).
    Phrasing {
        wants: "wcel",
        set: Some("cuz"),
        at: Some("c1"),
        member: None,
        lemma: "elnnuz",
        backwards: false,
    },
    Phrasing {
        wants: "wcel",
        set: Some("cuz"),
        at: Some("cc0"),
        member: None,
        lemma: "elnn0uz",
        backwards: false,
    },
    Phrasing {
        wants: "wcel",
        set: Some("crp"),
        at: None,
        member: None,
        lemma: "elrp",
        backwards: true,
    },
    Phrasing {
        wants: "wcel",
        set: Some("cfz"),
        at: None,
        member: None,
        lemma: "elfz3",
        backwards: false,
    },
    Phrasing {
        wants: "wcel",
        set: Some("cmap"),
        at: None,
        member: None,
        lemma: "elmapg",
        backwards: true,
    },
    Phrasing {
        wants: "wcel",
        set: Some("cfn"),
        at: None,
        member: Some("cfz"),
        lemma: "fzfi",
        backwards: false,
    },
    Phrasing {
        wants: "wcel",
        set: Some("cr"),
        at: None,
        member: Some("cabs"),
        lemma: "abscl",
        backwards: false,
    },
    Phrasing {
        wants: "wcel",
        set: Some("cc"),
        at: None,
        member: Some("cbp"),
        lemma: "bpolycl",
        backwards: false,
    },
    Phrasing {
        wants: "wcel",
        set: Some("cfn"),
        at: None,
        member: None,
        lemma: "hashvnfin",
        backwards: false,
    },
    Phrasing {
        wants: "wcel",
        set: Some("csn"),
        at: None,
        member: None,
        lemma: "snidg",
        backwards: false,
    },
    Phrasing {
        wants: "wss",
        set: Some("cbs"),
        at: None,
        member: None,
        lemma: "subgss",
        backwards: false,
    },
    Phrasing {
        wants: "wss",
        set: None,
        at: None,
        member: None,
        lemma: "elpwi",
        backwards: false,
    },
    Phrasing {
        wants: "wne",
        set: Some("c0"),
        at: None,
        member: None,
        lemma: "n0",
        backwards: true,
    },
    Phrasing {
        wants: "wne",
        set: Some("cc0"),
        at: None,
        member: None,
        lemma: "nnne0",
        backwards: false,
    },
    Phrasing {
        wants: "wbr",
        set: Some("clt"),
        at: None,
        member: None,
        lemma: "nngt0",
        backwards: false,
    },
    Phrasing {
        wants: "wne",
        set: None,
        at: None,
        member: None,
        lemma: "df-ne",
        backwards: true,
    },
    Phrasing {
        wants: "wo",
        set: None,
        at: None,
        member: None,
        lemma: "olc",
        backwards: false,
    },
    Phrasing {
        wants: "wbr",
        set: Some("cle"),
        at: Some("c1"),
        member: None,
        lemma: "nnge1",
        backwards: false,
    },
    Phrasing {
        wants: "wbr",
        set: Some("cle"),
        at: Some("cc0"),
        member: None,
        lemma: "nn0ge0",
        backwards: false,
    },
    Phrasing {
        wants: "wbr",
        set: Some("cle"),
        at: None,
        member: None,
        lemma: "ltle",
        backwards: false,
    },
    Phrasing {
        wants: "wn",
        set: Some("wceq"),
        at: None,
        member: None,
        lemma: "df-ne",
        backwards: false,
    },
    Phrasing {
        wants: "wn",
        set: Some("wa"),
        at: None,
        member: None,
        lemma: "intnanrt",
        backwards: false,
    },
    Phrasing {
        wants: "wceq",
        set: Some("cpr"),
        at: None,
        member: None,
        lemma: "prcom",
        backwards: false,
    },
    Phrasing {
        wants: "wf1o",
        set: None,
        at: None,
        member: None,
        lemma: "f1f1orn",
        backwards: false,
    },
    Phrasing {
        wants: "wf1",
        set: None,
        at: None,
        member: None,
        lemma: "f1mpt",
        backwards: true,
    },
];

// The lemma that makes a term a set, in set.mm's sense of not a proper
// class, by the constructor at its head; what it asks is its parts'
// sethood, which the same table answers. A kernel variable is a set by
// `vex`, and a class the statement introduced by its `let` line. This is
// apparatus, and the page never writes it.
pub const SETHOOD: &[(&str, &str)] = &[
    ("cpw", "pwexg"),
    ("cdif", "difexg"),
    ("cin", "inex1g"),
    ("cun", "unexg"),
    ("csn", "snex"),
    ("cpr", "prex"),
    ("ctp", "tpex"),
    ("crn", "rnexg"),
    ("cdm", "dmexg"),
    ("cmpt", "mptexg"),
    ("cmpo", "mpoexga"),
    ("crab", "rabexg"),
    ("crio", "riotaex"),
    ("c0", "0ex"),
    ("cv", "vex"),
    ("co", "ovex"),
    ("cfv", "fvex"),
    ("cif", "ifexg"),
    ("cn", "nnex"),
    ("ciun", "iunexg"),
    ("ccnv", "cnvexg"),
    ("cn0", "nn0ex"),
    ("cz", "zex"),
    ("cq", "qex"),
    ("cr", "reex"),
    ("cc", "cnex"),
    ("csu", "sumex"),
    ("cprod", "prodex"),
    ("csup", "gsupex"),
    ("cxp", "xpexg"),
    ("cdit", "ditgex"),
    ("cima", "imaexg"),
    ("cop", "opex"),
    ("cdc", "decex"),
    ("cneg", "negex"),
    // The numerals set.mm says are sets in one lemma; 4 to 9 it does not
    // state so, and each is one because it is a complex number
    // (`made_a_set`).
    ("cc0", "c0ex"),
    ("c1", "1ex"),
    ("c2", "2ex"),
    ("c3", "3ex"),
];

// That a term is a set with nothing assumed, where every part is one: the
// step of a define by recursion is a set at every state it is given, which
// is what makes it a function on every set. Each lemma's variables are its
// constructor's operands in order, and what it asks is that some of them
// are sets (`ifex`), which is asked of those parts the same way.
pub const CLOSED_SETHOOD: &[(&str, &str)] = &[
    ("co", "ovex"),
    ("cfv", "fvex"),
    ("cop", "opex"),
    ("csn", "snex"),
    ("cv", "vex"),
    ("cif", "ifex"),
    ("cdc", "decex"),
    ("cc0", "c0ex"),
    ("c1", "1ex"),
    ("c2", "2ex"),
    ("c3", "3ex"),
    // A map is a set where its domain is, the value a symbol's rule gives
    // as `the function g on ℝ with g(x) = …`: `mptex` takes cmpt's x, A
    // and B in its order and asks A.
    ("cmpt", "mptex"),
    // A set-builder is a set where the set it takes from is, the domain of
    // a map a symbol's rule gives: `rabex` takes crab's φ, x and A in its
    // order and asks A.
    ("crab", "rabex"),
    // The number systems a recursion's arguments run over, and their
    // products, the set its points make (`Recurrence::domain`).
    ("cxp", "xpex"),
    ("cn0", "nn0ex"),
    ("cn", "nnex"),
    ("cz", "zex"),
    ("cq", "qex"),
    ("cr", "reex"),
    ("cc", "cnex"),
];

/// The lemma adding two orders a ≤ c and b ≤ d, or either strict, to
/// a + b ≤ c + d, strict where either is.
pub struct Adding {
    pub first_strict: bool,
    pub second_strict: bool,
    /// The closed form, its hypotheses conjoined: `ltleadd`.
    pub closed: &'static str,
    /// The deduction form, each hypothesis under a scope: `ltleaddd`.
    pub deduction: &'static str,
}

pub const ADDING: &[Adding] = &[
    Adding {
        first_strict: false,
        second_strict: false,
        closed: "le2add",
        deduction: "le2addd",
    },
    Adding {
        first_strict: true,
        second_strict: false,
        closed: "ltleadd",
        deduction: "ltleaddd",
    },
    Adding {
        first_strict: false,
        second_strict: true,
        closed: "leltadd",
        deduction: "leltaddd",
    },
    Adding {
        first_strict: true,
        second_strict: true,
        closed: "lt2add",
        deduction: "lt2addd",
    },
];

/// The lemma adding two orders, by which of them is strict.
pub fn adding(first_strict: bool, second_strict: bool) -> &'static Adding {
    ADDING
        .iter()
        .find(|a| a.first_strict == first_strict && a.second_strict == second_strict)
        .expect("every pair of strictnesses has a lemma")
}

// A denied `<` or `≤` said the other way round, by the relation denied:
// that relation's label, the one that holds instead, and the lemma saying
// the two are the same.
pub const DENIED: &[(&str, (&str, &str, &str))] = &[
    ("<", ("clt", "cle", "lenlt")),
    ("<=", ("cle", "clt", "ltnle")),
];

// What says a thing lies in a class, by where that class stands among its
// parts: a membership, and a map's codomain. Where a map's values land is
// the same kind of question as where a set lives, and set.mm asks it the
// same way: `f1f1orn` wants a codomain and says nothing about it, because
// being one-to-one into one class is being one-to-one into any that holds
// the values. A class a lemma asks for here and nothing fixes is `_V`,
// which holds them all.
pub const HELD_IN: &[(&str, usize)] =
    &[("wcel", 1), ("wf", 1), ("wf1", 1), ("wfo", 1), ("wf1o", 1)];

// The operations a method combining atoms looks inside, and the connectives
// and relations between the terms of the claim it proves.
pub const ARITHMETIC: [&str; 4] = ["caddc", "cmin", "cmul", "cdiv"];
pub const RELATIONS: [&str; 5] = ["wceq", "wne", "wbr", "wn", "wa"];

/// A two-sided statement's sides, as children.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Left = 0,
    Right = 1,
}

// The rules that put a statement in one standard form, so that what a lemma
// says and what is wanted can be compared as they stand: each a set.mm
// biconditional or equation, by which of its two sides is the standard one.
// A rule rewrites only toward a side whose variables all appear on the
// other, so rewriting ends and has one answer: `rexss` rewrites the page's
// restriction in the body back to set.mm's restriction in the domain,
// because the other way would have to invent the larger set. What a rule
// asks — `rexss` a subset, `exp0` a complex number — is settled where it is
// applied. The `gm…crec` rules are the matrix bridges' (`proved.mm`): an
// operation on real matrices that set.mm takes in a field (det, adj, A·B,
// a column replaced, A⁻¹, A^k, Σ) is written over ℂ, the field a law
// stated over ℂ writes it in, asking that the matrices be real. A vector is
// an n × 1 matrix, so A·x is A·B. Negation, division by a number, the zero
// vector and the transpose name no field, and need no rule.
pub const STANDARD: &[(&str, Side)] = &[
    ("df-3or", Side::Right),
    ("df-ne", Side::Right),
    ("gmaducrec", Side::Right),
    ("gmdetcrec", Side::Right),
    ("gmexpcrec", Side::Right),
    ("gmgsumcrem", Side::Right),
    ("gminvcrec", Side::Right),
    ("gmmamucrec", Side::Right),
    ("gmmatrepvcrec", Side::Right),
    ("ralrp", Side::Right),
    ("rexrp", Side::Right),
    ("rexss", Side::Left),
    ("rextru", Side::Right),
];

// The parts of set.mm's classes a rule of `STANDARD` may ask, `rexss` a
// subset: (the part, the whole, the theorem saying so), each as set.mm
// writes it. They are set.mm's own facts, of no page.
pub const CLASS_PARTS: &[(&str, &str, &str)] = &[("cprime", "cn", "prmssnn")];

// The identity laws, by which an identity element goes without saying
// wherever it stands (`SYNTAX.md`): each says an operation with its identity
// element in one hole is the other hole, as the notation records' `identity`
// field declares. They are the proof of `Row::Identity`. They are not a rule
// of the standard form `same` compares by, since each asks that the operand
// be a number and `same` is often asked with no facts to say so.
pub const IDENTITY: &[IdentityLemma] = &[
    identity_lemma("additive", 0, 1, "addrid", "add_zero"),
    identity_lemma("additive", 0, 0, "addlid", "zero_add"),
    identity_lemma("additive", 1, 1, "subid1", "sub_zero"),
    identity_lemma("multiplicative", 0, 1, "mulrid", "mul_one"),
    identity_lemma("multiplicative", 0, 0, "mullid", "one_mul"),
    identity_lemma("multiplicative", 1, 1, "div1", "div_one"),
    identity_lemma("power", 0, 1, "exp1", "pow_one"),
];

/// The law that drops an identity element from one hole of an operation,
/// with the lemma each build drops it by: `addrid` and `add_zero` for
/// x + 0. The operation is named by its notation record and the pattern's
/// place among the record's, as the record's `identity` field counts them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IdentityLemma {
    pub notation: &'static str,
    pub pattern: usize,
    /// The hole the element stands in, 0 for the first.
    pub hole: usize,
    pub metamath: &'static str,
    pub lean: &'static str,
}

const fn identity_lemma(
    notation: &'static str,
    pattern: usize,
    hole: usize,
    metamath: &'static str,
    lean: &'static str,
) -> IdentityLemma {
    IdentityLemma {
        notation,
        pattern,
        hole,
        metamath,
        lean,
    }
}

/// The law that drops an identity element from the hole `hole` of the
/// operation `notation`'s pattern `pattern` (`IDENTITY`); None where no row
/// says, which the test of the table reports.
pub fn identity_law(
    notation: &str,
    pattern: usize,
    hole: usize,
) -> Option<&'static IdentityLemma> {
    IDENTITY
        .iter()
        .find(|l| l.notation == notation && l.pattern == pattern && l.hole == hole)
}

// The rules whose two sides are the same shape the other way round, which no
// direction can orient: the two sides are put in a fixed order instead, the
// one whose reverse Polish sorts first on the left. Inequalities are never
// among them, since their sides are not interchangeable.
pub const SYMMETRIC: [&str; 3] = ["eqcom", "addcom", "mulcom"];

/// The lemma that carries a notation's two holes in no order (`commutes any
/// order of holes 1 and 2`) from one order to the other, by the target the
/// notation builds: ( ph -> ( P <-> Q ) ) for a formula and ( ph -> A = B )
/// for a term, Q or B being P or A with the two exchanged, each hypothesis a
/// hole's term in a number system, as the page's terms in those holes are.
/// A target named in no entry is put in no order.
pub const PAIRS_EXCHANGED: &[(&str, &str)] = &[
    ("_3 _1 _2 cmin co cdvds wbr", "gcongcomd"),
    ("_1 _2 cmin co cabs cfv", "abssubd"),
    (
        "_2 _1 wne _3 _1 cmin co _2 _1 cmin co cdiv co cr wcel \
         _3 _1 cmin co _2 _1 cmin co cdiv co cc0 clt wbr w3a",
        "gbetcomd",
    ),
    (
        "cc0 _1 _3 cmin co _4 _3 cmin co cdiv co cim cfv \
         _2 _3 cmin co _4 _3 cmin co cdiv co cim cfv cmul co clt wbr",
        "gsamecomd",
    ),
    (
        "_1 _3 cmin co _4 _3 cmin co cdiv co cim cfv \
         _2 _3 cmin co _4 _3 cmin co cdiv co cim cfv cmul co cc0 clt wbr",
        "goppcomd",
    ),
];

/// The lemmas that exchange two elements next to each other in a listed
/// set, by which the standard form puts a listing's elements in order: the
/// page lists them in no order (`commutes any order`). Each says the set
/// before the exchange is the set after it, and needs nothing. A pair's two
/// are exchanged by `prcom`, in `PHRASINGS`.
pub struct Listed {
    /// {A, B, C} = {B, A, C}.
    pub triple_first: &'static str,
    /// {A, B, C} = {A, C, B}.
    pub triple_last: &'static str,
    /// ({A, B, C} ∪ {D}) = ({A, B, D} ∪ {C}): a listing of four's third
    /// and fourth, the triple's last and the singleton after it.
    pub into_triple: &'static str,
    /// ((A ∪ B) ∪ C) = ((A ∪ C) ∪ B): two singletons next to each other
    /// after the triple, B and C, exchanged.
    pub singletons: &'static str,
}

pub const LISTED: Listed = Listed {
    triple_first: "tpcoma",
    triple_last: "tpcomb",
    into_triple: "gtpsnswap",
    singletons: "un23",
};

/// The lemmas that take a thing in one number system to a wider one, A ∈ ℕ
/// → A ∈ ℤ, by which a membership is carried up (`Elaborator::bridged`).
/// Keyed by the two systems their statements name, the first for a pair
/// kept, so the narrowest system a thing is known in comes first, ℕ ⊂ ℕ₀ ⊂
/// ℤ ⊂ ℚ ⊂ ℝ ⊂ ℂ: the most precise fact is the one a membership rests on.
pub const CARRIERS: &[&str] = &[
    "nnz", "nnq", "nnre", "nncn", "nnnn0", "nn0z", "nn0re", "nn0cn", "zq", "zre",
    "zcn", "qre", "qcn", "recn",
];

/// One entry of a table, most often a label (`every_label`).
pub struct TableEntry {
    /// The name of the table that holds it, `ADDING`.
    pub table: &'static str,
    /// The entry, a key or a value of the table.
    pub entry: &'static str,
}

/// Every string the tables hold, with the table that holds it, the tables
/// in the order of their names, keys before values. Most are labels; the
/// gate keeps those that look like one and checks each against set.mm, so a
/// label written from memory into a table is caught the day it is written.
///
/// `SYSTEMS` gives its keys alone, since each value is the suffix a digit's
/// label ends with and not a label.
pub fn every_label() -> Vec<TableEntry> {
    let mut out: Vec<TableEntry> = Vec::new();
    let mut put = |table: &'static str, items: &[&'static str]| {
        out.extend(items.iter().map(|s| TableEntry { table, entry: s }));
    };
    for row in ADDING {
        put("ADDING", &[row.closed, row.deduction]);
    }
    put("ARITHMETIC", &ARITHMETIC);
    for b in BINDERS {
        let lemmas: Vec<&'static str> = [b.body_lemma, b.domain_lemma]
            .into_iter()
            .flatten()
            .collect();
        put("BINDERS", &[b.label, b.letter_lemma]);
        put("BINDERS", &lemmas);
    }
    put("CARRIERS", CARRIERS);
    for (k, v) in CLASS_BODY {
        put("CLASS_BODY", &[k, v]);
    }
    for (k, _, v) in CLASS_LIFT {
        put("CLASS_LIFT", &[k, v]);
    }
    for ((op, system), v) in CLOSED {
        put("CLOSED", &[op, system, v]);
    }
    for (k, v) in CLOSED_SETHOOD {
        put("CLOSED_SETHOOD", &[k, v]);
    }
    for (k, v) in FUNCTION_LAWS {
        put("FUNCTION_LAWS", &[k, v]);
    }
    for (k, _, v) in CONGRUENCE {
        put("CONGRUENCE", &[k, v]);
    }
    for (k, (a, b, c)) in DENIED {
        put("DENIED", &[k, a, b, c]);
    }
    for join in [Join::Implies, Join::Iff] {
        let key = if join == Join::Implies { "wi" } else { "wb" };
        put(
            "DISCHARGE",
            &[key, discharge(join, true), key, discharge(join, false)],
        );
    }
    put(
        "DISCHARGE",
        &[
            discharge(Join::Turned, true),
            discharge(Join::Turned, false),
        ],
    );
    for (k, v) in DIVIDED {
        put("DIVIDED", &[k, v]);
    }
    for (k, v) in DOMAIN {
        put("DOMAIN", &[k, v]);
    }
    for ((a, b), v) in FOLDING {
        put("FOLDING", &[a, b, v]);
    }
    for fold in ORDER_FOLDING {
        put(
            "ORDER_FOLDING",
            &[fold.above, fold.link, fold.lemma, fold.folded],
        );
    }
    for (k, v) in FROM_NN0 {
        put("FROM_NN0", &[k]);
        if let Some(v) = v {
            put("FROM_NN0", &[v]);
        }
    }
    for (k, _) in HELD_IN {
        put("HELD_IN", &[k]);
    }
    for law in IDENTITY {
        put("IDENTITY", &[law.metamath]);
    }
    for (k, said) in IMPLIED {
        put("IMPLIED", &[k]);
        for ImpliedFact { lemma, .. } in *said {
            put("IMPLIED", &[lemma]);
        }
    }
    for (k, (a, b)) in INDUCTION {
        put("INDUCTION", &[k, a, b]);
    }
    for i in INSIDE {
        put("INSIDE", &[i.small, i.big, i.lemma]);
    }
    put("INSIDE", &[WIDER_TYPE]);
    for (k, i) in INSTANCES {
        put("INSTANCES", &[k, i.lemma]);
        if let Some(d) = i.domain {
            put("INSTANCES", &[d]);
        }
    }
    for interval in INTERVAL_WITHIN {
        put(
            "INTERVAL_WITHIN",
            &[interval.operation, interval.system, interval.lemma],
        );
        if let Some(ends) = interval.ends {
            put("INTERVAL_WITHIN", &[ends]);
        }
    }
    for (k, v) in JOIN {
        put("JOIN", &[k, v]);
    }
    put(
        "LISTED",
        &[
            LISTED.triple_first,
            LISTED.triple_last,
            LISTED.into_triple,
            LISTED.singletons,
        ],
    );
    for (k, v) in NEGATED {
        put("NEGATED", &[k, v]);
    }
    let numeric: Vec<&'static str> = NUMERALS
        .iter()
        .map(|(_, l)| *l)
        .chain(["cdc", "co", "caddc", "cmin", "cmul", "cdiv", "cexp", "cneg"])
        .collect();
    put("NUMERIC", &numeric);
    put("ONE_WAY", &[ONE_WAY.0, ONE_WAY.1]);
    for family in OTHER_FORMS {
        put("OTHER_FORMS", &[family.both_ways]);
        for form in family.forms {
            put("OTHER_FORMS", &[form.lemma]);
        }
    }
    for row in PHRASINGS {
        put("PHRASINGS", &[row.lemma]);
    }
    for row in RANGE_WITHIN {
        put("RANGE_WITHIN", &[row.system]);
        if let Some(first) = row.first {
            put("RANGE_WITHIN", &[first]);
        }
        put("RANGE_WITHIN", &[row.lemma]);
    }
    put("RELATIONS", &RELATIONS);
    for (k, _, v) in RENAMED {
        put("RENAMED", &[k, v]);
    }
    for (k, v) in SETHOOD {
        put("SETHOOD", &[k, v]);
    }
    for (k, v) in SPLIT {
        put("SPLIT", &[k]);
        put("SPLIT", v);
    }
    for (k, _) in STANDARD {
        put("STANDARD", &[k]);
    }
    put("SYMMETRIC", &SYMMETRIC);
    for (k, _) in SYSTEMS {
        put("SYSTEMS", &[k]);
    }
    for (k, v) in SYSTEM_OF {
        put("SYSTEM_OF", &[k, v]);
    }
    for (k, row) in WITHIN {
        put("WITHIN", &[k]);
        for (a, b) in *row {
            put("WITHIN", &[a, b]);
        }
    }
    for w in WHOLE {
        put("WHOLE", &[w.op, w.lemma, w.left.system, w.right.system]);
    }
    put("WRAPS", &WRAPS);
    out
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::Path;

    use super::*;
    use crate::corpus::{parse_database, Record};
    use crate::targets::identity_laws;

    const ALL: [System; 6] = [
        System::N,
        System::N0,
        System::Z,
        System::Q,
        System::R,
        System::C,
    ];

    #[test]
    fn each_binder_has_what_its_ways_of_renaming_read() {
        for b in BINDERS {
            assert_eq!(binder(b.label).map(|r| r.label), Some(b.label));
            if b.renamed_by_parts {
                assert!(walked(b.label).is_some(), "{} renamed by parts", b.label);
            }
            if b.over_spare_letter {
                assert!(b.letter.is_some(), "{} walked over a spare letter", b.label);
            }
            assert_eq!(b.body.is_some(), b.body_lemma.is_some(), "{}", b.label);
            assert!(
                b.domain_lemma.is_none() || b.domain.is_some(),
                "{}",
                b.label
            );
        }
    }

    #[test]
    fn a_system_is_within_another_where_the_table_carries_it_there() {
        for small in ALL {
            for big in ALL {
                let path = within_path(Some(small.label()), Some(big.label()));
                assert_eq!(small.within(big), path.is_some(), "{small:?} in {big:?}");
            }
        }
    }

    #[test]
    fn a_system_reads_back_from_its_label_and_its_sign() {
        for system in ALL {
            assert_eq!(System::of_label(system.label()), Some(system));
        }
        for (sign, label) in SYSTEM_OF {
            assert_eq!(System::of_sign(sign).map(System::label), Some(*label));
        }
    }

    /// Every record of the corpus's databases.
    fn records() -> Vec<Record> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut out = Vec::new();
        for dir in ["corpus/db", "corpus/stdlib"] {
            let mut files: Vec<_> = fs::read_dir(root.join(dir))
                .expect("the database directory reads")
                .map(|e| e.expect("the entry reads").path())
                .filter(|p| p.extension().is_some_and(|x| x == "records"))
                .collect();
            files.sort();
            for path in files {
                let text = fs::read_to_string(&path).expect("the records read");
                let name = path.to_string_lossy().to_string();
                out.extend(parse_database(&name, &text).expect("the records parse"));
            }
        }
        out
    }

    // A record that gains an `identity` entry fails here, not where a build
    // first meets the element.
    #[test]
    fn every_declared_identity_has_a_lemma_for_each_build() {
        let laws = identity_laws(&records());
        assert!(!laws.is_empty(), "the records declare identity elements");
        let missing: Vec<String> = laws
            .iter()
            .flat_map(|law| law.holes.iter().map(move |hole| (law, *hole)))
            .filter(|(law, hole)| {
                identity_law(&law.notation, law.pattern, *hole).is_none()
            })
            .map(|(law, hole)| {
                format!("{} pattern {} hole {hole}", law.notation, law.pattern)
            })
            .collect();
        assert!(
            missing.is_empty(),
            "identity laws with no row in IDENTITY: {missing:?}"
        );
    }

    #[test]
    fn every_identity_row_is_a_law_a_record_declares() {
        let laws = identity_laws(&records());
        let stray: Vec<String> = IDENTITY
            .iter()
            .filter(|row| {
                !laws.iter().any(|law| {
                    law.notation == row.notation
                        && law.pattern == row.pattern
                        && law.holes.contains(&row.hole)
                })
            })
            .map(|row| format!("{} ({})", row.metamath, row.lean))
            .collect();
        assert!(
            stray.is_empty(),
            "rows of IDENTITY no record declares: {stray:?}"
        );
    }
}
