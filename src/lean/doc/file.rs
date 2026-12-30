//! Lean declarations as values: what one says, how it is proved, and the
//! terms and tactics a file's imports are read from.

use std::collections::BTreeSet;

use super::tactic::{Proof, Tactic, TacticArg};
use super::term::{LeanType, Level, Term, TermKind};
use crate::corpus::Called;

/// A declaration made with Mathlib's `lemma` command, which is `theorem`
/// spelt another way and needs its module: the sample its module is asked
/// for by.
const LEMMA_SAMPLE: &str = "lemma parley_lemma : True := trivial";

/// Something a declaration writes whose modules Lean is asked for
/// (`lean/scripts/ModulesOf.lean`): a constant by its full name, or a
/// sample of a term's or a tactic's syntax.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Lookup {
    Const(String),
    Term(String),
    Tactic(String),
    /// Declarations as Lean text, elaborated for the constants their
    /// proofs use: a module of records' own proofs.
    Command(Declarations),
}

/// Declarations Lean is asked the modules of, and the text of the
/// generated modules they import, elaborated before them and not asked of,
/// so that a statement naming an item of another module reads: the Taylor
/// polynomial's define writes the n-th derivative of stdlib/derivatives.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Declarations {
    /// The imported modules' text, each in its namespace, a module after
    /// those it imports; None where it imports none.
    pub imported: Option<String>,
    pub text: String,
}

impl Lookup {
    /// The kind the lookup script reads it as.
    pub fn kind(&self) -> &'static str {
        match self {
            Lookup::Const(_) => "const",
            Lookup::Term(_) => "term",
            Lookup::Tactic(_) => "tactic",
            Lookup::Command(_) => "command",
        }
    }

    /// The constant's name, or the sample.
    pub fn key(&self) -> &str {
        match self {
            Lookup::Const(k) | Lookup::Term(k) | Lookup::Tactic(k) => k,
            Lookup::Command(d) => &d.text,
        }
    }

    /// The text of the generated modules a command imports, elaborated
    /// before it; None where it imports none, and for any other lookup.
    pub fn imported(&self) -> Option<&str> {
        match self {
            Lookup::Command(d) => d.imported.as_deref(),
            _ => None,
        }
    }

    /// The lookup of a kind, a key and the text it imports as the script
    /// writes them; None for a kind it does not read.
    pub fn of(kind: &str, key: &str, imported: Option<&str>) -> Option<Lookup> {
        match kind {
            "const" => Some(Lookup::Const(key.to_string())),
            "term" => Some(Lookup::Term(key.to_string())),
            "tactic" => Some(Lookup::Tactic(key.to_string())),
            "command" => Some(Lookup::Command(Declarations {
                imported: imported.map(str::to_string),
                text: key.to_string(),
            })),
            _ => None,
        }
    }
}

/// A binder of a declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Binder {
    /// The types of the page's things, `{α β : Type*} [Nonempty α]
    /// [Nonempty β]`: their names, and the classes each has.
    Types {
        names: Vec<String>,
        classes: Vec<&'static str>,
    },
    /// A letter of a type, `(x : ℝ)`: its Lean text, and the type where it is one the model
    /// has. `sample` is the text Lean is asked the modules of, a letter's
    /// name `SAMPLE_LETTER`: a name asks nothing.
    Typed {
        text: String,
        sample: String,
        ty: Option<LeanType>,
    },
    /// A hypothesis, `(h : says)`.
    Fact { name: String, says: Term },
}

/// One line of a proof by tactics, at the depth of its blocks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub depth: usize,
    pub tactic: Tactic,
}

/// How a declaration is proved.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclProof {
    /// `:= by` and the steps on the lines below it.
    Steps(Vec<Step>),
    /// `:=` and a proof a record gives in Lean, with the library modules
    /// its text names, read when the record is read.
    Verbatim {
        text: String,
        modules: BTreeSet<String>,
    },
}

/// A theorem of a Lean file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declaration {
    /// Whether it is declared `theorem` or `lemma`, as the page calls it.
    pub called: Called,
    pub name: String,
    pub binders: Vec<Binder>,
    pub says: Term,
    pub proof: DeclProof,
}

/// A function of a Lean file chosen, not computed: `noncomputable def
/// repeatedShift (f : ℝ → ℝ) (D_f : Set ℝ) : ℤ → (ℝ → ℝ) × Set ℝ :=
/// Classical.choose …`, a symbol a define gives by recursion, at each index
/// the function and its domain (`theorem::symbols`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionDef {
    pub name: String,
    pub binders: Vec<Binder>,
    /// The type of what it gives.
    pub ty: LeanType,
    pub value: Term,
}

impl FunctionDef {
    /// The definition as Lean text.
    pub fn text(&self) -> String {
        let binders: Vec<String> = self.binders.iter().map(Binder::text).collect();
        let space = if binders.is_empty() { "" } else { " " };
        format!(
            "noncomputable def {}{space}{} :\n    {} :=\n  {}",
            self.name,
            binders.join(" "),
            self.ty.text(),
            self.value.text()
        )
    }
}

/// One command of an items module: a theorem, or a function chosen.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    Theorem(Declaration),
    Function(FunctionDef),
}

impl Command {
    /// The command as Lean text.
    pub fn text(&self) -> String {
        match self {
            Command::Theorem(d) => d.text(),
            Command::Function(f) => f.text(),
        }
    }

    /// Every term and tactic it writes.
    pub fn parts(&self) -> Parts<'_> {
        match self {
            Command::Theorem(d) => d.parts(),
            Command::Function(f) => {
                let mut parts = Parts::default();
                parts.term(&f.value);
                parts
            }
        }
    }

    /// What it writes that Lean or Mathlib declares (`Declaration::lookups`).
    pub fn lookups(&self) -> BTreeSet<Lookup> {
        match self {
            Command::Theorem(d) => d.lookups(),
            Command::Function(f) => {
                let mut out = BTreeSet::new();
                for t in &self.parts().terms {
                    out.extend(t.named());
                    if let Some(sample) = t.sample() {
                        out.insert(Lookup::Term(sample));
                    }
                }
                out.extend(f.binders.iter().filter_map(|b| b.sample(false)));
                out
            }
        }
    }

    /// The binders it takes.
    pub fn binders(&self) -> &[Binder] {
        match self {
            Command::Theorem(d) => &d.binders,
            Command::Function(f) => &f.binders,
        }
    }

    /// The library modules a record's own proof names.
    pub fn verbatim_modules(&self) -> BTreeSet<String> {
        match self {
            Command::Theorem(d) => d.verbatim_modules(),
            Command::Function(_) => BTreeSet::new(),
        }
    }
}

/// That each type is no larger than one of the universe, ` [Small.{u} α]`.
fn small(names: &[String], level: Level) -> String {
    names
        .iter()
        .map(|n| format!(" [Small.{{{}}} {n}]", level.text()))
        .collect()
}

impl Binder {
    /// The binder in a declaration whose groups are all in the universe
    /// `u`: `{G : Type u} [Group G]`. A type of things is of any universe
    /// and no larger than a type of `u`, `{α : Type*} [Small.{u} α]`: there
    /// is a group of the permutations of ℤ in each `u`, though ℤ itself is
    /// in `Type`.
    fn text_at_level(&self) -> String {
        match self {
            Binder::Types { names, .. } => {
                format!("{}{}", self.text(), small(names, Level::Any))
            }
            Binder::Typed { text, .. } => text.replace(
                &LeanType::Universe.text(),
                &LeanType::Carrier(Level::Any).text(),
            ),
            Binder::Fact { .. } => self.text(),
        }
    }

    /// What Lean is asked the modules of for the binder; None for a
    /// hypothesis, whose terms are asked themselves. `beside_groups` is
    /// whether the declaration binds a group (`text_at_level`), asked at
    /// the one universe a term can name.
    fn sample(&self, beside_groups: bool) -> Option<Lookup> {
        let sample = match self {
            Binder::Types { names, .. } if beside_groups => {
                format!("{}{}", self.text(), small(names, Level::Zero))
            }
            Binder::Types { .. } => self.text(),
            Binder::Typed { sample, .. } => sample.clone(),
            Binder::Fact { .. } => return None,
        };
        Some(Lookup::Term(format!("∀ {sample}, True")))
    }

    /// The binder as Lean text.
    pub fn text(&self) -> String {
        match self {
            Binder::Types { names, classes } => {
                let mut text = format!("{{{} : Type*}}", names.join(" "));
                for class in classes {
                    for n in names {
                        text.push_str(&format!(" [{class} {n}]"));
                    }
                }
                text
            }
            Binder::Typed { text, .. } => text.clone(),
            Binder::Fact { name, says } => format!("({name} : {})", says.text()),
        }
    }
}

impl Step {
    /// The step as Lean text, indented to its depth, each line its tactic
    /// runs over too.
    pub fn text(&self) -> String {
        let pad = "  ".repeat(self.depth);
        let tactic = self.tactic.text().replace('\n', &format!("\n{pad}"));
        format!("{pad}{tactic}")
    }
}

impl Declaration {
    /// Whether it binds a group anywhere, so that it names the universe its
    /// groups are in.
    fn binds_group(&self) -> bool {
        self.parts().terms.iter().any(|t| t.names_level())
    }

    /// The lines that state it, down to `:=` and the `by` of a proof by
    /// tactics.
    pub fn head(&self) -> String {
        let mut out = String::new();
        // A declaration that binds a group anywhere names the one universe
        // its groups are in.
        let named = self.binds_group();
        let binder = match named {
            true => Binder::text_at_level,
            false => Binder::text,
        };
        let binders: Vec<String> = self.binders.iter().map(binder).collect();
        let space = if binders.is_empty() { "" } else { " " };
        let level = match named {
            true => format!(".{{{}}}", Level::Any.text()),
            false => String::new(),
        };
        out.push_str(&format!(
            "{} {}{level}{space}{} :\n    {} :=",
            self.called,
            self.name,
            binders.join(" "),
            self.says.text()
        ));
        if let DeclProof::Steps(_) = self.proof {
            out.push_str(" by");
        }
        out
    }

    /// The declaration as Lean text.
    pub fn text(&self) -> String {
        let mut out = self.head();
        match &self.proof {
            DeclProof::Steps(steps) => {
                for s in steps {
                    out.push('\n');
                    out.push_str(&s.text());
                }
            }
            DeclProof::Verbatim { text, .. } => {
                out.push_str("\n  ");
                out.push_str(text);
            }
        }
        out
    }

    /// Every term and tactic it writes.
    pub fn parts(&self) -> Parts<'_> {
        let mut parts = Parts::default();
        for b in &self.binders {
            if let Binder::Fact { says, .. } = b {
                parts.term(says);
            }
        }
        parts.term(&self.says);
        if let DeclProof::Steps(steps) = &self.proof {
            for s in steps {
                parts.tactic(&s.tactic);
            }
        }
        parts
    }

    /// What it writes that Lean or Mathlib declares: each constant of
    /// theirs it names, and a sample of each piece of syntax, its
    /// notations, the types it writes, the tactics it calls and its
    /// binders. A record's own proof is Lean text the trees do not hold;
    /// its module is asked of whole (`Lookup::Command`).
    pub fn lookups(&self) -> BTreeSet<Lookup> {
        let mut out = BTreeSet::new();
        let named = self.binds_group();
        out.extend(self.binders.iter().filter_map(|b| b.sample(named)));
        let parts = self.parts();
        for t in &parts.terms {
            out.extend(t.named());
            if let Some(sample) = t.sample() {
                out.insert(Lookup::Term(sample));
            }
        }
        for t in &parts.tactics {
            if let Some(sample) = t.sample() {
                out.insert(Lookup::Tactic(sample));
            }
        }
        if self.called == Called::Lemma {
            out.insert(Lookup::Command(Declarations {
                imported: None,
                text: LEMMA_SAMPLE.to_string(),
            }));
        }
        out
    }

    /// The library modules a record's own proof names.
    pub fn verbatim_modules(&self) -> BTreeSet<String> {
        match &self.proof {
            DeclProof::Verbatim { modules, .. } => modules.clone(),
            DeclProof::Steps(_) => BTreeSet::new(),
        }
    }
}

/// Every term node and every tactic of a declaration, a proof standing as
/// a term looked into.
#[derive(Default)]
pub struct Parts<'a> {
    pub terms: Vec<&'a Term>,
    pub tactics: Vec<&'a Tactic>,
}

impl<'a> Parts<'a> {
    fn term(&mut self, t: &'a Term) {
        for node in t.walk() {
            self.terms.push(node);
            if let TermKind::By(p) = &node.kind {
                self.proof(p);
            }
        }
    }

    fn proof(&mut self, p: &'a Proof) {
        match p {
            Proof::Term(t) => self.term(t),
            Proof::By(t) => self.tactic(t),
            Proof::Block(ts) => {
                for t in ts {
                    self.tactic(t);
                }
            }
        }
    }

    fn arg(&mut self, a: &'a TacticArg) {
        match a {
            TacticArg::Term(t) | TacticArg::Using(t) => self.term(t),
            TacticArg::Setting { value, .. } => self.tactic(value),
            TacticArg::Rules(rules) => {
                for r in rules {
                    self.term(&r.by);
                }
            }
            TacticArg::Only | TacticArg::Flag(_) | TacticArg::At(_) => {}
        }
    }

    fn tactic(&mut self, t: &'a Tactic) {
        self.tactics.push(t);
        match t {
            Tactic::Exact(term) | Tactic::Fact(term) => self.term(term),
            Tactic::Name { term, .. } => self.term(term),
            Tactic::Call { args, .. } => {
                for a in args {
                    self.arg(a);
                }
            }
            Tactic::Seq(ts) => {
                for t in ts {
                    self.tactic(t);
                }
            }
            Tactic::Group(t) | Tactic::Bullet(t) => self.tactic(t),
            Tactic::Have { says, proof, .. } | Tactic::Replace { says, proof, .. } => {
                self.term(says);
                self.proof(proof);
            }
            Tactic::Obtain { says, from, .. } => {
                if let Some(s) = says {
                    self.term(s);
                }
                self.term(from);
            }
            Tactic::Set { value, .. } => self.term(value),
            Tactic::Rcases { from, .. } => from.iter().for_each(|t| self.term(t)),
            Tactic::Induction { using, .. } => self.term(using),
            Tactic::Calc { first, links } => {
                self.term(first);
                for l in links {
                    self.term(&l.term);
                    if let Some(m) = &l.modulus {
                        self.term(m);
                    }
                    self.proof(&l.proof);
                }
            }
            Tactic::Comment(_) | Tactic::Intro(_) | Tactic::Alternative(_) => {}
        }
    }
}
