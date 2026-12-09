//! The term every part of the pipeline reads a formula as.
//!
//! A term is a label applied to terms, or a variable. The labels are set.mm's
//! syntax axioms: a product is a `cmul` node and an equation a `wceq` node,
//! whichever backend reads it. So the vocabulary is Metamath's, and the
//! checker, the methods and both backends share it; what is the Metamath
//! backend's alone (reading set.mm's grammar, writing proofs) is in
//! `crate::metamath`.
//!
//! `Rpn` is the same thing written flat, as the labels that build it in
//! reverse Polish.

use std::cell::{OnceCell, RefCell};
use std::collections::BTreeSet;
use std::fmt;
use std::fmt::{Debug, Formatter};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use indexmap::{IndexMap, IndexSet};

use crate::formula::symbol::Symbol;

pub use rpn::{Rpn, Spell};

mod rpn;

struct TermData {
    label: Option<Symbol>,
    children: Vec<Term>,
    variable: Option<Symbol>,
    names: OnceCell<Rc<BTreeSet<Symbol>>>,
    /// The reverse Polish, with the map it was written by (`rpn`).
    rpn: RefCell<Option<(u64, Rpn)>>,
}

/// A parsed statement: a constructor applied to terms, or a variable.
///
/// A term is built and then only read, so both of the walks below are kept
/// once they have been made. Terms are shared, and a term parsed twice from
/// the same tokens is the same term.
#[derive(Clone)]
pub struct Term(Rc<TermData>);

impl Debug for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match (&self.0.variable, &self.0.label) {
            (Some(v), _) => write!(f, "{v}"),
            (None, None) => write!(f, "(neither a variable nor labelled)"),
            (None, Some(label)) => {
                write!(f, "{label}(")?;
                for (i, c) in self.0.children.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{c:?}")?;
                }
                write!(f, ")")
            }
        }
    }
}

/// What each variable is pushed by: its floating hypothesis's label.
///
/// A term keeps the reverse Polish it was last written as, with the map it
/// was written by, so each map carries an identity of its own: one built
/// later never answers for one dropped before it.
#[derive(Debug)]
pub struct FloatLabels {
    id: u64,
    map: IndexMap<Symbol, Symbol>,
}

static NEXT_LABELS: AtomicU64 = AtomicU64::new(0);

impl FloatLabels {
    pub fn new(map: IndexMap<Symbol, Symbol>) -> FloatLabels {
        let id = NEXT_LABELS.fetch_add(1, Ordering::Relaxed);
        FloatLabels { id, map }
    }

    pub fn get(&self, var: &str) -> Option<Symbol> {
        self.map.get(var).copied()
    }

    pub fn contains(&self, var: &str) -> bool {
        self.map.contains_key(var)
    }

    pub fn map(&self) -> &IndexMap<Symbol, Symbol> {
        &self.map
    }
}

impl Clone for FloatLabels {
    fn clone(&self) -> FloatLabels {
        FloatLabels::new(self.map.clone())
    }
}

impl Term {
    pub fn apply(label: impl Into<Symbol>, children: Vec<Term>) -> Term {
        Term::make(Some(label.into()), children, None)
    }

    /// The term with `children` for its own, its label or its variable kept
    /// as it is: what a rewriter that changes only the parts builds.
    pub fn with_children(&self, children: Vec<Term>) -> Term {
        Term::make(self.0.label, children, self.0.variable)
    }

    pub fn var(name: impl Into<Symbol>) -> Term {
        Term::make(None, Vec::new(), Some(name.into()))
    }

    fn make(
        label: Option<Symbol>,
        children: Vec<Term>,
        variable: Option<Symbol>,
    ) -> Term {
        Term(Rc::new(TermData {
            label,
            children,
            variable,
            names: OnceCell::new(),
            rpn: RefCell::new(None),
        }))
    }

    pub fn label(&self) -> Option<&str> {
        self.0.label.map(Symbol::as_str)
    }

    pub fn children(&self) -> &[Term] {
        &self.0.children
    }

    pub fn variable(&self) -> Option<&str> {
        self.0.variable.map(Symbol::as_str)
    }

    /// The variable, as the symbol a binding is keyed by.
    pub fn variable_symbol(&self) -> Option<Symbol> {
        self.0.variable
    }

    pub fn same_object(&self, other: &Term) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    /// The term as a proof writes it, pushing what each label wants.
    pub fn rpn(&self, labels: &FloatLabels) -> Rpn {
        let key = labels.id;
        if let Some((held, said)) = &*self.0.rpn.borrow() {
            if *held == key {
                return said.clone();
            }
        }
        let said = match self.0.variable {
            Some(v) => Rpn::from(labels.get(&v).into_iter().collect::<Vec<_>>()),
            None => {
                let parts: Vec<Rpn> =
                    self.0.children.iter().map(|c| c.rpn(labels)).collect();
                let label: Vec<Symbol> = self.0.label.into_iter().collect();
                let mut runs: Vec<&[Symbol]> = parts.iter().map(Rpn::tokens).collect();
                runs.push(&label);
                Rpn::joined(&runs)
            }
        };
        *self.0.rpn.borrow_mut() = Some((key, said.clone()));
        said
    }

    /// The variables the term mentions.
    pub fn names(&self) -> Rc<BTreeSet<Symbol>> {
        self.0
            .names
            .get_or_init(|| {
                let mut out = BTreeSet::new();
                match self.0.variable {
                    Some(v) => {
                        out.insert(v);
                    }
                    None => {
                        for c in &self.0.children {
                            out.extend(c.names().iter().cloned());
                        }
                    }
                }
                Rc::new(out)
            })
            .clone()
    }

    pub fn substitute(&self, binding: &IndexMap<Symbol, Term>) -> Term {
        if let Some(v) = self.0.variable {
            return binding.get(&v).cloned().unwrap_or_else(|| self.clone());
        }
        Term::make(
            self.0.label,
            self.0
                .children
                .iter()
                .map(|c| c.substitute(binding))
                .collect(),
            None,
        )
    }
}

/// Whether two terms are one term.
pub fn same(a: &Term, b: &Term) -> bool {
    if a.variable().is_some() || b.variable().is_some() {
        return a.variable() == b.variable();
    }
    a.label() == b.label()
        && a.children().len() == b.children().len()
        && a.children()
            .iter()
            .zip(b.children())
            .all(|(x, y)| same(x, y))
}

/// A set of variable names a match may bind.
pub trait VarSet {
    fn has(&self, name: &str) -> bool;
}

impl VarSet for IndexSet<String> {
    fn has(&self, name: &str) -> bool {
        self.contains(name)
    }
}

impl VarSet for BTreeSet<Symbol> {
    fn has(&self, name: &str) -> bool {
        self.contains(name)
    }
}

impl VarSet for BTreeSet<String> {
    fn has(&self, name: &str) -> bool {
        self.contains(name)
    }
}

/// Bind the pattern's variables so that it becomes the ground term.
pub fn match_term<V: VarSet + ?Sized>(
    pattern: &Term,
    ground: &Term,
    binding: &IndexMap<Symbol, Term>,
    variables: &V,
) -> Option<IndexMap<Symbol, Term>> {
    let mut out = binding.clone();
    bound_into(pattern, ground, &mut out, variables).then_some(out)
}

/// `match_term` into one binding, filled in place: what a match that fails
/// part way has bound is thrown away with the binding by its caller.
fn bound_into<V: VarSet + ?Sized>(
    pattern: &Term,
    ground: &Term,
    binding: &mut IndexMap<Symbol, Term>,
    variables: &V,
) -> bool {
    if let Some(v) = pattern.0.variable {
        if variables.has(v.as_str()) {
            if let Some(seen) = binding.get(&v) {
                return same(seen, ground);
            }
            binding.insert(v, ground.clone());
            return true;
        }
    }
    if pattern.variable().is_some() || ground.variable().is_some() {
        return pattern.variable() == ground.variable();
    }
    pattern.label() == ground.label()
        && pattern.children().len() == ground.children().len()
        && pattern
            .children()
            .iter()
            .zip(ground.children())
            .all(|(a, b)| bound_into(a, b, binding, variables))
}
