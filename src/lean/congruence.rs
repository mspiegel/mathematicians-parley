//! What a phrase says of a function, said of an equal one (`LEAN.md`).
//!
//! An equation of two functions on sets, `SameFunction f g A B`, says only
//! that they agree on A, so it puts g for f nowhere by itself. Each phrase a
//! define gives that states something of a function, `f has derivative L at
//! c`, has a lemma beside its item, `def_has_derivative_congr_f`: it says
//! the same of f as of g. A phrase naming a value, f′, is written with such
//! statements, and needs no lemma of its own.

use std::collections::{BTreeMap, BTreeSet};
use std::slice;

use indexmap::IndexMap;

use super::doc::bridges::BridgeModule;
use super::doc::file::{DeclProof, Declaration};
use super::doc::term::fresh_letter;
use super::doc::{forms, LeanType, Source, Term, TermKind};
use super::expr::LetterType;
use super::items::Sentence;
use super::sets::SAME_FUNCTION;
use super::statement::Binder;
use crate::checker::written::{self, Groups, Phrase};
use crate::corpus::{Called, Record};
use crate::formula::notation_id::NotationId;
use crate::formula::symbol::Symbol;
use crate::formula::{Grammar, Node};
use crate::notations::{
    APPLICATION, BICONDITIONAL, COMMA_CONJUNCTION, CONDITIONAL, CONJUNCTION,
    DISJUNCTION, DOMAIN, FOR_ALL, FUNCTION_TYPE, IMPLICATION, LOGICAL_NOT, THERE_IS,
};

/// The lemma that a phrase says the same of the function in one of its
/// slots as of an equal one.
#[derive(Clone, Debug)]
pub struct Congruence {
    /// The slot's letter, f, as the define writes it.
    pub slot: Symbol,
    /// The lemma's full Lean name.
    pub decl: String,
    /// The items module that holds it.
    pub module: String,
    /// The name of its hypothesis, the equation of the two functions.
    pub hypothesis: String,
}

/// The lemma for the slot `letter` of a phrase's item, and its declaration.
pub struct Made {
    pub congruence: Congruence,
    pub declaration: Declaration,
}

/// Each phrase the library's defines give, and the lemmas of those that
/// state something of a function.
#[derive(Default)]
pub struct Congruences {
    phrases: IndexMap<NotationId, Phrase>,
    lemmas: IndexMap<NotationId, Vec<Congruence>>,
}

/// What puts one function for another in a sentence (`Congruences::putting`).
#[derive(Default)]
pub struct Putting {
    /// The lemma of each phrase the function stands in, by its Lean name.
    pub lemmas: BTreeMap<String, Congruence>,
    /// Each point the function is applied at outside every phrase.
    pub points: Vec<PutAt>,
    /// Whether the sentence speaks of the function's domain, `the domain of
    /// f`, outside every phrase with a lemma.
    pub domain: bool,
    /// Whether the sentence types the function, `f : D → ℝ`.
    pub typed: bool,
}

/// A point a function is applied at, x of f(x).
pub struct PutAt {
    pub arg: Node,
    /// The letters of each "for all" and "there is" around it that stands
    /// under words alone, "and", "if … then" and the like, so that a walk
    /// through the statement reaches it.
    pub bound: Vec<Symbol>,
}

/// What stands around a term `Congruences::walked` reads.
#[derive(Clone)]
struct Above {
    /// As `PutAt::bound`.
    bound: Vec<Symbol>,
    /// Whether everything around the term is a "for all", a "there is" or
    /// words that join statements.
    stated: bool,
}

/// The two sides of a phrase's item, `P ↔ P`, each the phrase's meaning;
/// None for an item that is no statement phrase's.
fn sides(prop: &Term) -> Option<(&Term, &Term)> {
    match &prop.kind {
        TermKind::Infix { op, lhs, rhs } if op.symbol == "↔" && lhs == rhs => {
            Some((lhs, rhs))
        }
        _ => None,
    }
}

/// The lemmas for a phrase's item, `sentence` in the items module `module`:
/// one for each slot that is a function with a domain beside it, `(f : ℝ →
/// ℝ) (D_f : Set ℝ)`.
fn made(sentence: &Sentence, module: &str) -> Vec<Made> {
    let Some((left, right)) = sides(&sentence.prop) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for pair in sentence.binders.windows(2) {
        let [Binder::Letter {
            name: f,
            page,
            ty: of @ LetterType::Function { .. },
            ..
        }, Binder::Letter {
            name: domain,
            ty: over @ LetterType::Set(_),
            ..
        }] = pair
        else {
            continue;
        };
        if *domain != format!("D_{f}") {
            continue;
        }
        let mut used: BTreeSet<String> = sentence
            .binders
            .iter()
            .map(|b| b.name().to_string())
            .collect();
        let g = fresh_letter(f, &mut used);
        let g_domain = fresh_letter(domain, &mut used);
        let hypothesis = fresh_letter("h", &mut used);
        let letter = |name: &str, ty: &LetterType| Term::letter(name, ty.lean_type());
        let put = BTreeMap::from([
            (f.clone(), letter(&g, of)),
            (domain.clone(), letter(&g_domain, over)),
        ]);
        let same = Term::applied(
            SAME_FUNCTION,
            Source::Bridge(BridgeModule::Functions),
            vec![
                letter(f, of),
                letter(&g, of),
                letter(domain, over),
                letter(&g_domain, over),
            ],
            LeanType::Prop,
        );
        let mut binders = sentence.binders.clone();
        for (name, ty) in [(&g, of), (&g_domain, over)] {
            binders.push(Binder::Letter {
                name: name.clone(),
                page: name.clone(),
                ty: ty.clone(),
                general: false,
            });
        }
        binders.push(Binder::Fact {
            name: hypothesis.clone(),
            says: same,
            at: None,
        });
        let decl = format!("{}_congr_{f}", sentence.decl);
        let mut says = sentence.prop.clone();
        says.kind = match says.kind {
            TermKind::Infix { op, .. } => TermKind::Infix {
                op,
                lhs: Box::new(left.clone()),
                rhs: Box::new(forms::substituted_all(right, &put)),
            },
            other => other,
        };
        out.push(Made {
            declaration: Declaration {
                called: Called::Theorem,
                name: decl.rsplit('.').next().unwrap_or(&decl).to_string(),
                binders: binders.iter().map(Binder::doc).collect(),
                says,
                proof: DeclProof::Verbatim {
                    text: format!("by respects_function {hypothesis}"),
                    modules: BTreeSet::from([BridgeModule::Functions
                        .name()
                        .to_string()]),
                },
            },
            congruence: Congruence {
                slot: Symbol::of(page),
                decl,
                module: module.to_string(),
                hypothesis,
            },
        });
    }
    out
}

impl Congruences {
    /// The phrases of `records`, with no lemma made yet.
    pub fn of(records: &[Record], groups: &Groups) -> Congruences {
        Congruences {
            phrases: written::library_phrases(records, groups),
            lemmas: IndexMap::new(),
        }
    }

    /// The lemmas for `record`'s item, `sentence`, which are kept for the
    /// phrase it gives, and their declarations.
    pub fn add(
        &mut self,
        record: &Record,
        groups: &Groups,
        sentence: &Sentence,
        module: &str,
    ) -> Vec<Declaration> {
        let given = written::library_phrases(slice::from_ref(record), groups);
        let Some(notation) = given.keys().next() else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for m in made(sentence, module) {
            self.lemmas.entry(*notation).or_default().push(m.congruence);
            out.push(m.declaration);
        }
        out
    }

    /// What puts another function for `function` in `read`, a sentence as
    /// the page writes it, phrases and all: for each phrase with the
    /// function in a slot, its own lemma, or, of a phrase naming a value,
    /// those of the phrases its meaning says of that slot; each point it is
    /// applied at; and whether its domain is spoken of or its type said.
    /// None where the function stands anywhere else, is applied inside its
    /// own argument, f(f(x)), or is typed in a sentence that speaks of its
    /// domain too, `f : the domain of f → ℝ`: the domain is then put first,
    /// and the type no longer stands on the set the equation is said on.
    pub fn putting(
        &self,
        read: &Node,
        function: &Node,
        grammar: &Grammar,
    ) -> Option<Putting> {
        let mut out = Putting::default();
        let above = Above {
            bound: Vec::new(),
            stated: true,
        };
        let found = self.walked(read, function, grammar, &above, &mut out);
        (found && !(out.domain && out.typed)).then_some(out)
    }

    /// `putting` of one term standing under `above`, what it finds put on
    /// `out`; whether the function stands nowhere in it but in a phrase's
    /// slot, applied, typed or with its domain spoken of.
    fn walked(
        &self,
        read: &Node,
        function: &Node,
        grammar: &Grammar,
        above: &Above,
        out: &mut Putting,
    ) -> bool {
        let is_function = |n: &Node| {
            n.spelt_alike(function)
                || written::tree_written(n, &self.phrases, grammar)
                    .spelt_alike(function)
        };
        if is_function(read) {
            return false;
        }
        if let (APPLICATION, [applied, arg]) = (read.notation(), read.children()) {
            if is_function(applied) {
                let holds = arg.walk().iter().any(&is_function);
                out.points.push(PutAt {
                    arg: arg.clone(),
                    bound: above.bound.clone(),
                });
                return !holds;
            }
        }
        let mut below = above.clone();
        match (read.notation(), read.children()) {
            (FOR_ALL | THERE_IS, [letter, ..]) if above.stated => {
                below.bound.push(letter.text());
            }
            (
                CONJUNCTION | COMMA_CONJUNCTION | DISJUNCTION | IMPLICATION
                | CONDITIONAL | BICONDITIONAL | LOGICAL_NOT,
                _,
            ) => {}
            _ => below.stated = false,
        }
        match (read.notation(), read.children()) {
            (DOMAIN, [of]) if is_function(of) => {
                out.domain = true;
                return true;
            }
            (FUNCTION_TYPE, [typed, from, to]) if is_function(typed) => {
                out.typed = true;
                return [from, to]
                    .iter()
                    .all(|set| self.walked(set, function, grammar, &below, out));
            }
            _ => {}
        }
        let phrase = self.phrases.get(&read.notation());
        read.children().iter().enumerate().all(|(i, child)| {
            let slot = phrase.and_then(|p| p.slots.get(i).map(|s| (p, s)));
            let (Some((phrase, slot)), true) = (slot, is_function(child)) else {
                return self.walked(child, function, grammar, &below, out);
            };
            let own = self
                .lemmas
                .get(&read.notation())
                .and_then(|ls| ls.iter().find(|l| l.slot == *slot));
            match own {
                Some(lemma) => {
                    out.lemmas.insert(lemma.decl.clone(), lemma.clone());
                    true
                }
                // A meaning that applies the slot does so at a letter of its
                // own, which the page's record places nowhere.
                None => {
                    let letter = Node::name(child.sort().clone(), slot.as_str());
                    let points = out.points.len();
                    self.walked(&phrase.meaning, &letter, grammar, &below, out)
                        && out.points.len() == points
                }
            }
        })
    }
}
