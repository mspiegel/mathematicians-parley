//! Reading a set.mm statement as a term (`crate::term`).
//!
//! A proof is written in reverse Polish and a statement is written in full,
//! and the elaborator needs to go between them. Turning a term into a
//! statement is substitution; turning a statement into a term is parsing,
//! and set.mm's syntax axioms are the grammar. They are an ordinary
//! context-free grammar — some fifteen hundred productions, none longer than
//! sixteen symbols — so this is an ordinary chart parse.
//!
//! What it buys is that a lemma can be matched rather than described.
//! Without it the database would have to say which of a lemma's variables
//! each part of a readable statement fills, and what each of its essential
//! hypotheses asks for. With it, the lemma's own statement says both.
//!
//! A statement writes its parts in reading order and a proof pushes them in
//! the order the database declares them, which is not the same: `( A F B )`
//! reads A, F, B and pushes A, B, F. So each rule carries the permutation
//! between them.

use std::cell::RefCell;
use std::fmt::Debug;
use std::rc::Rc;

use indexmap::{IndexMap, IndexSet};

use super::library::{Kind, Lookup, Signature};
use crate::formula::symbol::Symbol;
use crate::matching::{FxIndexMap, FxIndexSet};
use crate::outcome::{Checked, Problem};
use crate::term::{FloatLabels, Rpn, Term};
use crate::text::repr;

/// The typecodes a syntax axiom builds.
pub const TYPECODES: [&str; 3] = ["wff", "class", "setvar"];

/// One piece of a production: a constant token, or a hole of a typecode.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Piece {
    Token(Symbol),
    Hole(Symbol),
}

/// One syntax axiom, as a production of the grammar.
#[derive(Debug)]
struct Rule {
    label: Symbol,
    yields: Symbol,
    symbols: Vec<Piece>,
    /// The push position of each part, in reading order.
    order: Vec<usize>,
}

/// The tree a run of reverse Polish builds.
pub fn term_of(rpn: &Rpn, sigs: &dyn Lookup) -> Term {
    let mut stack: Vec<Term> = Vec::new();
    for token in rpn.tokens() {
        let sig = sigs
            .get(token.as_str())
            .unwrap_or_else(|| panic!("no label {token} to read"));
        if sig.kind == Kind::Float {
            stack.push(Term::var(sig.statement[1]));
            continue;
        }
        let args = stack.split_off(stack.len() - sig.floats.len());
        stack.push(Term::apply(sig.label, args));
    }
    stack
        .into_iter()
        .next()
        .expect("reverse Polish that builds nothing")
}

#[derive(Clone)]
struct Item {
    rule: usize,
    dot: usize,
    origin: usize,
    parts: Rc<Vec<Term>>,
}

/// set.mm's syntax axioms, ready to parse with.
pub struct Syntax {
    rules: Vec<Rule>,
    /// The rules yielding each typecode that can begin with each token: a
    /// rule is predicted only where the next token can open it. set.mm has
    /// hundreds of rules yielding `class`, nearly all of which the next
    /// token rules out, and predicting them all is most of a parse.
    opening: FxIndexMap<Symbol, FxIndexMap<Symbol, Vec<usize>>>,
    /// The rules yielding each typecode that spell nothing, which any token
    /// may follow.
    bare: FxIndexMap<Symbol, Vec<usize>>,
    /// Each variable's typecode, and the label of its float.
    pub typecode: IndexMap<Symbol, Symbol>,
    pub label: FloatLabels,
    spelt: RefCell<FxIndexMap<(Vec<String>, String), Term>>,
    /// Every math symbol the library declares: its variables, and each
    /// constant a syntax axiom spells, typecodes and `|-` among them. A
    /// label may be none of these (the Metamath specification, 4.2.1).
    symbols: IndexSet<Symbol>,
}

impl Syntax {
    pub fn new(signatures: &dyn Lookup) -> Syntax {
        let mut typecode = IndexMap::new();
        let mut floats = IndexMap::new();
        for sig in signatures.values() {
            if sig.kind == Kind::Float {
                typecode.insert(sig.statement[1], sig.statement[0]);
                floats.insert(sig.statement[1], sig.label);
            }
        }
        let label = FloatLabels::new(floats);
        let mut rules = Vec::new();
        for sig in signatures.values() {
            if sig.kind != Kind::Axiom
                || !TYPECODES.contains(&sig.statement[0].as_str())
            {
                continue;
            }
            let mut symbols = Vec::new();
            let mut reading: Vec<Symbol> = Vec::new();
            for &token in &sig.statement[1..] {
                match typecode.get(&token) {
                    Some(&kind) => {
                        symbols.push(Piece::Hole(kind));
                        reading.push(token);
                    }
                    None => symbols.push(Piece::Token(token)),
                }
            }
            let order = if reading.is_empty() {
                Vec::new()
            } else {
                sig.push()
                    .iter()
                    .map(|v| reading.iter().position(|r| r == v).unwrap_or(0))
                    .collect()
            };
            rules.push(Rule {
                label: sig.label,
                yields: sig.statement[0],
                symbols,
                order,
            });
        }
        // The tokens that can open a term of each typecode: its variables,
        // and what opens each rule yielding it, to a fixed point.
        let mut first: IndexMap<Symbol, IndexSet<Symbol>> = IndexMap::new();
        for (&variable, &kind) in &typecode {
            first.entry(kind).or_default().insert(variable);
        }
        loop {
            let mut grew = false;
            for rule in &rules {
                let opens: Vec<Symbol> = match rule.symbols.first() {
                    None => continue,
                    Some(Piece::Token(token)) => vec![*token],
                    Some(Piece::Hole(kind)) => first
                        .get(kind)
                        .map(|s| s.iter().copied().collect())
                        .unwrap_or_default(),
                };
                let set = first.entry(rule.yields).or_default();
                for token in opens {
                    grew |= set.insert(token);
                }
            }
            if !grew {
                break;
            }
        }
        let mut opening: FxIndexMap<Symbol, FxIndexMap<Symbol, Vec<usize>>> =
            FxIndexMap::default();
        let mut bare: FxIndexMap<Symbol, Vec<usize>> = FxIndexMap::default();
        for (at, rule) in rules.iter().enumerate() {
            let opens: Vec<Symbol> = match rule.symbols.first() {
                None => {
                    bare.entry(rule.yields).or_default().push(at);
                    continue;
                }
                Some(Piece::Token(token)) => vec![*token],
                Some(Piece::Hole(kind)) => first
                    .get(kind)
                    .map(|s| s.iter().copied().collect())
                    .unwrap_or_default(),
            };
            let row = opening.entry(rule.yields).or_default();
            for token in opens {
                row.entry(token).or_default().push(at);
            }
        }
        let mut symbols: IndexSet<Symbol> = typecode.keys().copied().collect();
        symbols.extend(TYPECODES.iter().map(|t| Symbol::of(t)));
        symbols.insert(Symbol::of("|-"));
        for rule in &rules {
            for symbol in &rule.symbols {
                if let Piece::Token(token) = symbol {
                    symbols.insert(*token);
                }
            }
        }
        Syntax {
            rules,
            opening,
            bare,
            typecode,
            label,
            spelt: RefCell::new(FxIndexMap::default()),
            symbols,
        }
    }

    /// Whether `token` is a math symbol of the library, which no label may
    /// be.
    pub fn is_symbol(&self, token: &str) -> bool {
        self.symbols.contains(token)
    }

    /// The rules yielding `kind` worth predicting before `next`, the token
    /// that follows, or none at the end of the statement.
    fn predicted(
        &self,
        kind: &str,
        next: Option<&str>,
    ) -> impl Iterator<Item = usize> + '_ {
        let opening = next
            .and_then(|token| self.opening.get(kind)?.get(token))
            .map_or(&[][..], Vec::as_slice);
        let bare = self.bare.get(kind).map_or(&[][..], Vec::as_slice);
        opening.iter().chain(bare).copied()
    }

    fn build(&self, rule: usize, parts: &[Term]) -> Term {
        let rule = &self.rules[rule];
        Term::apply(
            rule.label,
            rule.order.iter().map(|&i| parts[i].clone()).collect(),
        )
    }

    /// The term these tokens spell, or a defect if they spell none.
    pub fn parse(&self, tokens: &[&str], start: &str) -> Checked<Term> {
        let key: (Vec<String>, String) = (
            tokens.iter().map(|t| t.to_string()).collect(),
            start.to_string(),
        );
        if let Some(held) = self.spelt.borrow().get(&key) {
            return Ok(held.clone());
        }
        let found = self.spell(tokens, start)?;
        self.spelt.borrow_mut().insert(key, found.clone());
        Ok(found)
    }

    /// A labelled statement's claim, as a term.
    pub fn statement(&self, signature: &Signature) -> Checked<Term> {
        let tokens: Vec<&str> = signature.statement[1..]
            .iter()
            .map(|t| t.as_str())
            .collect();
        self.parse(&tokens, "wff")
    }

    /// What these tokens spell, worked out rather than remembered.
    fn spell(&self, tokens: &[&str], start: &str) -> Checked<Term> {
        // A statement may be one variable and nothing else, which no rule
        // produces: `vtocl3` concludes `ps`.
        if tokens.len() == 1
            && self.typecode.get(tokens[0]).map(|t| t.as_str()) == Some(start)
        {
            return Ok(Term::var(tokens[0]));
        }
        let n = tokens.len();
        let mut chart: Vec<FxIndexMap<(usize, usize, usize), Item>> =
            (0..=n).map(|_| FxIndexMap::default()).collect();
        // What has been offered at a position, so it is offered once. set.mm
        // has hundreds of productions yielding `class`, and every item
        // waiting for one would otherwise offer them all again.
        let mut told: FxIndexSet<(usize, Symbol)> = FxIndexSet::default();
        told.insert((0, Symbol::of(start)));
        let empty = Rc::new(Vec::new());
        for rule in self.predicted(start, tokens.first().copied()) {
            add(&mut chart[0], rule, 0, 0, empty.clone());
        }
        for i in 0..=n {
            let mut queue: Vec<Item> = chart[i].values().cloned().collect();
            let mut seen = 0;
            while seen < queue.len() {
                let item = queue[seen].clone();
                seen += 1;
                let rule = &self.rules[item.rule];
                if item.dot == rule.symbols.len() {
                    let made = self.build(item.rule, &item.parts);
                    let older: Vec<Item> =
                        chart[item.origin].values().cloned().collect();
                    for o in older {
                        let orule = &self.rules[o.rule];
                        if o.dot == orule.symbols.len() {
                            continue;
                        }
                        match &orule.symbols[o.dot] {
                            Piece::Hole(what) if *what == rule.yields => {}
                            _ => continue,
                        }
                        let mut parts = (*o.parts).clone();
                        parts.push(made.clone());
                        if let Some(added) = add(
                            &mut chart[i],
                            o.rule,
                            o.dot + 1,
                            o.origin,
                            Rc::new(parts),
                        ) {
                            queue.push(added);
                        }
                    }
                    continue;
                }
                match &rule.symbols[item.dot] {
                    Piece::Hole(what) => {
                        if told.insert((i, *what)) {
                            for other in self.predicted(what, tokens.get(i).copied()) {
                                if let Some(added) =
                                    add(&mut chart[i], other, 0, i, empty.clone())
                                {
                                    queue.push(added);
                                }
                            }
                        }
                        // A variable of the statement stands for itself.
                        if i < n && self.typecode.get(tokens[i]) == Some(what) {
                            let mut parts = (*item.parts).clone();
                            parts.push(Term::var(tokens[i]));
                            add(
                                &mut chart[i + 1],
                                item.rule,
                                item.dot + 1,
                                item.origin,
                                Rc::new(parts),
                            );
                        }
                    }
                    Piece::Token(what) => {
                        if i < n && tokens[i] == what {
                            add(
                                &mut chart[i + 1],
                                item.rule,
                                item.dot + 1,
                                item.origin,
                                item.parts.clone(),
                            );
                        }
                    }
                }
            }
        }
        for item in chart[n].values() {
            let rule = &self.rules[item.rule];
            if item.origin == 0
                && item.dot == rule.symbols.len()
                && rule.yields == start
            {
                return Ok(self.build(item.rule, &item.parts));
            }
        }
        Err(Problem::new(
            "",
            0,
            format!("cannot read {}", repr(&tokens.join(" "))),
        ))
    }
}

/// Put one item in a chart row, and give it back if it is new.
fn add(
    row: &mut FxIndexMap<(usize, usize, usize), Item>,
    rule: usize,
    dot: usize,
    origin: usize,
    parts: Rc<Vec<Term>>,
) -> Option<Item> {
    let key = (rule, dot, origin);
    if row.contains_key(&key) {
        return None;
    }
    let item = Item {
        rule,
        dot,
        origin,
        parts,
    };
    row.insert(key, item.clone());
    Some(item)
}
