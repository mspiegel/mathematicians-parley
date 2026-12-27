//! Symbols a define gives by recursion, `f♯⁽ᵏ⁾`. Each is one noncomputable
//! function of the define's items module, giving at each index the pair of
//! the function the symbol is there and that function's domain set:
//! `repeatedShift (f : ℝ → ℝ) (D_f : Set ℝ) : ℤ → (ℝ → ℝ) × Set ℝ`. A
//! Lean function is total, and a rule's value may speak of the domain of
//! the symbol below it, as f⁽ᵏ⁺¹⁾ = (f⁽ᵏ⁾)′ does through the derivative's
//! set, so the domain is given by the same recursion. f♯⁽ᵏ⁾ is the pair's
//! first half and `the domain of f♯⁽ᵏ⁾` its second (`half`), the slot's
//! domain set being the one its function has where the symbol is written.
//! The function is chosen from an existence theorem proved by
//! `LeanBridges.Functions.recursion_exists`, as a recursion a proof lets
//! is obtained (`recursions::existence`), with a lemma for each rule beside
//! it stating the pair. A step citing a rule is that lemma at the values
//! the checker took (`CheckedTheorem::recursion_steps`), its two halves
//! giving the step's equation of functions on their domains.

use crate::lean::names::HELD;
use std::collections::{BTreeMap, BTreeSet};

use super::super::doc::file::{Command, Declaration, FunctionDef, Step as DocStep};
use super::super::doc::{Arg, Brackets, LeanType, Op, Quant, Source, TermKind};
use super::super::expr::{FunctionTypes, Members};
use super::super::statement::Binder;
use super::super::tactics as t;
use super::super::templates::Num;
use super::super::{doc, items, names};
use super::recursions::{
    argument_types, below_proof, calls_put, functions_lemma, head_value,
    rule_condition, shown_by_omega, ArgumentType, StandIn,
};
use super::*;
use crate::checker::record::{DefineSide, RecursionStep, SymbolRecursion};
use crate::checker::written::{self, Phrase};
use crate::corpus::{Called, HeadArgument, RecursionRule};
use crate::formula::notation_id::NotationId;
use crate::formula::Grammar;

/// A term applied to arguments.
fn applied(head: Printed, args: Vec<Printed>) -> Printed {
    Printed {
        kind: TermKind::App {
            head: Box::new(head),
            args: args.into_iter().map(Arg::Explicit).collect(),
            explicit: false,
        },
        ty: None,
    }
}

/// The Lean names of a symbol given by recursion.
#[derive(Clone, Debug)]
pub struct SymbolNames {
    /// The items module of the define's file, `Parley.Items.Tests.…`.
    pub module: String,
    /// The function by its full name, `Parley.Items.….repeatedShift`.
    pub function: String,
    /// The function's own name in its module, `repeatedShift`.
    pub short: String,
}

impl SymbolNames {
    pub fn of(symbol: &SymbolRecursion) -> SymbolNames {
        let module = items::items_module_of(&symbol.module);
        let short = names::function_name(&symbol.name);
        SymbolNames {
            function: format!("{module}.{short}"),
            module,
            short,
        }
    }

    /// The existence theorem the function is chosen from.
    pub fn existence(&self) -> String {
        format!("{}_exists", self.short)
    }

    /// The lemma of rule `i`, counted from 0, by its own name.
    pub fn rule(&self, i: usize) -> String {
        format!("{}_rule_{}", self.short, i + 1)
    }

    /// The lemma of rule `i` by its full name.
    pub fn rule_full(&self, i: usize) -> String {
        format!("{}.{}", self.module, self.rule(i))
    }

    /// The pair the function gives at an index, of the function in the
    /// slot on its domain set: `repeatedShift f D k`.
    pub fn pair(&self, slot: Printed, domain: Printed, index: Printed) -> Printed {
        applied(
            Printed::head(&self.function, Source::Item(self.module.clone())),
            vec![slot, domain, index],
        )
    }
}

/// Which half of the pair a symbol given by recursion gives at an index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Half {
    /// The function the symbol is there, `.1`.
    Function,
    /// That function's domain set, `.2`.
    Domain,
}

/// One half of a pair the symbol gives, `(repeatedShift f D k).1`, of type
/// `ty`.
pub fn half(pair: Printed, which: Half, ty: Option<LeanType>) -> Printed {
    let field = match which {
        Half::Function => "1",
        Half::Domain => "2",
    };
    Printed {
        kind: TermKind::Field {
            inner: Box::new(t::bracket(pair)),
            field: field.to_string(),
        },
        ty,
    }
}

/// A symbol given by recursion as its items module states it: the
/// function in its slot and the type of what the symbol gives.
struct SymbolTyped {
    /// The slot's letter, as the page writes it.
    slot: String,
    /// Its type, which every value of the symbol has, `ℝ → ℝ`.
    slot_type: LetterType,
    /// How Lean takes the index, an integer from where ℕ₀ starts.
    index: ArgumentType,
    /// The type of a domain set of such a function, `Set ℝ`.
    domain_set: LetterType,
    /// Each phrase the library's defines give, written out as its meaning
    /// in a rule's value as a theorem's page is (`checker::written`).
    phrases: IndexMap<NotationId, Phrase>,
}

impl SymbolTyped {
    /// What the symbol gives at an index, `(ℝ → ℝ) × Set ℝ`.
    fn pair_type(&self) -> LeanType {
        LeanType::Prod(
            Box::new(self.slot_type.lean_type()),
            Box::new(self.domain_set.lean_type()),
        )
    }
}

/// The names the existence proof obtains and steps by, and the slot's
/// domain set's, each apart from every letter the symbol's rules write.
struct Stepping {
    /// The function of `recursion_exists`, `H`, and its equation, `hH`.
    whole: String,
    equation: String,
    /// The index in the step, `i`, and the function below it, `F`.
    at: String,
    below: String,
    /// The domain set of the function in the slot, `D_f`.
    domain: String,
}

impl Stepping {
    fn apart(
        symbol: &SymbolRecursion,
        typed: &SymbolTyped,
        grammar: &Grammar,
    ) -> Stepping {
        let mut taken: BTreeSet<String> = BTreeSet::new();
        taken.insert(names::letter(&symbol.slot));
        for a in &symbol.recursion.arguments {
            taken.insert(names::letter(&a.letter));
        }
        for i in 0..symbol.values.len() {
            if let Some(v) = value_tree(symbol, typed, grammar, i, &mut Vec::new()) {
                taken.extend(v.names().iter().map(|n| names::letter(n)));
            }
        }
        let mut fresh = |base: &str| {
            let mut name = base.to_string();
            while taken.contains(&name) {
                name.push('\'');
            }
            taken.insert(name.clone());
            name
        };
        Stepping {
            whole: fresh("H"),
            equation: fresh("hH"),
            at: fresh("i"),
            below: fresh("F"),
            domain: fresh(&format!("D_{}", names::letter(&symbol.slot))),
        }
    }
}

/// What a symbol's items module declares: the existence theorem, the
/// function chosen from it, and a lemma for each rule.
pub fn commands(
    writer: &Writer,
    checked: &CheckedCorpus,
    symbol: &SymbolRecursion,
) -> Route<Vec<Command>> {
    let names = SymbolNames::of(symbol);
    let typed = match symbol_typed(checked, symbol) {
        Route::Built(t) => t,
        Route::Declined(d) => return Route::Declined(d),
    };
    let mut w = writer.with_letters(IndexMap::new());
    w.letters
        .insert(symbol.slot.clone(), typed.slot_type.clone());
    for a in &symbol.recursion.arguments {
        w.letters
            .insert(a.letter.clone(), LetterType::Number(typed.index.num));
    }
    let slot_letter = names::letter(&symbol.slot);
    let slot_lean = typed.slot_type.lean_type();
    let given = LeanType::Fun {
        from: Box::new(LeanType::Num(Num::Int)),
        to: Box::new(typed.pair_type()),
    };
    let n = Stepping::apart(symbol, &typed, w.grammar);
    let binders = vec![
        Binder::Letter {
            name: slot_letter.clone(),
            page: symbol.slot.clone(),
            ty: typed.slot_type.clone(),
            general: false,
        }
        .doc(),
        Binder::Letter {
            name: n.domain.clone(),
            page: n.domain.clone(),
            ty: typed.domain_set.clone(),
            general: false,
        }
        .doc(),
    ];
    let slot_term = Printed::letter(slot_letter.clone(), slot_lean.clone());
    let domain_term = Printed::letter(n.domain.clone(), typed.domain_set.lean_type());
    w.domains.insert(symbol.slot.clone(), domain_term.clone());
    // Each rule's equation of F, the letter the existence theorem says
    // there is.
    let f_letter = n.below.clone();
    let f = Printed::letter(f_letter.clone(), given.clone());
    let mut rules = Vec::new();
    for i in 0..symbol.recursion.rules.len() {
        match rule_equation(&w, symbol, &typed, i, &f) {
            Route::Built(e) => rules.push(e),
            Route::Declined(d) => return Route::Declined(d),
        }
    }
    let Some(said) = conjunction(rules) else {
        return Route::no("a symbol given by recursion with no rule");
    };
    let exists = Printed::of(
        TermKind::Quantified {
            quant: Quant::Exists,
            letter: f_letter,
            letter_ty: given.clone(),
            guard: None,
            body: Box::new(said),
            bounded: false,
        },
        LeanType::Prop,
    );
    let proof = match existence(&w, symbol, &typed, &n) {
        Route::Built(p) => p,
        Route::Declined(d) => return Route::Declined(d),
    };
    let mut out = vec![Command::Theorem(Declaration {
        called: Called::Theorem,
        name: names.existence(),
        binders: binders.clone(),
        says: exists,
        proof: doc::file::DeclProof::Steps(
            proof
                .into_iter()
                .map(|tactic| DocStep { depth: 1, tactic })
                .collect(),
        ),
    })];
    let chosen_from = applied(
        Printed::head(&names.existence(), Source::Item(names.module.clone())),
        vec![slot_term.clone(), domain_term.clone()],
    );
    out.push(Command::Function(FunctionDef {
        name: names.short.clone(),
        binders: binders.clone(),
        ty: given.clone(),
        value: applied(
            Printed::head("Classical.choose", Source::Core),
            vec![chosen_from.clone()],
        ),
    }));
    // Each rule of the function chosen, from what its choice satisfies.
    let function = applied(
        Printed::head(&names.function, Source::Item(names.module.clone())),
        vec![slot_term, domain_term],
    );
    let spec = t::bracket(applied(
        Printed::head("Classical.choose_spec", Source::Core),
        vec![chosen_from],
    ));
    let count = symbol.recursion.rules.len();
    for i in 0..count {
        let says = match rule_equation(&w, symbol, &typed, i, &function) {
            Route::Built(e) => e,
            Route::Declined(d) => return Route::Declined(d),
        };
        out.push(Command::Theorem(Declaration {
            called: Called::Theorem,
            name: names.rule(i),
            binders: binders.clone(),
            says,
            proof: doc::file::DeclProof::Steps(vec![DocStep {
                depth: 1,
                tactic: Tactic::Exact(fields(spec.clone(), &projection_path(i, count))),
            }]),
        }));
    }
    Route::Built(out)
}

/// The slot's type, as an item of the define types it from its record
/// (`items::slot_type`), and how Lean takes the index.
fn symbol_typed(
    checked: &CheckedCorpus,
    symbol: &SymbolRecursion,
) -> Route<SymbolTyped> {
    let [argument] = symbol.recursion.arguments.as_slice() else {
        return Route::no("a symbol given by recursion over other than one index");
    };
    let index = match argument_types(&symbol.recursion) {
        Route::Built(mut a) if a.len() == 1 && a[0].order.is_some() => a.remove(0),
        Route::Built(_) => {
            return Route::no(format!(
                "a symbol's index over {}, no part of the integers",
                argument.domain
            ))
        }
        Route::Declined(d) => return Route::Declined(d),
    };
    // The slot is typed as an item of the define types it (`slot_binder`),
    // and the symbol gives functions of that type.
    let Some(record) = items::record_of(&checked.corpus.records, &symbol.item) else {
        return Route::no("a symbol whose define's record is not in the library");
    };
    let slot_type = match items::slot_type(checked, record, &symbol.slot) {
        Some(ty @ LetterType::Function { .. }) if ty.of_one().is_some() => ty,
        _ => {
            return Route::no(format!(
                "a symbol whose slot {} its record types as no function of one number",
                symbol.slot
            ))
        }
    };
    let Some(FunctionTypes { from, .. }) = slot_type.of_one() else {
        return Route::no("a symbol whose slot is no function of one number");
    };
    let slot = symbol.slot.clone();
    Route::Built(SymbolTyped {
        slot,
        slot_type,
        index,
        domain_set: LetterType::Set(Members::Numbers(from)),
        phrases: written::library_phrases(
            &checked.corpus.records,
            &checked.library.groups,
        ),
    })
}

/// Rule `i`'s value with each call of the symbol a letter standing in for
/// it, held in `stand_ins`, and each phrase in it its meaning at what fills
/// its slots, `(f⁽ᵏ⁾)′` the derivative's map, as a theorem's page is
/// written out (`checker::written`). None where the checker recorded no
/// value or calls of the rule.
fn value_tree(
    symbol: &SymbolRecursion,
    typed: &SymbolTyped,
    grammar: &Grammar,
    i: usize,
    stand_ins: &mut Vec<StandIn>,
) -> Option<Node> {
    let tree = calls_put(symbol.values.get(i)?, symbol.calls.get(i)?, stand_ins);
    Some(written::tree_written(&tree, &typed.phrases, grammar))
}

/// Rule `i`'s value as the pair of the function it is and that function's
/// domain set, `(fun x : ℝ => (F k).1 (x + 1), Set.univ)`, with each call
/// the pair `call` writes from the call's index as Lean writes it: `F k`
/// in the theorem the function is chosen from, `repeatedShift f D_f k` in
/// a rule's lemma. A call stands in the value as the function its pair
/// gives first, and its domain as the set the pair gives second; a map's
/// domain is its own set, and the slot's function's is the slot's domain
/// set, which `w` holds.
fn value_written(
    w: &Writer,
    symbol: &SymbolRecursion,
    typed: &SymbolTyped,
    i: usize,
    call: &dyn Fn(Printed, &StandIn) -> Route<Printed>,
) -> Route<Printed> {
    let mut stand_ins = Vec::new();
    let Some(tree) = value_tree(symbol, typed, w.grammar, i, &mut stand_ins) else {
        return Route::no(
            "a symbol's rule whose value or calls the checker did not record",
        );
    };
    let mut w = w.with_letters(w.letters.clone());
    for s in &stand_ins {
        w.letters.insert(s.name.clone(), typed.slot_type.clone());
    }
    let mut written: BTreeMap<String, Printed> = BTreeMap::new();
    for s in &stand_ins {
        // A call writes the symbol with the define's own slot letter in its
        // slot, as the record of its calls finds them.
        let [slot, index] = s.call.children() else {
            return Route::no("a symbol's call of other than two parts");
        };
        if !(slot.is_name() && *slot.text() == *typed.slot) {
            return Route::no("a symbol's call with another function in its slot");
        }
        let index = match w.number_fixed(index, typed.index.num) {
            Route::Built(p) => doc::forms::substituted_all(&p, &written),
            Route::Declined(d) => return Route::Declined(d),
        };
        match call(index, s) {
            Route::Built(pair) => {
                let ty = Some(typed.domain_set.lean_type());
                w.domains
                    .insert(s.name.clone(), half(pair.clone(), Half::Domain, ty));
                let ty = Some(typed.slot_type.lean_type());
                written.insert(s.name.clone(), half(pair, Half::Function, ty));
            }
            Route::Declined(d) => return Route::Declined(d),
        }
    }
    let function = match w.function_printed(&tree) {
        Route::Built(v) => doc::forms::substituted_all(&v, &written),
        Route::Declined(d) => return Route::Declined(d),
    };
    let domain = match w.the_domain(&tree) {
        Route::Built(v) => doc::forms::substituted_all(&v, &written),
        Route::Declined(d) => return Route::Declined(d),
    };
    Route::Built(Printed {
        kind: TermKind::Listed {
            brackets: Brackets::Round,
            items: vec![function, domain],
        },
        ty: Some(typed.pair_type()),
    })
}

/// Rule `i`'s equation of `function`, a term giving the symbol at each
/// index, said for every value of the letter its head writes from where
/// its domain starts: `∀ k : ℤ, 0 ≤ k → F (k + 1) = fun x : ℝ => F k (x +
/// 1)`.
fn rule_equation(
    w: &Writer,
    symbol: &SymbolRecursion,
    typed: &SymbolTyped,
    i: usize,
    function: &Printed,
) -> Route<Printed> {
    let rule = &symbol.recursion.rules[i];
    let at = |index: Printed| applied(function.clone(), vec![index]);
    let call = |index: Printed, _: &StandIn| Route::Built(at(index));
    let body = match value_written(w, symbol, typed, i, &call) {
        Route::Built(b) => b,
        Route::Declined(d) => return Route::Declined(d),
    };
    let [head] = rule.head.as_slice() else {
        return Route::no("a symbol's rule of other than one index");
    };
    let mut out = Printed::infix(
        Op::EQUALS,
        at(head_value(head, typed.index.num, false)),
        body,
        LeanType::Prop,
    );
    if let (Some(letter), Some(order)) = (head.letter(), typed.index.order) {
        let Some(op) = Op::of(order) else {
            return Route::no(format!("no {order} among the writer's operators"));
        };
        let int = LeanType::Num(Num::Int);
        let guard = Printed::infix(
            op,
            Printed::numeral("0", int.clone()),
            Printed::letter(names::letter(letter), int.clone()),
            LeanType::Prop,
        );
        out = Printed::of(
            TermKind::Quantified {
                quant: Quant::ForAll,
                letter: names::letter(letter),
                letter_ty: int,
                guard: Some(Box::new(guard)),
                body: Box::new(out),
                bounded: false,
            },
            LeanType::Prop,
        );
    }
    Route::Built(out)
}

/// The tactics that prove the existence theorem, as a proof's recursion
/// is obtained (`recursions::existence`): `recursion_exists` over the
/// index, whose step gives the value by the first rule whose condition
/// holds there, each call the function below with what says it is below
/// (`below_proof`); and then each rule from the step's equation at its
/// head, every earlier rule's condition failing and its own holding, each
/// shown by `omega`.
fn existence(
    w: &Writer,
    symbol: &SymbolRecursion,
    typed: &SymbolTyped,
    n: &Stepping,
) -> Route<Vec<Tactic>> {
    let r = &symbol.recursion;
    let int = LeanType::Num(Num::Int);
    let at = Printed::letter(n.at.clone(), int.clone());
    let at_x = |_: usize| at.clone();
    let index = Printed::of(
        TermKind::Quantified {
            quant: Quant::Fun,
            letter: n.at.clone(),
            letter_ty: int.clone(),
            guard: None,
            body: Box::new(at.clone()),
            bounded: false,
        },
        LeanType::Fun {
            from: Box::new(int.clone()),
            to: Box::new(int.clone()),
        },
    );
    let mut chain = Printed::head("default", Source::Core);
    for (i, rule) in r.rules.iter().enumerate().rev() {
        let below = |index: Printed, s: &StandIn| match below_proof(r, &s.below) {
            Route::Built(p) => Route::Built(applied(t::hyp(&n.below), vec![index, p])),
            Route::Declined(d) => Route::Declined(d),
        };
        let value = match value_written(w, symbol, typed, i, &below) {
            Route::Built(v) => v,
            Route::Declined(d) => return Route::Declined(d),
        };
        // The head's letter as the index less what the head adds.
        let mut letters: BTreeMap<String, Printed> = BTreeMap::new();
        match rule.head.as_slice() {
            [HeadArgument::Step { letter, by }] => {
                letters.insert(
                    names::letter(letter),
                    Printed::infix(
                        Op::MINUS,
                        at.clone(),
                        Printed::numeral(by.to_string(), int.clone()),
                        int.clone(),
                    ),
                );
            }
            [HeadArgument::Letter(letter)] => {
                letters.insert(names::letter(letter), at.clone());
            }
            _ => {}
        }
        let value = doc::forms::substituted_all(&value, &letters);
        chain = match rule_condition(rule, r, &at_x) {
            Some(cond) => Printed {
                kind: TermKind::DependentIf {
                    proof: HELD.to_string(),
                    cond: Box::new(cond),
                    yes: Box::new(value),
                    no: Box::new(chain),
                },
                ty: None,
            },
            None => value,
        };
    }
    let step = Printed {
        kind: TermKind::Lambda {
            letters: vec![n.at.clone(), n.below.clone()],
            body: Box::new(chain),
        },
        ty: None,
    };
    // What every value is, given so that the step's calls apply to an
    // argument of the slot's type.
    let exists = Printed {
        kind: TermKind::App {
            head: Box::new(functions_lemma("recursion_exists")),
            args: vec![
                Arg::Named {
                    name: "R".to_string(),
                    value: Printed::letter(
                        typed.pair_type().text(),
                        LeanType::Universe,
                    ),
                },
                Arg::Explicit(functions_lemma("below_wf")),
                Arg::Explicit(index),
                Arg::Explicit(step),
            ],
            explicit: false,
        },
        ty: None,
    };
    let mut out = vec![Tactic::Obtain {
        names: vec![n.whole.clone(), n.equation.clone()],
        says: None,
        from: exists,
    }];
    let mut given = vec![t::hyp(&n.whole)];
    given.extend(r.rules.iter().map(|_| Printed {
        kind: TermKind::Open,
        ty: None,
    }));
    out.push(t::call(
        "refine",
        vec![TacticArg::Term(super::super::expr::anonymous(given))],
    ));
    for (i, rule) in r.rules.iter().enumerate() {
        match rule_from_step(r, typed, i, rule, n, symbol) {
            Route::Built(tactics) => {
                out.push(Tactic::Bullet(Box::new(Tactic::Seq(tactics))))
            }
            Route::Declined(why) => return Route::Declined(why),
        }
    }
    Route::Built(out)
}

/// The tactics that prove rule `i` from the step's equation, as
/// `recursions::rule_from_step` does for a proof's recursion of one
/// function and one index.
fn rule_from_step(
    r: &Recursion,
    typed: &SymbolTyped,
    i: usize,
    rule: &RecursionRule,
    n: &Stepping,
    symbol: &SymbolRecursion,
) -> Route<Vec<Tactic>> {
    let [head] = rule.head.as_slice() else {
        return Route::no("a symbol's rule of other than one index");
    };
    let num = typed.index.num;
    let mut out = Vec::new();
    if let Some(letter) = head.letter() {
        let l = names::letter(letter);
        out.push(Tactic::Intro(vec![l.clone(), format!("h{l}")]));
    }
    out.push(t::call(
        "rw",
        vec![t::rules(vec![applied(
            t::hyp(&n.equation),
            vec![head_value(head, num, false)],
        )])],
    ));
    out.push(t::call("dsimp", vec![TacticArg::Only]));
    let at_head = |_: usize| head_value(head, num, true);
    let mut passed = Vec::new();
    for earlier in r.rules[..i].iter() {
        let Some(cond) = rule_condition(earlier, r, &at_head) else {
            return Route::no("a symbol's rule after one that gives every value");
        };
        passed.push(applied(
            Printed::head("dite_eq_right", Source::Core),
            vec![shown_by_omega(Printed::of(
                TermKind::Not(Box::new(cond)),
                LeanType::Prop,
            ))],
        ));
    }
    if let Some(cond) = rule_condition(rule, r, &at_head) {
        passed.push(applied(
            Printed::head("dite_eq_left", Source::Core),
            vec![shown_by_omega(cond)],
        ));
    }
    if !passed.is_empty() {
        out.push(t::call("rw", vec![t::rules(passed)]));
    }
    // The head's letter plus a numeral stands in the value as the index
    // less that numeral.
    let named = symbol.values[i].names();
    if matches!(head, HeadArgument::Step { letter, .. } if named.contains(letter.as_str()))
    {
        out.push(t::simp_only(
            false,
            None,
            vec![t::forwards(t::lemma("add_sub_cancel_right"))],
            None,
        ));
    }
    Route::Built(out)
}

impl Proof<'_> {
    /// The symbol given by recursion whose define a step cites, as the
    /// checker read the citation (`Cited::item`); None for a step citing any
    /// other item.
    pub(super) fn cited_symbol(&self, reason: Reason) -> Option<&SymbolRecursion> {
        let cited = reason.cited?;
        self.writer.symbols.values().find(|s| s.item == cited.item)
    }

    /// A step citing a rule of a symbol given by recursion, `f♯⁽⁰⁾ = f`,
    /// at the rule and the index the checker took
    /// (`CheckedTheorem::recursion_steps`, `define_sides`): the rule's
    /// lemma at the slot's function, its domain set and the index, with
    /// what the record says puts the index in its domain, turned where the
    /// symbol stands on the right.
    pub(super) fn symbol_clause(
        &self,
        line: usize,
        node: &Node,
        symbol: &SymbolRecursion,
    ) -> Route<doc::Proof> {
        let (Some(taken), Some(side)) = (
            self.rec.recursion_steps.get(&line),
            self.rec.define_sides.get(&line),
        ) else {
            return Route::no(format!(
                "a step citing {}'s rule whose index and side the checker did not record",
                symbol.name
            ));
        };
        let at = match side {
            DefineSide::Left => 0,
            DefineSide::Right => 1,
            DefineSide::Inside => return Route::no("a symbol cited inside a claim"),
        };
        self.symbol_clause_at(taken, symbol, node, at)
    }

    /// `symbol_clause` of the claim `claim`, the symbol written as its side
    /// `at`.
    fn symbol_clause_at(
        &self,
        taken: &RecursionStep,
        symbol: &SymbolRecursion,
        claim: &Node,
        at: usize,
    ) -> Route<doc::Proof> {
        let Some(written) = claim.children().get(at) else {
            return Route::no("a symbol's rule cited by a claim of no two sides");
        };
        let turned = at == 1;
        let names = SymbolNames::of(symbol);
        let Some(slot) = written.children().first() else {
            return Route::no("a symbol of no slot");
        };
        let domain = match self.writer.the_domain(slot) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        let point = match self.writer.function_type(slot) {
            Route::Built(FunctionTypes { from, .. }) => LeanType::Num(from),
            Route::Declined(d) => return Route::Declined(d),
        };
        let slot = match self.writer.function_printed(slot) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        let mut args = vec![slot, domain];
        for index in &taken.indices {
            let value = match self.writer.number_fixed(&index.arg, Num::Int) {
                Route::Built(v) => v,
                Route::Declined(d) => return Route::Declined(d),
            };
            let domain = match self.domain_proof(index, None) {
                Route::Built(p) => p,
                Route::Declined(d) => return Route::Declined(d),
            };
            args.push(value);
            args.push(domain);
        }
        let lemma = applied(
            Printed::head(&names.rule_full(taken.rule), Source::Item(names.module)),
            args,
        );
        // A letter fresh to the claim and to the letters in scope, which
        // the lemma's arguments are written with.
        let Some(at) = self.motive_letter(claim) else {
            return Route::no("no fresh letter for the points of a symbol's rule");
        };
        Route::Built(doc::Proof::By(Tactic::Exact(same_function_of_pair(
            lemma, at, point, turned,
        ))))
    }
}

/// The claim a rule's lemma gives, `p = (g, B)`, as the step states it:
/// an equation of the symbol with the rule's value, of two functions on
/// their domains (`Writer::function_equality`), `SameFunction p.1 g p.2
/// B`. The symbol's domain is the pair's second half, which is never the
/// whole type as written, so the claim is never a plain equation. Its
/// domains are equal by the pair's second halves, and its functions agree
/// at each point by the first halves: `⟨congrArg Prod.snd h, fun t _ =>
/// congrFun (congrArg Prod.fst h) t⟩`, each part turned where the symbol
/// stands on the right. `at` is the point's letter, of type `point_type`,
/// fresh to the lemma's letters.
fn same_function_of_pair(
    lemma: Printed,
    at: &str,
    point_type: LeanType,
    turned: bool,
) -> Printed {
    let half = |field: &str| {
        applied(
            Printed::head("congrArg", Source::Core),
            vec![Printed::head(field, Source::Core), lemma.clone()],
        )
    };
    let point = Printed::letter(at.to_string(), point_type);
    let at_point = applied(
        Printed::head("congrFun", Source::Core),
        vec![half("Prod.fst"), point],
    );
    let facing = |p: Printed| match turned {
        true => t::symm(t::bracket(p)),
        false => p,
    };
    let agree = Printed {
        kind: TermKind::Lambda {
            letters: vec![at.to_string(), "_".to_string()],
            body: Box::new(facing(at_point)),
        },
        ty: None,
    };
    super::super::expr::anonymous(vec![facing(half("Prod.snd")), agree])
}
