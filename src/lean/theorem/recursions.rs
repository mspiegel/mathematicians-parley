//! Recursions, `let B(n, 0) = 1, B(0, k + 1) = 0, B(n + 1, k + 1) = B(n,
//! k) + B(n, k + 1), for n ∈ ℕ₀, k ∈ ℕ₀`. Each function is a letter taking
//! an integer at each index and its domain's number at each parameter, one
//! argument at a time, into the type its rules compute in. Each rule is one
//! equation, said for every value of the letters its head writes, an
//! index's from where its domain starts. A recursion a proof lets is
//! obtained from `LeanBridges.Functions.recursion_exists`, and a step
//! citing a rule is that rule's equation at the values the checker took.

use std::collections::{BTreeMap, BTreeSet};

use super::super::doc::bridges::BridgeModule;
use super::super::doc::{Arg, Brackets, LeanType, Op, Quant, Source, TermKind};
use super::super::expr::System;
use super::super::tactics as t;
use super::super::templates::Num;
use super::super::{doc, names};
use super::*;
use crate::checker::record::CallBelow;
use crate::corpus::{ArgumentRole, DefineLine, HeadArgument, Recursion, RecursionRule};
use crate::formula::Sort;
use crate::rules;

/// How Lean takes one argument of a recursion's functions.
#[derive(Clone, Copy, Debug)]
pub(super) struct ArgumentType {
    /// Its type: ℤ for an index, its domain's type for a parameter.
    pub(super) num: Num,
    /// Lean's relation of 0 to it where its domain is ℕ or ℕ₀, `<` or `≤`,
    /// as an equation said for every value of it asks; None where its type
    /// is its domain.
    pub(super) order: Option<&'static str>,
}

/// How Lean takes each argument of a recursion's functions, in bracket
/// order: one over ℕ or ℕ₀ an integer from where its domain starts, which
/// a step citing a rule puts there as the checker records
/// (`RecursionStep::indices`), and a parameter over a whole number system
/// a number of that type.
pub(super) fn argument_types(r: &Recursion) -> Route<Vec<ArgumentType>> {
    let mut out = Vec::new();
    for a in &r.arguments {
        let Some(system) = rules::System::of_sign(&a.domain).map(System::recorded)
        else {
            return Route::no(format!(
                "a recursion over {}, no number system",
                a.domain
            ));
        };
        out.push(match (a.role, system) {
            (_, System::Positive | System::NonNegative) => ArgumentType {
                num: Num::Int,
                order: system.order(),
            },
            (ArgumentRole::Index, System::Type(_)) => {
                return Route::no(format!("a recursion's index over {}", a.domain))
            }
            (ArgumentRole::Parameter, System::Type(num)) => {
                ArgumentType { num, order: None }
            }
        });
    }
    Route::Built(out)
}

/// A recursion as Lean states it (`recursion_written`).
pub(super) struct RecursionWritten {
    /// Each function's Lean letter, in the order the define names them.
    pub(super) letters: Vec<String>,
    /// The type each function has, `ℤ → ℤ → ℤ`.
    pub(super) ty: LetterType,
    /// Each rule's equation, in the order written: `∀ n : ℤ, 0 ≤ n → ∀ k :
    /// ℤ, 0 ≤ k → B (n + 1) (k + 1) = B n k + B n (k + 1)`.
    pub(super) rules: Vec<Printed>,
    /// Each rule as the checker read it, in the order written.
    trees: Vec<Node>,
    /// How Lean takes each argument.
    arguments: Vec<ArgumentType>,
    /// What every function gives.
    to: Num,
}

impl RecursionWritten {
    /// The rules, joined by `∧`, as one hypothesis states them.
    pub(super) fn said(&self) -> Printed {
        conjunction(self.rules.clone()).unwrap_or_else(Printed::truth)
    }
}

/// A recursion as Lean states it: the type its functions take and give,
/// and each rule's equation, read from the rules as the checker read them
/// (`rule_tree`), with the recursion's letters numbers of the types Lean
/// takes them at.
pub(super) fn recursion_written(
    writer: &Writer,
    r: &Recursion,
    d: &DefineLine,
    rec: &CheckedTheorem,
) -> Route<RecursionWritten> {
    let arguments = match argument_types(r) {
        Route::Built(a) => a,
        Route::Declined(why) => return Route::Declined(why),
    };
    let mut trees = Vec::new();
    for rule in &r.rules {
        match rule_tree(&rule.rule, d, rec) {
            Some(tree) => trees.push(tree),
            None => {
                return Route::no(format!(
                    "a recursion whose rule for {} did not read",
                    rule.head_written()
                ))
            }
        }
    }
    let from: Vec<Num> = arguments.iter().map(|a| a.num).collect();
    let mut w = writer.with_letters(writer.letters.clone());
    for (a, ty) in r.arguments.iter().zip(&arguments) {
        w.letters
            .insert(a.letter.clone(), LetterType::Number(ty.num));
    }
    // What the rules compute in, an integer at least, read with the
    // functions giving integers.
    let mut to = Num::Int;
    for name in &r.names {
        w.letters.insert(
            name.clone(),
            LetterType::Function {
                from: from.clone(),
                to: Num::Int,
            },
        );
    }
    for tree in &trees {
        match w.carrier(tree) {
            Route::Built(c) => to = to.max(c),
            Route::Declined(why) => return Route::Declined(why),
        }
    }
    let ty = LetterType::Function { from, to };
    for name in &r.names {
        w.letters.insert(name.clone(), ty.clone());
    }
    let mut rules = Vec::new();
    for (rule, tree) in r.rules.iter().zip(&trees) {
        match rule_equation(&w, rule, tree, &arguments, &ty, to) {
            Route::Built(e) => rules.push(e),
            Route::Declined(why) => return Route::Declined(why),
        }
    }
    Route::Built(RecursionWritten {
        letters: r.names.iter().map(|n| names::letter(n)).collect(),
        ty,
        rules,
        trees,
        arguments,
        to,
    })
}

/// One rule's equation, said for every value of each letter its head
/// writes, in bracket order, an index's from where its domain starts.
fn rule_equation(
    w: &Writer,
    rule: &RecursionRule,
    tree: &Node,
    arguments: &[ArgumentType],
    ty: &LetterType,
    to: Num,
) -> Route<Printed> {
    let body = match w.number_fixed(tree, to) {
        Route::Built(b) => b,
        Route::Declined(why) => return Route::Declined(why),
    };
    let values: Vec<Printed> = rule
        .head
        .iter()
        .zip(arguments)
        .map(|(h, a)| head_value(h, a.num, false))
        .collect();
    let head = function_applied(&rule.name, ty, values, to);
    let mut out = Printed::infix(Op::EQUALS, head, body, LeanType::Prop);
    for (h, a) in rule.head.iter().zip(arguments).rev() {
        let Some(letter) = h.letter() else {
            continue;
        };
        let guard = match a.order {
            Some(order) => match from_least(order, letter) {
                Route::Built(g) => Some(Box::new(g)),
                Route::Declined(why) => return Route::Declined(why),
            },
            None => None,
        };
        out = Printed::of(
            TermKind::Quantified {
                quant: Quant::ForAll,
                letter: names::letter(letter),
                letter_ty: LeanType::Num(a.num),
                guard,
                body: Box::new(out),
                bounded: false,
            },
            LeanType::Prop,
        );
    }
    Route::Built(out)
}

/// `0 ≤ k` or `0 < k`: where an index's domain starts.
pub(super) fn from_least(order: &str, letter: &str) -> Route<Printed> {
    let Some(op) = Op::of(order) else {
        return Route::no(format!("no {order} among the writer's operators"));
    };
    let int = LeanType::Num(Num::Int);
    Route::Built(Printed::infix(
        op,
        Printed::numeral("0", int.clone()),
        Printed::letter(names::letter(letter), int),
        LeanType::Prop,
    ))
}

/// What a head writes at one argument, as Lean writes it: a numeral, `k +
/// 1`, or the letter. A numeral is cast to ℤ where `cast`, as a condition
/// of numerals alone would otherwise be read in ℕ.
pub(super) fn head_value(h: &HeadArgument, num: Num, cast: bool) -> Printed {
    let ty = LeanType::Num(num);
    match h {
        HeadArgument::Numeral(c) => {
            let n = Printed::numeral(c.to_string(), ty.clone());
            match cast {
                true => Printed::cast(n, ty),
                false => n,
            }
        }
        HeadArgument::Step { letter, by } => Printed::infix(
            Op::PLUS,
            Printed::letter(names::letter(letter), ty.clone()),
            Printed::numeral(by.to_string(), ty.clone()),
            ty,
        ),
        HeadArgument::Letter(letter) => Printed::letter(names::letter(letter), ty),
    }
}

/// The function of the page name `name` applied to `values`, one at a
/// time, `B (n + 1) (k + 1)`.
fn function_applied(
    name: &str,
    ty: &LetterType,
    values: Vec<Printed>,
    to: Num,
) -> Printed {
    Printed::of(
        TermKind::App {
            head: Box::new(Printed::letter(names::letter(name), ty.lean_type())),
            args: values.into_iter().map(Arg::Explicit).collect(),
            explicit: false,
        },
        LeanType::Num(to),
    )
}

/// The arithmetic a recursion's hypothesis does, as it states it: each
/// rule's value, and each `k + j` its head writes.
pub(super) fn recursion_counts(
    writer: &Writer,
    r: &Recursion,
    d: &DefineLine,
    rec: &CheckedTheorem,
) -> BTreeMap<String, usize> {
    let values: Vec<Node> = r
        .rules
        .iter()
        .filter_map(|rule| rule_tree(&rule.rule, d, rec))
        .collect();
    let mut out = super::super::readback::page_arithmetic(writer, &values);
    let steps = r
        .rules
        .iter()
        .flat_map(|rule| &rule.head)
        .filter(|h| matches!(h, HeadArgument::Step { .. }))
        .count();
    if steps > 0 {
        *out.entry("addition".to_string()).or_insert(0) += steps;
    }
    out
}

/// The names a proof's recursion is obtained with, each no letter the
/// page or the recursion writes (`existence`).
struct Obtaining {
    /// The function of all the arguments at once, `H`.
    whole: String,
    /// Its equation, `hH`.
    equation: String,
    /// The arguments, one value of the tuple of them, in the step, `x`.
    x: String,
    /// The function the step is given, defined below x, `F`.
    below: String,
}

impl Obtaining {
    /// Names apart from every letter of `writer` and of `r`.
    fn apart(writer: &Writer, r: &Recursion) -> Obtaining {
        let mut taken: BTreeSet<String> =
            writer.letters.keys().map(|k| names::letter(k)).collect();
        taken.extend(r.names.iter().map(|n| names::letter(n)));
        taken.extend(r.arguments.iter().map(|a| names::letter(&a.letter)));
        let mut fresh = |base: &str| {
            let mut name = base.to_string();
            while taken.contains(&name) {
                name.push('\'');
            }
            taken.insert(name.clone());
            name
        };
        Obtaining {
            whole: fresh("H"),
            equation: fresh("hH"),
            x: fresh("x"),
            below: fresh("F"),
        }
    }
}

/// A call a rule makes, put in the rule's tree as a letter that stands for
/// it until it is written (`calls_put`).
pub(super) struct StandIn {
    /// The letter, no name of the page's.
    pub(super) name: String,
    /// The call with the calls inside it put as their letters.
    pub(super) call: Node,
    /// Where the checker found it below its head.
    pub(super) below: CallBelow,
}

/// `node` with each of `calls` put as a letter, those inside a call put
/// first, and the letters, in that order, in `out`.
pub(super) fn calls_put(
    node: &Node,
    calls: &[CallBelow],
    out: &mut Vec<StandIn>,
) -> Node {
    let found = calls.iter().find(|c| c.call.spelt_alike(node)).cloned();
    let inner = match node.children().is_empty() {
        true => node.clone(),
        false => node.with_children(
            node.children()
                .iter()
                .map(|c| calls_put(c, calls, out))
                .collect(),
        ),
    };
    match found {
        Some(below) => {
            let name = format!("recursion_call_{}", out.len());
            out.push(StandIn {
                name: name.clone(),
                call: inner,
                below,
            });
            Node::name(Sort::none(), &name)
        }
        None => inner,
    }
}

/// `x.1`, `x.2.1`, …: the argument at place `at` of the tuple x of `count`
/// arguments; x itself of one.
fn argument_of(x: &Printed, at: usize, count: usize) -> Printed {
    fields(x.clone(), &projection_path(at, count))
}

/// Terms joined as a tuple `(a, b, c)`, which Lean reads as `(a, (b, c))`;
/// the term itself of one.
fn tuple(mut items: Vec<Printed>) -> Printed {
    match items.len() {
        1 => items.remove(0),
        _ => Printed {
            kind: TermKind::Listed {
                brackets: Brackets::Round,
                items,
            },
            ty: None,
        },
    }
}

/// The value of function `place` of `count` a term of the tuple of their
/// values gives, `(H x).1`; the term itself of one function.
fn value_of(term: Printed, place: usize, count: usize) -> Printed {
    match count {
        1 => term,
        _ => fields(t::bracket(term), &projection_path(place, count)),
    }
}

/// `by omega`, as a term.
fn by_omega() -> Printed {
    t::by_term(doc::Proof::By(t::call("omega", vec![])))
}

/// `show says by omega`.
pub(super) fn shown_by_omega(says: Printed) -> Printed {
    Printed {
        kind: TermKind::Show {
            says: Box::new(says),
            proof: Box::new(by_omega()),
        },
        ty: None,
    }
}

/// A lemma of the Functions bridge, by its name there.
pub(super) fn functions_lemma(name: &str) -> Printed {
    t::bridge_lemma(
        &format!("LeanBridges.Functions.{name}"),
        BridgeModule::Functions,
    )
}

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

/// The condition under which a rule gives the value at the arguments
/// `at` gives each of: at each index its head writes a numeral, that value;
/// at each it writes `k + j`, at least j above where the domain starts.
/// None of a rule that writes neither, which gives the value everywhere.
pub(super) fn rule_condition(
    rule: &RecursionRule,
    r: &Recursion,
    at: &dyn Fn(usize) -> Printed,
) -> Option<Printed> {
    let int = LeanType::Num(Num::Int);
    let parts: Vec<Printed> = rule
        .head
        .iter()
        .zip(&r.arguments)
        .enumerate()
        .filter_map(|(i, (h, a))| match h {
            HeadArgument::Numeral(c) => Some(Printed::infix(
                Op::EQUALS,
                at(i),
                Printed::numeral(c.to_string(), int.clone()),
                LeanType::Prop,
            )),
            HeadArgument::Step { by, .. } => Some(Printed::infix(
                Op::AT_MOST,
                Printed::numeral((a.least() + by).to_string(), int.clone()),
                at(i),
                LeanType::Prop,
            )),
            HeadArgument::Letter(_) => None,
        })
        .collect();
    conjunction(parts)
}

/// What says a call's indices are below its head's, in the order
/// `recursion_exists` compares them (`lex_wf`): at each index before the
/// one it is below at, equal, `lex_right (by omega) …`; at that one, at
/// least 0 and less, `lex_left (by omega) (by omega)`, or `below (by
/// omega) (by omega)` at the last. Each fact is one `omega` shows from the
/// condition the step takes the rule under.
pub(super) fn below_proof(r: &Recursion, below: &CallBelow) -> Route<Printed> {
    let indices: Vec<usize> = r
        .arguments
        .iter()
        .enumerate()
        .filter(|(_, a)| a.role == ArgumentRole::Index)
        .map(|(i, _)| i)
        .collect();
    let Some(place) = indices.iter().position(|i| *i == below.at) else {
        return Route::no("a call below its head at no index");
    };
    let at = match place + 1 == indices.len() {
        true => applied(functions_lemma("below"), vec![by_omega(), by_omega()]),
        false => applied(functions_lemma("lex_left"), vec![by_omega(), by_omega()]),
    };
    Route::Built((0..place).fold(at, |inner, _| {
        applied(functions_lemma("lex_right"), vec![by_omega(), inner])
    }))
}

/// The tactics that obtain a proof's recursion: its functions from
/// `recursion_exists`, of the tuple of the arguments, whose step gives each
/// function's value by the first of its rules whose condition holds there
/// (`rule_condition`), the head's letters the arguments less what the head
/// adds, and each call the value below, with what says it is below
/// (`below_proof`, from the checker's record of each call); and then each
/// rule's equation from the step's at its head, where every earlier rule's
/// condition fails and its own holds.
fn existence(
    writer: &Writer,
    r: &Recursion,
    written: &RecursionWritten,
    calls: &[Vec<CallBelow>],
) -> Route<Vec<Tactic>> {
    let n = Obtaining::apart(writer, r);
    let count = r.arguments.len();
    let alpha = written
        .arguments
        .iter()
        .rev()
        .map(|a| LeanType::Num(a.num))
        .reduce(|rest, first| LeanType::Prod(Box::new(first), Box::new(rest)))
        .unwrap_or(LeanType::Prop);
    let x = Printed::letter(n.x.clone(), alpha.clone());
    let at_x = |i: usize| argument_of(&x, i, count);
    let indices: Vec<usize> = r
        .arguments
        .iter()
        .enumerate()
        .filter(|(_, a)| a.role == ArgumentRole::Index)
        .map(|(i, _)| i)
        .collect();
    // The indices of the tuple, compared by `Below` one after the other.
    let index = Printed::of(
        TermKind::Quantified {
            quant: Quant::Fun,
            letter: n.x.clone(),
            letter_ty: alpha,
            guard: None,
            body: Box::new(tuple(indices.iter().map(|i| at_x(*i)).collect())),
            bounded: false,
        },
        LeanType::Prop,
    );
    let order = (1..indices.len()).fold(functions_lemma("below_wf"), |inner, _| {
        applied(functions_lemma("lex_wf"), vec![inner])
    });
    // Each function's value in the step, by its rules in the order written.
    let m = r.names.len();
    let mut chains = Vec::new();
    for name in &r.names {
        let mut chain = Printed::head("default", Source::Core);
        for (i, rule) in r.rules.iter().enumerate().rev() {
            if rule.name != *name {
                continue;
            }
            let Some(rule_calls) = calls.get(i) else {
                return Route::no(
                    "a recursion's rule whose calls the checker did not record",
                );
            };
            let value = match step_value(writer, r, written, i, rule_calls, &n, &at_x) {
                Route::Built(v) => v,
                Route::Declined(why) => return Route::Declined(why),
            };
            chain = match rule_condition(rule, r, &at_x) {
                Some(cond) => Printed {
                    kind: TermKind::DependentIf {
                        proof: "h".to_string(),
                        cond: Box::new(cond),
                        yes: Box::new(value),
                        no: Box::new(chain),
                    },
                    ty: None,
                },
                None => value,
            };
        }
        chains.push(chain);
    }
    let step = Printed {
        kind: TermKind::Lambda {
            letters: vec![n.x.clone(), n.below.clone()],
            body: Box::new(tuple(chains)),
        },
        ty: None,
    };
    let exists = applied(
        functions_lemma("recursion_exists"),
        vec![order, index, step],
    );
    let mut out = vec![Tactic::Obtain {
        names: vec![n.whole.clone(), n.equation.clone()],
        says: None,
        from: exists,
    }];
    // Each function of the arguments one at a time, from the function of
    // their tuple: `fun n k => H (n, k)`, `.1` of it where there are
    // several.
    let whole = t::hyp(&n.whole);
    let lambdas = count > 1 || m > 1;
    let mut given = Vec::new();
    for j in 0..m {
        let letters: Vec<String> = r
            .arguments
            .iter()
            .map(|a| names::letter(&a.letter))
            .collect();
        let args = tuple(letters.iter().map(|l| t::hyp(l)).collect());
        let value = value_of(applied(whole.clone(), vec![args]), j, m);
        given.push(match lambdas {
            true => Printed {
                kind: TermKind::Lambda {
                    letters,
                    body: Box::new(value),
                },
                ty: None,
            },
            false => whole.clone(),
        });
    }
    given.extend(written.rules.iter().map(|_| Printed {
        kind: TermKind::Open,
        ty: None,
    }));
    out.push(t::call(
        "refine",
        vec![TacticArg::Term(super::super::expr::anonymous(given))],
    ));
    for (i, rule) in r.rules.iter().enumerate() {
        match rule_from_step(r, written, i, rule, &n, lambdas) {
            Route::Built(tactics) => {
                out.push(Tactic::Bullet(Box::new(Tactic::Seq(tactics))))
            }
            Route::Declined(why) => return Route::Declined(why),
        }
    }
    Route::Built(out)
}

/// The value rule `i` gives in the step, as the step writes it of the
/// tuple x: its value with the head's letters the arguments less what the
/// head adds, and each call `F (args) p`, p what says it is below, `.1` of
/// it where the recursion gives several functions.
fn step_value(
    writer: &Writer,
    r: &Recursion,
    written: &RecursionWritten,
    i: usize,
    rule_calls: &[CallBelow],
    n: &Obtaining,
    at_x: &dyn Fn(usize) -> Printed,
) -> Route<Printed> {
    let m = r.names.len();
    let rule = &r.rules[i];
    let mut stand_ins = Vec::new();
    let tree = calls_put(&written.trees[i], rule_calls, &mut stand_ins);
    let mut w = writer.with_letters(writer.letters.clone());
    for (a, ty) in r.arguments.iter().zip(&written.arguments) {
        w.letters
            .insert(a.letter.clone(), LetterType::Number(ty.num));
    }
    for name in &r.names {
        w.letters.insert(name.clone(), written.ty.clone());
    }
    for s in &stand_ins {
        w.letters
            .insert(s.name.clone(), LetterType::Number(written.to));
    }
    // Each call, those inside it first, as `F (args) p`.
    let mut calls_written: BTreeMap<String, Printed> = BTreeMap::new();
    for s in &stand_ins {
        let Some((head, args)) = s.call.children().split_first() else {
            return Route::no("a recursion's call of nothing");
        };
        let Some(place) = r.names.iter().position(|nm| *nm == *head.text()) else {
            return Route::no("a recursion's call of a function it does not give");
        };
        let mut printed = Vec::new();
        for (arg, a) in args.iter().zip(&written.arguments) {
            match w.number_fixed(arg, a.num) {
                Route::Built(p) => {
                    printed.push(doc::forms::substituted_all(&p, &calls_written))
                }
                Route::Declined(why) => return Route::Declined(why),
            }
        }
        let proof = match below_proof(r, &s.below) {
            Route::Built(p) => p,
            Route::Declined(why) => return Route::Declined(why),
        };
        let call = applied(t::hyp(&n.below), vec![tuple(printed), proof]);
        let value = value_of(call, place, m);
        calls_written.insert(s.name.clone(), value);
    }
    let value = match w.number_fixed(&tree, written.to) {
        Route::Built(v) => doc::forms::substituted_all(&v, &calls_written),
        Route::Declined(why) => return Route::Declined(why),
    };
    // The head's letters as the arguments: k of `k + 1` is `x.2 - 1`.
    let int = LeanType::Num(Num::Int);
    let mut letters: BTreeMap<String, Printed> = BTreeMap::new();
    for (at, h) in rule.head.iter().enumerate() {
        match h {
            HeadArgument::Numeral(_) => {}
            HeadArgument::Step { letter, by } => {
                letters.insert(
                    names::letter(letter),
                    Printed::infix(
                        Op::MINUS,
                        at_x(at),
                        Printed::numeral(by.to_string(), int.clone()),
                        int.clone(),
                    ),
                );
            }
            HeadArgument::Letter(letter) => {
                letters.insert(names::letter(letter), at_x(at));
            }
        }
    }
    Route::Built(doc::forms::substituted_all(&value, &letters))
}

/// The tactics that prove rule `i`'s equation from the step's: its letters
/// and their facts introduced, the step's equation at the head, `rw [hH
/// (n + 1, k + 1)]`, read out, `dsimp only`, each earlier rule of the
/// function passed by its condition failing and this one taken by its
/// holding, each shown by `omega`, and the arguments less what the head
/// adds put back, `k + 1 - 1` as k.
fn rule_from_step(
    r: &Recursion,
    written: &RecursionWritten,
    i: usize,
    rule: &RecursionRule,
    n: &Obtaining,
    lambdas: bool,
) -> Route<Vec<Tactic>> {
    let mut out = Vec::new();
    let mut intros = Vec::new();
    for (h, a) in rule.head.iter().zip(&written.arguments) {
        if let Some(letter) = h.letter() {
            let l = names::letter(letter);
            if a.order.is_some() {
                intros.push(l.clone());
                intros.push(format!("h{l}"));
            } else {
                intros.push(l);
            }
        }
    }
    if !intros.is_empty() {
        out.push(Tactic::Intro(intros));
    }
    let dsimp = || t::call("dsimp", vec![TacticArg::Only]);
    if lambdas {
        out.push(dsimp());
    }
    let values: Vec<Printed> = rule
        .head
        .iter()
        .zip(&written.arguments)
        .map(|(h, a)| head_value(h, a.num, false))
        .collect();
    out.push(t::call(
        "rw",
        vec![t::rules(vec![applied(
            t::hyp(&n.equation),
            vec![tuple(values)],
        )])],
    ));
    out.push(dsimp());
    let at_head =
        |at: usize| head_value(&rule.head[at], written.arguments[at].num, true);
    let mut passed = Vec::new();
    for earlier in r.rules[..i].iter().filter(|e| e.name == rule.name) {
        let Some(cond) = rule_condition(earlier, r, &at_head) else {
            return Route::no("a recursion's rule after one that gives every value");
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
    // A letter the head writes plus a numeral stands in the value as the
    // argument less that numeral.
    let named = written.trees[i].names();
    let stepped = rule.head.iter().any(|h| {
        matches!(h, HeadArgument::Step { letter, .. } if named.contains(letter.as_str()))
    });
    if stepped {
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
    /// A recursion a proof lets: its functions and their rules, one
    /// hypothesis named by its label, as a recursion the header lets is
    /// stated (`header_recursions`), which a step cites alike; obtained
    /// from `recursion_exists` (`existence`).
    pub(super) fn define_recursion(
        &mut self,
        d: usize,
        r: &Recursion,
        depth: usize,
    ) -> Route<()> {
        let line = self.thm.defines[d].clone();
        let written = match recursion_written(&self.writer, r, &line, self.rec) {
            Route::Built(w) => w,
            Route::Declined(why) => return Route::Declined(why),
        };
        let Some(calls) = self.rec.recursion_calls.get(&line.label) else {
            return Route::no("a recursion whose calls the checker did not record");
        };
        let proof = match existence(&self.writer, r, &written, calls) {
            Route::Built(p) => p,
            Route::Declined(why) => return Route::Declined(why),
        };
        let fn_ty = written.ty.lean_type();
        let says = written
            .letters
            .iter()
            .rev()
            .fold(written.said(), |body, f| {
                Printed::of(
                    TermKind::Quantified {
                        quant: Quant::Exists,
                        letter: f.clone(),
                        letter_ty: fn_ty.clone(),
                        guard: None,
                        body: Box::new(body),
                        bounded: false,
                    },
                    LeanType::Prop,
                )
            });
        let label = line_name(&line.label);
        let mut obtained = written.letters.clone();
        obtained.push(label.clone());
        self.push_at(
            depth,
            Tactic::Obtain {
                names: obtained,
                says: Some(says),
                from: t::by_term(doc::Proof::Block(proof)),
            },
            line.line,
            Spot::Statement,
        );
        for name in &r.names {
            self.writer.letters.insert(name.clone(), written.ty.clone());
        }
        self.named.insert(line.label.clone(), vec![label]);
        Route::Built(())
    }

    /// A step citing a recursion's rule, B(1, 1) = B(0, 0) + B(0, 1), at
    /// the rule and the values the checker took
    /// (`CheckedTheorem::recursion_steps`): that rule's equation, its place
    /// among the hypothesis's, at each letter its head writes, an index's
    /// with what the record says puts it in the domain (`member`, the
    /// claim's member's fact, where that is the claim's member), `hD1.2.2 0
    /// h 0 h'`, with the arguments put in one form. A rule by cases is
    /// taken at the case the checker took (`recursion_case`).
    pub(super) fn recursion_clause(
        &self,
        cited: &CitedRecursion,
        line: usize,
        member: Option<Printed>,
        writer: &Writer,
    ) -> Route<doc::Proof> {
        let (r, hyp) = (&cited.rule, &cited.hypothesis);
        let Some(taken) = self.rec.recursion_steps.get(&line) else {
            return Route::no("a recursion step the checker did not record");
        };
        let Some(rule) = r.rules.get(taken.rule) else {
            return Route::no("a recursion step by a rule the define does not write");
        };
        let arguments = match argument_types(r) {
            Route::Built(a) => a,
            Route::Declined(why) => return Route::Declined(why),
        };
        let mut indices = taken.indices.iter();
        let mut args = Vec::new();
        for (at, (h, a)) in rule.head.iter().zip(&arguments).enumerate() {
            if h.letter().is_none() {
                continue;
            }
            // An argument over ℕ or ℕ₀ with what the record says puts it
            // there; one over a whole number system at its value alone.
            match a.order {
                Some(_) => {
                    let Some(index) = indices.next() else {
                        return Route::no(
                            "a recursion step with an index the checker did not record",
                        );
                    };
                    let value = match writer.number_fixed(&index.arg, Num::Int) {
                        Route::Built(v) => v,
                        Route::Declined(why) => return Route::Declined(why),
                    };
                    let domain = match self.domain_proof(index, member.clone()) {
                        Route::Built(p) => p,
                        Route::Declined(why) => return Route::Declined(why),
                    };
                    args.push(value);
                    args.push(domain);
                }
                None => {
                    let Some(value) = taken.args.get(at) else {
                        return Route::no(
                            "a recursion step without a parameter's value",
                        );
                    };
                    match writer.number_fixed(value, a.num) {
                        Route::Built(v) => args.push(v),
                        Route::Declined(why) => return Route::Declined(why),
                    }
                }
            }
        }
        let equation = fields(t::hyp(hyp), &projection_path(taken.rule, r.rules.len()));
        let at = match args.is_empty() {
            true => equation,
            false => applied(equation, args),
        };
        let mut tactics = vec![t::name_h(&at)];
        if cited.by_cases.get(taken.rule).copied().unwrap_or(false) {
            match self.recursion_case(line, hyp, &taken.name) {
                Route::Built(rewrites) => tactics.extend(rewrites),
                Route::Declined(why) => return Route::Declined(why),
            }
        }
        tactics.push(t::call("ring_nf", vec![t::at_h(true)]));
        tactics.push(t::call("linarith", vec![]));
        Route::Built(doc::Proof::By(Tactic::Seq(tactics)))
    }
}
