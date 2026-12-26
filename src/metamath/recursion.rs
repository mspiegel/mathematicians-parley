//! A define by recursion, written as set.mm's well-founded recursion.
//!
//! `let B(n, 0) = 1, B(0, k + 1) = 0, B(n + 1, k + 1) = B(n, k) + B(n, k +
//! 1), for n ∈ ℕ₀, k ∈ ℕ₀` is one function F = frecs(T, D, G) on the points
//! its arguments make (`PointShape`): D is the set of points, T the order a
//! call is below its rule's head by (`Order`), and G the operation taking a
//! point and F below it to the value the rules give there, each rule taken
//! where its head's arguments say. Each name the define gives is the map
//! from its arguments to its part of F at their point.
//!
//! The value a step citing the define takes is proved from `frr2`
//! (`elaborate::recursion`).

use std::collections::BTreeSet;
use std::slice;

use indexmap::IndexMap;

use super::reading::map_over;
use super::state::{self, Elaborator};
use crate::checker::record::SymbolRecursion;
use crate::corpus::{ArgumentRole, HeadArgument, Recursion, RecursionRule};
use crate::formula::page::Written;
use crate::formula::Node;
use crate::outcome::Checked;
use crate::term::Rpn;
use crate::{t, targets};

/// Where each argument of a recursion's functions stands in the point the
/// recursion is taken at: the indices, in bracket order, as one tuple, and
/// the parameters beside them as another where there are any.
///
/// One index is the point itself; two or more are pairs nested to the left,
/// ⟨⟨k₁, k₂⟩, k₃⟩, so that the first of each pair holds the indices before
/// its last, the order `frxp` compares a product in. With parameters the
/// point is ⟨indices, parameters⟩, the parameters nested the same way.
#[derive(Clone, Debug)]
pub struct PointShape {
    roles: Vec<ArgumentRole>,
}

impl PointShape {
    pub fn of(said: &Recursion) -> PointShape {
        PointShape {
            roles: said.arguments.iter().map(|a| a.role).collect(),
        }
    }

    /// The places of the arguments of `role`, in bracket order.
    pub fn places(&self, role: ArgumentRole) -> Vec<usize> {
        (0..self.roles.len())
            .filter(|&i| self.roles[i] == role)
            .collect()
    }

    /// Whether the point holds parameters beside its indices.
    pub fn has_parameters(&self) -> bool {
        self.roles.contains(&ArgumentRole::Parameter)
    }

    /// The point `args`, one term for each argument in bracket order, make.
    pub fn point(&self, args: &[Rpn]) -> Rpn {
        let of = |role| -> Vec<Rpn> {
            self.places(role).iter().map(|&i| args[i].clone()).collect()
        };
        let indices = nested(&of(ArgumentRole::Index));
        if !self.has_parameters() {
            return indices;
        }
        t!(indices, nested(&of(ArgumentRole::Parameter)), "cop")
    }

    /// The term giving argument `arg` of the point `point`, by `1st` and
    /// `2nd` taken from the outside in.
    pub fn place(&self, point: &Rpn, arg: usize) -> Rpn {
        let role = self.roles[arg];
        let places = self.places(role);
        let at = places
            .iter()
            .position(|&i| i == arg)
            .expect("an argument's place");
        let tuple = match (self.has_parameters(), role) {
            (false, _) => point.clone(),
            (true, ArgumentRole::Index) => t!(point, "c1st", "cfv"),
            (true, ArgumentRole::Parameter) => t!(point, "c2nd", "cfv"),
        };
        component(&tuple, at, places.len())
    }

    /// The set of points, from the set each argument runs over: the
    /// indices' sets multiplied as the point nests them, and the
    /// parameters' beside them.
    pub fn domain(&self, over: &[Rpn]) -> Rpn {
        let of = |role| -> Vec<Rpn> {
            self.places(role).iter().map(|&i| over[i].clone()).collect()
        };
        let indices = product(&of(ArgumentRole::Index));
        if !self.has_parameters() {
            return indices;
        }
        t!(indices, product(&of(ArgumentRole::Parameter)), "cxp")
    }
}

/// `parts` as pairs nested to the left; one part alone.
fn nested(parts: &[Rpn]) -> Rpn {
    let mut out = parts[0].clone();
    for p in &parts[1..] {
        out = t!(out, p, "cop");
    }
    out
}

/// `sets` multiplied as `nested` pairs their members.
fn product(sets: &[Rpn]) -> Rpn {
    let mut out = sets[0].clone();
    for s in &sets[1..] {
        out = t!(out, s, "cxp");
    }
    out
}

/// Part `at` of `count` nested to the left in `tuple`.
fn component(tuple: &Rpn, at: usize, count: usize) -> Rpn {
    if count == 1 {
        return tuple.clone();
    }
    if at == count - 1 {
        return t!(tuple, "c2nd", "cfv");
    }
    component(&t!(tuple, "c1st", "cfv"), at, count - 1)
}

/// The part of a value of a recursion giving `count` names that is the
/// name at `at`: the value itself for one name, and for more a pair whose
/// first is the first name's and whose second is the rest.
pub fn part_of(value: &Rpn, at: usize, count: usize) -> Rpn {
    let mut of = value.clone();
    for _ in 0..at {
        of = t!(of, "c2nd", "cfv");
    }
    if at + 1 < count {
        of = t!(of, "c1st", "cfv");
    }
    of
}

/// The values of each name at a point as one value, as `part_of` takes them
/// apart.
fn tuple_of(values: &[Rpn]) -> Rpn {
    if values.len() == 1 {
        return values[0].clone();
    }
    t!(values[0], tuple_of(&values[1..]), "cop")
}

/// The order a recursion's calls are below their heads by: the indices
/// compared in bracket order, the first that differs deciding, and the
/// parameters compared only where every index is the same, which no call
/// is, by membership, which is well-founded on any set (`zfregfr`).
#[derive(Clone, Debug)]
pub enum Order {
    /// `<` on one index's set, ℕ₀ or ℕ, `least` its least member.
    Less { over: Rpn, least: u32 },
    /// `_E` on the parameters' tuples.
    Membership { over: Rpn },
    /// The order `frxp` makes on the product of two sets: by the first
    /// part, and where the first parts are the same by the second.
    Lexical(Box<Lexical>),
}

/// The order `frxp` makes on `first`'s set times `second`'s, the relation
/// {⟨x, y⟩ | `condition`}.
#[derive(Clone, Debug)]
pub struct Lexical {
    pub first: Order,
    pub second: Order,
    /// The two letters the relation binds.
    pub x: String,
    pub y: String,
    /// What the relation says of x and y.
    pub condition: Rpn,
}

impl Order {
    /// The order as a set.mm class.
    pub fn term(&self) -> Rpn {
        match self {
            Order::Less { .. } => t!("clt"),
            Order::Membership { .. } => t!("cep"),
            Order::Lexical(l) => t!(l.condition, l.x, l.y, "copab"),
        }
    }

    /// The set it orders.
    pub fn over(&self) -> Rpn {
        match self {
            Order::Less { over, .. } | Order::Membership { over } => over.clone(),
            Order::Lexical(l) => t!(l.first.over(), l.second.over(), "cxp"),
        }
    }

    /// The lexical order of `first` then `second`, over the letters `x`
    /// and `y`, as `frxp` states it.
    fn lexical(first: Order, second: Order, x: String, y: String) -> Order {
        let over = t!(first.over(), second.over(), "cxp");
        let (xc, yc) = (t!(x, "cv"), t!(y, "cv"));
        let part = |of: &Rpn, label: &str| t!(of, label, "cfv");
        let members = t!(t!(xc, over, "wcel"), t!(yc, over, "wcel"), "wa");
        let by_first = t!(part(&xc, "c1st"), part(&yc, "c1st"), first.term(), "wbr");
        let by_second = t!(
            t!(part(&xc, "c1st"), part(&yc, "c1st"), "wceq"),
            t!(part(&xc, "c2nd"), part(&yc, "c2nd"), second.term(), "wbr"),
            "wa"
        );
        let condition = t!(members, t!(by_first, by_second, "wo"), "wa");
        Order::Lexical(Box::new(Lexical {
            first,
            second,
            x,
            y,
            condition,
        }))
    }
}

/// How a define by recursion is built in set.mm (`recursion_terms`).
#[derive(Clone, Debug)]
pub struct Recurrence {
    /// The define as the page writes it.
    pub said: Recursion,
    pub shape: PointShape,
    /// Each argument's set, in bracket order.
    pub over: Vec<Rpn>,
    /// The set of points, D.
    pub domain: Rpn,
    /// The order on D, T.
    pub order: Order,
    /// The operation taking a point and the function below it to the
    /// values there, G = (z ∈ _V, f ∈ _V ↦ …).
    pub step: Rpn,
    /// G with the letters its rules' values bind spelt as the rules spell
    /// them, where `step` spells them apart: a symbol's (`recurrence`).
    pub step_as_written: Option<Rpn>,
    /// G's two letters, the point's and the function's.
    pub point_letter: String,
    pub function_letter: String,
    /// Two letters G is spelt over where it is applied: what it is applied
    /// to holds F, and with it G's own letters, which `ovmpog` holds apart
    /// from it.
    pub free_point: String,
    pub free_function: String,
    /// frecs(T, D, G).
    pub function: Rpn,
    /// What fills the symbol's slot, where its one name is a symbol a
    /// define gives, `f♯⁽ᵏ⁾`, which is written as F at its point wherever
    /// it stands (`symbol_function`) and has no map of its own. None of a
    /// define by recursion of named functions.
    pub slot: Option<SlotFilled>,
}

/// A symbol's slot and the term in it: f of `f⁽ᵏ⁾` and g′ of `(g′)⁽ᵏ⁾`. The
/// define's rules are written with the letter, and read with the term.
#[derive(Clone, Debug)]
pub struct SlotFilled {
    pub letter: String,
    pub term: Rpn,
}

/// The symbol a recursion gives, as a page writes it
/// (`Elaborator::recurrence`).
struct SymbolWritten {
    /// The name of its notation.
    notation: String,
    slot: SlotFilled,
}

impl Recurrence {
    /// How many names the define gives.
    pub fn count(&self) -> usize {
        self.said.names.len()
    }

    /// G's rule, the values of the names at G's point.
    pub fn step_rule(&self, me: &Elaborator<'_>) -> Rpn {
        let map = me.to_term(self.step_as_written.as_ref().unwrap_or(&self.step));
        me.rpn(&map.children()[4])
    }
}

/// A recursion's parts as trees (`Elaborator::recurrence`).
#[derive(Clone, Copy)]
struct RulesRead<'r> {
    /// The set each argument runs over, in bracket order.
    sets: &'r [Node],
    /// Each rule's value, in the order written.
    values: &'r [Node],
}

/// A symbol given by recursion with a term in its slot, by which its
/// function is kept (`Elaborator::symbol_function`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SymbolKey {
    /// The name of the notation the symbol is written by.
    pub notation: String,
    /// The term in its slot.
    pub slot: Rpn,
}

/// While a recursion's rules are read: the names whose calls are values of
/// `function` at the point their arguments make (`Elaborator::term`).
#[derive(Clone, Debug)]
pub struct CallsRead {
    pub names: Vec<String>,
    pub function: Rpn,
    pub shape: PointShape,
    /// Where the recursion gives a symbol, the name of the notation the
    /// symbol is written by: a call is the symbol written, `f♯⁽ᵏ⁾`, its
    /// index its one argument.
    pub symbol: Option<String>,
}

impl CallsRead {
    /// A call of one of the names at `args`, read: its part of the function
    /// at their point; None where `name` is none of them.
    pub fn call(&self, name: &str, args: &[Rpn]) -> Option<Rpn> {
        let at = self.names.iter().position(|n| n == name)?;
        let value = t!(self.shape.point(args), self.function, "cfv");
        Some(part_of(&value, at, self.names.len()))
    }
}

impl<'a> Elaborator<'a> {
    /// Each name a define by recursion gives, as its set.mm term: the map
    /// from its arguments to its part of F at their point
    /// (`Recurrence`). Written once per define and kept, so the statement
    /// and the proof speak of one recursion, with letters of its own the
    /// page never writes; a statement citing it is fitted to it whatever
    /// letters it binds (`cited_pushes`).
    pub fn recursion_terms(
        &mut self,
        label: &str,
        line: usize,
        said: &Recursion,
    ) -> Checked<IndexMap<String, Rpn>> {
        if let Some(maps) = self.recursion_maps.get(label) {
            return Ok(maps.clone());
        }
        let mut sets = Vec::new();
        for a in &said.arguments {
            sets.push(self.read_one(&Written::new(&a.domain, &self.thm.path, line))?);
        }
        let mut trees = Vec::new();
        for rule in &said.rules {
            trees.push(self.read_one(&rule.rule.written(&self.thm.path, line))?);
        }
        let read = RulesRead {
            sets: &sets,
            values: &trees,
        };
        let function = self.recurrence(said, read, line, None)?;
        let made = &self.recursions[&function];
        let (shape, over) = (made.shape.clone(), made.over.clone());
        let mut maps = IndexMap::new();
        for (at, name) in said.names.iter().enumerate() {
            let mut vars = Vec::new();
            for _ in &said.arguments {
                vars.push(self.spare_var()?);
            }
            let args: Vec<Rpn> = vars.iter().map(|v| t!(v, "cv")).collect();
            let value = t!(shape.point(&args), function, "cfv");
            let body = part_of(&value, at, said.names.len());
            maps.insert(name.clone(), map_over(&vars, &over, body));
        }
        self.recursion_maps.insert(label.to_string(), maps.clone());
        Ok(maps)
    }

    /// The function a symbol a define gives by recursion is, with `slot`
    /// in the symbol's slot: frecs(T, D, G) on the index alone, its rules
    /// read as the checker read them (`SymbolRecursion::values`) with the
    /// slot's letter standing for `slot` (`SYNTAX.md`, a symbol given by
    /// recursion). The symbol at an index is the function's value there,
    /// written where it stands (`Elaborator::term`). Made once for each
    /// term in the slot, and kept.
    pub fn symbol_function(
        &mut self,
        notation: &str,
        symbol: &SymbolRecursion,
        slot: &Node,
    ) -> Checked<Rpn> {
        let filled = self.term(slot)?;
        // The function's rules are read as kernel terms (`recurrence`), and a
        // target's hole is none.
        if filled.tokens().iter().any(|t| targets::is_hole(t.as_str())) {
            return Err(
                self.unreached(self.at, "a symbol with a target's hole in its slot")
            );
        }
        let key = SymbolKey {
            notation: notation.to_string(),
            slot: filled.clone(),
        };
        if let Some(function) = self.symbol_functions.get(&key) {
            return Ok(function.clone());
        }
        // f′ in the slot is one term whatever letters it binds, and its
        // function is made once: another would draw letters of its own for
        // everything the rules bind.
        let made = self.symbol_functions.iter().find_map(|(other, function)| {
            (other.notation == key.notation && self.rebound(&other.slot, &key.slot))
                .then(|| function.clone())
        });
        if let Some(function) = made {
            self.symbol_functions.insert(key, function.clone());
            return Ok(function);
        }
        let kept = self.names.insert(symbol.slot.clone(), filled.clone());
        let read = RulesRead {
            sets: slice::from_ref(&symbol.index_set),
            values: &symbol.values,
        };
        let function = self.recurrence(
            &symbol.recursion,
            read,
            self.at,
            Some(SymbolWritten {
                notation: notation.to_string(),
                slot: SlotFilled {
                    letter: symbol.slot.clone(),
                    term: filled,
                },
            }),
        );
        match kept {
            Some(t) => self.names.insert(symbol.slot.clone(), t),
            None => self.names.shift_remove(&symbol.slot),
        };
        let function = function?;
        self.symbol_functions.insert(key, function.clone());
        Ok(function)
    }

    /// How a define by recursion is built (`Recurrence`), from its rules
    /// as `read`: kept by its function, which is given back. `symbol` is
    /// the symbol the recursion gives, where it gives one, whose calls are
    /// the symbol written.
    fn recurrence(
        &mut self,
        said: &Recursion,
        read: RulesRead<'_>,
        line: usize,
        symbol: Option<SymbolWritten>,
    ) -> Checked<Rpn> {
        let shape = PointShape::of(said);
        let trees = read.values;
        let mut over = Vec::new();
        for set in read.sets {
            over.push(self.term(set)?);
        }
        let domain = shape.domain(&over);
        let order = self.order_of(said, &shape, &over)?;
        let filled = symbol.as_ref().map(|s| s.slot.term.clone());
        let mut drawn = BTreeSet::new();
        let point_letter = self.function_letter(filled.as_ref(), &mut drawn)?;
        let function_letter = self.function_letter(filled.as_ref(), &mut drawn)?;
        let free_point = self.function_letter(filled.as_ref(), &mut drawn)?;
        let free_function = self.function_letter(filled.as_ref(), &mut drawn)?;
        let point = t!(point_letter, "cv");
        let (notation, slot) = match symbol {
            Some(s) => (Some(s.notation), Some(s.slot)),
            None => (None, None),
        };
        let calls = CallsRead {
            names: said.names.clone(),
            function: t!(function_letter, "cv"),
            shape: shape.clone(),
            symbol: notation,
        };
        let tree_of = |rule: &RecursionRule| {
            said.rules
                .iter()
                .position(|r| r == rule)
                .and_then(|i| trees.get(i))
                .cloned()
        };
        let mut values = Vec::new();
        for name in &said.names {
            let rules: Vec<&RecursionRule> = said.rules_of(name).collect();
            let Some((last, before)) = rules.split_last() else {
                return Err(self.unreached(line, format!("{name} is given by no rule")));
            };
            let Some(tree) = tree_of(last) else {
                return Err(self.unreached(line, "a rule with no value read"));
            };
            let letters = self.letters_at(last, &shape, &point)?;
            let mut value = self.rule_read(&tree, &letters, &calls)?;
            for rule in before.iter().rev() {
                let Some(condition) = self.head_condition(rule, said, &point, &over)?
                else {
                    return Err(self.unreached(
                        line,
                        format!(
                            "{} holds everywhere, and a rule is written after it",
                            rule.head_written()
                        ),
                    ));
                };
                let Some(tree) = tree_of(rule) else {
                    return Err(self.unreached(line, "a rule with no value read"));
                };
                let letters = self.letters_at(rule, &shape, &point)?;
                let read = self.rule_read(&tree, &letters, &calls)?;
                value = t!(condition, read, value, "cif");
            }
            values.push(value);
        }
        let step_of = |values: &[Rpn]| {
            t!(
                point_letter,
                function_letter,
                "cvv",
                "cvv",
                tuple_of(values),
                "cmpo"
            )
        };
        // A symbol's function stands inside the values its rules give, as
        // their calls, so the letters those values bind are spelt apart in
        // the function: a value read out under its rule's own letter holds
        // the function, and a binder of that letter over it could be
        // neither carried nor renamed. G as the rules spell it is kept
        // beside, and taken at each point (`step_at`).
        let (step, step_as_written) = match slot.is_some() {
            true => {
                let bound = self.letters_bound(&self.to_term(&tuple_of(&values)));
                let mut apart = state::Binding::new();
                for letter in bound {
                    let fresh = self.function_letter(filled.as_ref(), &mut drawn)?;
                    apart.insert(letter, self.var_of(&fresh));
                }
                let moved: Vec<Rpn> = values
                    .iter()
                    .map(|v| self.rpn(&self.to_term(v).substitute(&apart)))
                    .collect();
                (step_of(&moved), Some(step_of(&values)))
            }
            false => (step_of(&values), None),
        };
        let function = t!(domain, order.term(), step, "cfrecs");
        self.recursions.insert(
            function.clone(),
            Recurrence {
                said: said.clone(),
                shape,
                over,
                domain,
                order,
                step,
                step_as_written,
                point_letter,
                function_letter,
                free_point,
                free_function,
                function: function.clone(),
                slot,
            },
        );
        Ok(function)
    }

    /// A letter for a recursion's function to bind, none of `drawn`, which
    /// it is added to. The functions of a symbol at two slots, f⁽ᵏ⁾ and
    /// (f′)⁽ᵏ⁾, stand beside each other and bind the same letters; one
    /// standing in the other's slot, `filled`, keeps its own, so that no
    /// letter is bound inside a binder of itself. A letter once drawn here
    /// is no name's (`spare_var`). A recursion that gives no symbol draws
    /// its letters fresh.
    fn function_letter(
        &mut self,
        filled: Option<&Rpn>,
        drawn: &mut BTreeSet<String>,
    ) -> Checked<String> {
        let Some(slot) = filled else {
            return self.spare_var();
        };
        let again = self
            .symbol_letters
            .iter()
            .find(|l| !drawn.contains(*l) && !slot.has(l))
            .cloned();
        let letter = match again {
            Some(letter) => letter,
            None => {
                let letter = self.spare_var()?;
                self.symbol_letters.push(letter.clone());
                letter
            }
        };
        drawn.insert(letter.clone());
        Ok(letter)
    }

    /// The order a recursion's calls are below their heads by
    /// (`Order`), each lexical order over letters of its own: `frxp` holds
    /// the letters of the order it builds on apart from its own.
    fn order_of(
        &mut self,
        said: &Recursion,
        shape: &PointShape,
        over: &[Rpn],
    ) -> Checked<Order> {
        let mut order: Option<Order> = None;
        for i in shape.places(ArgumentRole::Index) {
            let less = Order::Less {
                over: over[i].clone(),
                least: said.arguments[i].least(),
            };
            order = Some(match order {
                None => less,
                Some(before) => {
                    let (x, y) = (self.spare_var()?, self.spare_var()?);
                    Order::lexical(before, less, x, y)
                }
            });
        }
        let Some(indices) = order else {
            return Err(
                self.unreached(self.at, "a recursion whose rules recur on no argument")
            );
        };
        if !shape.has_parameters() {
            return Ok(indices);
        }
        let parameters: Vec<Rpn> = shape
            .places(ArgumentRole::Parameter)
            .iter()
            .map(|&i| over[i].clone())
            .collect();
        let membership = Order::Membership {
            over: product(&parameters),
        };
        let (x, y) = (self.spare_var()?, self.spare_var()?);
        Ok(Order::lexical(indices, membership, x, y))
    }

    /// Each letter `rule`'s head binds, as the term giving it at the point
    /// `point`: an index written k + j is its place less j, and one written
    /// alone, or a parameter, its place.
    pub(in crate::metamath) fn letters_at(
        &mut self,
        rule: &RecursionRule,
        shape: &PointShape,
        point: &Rpn,
    ) -> Checked<IndexMap<String, Rpn>> {
        let mut out = IndexMap::new();
        for (i, head) in rule.head.iter().enumerate() {
            let place = shape.place(point, i);
            match head {
                HeadArgument::Numeral(_) => {}
                HeadArgument::Step { letter, by } => {
                    let by = self.numeral(*by)?;
                    out.insert(letter.clone(), t!(place, by, "cmin", "co"));
                }
                HeadArgument::Letter(letter) => {
                    out.insert(letter.clone(), place);
                }
            }
        }
        Ok(out)
    }

    /// Where `rule`'s head holds at the point `point`: each index it writes
    /// as a numeral is that numeral, and each it writes as k + j less j is
    /// in the index's set, the conditions joined from the left. None where
    /// the head writes every index as a letter alone, and holds everywhere.
    fn head_condition(
        &mut self,
        rule: &RecursionRule,
        said: &Recursion,
        point: &Rpn,
        over: &[Rpn],
    ) -> Checked<Option<Rpn>> {
        let shape = PointShape::of(said);
        let mut out: Option<Rpn> = None;
        for (i, head) in rule.head.iter().enumerate() {
            let place = shape.place(point, i);
            let one = match head {
                HeadArgument::Numeral(n) => t!(place, self.numeral(*n)?, "wceq"),
                HeadArgument::Step { by, .. } => {
                    t!(t!(place, self.numeral(*by)?, "cmin", "co"), over[i], "wcel")
                }
                HeadArgument::Letter(_) => continue,
            };
            out = Some(match out {
                None => one,
                Some(before) => t!(before, one, "wa"),
            });
        }
        Ok(out)
    }

    /// The numeral `n` as set.mm spells it.
    pub(in crate::metamath) fn numeral(&mut self, n: u32) -> Checked<Rpn> {
        self.term(&Node::numeral(&n.to_string()))
    }

    /// A rule's value `node` as a term, each letter its head binds read as
    /// `letters` gives it and each call of the define's names as `calls`
    /// reads it.
    fn rule_read(
        &mut self,
        node: &Node,
        letters: &IndexMap<String, Rpn>,
        calls: &CallsRead,
    ) -> Checked<Rpn> {
        let kept_calls = self.recurring.replace(calls.clone());
        let kept: Vec<(String, Option<Rpn>)> = letters
            .keys()
            .map(|l| (l.clone(), self.names.get(l).cloned()))
            .collect();
        for (letter, term) in letters {
            self.names.insert(letter.clone(), term.clone());
        }
        let read = self.term(node);
        for (letter, was) in kept {
            match was {
                Some(t) => self.names.insert(letter, t),
                None => self.names.shift_remove(&letter),
            };
        }
        self.recurring = kept_calls;
        read
    }
}
