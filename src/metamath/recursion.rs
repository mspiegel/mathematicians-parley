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

use indexmap::IndexMap;

use super::reading::map_over;
use super::state::Elaborator;
use crate::corpus::{ArgumentRole, HeadArgument, Recursion, RecursionRule};
use crate::formula::page::Written;
use crate::formula::Node;
use crate::outcome::Checked;
use crate::t;
use crate::term::Rpn;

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
}

impl Recurrence {
    /// How many names the define gives.
    pub fn count(&self) -> usize {
        self.said.names.len()
    }

    /// G's rule, the values of the names at G's point.
    pub fn step_rule(&self, me: &Elaborator<'_>) -> Rpn {
        let map = me.to_term(&self.step);
        me.rpn(&map.children()[4])
    }
}

/// While a recursion's rules are read: the names whose calls are values of
/// `function` at the point their arguments make (`Elaborator::term`).
#[derive(Clone, Debug)]
pub struct CallsRead {
    pub names: Vec<String>,
    pub function: Rpn,
    pub shape: PointShape,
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
        let shape = PointShape::of(said);
        let mut over = Vec::new();
        for a in &said.arguments {
            let written = Written::new(&a.domain, &self.thm.path, line);
            let node = self.read_one(&written)?;
            over.push(self.term(&node)?);
        }
        let domain = shape.domain(&over);
        let order = self.order_of(said, &shape, &over)?;
        let point_letter = self.spare_var()?;
        let function_letter = self.spare_var()?;
        let free_point = self.spare_var()?;
        let free_function = self.spare_var()?;
        let point = t!(point_letter, "cv");
        let calls = CallsRead {
            names: said.names.clone(),
            function: t!(function_letter, "cv"),
            shape: shape.clone(),
        };
        let mut values = Vec::new();
        for name in &said.names {
            let rules: Vec<&RecursionRule> = said.rules_of(name).collect();
            let Some((last, before)) = rules.split_last() else {
                return Err(self.unreached(line, format!("{name} is given by no rule")));
            };
            let letters = self.letters_at(last, &shape, &point)?;
            let mut value = self.rule_read(last, line, &letters, &calls)?;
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
                let letters = self.letters_at(rule, &shape, &point)?;
                let read = self.rule_read(rule, line, &letters, &calls)?;
                value = t!(condition, read, value, "cif");
            }
            values.push(value);
        }
        let step = t!(
            point_letter,
            function_letter,
            "cvv",
            "cvv",
            tuple_of(&values),
            "cmpo"
        );
        let function = t!(domain, order.term(), step, "cfrecs");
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
        self.recursions.insert(
            function.clone(),
            Recurrence {
                said: said.clone(),
                shape,
                over,
                domain,
                order,
                step,
                point_letter,
                function_letter,
                free_point,
                free_function,
                function,
            },
        );
        self.recursion_maps.insert(label.to_string(), maps.clone());
        Ok(maps)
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

    /// `rule`'s value as a term, each letter its head binds read as
    /// `letters` gives it and each call of the define's names as `calls`
    /// reads it. The rule is written on the define's `line`.
    pub(in crate::metamath) fn rule_read(
        &mut self,
        rule: &RecursionRule,
        line: usize,
        letters: &IndexMap<String, Rpn>,
        calls: &CallsRead,
    ) -> Checked<Rpn> {
        let written = rule.rule.written(&self.thm.path, line);
        let node = self.read_one(&written)?;
        let kept_calls = self.recurring.replace(calls.clone());
        let kept: Vec<(String, Option<Rpn>)> = letters
            .keys()
            .map(|l| (l.clone(), self.names.get(l).cloned()))
            .collect();
        for (letter, term) in letters {
            self.names.insert(letter.clone(), term.clone());
        }
        let read = self.term(&node);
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
