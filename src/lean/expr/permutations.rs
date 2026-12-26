//! The members of a set of functions (`Members::Maps`), of numbers: a value
//! τ(x) is Lean's `τ x`, and the sign of a permutation of X is `sgn X σ`, 0
//! of a map that is no permutation. That x is in the set, and that σ
//! permutes it, are conditions the checker asks where each is written
//! (`CheckedTheorem::conditions`), as an entry's indices are.

use super::*;
use crate::lean::doc::bridges::BridgeModule;
use crate::lean::doc::{Arg, Source, TermKind};
use crate::notations::{APPLICATION, SIGN};

/// Where the bridges' definitions of functions are.
const BRIDGE: Source = Source::Bridge(BridgeModule::Functions);

impl Writer<'_> {
    /// A number a member of a set of functions gives: its value at a point,
    /// `τ x`, or the sign of a permutation, `sgn X σ`, with the number type
    /// it is of. None for any other term.
    pub fn map_number(&self, node: &Node) -> Option<Route<(Printed, Num)>> {
        match (node.notation(), node.children()) {
            (SIGN, [map]) => Some(match self.map_on(map) {
                Some(on) => Route::Built(signed(on)),
                None => Route::no("the sign of a term that is no permutation's letter"),
            }),
            (APPLICATION, [map, x]) => Some(self.valued(self.map_on(map)?, x)),
            _ => None,
        }
    }

    /// A letter that is a member of a set of functions, from numbers to
    /// numbers; None for any other term.
    fn map_on(&self, map: &Node) -> Option<MapOn> {
        if !map.is_name() {
            return None;
        }
        let ty = self.letters.get(map.text().as_str())?;
        let LetterType::Member(Members::Maps { on, from, to }) = ty else {
            return None;
        };
        let (Members::Numbers(from), Members::Numbers(to)) =
            (from.as_ref(), to.as_ref())
        else {
            return None;
        };
        Some(MapOn {
            letter: Printed::letter(
                super::super::names::letter(&map.text()),
                ty.lean_type(),
            ),
            on: (**on).clone(),
            from: *from,
            to: *to,
        })
    }

    /// τ(x), `τ x`, its point at the type τ takes.
    fn valued(&self, map: MapOn, x: &Node) -> Route<(Printed, Num)> {
        self.number(x, map.from).map(|x| {
            let value = Printed::of(
                TermKind::App {
                    head: Box::new(map.letter),
                    args: vec![Arg::Explicit(x)],
                    explicit: false,
                },
                LeanType::Num(map.to),
            );
            (value, map.to)
        })
    }
}

/// A member of a set of functions from numbers to numbers, as Lean writes
/// it.
struct MapOn {
    /// Its letter, of type `ℤ → ℤ`.
    letter: Printed,
    /// The set it is on.
    on: Printed,
    /// The number type of the set it is on.
    from: Num,
    /// The number type of its values.
    to: Num,
}

/// sgn(σ), `sgn X σ`, an integer.
fn signed(map: MapOn) -> (Printed, Num) {
    let sign = Printed::applied(
        "LeanBridges.Functions.sgn",
        BRIDGE,
        vec![map.on, map.letter],
        LeanType::Num(Num::Int),
    );
    (sign, Num::Int)
}
