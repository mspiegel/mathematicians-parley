//! Functions on a set itself, the members of a set of functions
//! (`Members::Maps`): a value τ(x) is the bridges' `valueOf τ x`, 0 off the
//! set, and the sign of a permutation `sgn σ`, 0 of a map that is no
//! permutation. That x is in the set, and that σ permutes it, are
//! conditions the checker asks where each is written
//! (`CheckedTheorem::conditions`), as an entry's indices are.

use super::*;
use crate::lean::doc::bridges::BridgeModule;
use crate::lean::doc::Source;
use crate::notations::{APPLICATION, SIGN};

/// Where the bridges' definitions of functions are.
const BRIDGE: Source = Source::Bridge(BridgeModule::Functions);

impl Writer<'_> {
    /// A number a function on a set itself gives: its value at a point,
    /// `valueOf τ x`, or the sign of a permutation, `sgn σ`, with the
    /// number type it is of. None for any other term.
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

    /// A letter that is a function on a set of numbers itself, into
    /// numbers; None for any other term.
    fn map_on(&self, map: &Node) -> Option<MapOn> {
        if !map.is_name() {
            return None;
        }
        let ty = self.letters.get(map.text().as_str())?;
        let LetterType::Member(Members::Maps { from, to, .. }) = ty else {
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
            from: *from,
            to: *to,
        })
    }

    /// τ(x), `valueOf τ x`, its point at the type τ takes.
    fn valued(&self, on: MapOn, x: &Node) -> Route<(Printed, Num)> {
        self.number(x, on.from).map(|x| {
            let value = Printed::applied(
                "LeanBridges.Functions.valueOf",
                BRIDGE,
                vec![on.letter, x],
                LeanType::Num(on.to),
            );
            (value, on.to)
        })
    }
}

/// A function on a set of numbers itself, as Lean writes it.
struct MapOn {
    /// Its letter, of type `↥X → ℤ`.
    letter: Printed,
    /// The number type of the set it is on.
    from: Num,
    /// The number type of its values.
    to: Num,
}

/// sgn(σ), `sgn σ`, an integer.
fn signed(on: MapOn) -> (Printed, Num) {
    let sign = Printed::applied(
        "LeanBridges.Functions.sgn",
        BRIDGE,
        vec![on.letter],
        LeanType::Num(Num::Int),
    );
    (sign, Num::Int)
}
