module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/hammack/set-meets-its-complement-in-nothing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.SetMeetsItsComplementInNothing.SetMeetsWhatItLacksInNothing

theorem set_meets_what_it_lacks_in_nothing {α : Type*} [Nonempty α] (A : Set α) (B : Set α) :
    A ∩ (B \ A) = ∅ := by
  -- the theorem. proof
  have hG : ∀ s ∈ B \ A, ¬ s ∈ A := by
    intro s hK1
    -- 1. def:difference u := s, Y := B, Z := A, from K1
    exact (((Parley.Items.Stdlib.Sets.def_difference (Y := B) (Z := A) (u := s))).mp hK1).2
  -- the suffices line. mun:disjoint-empty Y := A, Z := B ∖ A, from G
  exact (Parley.Items.Stdlib.Sets.mun_disjoint_empty (Y := A) (Z := B \ A) hG)

end Parley.Proofs.Hammack.SetMeetsItsComplementInNothing.SetMeetsWhatItLacksInNothing
