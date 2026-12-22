module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.OpenWithinClosed

theorem open_within_closed (a : ℝ) (b : ℝ) :
    (Set.Ioo a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by
  -- the theorem. proof
  have hG : ∀ x ∈ (Set.Ioo a b : Set ℝ), x ∈ (Set.Icc a b : Set ℝ) := by
    intro x hK1
    -- 1. def:open-interval, from K1
    have s1 : (True ∧ a < x) ∧ x < b := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := a) (b := b))).mp hK1).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := a) (b := b))).mp hK1).2⟩
    -- 2. def:interval
    have r3110_1 : a ≤ x := by linarith only [s1.1.2]
    have r3110_2 : x ≤ b := by linarith only [s1.2]
    exact ((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := a) (b := b))).mpr ⟨⟨by trivial, r3110_1⟩, r3110_2⟩
  -- the suffices line. def:subset, from G
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)))).mpr hG

end Parley.Stdlib.Derivatives.OpenWithinClosed
