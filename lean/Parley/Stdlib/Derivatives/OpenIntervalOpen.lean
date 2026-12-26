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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Stdlib.Derivatives.InsideIntervalNeighbourhood

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.OpenIntervalOpen

theorem open_interval_open (a : ℝ) (b : ℝ) :
    ((Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ))) := by
  -- 1. mun:open-interval-real
  have s1 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := a) (b := b))
  -- 2. proof
  have s2 : ∀ x ∈ (Set.Ioo a b : Set ℝ), ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) := by
    intro x hK1
    -- 2.1. obtain r: mun:inside-interval-neighbourhood c := x, from K1
    obtain ⟨r, ⟨s2_1a, s2_1b⟩⟩ := (Parley.Stdlib.Derivatives.InsideIntervalNeighbourhood.inside_interval_neighbourhood (a := a) (b := b) (c := x) hK1)
    -- 2.2. exhibit, from 2.1
    exact ⟨r, ⟨s2_1a, s2_1b⟩⟩
  -- 3. def:open U := (a, b), from 1, 2
  exact ⟨s1, s2⟩

end Parley.Stdlib.Derivatives.OpenIntervalOpen
