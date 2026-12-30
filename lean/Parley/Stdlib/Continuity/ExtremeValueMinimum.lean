module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Stdlib.Continuity.ContinuousNumberMinus
public import Parley.Stdlib.Continuity.ExtremeValue

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ExtremeValueMinimum

theorem extreme_value_minimum (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) :
    (∃ c ∈ (Set.Icc a b : Set ℝ), ∀ x ∈ (Set.Icc a b : Set ℝ), f c ≤ f x) := by
  -- 1. mun:interval-real
  have s1 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  set! g : ℝ → ℝ := fun x : ℝ => -f x with hD3
  -- 2. proof
  have s2 : ∀ x ∈ (Set.Icc a b : Set ℝ), g x = 0 - f x := by
    intro x hK1
    -- 2.1. D3, from K1
    have s2_1 : g x = -f x := by simp (disch := omega) only [hD3]
    -- 2.2. calculation
    calc g x = -f x := s2_1
      _ = 0 - f x := by ring1
  -- 3. membership, from D3
  have s3 : ∀ x ∈ (Set.Icc a b : Set ℝ), True := by intro x h_x; exact by trivial
  -- 4. mun:function-into, from 3
  have s4 : Set.MapsTo g (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 5. thm:continuous-number-minus D := [a, b], k := 0, from H5, 1, 2
  have r2509_1 : Set.MapsTo g (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact s4
  have s5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (g x - g c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousNumberMinus.continuous_number_minus (D := (Set.Icc a b : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) (k := (0 : ℝ)) hH5 s2)
  -- 6. obtain c: thm:extreme-value f := g, from H3, 5
  have r2513_1 : Set.MapsTo g (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact s4
  obtain ⟨c, s6a, s6b⟩ := (Parley.Stdlib.Continuity.ExtremeValue.extreme_value (a := a) (b := b) hH3 (f := g) (Set.mapsTo_univ _ _) s5)
  -- 7. proof
  have s7 : ∀ x ∈ (Set.Icc a b : Set ℝ), f c ≤ f x := by
    intro x hK2
    -- 7.1. instantiate x := x in line 6, from K2
    have s7_1 : g x ≤ g c := by exact (s6b x hK2)
    -- 7.2. D3, from K2
    have s7_2 : g x = -f x := by simp (disch := omega) only [hD3]
    -- 7.3. D3, from 6
    have s7_3 : g c = -f c := by simp (disch := omega) only [hD3]
    -- 7.4. substitute
    have s7_4 : -f x ≤ -f c := by
      have c1 : g x = -f x := congrArg (fun t : ℝ => t) s7_2
      have row1 : -f x ≤ g c := Eq.subst (motive := (fun t : ℝ => t ≤ g c)) c1 s7_1
      have c2 : g c = -f c := congrArg (fun t : ℝ => t) s7_3
      have row2 : -f x ≤ -f c := Eq.subst (motive := (fun t : ℝ => -f x ≤ t)) c2 row1
      exact row2
    -- 7.5. inequalities
    linarith only [s7_4]
  -- 8. exhibit, from 6, 7
  exact ⟨c, s6a, s7⟩

end Parley.Stdlib.Continuity.ExtremeValueMinimum
