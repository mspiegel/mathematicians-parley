module

public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Stdlib.Continuity.ContinuousBounded
public import Parley.Stdlib.Continuity.ContinuousScaled
public import Parley.Stdlib.Functions.NumberTimesFunctionType

/-! Written from proofs/wiedijk/liouville.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Liouville.ContinuousBoundedBothWays

lemma continuous_bounded_both_ways (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) :
    (∃ B : ℝ, ∀ x ∈ (Set.Icc a b : Set ℝ), abs (f x) ≤ B) := by
  -- 1. obtain P: thm:continuous-bounded, from H3, H5
  obtain ⟨P, s1⟩ := (Parley.Stdlib.Continuity.ContinuousBounded.continuous_bounded (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) hH5)
  -- 2. mun:interval-real
  have s2 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  -- 3. mun:number-times-function-type c := −1, from 2
  have s3 : Set.MapsTo ((fun _ : ℝ => (-1 : ℝ)) * f) (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Functions.NumberTimesFunctionType.number_times_function_type (X := (Set.Icc a b : Set ℝ)) s2 (f := f) (Set.mapsTo_univ _ _) (c := (-1 : ℝ)))
  -- 4. thm:continuous-scaled k := −1, from H5, 2
  have s4 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (((fun _ : ℝ => (-1 : ℝ)) * f) x - ((fun _ : ℝ => (-1 : ℝ)) * f) c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousScaled.continuous_scaled (D := (Set.Icc a b : Set ℝ)) s2 (f := f) (Set.mapsTo_univ _ _) (k := (-1 : ℝ)) hH5)
  -- 5. obtain Q: thm:continuous-bounded f := (−1)·f, from H3, 3, 4
  obtain ⟨Q, s5⟩ := (Parley.Stdlib.Continuity.ContinuousBounded.continuous_bounded (a := a) (b := b) hH3 (f := ((fun _ : ℝ => (-1 : ℝ)) * f)) (Set.mapsTo_univ _ _) s4)
  -- 6. mun:le-max x := P, y := Q
  have s6a : P ≤ max P Q := by exact (Parley.Items.Stdlib.Numbers.mun_le_max_1 (x := P) (y := Q))
  have s6b : Q ≤ max P Q := by exact (Parley.Items.Stdlib.Numbers.mun_le_max_2 (x := P) (y := Q))
  -- 7. mun:max-real x := P, y := Q
  -- 8. proof
  have s8 : ∀ x ∈ (Set.Icc a b : Set ℝ), abs (f x) ≤ max P Q := by
    intro x hK1
    -- 8.1. mun:function-value, from K1
    -- 8.2. axi:excluded-middle P := f(x) ≥ 0
    have s8_2 : f x ≥ 0 ∨ ¬ f x ≥ 0 := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := f x ≥ 0))
    -- 8.3. cases, from 8.2
    rcases s8_2 with hC1 | hC2
    · skip
      -- 8.3.1. def:abs x := f(x), from C1, 8.1
      have s8_3_1 : abs (f x) = f x := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := f x)) hC1
      -- 8.3.2. instantiate x := x in line 1, from K1
      have s8_3_2 : f x ≤ P := by exact (s1 x hK1)
      -- 8.3.3. transitivity, from 8.3.1, 8.3.2, 6
      exact le_trans (Eq.trans_le s8_3_1 s8_3_2) s6a
    · skip
      -- 8.3.4. inequalities, from C2
      have s8_3_4 : f x < 0 := by linarith only [hC2]
      -- 8.3.5. def:abs x := f(x), from 8.1, 8.3.4
      have s8_3_5 : abs (f x) = -f x := by exact (Parley.Items.Stdlib.Numbers.def_abs_2 (x := f x)) s8_3_4
      -- 8.3.6. algebra
      have s8_3_6 : -f x = -1 * f x := by ring1
      -- 8.3.7. mun:number-times-function-value, from K1
      have s8_3_7 : ((fun _ : ℝ => (-1 : ℝ)) * f) x = -1 * f x := by exact (Parley.Items.Stdlib.Functions.mun_number_times_function_value (f := f) (X := (Set.Icc a b : Set ℝ)) (x := x) (c := (-1 : ℝ)) hK1)
      -- 8.3.8. instantiate x := x in line 5, from K1
      have s8_3_8 : ((fun _ : ℝ => (-1 : ℝ)) * f) x ≤ Q := by exact (s5 x hK1)
      -- 8.3.9. transitivity, from 8.3.5, 8.3.6, 8.3.7, 8.3.8, 6
      exact le_trans (Eq.trans_le (Eq.trans (Eq.trans s8_3_5 s8_3_6) s8_3_7.symm) s8_3_8) s6b
  -- 9. exhibit, from 7, 8
  exact ⟨max P Q, s8⟩

end Parley.Proofs.Wiedijk.Liouville.ContinuousBoundedBothWays
