module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.IntervalEndOrInside

theorem interval_end_or_inside (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (a : ℝ) (b : ℝ) (hH4 : a ≤ b) (hH5 : (Set.Icc a b : Set ℝ) ⊆ D) (f : ℝ → ℝ) (hH6 : Set.MapsTo f D (Set.univ : Set ℝ)) (hH7 : f a = f b) (c : ℝ) (hH8 : c ∈ (Set.Icc a b : Set ℝ)) :
    (c ∈ (Set.Ioo a b : Set ℝ) ∨ f c = f a) := by
  -- 1. def:interval x := c, from H8
  have s1 : (True ∧ a ≤ c) ∧ c ≤ b := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := c) (a := a) (b := b))).mp hH8).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := c) (a := a) (b := b))).mp hH8).2⟩
  -- 2. mun:le-cases x := a, y := c, from 1
  have s2 : a < c ∨ a = c := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := a) (y := c))).mp s1.1.2
  -- 3. mun:le-cases x := c, y := b, from 1
  have s3 : c < b ∨ c = b := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := c) (y := b))).mp s1.2
  -- 4. cases, from 2, 3
  rcases s2, s3 with ⟨_ | _, _ | _⟩
  · skip
    rename_i hC1 hC2
    -- 4.1. def:open-interval x := c, from C1, C2
    have s4_1 : c ∈ (Set.Ioo a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := c) (a := a) (b := b))).mpr ⟨⟨by trivial, hC1⟩, hC2⟩
    -- 4.2. mun:or-left, from 4.1
    exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := c ∈ (Set.Ioo a b : Set ℝ)) (Q := f c = f a) s4_1)
  · skip
    rename_i hC3 hC4
    -- 4.3. calculation
    have s4_3 : f c = f a := by
      calc f c = f b := congrArg (fun t : ℝ => f t) hC4
        _ = f a := hH7.symm
    -- 4.4. mun:or-right, from 4.3
    exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := c ∈ (Set.Ioo a b : Set ℝ)) (Q := f c = f a) s4_3)
  · skip
    rename_i hC5 hC6
    -- 4.5. substitute C5
    have s4_5 : f c = f a := congrArg (fun t : ℝ => f t) hC5.symm
    -- 4.6. mun:or-right, from 4.5
    exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := c ∈ (Set.Ioo a b : Set ℝ)) (Q := f c = f a) s4_5)
  · skip
    rename_i hC7 hC8
    -- 4.7. substitute C7
    have s4_7 : f c = f a := congrArg (fun t : ℝ => f t) hC7.symm
    -- 4.8. mun:or-right, from 4.7
    exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := c ∈ (Set.Ioo a b : Set ℝ)) (Q := f c = f a) s4_7)

end Parley.Stdlib.Derivatives.IntervalEndOrInside
