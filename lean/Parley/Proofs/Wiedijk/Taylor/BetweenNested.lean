module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Calculus

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.BetweenNested

theorem between_nested (c : ℝ) (z : ℝ) (w : ℝ) (ξ : ℝ) (hH5 : c < w ∧ w < z ∨ z < w ∧ w < c) (hH6 : c < ξ ∧ ξ < w ∨ w < ξ ∧ ξ < c) :
    (c < ξ ∧ ξ < z ∨ z < ξ ∧ ξ < c) := by
  -- 1. def:between-numbers, from H5
  have s1 : c < w ∧ w < z ∨ z < w ∧ w < c := hH5
  -- 2. def:between-numbers, from H6
  have s2 : c < ξ ∧ ξ < w ∨ w < ξ ∧ ξ < c := hH6
  -- 3. cases, from 1, 2
  rcases s1, s2 with ⟨_ | _, _ | _⟩
  · skip
    rename_i hC1 hC2
    -- 3.1. restate C2
    have s3_1 : c < ξ := by exact hC2.1
    -- 3.2. transitivity, from C1, C2
    have s3_2 : ξ < z := by exact lt_trans hC2.2 hC1.2
    -- 3.3. join 3.1, 3.2
    have s3_3 : c < ξ ∧ ξ < z := ⟨s3_1, s3_2⟩
    -- 3.4. def:between-numbers, from 3.3
    exact Or.inl s3_3
  · skip
    rename_i hC3 hC4
    -- 3.5. restate C4
    have s3_5 : w < ξ := by exact hC4.1
    -- 3.6. restate C4
    have s3_6 : ξ < c := by exact hC4.2
    -- 3.7. transitivity, from 3.5, 3.6
    have s3_7 : w < c := by exact lt_trans s3_5 s3_6
    -- 3.8. inequalities
    have s3_8 : w ≤ c := by linarith only [s3_7]
    -- 3.9. restate C3
    have s3_9 : c < w := by exact hC3.1
    -- 3.10. inequalities, from 3.8
    have s3_10 : ¬ c < w := by linarith only [s3_8]
    exact absurd s3_9 s3_10
  · skip
    rename_i hC5 hC6
    -- 3.11. restate C6
    have s3_11 : c < ξ := by exact hC6.1
    -- 3.12. restate C6
    have s3_12 : ξ < w := by exact hC6.2
    -- 3.13. transitivity, from 3.11, 3.12
    have s3_13 : c < w := by exact lt_trans s3_11 s3_12
    -- 3.14. inequalities
    have s3_14 : c ≤ w := by linarith only [s3_13]
    -- 3.15. restate C5
    have s3_15 : w < c := by exact hC5.2
    -- 3.16. inequalities, from 3.14
    have s3_16 : ¬ w < c := by linarith only [s3_14]
    exact absurd s3_15 s3_16
  · skip
    rename_i hC7 hC8
    -- 3.17. restate C8
    have s3_17 : ξ < c := by exact hC8.2
    -- 3.18. transitivity, from C7, C8
    have s3_18 : z < ξ := by exact lt_trans hC7.1 hC8.1
    -- 3.19. join 3.17, 3.18
    have s3_19 : z < ξ ∧ ξ < c := ⟨s3_18, s3_17⟩
    -- 3.20. def:between-numbers, from 3.19
    exact Or.inr s3_19

end Parley.Proofs.Wiedijk.Taylor.BetweenNested
