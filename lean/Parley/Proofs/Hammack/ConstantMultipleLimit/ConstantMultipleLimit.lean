module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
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
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sequences

/-! Written from proofs/hammack/constant-multiple-limit.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.ConstantMultipleLimit.ConstantMultipleLimit

theorem constant_multiple_limit (a : ℤ → ℝ) (c : ℝ) (L : ℝ) (hH4 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs (c * a b - c * L) < ε))) := by
  -- 1. mun:abs-nonneg x := c
  have s1 : abs c ≥ 0 := by
    have hI : abs c ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (c : ℂ))))
    exact hI
  -- 2. inequalities, from 1
  have s2 : abs c + 1 > 0 := by linarith only [s1]
  -- 3. inequalities
  have s3 : abs c + 1 ≠ 0 := ne_of_gt (by linarith only [s2])
  -- 4. proof
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (c * a n - c * L) < ε)) := by
    intro ε
    intro hA1
    -- 4.1. mun:quotient-positive x := ε, y := |c| + 1, from A1, 2
    have s4_1 : ε / (abs c + 1) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := abs c + 1) hA1 s2)
    -- 4.2. def:sequence-limit, from H4
    have s4_2 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε)) := hH4
    -- 4.3. instantiate ε := ε/(|c| + 1) in line 4.2, from 4.1
    have r42_1 : abs c + 1 > 0 := by exact s2
    have s4_3 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε / (abs c + 1)) := by exact (s4_2 (ε / (abs c + 1)) s4_1)
    -- 4.4. obtain N from line 4.3
    obtain ⟨N, s4_4a, s4_4b⟩ := s4_3
    -- 4.5. proof
    have s4_5 : ∀ n : ℤ, 0 < n → n ≥ N → abs (c * a n - c * L) < ε := by
      intro n hK2
      intro hA2
      -- 4.5.1. membership, from H1
      -- 4.5.2. mun:abs-real x := a(n) − L, from 4.5.1
      -- 4.5.3. instantiate n := n in line 4.4, from A2
      have r60_1 : abs c + 1 > 0 := by exact s2
      have s4_5_3 : abs (a n - L) < ε / (abs c + 1) := by exact (s4_4b n hK2 hA2)
      -- 4.5.4. mun:abs-nonneg x := a(n) − L, from 4.5.1
      have s4_5_4 : abs (a n - L) ≥ 0 := by
        have hI : abs (a n - L) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (a n : ℂ) - (L : ℂ))))
        exact hI
      -- 4.5.5. mun:less-scaled x := |a(n) − L|, y := ε/(|c| + 1), c := |c| + 1, from 2, 4.5.2, 4.5.3
      have s4_5_5 : (abs c + 1) * abs (a n - L) < (abs c + 1) * (ε / (abs c + 1)) := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := abs (a n - L)) (y := ε / (abs c + 1)) (c := abs c + 1) s2)).mp s4_5_3
      -- 4.5.6. algebra
      have r70_1 : abs c + 1 ≠ 0 := by exact s3
      have s4_5_6 : (abs c + 1) * (ε / (abs c + 1)) = ε := by have hz1 : abs c + 1 ≠ 0 := r70_1; field
      -- 4.5.7. algebra, from 4.5.2
      have s4_5_7 : (abs c + 1) * abs (a n - L) = abs c * abs (a n - L) + abs (a n - L) := by ring1
      -- 4.5.8. mun:abs-product x := c, y := a(n) − L, from 4.5.1
      have s4_5_8 : abs (c * (a n - L)) = abs c * abs (a n - L) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := c) (y := a n - L))
      -- 4.5.9. substitute
      have s4_5_9 : abs (c * a n - c * L) = abs c * abs (a n - L) := by
        have c1 : c * (a n - L) = c * a n - c * L := by ring1
        have row1 : abs (c * a n - c * L) = abs c * abs (a n - L) := Eq.subst (motive := (fun t : ℝ => abs t = abs c * abs (a n - L))) c1 s4_5_8
        exact row1
      -- 4.5.10. inequalities
      have s4_5_10 : abs c * abs (a n - L) ≤ abs c * abs (a n - L) + abs (a n - L) := by linarith only [s4_5_4]
      -- 4.5.11. transitivity, from 4.5.9, 4.5.10, 4.5.7, 4.5.5, 4.5.6
      have r93_2 : abs c + 1 ≠ 0 := by exact s3
      exact LT.lt.trans_eq (lt_of_le_of_lt (LE.le.trans_eq (Eq.trans_le s4_5_9 s4_5_10) s4_5_7.symm) s4_5_5) s4_5_6
    -- 4.6. exhibit, from 4.5
    exact ⟨N, s4_4a, s4_5⟩
  -- 5. def:sequence-limit x := (n ∈ ℕ ↦ c·a(n)), L := c·L, from 4
  exact s4

end Parley.Proofs.Hammack.ConstantMultipleLimit.ConstantMultipleLimit
