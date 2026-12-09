module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/hammack/quadratic-limit.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.QuadraticLimit.QuadraticLimit

theorem quadratic_limit (f : ℝ → ℝ) (hH2 : ∀ x : ℝ, f x = 4 * x ^ 2 + 1) :
    Filter.Tendsto f (nhdsWithin 1 ((Set.univ : Set ℝ) \ {1})) (nhds 5) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ 1 ∧ abs (x - 1) < δ → abs (f x - 5) < ε)) := by
    intro ε
    intro hA1
    set m : ℝ := min 1 (ε / 12) with hD1
    -- 1. inequalities
    have s1 : 0 < ε / 12 := by linarith only [hA1]
    -- 2. mun:lt-min z := 0, x := 1, y := ε/12
    have r38_1 : 0 < ε / 12 := by exact s1
    have s2 : 0 < min 1 (ε / 12) := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := (1 : ℝ)) (y := ε / 12))).mpr ⟨by norm_num, r38_1⟩
    -- 3. inequalities, from D1, 2
    have s3 : m > 0 := by linarith only [s2, hD1]
    -- 4. proof
    have s4 : ∀ x : ℝ, x ≠ 1 ∧ abs (x - 1) < m → abs (f x - 5) < ε := by
      intro x
      intro hA2
      -- 4.1. mun:lt-min z := |x − 1|, x := 1, y := ε/12, from A2, D1
      have s4_1 : abs (x - 1) < 1 ∧ abs (x - 1) < ε / 12 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - 1)) (x := (1 : ℝ)) (y := ε / 12))).mp hA2.2).1, by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - 1)) (x := (1 : ℝ)) (y := ε / 12))).mp hA2.2).2⟩
      -- 4.2. mun:abs-difference-lt c := 1, δ := 1, from 4.1
      have s4_2 : 1 - 1 < x ∧ x < 1 + 1 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := (1 : ℝ)) (δ := (1 : ℝ)))).mp s4_1.1).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := (1 : ℝ)) (δ := (1 : ℝ)))).mp s4_1.1).2⟩
      -- 4.3. inequalities
      have s4_3 : 4 * x > 0 := by linarith only [s4_2.1]
      -- 4.4. inequalities, from 4.3
      have s4_4 : 4 * x + 4 > 0 := by linarith only [s4_3]
      -- 4.5. def:abs x := 4·x + 4
      have r65_1 : 4 * x + 4 ≥ 0 := by linarith only [s4_4]
      have s4_5 : abs (4 * x + 4) = 4 * x + 4 := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := 4 * x + 4)) r65_1
      -- 4.6. inequalities
      have s4_6 : 4 * x + 4 < 12 := by linarith only [s4_2.2]
      -- 4.7. transitivity, from 4.4, 4.5
      have s4_7 : 0 < abs (4 * x + 4) := by exact LT.lt.trans_eq s4_4 s4_5.symm
      -- 4.8. transitivity, from 4.5, 4.6
      have s4_8 : abs (4 * x + 4) < 12 := by exact Eq.trans_lt s4_5 s4_6
      -- 4.9. join 4.7, 4.8
      have s4_9 : 0 < abs (4 * x + 4) ∧ abs (4 * x + 4) < 12 := ⟨s4_7, s4_8⟩
      -- 4.10. inequalities
      have s4_10 : abs (4 * x + 4) ≤ 12 := by linarith only [s4_8]
      -- 4.11. instantiate x := x in H2
      have s4_11 : f x = 4 * x ^ 2 + 1 := by exact (hH2 x)
      -- 4.12. mun:abs-product x := 4·x + 4, y := x − 1
      have s4_12 : abs ((4 * x + 4) * (x - 1)) = abs (4 * x + 4) * abs (x - 1) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := 4 * x + 4) (y := x - 1))
      -- 4.13. substitute
      have s4_13 : abs (f x - 5) = abs (4 * x + 4) * abs (x - 1) := by
        have c1 : (4 * x + 4) * (x - 1) = f x - 5 := by linear_combination (-1) * s4_11
        have row1 : abs (f x - 5) = abs (4 * x + 4) * abs (x - 1) := Eq.subst (motive := (fun t : ℝ => abs t = abs (4 * x + 4) * abs (x - 1))) c1 s4_12
        exact row1
      -- 4.14. calculation
      have r100_1 : ε / 12 > 0 := by exact s1
      calc abs (f x - 5) = abs (4 * x + 4) * abs (x - 1) := s4_13
        _ < abs (4 * x + 4) * (ε / 12) := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := abs (x - 1)) (y := ε / 12) (c := abs (4 * x + 4)) s4_9.1)).mp s4_1.2
        _ = ε / 12 * abs (4 * x + 4) := by ring1
        _ ≤ ε / 12 * 12 := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := abs (4 * x + 4)) (y := (12 : ℝ)) (c := ε / 12) s4_10 r100_1)
        _ = ε := by ring1
    -- 5. exhibit, from 3, 4
    exact ⟨m, ⟨s3, s4⟩⟩
  -- the suffices line. def:limit-at D := ℝ, c := 1, L := 5, from G
  have r20_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  exact ((Parley.Items.Stdlib.Calculus.def_limit_at (f := f) (D := (Set.univ : Set ℝ)) r20_1 (c := (1 : ℝ)) (L := (5 : ℝ)))).mpr (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using hG)

end Parley.Proofs.Hammack.QuadraticLimit.QuadraticLimit
