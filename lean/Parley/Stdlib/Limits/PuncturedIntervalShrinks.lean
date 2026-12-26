module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.PuncturedIntervalDistance
public import Parley.Stdlib.Limits.PuncturedIntervalMember

/-! Written from corpus/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Limits.PuncturedIntervalShrinks

theorem punctured_interval_shrinks (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (a : ℝ) (p : ℝ) (q : ℝ) (hH5 : (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) :
    (Set.Ioo (a - min p q) (a + min p q) : Set ℝ) \ ({a} : Set ℝ) ⊆ D := by
  -- the theorem. proof
  have hG : ∀ x ∈ (Set.Ioo (a - min p q) (a + min p q) : Set ℝ) \ ({a} : Set ℝ), x ∈ D := by
    intro x hK1
    -- 1. mun:punctured-interval-distance δ := min(p, q), from K1
    have s1 : 0 < abs (x - a) ∧ abs (x - a) < min p q := ⟨by exact ((Parley.Stdlib.Limits.PuncturedIntervalDistance.punctured_interval_distance (a := a) (δ := min p q) (x := x) hK1)).1, by exact ((Parley.Stdlib.Limits.PuncturedIntervalDistance.punctured_interval_distance (a := a) (δ := min p q) (x := x) hK1)).2⟩
    -- 2. mun:lt-min z := |x − a|, x := p, y := q, from 1
    have s2a : abs (x - a) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := p) (y := q))).mp s1.2).1
    have s2b : abs (x - a) < q := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := p) (y := q))).mp s1.2).2
    -- 3. mun:punctured-interval-member δ := p, from 1, 2
    have s3 : x ∈ (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalMember.punctured_interval_member (x := x) (a := a) (δ := p) ⟨s1.1, s2a⟩)
    -- 4. mun:in-subset, from H5, 3
    exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ)) (Y := D) (u := x) hH5 s3)
  -- the suffices line. def:subset, from G
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Ioo (a - min p q) (a + min p q) : Set ℝ) \ ({a} : Set ℝ)) (Y := D))).mpr hG

end Parley.Stdlib.Limits.PuncturedIntervalShrinks
