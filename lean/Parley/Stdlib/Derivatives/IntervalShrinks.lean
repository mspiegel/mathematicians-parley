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
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.IntervalMember

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.IntervalShrinks

theorem interval_shrinks (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (a : ℝ) (p : ℝ) (q : ℝ) (hH5 : (Set.Ioo (a - p) (a + p) : Set ℝ) ⊆ D) :
    (Set.Ioo (a - min p q) (a + min p q) : Set ℝ) ⊆ D := by
  -- the theorem. proof
  have hG : ∀ x ∈ (Set.Ioo (a - min p q) (a + min p q) : Set ℝ), x ∈ D := by
    intro x hK1
    -- 1. def:open-interval a := a − min(p, q), b := a + min(p, q), from K1
    have s1 : a - min p q < x ∧ x < a + min p q := ⟨by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := a - min p q) (b := a + min p q))).mp hK1).1.2, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := a - min p q) (b := a + min p q))).mp hK1).2⟩
    -- 2. mun:abs-difference-lt c := a, δ := min(p, q), from 1
    have s2 : abs (x - a) < min p q := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := a) (δ := min p q))).mpr ⟨s1.1, s1.2⟩
    -- 3. mun:lt-min z := |x − a|, x := p, y := q, from 2
    have s3a : abs (x - a) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := p) (y := q))).mp s2).1
    have s3b : abs (x - a) < q := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := p) (y := q))).mp s2).2
    -- 4. mun:interval-member δ := p, from 3
    have s4 : x ∈ (Set.Ioo (a - p) (a + p) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := x) (a := a) (δ := p) s3a)
    -- 5. mun:in-subset, from H5, 4
    exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (a - p) (a + p) : Set ℝ)) (Y := D) (u := x) hH5 s4)
  -- the suffices line. def:subset, from G
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Ioo (a - min p q) (a + min p q) : Set ℝ)) (Y := D))).mpr hG

end Parley.Stdlib.Derivatives.IntervalShrinks
