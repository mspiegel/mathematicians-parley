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

namespace Parley.Stdlib.Derivatives.IntervalInBoth

theorem interval_in_both (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (a : ℝ) (p : ℝ) (q : ℝ) (hH6 : (Set.Ioo (a - p) (a + p) : Set ℝ) ⊆ D) (hH7 : (Set.Ioo (a - q) (a + q) : Set ℝ) ⊆ E) :
    (Set.Ioo (a - min p q) (a + min p q) : Set ℝ) ⊆ D ∩ E := by
  -- the theorem. proof
  have hG : ∀ x ∈ (Set.Ioo (a - min p q) (a + min p q) : Set ℝ), x ∈ D ∩ E := by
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
    -- 5. mun:interval-member δ := q, from 3
    have s5 : x ∈ (Set.Ioo (a - q) (a + q) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := x) (a := a) (δ := q) s3b)
    -- 6. mun:in-subset, from H6, 4
    have s6 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (a - p) (a + p) : Set ℝ)) (Y := D) (u := x) hH6 s4)
    -- 7. mun:in-subset, from H7, 5
    have s7 : x ∈ E := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (a - q) (a + q) : Set ℝ)) (Y := E) (u := x) hH7 s5)
    -- 8. def:intersection, from 6, 7
    exact ((Parley.Items.Stdlib.Sets.def_intersection (Y := D) (Z := E) (u := x))).mpr ⟨s6, s7⟩
  -- the suffices line. def:subset, from G
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Ioo (a - min p q) (a + min p q) : Set ℝ)) (Y := D ∩ E))).mpr hG

end Parley.Stdlib.Derivatives.IntervalInBoth
