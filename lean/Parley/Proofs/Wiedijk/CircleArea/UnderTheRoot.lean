module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/wiedijk/circle-area.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.CircleArea.UnderTheRoot

lemma under_the_root (r : ℝ) (t : ℝ) (hH2 : t ∈ (Set.Icc (-r) r : Set ℝ)) :
    r ^ 2 - t ^ 2 ∈ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ) := by
  -- 1. def:interval a := −r, b := r, x := t, from H2
  have s1 : -r ≤ t ∧ t ≤ r := ⟨by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := t) (a := -r) (b := r))).mp hH2).1.2, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := t) (a := -r) (b := r))).mp hH2).2⟩
  -- 2. inequalities
  have s2 : r + t ≥ 0 := by linarith only [s1.1]
  -- 3. inequalities
  have s3 : r - t ≥ 0 := by linarith only [s1.2]
  -- 4. mun:product-nonneg x := r + t, y := r − t, from 2, 3
  have s4 : (r + t) * (r - t) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := r + t) (y := r - t) s2 s3)
  -- 5. algebra
  have s5 : (r + t) * (r - t) = r ^ 2 - t ^ 2 := by ring1
  -- 6. substitute (r + t)·(r − t) = r² − t² (line 5) into line 4
  have s6 : r ^ 2 - t ^ 2 ≥ 0 := Eq.subst (motive := (fun u : ℝ => u ≥ 0)) s5 s4
  -- 7. mun:square-nonneg x := t
  have s7 : t ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := t))
  -- 8. inequalities
  have s8 : r ^ 2 - t ^ 2 ≤ r ^ 2 := by linarith only [s7]
  -- 9. def:interval a := 0, b := r², x := r² − t², from 6, 8
  exact ((Parley.Items.Stdlib.Calculus.def_interval (x := r ^ 2 - t ^ 2) (a := (0 : ℝ)) (b := r ^ 2))).mpr ⟨⟨by trivial, s6⟩, s8⟩

end Parley.Proofs.Wiedijk.CircleArea.UnderTheRoot
