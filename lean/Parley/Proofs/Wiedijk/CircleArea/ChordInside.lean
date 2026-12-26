module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Trigonometry
public import Parley.Stdlib.Derivatives.OpenWithinClosed

/-! Written from proofs/wiedijk/circle-area.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.CircleArea.ChordInside

lemma chord_inside (r : ℝ) (hH2 : r > 0) (θ : ℝ) (hH3 : θ ∈ (Set.Ioo (0 : ℝ) Real.pi : Set ℝ)) :
    -(r * Real.cos θ) ∈ (Set.Ioo (-r) r : Set ℝ) := by
  -- 1. def:open-interval a := 0, b := π, x := θ, from H3
  have s1 : 0 < θ ∧ θ < Real.pi := ⟨by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := θ) (a := (0 : ℝ)) (b := Real.pi))).mp hH3).1.2, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := θ) (a := (0 : ℝ)) (b := Real.pi))).mp hH3).2⟩
  -- 2. mun:open-within-closed a := 0, b := π
  have s2 : (Set.Ioo (0 : ℝ) Real.pi : Set ℝ) ⊆ (Set.Icc (0 : ℝ) Real.pi : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := (0 : ℝ)) (b := Real.pi))
  -- 3. mun:in-subset, from H3, 2
  have s3 : θ ∈ (Set.Icc (0 : ℝ) Real.pi : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (0 : ℝ) Real.pi : Set ℝ)) (Y := (Set.Icc (0 : ℝ) Real.pi : Set ℝ)) (u := θ) s2 hH3)
  -- 4. def:interval a := 0, b := π, x := 0
  have r451_1 : 0 ≤ Real.pi := by
    have hf1 : 3 < Real.pi := Real.pi_gt_three
    have hf2 : Real.pi < 4 := Real.pi_lt_four
    linarith only [hf1, hf2]
  have s4 : (0 : ℝ) ∈ (Set.Icc (0 : ℝ) Real.pi : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := (0 : ℝ)) (a := (0 : ℝ)) (b := Real.pi))).mpr ⟨⟨by trivial, by norm_num⟩, r451_1⟩
  -- 5. def:interval a := 0, b := π, x := π
  have r455_1 : 0 ≤ Real.pi := by
    have hf1 : 3 < Real.pi := Real.pi_gt_three
    have hf2 : Real.pi < 4 := Real.pi_lt_four
    linarith only [hf1, hf2]
  have r455_2 : Real.pi ≤ Real.pi := by linarith
  have s5 : Real.pi ∈ (Set.Icc (0 : ℝ) Real.pi : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := Real.pi) (a := (0 : ℝ)) (b := Real.pi))).mpr ⟨⟨by trivial, r455_1⟩, r455_2⟩
  -- 6. calculation
  have s6 : Real.cos θ < 1 := by
    calc Real.cos θ < Real.cos (0 : ℝ) := by exact ((Parley.Items.Stdlib.Trigonometry.mun_cos_decreasing (a := (0 : ℝ)) (b := θ) s4 s3)).mp s1.1
      _ = 1 := by exact Parley.Items.Stdlib.Trigonometry.mun_cos_zero
  -- 7. calculation
  have s7 : -1 < Real.cos θ := by
    calc (-1 : ℝ) = Real.cos Real.pi := by
          have hv1 : Real.cos Real.pi = -(1) := by rw [congrArg Real.cos (show Real.pi = 0 + Real.pi by ring1), Real.cos_add_pi, Real.cos_zero]
          linear_combination (-1) * hv1
      _ < Real.cos θ := by exact ((Parley.Items.Stdlib.Trigonometry.mun_cos_decreasing (a := θ) (b := Real.pi) s3 s5)).mp s1.2
  -- 8. mun:less-scaled x := cos(θ), y := 1, c := r, from H2, 6
  have s8 : r * Real.cos θ < r * 1 := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := Real.cos θ) (y := (1 : ℝ)) (c := r) hH2)).mp s6
  -- 9. mun:less-scaled x := −1, y := cos(θ), c := r, from H2, 7
  have s9 : r * -1 < r * Real.cos θ := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := (-1 : ℝ)) (y := Real.cos θ) (c := r) hH2)).mp s7
  -- 10. inequalities
  have s10 : -r < -(r * Real.cos θ) := by linarith only [(show r * Real.cos θ < r by simpa only [mul_one] using s8)]
  -- 11. inequalities
  have s11 : -(r * Real.cos θ) < r := by linarith only [s9]
  -- 12. def:open-interval a := −r, b := r, x := −r·cos(θ), from 10, 11
  exact ((Parley.Items.Stdlib.Calculus.def_open_interval (x := -(r * Real.cos θ)) (a := -r) (b := r))).mpr ⟨⟨by trivial, s10⟩, s11⟩

end Parley.Proofs.Wiedijk.CircleArea.ChordInside
