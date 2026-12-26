module

public import Reasoning
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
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
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Wiedijk.Liouville.MeanValueBound

/-! Written from proofs/wiedijk/liouville.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Liouville.NearARoot

lemma near_a_root (f : ℝ → ℝ) (hH2 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (f x - f c) < ε)))) (hH3 : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) (α : ℝ) (hH5 : f α = 0) (K : ℝ) (hH7 : K > 0) (hH8 : ∀ t ∈ (Set.Icc (α - 1) (α + 1) : Set ℝ), abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t) ≤ K) (x : ℝ) (hH10 : abs (α - x) ≤ 1) :
    abs (f x) ≤ K * abs (α - x) := by
  -- 1. mun:abs-difference-le x := α, c := x, δ := 1, from H10
  have s1 : x - 1 ≤ α ∧ α ≤ x + 1 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_le (x := α) (c := x) (δ := (1 : ℝ)))).mp hH10).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_le (x := α) (c := x) (δ := (1 : ℝ)))).mp hH10).2⟩
  -- 2. inequalities, from 1
  have s2 : α - 1 ≤ x := by linarith only [s1.2]
  -- 3. inequalities, from 1
  have s3 : x ≤ α + 1 := by linarith only [s1.1]
  -- 4. proof
  have s4 : ∀ t ∈ (Set.Icc x α : Set ℝ), abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t) ≤ K := by
    intro t hK1
    -- 4.1. def:interval a := x, b := α, x := t, from K1
    have s4_1 : (True ∧ x ≤ t) ∧ t ≤ α := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := t) (a := x) (b := α))).mp hK1).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := t) (a := x) (b := α))).mp hK1).2⟩
    -- 4.2. transitivity, from 2, 4.1
    have s4_2 : α - 1 ≤ t := by exact le_trans s2 s4_1.1.2
    -- 4.3. inequalities, from 4.1
    have s4_3 : t ≤ α + 1 := by linarith only [s4_1.2]
    -- 4.4. def:interval a := α − 1, b := α + 1, x := t
    have r376_1 : α - 1 ≤ t := by exact s4_2
    have r376_2 : t ≤ α + 1 := by exact s4_3
    have s4_4 : t ∈ (Set.Icc (α - 1) (α + 1) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := t) (a := α - 1) (b := α + 1))).mpr ⟨⟨by trivial, r376_1⟩, r376_2⟩
    -- 4.5. instantiate t := t in H8, from 4.4
    exact (hH8 t s4_4)
  -- 5. proof
  have s5 : ∀ t ∈ (Set.Icc α x : Set ℝ), abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t) ≤ K := by
    intro t hK2
    -- 5.1. def:interval a := α, b := x, x := t, from K2
    have s5_1 : (True ∧ α ≤ t) ∧ t ≤ x := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := t) (a := α) (b := x))).mp hK2).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := t) (a := α) (b := x))).mp hK2).2⟩
    -- 5.2. inequalities, from 5.1
    have s5_2 : α - 1 ≤ t := by linarith only [s5_1.1.2]
    -- 5.3. transitivity, from 5.1, 3
    have s5_3 : t ≤ α + 1 := by exact le_trans s5_1.2 s3
    -- 5.4. def:interval a := α − 1, b := α + 1, x := t
    have r397_1 : α - 1 ≤ t := by exact s5_2
    have r397_2 : t ≤ α + 1 := by exact s5_3
    have s5_4 : t ∈ (Set.Icc (α - 1) (α + 1) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := t) (a := α - 1) (b := α + 1))).mpr ⟨⟨by trivial, r397_1⟩, r397_2⟩
    -- 5.5. instantiate t := t in H8, from 5.4
    exact (hH8 t s5_4)
  -- 6. axi:trichotomy x := x − α
  have s6 : (x - α < 0 ∨ x - α = 0) ∨ 0 < x - α := by exact (Parley.Items.Stdlib.Numbers.axi_trichotomy (x := x - α))
  -- 7. cases, from 6
  rcases s6 with (hC1 | hC2) | hC3
  · skip
    -- 7.1. inequalities
    have s7_1 : x < α := by linarith only [hC1]
    -- 7.2. lem:mean-value-bound a := x, b := α, M := K, from H2, H3, 4, 7.1
    have s7_2 : abs (f α - f x) ≤ K * (α - x) := by exact (Parley.Proofs.Wiedijk.Liouville.MeanValueBound.mean_value_bound (f := f) hH2 hH3 (a := x) (b := α) s7_1 (M := K) s4)
    -- 7.3. algebra, from H5
    have s7_3 : f α - f x = -f x := by linear_combination hH5
    -- 7.4. substitute f(α) − f(x) = −f(x) (line 7.3)
    have s7_4 : abs (f α - f x) = abs (-f x) := congrArg (fun t : ℝ => abs t) s7_3
    -- 7.5. mun:abs-negative x := f(x)
    have s7_5 : abs (-f x) = abs (f x) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_negative (x := f x))
    -- 7.6. inequalities
    have s7_6 : α - x ≥ 0 := by linarith only [s7_1]
    -- 7.7. def:abs x := α − x, from 7.6
    have s7_7 : abs (α - x) = α - x := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := α - x)) s7_6
    -- 7.8. substitute |α − x| = α − x (line 7.7)
    have s7_8 : K * (α - x) = K * abs (α - x) := congrArg (fun t : ℝ => K * t) s7_7.symm
    -- 7.9. transitivity, from 7.5, 7.4, 7.2, 7.8
    exact LE.le.trans_eq (Eq.trans_le (Eq.trans s7_5.symm s7_4.symm) s7_2) s7_8
  · skip
    -- 7.10. algebra, from C2
    have s7_10 : x = α := by linear_combination hC2
    -- 7.11. substitute x = α (line 7.10) into H5
    have s7_11 : f x = 0 := Eq.subst (motive := (fun t : ℝ => f t = 0)) s7_10.symm hH5
    -- 7.12. substitute f(x) = 0 (line 7.11)
    have s7_12 : abs (f x) = abs 0 := congrArg (fun t : ℝ => abs t) s7_11
    -- 7.13. mun:abs-zero
    have s7_13 : (abs 0 : ℤ) = 0 := by exact Parley.Items.Stdlib.Numbers.mun_abs_zero
    -- 7.14. mun:abs-nonneg x := α − x
    have s7_14 : abs (α - x) ≥ 0 := by
      have hI : abs (α - x) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (α : ℂ) - (x : ℂ))))
      exact hI
    -- 7.15. mun:product-nonneg x := K, y := |α − x|, from 7.14
    have r468_1 : K ≥ 0 := by linarith only [hH7]
    have s7_15 : K * abs (α - x) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := K) (y := abs (α - x)) r468_1 s7_14)
    -- 7.16. transitivity, from 7.12, 7.13, 7.15
    exact Eq.trans_le (Eq.trans s7_12 (show (abs 0 : ℝ) = 0 by exact_mod_cast s7_13)) s7_15
  · skip
    -- 7.17. inequalities
    have s7_17 : α < x := by linarith only [hC3]
    -- 7.18. lem:mean-value-bound a := α, b := x, M := K, from H2, H3, 5, 7.17
    have s7_18 : abs (f x - f α) ≤ K * (x - α) := by exact (Parley.Proofs.Wiedijk.Liouville.MeanValueBound.mean_value_bound (f := f) hH2 hH3 (a := α) (b := x) s7_17 (M := K) s5)
    -- 7.19. algebra, from H5
    have s7_19 : f x - f α = f x := by linear_combination (-1) * hH5
    -- 7.20. substitute f(x) − f(α) = f(x) (line 7.19)
    have s7_20 : abs (f x - f α) = abs (f x) := congrArg (fun t : ℝ => abs t) s7_19
    -- 7.21. inequalities
    have s7_21 : α - x < 0 := by linarith only [s7_17]
    -- 7.22. def:abs x := α − x, from 7.21
    have s7_22 : abs (α - x) = -(α - x) := by exact (Parley.Items.Stdlib.Numbers.def_abs_2 (x := α - x)) s7_21
    -- 7.23. algebra
    have s7_23 : x - α = -(α - x) := by ring1
    -- 7.24. substitute x − α = −(α − x) (line 7.23)
    have s7_24 : K * (x - α) = K * -(α - x) := congrArg (fun t : ℝ => K * t) s7_23
    -- 7.25. substitute |α − x| = −(α − x) (line 7.22)
    have s7_25 : K * -(α - x) = K * abs (α - x) := congrArg (fun t : ℝ => K * t) s7_22.symm
    -- 7.26. transitivity, from 7.20, 7.18, 7.24, 7.25
    exact LE.le.trans_eq (LE.le.trans_eq (Eq.trans_le s7_20.symm s7_18) s7_24) s7_25

end Parley.Proofs.Wiedijk.Liouville.NearARoot
