module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Trigonometry
public import Parley.Stdlib.Derivatives.DerivativeCombination
public import Parley.Stdlib.Derivatives.DerivativeIdentity
public import Parley.Stdlib.Derivatives.DerivativeProductByRule
public import Parley.Stdlib.Trigonometry.DerivativeCos
public import Parley.Stdlib.Trigonometry.DerivativeSin

/-! Written from proofs/wiedijk/circle-area.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.CircleArea.AngleLessProduct

lemma angle_less_product (w : ℝ → ℝ) (hH2 : ∀ θ : ℝ, w θ = θ - Real.sin θ * Real.cos θ) (c : ℝ) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((w x - w c) / (x - c) - 2 * Real.sin c ^ 2) < ε))) := by
  set! s : ℝ → ℝ := fun θ : ℝ => Real.sin θ with hD1
  set! k : ℝ → ℝ := fun θ : ℝ => Real.cos θ with hD2
  set! u : ℝ → ℝ := fun θ : ℝ => Real.sin θ * Real.cos θ with hD3
  set! n : ℝ → ℝ := fun θ : ℝ => θ with hD4
  -- 1. D1
  have s1 : ∀ θ : ℝ, s θ = Real.sin θ := by simp (disch := omega) only [hD1, implies_true]
  -- 2. D2
  have s2 : ∀ θ : ℝ, k θ = Real.cos θ := by simp (disch := omega) only [hD2, implies_true]
  -- 3. D4
  have s3 : ∀ θ : ℝ, n θ = θ := by simp (disch := omega) only [hD4, implies_true]
  -- 4. proof
  have s4 : ∀ θ : ℝ, u θ = s θ * k θ := by
    intro θ
    -- 4.1. calculation
    calc u θ = Real.sin θ * Real.cos θ := by simp (disch := omega) only [hD3]
      _ = s θ * Real.cos θ := by simp (disch := omega) only [hD1]
      _ = s θ * k θ := by simp (disch := omega) only [hD2]
  -- 5. proof
  have s5 : ∀ θ : ℝ, w θ = 1 * n θ - 1 * u θ := by
    intro θ
    -- 5.1. calculation
    calc w θ = θ - Real.sin θ * Real.cos θ := by exact (hH2 θ)
      _ = 1 * θ - 1 * (Real.sin θ * Real.cos θ) := by
          refine (show θ - Real.sin θ * Real.cos θ = 1 * θ - 1 * (Real.sin θ * Real.cos θ) ↔ θ - Real.sin θ * Real.cos θ = θ - Real.sin θ * Real.cos θ by simp only [one_mul]).mpr ?_
          ring1
      _ = 1 * n θ - 1 * (Real.sin θ * Real.cos θ) := by simp (disch := omega) only [hD4]
      _ = 1 * n θ - 1 * u θ := by simp (disch := omega) only [hD3]
  -- 6. mun:subset-self
  have s6 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 7. mun:open-interval-real a := c − 1, b := c + 1
  have s7 : (Set.Ioo (c - 1) (c + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := c - 1) (b := c + 1))
  -- 8. thm:derivative-sin f := s, from 1
  have s8 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((s x - s c) / (x - c) - Real.cos c) < ε)) := by exact (Parley.Stdlib.Trigonometry.DerivativeSin.derivative_sin (f := s) s1 (c := c))
  -- 9. thm:derivative-cos f := k, from 2
  have s9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((k x - k c) / (x - c) - -Real.sin c) < ε)) := by exact (Parley.Stdlib.Trigonometry.DerivativeCos.derivative_cos (f := k) s2 (c := c))
  -- 10. thm:derivative-product-by-rule D := ℝ, f := s, g := k, h := u, L := cos(c), M := −sin(c), from 4, 6, 8, 9
  have s10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((u x - u c) / (x - c) - (Real.cos c * k c + s c * -Real.sin c)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeProductByRule.derivative_product_by_rule (D := (Set.univ : Set ℝ)) s6 (f := s) (Set.mapsTo_univ _ _) (g := k) (Set.mapsTo_univ _ _) (h := u) (Set.mapsTo_univ _ _) (c := c) (L := Real.cos c) (M := -Real.sin c) (by simpa only [Set.mem_univ, forall_const] using s4) s8 s9)
  -- 11. mun:sin-cos-squares
  have s11 : Real.sin c ^ 2 + Real.cos c ^ 2 = 1 := by
    have hI : Real.sin c ^ 2 + Real.cos c ^ 2 = 1 := by exact_mod_cast ((Parley.Items.Stdlib.Trigonometry.mun_sin_cos_squares (a := (c : ℂ))))
    exact hI
  -- 12. calculation
  have s12 : Real.cos c * k c + s c * -Real.sin c = 1 - 2 * Real.sin c ^ 2 := by
    calc Real.cos c * k c + s c * -Real.sin c = Real.cos c * Real.cos c + s c * -Real.sin c := by simp (disch := omega) only [hD2]
      _ = Real.cos c * Real.cos c + Real.sin c * -Real.sin c := by simp (disch := omega) only [hD1]
      _ = 1 - 2 * Real.sin c ^ 2 := by linear_combination s11
  -- 13. substitute cos(c)·k(c) + s(c)·(−sin(c)) = 1 − 2·sin(c)² (line 12) into line 10
  have s13 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((u x - u c) / (x - c) - (1 - 2 * Real.sin c ^ 2)) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((u x - u c) / (x - c) - t) < ε)))) s12 s10
  -- 14. thm:derivative-identity D := ℝ, h := n, r := 1, from 3, 6, 7
  have s14 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((n x - n c) / (x - c) - 1) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeIdentity.derivative_identity (D := (Set.univ : Set ℝ)) s6 (h := n) (Set.mapsTo_univ _ _) (c := c) (r := (1 : ℝ)) (by norm_num) s7 (by simpa only [Set.mem_univ, forall_const] using s3))
  -- 15. mun:derivative-combination D := ℝ, f := n, g := u, h := w, p := 1, q := 1, L := 1, M := 1 − 2·sin(c)², from 5, 6, 13, 14
  have s15 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((w x - w c) / (x - c) - (1 * 1 - 1 * (1 - 2 * Real.sin c ^ 2))) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeCombination.derivative_combination (D := (Set.univ : Set ℝ)) s6 (f := n) (Set.mapsTo_univ _ _) (g := u) (Set.mapsTo_univ _ _) (h := w) (Set.mapsTo_univ _ _) (c := c) (Set.mem_univ _) (p := (1 : ℝ)) (q := (1 : ℝ)) (L := (1 : ℝ)) (M := 1 - 2 * Real.sin c ^ 2) (by simpa only [Set.mem_univ, forall_const] using s5) s14 s13)
  -- 16. algebra
  have s16 : 1 * 1 - 1 * (1 - 2 * Real.sin c ^ 2) = 2 * Real.sin c ^ 2 := by
    refine (show 1 * 1 - 1 * (1 - 2 * Real.sin c ^ 2) = 2 * Real.sin c ^ 2 ↔ 1 - (1 - 2 * Real.sin c ^ 2) = 2 * Real.sin c ^ 2 by simp only [one_mul]).mpr ?_
    ring1
  -- 17. substitute 1·1 − 1·(1 − 2·sin(c)²) = 2·sin(c)² (line 16) into line 15
  exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((w x - w c) / (x - c) - t) < ε)))) s16 s15

end Parley.Proofs.Wiedijk.CircleArea.AngleLessProduct
