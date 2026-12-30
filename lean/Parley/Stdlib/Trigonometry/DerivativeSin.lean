module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Trigonometry
public import Parley.Stdlib.Derivatives.DerivativeCombination
public import Parley.Stdlib.Derivatives.DerivativeShift
public import Parley.Stdlib.Trigonometry.DerivativeCosAtZero
public import Parley.Stdlib.Trigonometry.DerivativeSinAtZero

/-! Written from corpus/stdlib/trigonometry.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Trigonometry.DerivativeSin

theorem derivative_sin (f : ℝ → ℝ) (hH2 : ∀ x : ℝ, f x = Real.sin x) (c : ℝ) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - Real.cos c) < ε))) := by
  set! s : ℝ → ℝ := fun x : ℝ => Real.sin x with hD1
  set! k : ℝ → ℝ := fun x : ℝ => Real.cos x with hD2
  set! u : ℝ → ℝ := fun x : ℝ => Real.sin (x - c) with hD3
  set! v : ℝ → ℝ := fun x : ℝ => Real.cos (x - c) with hD4
  -- 1. D1
  have s1 : ∀ x : ℝ, s x = Real.sin x := by simp (disch := omega) only [hD1, implies_true]
  -- 2. D2
  have s2 : ∀ x : ℝ, k x = Real.cos x := by simp (disch := omega) only [hD2, implies_true]
  -- 3. thm:derivative-sin-at-zero f := s, from 1
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (0 - δ) (0 + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 0) ∧ abs (x - 0) < δ → abs ((s x - s 0) / (x - 0) - 1) < ε)) := by exact (Parley.Stdlib.Trigonometry.DerivativeSinAtZero.derivative_sin_at_zero (f := s) s1)
  -- 4. thm:derivative-cos-at-zero f := k, from 2
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (0 - δ) (0 + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 0) ∧ abs (x - 0) < δ → abs ((k x - k 0) / (x - 0) - 0) < ε)) := by exact (Parley.Stdlib.Trigonometry.DerivativeCosAtZero.derivative_cos_at_zero (f := k) s2)
  -- 5. algebra
  have s5 : c - c = 0 := by ring1
  -- 6. substitute c − c = 0 (line 5) into line 3
  have s6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - c - δ) (c - c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - (c - c)) ∧ abs (x - (c - c)) < δ → abs ((s x - s (c - c)) / (x - (c - c)) - 1) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((s x - s t) / (x - t) - 1) < ε)))) s5.symm s3
  -- 7. substitute c − c = 0 (line 5) into line 4
  have s7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - c - δ) (c - c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - (c - c)) ∧ abs (x - (c - c)) < δ → abs ((k x - k (c - c)) / (x - (c - c)) - 0) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((k x - k t) / (x - t) - 0) < ε)))) s5.symm s4
  -- 8. proof
  have s8 : ∀ x : ℝ, u x = s (x - c) := by
    intro x
    -- 8.1. calculation
    calc u x = Real.sin (x - c) := by simp (disch := omega) only [hD3]
      _ = s (x - c) := by simp (disch := omega) only [hD1]
  -- 9. proof
  have s9 : ∀ x : ℝ, v x = k (x - c) := by
    intro x
    -- 9.1. calculation
    calc v x = Real.cos (x - c) := by simp (disch := omega) only [hD4]
      _ = k (x - c) := by simp (disch := omega) only [hD2]
  -- 10. thm:derivative-shift g := s, h := u, b := c, from 6, 8
  have s10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((u x - u c) / (x - c) - 1) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeShift.derivative_shift (g := s) (h := u) (b := c) (c := c) (L := (1 : ℝ)) s8 s6)
  -- 11. thm:derivative-shift g := k, h := v, b := c, from 7, 9
  have s11 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((v x - v c) / (x - c) - 0) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeShift.derivative_shift (g := k) (h := v) (b := c) (c := c) (L := (0 : ℝ)) s9 s7)
  -- 12. mun:subset-self
  have s12 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 13. proof
  have s13 : ∀ x : ℝ, f x = Real.cos c * u x - -Real.sin c * v x := by
    intro x
    -- 13.1. algebra
    have s13_1 : x = x - c + c := by ring1
    -- 13.2. calculation
    calc f x = Real.sin x := by exact (hH2 x)
      _ = Real.sin (x - c + c) := congrArg (fun t : ℝ => Real.sin t) s13_1
      _ = Real.sin (x - c) * Real.cos c + Real.cos (x - c) * Real.sin c := by
          have hI : Real.sin (x - c + c) = Real.sin (x - c) * Real.cos c + Real.cos (x - c) * Real.sin c := by exact_mod_cast ((Parley.Items.Stdlib.Trigonometry.thm_sin_add (a := (x : ℂ) - (c : ℂ)) (b := (c : ℂ))))
          exact hI
      _ = Real.cos c * Real.sin (x - c) - -Real.sin c * Real.cos (x - c) := by ring1
      _ = Real.cos c * u x - -Real.sin c * Real.cos (x - c) := by simp (disch := omega) only [hD3]
      _ = Real.cos c * u x - -Real.sin c * v x := by simp (disch := omega) only [hD4]
  -- 14. mun:derivative-combination D := ℝ, f := u, g := v, h := f, p := cos(c), q := (−sin(c)), L := 1, M := 0, from 10, 11, 12, 13
  have s14 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - (Real.cos c * 1 - -Real.sin c * 0)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeCombination.derivative_combination (D := (Set.univ : Set ℝ)) s12 (f := u) (Set.mapsTo_univ _ _) (g := v) (Set.mapsTo_univ _ _) (h := f) (Set.mapsTo_univ _ _) (c := c) (Set.mem_univ _) (p := Real.cos c) (q := -Real.sin c) (L := (1 : ℝ)) (M := (0 : ℝ)) (by simpa only [Set.mem_univ, forall_const] using s13) s10 s11)
  -- 15. algebra
  have s15 : Real.cos c * 1 - -Real.sin c * 0 = Real.cos c := by
    refine (show Real.cos c * 1 - -Real.sin c * 0 = Real.cos c ↔ Real.cos c - -Real.sin c * 0 = Real.cos c by simp only [mul_one]).mpr ?_
    ring1
  -- 16. substitute cos(c)·1 − (−sin(c))·0 = cos(c) (line 15) into line 14
  exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - t) < ε)))) s15 s14

end Parley.Stdlib.Trigonometry.DerivativeSin
