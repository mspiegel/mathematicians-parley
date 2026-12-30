module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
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
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Leibniz.OnePlusSquareNotZero
public import Parley.Stdlib.Continuity.ContinuousConstant
public import Parley.Stdlib.Continuity.ContinuousPower
public import Parley.Stdlib.Continuity.ContinuousQuotient
public import Parley.Stdlib.Derivatives.ContinuousCombination

/-! Written from proofs/wiedijk/leibniz.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Leibniz.IntegrandContinuous

lemma integrand_continuous (m : ℤ) (hH1 : 0 ≤ m) (g : ℝ → ℝ) (hH3 : ∀ x : ℝ, g x = x ^ m.toNat / (1 + x ^ 2)) :
    ((Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (g x - g c) < ε)))) := by
  have r383_1 : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := by intro x; (exact (Parley.Proofs.Wiedijk.Leibniz.OnePlusSquareNotZero.one_plus_square_not_zero (x := x)))
  set! u : ℝ → ℝ := fun x : ℝ => x ^ m.toNat with hD1
  set! o : ℝ → ℝ := fun x : ℝ => (1 : ℝ) with hD2
  set! s : ℝ → ℝ := fun x : ℝ => x ^ 2 with hD3
  set! v : ℝ → ℝ := fun x : ℝ => 1 + x ^ 2 with hD4
  -- 1. mun:subset-self X := ℝ
  have s1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 2. thm:continuous-power D := ℝ, n := m, from D1, 1
  have s2 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (u x - u c) < ε))) := by
    simp only [hD1] at ⊢
    push_cast at ⊢
    (have hyp := (by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Continuity.ContinuousPower.continuous_power (D := (Set.univ : Set ℝ)) s1 (n := m) hH1)); push_cast at hyp; exact hyp)
  -- 3. thm:continuous-constant D := ℝ, C := 1, from D2, 1
  have s3 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (o x - o c) < ε))) := by
    simp only [hD2] at ⊢
    push_cast at ⊢
    (have hyp := (by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Continuity.ContinuousConstant.continuous_constant (D := (Set.univ : Set ℝ)) s1 (C := (1 : ℝ)))); push_cast at hyp; exact hyp)
  -- 4. thm:continuous-power D := ℝ, n := 2, from D3, 1
  have s4 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (s x - s c) < ε))) := by
    simp only [hD3] at ⊢
    push_cast at ⊢
    (have hyp := (by simpa only [Set.mem_univ, forall_const, gt_iff_lt, Int.reduceToNat] using (Parley.Stdlib.Continuity.ContinuousPower.continuous_power (D := (Set.univ : Set ℝ)) s1 (n := (2 : ℤ)) (by norm_num))); push_cast at hyp; exact hyp)
  -- 5. algebra, from D2, D3, D4
  have s5 : ∀ x : ℝ, v x = 1 * o x - -1 * s x := by
    intro x
    simp only [hD2, hD3, hD4] at ⊢
    ring1
  -- 6. mun:continuous-combination D := ℝ, f := o, g := s, h := v, p := 1, q := −1, E := ℝ, from 1, 3, 4, 5
  have s6 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (v x - v c) < ε))) := by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Derivatives.ContinuousCombination.continuous_combination (D := (Set.univ : Set ℝ)) s1 (f := o) (Set.mapsTo_univ _ _) (g := s) (Set.mapsTo_univ _ _) (h := v) (Set.mapsTo_univ _ _) (p := (1 : ℝ)) (q := (-1 : ℝ)) (by simpa only [Set.mem_univ, forall_const] using s5) (E := (Set.univ : Set ℝ)) s1 (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s3) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s4))
  -- 7. lem:one-plus-square-not-zero
  have s7 : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := by intro x; (exact (Parley.Proofs.Wiedijk.Leibniz.OnePlusSquareNotZero.one_plus_square_not_zero (x := x)))
  -- 8. proof
  have s8 : ∀ x : ℝ, v x ≠ 0 := by
    intro x
    -- 8.1. instantiate x := x in line 7
    have s8_1 : 1 + x ^ 2 ≠ 0 := by exact (s7 x)
    -- 8.2. D4
    have s8_2 : v x = 1 + x ^ 2 := by simp (disch := omega) only [hD4]
    -- 8.3. substitute v(x) = 1 + x² (line 8.2) into line 8.1
    exact Eq.subst (motive := (fun t : ℝ => t ≠ 0)) s8_2.symm s8_1
  -- 9. proof
  have r433_1 : ∀ x : ℝ, v x ≠ 0 := by exact s8
  have s9 : ∀ x : ℝ, g x = u x / v x := by
    intro x
    -- 9.1. instantiate x := x in line 8
    have s9_1 : v x ≠ 0 := by exact (s8 x)
    -- 9.2. calculation
    have r441_1 : v x ≠ 0 := by exact s9_1
    calc g x = x ^ m.toNat / (1 + x ^ 2) := (hH3 x)
      _ = u x / (1 + x ^ 2) := by simp (disch := omega) only [hD1]
      _ = u x / v x := by simp (disch := omega) only [hD4]
  -- 10. thm:continuous-quotient D := ℝ, f := u, g := v, h := g, from 1, 2, 6, 8, 9
  exact by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Continuity.ContinuousQuotient.continuous_quotient (D := (Set.univ : Set ℝ)) s1 (f := u) (Set.mapsTo_univ _ _) (g := v) (Set.mapsTo_univ _ _) (h := g) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s2) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s6) (by simpa only [Set.mem_univ, forall_const] using s8) (by simpa only [Set.mem_univ, forall_const] using s9))

end Parley.Proofs.Wiedijk.Leibniz.IntegrandContinuous
