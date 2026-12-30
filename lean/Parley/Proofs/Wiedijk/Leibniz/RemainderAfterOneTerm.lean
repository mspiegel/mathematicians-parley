module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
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
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Trigonometry
public import Parley.Proofs.Wiedijk.Leibniz.OnePlusSquareNotZero
public import Parley.Stdlib.Derivatives.DerivativeCombination
public import Parley.Stdlib.Derivatives.DerivativeIdentity

/-! Written from proofs/wiedijk/leibniz.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Leibniz.RemainderAfterOneTerm

lemma remainder_after_one_term (F : ℝ → ℝ) (hH2 : ∀ x : ℝ, F x = x - Real.arctan x) (c : ℝ) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - c ^ 2 / (1 + c ^ 2)) < ε))) := by
  set! i : ℝ → ℝ := fun x : ℝ => x with hD1
  set! a : ℝ → ℝ := fun x : ℝ => Real.arctan x with hD2
  -- 1. mun:subset-self X := ℝ
  have s1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 2. mun:open-interval-real a := c − 1, b := c + 1
  have s2 : (Set.Ioo (c - 1) (c + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := c - 1) (b := c + 1))
  -- 3. D1
  have s3 : ∀ x : ℝ, i x = x := by simp (disch := omega) only [hD1, implies_true]
  -- 4. thm:derivative-identity D := ℝ, h := i, r := 1, from 1, 2, 3
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((i x - i c) / (x - c) - 1) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeIdentity.derivative_identity (D := (Set.univ : Set ℝ)) s1 (h := i) (Set.mapsTo_univ _ _) (c := c) (r := (1 : ℝ)) (by norm_num) s2 (by simpa only [Set.mem_univ, forall_const] using s3))
  -- 5. lem:one-plus-square-not-zero x := c
  have s5 : 1 + c ^ 2 ≠ 0 := by exact (Parley.Proofs.Wiedijk.Leibniz.OnePlusSquareNotZero.one_plus_square_not_zero (x := c))
  -- 6. thm:derivative-arctan, from D2
  have r95_1 : 1 + c ^ 2 ≠ 0 := by exact s5
  have s6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((a x - a c) / (x - c) - 1 / (1 + c ^ 2)) < ε)) := by exact (Parley.Items.Stdlib.Trigonometry.thm_derivative_arctan (c := c))
  -- 7. mun:arctan-real, from D2
  -- 8. proof
  have s8 : ∀ x : ℝ, F x = 1 * i x - 1 * a x := by
    intro x
    -- 8.1. calculation
    calc F x = x - Real.arctan x := (hH2 x)
      _ = 1 * i x - 1 * a x := by
          simp only [hD1, hD2] at ⊢
          ring1
  -- 9. mun:derivative-combination D := ℝ, f := i, g := a, h := F, p := 1, q := 1, from D2, 1, 4, 6, 7, 8
  have r112_1 : 1 + c ^ 2 ≠ 0 := by exact s5
  have s9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - (1 * 1 - 1 * (1 / (1 + c ^ 2)))) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeCombination.derivative_combination (D := (Set.univ : Set ℝ)) s1 (f := i) (Set.mapsTo_univ _ _) (g := a) (Set.mapsTo_univ _ _) (h := F) (Set.mapsTo_univ _ _) (c := c) (Set.mem_univ _) (p := (1 : ℝ)) (q := (1 : ℝ)) (L := (1 : ℝ)) (M := 1 / (1 + c ^ 2)) (by simpa only [Set.mem_univ, forall_const] using s8) s4 s6)
  -- 10. algebra, from 5
  have s10 : 1 * 1 - 1 * (1 / (1 + c ^ 2)) = c ^ 2 / (1 + c ^ 2) := by
    refine (show 1 * 1 - 1 * (1 / (1 + c ^ 2)) = c ^ 2 / (1 + c ^ 2) ↔ 1 - 1 / (1 + c ^ 2) = c ^ 2 / (1 + c ^ 2) by simp only [one_mul]).mpr ?_
    have hz1 : 1 + c ^ 2 ≠ 0 := s5; field
  -- 11. substitute 1·1 − 1·(1/(1 + c²)) = c²/(1 + c²) (line 10) into line 9
  have r119_1 : 1 + c ^ 2 ≠ 0 := by exact s5
  exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - t) < ε)))) s10 s9

end Parley.Proofs.Wiedijk.Leibniz.RemainderAfterOneTerm
