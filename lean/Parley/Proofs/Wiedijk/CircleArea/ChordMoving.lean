module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Parley.Stdlib.Derivatives.DerivativeScaledByRule
public import Parley.Stdlib.Trigonometry.DerivativeCos

/-! Written from proofs/wiedijk/circle-area.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.CircleArea.ChordMoving

lemma chord_moving (r : ℝ) (g : ℝ → ℝ) (hH3 : ∀ θ : ℝ, g θ = -(r * Real.cos θ)) (c : ℝ) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - r * Real.sin c) < ε))) := by
  set! k : ℝ → ℝ := fun θ : ℝ => Real.cos θ with hD1
  -- 1. D1
  have s1 : ∀ θ : ℝ, k θ = Real.cos θ := by simp (disch := omega) only [hD1, implies_true]
  -- 2. proof
  have s2 : ∀ θ : ℝ, g θ = -r * k θ := by
    intro θ
    -- 2.1. calculation
    calc g θ = -(r * Real.cos θ) := by exact (hH3 θ)
      _ = -r * Real.cos θ := by ring1
      _ = -r * k θ := by simp (disch := omega) only [hD1]
  -- 3. mun:subset-self
  have s3 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 4. thm:derivative-cos f := k, from 1
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((k x - k c) / (x - c) - -Real.sin c) < ε)) := by exact (Parley.Stdlib.Trigonometry.DerivativeCos.derivative_cos (f := k) s1 (c := c))
  -- 5. thm:derivative-scaled-by-rule D := ℝ, f := k, h := g, k := −r, L := −sin(c), from 2, 3, 4
  have s5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - -r * -Real.sin c) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeScaledByRule.derivative_scaled_by_rule (D := (Set.univ : Set ℝ)) s3 (f := k) (Set.mapsTo_univ _ _) (h := g) (Set.mapsTo_univ _ _) (c := c) (Set.mem_univ _) (k := -r) (L := -Real.sin c) (by simpa only [Set.mem_univ, forall_const] using s2) s4)
  -- 6. algebra
  have s6 : -r * -Real.sin c = r * Real.sin c := by ring1
  -- 7. substitute (−r)·(−sin(c)) = r·sin(c) (line 6) into line 5
  exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - t) < ε)))) s6 s5

end Parley.Proofs.Wiedijk.CircleArea.ChordMoving
