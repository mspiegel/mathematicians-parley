module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Stdlib.Derivatives.DerivativeCombination

/-! Written from tests/elaborator/an-identity-a-cited-line-writes.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnIdentityACitedLineWrites.AnIdentityOnlyTheLemmaDrops

theorem an_identity_only_the_lemma_drops (q : ℝ) (v : ℝ → ℝ) (s : ℝ → ℝ) (w : ℝ → ℝ) (hH5 : ∀ x : ℝ, w x = q * v x - 1 * s x) (hH6 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((v a - v x) / (a - x) - 2) < ε))) (hH7 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((s a - s x) / (a - x) - 3) < ε))) (hH8 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ)) :
    (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((w a - w x) / (a - x) - (q * 2 - 1 * 3)) < ε))) := by
  -- 1. proof
  intro x
  -- 1.1. instantiate x := x in H6
  have s1_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((v a - v x) / (a - x) - 2) < ε)) := by exact (hH6 x)
  -- 1.2. instantiate x := x in H7
  have s1_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((s a - s x) / (a - x) - 3) < ε)) := by exact (hH7 x)
  -- 1.3. mun:derivative-combination D := ℝ, f := v, g := s, from H2, H3, H4, H5, H8, 1.1, 1.2
  exact (Parley.Stdlib.Derivatives.DerivativeCombination.derivative_combination (D := (Set.univ : Set ℝ)) hH8 (f := v) (Set.mapsTo_univ _ _) (g := s) (Set.mapsTo_univ _ _) (h := w) (Set.mapsTo_univ _ _) (c := x) (Set.mem_univ _) (p := q) (q := (1 : ℝ)) (L := (2 : ℝ)) (M := (3 : ℝ)) (by simpa only [Set.mem_univ, forall_const, one_mul] using hH5) s1_1 s1_2)

end Parley.Tests.Elaborator.AnIdentityACitedLineWrites.AnIdentityOnlyTheLemmaDrops
