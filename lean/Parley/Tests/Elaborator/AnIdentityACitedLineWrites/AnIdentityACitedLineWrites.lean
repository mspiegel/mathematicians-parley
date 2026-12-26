module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets
public import Parley.Tests.Elaborator.AnIdentityACitedLineWrites.AnIdentityOnlyTheLemmaDrops

/-! Written from tests/elaborator/an-identity-a-cited-line-writes.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnIdentityACitedLineWrites.AnIdentityACitedLineWrites

theorem an_identity_a_cited_line_writes (q : ℝ) (v : ℝ → ℝ) (s : ℝ → ℝ) (w : ℝ → ℝ) (hH5 : ∀ x : ℝ, w x = q * v x - 1 * s x) (hH6 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((v a - v x) / (a - x) - 2) < ε))) (hH7 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((s a - s x) / (a - x) - 3) < ε))) :
    (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((w a - w x) / (a - x) - (q * 2 - 1 * 3)) < ε))) := by
  -- 1. mun:subset-self X := ℝ
  have s1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 2. thm:an-identity-only-the-lemma-drops, from H5, H6, H7, 1
  exact (Parley.Tests.Elaborator.AnIdentityACitedLineWrites.AnIdentityOnlyTheLemmaDrops.an_identity_only_the_lemma_drops (q := q) (v := v) (s := s) (w := w) hH5 hH6 hH7 s1)

end Parley.Tests.Elaborator.AnIdentityACitedLineWrites.AnIdentityACitedLineWrites
