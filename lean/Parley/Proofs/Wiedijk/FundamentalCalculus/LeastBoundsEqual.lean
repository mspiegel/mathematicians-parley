module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.LeastBoundsEqual

lemma least_bounds_equal (S : Set ℝ) (hH1 : S ⊆ (Set.univ : Set ℝ)) (c : ℝ) (d : ℝ) (hH4 : (∀ s ∈ S, s ≤ c) ∧ (∀ u : ℝ, (∀ s ∈ S, s ≤ u) → c ≤ u)) (hH5 : (∀ s ∈ S, s ≤ d) ∧ (∀ u : ℝ, (∀ s ∈ S, s ≤ u) → d ≤ u)) :
    d = c := by
  -- 1. def:least-upper-bound, from H4
  have s1 : (∀ s ∈ S, s ≤ c) ∧ (∀ u : ℝ, (∀ s ∈ S, s ≤ u) → c ≤ u) := ⟨hH4.1, hH4.2⟩
  -- 2. def:least-upper-bound, from H5
  have s2 : (∀ s ∈ S, s ≤ d) ∧ (∀ u : ℝ, (∀ s ∈ S, s ≤ u) → d ≤ u) := ⟨hH5.1, hH5.2⟩
  -- 3. instantiate u := d in line 1, from 2
  have s3 : c ≤ d := by exact (s1.2 d s2.1)
  -- 4. instantiate u := c in line 2, from 1
  have s4 : d ≤ c := by exact (s2.2 c s1.1)
  -- 5. antisymmetry, from 3, 4
  exact le_antisymm s4 s3

end Parley.Proofs.Wiedijk.FundamentalCalculus.LeastBoundsEqual
