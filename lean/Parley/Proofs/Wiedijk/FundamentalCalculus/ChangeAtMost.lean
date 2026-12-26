module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Proofs.Wiedijk.FundamentalCalculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.FundamentalCalculus.IntervalWithin

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.ChangeAtMost

lemma change_at_most (a : ℝ) (b : ℝ) (f : ℝ → ℝ) (hH3 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (G : ℝ → ℝ) (hH4 : Set.MapsTo G (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : ∀ s ∈ (Set.Icc a b : Set ℝ), ∀ t ∈ (Set.Icc a b : Set ℝ), ∀ m : ℝ, ∀ M : ℝ, s ≤ t ∧ (∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w ∧ f w ≤ M) → (t - s) * m ≤ G t - G s ∧ G t - G s ≤ (t - s) * M) (K : ℝ) (hH7 : ∀ w ∈ (Set.Icc a b : Set ℝ), -K ≤ f w ∧ f w ≤ K) (s : ℝ) (hH8 : s ∈ (Set.Icc a b : Set ℝ)) (t : ℝ) (hH9 : t ∈ (Set.Icc a b : Set ℝ)) (hH10 : s ≤ t) :
    abs (G t - G s) ≤ (t - s) * K := by
  -- 1. lem:interval-within, from H8, H9
  have s1 : (Set.Icc s t : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.IntervalWithin.interval_within (a := a) (b := b) (u := s) hH8 (v := t) hH9)
  -- 2. proof
  have s2 : ∀ w ∈ (Set.Icc s t : Set ℝ), -K ≤ f w ∧ f w ≤ K := by
    intro w hK1
    -- 2.1. mun:in-subset, from K1, 1
    have s2_1 : w ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc s t : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := w) s1 hK1)
    -- 2.2. instantiate w := w in H7, from 2.1
    exact (hH7 w s2_1)
  -- 3. D3 g := G, from H5
  have s3 : ∀ p ∈ (Set.Icc a b : Set ℝ), ∀ q ∈ (Set.Icc a b : Set ℝ), ∀ m : ℝ, ∀ M : ℝ, p ≤ q ∧ (∀ w ∈ (Set.Icc p q : Set ℝ), m ≤ f w ∧ f w ≤ M) → (q - p) * m ≤ G q - G p ∧ G q - G p ≤ (q - p) * M := hH5
  -- 4. instantiate p := s, q := t, m := −K, M := K in line 3, from H8, H9, H10, 2
  have s4 : (t - s) * -K ≤ G t - G s ∧ G t - G s ≤ (t - s) * K := by exact (s3 s hH8 t hH9 (-K) K ⟨hH10, s2⟩)
  -- 5. membership, from H4, H8
  -- 6. membership, from H4, H9
  -- 7. inequalities
  have s7 : G s - (t - s) * K ≤ G t := by linarith only [s4.1]
  -- 8. inequalities
  have s8 : G t ≤ G s + (t - s) * K := by linarith only [s4.2]
  -- 9. mun:abs-difference-le, from 5, 6, 7, 8
  exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_le (x := G t) (c := G s) (δ := (t - s) * K))).mpr ⟨s7, s8⟩

end Parley.Proofs.Wiedijk.FundamentalCalculus.ChangeAtMost
