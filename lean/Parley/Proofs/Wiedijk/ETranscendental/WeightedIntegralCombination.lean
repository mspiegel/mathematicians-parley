module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Proofs.Wiedijk.ETranscendental
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativeCombination
public import Parley.Stdlib.Sequences.LimitDifference
public import Parley.Stdlib.Sequences.LimitMultiple

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.WeightedIntegralCombination

lemma weighted_integral_combination (f : ℝ → ℝ) (g : ℝ → ℝ) (h : ℝ → ℝ) (p : ℝ) (q : ℝ) (hH6 : ∀ x : ℝ, h x = p * f x - q * g x) (L : ℝ) (M : ℝ) (hH9 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = L ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))) (hH10 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = M ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(g x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))) :
    (True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = p * L - q * M ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(h x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))) := by
  -- 1. D1, from H9
  have s1 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = L ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := ⟨by trivial, hH9.2⟩
  -- 2. obtain u from line 1
  obtain ⟨u, _, ⟨⟨s2a, s2b⟩, s2c⟩⟩ := s1.2
  -- 3. D1 f := g, from H10
  have s3 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = M ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(g x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := ⟨by trivial, hH10.2⟩
  -- 4. obtain v from line 3
  obtain ⟨v, _, ⟨⟨s4a, s4b⟩, s4c⟩⟩ := s3.2
  set w : ℝ → ℝ := fun x : ℝ => p * u x - q * v x with hD3
  -- 5. membership, from D3, 2, 4
  -- 6. mun:function-into, from 5
  -- 7. mun:subset-self X := ℝ
  have s7 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 8. D3
  have s8 : ∀ x : ℝ, w x = p * u x - q * v x := by simp (disch := omega) only [hD3, implies_true]
  -- 9. proof
  have s9 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((w a - w x) / (a - x) - -(h x * Real.exp (-x))) < ε)) := by
    intro x
    set A : ℝ := -(f x * Real.exp (-x)) with hD4
    set B : ℝ := -(g x * Real.exp (-x)) with hD5
    -- 9.1. instantiate x := x in line 2, from D4
    have s9_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - A) < ε)) := by exact (s2b x)
    -- 9.2. instantiate x := x in line 4, from D5
    have s9_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((v a - v x) / (a - x) - B) < ε)) := by exact (s4b x)
    -- 9.3. mun:derivative-combination D := ℝ, f := u, g := v, from 2, 4, 6, 7, 8, 9.1, 9.2
    have s9_3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((w a - w x) / (a - x) - (p * A - q * B)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeCombination.derivative_combination (D := (Set.univ : Set ℝ)) s7 (f := u) (Set.mapsTo_univ _ _) (g := v) (Set.mapsTo_univ _ _) (h := w) (Set.mapsTo_univ _ _) (c := x) (Set.mem_univ _) (p := p) (q := q) (L := A) (M := B) (by simpa only [Set.mem_univ, forall_const] using s8) s9_1 s9_2)
    -- 9.4. instantiate x := x in H6
    have s9_4 : h x = p * f x - q * g x := by exact (hH6 x)
    -- 9.5. algebra, from D4, D5, 9.4
    have s9_5 : p * A - q * B = -(h x * Real.exp (-x)) := by
      simp only [hD4, hD5] at ⊢
      linear_combination (Real.exp (-x)) * s9_4
    -- 9.6. substitute p·A − q·B = −(h(x)·exp(−x)) (line 9.5) into line 9.3
    exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((w a - w x) / (a - x) - t) < ε)))) s9_5 s9_3
  -- 10. calculation
  have s10 : w 0 = p * L - q * M := by
    calc w 0 = p * u 0 - q * v 0 := by simp (disch := omega) only [hD3]
      _ = p * L - q * v 0 := congrArg (fun t : ℝ => p * t - q * v 0) s2a
      _ = p * L - q * M := congrArg (fun t : ℝ => p * L - q * t) s4a
  -- 11. membership, from 2
  -- 12. membership, from 4
  -- 13. mun:function-into, from 11
  -- 14. mun:function-into, from 12
  -- 15. thm:limit-multiple a := (n ∈ ℕ ↦ u(n)), from 2, 13
  have s15 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (p * u (a : ℝ) - p * 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitMultiple.limit_multiple (a := (fun n : ℤ => u (n : ℝ))) (c := p) (L := (0 : ℝ)) s2c)
  -- 16. thm:limit-multiple a := (n ∈ ℕ ↦ v(n)), from 4, 14
  have s16 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (q * v (a : ℝ) - q * 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitMultiple.limit_multiple (a := (fun n : ℤ => v (n : ℝ))) (c := q) (L := (0 : ℝ)) s4c)
  -- 17. membership, from 2
  -- 18. membership, from 4
  -- 19. thm:limit-difference a := (n ∈ ℕ ↦ p·u(n)), b := (n ∈ ℕ ↦ q·v(n)), from 15, 16
  have s19 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (p * u (a : ℝ) - q * v (a : ℝ) - (p * 0 - q * 0)) < ε)) := by exact (Parley.Stdlib.Sequences.LimitDifference.limit_difference (a := (fun n : ℤ => p * u (n : ℝ))) (b := (fun n : ℤ => q * v (n : ℝ))) (L := p * 0) (M := q * 0) s15 s16)
  -- 20. substitute
  have s20 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (p * u (a : ℝ) - q * v (a : ℝ) - 0) < ε)) := by
    have c1 : p * 0 - q * 0 = 0 := by ring1
    have row1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (p * u (a : ℝ) - q * v (a : ℝ) - 0) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (p * u (a : ℝ) - q * v (a : ℝ) - t) < ε)))) c1 s19
    exact row1
  -- 21. restate D3, 20
  have s21 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (w (n : ℝ) - 0) < ε)) := by exact s20
  -- 22. exhibit, from 6, 9, 10, 21
  have s22 : ∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = p * L - q * M ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(h x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))) := ⟨w, Set.mapsTo_univ _ _, ⟨⟨s10, s9⟩, s21⟩⟩
  -- 23. D1 f := h, M := p·L − q·M, from 22
  exact ⟨by trivial, s22⟩

end Parley.Proofs.Wiedijk.ETranscendental.WeightedIntegralCombination
