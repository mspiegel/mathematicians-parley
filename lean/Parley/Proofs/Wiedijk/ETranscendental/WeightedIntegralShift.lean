module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Proofs.Wiedijk.ETranscendental
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Logarithms
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.ETranscendental.MeanValueOnTheLine
public import Parley.Stdlib.Derivatives.DerivativeCombination
public import Parley.Stdlib.Derivatives.DerivativeShift
public import Parley.Stdlib.Sequences.LimitConstant
public import Parley.Stdlib.Sequences.LimitDifference
public import Parley.Stdlib.Sequences.LimitMultiple
public import Parley.Stdlib.Sequences.LimitOfEqualTerms
public import Parley.Stdlib.Sequences.LimitSubsequence
public import Parley.Stdlib.Sequences.SequenceLimitUnique

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.WeightedIntegralShift

lemma weighted_integral_shift (f : ℝ → ℝ) (g : ℝ → ℝ) (k : ℤ) (hH3 : 0 < k) (hH4 : ∀ x : ℝ, g x = f (x + (k : ℝ))) (L : ℝ) (M : ℝ) (hH7 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = L ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))) (hH8 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = M ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(g x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))) :
    (∃ ξ : ℝ, (0 < ξ ∧ ξ < (k : ℝ)) ∧ Real.exp (-(k : ℝ)) * M = L - (k : ℝ) * (f ξ * Real.exp (-ξ))) := by
  -- 1. D1, from H7
  have s1 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = L ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := ⟨by trivial, hH7.2⟩
  -- 2. obtain u from line 1
  obtain ⟨u, _, ⟨⟨s2a, s2b⟩, s2c⟩⟩ := s1.2
  -- 3. D1 f := g, from H8
  have s3 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = M ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(g x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := ⟨by trivial, hH8.2⟩
  -- 4. obtain v from line 3
  obtain ⟨v, _, ⟨⟨s4a, s4b⟩, s4c⟩⟩ := s3.2
  set q : ℝ := Real.exp (-(k : ℝ)) with hD3
  set s : ℝ → ℝ := fun x : ℝ => u (x + (k : ℝ)) with hD4
  set w : ℝ → ℝ := fun x : ℝ => q * v x - 1 * s x with hD5
  -- 5. membership, from D4, 2
  -- 6. mun:function-into, from 5
  -- 7. membership, from D5, 4, 6
  -- 8. mun:function-into, from 7
  -- 9. D5
  have s9 : ∀ x : ℝ, w x = q * v x - 1 * s x := by simp (disch := omega) only [hD5, implies_true]
  -- 10. mun:subset-self X := ℝ
  have s10 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 11. algebra, from D4
  have s11 : ∀ x : ℝ, s x = u (x - -(k : ℝ)) := by
    intro x
    simp only [hD4] at ⊢
    push_cast at ⊢
    rw [show u (x - -(k : ℝ)) = u (x + (k : ℝ)) by ring_nf]
  set z : ℝ → ℝ := fun x : ℝ => (0 : ℝ) with hD6
  -- 12. proof
  have s12 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((w a - w x) / (a - x) - z x) < ε)) := by
    intro x
    set A : ℝ := -(g x * Real.exp (-x)) with hD7
    set B : ℝ := -(f (x + (k : ℝ)) * Real.exp (-(x + (k : ℝ)))) with hD8
    -- 12.1. instantiate x := x in line 4, from D7
    have s12_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((v a - v x) / (a - x) - A) < ε)) := by exact (s4b x)
    -- 12.2. instantiate x := x + k in line 2, from D8
    have s12_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x + (k : ℝ) - δ) (x + (k : ℝ) + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - (x + (k : ℝ))) ∧ abs (a - (x + (k : ℝ))) < δ → abs ((u a - u (x + (k : ℝ))) / (a - (x + (k : ℝ))) - B) < ε)) := by exact (s2b (x + (k : ℝ)))
    -- 12.3. substitute
    have s12_3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - -(k : ℝ) - δ) (x - -(k : ℝ) + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - (x - -(k : ℝ))) ∧ abs (a - (x - -(k : ℝ))) < δ → abs ((u a - u (x - -(k : ℝ))) / (a - (x - -(k : ℝ))) - B) < ε)) := by
      have c1 : x + (k : ℝ) = x - -(k : ℝ) := by ring1
      have row1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - -(k : ℝ) - δ) (x - -(k : ℝ) + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - (x - -(k : ℝ))) ∧ abs (a - (x - -(k : ℝ))) < δ → abs ((u a - u (x - -(k : ℝ))) / (a - (x - -(k : ℝ))) - B) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - t) ∧ abs (a - t) < δ → abs ((u a - u t) / (a - t) - B) < ε)))) c1 s12_2
      exact row1
    -- 12.4. thm:derivative-shift g := u, b := −k, from 2, 6, 11, 12.3
    have s12_4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((s a - s x) / (a - x) - B) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeShift.derivative_shift (g := u) (h := s) (b := -(k : ℝ)) (c := x) (L := B) s11 s12_3)
    -- 12.5. mun:derivative-combination D := ℝ, f := v, g := s, from 4, 6, 8, 9, 10, 12.1, 12.4
    have s12_5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((w a - w x) / (a - x) - (q * A - 1 * B)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeCombination.derivative_combination (D := (Set.univ : Set ℝ)) s10 (f := v) (Set.mapsTo_univ _ _) (g := s) (Set.mapsTo_univ _ _) (h := w) (Set.mapsTo_univ _ _) (c := x) (Set.mem_univ _) (p := q) (q := (1 : ℝ)) (L := A) (M := B) (by simpa only [Set.mem_univ, forall_const, one_mul] using s9) s12_1 s12_4)
    -- 12.6. calculation
    have s12_6 : Real.exp (-(x + (k : ℝ))) = Real.exp (-x) * q := by
      calc Real.exp (-(x + (k : ℝ))) = Real.exp (-x + -(k : ℝ)) := by rw [show Real.exp (-x + -(k : ℝ)) = Real.exp (-(x + (k : ℝ))) by ring_nf]
        _ = Real.exp (-x) * Real.exp (-(k : ℝ)) := by
            have hI : Real.exp (-x + -(k : ℝ)) = Real.exp (-x) * Real.exp (-(k : ℝ)) := by (have h := ((Parley.Items.Stdlib.Logarithms.mun_exp_sum (a := -(x : ℂ)) (b := -(k : ℂ)))); simp only [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg, ← Complex.ofReal_intCast] at h; exact_mod_cast h)
            exact hI
        _ = Real.exp (-x) * q := by simp (disch := omega) only [hD3]
    -- 12.7. calculation
    have s12_7 : B = -(g x * (Real.exp (-x) * q)) := by
      calc B = -(f (x + (k : ℝ)) * Real.exp (-(x + (k : ℝ)))) := by simp (disch := omega) only [hD8]
        _ = -(g x * Real.exp (-(x + (k : ℝ)))) := congrArg (fun t : ℝ => -(t * Real.exp (-(x + (k : ℝ))))) (hH4 x).symm
        _ = -(g x * (Real.exp (-x) * q)) := congrArg (fun t : ℝ => -(g x * t)) s12_6
    -- 12.8. algebra, from D6, D7, 12.7
    have s12_8 : q * A - 1 * B = z x := by
      simp only [hD6, hD7] at ⊢
      linear_combination (-1) * s12_7
    -- 12.9. substitute q·A − 1·B = z(x) (line 12.8) into line 12.5
    exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((w a - w x) / (a - x) - t) < ε)))) s12_8 s12_5
  -- 13. membership, from D6
  -- 14. mun:function-into, from 13
  -- 15. proof
  have s15 : ∀ n : ℤ, 0 < n → w (n : ℝ) = w 0 := by
    intro n hK2
    -- 15.1. obtain ξ: lem:mean-value-on-the-line f := w, d := z, from 8, 12, 14
    have r943_1 : 0 < n := by exact hK2
    obtain ⟨ξ, ⟨s15_1a, s15_1b⟩⟩ := (Parley.Proofs.Wiedijk.ETranscendental.MeanValueOnTheLine.mean_value_on_the_line (f := w) (d := z) s12 (a := (0 : ℝ)) (b := (n : ℝ)) (by exact_mod_cast r943_1))
    -- 15.2. algebra, from D6, 15.1
    simp only [hD6] at s15_1b
    push_cast at s15_1b
    linear_combination (norm := ring_nf) s15_1b
  -- 16. membership, from 4
  -- 17. mun:function-into, from 16
  -- 18. thm:limit-multiple a := (n ∈ ℕ ↦ v(n)), from 4, 17
  have s18 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (q * v (a : ℝ) - q * 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitMultiple.limit_multiple (a := (fun n : ℤ => v (n : ℝ))) (c := q) (L := (0 : ℝ)) s4c)
  -- 19. inequalities, from H3
  have s19 : ∀ n : ℤ, 0 < n → n ≤ n + k := by intro n h_n; linarith only [hH3]
  -- 20. membership, from 2
  -- 21. mun:function-into, from 20
  -- 22. membership
  have s22 : ∀ n : ℤ, 0 < n → 0 < n + k := by intro n h_n; exact add_pos (h_n) (hH3)
  -- 23. thm:limit-subsequence x := (n ∈ ℕ ↦ u(n)), s := (n ∈ ℕ ↦ n + k), from 2, 19, 21
  have r973_1 : Set.MapsTo (fun n : ℤ => n + k) {n : ℤ | 0 < n} {n : ℤ | 0 < n} := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := (fun n : ℤ => n + k)) (X := {n : ℤ | 0 < n}) (Y := {n : ℤ | 0 < n}) s22)
  have s23 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (u ((a : ℝ) + (k : ℝ)) - 0) < ε)) := by intro ε h_2; exact_mod_cast (Parley.Stdlib.Sequences.LimitSubsequence.limit_subsequence (x := (fun n : ℤ => u (n : ℝ))) (s := (fun n : ℤ => n + k)) r973_1 (L := (0 : ℝ)) s19 s2c) ε h_2
  -- 24. restate D4, 23
  have s24 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (s (n : ℝ) - 0) < ε)) := by exact s23
  -- 25. membership, from 4
  -- 26. membership, from 6
  -- 27. thm:limit-difference a := (n ∈ ℕ ↦ q·v(n)), b := (n ∈ ℕ ↦ s(n)), from 18, 24
  have s27 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (q * v (a : ℝ) - s (a : ℝ) - (q * 0 - 0)) < ε)) := by exact (Parley.Stdlib.Sequences.LimitDifference.limit_difference (a := (fun n : ℤ => q * v (n : ℝ))) (b := (fun n : ℤ => s (n : ℝ))) (L := q * 0) (M := (0 : ℝ)) s18 s24)
  -- 28. substitute
  have s28 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (q * v (a : ℝ) - s (a : ℝ) - 0) < ε)) := by
    have c1 : q * 0 - 0 = 0 := by
      refine (show q * 0 - 0 = 0 ↔ q * 0 = 0 by simp only [sub_zero]).mpr ?_
      ring1
    have row1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (q * v (a : ℝ) - s (a : ℝ) - 0) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (q * v (a : ℝ) - s (a : ℝ) - t) < ε)))) c1 s27
    exact row1
  -- 29. proof
  have s29 : ∀ n : ℤ, 0 < n → n ≥ 1 → q * v (n : ℝ) - s (n : ℝ) = w 0 := by
    intro n hK3
    intro hA1
    -- 29.1. calculation
    calc q * v (n : ℝ) - s (n : ℝ) = w (n : ℝ) := by
          simp only [hD5] at s15 ⊢
          push_cast at s15 ⊢
          ring1
      _ = w 0 := (s15 n hK3)
  -- 30. membership, from 4, 6
  -- 31. membership, from 8
  -- 32. mun:function-into, from 31
  -- 33. thm:limit-of-equal-terms a := (n ∈ ℕ ↦ q·v(n) − s(n)), b := (n ∈ ℕ ↦ w(0)), K := 1, from 28, 29, 32
  have s33 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (w 0 - 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitOfEqualTerms.limit_of_equal_terms (a := (fun n : ℤ => q * v (n : ℝ) - s (n : ℝ))) (b := (fun n : ℤ => w 0)) (L := (0 : ℝ)) (K := (1 : ℤ)) (by norm_num) s29 s28)
  -- 34. thm:limit-constant c := w(0), from 8
  have s34 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (w 0 - w 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitConstant.limit_constant (c := w 0))
  -- 35. thm:sequence-limit-unique x := (n ∈ ℕ ↦ w(0)), from 32, 33, 34
  have s35 : w 0 = 0 := by exact (Parley.Stdlib.Sequences.SequenceLimitUnique.sequence_limit_unique (x := (fun n : ℤ => w 0)) (A := w 0) (B := (0 : ℝ)) s34 s33)
  -- 36. calculation
  have s36 : q * M = u (k : ℝ) := by
    calc q * M = w 0 + u (k : ℝ) := by
          simp only [hD4, hD5] at s35 ⊢
          push_cast at s35 ⊢
          simp only [zero_add, one_mul]
          linear_combination (-q) * s4a
      _ = u (k : ℝ) := by linear_combination s35
  set d : ℝ → ℝ := fun x : ℝ => -(f x * Real.exp (-x)) with hD9
  -- 37. membership, from D9, H1
  -- 38. mun:function-into, from 37
  -- 39. proof
  have s39 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - d x) < ε)) := by
    intro x
    -- 39.1. instantiate x := x in line 2, from D9
    exact (s2b x)
  -- 40. obtain ξ: lem:mean-value-on-the-line f := u, from 2, 38, 39
  have r1052_1 : 0 < k := by exact hH3
  obtain ⟨ξ, ⟨s40a, s40b⟩⟩ := (Parley.Proofs.Wiedijk.ETranscendental.MeanValueOnTheLine.mean_value_on_the_line (f := u) (d := d) s39 (a := (0 : ℝ)) (b := (k : ℝ)) (by exact_mod_cast r1052_1))
  -- 41. calculation
  have s41 : Real.exp (-(k : ℝ)) * M = L - (k : ℝ) * (f ξ * Real.exp (-ξ)) := by
    calc Real.exp (-(k : ℝ)) * M = q * M := by simp (disch := omega) only [hD3]
      _ = u (k : ℝ) := s36
      _ = u 0 + ((k : ℝ) - 0) * d ξ := by
          refine (show u (k : ℝ) = u 0 + ((k : ℝ) - 0) * d ξ ↔ u (k : ℝ) = u 0 + (k : ℝ) * d ξ by simp only [sub_zero]).mpr ?_
          linear_combination (norm := ring_nf) s40b
      _ = L + ((k : ℝ) - 0) * d ξ := congrArg (fun t : ℝ => t + ((k : ℝ) - 0) * d ξ) s2a
      _ = L - (k : ℝ) * (f ξ * Real.exp (-ξ)) := by
          simp only [hD9] at s40b ⊢
          push_cast at s40b ⊢
          ring1
  -- 42. exhibit, from 40, 41
  exact ⟨ξ, ⟨⟨s40a.1, s40a.2⟩, s41⟩⟩

end Parley.Proofs.Wiedijk.ETranscendental.WeightedIntegralShift
