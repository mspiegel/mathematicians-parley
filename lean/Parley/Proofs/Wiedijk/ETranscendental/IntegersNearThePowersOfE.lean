module

public import Counting
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Proofs.Wiedijk.ETranscendental
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Logarithms
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.ETranscendental.FactorsAtMost
public import Parley.Proofs.Wiedijk.ETranscendental.PowerAtMost
public import Parley.Proofs.Wiedijk.ETranscendental.PowersRearranged
public import Parley.Proofs.Wiedijk.ETranscendental.ProductAtMost
public import Parley.Proofs.Wiedijk.ETranscendental.ProductHasIntegerMoments
public import Parley.Proofs.Wiedijk.ETranscendental.ProductWithARoot
public import Parley.Proofs.Wiedijk.ETranscendental.TimesPower
public import Parley.Proofs.Wiedijk.ETranscendental.WeightedIntegralShift
public import Parley.Stdlib.Exponential.ExpIncreasing

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.IntegersNearThePowersOfE

lemma integers_near_the_powers_of_e (n : ℤ) (hH1 : 0 < n) (j : ℤ) (hH2 : 0 < j) :
    (∃ A : ℤ, j + 1 ∣ A - (∏ i ∈ Finset.Icc (1 : ℤ) n, ((0 - i) ^ (j + 1).toNat : ℤ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → (∃ N : ℤ, abs (((j : ℝ) + 1) * (N : ℝ) - Real.exp (k : ℝ) * (A : ℝ)) ≤ (n : ℝ) * Real.exp (n : ℝ) * (n : ℝ) ^ n.toNat * (((n : ℝ) ^ (n + 1).toNat) ^ j.toNat / (LeanBridges.Counting.factorial j : ℝ))))) := by
  have hD3_kind : 0 < j + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_closure_1 (a := j) hH2 (b := (1 : ℤ)) (by norm_num))
  set! p : ℤ := j + 1 with hD3
  have hD3_pos := hD3_kind
  have hD4_kind : 0 < (LeanBridges.Counting.factorial j : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := j) (le_of_lt hH2))
  set! c : ℤ := (LeanBridges.Counting.factorial j : ℤ) with hD4
  have hD4_pos := hD4_kind
  -- 1. inequalities, from D4
  have s1 : c > 0 := by linarith only [hD4_pos, hD4]
  -- 2. def:factorial n := j
  have s2 : (LeanBridges.Counting.factorial (j + 1) : ℤ) = (LeanBridges.Counting.factorial j : ℤ) * (j + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := j) (le_of_lt hH2))
  -- 3. calculation
  have s3 : (LeanBridges.Counting.factorial p : ℤ) = c * p := by
    calc (LeanBridges.Counting.factorial p : ℤ) = (LeanBridges.Counting.factorial (j + 1) : ℤ) := by simp (disch := omega) only [hD3]
      _ = (LeanBridges.Counting.factorial j : ℤ) * (j + 1) := s2
      _ = c * p := by simp only [hD3, hD4] at ⊢
  set! h : ℝ → ℝ := fun x : ℝ => ∏ i ∈ Finset.Icc (1 : ℤ) n, ((x + 0 - (i : ℝ)) ^ p.toNat : ℝ) with hD5
  -- 4. proof
  -- what this block shows, Lean's types give
  -- 5. mun:function-into, from 4
  -- 6. D5
  have s6 : ∀ x : ℝ, h x = (∏ i ∈ Finset.Icc (1 : ℤ) n, ((x + 0 - (i : ℝ)) ^ p.toNat : ℝ)) := by simp (disch := omega) only [hD5, implies_true]
  -- 7. lem:product-has-integer-moments t := 0
  have s7 : ∀ m : ℤ, 0 ≤ m → (∀ G : ℝ → ℝ, Set.MapsTo G (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, G x = (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x + 0 - (i : ℝ)) ^ p.toNat : ℝ))) → (∃ m : ℤ, (m : ℝ) = G 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * G x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * G 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) := by exact_mod_cast (Parley.Proofs.Wiedijk.ETranscendental.ProductHasIntegerMoments.product_has_integer_moments (t := (0 : ℤ)) (p := p) (le_of_lt hD3_pos))
  -- 8. instantiate m := n, G := h in line 7, from 5, 6
  have s8 : (∃ m : ℤ, (m : ℝ) = h 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * h x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * h 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))))) := by exact (s7 n (le_of_lt hH1) h (Set.mapsTo_univ _ _) s6)
  -- 9. D2, from 8
  have s9 : (∃ m : ℤ, (m : ℝ) = h 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ s : ℝ → ℝ, Set.MapsTo s (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, s x = x ^ q.toNat * h x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * h 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(s x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))))) := ⟨s8.1, s8.2⟩
  -- 10. restate 9
  have s10 : ∀ q : ℤ, 0 ≤ q → (∀ s : ℝ → ℝ, Set.MapsTo s (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, s x = x ^ q.toNat * h x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * h 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(s x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))) := by exact s9.2
  set! f : ℝ → ℝ := fun x : ℝ => x ^ j.toNat * h x with hD6
  -- 11. membership, from D6, 5
  -- 12. mun:function-into, from 11
  -- 13. D6
  have s13 : ∀ x : ℝ, f x = x ^ j.toNat * h x := by simp (disch := omega) only [hD6, implies_true]
  -- 14. instantiate q := j, s := f in line 10, from 12, 13
  have s14 : ∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial j : ℝ) * h 0 + (LeanBridges.Counting.factorial (j + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by exact (s10 j (le_of_lt hH2) f (Set.mapsTo_univ _ _) s13)
  -- 15. obtain S from line 14
  obtain ⟨S, s15⟩ := s14
  have hD7_kind : ∃ m : ℤ, (m : ℝ) = h 0 + (p : ℝ) * (S : ℝ) := by (exact ⟨(Classical.choose s9.1 : ℤ) + p * S, by (push_cast; simp only [Classical.choose_spec s9.1])⟩)
  obtain ⟨A, hD7⟩ := hD7_kind
  -- 16. algebra, from D4, D7, 3
  have s16 : (LeanBridges.Counting.factorial j : ℝ) * h 0 + (LeanBridges.Counting.factorial p : ℝ) * (S : ℝ) = (c : ℝ) * (A : ℝ) := by
    simp only [hD4] at s3
    simp only [hD4, hD7] at ⊢
    push_cast at s3 ⊢
    have s3_w : (LeanBridges.Counting.factorial p : ℝ) = (LeanBridges.Counting.factorial j : ℝ) * (p : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s3; push_cast at hyp ⊢; linear_combination hyp
    linear_combination ((S : ℝ)) * s3_w
  -- 17. substitute
  have s17 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (c : ℝ) * (A : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by
    have c1 : j + 1 = p := congrArg (fun t : ℤ => t) hD3.symm
    have row1 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial j : ℝ) * h 0 + (LeanBridges.Counting.factorial p : ℝ) * (S : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := Eq.subst (motive := (fun t : ℤ => True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial j : ℝ) * h 0 + (LeanBridges.Counting.factorial t : ℝ) * (S : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))) c1 s15
    have c2 : (LeanBridges.Counting.factorial j : ℝ) * h 0 + (LeanBridges.Counting.factorial p : ℝ) * (S : ℝ) = (c : ℝ) * (A : ℝ) := congrArg (fun t : ℝ => t) s16
    have row2 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (c : ℝ) * (A : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := Eq.subst (motive := (fun t : ℝ => True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = t ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))) c2 row1
    exact row2
  -- 18. algebra, from D5, D7
  have s18 : A - (∏ i ∈ Finset.Icc (1 : ℤ) n, ((0 - i) ^ p.toNat : ℤ)) = p * S := by
    rify at ⊢
    simp only [hD5, hD7] at ⊢
    push_cast at ⊢
    simp only [zero_add]
    ring1
  -- 19. def:divides d := p, n := A − ∏(i = 1 to n) (0 − i)^p, from 18
  have s19 : p ∣ A - (∏ i ∈ Finset.Icc (1 : ℤ) n, ((0 - i) ^ p.toNat : ℤ)) := ((Parley.Items.Stdlib.Divisibility.def_divides (d := p) (n := A - (∏ i ∈ Finset.Icc (1 : ℤ) n, ((0 - i) ^ p.toNat : ℤ))))).mpr ⟨S, s18⟩
  -- 20. restate D3, 19
  have s20 : j + 1 ∣ A - (∏ i ∈ Finset.Icc (1 : ℤ) n, ((0 - i) ^ (j + 1).toNat : ℤ)) := by exact s19
  -- 21. proof
  have s21 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → (∃ N : ℤ, abs (((j : ℝ) + 1) * (N : ℝ) - Real.exp (k : ℝ) * (A : ℝ)) ≤ (n : ℝ) * Real.exp (n : ℝ) * (n : ℝ) ^ n.toNat * (((n : ℝ) ^ (n + 1).toNat) ^ j.toNat / (LeanBridges.Counting.factorial j : ℝ))) := by
    intro k hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 21.1. lem:product-with-a-root
    have s21_1 : ∀ m : ℤ, 0 ≤ m → k ≤ m → (∃ g : ℝ → ℝ, Set.MapsTo g (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (((∃ m : ℤ, (m : ℝ) = g 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * g x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) ∧ (∀ x : ℝ, (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) = x ^ p.toNat * g x))) := by exact (Parley.Proofs.Wiedijk.ETranscendental.ProductWithARoot.product_with_a_root (p := p) (le_of_lt hD3_pos) (k := k) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hK2).1))
    -- 21.2. instantiate m := n in line 21.1
    have s21_2 : k ≤ n → (∃ g : ℝ → ℝ, Set.MapsTo g (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (((∃ m : ℤ, (m : ℝ) = g 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * g x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) ∧ (∀ x : ℝ, (∏ i ∈ Finset.Icc (1 : ℤ) n, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) = x ^ p.toNat * g x))) := by exact (s21_1 n (le_of_lt hH1))
    -- 21.3. mun:modus-ponens P := k ≤ n, from K2, 21.2
    have s21_3 : ∃ g : ℝ → ℝ, Set.MapsTo g (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (((∃ m : ℤ, (m : ℝ) = g 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * g x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) ∧ (∀ x : ℝ, (∏ i ∈ Finset.Icc (1 : ℤ) n, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) = x ^ p.toNat * g x)) := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := k ≤ n) (Q := ∃ g : ℝ → ℝ, Set.MapsTo g (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (((∃ m : ℤ, (m : ℝ) = g 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * g x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) ∧ (∀ x : ℝ, (∏ i ∈ Finset.Icc (1 : ℤ) n, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) = x ^ p.toNat * g x))) s21_2 (Finset.mem_Icc.mp hK2).2)
    -- 21.4. obtain G from line 21.3
    obtain ⟨G, _, ⟨s21_4a, s21_4b⟩⟩ := s21_3
    set! b : ℝ → ℝ := fun x : ℝ => (x - -(k : ℝ)) ^ j.toNat * G x with hD8
    -- 21.5. membership, from D8, 21.4
    -- 21.6. mun:function-into, from 21.5
    -- 21.7. D8
    have s21_7 : ∀ x : ℝ, b x = (x - -(k : ℝ)) ^ j.toNat * G x := by simp (disch := omega) only [hD8, implies_true]
    -- 21.8. lem:times-power g := G, r := −k, from 21.4
    have s21_8 : ∀ j : ℤ, 0 ≤ j → (∀ s : ℝ → ℝ, Set.MapsTo s (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, s x = (x - -(k : ℝ)) ^ j.toNat * G x) → (∃ m : ℤ, (m : ℝ) = s 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * s x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * s 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) := by intro j h_j s h_s; exact_mod_cast (Parley.Proofs.Wiedijk.ETranscendental.TimesPower.times_power (g := G) s21_4a (r := -k)) j h_j s h_s
    -- 21.9. instantiate j := j, s := b in line 21.8, from 21.6, 21.7
    have s21_9 : (∃ m : ℤ, (m : ℝ) = b 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * b x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * b 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))))) := by exact (s21_8 j (le_of_lt hH2) b (Set.mapsTo_univ _ _) s21_7)
    set! g : ℝ → ℝ := fun x : ℝ => f (x + (k : ℝ)) with hD9
    -- 21.10. membership, from D9, 12
    -- 21.11. mun:function-into, from 21.10
    -- 21.12. D9
    have s21_12 : ∀ x : ℝ, g x = f (x + (k : ℝ)) := by simp (disch := omega) only [hD9, implies_true]
    -- 21.13. proof
    have s21_13 : ∀ x : ℝ, g x = x ^ p.toNat * b x := by
      intro x
      -- 21.13.1. D5
      have s21_13_1 : h (x + (k : ℝ)) = (∏ i ∈ Finset.Icc (1 : ℤ) n, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) := by simp (disch := omega) only [hD5]; push_cast; norm_num
      -- 21.13.2. algebra
      have s21_13_2 : x + (k : ℝ) = x - -(k : ℝ) := by ring1
      -- 21.13.3. calculation
      calc g x = f (x + (k : ℝ)) := by simp (disch := omega) only [hD9]
        _ = (x + (k : ℝ)) ^ j.toNat * h (x + (k : ℝ)) := by simp (disch := omega) only [hD6]
        _ = (x + (k : ℝ)) ^ j.toNat * (∏ i ∈ Finset.Icc (1 : ℤ) n, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) := congrArg (fun t : ℝ => (x + (k : ℝ)) ^ j.toNat * t) s21_13_1
        _ = (x + (k : ℝ)) ^ j.toNat * (x ^ p.toNat * G x) := congrArg (fun t : ℝ => (x + (k : ℝ)) ^ j.toNat * t) (s21_4b x)
        _ = (x - -(k : ℝ)) ^ j.toNat * (x ^ p.toNat * G x) := congrArg (fun t : ℝ => t ^ j.toNat * (x ^ p.toNat * G x)) s21_13_2
        _ = x ^ p.toNat * b x := by
            simp only [hD8] at ⊢
            push_cast at ⊢
            ring1
    -- 21.14. D2, from 21.9
    have s21_14 : (∃ m : ℤ, (m : ℝ) = b 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ s : ℝ → ℝ, Set.MapsTo s (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, s x = x ^ q.toNat * b x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * b 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(s x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))))) := ⟨s21_9.1, s21_9.2⟩
    -- 21.15. restate 21.14
    have s21_15 : ∀ q : ℤ, 0 ≤ q → (∀ s : ℝ → ℝ, Set.MapsTo s (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, s x = x ^ q.toNat * b x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * b 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(s x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))) := by exact s21_14.2
    -- 21.16. instantiate q := p, s := g in line 21.15, from 21.11, 21.13
    have s21_16 : ∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial p : ℝ) * b 0 + (LeanBridges.Counting.factorial (p + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(g x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by exact (s21_15 p (le_of_lt hD3_pos) g (Set.mapsTo_univ _ _) s21_13)
    -- 21.17. obtain T from line 21.16
    obtain ⟨T, s21_17⟩ := s21_16
    have hD10_kind : ∃ m : ℤ, (m : ℝ) = b 0 + ((p : ℝ) + 1) * (T : ℝ) := by (exact ⟨(Classical.choose s21_14.1 : ℤ) + (p + 1) * T, by (push_cast; simp only [Classical.choose_spec s21_14.1])⟩)
    obtain ⟨N, hD10⟩ := hD10_kind
    -- 21.18. def:factorial n := p
    have s21_18 : (LeanBridges.Counting.factorial (p + 1) : ℤ) = (LeanBridges.Counting.factorial p : ℤ) * (p + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := p) (le_of_lt hD3_pos))
    -- 21.19. calculation
    have s21_19 : (LeanBridges.Counting.factorial p : ℝ) * b 0 + (LeanBridges.Counting.factorial p : ℝ) * ((p : ℝ) + 1) * (T : ℝ) = (c : ℝ) * ((p : ℝ) * (N : ℝ)) := by
      calc (LeanBridges.Counting.factorial p : ℝ) * b 0 + (LeanBridges.Counting.factorial p : ℝ) * ((p : ℝ) + 1) * (T : ℝ) = (LeanBridges.Counting.factorial p : ℝ) * (N : ℝ) := by
            simp only [hD10] at ⊢
            push_cast at ⊢
            ring1
        _ = (c : ℝ) * (p : ℝ) * (N : ℝ) := by
            have e_w : (LeanBridges.Counting.factorial p : ℝ) = (c : ℝ) * (p : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s3; push_cast at hyp ⊢; linear_combination hyp
            exact congrArg (fun t : ℝ => t * (N : ℝ)) e_w
        _ = (c : ℝ) * ((p : ℝ) * (N : ℝ)) := by ring1
    -- 21.20. substitute
    have s21_20 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (c : ℝ) * ((p : ℝ) * (N : ℝ)) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(g x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by
      have c1 : (LeanBridges.Counting.factorial (p + 1) : ℤ) = (LeanBridges.Counting.factorial p : ℤ) * (p + 1) := congrArg (fun t : ℤ => t) s21_18
      have row1 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial p : ℝ) * b 0 + (LeanBridges.Counting.factorial p : ℝ) * ((p : ℝ) + 1) * (T : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(g x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by
        have e_w : (LeanBridges.Counting.factorial (p + 1) : ℝ) = (LeanBridges.Counting.factorial p : ℝ) * ((p : ℝ) + 1) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) c1; push_cast at hyp ⊢; linear_combination hyp
        exact Eq.subst (motive := (fun t : ℝ => True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial p : ℝ) * b 0 + t * (T : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(g x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))) e_w s21_17
      have c2 : (LeanBridges.Counting.factorial p : ℝ) * b 0 + (LeanBridges.Counting.factorial p : ℝ) * ((p : ℝ) + 1) * (T : ℝ) = (c : ℝ) * ((p : ℝ) * (N : ℝ)) := congrArg (fun t : ℝ => t) s21_19
      have row2 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (c : ℝ) * ((p : ℝ) * (N : ℝ)) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(g x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by (have hyp := Eq.subst (motive := (fun t : ℝ => True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = t ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(g x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℤ, 0 < a ∧ (∀ n : ℤ, 0 < n → n ≥ a → abs (u (n : ℝ) - 0) < ε))))))) c2 row1; push_cast at hyp ⊢; exact_mod_cast hyp)
      exact row2
    -- 21.21. obtain ξ: lem:weighted-integral-shift L := c·A, M := c·(p·N), from 12, 17, 21.11, 21.12, 21.20
    obtain ⟨ξ, ⟨s21_21a, s21_21b⟩⟩ := (Parley.Proofs.Wiedijk.ETranscendental.WeightedIntegralShift.weighted_integral_shift (f := f) (g := g) (k := k) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hK2).1) s21_12 (L := (c : ℝ) * (A : ℝ)) (M := (c : ℝ) * ((p : ℝ) * (N : ℝ))) s17 s21_20)
    set! v : ℝ := (p : ℝ) * (N : ℝ) - Real.exp (k : ℝ) * (A : ℝ) with hD11
    set! V : ℝ := f ξ * Real.exp (-ξ) with hD12
    -- 21.22. calculation
    have s21_22 : Real.exp (k : ℝ) * Real.exp (-(k : ℝ)) = 1 := by
      calc Real.exp (k : ℝ) * Real.exp (-(k : ℝ)) = Real.exp ((k : ℝ) + -(k : ℝ)) := by
            have hI : Real.exp ((k : ℝ) + -(k : ℝ)) = Real.exp (k : ℝ) * Real.exp (-(k : ℝ)) := by (have hyp := ((Parley.Items.Stdlib.Logarithms.mun_exp_sum (a := (k : ℂ)) (b := -(k : ℂ)))); simp only [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_intCast, ← Complex.ofReal_neg] at hyp; exact_mod_cast hyp)
            exact hI.symm
        _ = Real.exp (0 : ℝ) := by rw [show Real.exp ((k : ℝ) + -(k : ℝ)) = Real.exp (0 : ℝ) by ring_nf]
        _ = 1 := by
            have hv1 : Real.exp (0 : ℝ) = 1 := by rw [Real.exp_zero]
            linear_combination hv1
    -- 21.23. substitute f(ξ)·exp(−ξ) = V (D12) into line 21.21
    have s21_23 : Real.exp (-(k : ℝ)) * ((c : ℝ) * ((p : ℝ) * (N : ℝ))) = (c : ℝ) * (A : ℝ) - (k : ℝ) * V := Eq.subst (motive := (fun t : ℝ => Real.exp (-(k : ℝ)) * ((c : ℝ) * ((p : ℝ) * (N : ℝ))) = (c : ℝ) * (A : ℝ) - (k : ℝ) * t)) hD12.symm s21_21b
    -- 21.24. calculation
    have s21_24 : (c : ℝ) * v = -((k : ℝ) * Real.exp (k : ℝ) * V) := by
      calc (c : ℝ) * v = (c : ℝ) * ((p : ℝ) * (N : ℝ)) - Real.exp (k : ℝ) * ((c : ℝ) * (A : ℝ)) := by
            simp only [hD11] at ⊢
            push_cast at ⊢
            ring1
        _ = Real.exp (k : ℝ) * Real.exp (-(k : ℝ)) * ((c : ℝ) * ((p : ℝ) * (N : ℝ))) - Real.exp (k : ℝ) * ((c : ℝ) * (A : ℝ)) := by linear_combination (-((N : ℝ) * (c : ℝ) * (p : ℝ))) * s21_22
        _ = Real.exp (k : ℝ) * (Real.exp (-(k : ℝ)) * ((c : ℝ) * ((p : ℝ) * (N : ℝ)))) - Real.exp (k : ℝ) * ((c : ℝ) * (A : ℝ)) := by ring1
        _ = Real.exp (k : ℝ) * ((c : ℝ) * (A : ℝ) - (k : ℝ) * V) - Real.exp (k : ℝ) * ((c : ℝ) * (A : ℝ)) := congrArg (fun t : ℝ => Real.exp (k : ℝ) * t - Real.exp (k : ℝ) * ((c : ℝ) * (A : ℝ))) s21_23
        _ = -((k : ℝ) * Real.exp (k : ℝ) * V) := by ring1
    -- 21.25. mun:exp-positive x := k
    have s21_25 : Real.exp (k : ℝ) > 0 := by exact (Parley.Items.Stdlib.Logarithms.mun_exp_positive (x := (k : ℝ)))
    -- 21.26. inequalities
    have s21_26 : Real.exp (k : ℝ) ≥ 0 := by linarith only [s21_25]
    -- 21.27. thm:exp-increasing, from K2
    have s21_27 : Real.exp (k : ℝ) ≤ Real.exp (n : ℝ) := by exact (Parley.Stdlib.Exponential.ExpIncreasing.exp_increasing (a := (k : ℝ)) (b := (n : ℝ)) (by exact_mod_cast (Finset.mem_Icc.mp hK2).2))
    -- 21.28. inequalities, from H1
    have s21_28 : n ≥ 0 := by linarith only [hH1]
    -- 21.29. lem:product-at-most a := k, b := exp(k), c := n, d := exp(n), from K2, 21.26, 21.27, 21.28
    have s21_29 : (k : ℝ) * Real.exp (k : ℝ) ≤ (n : ℝ) * Real.exp (n : ℝ) := by exact (Parley.Proofs.Wiedijk.ETranscendental.ProductAtMost.product_at_most (a := (k : ℝ)) (b := Real.exp (k : ℝ)) (c := (n : ℝ)) (d := Real.exp (n : ℝ)) (by exact_mod_cast (Finset.mem_Icc.mp hK2).2) s21_27 s21_26 (by exact_mod_cast s21_28))
    -- 21.30. inequalities, from K2
    have s21_30 : k ≥ 0 := by linarith only [(Finset.mem_Icc.mp hK2).1]
    -- 21.31. mun:product-nonneg x := k, y := exp(k), from 21.26, 21.30
    have s21_31 : (k : ℝ) * Real.exp (k : ℝ) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := (k : ℝ)) (y := Real.exp (k : ℝ)) (by exact_mod_cast s21_30) s21_26)
    -- 21.32. def:abs x := k·exp(k), from 21.31
    have s21_32 : abs ((k : ℝ) * Real.exp (k : ℝ)) = (k : ℝ) * Real.exp (k : ℝ) := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := (k : ℝ) * Real.exp (k : ℝ))) s21_31
    -- 21.33. inequalities
    have s21_33 : 0 ≤ ξ := by linarith only [s21_21a.1]
    -- 21.34. transitivity, from 21.21, K2
    have s21_34 : ξ < (n : ℝ) := by exact lt_of_lt_of_le s21_21a.2 (show (k : ℝ) ≤ (n : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hK2).2)
    -- 21.35. inequalities
    have s21_35 : ξ ≤ (n : ℝ) := by linarith only [s21_34]
    -- 21.36. def:abs x := ξ, from 21.33
    have s21_36 : abs ξ = ξ := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := ξ)) s21_33
    -- 21.37. calculation
    have s21_37 : abs (ξ ^ j.toNat) ≤ (n : ℝ) ^ j.toNat := by
      calc abs (ξ ^ j.toNat) = abs ξ ^ j.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_abs_power (x := ξ) (n := j) (le_of_lt hH2))
        _ = ξ ^ j.toNat := congrArg (fun t : ℝ => t ^ j.toNat) s21_36
        _ ≤ (n : ℝ) ^ j.toNat := by exact (Parley.Proofs.Wiedijk.ETranscendental.PowerAtMost.power_at_most (x := ξ) (y := (n : ℝ)) (n := j) hH2 s21_33 s21_35)
    -- 21.38. lem:factors-at-most, from 21.33, 21.35
    have s21_38 : ∀ m : ℤ, 0 ≤ m → m ≤ n → abs (∏ i ∈ Finset.Icc (1 : ℤ) m, ((ξ - (i : ℝ)) ^ p.toNat : ℝ)) ≤ ((n : ℝ) ^ p.toNat) ^ m.toNat := by exact (Parley.Proofs.Wiedijk.ETranscendental.FactorsAtMost.factors_at_most (n := n) hH1 (p := p) hD3_pos (x := ξ) s21_33 s21_35)
    -- 21.39. instantiate m := n in line 21.38
    have s21_39 : n ≤ n → abs (∏ i ∈ Finset.Icc (1 : ℤ) n, ((ξ - (i : ℝ)) ^ p.toNat : ℝ)) ≤ ((n : ℝ) ^ p.toNat) ^ n.toNat := by exact (s21_38 n (le_of_lt hH1))
    -- 21.40. inequalities
    have s21_40 : n ≤ n := by linarith
    -- 21.41. mun:modus-ponens P := n ≤ n, from 21.39, 21.40
    have s21_41 : abs (∏ i ∈ Finset.Icc (1 : ℤ) n, ((ξ - (i : ℝ)) ^ p.toNat : ℝ)) ≤ ((n : ℝ) ^ p.toNat) ^ n.toNat := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := n ≤ n) (Q := abs (∏ i ∈ Finset.Icc (1 : ℤ) n, ((ξ - (i : ℝ)) ^ p.toNat : ℝ)) ≤ ((n : ℝ) ^ p.toNat) ^ n.toNat) s21_39 s21_40)
    -- 21.42. restate D5, 21.41
    have s21_42 : abs (h ξ) ≤ ((n : ℝ) ^ p.toNat) ^ n.toNat := by (have hyp := s21_41; simp only [hD5] at hyp ⊢; push_cast at hyp ⊢; simp only [add_zero] at hyp ⊢; exact hyp)
    -- 21.43. mun:abs-nonneg x := h(ξ), from 5
    have s21_43 : abs (h ξ) ≥ 0 := by
      have hI : abs (h ξ) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (h ξ : ℂ))))
      exact hI
    -- 21.44. mun:power-nat a := n, m := j
    have s21_44 : 0 < n ^ j.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := n) hH1 (m := j) (le_of_lt hH2))
    -- 21.45. inequalities, from 21.44
    have s21_45 : n ^ j.toNat ≥ 0 := by linarith only [s21_44]
    set! B : ℝ := (n : ℝ) ^ n.toNat * ((n : ℝ) ^ (n + 1).toNat) ^ j.toNat with hD13
    -- 21.46. lem:powers-rearranged
    have s21_46 : n ^ j.toNat * (n ^ (j + 1).toNat) ^ n.toNat = n ^ n.toNat * (n ^ (n + 1).toNat) ^ j.toNat := by exact (Parley.Proofs.Wiedijk.ETranscendental.PowersRearranged.powers_rearranged (n := n) hH1 (j := j) (le_of_lt hH2))
    -- 21.47. calculation
    have s21_47 : (n : ℝ) ^ j.toNat * ((n : ℝ) ^ p.toNat) ^ n.toNat = B := by
      calc (n : ℝ) ^ j.toNat * ((n : ℝ) ^ p.toNat) ^ n.toNat = (n : ℝ) ^ j.toNat * ((n : ℝ) ^ (j + 1).toNat) ^ n.toNat := by simp (disch := omega) only [hD3]
        _ = (n : ℝ) ^ n.toNat * ((n : ℝ) ^ (n + 1).toNat) ^ j.toNat := by exact_mod_cast s21_46
        _ = B := by simp (disch := omega) only [hD13]
    -- 21.48. calculation
    have s21_48 : abs (f ξ) ≤ B := by
      calc abs (f ξ) = abs (ξ ^ j.toNat * h ξ) := by simp (disch := omega) only [hD6]
        _ = abs (ξ ^ j.toNat) * abs (h ξ) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := ξ ^ j.toNat) (y := h ξ))
        _ ≤ (n : ℝ) ^ j.toNat * ((n : ℝ) ^ p.toNat) ^ n.toNat := by exact (Parley.Proofs.Wiedijk.ETranscendental.ProductAtMost.product_at_most (a := abs (ξ ^ j.toNat)) (b := abs (h ξ)) (c := (n : ℝ) ^ j.toNat) (d := ((n : ℝ) ^ p.toNat) ^ n.toNat) s21_37 s21_42 s21_43 (by exact_mod_cast s21_45))
        _ = B := s21_47
    -- 21.49. mun:exp-positive x := −ξ
    have s21_49 : Real.exp (-ξ) > 0 := by exact (Parley.Items.Stdlib.Logarithms.mun_exp_positive (x := -ξ))
    -- 21.50. inequalities
    have s21_50 : Real.exp (-ξ) ≥ 0 := by linarith only [s21_49]
    -- 21.51. def:abs x := exp(−ξ), from 21.50
    have s21_51 : abs (Real.exp (-ξ)) = Real.exp (-ξ) := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := Real.exp (-ξ))) s21_50
    -- 21.52. inequalities
    have s21_52 : -ξ ≤ 0 := by linarith only [s21_33]
    -- 21.53. calculation
    have s21_53 : abs (Real.exp (-ξ)) ≤ 1 := by
      calc abs (Real.exp (-ξ)) = Real.exp (-ξ) := s21_51
        _ ≤ Real.exp (0 : ℝ) := by exact (Parley.Stdlib.Exponential.ExpIncreasing.exp_increasing (a := -ξ) (b := (0 : ℝ)) s21_52)
        _ = 1 := by
            have hv1 : Real.exp (0 : ℝ) = 1 := by rw [Real.exp_zero]
            linear_combination hv1
    -- 21.54. mun:abs-nonneg x := exp(−ξ)
    have s21_54 : abs (Real.exp (-ξ)) ≥ 0 := by
      have hI : abs (Real.exp (-ξ)) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (Real.exp (-ξ) : ℂ))))
      exact hI
    -- 21.55. mun:abs-nonneg x := f(ξ), from 12
    have s21_55 : abs (f ξ) ≥ 0 := by
      have hI : abs (f ξ) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (f ξ : ℂ))))
      exact hI
    -- 21.56. transitivity, from 21.48, 21.55
    have s21_56 : B ≥ 0 := by exact le_trans s21_55 s21_48
    -- 21.57. calculation
    have s21_57 : abs V ≤ B := by
      calc abs V = abs (f ξ * Real.exp (-ξ)) := by simp (disch := omega) only [hD12]
        _ = abs (f ξ) * abs (Real.exp (-ξ)) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := f ξ) (y := Real.exp (-ξ)))
        _ ≤ B * 1 := by exact (Parley.Proofs.Wiedijk.ETranscendental.ProductAtMost.product_at_most (a := abs (f ξ)) (b := abs (Real.exp (-ξ))) (c := B) (d := (1 : ℝ)) s21_48 s21_53 s21_54 s21_56)
        _ = B := by
            refine (show B * 1 = B ↔ B = B by simp only [mul_one]).mpr ?_
            ring1
    -- 21.58. mun:abs-nonneg x := V
    have s21_58 : abs V ≥ 0 := by
      have hI : abs V ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (V : ℂ))))
      exact hI
    -- 21.59. transitivity, from 21.29, 21.31
    have s21_59 : (n : ℝ) * Real.exp (n : ℝ) ≥ 0 := by exact le_trans s21_31 s21_29
    -- 21.60. inequalities, from D4
    have s21_60 : c ≥ 0 := by linarith only [hD4_pos, hD4]
    -- 21.61. def:abs x := c, from 21.60
    have s21_61 : abs c = c := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := c)) s21_60
    -- 21.62. calculation
    have s21_62 : abs v * (c : ℝ) ≤ (n : ℝ) * Real.exp (n : ℝ) * B := by
      calc abs v * (c : ℝ) = abs (c : ℝ) * abs v := by
            have s21_61_w : abs (c : ℝ) = (c : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s21_61; push_cast at hyp; linear_combination hyp
            linear_combination (-abs v) * s21_61_w
        _ = abs ((c : ℝ) * v) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := (c : ℝ)) (y := v)).symm
        _ = abs (-((k : ℝ) * Real.exp (k : ℝ) * V)) := congrArg (fun t : ℝ => abs t) s21_24
        _ = abs ((k : ℝ) * Real.exp (k : ℝ) * V) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_negative (x := (k : ℝ) * Real.exp (k : ℝ) * V))
        _ = abs ((k : ℝ) * Real.exp (k : ℝ)) * abs V := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := (k : ℝ) * Real.exp (k : ℝ)) (y := V))
        _ = (k : ℝ) * Real.exp (k : ℝ) * abs V := congrArg (fun t : ℝ => t * abs V) s21_32
        _ ≤ (n : ℝ) * Real.exp (n : ℝ) * B := by exact (Parley.Proofs.Wiedijk.ETranscendental.ProductAtMost.product_at_most (a := (k : ℝ) * Real.exp (k : ℝ)) (b := abs V) (c := (n : ℝ) * Real.exp (n : ℝ)) (d := B) s21_29 s21_57 s21_58 s21_59)
    -- 21.63. calculation
    have s21_63 : abs v ≤ (n : ℝ) * Real.exp (n : ℝ) * (n : ℝ) ^ n.toNat * (((n : ℝ) ^ (n + 1).toNat) ^ j.toNat / (LeanBridges.Counting.factorial j : ℝ)) := by
      calc abs v = abs v * (c : ℝ) / (c : ℝ) := by have hz1 : (c : ℝ) ≠ 0 := (by positivity); field
        _ ≤ (n : ℝ) * Real.exp (n : ℝ) * B / (c : ℝ) := by exact (Parley.Items.Stdlib.Numbers.mun_divide_le (x := abs v * (c : ℝ)) (y := (n : ℝ) * Real.exp (n : ℝ) * B) (c := (c : ℝ)) s21_62 (by exact_mod_cast s1))
        _ = (n : ℝ) * Real.exp (n : ℝ) * ((n : ℝ) ^ n.toNat * ((n : ℝ) ^ (n + 1).toNat) ^ j.toNat) / (LeanBridges.Counting.factorial j : ℝ) := by simp only [hD4, hD13] at ⊢; push_cast at ⊢; rfl
        _ = (n : ℝ) * Real.exp (n : ℝ) * (n : ℝ) ^ n.toNat * (((n : ℝ) ^ (n + 1).toNat) ^ j.toNat / (LeanBridges.Counting.factorial j : ℝ)) := by have hz1 : (LeanBridges.Counting.factorial j : ℝ) ≠ 0 := (by positivity); field
    -- 21.64. restate D3, D11, 21.63
    have s21_64 : abs (((j : ℝ) + 1) * (N : ℝ) - Real.exp (k : ℝ) * (A : ℝ)) ≤ (n : ℝ) * Real.exp (n : ℝ) * (n : ℝ) ^ n.toNat * (((n : ℝ) ^ (n + 1).toNat) ^ j.toNat / (LeanBridges.Counting.factorial j : ℝ)) := by (have hyp := s21_63; simp only [hD3, hD11] at hyp ⊢; push_cast at hyp ⊢; exact hyp)
    -- 21.65. exhibit, from 21.64
    exact ⟨N, s21_64⟩
  -- 22. exhibit, from 20, 21
  exact ⟨A, ⟨s20, s21⟩⟩

end Parley.Proofs.Wiedijk.ETranscendental.IntegersNearThePowersOfE
