module

public import Counting
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Logarithms
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Items.Stdlib.Taylor
public import Parley.Proofs.Wiedijk.Taylor.Taylor
public import Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialAtCentre
public import Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialReal
public import Parley.Stdlib.Exponential.ExpIncreasing
public import Parley.Stdlib.Exponential.ExpNthDerivative
public import Parley.Stdlib.Numbers.AbsBounds

/-! Written from proofs/identities/exponential-series.proof by parley build lean. -/

public section

namespace Parley.Proofs.Identities.ExponentialSeries.ExpNearItsPolynomial

theorem exp_near_its_polynomial (x : ℝ) (n : ℤ) (hH2 : 0 ≤ n) :
    abs (Real.exp x - (∑ k ∈ Finset.Icc (0 : ℤ) n, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ))) ≤ Real.exp (abs x + 1) * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) := by
  set f : ℝ → ℝ := fun t : ℝ => Real.exp t with hD1
  set b : ℝ := abs x + 1 with hD2
  -- 1. D1
  have s1 : ∀ t : ℝ, f t = Real.exp t := by simp (disch := omega) only [hD1, implies_true]
  -- 2. mun:function-into
  -- 3. mun:subset-self X := ℝ
  have s3 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 4. thm:exp-nth-derivative, from 1, 2
  have s4 : ∀ k : ℤ, 0 ≤ k → (∀ t : ℝ, t ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2 ∧ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 t = Real.exp t) := by exact (Parley.Stdlib.Exponential.ExpNthDerivative.exp_nth_derivative (f := f) s1)
  -- 5. mun:abs-nonneg
  have s5 : abs x ≥ 0 := by
    have hI : abs x ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (x : ℂ))))
    exact hI
  -- 6. inequalities, from D2, 5
  have s6 : 0 < b := by linarith only [s5, hD2]
  -- 7. inequalities
  have s7 : -b < 0 := by linarith only [s6]
  -- 8. def:open-interval, from 6, 7
  have s8 : (0 : ℝ) ∈ (Set.Ioo (-b) b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := (0 : ℝ)) (a := -b) (b := b))).mpr ⟨⟨by trivial, s7⟩, s6⟩
  -- 9. mun:abs-bounds
  have s9a : x ≤ abs x := by exact (Parley.Stdlib.Numbers.AbsBounds.abs_bounds (x := x)).1
  have s9b : -x ≤ abs x := by exact (Parley.Stdlib.Numbers.AbsBounds.abs_bounds (x := x)).2
  -- 10. inequalities, from D2
  have s10 : abs x < b := by linarith only [hD2]
  -- 11. transitivity, from 9, 10
  have s11 : x < b := by exact lt_of_le_of_lt s9a s10
  -- 12. transitivity, from 9, 10
  have s12 : -x < b := by exact lt_of_le_of_lt s9b s10
  -- 13. inequalities
  have s13 : -b < x := by linarith only [s12]
  -- 14. def:open-interval, from 11, 13
  have s14 : x ∈ (Set.Ioo (-b) b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := -b) (b := b))).mpr ⟨⟨by trivial, s13⟩, s11⟩
  -- 15. proof
  have s15 : ∀ s ∈ (Set.Ioo (-b) b : Set ℝ), s ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (n + 1)).2 := by
    intro s hK1
    -- 15.1. instantiate k := n + 1, t := s in line 4
    have s15_1a : s ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (n + 1)).2 := by exact (s4 (n + 1) (add_nonneg (hH2) (by norm_num)) s).1
    have s15_1b : (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (n + 1)).1 s = Real.exp s := by exact (s4 (n + 1) (add_nonneg (hH2) (by norm_num)) s).2
    -- 15.2. restate 15.1
    exact s15_1a
  -- 16. def:subset, from 15
  have s16 : (Set.Ioo (-b) b : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (n + 1)).2 := ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Ioo (-b) b : Set ℝ)) (Y := (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (n + 1)).2))).mpr s15
  -- 17. instantiate k := n, t := 0 in line 4
  have s17a : (0 : ℝ) ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) n).2 := by exact (s4 n hH2 (0 : ℝ)).1
  have s17b : (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) n).1 0 = Real.exp (0 : ℝ) := by exact (s4 n hH2 (0 : ℝ)).2
  -- 18. thm:taylor-polynomial-real c := 0, from 2, 3, 17
  set P : ℝ → ℝ := (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat : ℝ)) with hD3
  -- 19. substitute P = the Taylor polynomial of f of degree n at 0 (D3) into line 18
  -- 20. def:taylor-polynomial, from 17
  have s20 : (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat : ℝ)) = (fun t : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (t - 0) ^ k.toNat : ℝ)) := rfl
  -- 21. substitute line 20
  have s21 : (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat : ℝ)) := rfl
  -- 22. restate 21
  have s22 : (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat : ℝ)) := by
    refine (show (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat : ℝ)) ↔ (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * x ^ k.toNat : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * x ^ k.toNat : ℝ)) by simp only [sub_zero]).mpr ?_
    simpa only [sub_zero, Int.cast_zero] using s21
  -- 23. substitute P = the Taylor polynomial of f of degree n at 0 (D3) into line 22
  have s23 : P x = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat : ℝ)) := Eq.subst (motive := (fun t : ℝ → ℝ => t x = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat : ℝ)))) hD3.symm s22
  -- 24. real arithmetic
  have s24 : Real.exp (0 : ℝ) = 1 := by
    have hv1 : Real.exp (0 : ℝ) = 1 := by rw [Real.exp_zero]
    linear_combination hv1
  -- 25. proof
  have s25 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat = x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) := by
    intro k hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 25.1. instantiate k := k, t := 0 in line 4
    have s25_1a : (0 : ℝ) ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2 := by exact (s4 k (le_trans (by norm_num) (Finset.mem_Icc.mp hK2).1) (0 : ℝ)).1
    have s25_1b : (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 = Real.exp (0 : ℝ) := by exact (s4 k (le_trans (by norm_num) (Finset.mem_Icc.mp hK2).1) (0 : ℝ)).2
    -- 25.2. calculation
    calc (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat = Real.exp (0 : ℝ) / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat := congrArg (fun t : ℝ => t / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat) s25_1b
      _ = 1 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat := congrArg (fun t : ℝ => t / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat) s24
      _ = x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) := by
          refine (show 1 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat = x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) ↔ 1 / (LeanBridges.Counting.factorial k : ℝ) * x ^ k.toNat = x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) by simp only [sub_zero]).mpr ?_
          have hz1 : (LeanBridges.Counting.factorial k : ℝ) ≠ 0 := (by exact_mod_cast (LeanBridges.Counting.factorial_nat (k) (le_trans (by norm_num) (Finset.mem_Icc.mp hK2).1)).ne'); field
  -- 26. proof
  -- what this block shows, Lean's types give
  -- 27. calculation
  have s27 : P x = (∑ k ∈ Finset.Icc (0 : ℤ) n, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ)) := by
    calc P x = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat : ℝ)) := s23
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 0 / (LeanBridges.Counting.factorial k : ℝ) * (x - 0) ^ k.toNat)) (u := (fun k : ℤ => x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ))) (a := (0 : ℤ)) (b := n) s25)
  -- 28. mun:power-nonneg a := |x|, m := n + 1, from 5
  have s28 : abs x ^ (n + 1).toNat ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_power_nonneg (a := abs x) (m := n + 1) (add_nonneg (hH2) (by norm_num)) s5)
  -- 29. mun:factorial-nat n := n + 1
  have s29 : 0 < (LeanBridges.Counting.factorial (n + 1) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := n + 1) (add_nonneg (hH2) (by norm_num)))
  -- 30. inequalities, from 29
  have s30 : (LeanBridges.Counting.factorial (n + 1) : ℤ) > 0 := by linarith only [s29]
  -- 31. mun:quotient-nonneg x := |x|ⁿ⁺¹, y := (n + 1)!, from 28, 30
  have s31 : abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_nonneg (x := abs x ^ (n + 1).toNat) (y := (LeanBridges.Counting.factorial (n + 1) : ℝ)) s28 (by exact_mod_cast s30))
  -- 32. mun:exp-positive x := b
  have s32 : Real.exp b > 0 := by exact (Parley.Items.Stdlib.Logarithms.mun_exp_positive (x := b))
  -- 33. inequalities
  have s33 : Real.exp b ≥ 0 := by linarith only [s32]
  -- 34. mun:product-nonneg x := exp(b), y := |x|ⁿ⁺¹/(n + 1)!, from 31, 33
  have s34 : Real.exp b * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := Real.exp b) (y := abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) s33 s31)
  -- 35. D1
  have s35 : f x = Real.exp x := by simp (disch := omega) only [hD1]
  -- 36. axi:excluded-middle P := x = 0
  have s36 : x = 0 ∨ x ≠ 0 := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := x = 0))
  -- 37. cases, from 36
  have s37 : abs (Real.exp x - P x) ≤ Real.exp b * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) := by
    rcases s36 with hC1 | hC2
    · skip
      -- 37.1. thm:taylor-polynomial-at-centre c := 0, from D3, 2, 3, 17, 19
      have s37_1 : P 0 = f 0 := by exact (Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialAtCentre.taylor_polynomial_at_centre (D := (Set.univ : Set ℝ)) s3 (f := f) (Set.mapsTo_univ _ _) (n := n) hH2 (c := (0 : ℝ)) s17a (P := P) (by rw [hD3]))
      -- 37.2. substitute x = 0 (C1) into line 37.1
      have s37_2 : P x = f x := Eq.subst (motive := (fun t : ℝ => P t = f t)) hC1.symm s37_1
      -- 37.3. algebra
      have s37_3 : Real.exp x - Real.exp x = 0 := by ring1
      -- 37.4. calculation
      calc abs (Real.exp x - P x) = abs (Real.exp x - f x) := congrArg (fun t : ℝ => abs (Real.exp x - t)) s37_2
        _ = abs (Real.exp x - Real.exp x) := congrArg (fun t : ℝ => abs (Real.exp x - t)) s35
        _ = abs 0 := congrArg (fun t : ℝ => abs t) s37_3
        _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
        _ ≤ Real.exp b * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) := s34
    · skip
      -- 37.5. thm:taylor D := ℝ, a := −b, c := 0, from C2, D3, 2, 3, 8, 14, 16, 19
      have s37_5 : ∃ ξ ∈ (Set.Ioo (-b) b : Set ℝ), (0 < ξ ∧ ξ < x ∨ x < ξ ∧ ξ < 0) ∧ f x = P x + (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (n + 1)).1 ξ / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - 0) ^ (n + 1).toNat := by exact (Parley.Proofs.Wiedijk.Taylor.Taylor.taylor (D := (Set.univ : Set ℝ)) s3 (f := f) (Set.mapsTo_univ _ _) (n := n) hH2 (a := -b) (b := b) s16 (c := (0 : ℝ)) s8 (x := x) s14 hC2 (P := P) (by rw [hD3]))
      -- 37.6. obtain ξ from line 37.5
      obtain ⟨ξ, s37_6a, ⟨s37_6b, s37_6c⟩⟩ := s37_5
      -- 37.7. def:open-interval x := ξ, from 37.6
      have s37_7 : (True ∧ -b < ξ) ∧ ξ < b := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := -b) (b := b))).mp s37_6a).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := -b) (b := b))).mp s37_6a).2⟩
      -- 37.8. inequalities
      have s37_8 : ξ ≤ b := by linarith only [s37_7.2]
      -- 37.9. thm:exp-increasing a := ξ, from 37.8
      have s37_9 : Real.exp ξ ≤ Real.exp b := by exact (Parley.Stdlib.Exponential.ExpIncreasing.exp_increasing (a := ξ) (b := b) s37_8)
      -- 37.10. instantiate k := n + 1, t := ξ in line 4
      have s37_10a : ξ ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (n + 1)).2 := by exact (s4 (n + 1) (add_nonneg (hH2) (by norm_num)) ξ).1
      have s37_10b : (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (n + 1)).1 ξ = Real.exp ξ := by exact (s4 (n + 1) (add_nonneg (hH2) (by norm_num)) ξ).2
      -- 37.11. calculation
      have s37_11 : Real.exp x = P x + Real.exp ξ / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - 0) ^ (n + 1).toNat := by
        calc Real.exp x = f x := s35.symm
          _ = P x + (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (n + 1)).1 ξ / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - 0) ^ (n + 1).toNat := s37_6c
          _ = P x + Real.exp ξ / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - 0) ^ (n + 1).toNat := congrArg (fun t : ℝ => P x + t / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - 0) ^ (n + 1).toNat) s37_10b
      -- 37.12. algebra, from 37.11
      have s37_12 : Real.exp x - P x = Real.exp ξ * (x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) := by have hz1 : (LeanBridges.Counting.factorial (n + 1) : ℝ) ≠ 0 := (by positivity); linear_combination (norm := (field)) s37_11
      -- 37.13. mun:exp-positive x := ξ
      have s37_13 : Real.exp ξ > 0 := by exact (Parley.Items.Stdlib.Logarithms.mun_exp_positive (x := ξ))
      -- 37.14. inequalities
      have s37_14 : Real.exp ξ ≥ 0 := by linarith only [s37_13]
      -- 37.15. def:abs x := exp(ξ), from 37.14
      have s37_15 : abs (Real.exp ξ) = Real.exp ξ := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := Real.exp ξ)) s37_14
      -- 37.16. inequalities
      have s37_16 : (LeanBridges.Counting.factorial (n + 1) : ℤ) ≥ 0 := by linarith only [s30]
      -- 37.17. def:abs x := (n + 1)!, from 37.16
      have s37_17 : abs (LeanBridges.Counting.factorial (n + 1) : ℤ) = (LeanBridges.Counting.factorial (n + 1) : ℤ) := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := (LeanBridges.Counting.factorial (n + 1) : ℤ))) s37_16
      -- 37.18. inequalities
      have s37_18 : (LeanBridges.Counting.factorial (n + 1) : ℤ) ≠ 0 := ne_of_gt (by linarith only [s30])
      -- 37.19. substitute |(n + 1)!| = (n + 1)! (line 37.17) into line 37.18
      have s37_19 : abs (LeanBridges.Counting.factorial (n + 1) : ℤ) ≠ 0 := Eq.subst (motive := (fun t : ℤ => t ≠ 0)) s37_17.symm s37_18
      -- 37.20. mun:abs-power n := n + 1
      have s37_20 : abs (x ^ (n + 1).toNat) = abs x ^ (n + 1).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_abs_power (x := x) (n := n + 1) (add_nonneg (hH2) (by norm_num)))
      -- 37.21. calculation
      have r289_1 : abs (LeanBridges.Counting.factorial (n + 1) : ℤ) ≠ 0 := by exact s37_19
      have s37_21 : abs (x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) = abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ) := by
        calc abs (x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) = abs (x ^ (n + 1).toNat) / abs (LeanBridges.Counting.factorial (n + 1) : ℝ) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_quotient (x := x ^ (n + 1).toNat) (y := (LeanBridges.Counting.factorial (n + 1) : ℝ)) (by exact_mod_cast s37_18))
          _ = abs x ^ (n + 1).toNat / abs (LeanBridges.Counting.factorial (n + 1) : ℝ) := congrArg (fun t : ℝ => t / abs (LeanBridges.Counting.factorial (n + 1) : ℝ)) s37_20
          _ = abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ) := by
              have e_w : abs (LeanBridges.Counting.factorial (n + 1) : ℝ) = (LeanBridges.Counting.factorial (n + 1) : ℝ) := by have h := congrArg (fun x : ℤ => (x : ℝ)) s37_17; push_cast at h ⊢; linear_combination h
              exact congrArg (fun t : ℝ => abs x ^ (n + 1).toNat / t) e_w
      -- 37.22. calculation
      calc abs (Real.exp x - P x) = abs (Real.exp ξ * (x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ))) := congrArg (fun t : ℝ => abs t) s37_12
        _ = abs (Real.exp ξ) * abs (x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := Real.exp ξ) (y := x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)))
        _ = Real.exp ξ * abs (x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) := congrArg (fun t : ℝ => t * abs (x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ))) s37_15
        _ = Real.exp ξ * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) := congrArg (fun t : ℝ => Real.exp ξ * t) s37_21
        _ ≤ Real.exp b * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := Real.exp ξ) (y := Real.exp b) (c := abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) s37_9 s31)
  -- 38. substitute
  have c1 : b = abs x + 1 := congrArg (fun t : ℝ => t) hD2
  have row1 : abs (Real.exp x - P x) ≤ Real.exp (abs x + 1) * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) := Eq.subst (motive := (fun t : ℝ => abs (Real.exp x - P x) ≤ Real.exp t * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)))) c1 s37
  have c2 : P x = (∑ k ∈ Finset.Icc (0 : ℤ) n, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ)) := congrArg (fun t : ℝ => t) s27
  have row2 : abs (Real.exp x - (∑ k ∈ Finset.Icc (0 : ℤ) n, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ))) ≤ Real.exp (abs x + 1) * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) := Eq.subst (motive := (fun t : ℝ => abs (Real.exp x - t) ≤ Real.exp (abs x + 1) * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)))) c2 row1
  exact row2

end Parley.Proofs.Identities.ExponentialSeries.ExpNearItsPolynomial
