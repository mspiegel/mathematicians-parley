module

public import Polynomials
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Int.Defs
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
public import Mathlib.RingTheory.Algebraic.Defs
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
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Polynomials
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.ETranscendental.AllCoefficientsZero
public import Parley.Proofs.Wiedijk.ETranscendental.ExpPower

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.ETranscendental

theorem e_transcendental :
    Transcendental ℤ (Real.exp 1 : ℂ) := by
  -- 1. contradiction
  have s1 : ¬ IsAlgebraic ℤ (Real.exp 1 : ℂ) := by
    intro hS
    -- 1.1. obtain F: thm:algebraic-root α := e, from S
    obtain ⟨F, _, ⟨⟨s1_1c, s1_1a⟩, s1_1b⟩⟩ := (Parley.Items.Stdlib.Polynomials.thm_algebraic_root (α := (Real.exp 1 : ℂ)) hS)
    -- 1.2. def:integer-polynomial, from 1.1
    have s1_2 : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧ (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ)))) := s1_1c
    -- 1.3. obtain n, a from line 1.2
    obtain ⟨n, s1_3a, a, _, s1_3b⟩ := s1_2
    set! b : ℤ → ℤ := fun k : ℤ => @ite _ (k ≤ n) (Classical.propDecidable (k ≤ n)) (a k) 0 with hD3
    -- 1.4. proof
    -- what this block shows, Lean's types give
    -- 1.5. mun:function-into, from 1.4
    -- 1.6. proof
    have s1_6 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → b k = a k := by
      intro k hK2
      have hK2_bounds := Finset.mem_Icc.mp hK2
      -- 1.6.1. mun:range-bounds a := 0, b := n, from K2
      have s1_6_1 : k ≤ n := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := n) (k := k) hK2)
      -- 1.6.2. D3, from 1.6.1
      simp (disch := omega) only [hD3, ↓ite_eq_left s1_6_1]
    -- 1.7. proof
    have s1_7 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → (b k : ℝ) * Real.exp (k : ℝ) = (a k : ℝ) * Real.exp 1 ^ k.toNat := by
      intro k hK3
      have hK3_bounds := Finset.mem_Icc.mp hK3
      -- 1.7.1. lem:exp-power x := 1
      have s1_7_1 : ∀ m : ℤ, 0 ≤ m → Real.exp (1 : ℝ) ^ m.toNat = Real.exp ((m : ℝ) * 1) := by exact (Parley.Proofs.Wiedijk.ETranscendental.ExpPower.exp_power (x := (1 : ℝ)))
      -- 1.7.2. real arithmetic
      have s1_7_2 : Real.exp (1 : ℝ) = Real.exp 1 := by
        have hv1 : Real.exp (1 : ℝ) = Real.exp 1 := by rw []
        linear_combination hv1
      -- 1.7.3. calculation
      have s1_7_3 : Real.exp 1 ^ k.toNat = Real.exp (k : ℝ) := by
        calc Real.exp 1 ^ k.toNat = Real.exp (1 : ℝ) ^ k.toNat := congrArg (fun t : ℝ => t ^ k.toNat) s1_7_2.symm
          _ = Real.exp ((k : ℝ) * 1) := by exact (s1_7_1 k (le_trans (by norm_num) (Finset.mem_Icc.mp hK3).1))
          _ = Real.exp (k : ℝ) := by
              refine (show Real.exp ((k : ℝ) * 1) = Real.exp (k : ℝ) ↔ Real.exp (k : ℝ) = Real.exp (k : ℝ) by simp only [mul_one]).mpr ?_
              ring1
      -- 1.7.4. calculation
      calc (b k : ℝ) * Real.exp (k : ℝ) = (a k : ℝ) * Real.exp (k : ℝ) := by
            have e_w : (b k : ℝ) = (a k : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) (s1_6 k hK3); push_cast at hyp ⊢; linear_combination hyp
            exact congrArg (fun t : ℝ => t * Real.exp (k : ℝ)) e_w
        _ = (a k : ℝ) * Real.exp 1 ^ k.toNat := congrArg (fun t : ℝ => (a k : ℝ) * t) s1_7_3.symm
    -- 1.8. instantiate z := e in line 1.3
    have s1_8 : F (Real.exp 1 : ℂ) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * (Real.exp 1 : ℂ) ^ k.toNat : ℂ)) := by exact (s1_3b (Real.exp 1 : ℂ))
    -- 1.9. calculation
    have s1_9 : (∑ k ∈ Finset.Icc (0 : ℤ) n, ((b k : ℝ) * Real.exp (k : ℝ) : ℝ)) = 0 := by
      have hyp := by
        calc (∑ k ∈ Finset.Icc (0 : ℤ) n, ((b k : ℂ) * (Real.exp (k : ℝ) : ℂ) : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * (Real.exp 1 : ℂ) ^ k.toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => (b k : ℂ) * (Real.exp (k : ℝ) : ℂ))) (u := (fun k : ℤ => (a k : ℂ) * (Real.exp 1 : ℂ) ^ k.toNat)) (a := (0 : ℤ)) (b := n) (by intro k h_k; exact_mod_cast s1_7 k h_k))
          _ = F (Real.exp 1 : ℂ) := s1_8.symm
          _ = 0 := s1_1b
      exact_mod_cast hyp
    -- 1.10. lem:all-coefficients-zero
    have s1_10 : ∀ m : ℤ, 0 ≤ m → (∀ c : ℤ → ℤ, Set.MapsTo c {n : ℤ | 0 ≤ n} (Set.univ : Set ℤ) → (∑ k ∈ Finset.Icc (0 : ℤ) m, ((c k : ℝ) * Real.exp (k : ℝ) : ℝ)) = 0 → (∀ k : ℤ, k ∈ Finset.Icc 0 m → c k = 0)) := by exact Parley.Proofs.Wiedijk.ETranscendental.AllCoefficientsZero.all_coefficients_zero
    -- 1.11. instantiate m := n, c := b in line 1.10, from 1.5, 1.9
    have s1_11 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → b k = 0 := by exact (s1_10 n s1_3a b (Set.mapsTo_univ _ _) s1_9)
    have hD4_kind : 0 < (LeanBridges.Polynomials.degree F : ℤ) := by exact s1_1a
    set! N : ℤ := (LeanBridges.Polynomials.degree F : ℤ) with hD4
    have hD4_pos := hD4_kind
    -- 1.12. thm:roots-isolated α := e, from 1.1
    have s1_12 : ∃ δ : ℝ, δ > 0 ∧ (∀ r : ℝ, abs (Real.exp 1 - r) ≤ δ ∧ F (r : ℂ) = 0 → r = Real.exp 1) := by exact (Parley.Items.Stdlib.Polynomials.thm_roots_isolated (F := F) s1_1c (N := (LeanBridges.Polynomials.degree F : ℤ)) s1_1a rfl (α := Real.exp 1) s1_1b)
    -- 1.13. obtain δ from line 1.12
    obtain ⟨δ, ⟨s1_13a, s1_13b⟩⟩ := s1_12
    -- 1.14. proof
    have s1_14 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → (a k : ℝ) * (Real.exp 1 + δ) ^ k.toNat = 0 := by
      intro k hK4
      have hK4_bounds := Finset.mem_Icc.mp hK4
      -- 1.14.1. transitivity, from 1.6, 1.11
      have s1_14_1 : a k = 0 := by exact Eq.trans (s1_6 k hK4).symm (s1_11 k hK4)
      -- 1.14.2. algebra, from 1.14.1
      have s1_14_1_w : (a k : ℝ) = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s1_14_1; push_cast at hyp ⊢; linear_combination hyp
      linear_combination ((Real.exp 1 + δ) ^ k.toNat) * s1_14_1_w
    -- 1.15. calculation
    have r3021_1 : 0 ≤ n := by linarith only [s1_3a]
    have s1_15 : F ((Real.exp 1 : ℂ) + (δ : ℂ)) = 0 := by
      calc F ((Real.exp 1 : ℂ) + (δ : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * ((Real.exp 1 : ℂ) + (δ : ℂ)) ^ k.toNat : ℂ)) := by exact (s1_3b ((Real.exp 1 : ℂ) + (δ : ℂ)))
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, (0 : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => (a k : ℂ) * ((Real.exp 1 : ℂ) + (δ : ℂ)) ^ k.toNat)) (u := (fun k : ℤ => (0 : ℂ))) (a := (0 : ℤ)) (b := n) (by intro k h_k; exact_mod_cast s1_14 k h_k))
        _ = ((n : ℂ) - 0 + 1) * 0 := by
            have hI : (∑ k ∈ Finset.Icc (0 : ℤ) n, (0 : ℂ)) = ((n : ℂ) - 0 + 1) * 0 := by (have hyp := ((Parley.Items.Stdlib.Sums.mun_sum_constant (a := (0 : ℤ)) (b := n) r3021_1 (c := (0 : ℂ)))); push_cast at hyp ⊢; exact hyp)
            exact hI
        _ = 0 := by
            refine (show ((n : ℂ) - 0 + 1) * 0 = 0 ↔ ((n : ℂ) + 1) * 0 = 0 by simp only [sub_zero]).mpr ?_
            ring1
    -- 1.16. inequalities
    have s1_16 : δ ≥ 0 := by linarith only [s1_13a]
    -- 1.17. algebra
    have s1_17 : Real.exp 1 - (Real.exp 1 + δ) = -δ := by ring1
    -- 1.18. calculation
    have s1_18 : abs (Real.exp 1 - (Real.exp 1 + δ)) = δ := by
      calc abs (Real.exp 1 - (Real.exp 1 + δ)) = abs (-δ) := congrArg (fun t : ℝ => abs t) s1_17
        _ = abs δ := by exact (Parley.Items.Stdlib.Numbers.mun_abs_negative (x := δ))
        _ = δ := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := δ)) s1_16
    -- 1.19. inequalities
    have s1_19 : abs (Real.exp 1 - (Real.exp 1 + δ)) ≤ δ := by linarith only [s1_18]
    -- 1.20. instantiate r := e + δ in line 1.13, from 1.15, 1.19
    have s1_20 : Real.exp 1 + δ = Real.exp 1 := by exact (s1_13b (Real.exp 1 + δ) ⟨s1_19, by exact_mod_cast s1_15⟩)
    -- 1.21. algebra, from 1.20
    have s1_21 : δ = 0 := by linear_combination s1_20
    -- 1.22. inequalities
    have s1_22 : δ ≤ 0 := by linarith only [s1_21]
    -- 1.23. inequalities, from 1.22
    have s1_23 : ¬ δ > 0 := by linarith only [s1_22]
    exact s1_23 s1_13a
  -- 2. def:transcendental, from 1
  exact ((Parley.Items.Stdlib.Polynomials.def_transcendental (α := (Real.exp 1 : ℂ)))).mpr s1

end Parley.Proofs.Wiedijk.ETranscendental.ETranscendental
