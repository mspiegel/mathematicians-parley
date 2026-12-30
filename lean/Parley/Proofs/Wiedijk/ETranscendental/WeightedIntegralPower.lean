module

public import Counting
public import Functions
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Notation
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
public import Mathlib.Tactic.NormNum.NatFactorial
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Proofs.Wiedijk.ETranscendental
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.ETranscendental.PowerDecays
public import Parley.Proofs.Wiedijk.ETranscendental.PowerTimesExp
public import Parley.Stdlib.Derivatives.DerivativeCombination
public import Parley.Stdlib.Exponential.DerivativeExpMultiple
public import Parley.Stdlib.Sequences.LimitDifference
public import Parley.Stdlib.Sequences.LimitMultiple

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.WeightedIntegralPower

lemma weighted_integral_power :
    (∀ q : ℤ, 0 ≤ q → (∀ f : ℝ → ℝ, Set.MapsTo f (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, f x = x ^ q.toNat) → True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))) := by
  -- the theorem. induction on q starting at 0
  intro q h_q
  replace h_q : 0 ≤ q := by omega
  induction q, h_q using LeanBridges.Functions.le_induction with
  | base =>
    -- 1. proof
    have s1 : ∀ f : ℝ → ℝ, Set.MapsTo f (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, f x = x ^ 0) → True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by
      intro f hK1
      intro hA1
      set! u : ℝ → ℝ := fun x : ℝ => x ^ 0 * Real.exp (-x) with hD3
      -- 1.1. membership, from D3
      -- 1.2. mun:function-into, from 1.1
      -- 1.3. calculation
      have s1_3 : u 0 = (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) := by
        calc u 0 = 0 ^ 0 * Real.exp (-0 : ℝ) := by simp (disch := omega) only [hD3]
          _ = (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) := by
              have hv1 : Real.exp (-0 : ℝ) = 1 := by rw [congrArg Real.exp (show (-0 : ℝ) = 0 by ring1), Real.exp_zero]
              have hv2 : (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) = 1 := by norm_num [Nat.factorial]
              linear_combination hv1 + (-1) * hv2
      -- 1.4. algebra, from D3
      have s1_4 : ∀ x : ℝ, u x = Real.exp (-1 * x) := by
        intro x
        simp only [hD3] at ⊢
        rw [show Real.exp (-1 * x) = Real.exp (-x) by ring_nf]; ring1
      -- 1.5. mun:subset-self X := ℝ
      have s1_5 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
      -- 1.6. proof
      have s1_6 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)) := by
        intro x
        -- 1.6.1. mun:open-interval-real a := x − 1, b := x + 1
        have s1_6_1 : (Set.Ioo (x - 1) (x + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := x - 1) (b := x + 1))
        -- 1.6.2. thm:derivative-exp-multiple D := ℝ, h := u, s := −1, r := 1, from 1.4, 1.5, 1.6.1
        have s1_6_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -1 * Real.exp (-1 * x)) < ε)) := by exact (Parley.Stdlib.Exponential.DerivativeExpMultiple.derivative_exp_multiple (D := (Set.univ : Set ℝ)) s1_5 (h := u) (Set.mapsTo_univ _ _) (s := (-1 : ℝ)) (c := x) (r := (1 : ℝ)) (by norm_num) s1_6_1 (by simpa only [Set.mem_univ, forall_const] using s1_4))
        -- 1.6.3. instantiate x := x in A1
        have s1_6_3 : f x = x ^ 0 := by exact (hA1 x)
        -- 1.6.4. algebra, from 1.6.3
        have s1_6_4 : -1 * Real.exp (-1 * x) = -(f x * Real.exp (-x)) := by linear_combination (norm := (rw [show Real.exp (-1 * x) = Real.exp (-x) by ring_nf]; ring1)) (Real.exp (-x)) * s1_6_3
        -- 1.6.5. substitute (−1)·exp((−1)·x) = −(f(x)·exp(−x)) (line 1.6.4) into line 1.6.2
        exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - t) < ε)))) s1_6_4 s1_6_2
      -- 1.7. lem:power-decays q := 0
      have s1_7 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((a : ℝ) ^ 0 * Real.exp (-(a : ℝ)) - 0) < ε)) := by exact (Parley.Proofs.Wiedijk.ETranscendental.PowerDecays.power_decays (q := (0 : ℤ)) (by norm_num))
      -- 1.8. restate D3, 1.7
      have s1_8 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)) := by exact s1_7
      -- 1.9. exhibit, from 1.2, 1.3, 1.6, 1.8
      have s1_9 : ∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))) := ⟨u, Set.mapsTo_univ _ _, ⟨⟨s1_3, s1_6⟩, s1_8⟩⟩
      -- 1.10. D1 M := 0!, from 1.9
      exact ⟨by trivial, s1_9⟩
    simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s1
  | succ q hK hIH =>
    intro f hK3
    intro hA2
    set! g : ℝ → ℝ := fun x : ℝ => x ^ q.toNat with hD4
    -- 2. membership, from D4
    -- 3. mun:function-into, from 2
    -- 4. D4
    have s4 : ∀ x : ℝ, g x = x ^ q.toNat := by simp (disch := omega) only [hD4, implies_true]
    -- 5. instantiate f := g in IH, from 3, 4
    have s5 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(g x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by exact (hIH g (Set.mapsTo_univ _ _) s4)
    -- 6. D1 f := g, M := q!, from 5
    have s6 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(g x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := ⟨by trivial, s5.2⟩
    -- 7. obtain v from line 6
    obtain ⟨v, _, ⟨⟨s7a, s7b⟩, s7c⟩⟩ := s6.2
    set! R : ℝ → ℝ := fun x : ℝ => x ^ (q + 1).toNat * Real.exp (-x) with hD5
    -- 8. membership, from D5
    -- 9. mun:function-into, from 8
    -- 10. D5
    have s10 : ∀ x : ℝ, R x = x ^ (q + 1).toNat * Real.exp (-x) := by simp (disch := omega) only [hD5, implies_true]
    set! w : ℝ → ℝ := fun x : ℝ => ((q : ℝ) + 1) * v x - -1 * R x with hD6
    -- 11. membership, from D6, 7, 9
    -- 12. mun:function-into, from 11
    -- 13. D6
    have s13 : ∀ x : ℝ, w x = ((q : ℝ) + 1) * v x - -1 * R x := by simp (disch := omega) only [hD6, implies_true]
    -- 14. mun:subset-self X := ℝ
    have s14 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
    -- 15. proof
    have s15 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((w a - w x) / (a - x) - -(f x * Real.exp (-x))) < ε)) := by
      intro x
      set! A : ℝ := -(g x * Real.exp (-x)) with hD7
      set! B : ℝ := ((q : ℝ) + 1) * x ^ q.toNat * Real.exp (-x) - x ^ (q + 1).toNat * Real.exp (-x) with hD8
      -- 15.1. instantiate x := x in line 7, from D7
      have s15_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((v a - v x) / (a - x) - A) < ε)) := by exact (s7b x)
      -- 15.2. lem:power-times-exp h := R, from 10
      have s15_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((R a - R x) / (a - x) - (((q : ℝ) + 1) * x ^ q.toNat * Real.exp (-x) - x ^ (q + 1).toNat * Real.exp (-x))) < ε)) := by exact (Parley.Proofs.Wiedijk.ETranscendental.PowerTimesExp.power_times_exp (m := q) hK (h := R) s10 (c := x))
      -- 15.3. substitute (q + 1)·x^q·exp(−x) − x^(q + 1)·exp(−x) = B (D8) into line 15.2
      have s15_3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((R a - R x) / (a - x) - B) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((R a - R x) / (a - x) - t) < ε)))) hD8.symm s15_2
      -- 15.4. mun:derivative-combination D := ℝ, f := v, g := R, p := q + 1, q := −1, from 12, 13, 14, 15.1, 15.3
      have s15_4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((w a - w x) / (a - x) - (((q : ℝ) + 1) * A - -1 * B)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeCombination.derivative_combination (D := (Set.univ : Set ℝ)) s14 (f := v) (Set.mapsTo_univ _ _) (g := R) (Set.mapsTo_univ _ _) (h := w) (Set.mapsTo_univ _ _) (c := x) (Set.mem_univ _) (p := (q : ℝ) + 1) (q := (-1 : ℝ)) (L := A) (M := B) (by simpa only [Set.mem_univ, forall_const] using s13) s15_1 s15_3)
      -- 15.5. instantiate x := x in A2
      have s15_5 : f x = x ^ (q + 1).toNat := by exact (hA2 x)
      -- 15.6. calculation
      have s15_6 : ((q : ℝ) + 1) * A - -1 * B = -(f x * Real.exp (-x)) := by
        calc ((q : ℝ) + 1) * A - -1 * B = -(x ^ (q + 1).toNat * Real.exp (-x)) := by
              simp only [hD4, hD7, hD8] at ⊢
              push_cast at ⊢
              ring1
          _ = -(f x * Real.exp (-x)) := congrArg (fun t : ℝ => -(t * Real.exp (-x))) s15_5.symm
      -- 15.7. substitute (q + 1)·A − (−1)·B = −(f(x)·exp(−x)) (line 15.6) into line 15.4
      exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((w a - w x) / (a - x) - t) < ε)))) s15_6 s15_4
    -- 16. mun:zero-power n := q + 1
    have r620_1 : 0 < q + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := q) hK)
    have s16 : (0 ^ (q + 1).toNat : ℤ) = 0 := by exact (Parley.Items.Stdlib.Numbers.mun_zero_power (n := q + 1) r620_1)
    -- 17. calculation
    have s17 : R 0 = 0 := by
      calc R 0 = 0 ^ (q + 1).toNat * Real.exp (-0 : ℝ) := by simp (disch := omega) only [hD5]
        _ = 0 * Real.exp (-0 : ℝ) := by
            have e_w : (0 ^ (q + 1).toNat : ℝ) = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s16; push_cast at hyp ⊢; linear_combination hyp
            exact congrArg (fun t : ℝ => t * Real.exp (-0 : ℝ)) e_w
        _ = 0 := by
            have hv1 : Real.exp (-0 : ℝ) = 1 := by rw [congrArg Real.exp (show (-0 : ℝ) = 0 by ring1), Real.exp_zero]
            ring1
    -- 18. calculation
    have s18 : w 0 = (LeanBridges.Counting.factorial (q + 1) : ℝ) := by
      calc w 0 = ((q : ℝ) + 1) * v 0 - -1 * R 0 := by simp (disch := omega) only [hD6]
        _ = ((q : ℝ) + 1) * (LeanBridges.Counting.factorial q : ℝ) - -1 * R 0 := congrArg (fun t : ℝ => ((q : ℝ) + 1) * t - -1 * R 0) s7a
        _ = ((q : ℝ) + 1) * (LeanBridges.Counting.factorial q : ℝ) - -1 * 0 := congrArg (fun t : ℝ => ((q : ℝ) + 1) * (LeanBridges.Counting.factorial q : ℝ) - -1 * t) s17
        _ = (LeanBridges.Counting.factorial q : ℝ) * ((q : ℝ) + 1) := by ring1
        _ = (LeanBridges.Counting.factorial (q + 1) : ℝ) := by
            have hI : (LeanBridges.Counting.factorial (q + 1) : ℝ) = (LeanBridges.Counting.factorial q : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast ((Parley.Items.Stdlib.Counting.def_factorial_3 (n := q) hK))
            exact hI.symm
    -- 19. membership, from 7
    -- 20. mun:function-into, from 19
    -- 21. thm:limit-multiple a := (n ∈ ℕ ↦ v(n)), from 7, 20
    have s21 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (((q : ℝ) + 1) * v (a : ℝ) - ((q : ℝ) + 1) * 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitMultiple.limit_multiple (a := (fun n : ℤ => v (n : ℝ))) (c := (q : ℝ) + 1) (L := (0 : ℝ)) s7c)
    -- 22. lem:power-decays q := q + 1
    have s22 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((a : ℝ) ^ (q + 1).toNat * Real.exp (-(a : ℝ)) - 0) < ε)) := by exact (Parley.Proofs.Wiedijk.ETranscendental.PowerDecays.power_decays (q := q + 1) (add_nonneg (hK) (by norm_num)))
    -- 23. restate D5, 22
    have s23 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (R (n : ℝ) - 0) < ε)) := by exact s22
    -- 24. membership, from 9
    -- 25. mun:function-into, from 24
    -- 26. thm:limit-multiple a := (n ∈ ℕ ↦ R(n)), from 23, 25
    have s26 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (-1 * R (a : ℝ) - -1 * 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitMultiple.limit_multiple (a := (fun n : ℤ => R (n : ℝ))) (c := (-1 : ℝ)) (L := (0 : ℝ)) s23)
    -- 27. membership, from 7
    -- 28. membership, from 9
    -- 29. thm:limit-difference a := (n ∈ ℕ ↦ (q + 1)·v(n)), b := (n ∈ ℕ ↦ (−1)·R(n)), from 21, 26
    have s29 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (((q : ℝ) + 1) * v (a : ℝ) - -1 * R (a : ℝ) - (((q : ℝ) + 1) * 0 - -1 * 0)) < ε)) := by exact (Parley.Stdlib.Sequences.LimitDifference.limit_difference (a := (fun n : ℤ => ((q : ℝ) + 1) * v (n : ℝ))) (b := (fun n : ℤ => -1 * R (n : ℝ))) (L := ((q : ℝ) + 1) * 0) (M := (-1 * 0 : ℝ)) s21 s26)
    -- 30. substitute
    have s30 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (((q : ℝ) + 1) * v (a : ℝ) - -1 * R (a : ℝ) - 0) < ε)) := by
      have c1 : (q + 1) * 0 - -1 * 0 = 0 := by ring1
      have row1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (((q : ℝ) + 1) * v (a : ℝ) - -1 * R (a : ℝ) - 0) < ε)) := by
        have e_w : ((q : ℝ) + 1) * 0 - -1 * 0 = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) c1; push_cast at hyp; linear_combination hyp
        exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (((q : ℝ) + 1) * v (a : ℝ) - -1 * R (a : ℝ) - t) < ε)))) e_w s29
      exact row1
    -- 31. restate D6, 30
    have s31 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (w (n : ℝ) - 0) < ε)) := by exact s30
    -- 32. exhibit, from 12, 15, 18, 31
    have s32 : ∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial (q + 1) : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))) := ⟨w, Set.mapsTo_univ _ _, ⟨⟨s18, s15⟩, s31⟩⟩
    -- 33. D1 M := (q + 1)!, from 32
    exact ⟨by trivial, s32⟩

end Parley.Proofs.Wiedijk.ETranscendental.WeightedIntegralPower
