module

public import Functions
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Parley.Proofs.Hammack.BinetFormula.PowerRecurrence

/-! Written from proofs/hammack/binet-formula.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.BinetFormula.BinetFormula

theorem binet_formula (n : ℤ) (hH1 : 0 < n) (F : ℤ → ℤ) (G : ℤ → ℤ) (hD1 : F 0 = (0 : ℤ) ∧ G 0 = (1 : ℤ) ∧ (∀ k : ℤ, 0 ≤ k → F (k + 1) = G k) ∧ (∀ k : ℤ, 0 ≤ k → G (k + 1) = F k + G k)) :
    (F n : ℝ) = (((1 + Real.sqrt (5 : ℝ)) / 2) ^ n.toNat - ((1 - Real.sqrt (5 : ℝ)) / 2) ^ n.toNat) / Real.sqrt (5 : ℝ) := by
  -- 1. real arithmetic
  have s1 : Real.sqrt (5 : ℝ) ≠ 0 := by
    have hr5 : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    intro hyp
    have h0 : (-5 : ℝ) = 0 := (show (-5 : ℝ) = 0 by linear_combination (-Real.sqrt (5 : ℝ)) * hyp + hr5)
    norm_num at h0
  set! φ : ℝ := (1 + Real.sqrt (5 : ℝ)) / 2 with hD2
  set! ψ : ℝ := (1 - Real.sqrt (5 : ℝ)) / 2 with hD3
  -- 2. calculation
  have s2 : φ ^ 2 = φ + 1 := by
    calc φ ^ 2 = ((1 + Real.sqrt (5 : ℝ)) / 2) ^ 2 := by simp (disch := omega) only [hD2]
      _ = (1 + Real.sqrt (5 : ℝ)) / 2 + 1 := by
          have hr5 : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
          linear_combination ((1 / 4 : ℝ)) * hr5
      _ = φ + 1 := by simp (disch := omega) only [hD2]
  -- 3. calculation
  have s3 : ψ ^ 2 = ψ + 1 := by
    calc ψ ^ 2 = ((1 - Real.sqrt (5 : ℝ)) / 2) ^ 2 := by simp (disch := omega) only [hD3]
      _ = (1 - Real.sqrt (5 : ℝ)) / 2 + 1 := by
          have hr5 : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
          linear_combination ((1 / 4 : ℝ)) * hr5
      _ = ψ + 1 := by simp (disch := omega) only [hD3]
  -- 4. induction on j starting at 0
  have r57_1 : Real.sqrt (5 : ℝ) ≠ 0 := by exact s1
  have s4 : ∀ j : ℤ, 0 ≤ j → (F j : ℝ) = (φ ^ j.toNat - ψ ^ j.toNat) / Real.sqrt (5 : ℝ) ∧ (G j : ℝ) = (φ ^ (j + 1).toNat - ψ ^ (j + 1).toNat) / Real.sqrt (5 : ℝ) := by
    intro j h_j
    replace h_j : 0 ≤ j := by omega
    induction j, h_j using LeanBridges.Functions.le_induction with
    | base =>
      -- 4.1. D1
      have s4_1 : F 0 = 0 := by have hyp := hD1.1; ring_nf at hyp ⊢; linarith
      -- 4.2. D1
      have s4_2 : G 0 = 1 := by have hyp := hD1.2.1; ring_nf at hyp ⊢; linarith
      -- 4.3. calculation
      have s4_3 : (F 0 : ℝ) = (φ ^ 0 - ψ ^ 0) / Real.sqrt (5 : ℝ) := by
        calc (F 0 : ℝ) = 0 := by exact_mod_cast s4_1
          _ = (φ ^ 0 - ψ ^ 0) / Real.sqrt (5 : ℝ) := by have hz1 : Real.sqrt (5 : ℝ) ≠ 0 := s1; field
      -- 4.4. calculation
      have r73_1 : Real.sqrt (5 : ℝ) ≠ 0 := by exact s1
      have s4_4 : (G 0 : ℝ) = (φ ^ (0 + 1) - ψ ^ (0 + 1)) / Real.sqrt (5 : ℝ) := by
        calc (G 0 : ℝ) = 1 := by exact_mod_cast s4_2
          _ = (((1 + Real.sqrt (5 : ℝ)) / 2) ^ (0 + 1) - ((1 - Real.sqrt (5 : ℝ)) / 2) ^ (0 + 1)) / Real.sqrt (5 : ℝ) := by
              have hr5 : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
              have hy1 : Real.sqrt (5 : ℝ) ≠ 0 := left_ne_zero_of_mul (show Real.sqrt (5 : ℝ) * -Real.sqrt (5 : ℝ) ≠ 0 by rw [(show Real.sqrt (5 : ℝ) * -Real.sqrt (5 : ℝ) = -5 by linear_combination (-1) * hr5)]; norm_num)
              have hv1 : (((1 + Real.sqrt (5 : ℝ)) / 2) ^ (0 + 1) - ((1 - Real.sqrt (5 : ℝ)) / 2) ^ (0 + 1)) / Real.sqrt (5 : ℝ) = 1 := by rw [div_eq_iff hy1]; ring1
              linear_combination (-1) * hv1
          _ = (φ ^ (0 + 1) - ((1 - Real.sqrt (5 : ℝ)) / 2) ^ (0 + 1)) / Real.sqrt (5 : ℝ) := by simp (disch := omega) only [hD2]
          _ = (φ ^ (0 + 1) - ψ ^ (0 + 1)) / Real.sqrt (5 : ℝ) := by simp (disch := omega) only [hD3]
      -- 4.5. join 4.3, 4.4
      have s4_5a : (F 0 : ℝ) = (φ ^ 0 - ψ ^ 0) / Real.sqrt (5 : ℝ) := s4_3
      have s4_5b : (G 0 : ℝ) = (φ ^ (0 + 1) - ψ ^ (0 + 1)) / Real.sqrt (5 : ℝ) := s4_4
      exact ⟨by simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s4_5a, by simpa only [Int.reduceAdd, Int.reduceToNat, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s4_5b⟩
    | succ j hK hIH =>
      -- 4.6. D1
      have s4_6 : F (j + 1) = G j := by have hyp := hD1.2.2.1 j hK; ring_nf at hyp ⊢; linarith
      -- 4.7. D1
      have s4_7 : G (j + 1) = F j + G j := by have hyp := hD1.2.2.2 j hK; ring_nf at hyp ⊢; linarith
      -- 4.8. substitute G(j) = (φʲ⁺¹ − ψʲ⁺¹)/√5 (IH) into line 4.6
      have r94_1 : Real.sqrt (5 : ℝ) ≠ 0 := by exact s1
      have s4_8 : (F (j + 1) : ℝ) = (φ ^ (j + 1).toNat - ψ ^ (j + 1).toNat) / Real.sqrt (5 : ℝ) := by
        have s4_6_w : (F (j + 1) : ℝ) = (G j : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s4_6; push_cast at hyp ⊢; linear_combination hyp
        exact Eq.subst (motive := (fun t : ℝ => (F (j + 1) : ℝ) = t)) hIH.2 s4_6_w
      -- 4.9. lem:power-recurrence x := φ, k := j, from 2
      have s4_9 : φ ^ (j + 1 + 1).toNat = φ ^ (j + 1).toNat + φ ^ j.toNat := by exact (Parley.Proofs.Hammack.BinetFormula.PowerRecurrence.power_recurrence (x := φ) s2 (k := j) hK)
      -- 4.10. lem:power-recurrence x := ψ, k := j, from 3
      have s4_10 : ψ ^ (j + 1 + 1).toNat = ψ ^ (j + 1).toNat + ψ ^ j.toNat := by exact (Parley.Proofs.Hammack.BinetFormula.PowerRecurrence.power_recurrence (x := ψ) s3 (k := j) hK)
      -- 4.11. calculation
      have r104_1 : Real.sqrt (5 : ℝ) ≠ 0 := by exact s1
      have s4_11 : (G (j + 1) : ℝ) = (φ ^ (j + 1 + 1).toNat - ψ ^ (j + 1 + 1).toNat) / Real.sqrt (5 : ℝ) := by
        calc (G (j + 1) : ℝ) = (F j : ℝ) + (G j : ℝ) := by exact_mod_cast s4_7
          _ = (φ ^ j.toNat - ψ ^ j.toNat) / Real.sqrt (5 : ℝ) + (G j : ℝ) := congrArg (fun t : ℝ => t + (G j : ℝ)) hIH.1
          _ = (φ ^ j.toNat - ψ ^ j.toNat) / Real.sqrt (5 : ℝ) + (φ ^ (j + 1).toNat - ψ ^ (j + 1).toNat) / Real.sqrt (5 : ℝ) := congrArg (fun t : ℝ => (φ ^ j.toNat - ψ ^ j.toNat) / Real.sqrt (5 : ℝ) + t) hIH.2
          _ = (φ ^ (j + 1 + 1).toNat - ψ ^ (j + 1 + 1).toNat) / Real.sqrt (5 : ℝ) := by have hz1 : Real.sqrt (5 : ℝ) ≠ 0 := r104_1; linear_combination (norm := (field)) ((-1) / ((Real.sqrt (5 : ℝ)))) * s4_9 + ((1) / ((Real.sqrt (5 : ℝ)))) * s4_10
      -- 4.12. join 4.8, 4.11
      have s4_12a : (F (j + 1) : ℝ) = (φ ^ (j + 1).toNat - ψ ^ (j + 1).toNat) / Real.sqrt (5 : ℝ) := s4_8
      have s4_12b : (G (j + 1) : ℝ) = (φ ^ (j + 1 + 1).toNat - ψ ^ (j + 1 + 1).toNat) / Real.sqrt (5 : ℝ) := s4_11
      exact ⟨s4_12a, s4_12b⟩
  -- 5. instantiate j := n in line 4
  have r115_1 : Real.sqrt (5 : ℝ) ≠ 0 := by exact s1
  have s5 : (F n : ℝ) = (φ ^ n.toNat - ψ ^ n.toNat) / Real.sqrt (5 : ℝ) ∧ (G n : ℝ) = (φ ^ (n + 1).toNat - ψ ^ (n + 1).toNat) / Real.sqrt (5 : ℝ) := by exact (s4 n (le_of_lt hH1))
  -- 6. calculation
  have r119_1 : Real.sqrt (5 : ℝ) ≠ 0 := by exact s1
  calc (F n : ℝ) = (φ ^ n.toNat - ψ ^ n.toNat) / Real.sqrt (5 : ℝ) := s5.1
    _ = (((1 + Real.sqrt (5 : ℝ)) / 2) ^ n.toNat - ψ ^ n.toNat) / Real.sqrt (5 : ℝ) := by simp (disch := omega) only [hD2]
    _ = (((1 + Real.sqrt (5 : ℝ)) / 2) ^ n.toNat - ((1 - Real.sqrt (5 : ℝ)) / 2) ^ n.toNat) / Real.sqrt (5 : ℝ) := by simp (disch := omega) only [hD3]

end Parley.Proofs.Hammack.BinetFormula.BinetFormula
