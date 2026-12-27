module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Hammack.ReciprocalSquareNoLimit.ShiftedSquarePositive

/-! Written from proofs/hammack/reciprocal-square-no-limit.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.ReciprocalSquareNoLimit.ReciprocalSquareNoLimit

theorem reciprocal_square_no_limit (f : ℝ → ℝ) (hH1 : Set.MapsTo f ((Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ)) (Set.univ : Set ℝ)) (hH2 : ∀ x ∈ (Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ), f x = 1 / (x ^ 2 - 2 * x + 1)) :
    ¬ (∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (1 - δ) (1 + δ) : Set ℝ) \ ({(1 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 1) ∧ abs (x - 1) < δ → abs (f x - L) < ε))) := by
  have r38_1 : ∀ x ∈ (Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ), x ^ 2 - 2 * x + 1 > 0 := by intro x h_x; (exact (Parley.Proofs.Hammack.ReciprocalSquareNoLimit.ShiftedSquarePositive.shifted_square_positive (x := x) h_x))
  -- the theorem. contradiction
  intro (hS : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (1 - δ) (1 + δ) : Set ℝ) \ ({(1 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 1) ∧ abs (x - 1) < δ → abs (f x - L) < ε)))
  -- 1. obtain L from S
  obtain ⟨L, s1⟩ := hS
  -- 2. def:limit a := 1, from 1
  have s2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (1 - δ) (1 + δ) : Set ℝ) \ ({(1 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 1) ∧ abs (x - 1) < δ → abs (f x - L) < ε)) := s1
  -- 3. instantiate ε := 1 in line 2
  have r51_1 : (0 : ℤ) < 1 := by norm_num
  have s3 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (1 - δ) (1 + δ) : Set ℝ) \ ({(1 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 1) ∧ abs (x - 1) < δ → abs (f x - L) < 1) := by exact (s2 (1 : ℝ) (by norm_num))
  -- 4. obtain p from line 3
  obtain ⟨p, ⟨⟨s4a, s4b⟩, s4c⟩⟩ := s3
  -- 5. inequalities
  have s5 : p ≠ 0 := ne_of_gt (by linarith only [s4a])
  -- 6. mun:reciprocal-positive x := p, from 4
  have s6 : 1 / p > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := p) s4a)
  -- 7. mun:max-real x := 1/p, y := L + 1
  have r66_1 : p > 0 := by exact s4a
  -- 8. obtain N: thm:archimedean-natural x := max(1/p, L + 1), from 7
  have r70_1 : p > 0 := by exact s4a
  obtain ⟨N, s8a, s8b⟩ := (Parley.Items.Stdlib.Numbers.thm_archimedean_natural (x := max (1 / p) (L + 1)))
  -- 9. mun:le-max x := 1/p, y := L + 1
  have r74_1 : p > 0 := by exact s4a
  have s9 : 1 / p ≤ max (1 / p) (L + 1) := by exact (Parley.Items.Stdlib.Numbers.mun_le_max_1 (x := 1 / p) (y := L + 1))
  -- 10. mun:le-max x := 1/p, y := L + 1
  have r78_1 : p > 0 := by exact s4a
  have s10 : L + 1 ≤ max (1 / p) (L + 1) := by exact (Parley.Items.Stdlib.Numbers.mun_le_max_2 (x := 1 / p) (y := L + 1))
  -- 11. transitivity, from 9, 8
  have r82_1 : p ≠ 0 := by exact s5
  have s11 : 1 / p < (N : ℝ) := by exact lt_of_le_of_lt s9 s8b
  -- 12. transitivity, from 10, 8
  have s12 : L + 1 < (N : ℝ) := by exact lt_of_le_of_lt s10 s8b
  -- 13. inequalities, from 8
  have s13 : N > 0 := by linarith only [s8a]
  -- 14. mun:reciprocal-positive x := N, from 13
  have s14 : 1 / (N : ℚ) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := (N : ℚ)) (by exact_mod_cast s13))
  -- 15. inequalities
  have s15 : 1 + 1 / (N : ℚ) ≠ 1 := ne_of_gt (by linarith only [s14])
  -- 16. mun:remove-member u := 1 + 1/N, from 15
  have s16 : 1 + 1 / (N : ℝ) ∈ (Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ) := ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (1 : ℝ)) (u := 1 + 1 / (N : ℝ)))).mpr ⟨Set.mem_univ _, (show ¬ 1 + 1 / (N : ℝ) = (1 : ℝ) by have hyp := (Rat.cast_inj (α := ℝ)).not.mpr s15; simp only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_intCast] at hyp; exact hyp)⟩
  -- 17. mun:reciprocal-order-strict x := 1/p, y := N, from 6, 11, 13
  have r106_1 : p > 0 := by exact s4a
  have s17 : 1 / (N : ℝ) < 1 / (1 / p) := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order_strict (x := 1 / p) s6 (y := (N : ℝ)) (by exact_mod_cast s13))).mp s11
  -- 18. substitute
  have r110_1 : p ≠ 0 := by exact s5
  have s18 : 1 / (N : ℝ) < p := by
    have c1 : 1 / (1 / p) = p := by have hz1 : p ≠ 0 := r110_1; field
    have row1 : 1 / (N : ℝ) < p := Eq.subst (motive := (fun t : ℝ => 1 / (N : ℝ) < t)) c1 s17
    exact row1
  -- 19. algebra
  have s19 : 1 + 1 / (N : ℚ) - 1 = 1 / (N : ℚ) := by have hz1 : (N : ℚ) ≠ 0 := (by positivity); field
  -- 20. calculation
  have r119_1 : 1 / (N : ℚ) ≥ 0 := by linarith only [s14]
  have s20 : abs (1 + 1 / (N : ℝ) - 1) < p := by
    calc abs (1 + 1 / (N : ℝ) - 1) = abs (1 / (N : ℝ)) := by
          have e_w : 1 + 1 / (N : ℝ) - 1 = 1 / (N : ℝ) := by have hyp := congrArg (fun x : ℚ => (x : ℝ)) s19; push_cast at hyp; linear_combination hyp
          exact congrArg (fun t : ℝ => abs t) e_w
      _ = 1 / (N : ℝ) := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := 1 / (N : ℝ))) (show 1 / (N : ℝ) ≥ 0 by have hyp := (Rat.cast_le (K := ℝ)).mpr r119_1; simp only [Rat.cast_div, Rat.cast_zero, Rat.cast_one, Rat.cast_intCast] at hyp; exact hyp)
      _ < p := s18
  -- 21. calculation
  have r126_1 : 1 / (N : ℚ) ≥ 0 := by linarith only [s14]
  have s21 : abs (1 + 1 / (N : ℚ) - 1) > 0 := by
    calc abs (1 + 1 / (N : ℚ) - 1) = abs (1 / (N : ℚ)) := congrArg (fun t : ℚ => abs t) s19
      _ = 1 / (N : ℚ) := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := 1 / (N : ℚ))) r126_1
      _ > 0 := s14
  -- 22. instantiate x := 1 + 1/N in line 4, from 20, 21
  have s22 : abs (f (1 + 1 / (N : ℝ)) - L) < 1 := by exact (s4c (1 + 1 / (N : ℝ)) ⟨(show 0 < abs (1 + 1 / (N : ℝ) - 1) by have hyp := (Rat.cast_lt (K := ℝ)).mpr (gt_iff_lt.mp s21); simp only [Rat.cast_abs, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_zero, Rat.cast_one, Rat.cast_intCast] at hyp; exact hyp), s20⟩)
  -- 23. inequalities
  have s23 : 1 / (N : ℚ) ≠ 0 := ne_of_gt (by linarith only [s14])
  -- 24. mun:square-positive x := 1/N, from 23
  have s24 : (1 / (N : ℚ)) ^ 2 > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_positive (x := 1 / (N : ℚ)) s23)
  -- 25. substitute
  have s25 : (1 + 1 / (N : ℚ)) ^ 2 - 2 * (1 + 1 / (N : ℚ)) + 1 > 0 := by
    have c1 : (1 / (N : ℚ)) ^ 2 = (1 + 1 / (N : ℚ)) ^ 2 - 2 * (1 + 1 / (N : ℚ)) + 1 := by have hz1 : (N : ℚ) ≠ 0 := (by positivity); field
    have row1 : (1 + 1 / (N : ℚ)) ^ 2 - 2 * (1 + 1 / (N : ℚ)) + 1 > 0 := Eq.subst (motive := (fun t : ℚ => t > 0)) c1 s24
    exact row1
  -- 26. inequalities
  have s26 : (1 + 1 / (N : ℚ)) ^ 2 - 2 * (1 + 1 / (N : ℚ)) + 1 ≠ 0 := ne_of_gt (by linarith only [s25])
  -- 27. calculation
  have r154_1 : (1 + 1 / (N : ℚ)) ^ 2 - 2 * (1 + 1 / (N : ℚ)) + 1 ≠ 0 := by exact s26
  have s27 : f (1 + 1 / (N : ℝ)) = (N : ℝ) ^ 2 := by
    calc f (1 + 1 / (N : ℝ)) = 1 / ((1 + 1 / (N : ℝ)) ^ 2 - 2 * (1 + 1 / (N : ℝ)) + 1) := by exact (hH2 (1 + 1 / (N : ℝ)) s16)
      _ = (N : ℝ) ^ 2 := by have hz1 : (N : ℝ) ≠ 0 := (by positivity); have hz2 : (1 + 1 / (N : ℝ)) ^ 2 - (1 + 1 / (N : ℝ)) * 2 + 1 ≠ 0 := (by rw [show (1 + 1 / (N : ℝ)) ^ 2 - (1 + 1 / (N : ℝ)) * 2 + 1 = (1 + 1 / (N : ℝ)) ^ 2 - 2 * (1 + 1 / (N : ℝ)) + 1 by ring]; exact (by exact_mod_cast r154_1)); field
  -- 28. mun:abs-difference-lt x := f(1 + 1/N), c := L, δ := 1, from 22
  have s28 : L - 1 < f (1 + 1 / (N : ℝ)) ∧ f (1 + 1 / (N : ℝ)) < L + 1 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f (1 + 1 / (N : ℝ))) (c := L) (δ := (1 : ℝ)))).mp s22).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f (1 + 1 / (N : ℝ))) (c := L) (δ := (1 : ℝ)))).mp s22).2⟩
  -- 29. substitute f(1 + 1/N) = N² (line 27) into line 28
  have s29 : (N : ℝ) ^ 2 < L + 1 := Eq.subst (motive := (fun t : ℝ => t < L + 1)) s27 s28.2
  -- 30. mun:multiply-le x := 1, y := N, c := N, from 8
  have s30 : N * 1 ≤ N * N := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := (1 : ℤ)) (y := N) (c := N) s8a s8a)
  -- 31. inequalities
  have s31 : N ≤ N ^ 2 := by linarith only [(show N ≤ N * N by simpa only [mul_one] using s30)]
  -- 32. transitivity, from 12, 31
  have s32 : L + 1 < (N : ℝ) ^ 2 := by exact lt_of_lt_of_le s12 (show (N : ℝ) ≤ (N : ℝ) ^ 2 by exact_mod_cast s31)
  -- 33. inequalities
  have s33 : L + 1 ≤ (N : ℝ) ^ 2 := by linarith only [s32]
  -- 34. inequalities, from 33
  have s34 : ¬ (N : ℝ) ^ 2 < L + 1 := by linarith only [s33]
  exact s34 s29

end Parley.Proofs.Hammack.ReciprocalSquareNoLimit.ReciprocalSquareNoLimit
