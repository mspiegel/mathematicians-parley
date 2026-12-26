module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Trigonometry
public import Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.CotangentSquaredBounds

lemma cotangent_squared_bounds (x : ℝ) (hH1 : x ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ)) :
    (Real.cos x / Real.sin x) ^ 2 ≤ 1 / x ^ 2 ∧ 1 / x ^ 2 ≤ (Real.cos x / Real.sin x) ^ 2 + 1 := by
  -- 1. lem:quarter-turn-facts, from H1
  have s1a : 0 < x := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := x) hH1).1
  have s1b : x < Real.pi := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := x) hH1).2.1
  have s1c : Real.sin x > 0 := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := x) hH1).2.2.1
  have s1d : Real.cos x > 0 := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := x) hH1).2.2.2
  -- 2. restate 1
  have s2 : 0 < x := by exact s1a
  -- 3. restate 1
  have s3 : Real.sin x > 0 := by exact s1c
  -- 4. restate 1
  have s4 : Real.cos x > 0 := by exact s1d
  -- 5. thm:sin-below-angle a := x, from H1
  have s5a : Real.sin x < x := by exact (Parley.Items.Stdlib.Trigonometry.thm_sin_below_angle_1 (a := x) hH1)
  have s5b : x * Real.cos x < Real.sin x := by exact (Parley.Items.Stdlib.Trigonometry.thm_sin_below_angle_2 (a := x) hH1)
  -- 6. calculation
  have s6 : Real.cos x * x < 1 * Real.sin x := by
    calc Real.cos x * x = x * Real.cos x := by ring1
      _ < Real.sin x := s5b
      _ = 1 * Real.sin x := by
          refine (show Real.sin x = 1 * Real.sin x ↔ Real.sin x = Real.sin x by simp only [one_mul]).mpr ?_
          ring1
  -- 7. mun:cross-multiplied-order a := cos(x), b := x, c := 1, d := sin(x), from 2, 3, 6
  have s7 : Real.cos x / Real.sin x < 1 / x := by exact ((Parley.Items.Stdlib.Numbers.mun_cross_multiplied_order (a := Real.cos x) (b := x) s2 (c := (1 : ℝ)) (d := Real.sin x) s3)).mp s6
  -- 8. mun:quotient-positive x := cos(x), y := sin(x), from 3, 4
  have s8 : Real.cos x / Real.sin x > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := Real.cos x) (y := Real.sin x) s4 s3)
  -- 9. mun:reciprocal-positive, from 2
  have s9 : 1 / x > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := x) s2)
  -- 10. inequalities
  have r1203_1 : Real.sin x > 0 := by exact s3
  have s10 : Real.cos x / Real.sin x ≥ 0 := by linarith only [s8]
  -- 11. inequalities
  have r1209_1 : x > 0 := by exact s2
  have s11 : 1 / x ≥ 0 := by linarith only [s9]
  -- 12. mun:square-less x := cos(x)/sin(x), y := 1/x, from 7, 10, 11
  have r1215_1 : Real.sin x > 0 := by exact s3
  have r1215_2 : x > 0 := by exact s2
  have s12 : (Real.cos x / Real.sin x) ^ 2 < (1 / x) ^ 2 := by exact ((Parley.Items.Stdlib.Numbers.mun_square_less (x := Real.cos x / Real.sin x) (y := 1 / x) s10 s11)).mp s7
  -- 13. mun:reciprocal-order-strict x := sin(x), y := x, from 2, 3, 5
  have s13 : 1 / x < 1 / Real.sin x := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order_strict (x := Real.sin x) s3 (y := x) s2)).mp s5a
  -- 14. mun:reciprocal-positive x := sin(x), from 3
  have s14 : 1 / Real.sin x > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := Real.sin x) s3)
  -- 15. inequalities
  have r1226_1 : Real.sin x > 0 := by exact s3
  have s15 : 1 / Real.sin x ≥ 0 := by linarith only [s14]
  -- 16. mun:square-less x := 1/x, y := 1/sin(x), from 11, 13, 15
  have r1232_1 : Real.sin x > 0 := by exact s3
  have r1232_2 : x > 0 := by exact s2
  have s16 : (1 / x) ^ 2 < (1 / Real.sin x) ^ 2 := by exact ((Parley.Items.Stdlib.Numbers.mun_square_less (x := 1 / x) (y := 1 / Real.sin x) s11 s15)).mp s13
  -- 17. mun:sin-cos-squares a := x
  have s17 : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
    have hI : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by exact_mod_cast ((Parley.Items.Stdlib.Trigonometry.mun_sin_cos_squares (a := (x : ℂ))))
    exact hI
  -- 18. algebra, from 2
  have s18 : (1 / x) ^ 2 = 1 / x ^ 2 := by have hz1 : x ≠ 0 := s2.ne'; field
  -- 19. calculation
  have r1243_1 : Real.sin x > 0 := by exact s3
  have r1243_2 : x > 0 := by exact s2
  have s19 : (Real.cos x / Real.sin x) ^ 2 < 1 / x ^ 2 := by
    calc (Real.cos x / Real.sin x) ^ 2 < (1 / x) ^ 2 := s12
      _ = 1 / x ^ 2 := s18
  -- 20. calculation
  have r1250_1 : Real.sin x > 0 := by exact s3
  have r1250_2 : x > 0 := by exact s2
  have s20 : 1 / x ^ 2 < (Real.cos x / Real.sin x) ^ 2 + 1 := by
    calc 1 / x ^ 2 = (1 / x) ^ 2 := s18.symm
      _ < (1 / Real.sin x) ^ 2 := s16
      _ = 1 * (1 / Real.sin x) ^ 2 := by
          refine (show (1 / Real.sin x) ^ 2 = 1 * (1 / Real.sin x) ^ 2 ↔ (1 / Real.sin x) ^ 2 = (1 / Real.sin x) ^ 2 by simp only [one_mul]).mpr ?_
          have hz1 : Real.sin x ≠ 0 := r1250_1.ne'; field
      _ = (Real.sin x ^ 2 + Real.cos x ^ 2) * (1 / Real.sin x) ^ 2 := congrArg (fun t : ℝ => t * (1 / Real.sin x) ^ 2) s17.symm
      _ = (Real.cos x / Real.sin x) ^ 2 + 1 := by have hz1 : Real.sin x ≠ 0 := r1250_1.ne'; field
  -- 21. inequalities
  have r1260_1 : Real.sin x > 0 := by exact s3
  have r1260_2 : x > 0 := by exact s2
  have s21 : (Real.cos x / Real.sin x) ^ 2 ≤ 1 / x ^ 2 := by linarith only [s19]
  -- 22. inequalities
  have r1267_1 : Real.sin x > 0 := by exact s3
  have r1267_2 : x > 0 := by exact s2
  have s22 : 1 / x ^ 2 ≤ (Real.cos x / Real.sin x) ^ 2 + 1 := by linarith only [s20]
  -- 23. join 21, 22
  have s23a : (Real.cos x / Real.sin x) ^ 2 ≤ 1 / x ^ 2 := s21
  have s23b : 1 / x ^ 2 ≤ (Real.cos x / Real.sin x) ^ 2 + 1 := s22
  exact ⟨s23a, s23b⟩

end Parley.Proofs.Wiedijk.Basel.CotangentSquaredBounds
