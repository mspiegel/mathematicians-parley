module

public import Batteries.Tactic.Init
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
public import Mathlib.Tactic.LinearCombination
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
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Trigonometry
public import Parley.Proofs.Wiedijk.Basel.CosineDeterminesTheAngle
public import Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.CotangentSquaredDeterminesTheAngle

lemma cotangent_squared_determines_the_angle (x : ℝ) (hH1 : x ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ)) (y : ℝ) (hH2 : y ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ)) (hH3 : Real.sin x ≠ 0) (hH4 : Real.sin y ≠ 0) (hH5 : (Real.cos x / Real.sin x) ^ 2 = (Real.cos y / Real.sin y) ^ 2) :
    x = y := by
  -- 1. lem:quarter-turn-facts, from H1
  have s1a : 0 < x := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := x) hH1).1
  have s1b : x < Real.pi := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := x) hH1).2.1
  have s1c : Real.sin x > 0 := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := x) hH1).2.2.1
  have s1d : Real.cos x > 0 := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := x) hH1).2.2.2
  -- 2. lem:quarter-turn-facts x := y, from H2
  have s2a : 0 < y := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := y) hH2).1
  have s2b : y < Real.pi := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := y) hH2).2.1
  have s2c : Real.sin y > 0 := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := y) hH2).2.2.1
  have s2d : Real.cos y > 0 := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := y) hH2).2.2.2
  -- 3. inequalities
  have s3 : 0 ≤ x := by linarith only [s1a]
  -- 4. inequalities
  have s4 : x ≤ Real.pi := by linarith only [s1b]
  -- 5. def:interval a := 0, b := π, from 3, 4
  have s5 : x ∈ (Set.Icc (0 : ℝ) Real.pi : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := (0 : ℝ)) (b := Real.pi))).mpr ⟨⟨by trivial, s3⟩, s4⟩
  -- 6. inequalities
  have s6 : 0 ≤ y := by linarith only [s2a]
  -- 7. inequalities
  have s7 : y ≤ Real.pi := by linarith only [s2b]
  -- 8. def:interval a := 0, b := π, x := y, from 6, 7
  have s8 : y ∈ (Set.Icc (0 : ℝ) Real.pi : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := y) (a := (0 : ℝ)) (b := Real.pi))).mpr ⟨⟨by trivial, s6⟩, s7⟩
  -- 9. mun:sin-cos-squares a := x
  have s9 : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
    have hI : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by exact_mod_cast ((Parley.Items.Stdlib.Trigonometry.mun_sin_cos_squares (a := (x : ℂ))))
    exact hI
  -- 10. mun:sin-cos-squares a := y
  have s10 : Real.sin y ^ 2 + Real.cos y ^ 2 = 1 := by
    have hI : Real.sin y ^ 2 + Real.cos y ^ 2 = 1 := by exact_mod_cast ((Parley.Items.Stdlib.Trigonometry.mun_sin_cos_squares (a := (y : ℂ))))
    exact hI
  -- 11. calculation
  have r1342_1 : Real.sin x ≠ 0 := by exact hH3
  have r1342_2 : Real.sin y ≠ 0 := by exact hH4
  have s11 : Real.cos x ^ 2 * Real.sin y ^ 2 = Real.cos y ^ 2 * Real.sin x ^ 2 := by
    calc Real.cos x ^ 2 * Real.sin y ^ 2 = (Real.cos x / Real.sin x) ^ 2 * (Real.sin x ^ 2 * Real.sin y ^ 2) := by have hz1 : Real.sin x ≠ 0 := r1342_1; field
      _ = (Real.cos y / Real.sin y) ^ 2 * (Real.sin x ^ 2 * Real.sin y ^ 2) := congrArg (fun t : ℝ => t * (Real.sin x ^ 2 * Real.sin y ^ 2)) hH5
      _ = Real.cos y ^ 2 * Real.sin x ^ 2 := by have hz1 : Real.sin y ≠ 0 := r1342_2; field
  -- 12. calculation
  have s12 : Real.cos x ^ 2 = Real.cos y ^ 2 := by
    calc Real.cos x ^ 2 = Real.cos x ^ 2 * (Real.sin y ^ 2 + Real.cos y ^ 2) := by linear_combination (-(Real.cos x ^ 2)) * s10
      _ = Real.cos x ^ 2 * Real.sin y ^ 2 + Real.cos x ^ 2 * Real.cos y ^ 2 := by ring1
      _ = Real.cos y ^ 2 * Real.sin x ^ 2 + Real.cos x ^ 2 * Real.cos y ^ 2 := congrArg (fun t : ℝ => t + Real.cos x ^ 2 * Real.cos y ^ 2) s11
      _ = Real.cos y ^ 2 * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring1
      _ = Real.cos y ^ 2 := by linear_combination (Real.cos y ^ 2) * s9
  -- 13. inequalities
  have s13 : Real.cos x ≥ 0 := by linarith only [s1d]
  -- 14. inequalities
  have s14 : Real.cos y ≥ 0 := by linarith only [s2d]
  -- 15. mun:square-equal x := cos(x), y := cos(y), from 12, 13, 14
  have s15 : Real.cos x = Real.cos y := by exact ((Parley.Items.Stdlib.Numbers.mun_square_equal (x := Real.cos x) (y := Real.cos y) s13 s14)).mp s12
  -- 16. contradiction
  by_contra (hS1 : x ≠ y)
  -- 16.1. mun:unequal-cases, from S1
  have s16_1 : x < y ∨ y < x := by exact ((Parley.Items.Stdlib.Numbers.mun_unequal_cases (x := x) (y := y))).mp hS1
  -- 16.2. cases, from 16.1
  have s16_2 : Real.cos x ≠ Real.cos y := by
    rcases s16_1 with hC1 | hC2
    · skip
      -- 16.2.1. lem:cosine-determines-the-angle, from C1, 5, 8
      exact (Parley.Proofs.Wiedijk.Basel.CosineDeterminesTheAngle.cosine_determines_the_angle (x := x) s5 (y := y) s8 hC1)
    · skip
      -- 16.2.2. lem:cosine-determines-the-angle x := y, y := x, from C2, 5, 8
      have s16_2_2 : Real.cos y ≠ Real.cos x := by exact (Parley.Proofs.Wiedijk.Basel.CosineDeterminesTheAngle.cosine_determines_the_angle (x := y) s8 (y := x) s5 hC2)
      -- 16.2.3. restate 16.2.2
      exact Ne.symm s16_2_2
  exact s16_2 s15

end Parley.Proofs.Wiedijk.Basel.CotangentSquaredDeterminesTheAngle
