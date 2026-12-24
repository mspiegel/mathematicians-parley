module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Trigonometry

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts

lemma quarter_turn_facts (x : ℝ) (hH1 : x ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ)) :
    0 < x ∧ x < Real.pi ∧ Real.sin x > 0 ∧ Real.cos x > 0 := by
  -- 1. def:open-interval a := 0, b := π/2, from H1
  have s1 : 0 < x ∧ x < Real.pi / 2 := ⟨by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := (0 : ℝ)) (b := Real.pi / 2))).mp hH1).1.2, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := (0 : ℝ)) (b := Real.pi / 2))).mp hH1).2⟩
  -- 2. restate 1
  have s2 : 0 < x := by exact s1.1
  -- 3. restate 1
  have s3 : x < Real.pi / 2 := by exact s1.2
  -- 4. mun:pi-positive
  have s4 : Real.pi > 0 := by exact Parley.Items.Stdlib.Trigonometry.mun_pi_positive
  -- 5. inequalities
  have s5 : Real.pi / 2 < Real.pi := by linarith only [s4]
  -- 6. transitivity, from 3, 5
  have s6 : x < Real.pi := by exact lt_trans s3 s5
  -- 7. inequalities
  have s7 : -(Real.pi / 2) < 0 := by linarith only [s4]
  -- 8. transitivity, from 7, 2
  have s8 : -(Real.pi / 2) < x := by exact lt_trans s7 s2
  -- 9. def:open-interval a := 0, b := π, from 2, 6
  have s9 : x ∈ (Set.Ioo (0 : ℝ) Real.pi : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := (0 : ℝ)) (b := Real.pi))).mpr ⟨⟨by trivial, s2⟩, s6⟩
  -- 10. def:open-interval a := −π/2, b := π/2, from 3, 8
  have s10 : x ∈ (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := -(Real.pi / 2)) (b := Real.pi / 2))).mpr ⟨⟨by trivial, s8⟩, s3⟩
  -- 11. mun:sin-positive a := x, from 9
  have s11 : Real.sin x > 0 := by exact (Parley.Items.Stdlib.Trigonometry.mun_sin_positive (a := x) s9)
  -- 12. mun:cos-positive a := x, from 10
  have s12 : Real.cos x > 0 := by exact (Parley.Items.Stdlib.Trigonometry.mun_cos_positive (a := x) s10)
  -- 13. join 2, 6, 11, 12
  have s13a : 0 < x := s2
  have s13b : x < Real.pi := s6
  have s13c : Real.sin x > 0 := s11
  have s13d : Real.cos x > 0 := s12
  exact ⟨s13a, s13b, s13c, s13d⟩

end Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts
