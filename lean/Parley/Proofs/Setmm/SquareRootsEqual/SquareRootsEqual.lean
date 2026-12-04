module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/setmm/square-roots-equal.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.SquareRootsEqual.SquareRootsEqual

theorem square_roots_equal (a : ℝ) (b : ℝ) (hH3 : 0 ≤ a) (hH4 : 0 ≤ b) :
    (Real.sqrt a = Real.sqrt b ↔ a = b) := by
  -- 1. def:sqrt x := a
  have r12_1 : a ≥ 0 := by exact hH3
  have s1 : Real.sqrt a ^ 2 = a := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := a) r12_1)
  -- 2. both directions
  have r16_1 : 0 ≤ a := by exact hH3
  have r16_2 : 0 ≤ b := by exact hH4
  constructor
  · skip
    intro hD1
    -- 2.1. substitute √a = √b (D1) into line 1
    have r24_1 : 0 ≤ b := by exact hH4
    have s2_1 : Real.sqrt b ^ 2 = a := Eq.subst (motive := (fun t : ℝ => t ^ 2 = a)) hD1 s1
    -- 2.2. calculation
    have r28_1 : b ≥ 0 := by exact hH4
    calc a = Real.sqrt b ^ 2 := s2_1.symm
      _ = b := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := b) r28_1)
  · skip
    intro hD2
    -- 2.3. substitute a = b (D2)
    have r37_1 : 0 ≤ a := by exact hH3
    have r37_2 : 0 ≤ b := by exact hH4
    exact congrArg (fun t : ℝ => Real.sqrt t) hD2

end Parley.Proofs.Setmm.SquareRootsEqual.SquareRootsEqual
