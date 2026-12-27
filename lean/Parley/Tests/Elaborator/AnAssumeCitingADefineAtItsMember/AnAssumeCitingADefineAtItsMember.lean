module

public import PowerTactics
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/an-assume-citing-a-define-at-its-member.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnAssumeCitingADefineAtItsMember.AnAssumeCitingADefineAtItsMember

theorem an_assume_citing_a_define_at_its_member (x : ℝ) (hH2 : ∀ k : ℤ, 0 < k → x / 2 ^ k.toNat = x / 2 ^ k.toNat) :
    (∀ k : ℤ, 0 < k → x / 2 ^ k.toNat = x / 2 ^ k.toNat) := by
  have r11_1 : ∀ k : ℤ, 0 < k → (2 ^ k.toNat : ℤ) > 0 := by intro k h_k; ((have hyp := (Parley.Items.Stdlib.Numbers.mun_power_positive (a := (2 : ℚ)) (m := k) (by norm_num)); simp only [parley_zpow_toNat (n := k) (h := le_of_lt h_k)] at hyp ⊢; exact_mod_cast hyp))
  -- 1. restate H2
  exact hH2

end Parley.Tests.Elaborator.AnAssumeCitingADefineAtItsMember.AnAssumeCitingADefineAtItsMember
