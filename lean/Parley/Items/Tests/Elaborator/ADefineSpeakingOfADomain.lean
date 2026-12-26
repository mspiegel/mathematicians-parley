module

public import Functions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq

/-! Written from tests/elaborator/a-define-speaking-of-a-domain.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.ADefineSpeakingOfADomain

theorem def_defined_above (f : ℝ → ℝ) (D_f : Set ℝ) (c : ℝ) :
    (∃ x ∈ D_f, x > c) ↔ (∃ x ∈ D_f, x > c) :=
  Iff.rfl

theorem def_defined_above_congr_f (f : ℝ → ℝ) (D_f : Set ℝ) (c : ℝ) (f' : ℝ → ℝ) (D_f' : Set ℝ) (h' : LeanBridges.Functions.SameFunction f f' D_f D_f') :
    (∃ x ∈ D_f, x > c) ↔ (∃ x ∈ D_f', x > c) :=
  by respects_function h'

end Parley.Items.Tests.Elaborator.ADefineSpeakingOfADomain
