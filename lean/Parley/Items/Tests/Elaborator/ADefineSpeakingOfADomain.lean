module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Tactic.NormNum.Basic

/-! Written from tests/elaborator/a-define-speaking-of-a-domain.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.ADefineSpeakingOfADomain

theorem def_defined_above (f : ℝ → ℝ) (D_f : Set ℝ) (c : ℝ) :
    (∃ x ∈ D_f, x > c) ↔ (∃ x ∈ D_f, x > c) :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.ADefineSpeakingOfADomain
