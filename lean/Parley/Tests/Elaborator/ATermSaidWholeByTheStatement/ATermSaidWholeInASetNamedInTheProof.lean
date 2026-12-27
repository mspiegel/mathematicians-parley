module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/a-term-said-whole-by-the-statement.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ATermSaidWholeByTheStatement.ATermSaidWholeInASetNamedInTheProof

theorem a_term_said_whole_in_a_set_named_in_the_proof (x : ℝ) (hH2 : ∃ m : ℤ, (m : ℝ) = abs x) (hH3 : x ≥ 0) :
    (∃ m : ℤ, (m : ℝ) = x) := by
  -- 1. substitute W = ℤ (D1) into H2
  -- 2. def:abs, from H3
  have s2 : ((Classical.choose hH2 : ℤ) : ℝ) = x := by
    have hI : ((Classical.choose hH2 : ℤ) : ℝ) = x := by (have hyp := (Parley.Items.Stdlib.Numbers.def_abs_1 (x := x)) hH3; rw [← Classical.choose_spec hH2] at hyp; exact_mod_cast hyp)
    exact hI
  -- 3. substitute |x| = x (line 2) into line 1
  have s3 : ∃ m : ℤ, (m : ℝ) = x := ⟨(Classical.choose hH2 : ℤ), by exact_mod_cast s2⟩
  -- 4. substitute W = ℤ (D1) into line 3
  exact s3

end Parley.Tests.Elaborator.ATermSaidWholeByTheStatement.ATermSaidWholeInASetNamedInTheProof
