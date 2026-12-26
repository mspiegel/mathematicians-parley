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

namespace Parley.Tests.Elaborator.ATermSaidWholeByTheStatement.ATermSaidWholeInASetNamedTwiceInTheProof

theorem a_term_said_whole_in_a_set_named_twice_in_the_proof (x : ℝ) (hH2 : ∃ m : ℤ, (m : ℝ) = abs x) (hH3 : x ≥ 0) :
    (∃ m : ℤ, (m : ℝ) = x) := by
  -- 1. substitute V = ℤ (D1) into H2
  -- 2. substitute W = V (D2) into line 1
  -- 3. def:abs, from H3
  have s3 : ((Classical.choose hH2 : ℤ) : ℝ) = x := by
    have hI : ((Classical.choose hH2 : ℤ) : ℝ) = x := by (have hyp := (Parley.Items.Stdlib.Numbers.def_abs_1 (x := x)) hH3; rw [← Classical.choose_spec hH2] at hyp; exact_mod_cast hyp)
    exact hI
  -- 4. substitute |x| = x (line 3) into line 2
  have s4 : ∃ m : ℤ, (m : ℝ) = x := ⟨(Classical.choose hH2 : ℤ), by exact_mod_cast s3⟩
  -- 5. substitute W = V (D2) into line 4
  have s5 : ∃ m : ℤ, (m : ℝ) = x := s4
  -- 6. substitute V = ℤ (D1) into line 5
  exact s5

end Parley.Tests.Elaborator.ATermSaidWholeByTheStatement.ATermSaidWholeInASetNamedTwiceInTheProof
