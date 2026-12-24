module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Derivatives
public import Parley.Stdlib.Exponential.ExpNthDerivative

/-! Written from tests/stdlib/exponential.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Exponential.TheSeventhDerivativeOfExp

theorem the_seventh_derivative_of_exp (g : ℝ → ℝ) (hH2 : ∀ y : ℝ, g y = Real.exp y) :
    (∀ y : ℝ, y ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative g (Set.univ : Set ℝ) (7 : ℤ)).2 ∧ (Parley.Items.Stdlib.Derivatives.nthDerivative g (Set.univ : Set ℝ) (7 : ℤ)).1 y = Real.exp y) := by
  -- 1. thm:exp-nth-derivative, from H1, H2
  have s1 : ∀ k : ℤ, 0 ≤ k → (∀ y : ℝ, y ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative g (Set.univ : Set ℝ) k).2 ∧ (Parley.Items.Stdlib.Derivatives.nthDerivative g (Set.univ : Set ℝ) k).1 y = Real.exp y) := by exact (Parley.Stdlib.Exponential.ExpNthDerivative.exp_nth_derivative (f := g) hH2)
  -- 2. instantiate k := 7 in line 1
  intro y; exact (s1 (7 : ℤ) (by norm_num) y)

end Parley.Tests.Stdlib.Exponential.TheSeventhDerivativeOfExp
