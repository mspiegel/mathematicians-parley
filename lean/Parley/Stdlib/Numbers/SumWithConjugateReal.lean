module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers

/-! Written from corpus/stdlib/numbers.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Numbers.SumWithConjugateReal

theorem sum_with_conjugate_real (z : ℂ) :
    (∃ m : ℝ, (m : ℂ) = z + (starRingEnd ℂ) z) := by
  -- 1. obtain a, b: mun:complex-parts
  obtain ⟨a, b, s1⟩ := (Parley.Items.Stdlib.Numbers.mun_complex_parts (z := z))
  -- 2. calculation
  have s2 : (starRingEnd ℂ) z = (a : ℂ) - Complex.I * (b : ℂ) := by
    calc (starRingEnd ℂ) z = (starRingEnd ℂ) ((a : ℂ) + Complex.I * (b : ℂ)) := congrArg (fun t : ℂ => (starRingEnd ℂ) t) s1
      _ = (a : ℂ) - Complex.I * (b : ℂ) := by exact (Parley.Items.Stdlib.Numbers.mun_conj_of_parts (a := a) (b := b))
  -- 3. calculation
  have s3 : z + (starRingEnd ℂ) z = 2 * (a : ℂ) := by
    calc z + (starRingEnd ℂ) z = z + ((a : ℂ) - Complex.I * (b : ℂ)) := congrArg (fun t : ℂ => z + t) s2
      _ = (a : ℂ) + Complex.I * (b : ℂ) + ((a : ℂ) - Complex.I * (b : ℂ)) := congrArg (fun t : ℂ => t + ((a : ℂ) - Complex.I * (b : ℂ))) s1
      _ = 2 * (a : ℂ) := by ring1
  -- 4. membership
  -- 5. substitute z + conj(z) = 2a (line 3) into line 4
  exact ⟨2 * a, by exact_mod_cast (s3).symm⟩

end Parley.Stdlib.Numbers.SumWithConjugateReal
