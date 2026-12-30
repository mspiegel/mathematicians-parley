module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Annals.MarkedCircles.WholeFromEight

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.ThreeMore

lemma three_more (n : ℤ) (hH1 : 0 < n) (hH2 : (8 : ℤ) ∣ -n - 5) :
    (∃ j : ℤ, 0 ≤ j ∧ n = 8 * j + 3) := by
  -- 1. obtain i: def:divides, from H2
  obtain ⟨i, s1⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (8 : ℤ)) (n := -n - 5))).mp hH2
  set! j : ℤ := -i - 1 with hD2
  -- 2. calculation
  have s2 : n = 8 * j + 3 := by
    calc n = 8 * (-i - 1) + 3 := by linear_combination (-1) * s1
      _ = 8 * j + 3 := congrArg (fun t : ℤ => 8 * t + 3) hD2.symm
  -- 3. inequalities, from H1
  have s3 : n ≥ 1 := by linarith only [hH1]
  -- 4. substitute n = 8·j + 3 (line 2) into line 3
  have s4 : 8 * j + 3 ≥ 1 := Eq.subst (motive := (fun t : ℤ => t ≥ 1)) s2 s3
  -- 5. inequalities, from 4
  have s5 : 8 * (j + 1) > 0 := by linarith only [s4]
  -- 6. lem:whole-from-eight, from 5
  have s6 : 0 ≤ j := by exact (Parley.Proofs.Annals.MarkedCircles.WholeFromEight.whole_from_eight (j := j) s5)
  -- 7. exhibit, from 2, 6
  exact ⟨j, s6, s2⟩

end Parley.Proofs.Annals.MarkedCircles.ThreeMore
