module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.WholeFromEight

lemma whole_from_eight (j : ℤ) (hH2 : 8 * (j + 1) > 0) :
    0 ≤ j := by
  -- 1. inequalities
  have s1 : 0 < j + 1 := by linarith only [hH2]
  -- 2. mun:integer-step m := 0, n := j + 1, from 1
  have s2 : 0 + 1 ≤ j + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := (0 : ℤ)) (n := j + 1) s1)
  -- 3. inequalities, from 2
  have s3 : 0 ≤ j := by linarith only [(show 1 ≤ j + 1 by simpa only [zero_add] using s2)]
  -- 4. mun:nat0-as-int, from 3
  have hI : 0 ≤ j := by (have hyp := (((Parley.Items.Stdlib.Numbers.mun_nat0_as_int (n := j))).mpr ⟨⟨_, rfl⟩, s3⟩); simp only [Int.cast_id, exists_eq_right] at hyp; exact hyp)
  exact hI

end Parley.Proofs.Annals.MarkedCircles.WholeFromEight
