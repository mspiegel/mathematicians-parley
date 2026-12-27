module

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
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
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.TurnedIntoRange

lemma turned_into_range (h : ℤ) (hH1 : 0 < h) (x : ℤ) (hH2 : x ∈ Finset.Icc (1 : ℤ) h) :
    h + 1 - x ∈ Finset.Icc (1 : ℤ) h := by
  -- 1. inequalities
  have s1 : 1 ≤ h + 1 - x := by linarith only [(Finset.mem_Icc.mp hH2).2]
  -- 2. inequalities
  have s2 : h + 1 - x ≤ h := by linarith only [(Finset.mem_Icc.mp hH2).1]
  -- 3. def:range-between, from 1, 2
  exact ((Parley.Items.Stdlib.Sums.def_range_between (k := h + 1 - x) (a := (1 : ℤ)) (b := h))).mpr ⟨s1, s2⟩

end Parley.Proofs.Wiedijk.QuadraticReciprocity.TurnedIntoRange
