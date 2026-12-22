module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-member-named-as-the-sets-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMemberNamedAsTheSetsLetter.AMemberNamedAsTheLetterOfItsSet

theorem a_member_named_as_the_letter_of_its_set (B : Set ℝ) (hH1 : B ⊆ (Set.univ : Set ℝ)) (hH2 : ∀ c : ℝ, c > 1 → c ∈ B) :
    (∀ t ∈ {t : ℝ | t > 1}, t ∈ B) := by
  -- 1. proof
  intro t hK1
  -- 1.1. def:set-builder u := t, from K1
  have s1_1 : True ∧ t > 1 := ⟨by trivial, by
    have hI : t > 1 := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun t : ℝ => t > 1)) (X := (Set.univ : Set ℝ)) (u := t))).mp (by simpa only [Set.mem_ofPred_eq, gt_iff_lt, Set.sep_univ] using hK1)).2)
    exact hI⟩
  -- 1.2. instantiate c := t in H2, from 1.1
  exact (hH2 t s1_1.2)

end Parley.Tests.Elaborator.AMemberNamedAsTheSetsLetter.AMemberNamedAsTheLetterOfItsSet
