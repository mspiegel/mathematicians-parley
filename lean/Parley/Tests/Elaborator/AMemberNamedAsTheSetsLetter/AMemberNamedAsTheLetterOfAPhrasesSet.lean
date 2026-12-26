module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-member-named-as-the-sets-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMemberNamedAsTheSetsLetter.AMemberNamedAsTheLetterOfAPhrasesSet

theorem a_member_named_as_the_letter_of_a_phrases_set (f : ℝ → ℝ) (B : Set ℝ) (hH2 : B ⊆ (Set.univ : Set ℝ)) (hH3 : ∀ c : ℝ, (∃ k : ℤ, 0 < k ∧ f c = (k : ℝ)) → c ∈ B) :
    (∀ t ∈ {t : ℝ | ∃ k : ℤ, 0 < k ∧ f t = (k : ℝ)}, t ∈ B) := by
  -- 1. proof
  intro t hK1
  -- 1.1. def:set-builder u := t, from K1
  have s1_1 : True ∧ (∃ k : ℤ, 0 < k ∧ f t = (k : ℝ)) := ⟨by trivial, by
    have hI : ∃ k : ℤ, 0 < k ∧ f t = (k : ℝ) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun t : ℝ => ∃ k : ℤ, 0 < k ∧ f t = (k : ℝ))) (X := (Set.univ : Set ℝ)) (u := t))).mp (by simpa only [Set.mem_ofPred_eq, Set.sep_univ] using hK1)).2)
    exact hI⟩
  -- 1.2. instantiate c := t in H3, from 1.1
  exact (hH3 t s1_1.2)

end Parley.Tests.Elaborator.AMemberNamedAsTheSetsLetter.AMemberNamedAsTheLetterOfAPhrasesSet
