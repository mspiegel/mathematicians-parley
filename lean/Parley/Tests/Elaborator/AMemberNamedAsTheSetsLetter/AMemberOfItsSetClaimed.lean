module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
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

namespace Parley.Tests.Elaborator.AMemberNamedAsTheSetsLetter.AMemberOfItsSetClaimed

theorem a_member_of_its_set_claimed (B : Set ℝ) (hH1 : B ⊆ (Set.univ : Set ℝ)) (hH2 : ∀ c ∈ B, c > 1) :
    (∀ t ∈ B, t ∈ {t : ℝ | t > 1}) := by
  -- 1. proof
  intro t hK1
  -- 1.1. mun:in-subset, from H1, K1
  -- 1.2. instantiate c := t in H2, from K1
  have s1_2 : t > 1 := by exact (hH2 t hK1)
  -- 1.3. def:set-builder u := t, from 1.1, 1.2
  have hI : t ∈ {a : ℝ | a > 1} := by (have hyp := (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun t : ℝ => t > 1)) (X := (Set.univ : Set ℝ)) (u := t))).mpr ⟨Set.mem_univ _, s1_2⟩); simp only [Set.mem_univ, true_and] at hyp; exact hyp)
  exact hI

end Parley.Tests.Elaborator.AMemberNamedAsTheSetsLetter.AMemberOfItsSetClaimed
