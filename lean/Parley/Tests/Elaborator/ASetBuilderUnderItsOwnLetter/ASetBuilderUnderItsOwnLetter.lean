module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-set-builder-under-its-own-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASetBuilderUnderItsOwnLetter.ASetBuilderUnderItsOwnLetter

theorem a_set_builder_under_its_own_letter {α : Type*} [Nonempty α] (A : Set α) (B : Set α) (hH2 : B ⊆ A) (c : α) (hH3 : c ∈ A) :
    (∀ σ ∈ {σ ∈ B | ¬ σ = c}, σ ∈ {σ ∈ A | ¬ σ = c}) := by
  -- 1. proof
  intro σ hK1
  -- 1.1. def:set-builder, from K1
  have s1_1a : σ ∈ B := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α => ¬ σ = c)) (X := B) (u := σ))).mp hK1).1
  have s1_1b : ¬ σ = c := by
    have hI : ¬ σ = c := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α => ¬ σ = c)) (X := B) (u := σ))).mp hK1).2)
    exact hI
  -- 1.2. mun:in-subset, from H2, 1.1
  have s1_2 : σ ∈ A := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := B) (Y := A) (u := σ) hH2 s1_1a)
  -- 1.3. def:set-builder, from 1.1, 1.2
  exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α => ¬ σ = c)) (X := A) (u := σ))).mpr ⟨s1_2, s1_1b⟩

end Parley.Tests.Elaborator.ASetBuilderUnderItsOwnLetter.ASetBuilderUnderItsOwnLetter
