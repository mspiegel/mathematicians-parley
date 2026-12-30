module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.MatchedParts

lemma matched_parts {α β : Type*} [Nonempty α] [Nonempty β] (A : Set α) (B : Set β) (f : α → β) (hH3 : Set.MapsTo f A B) (Y : Set α) (hH4 : Y ⊆ A) (Z : Set β) (hH5 : Z ⊆ B) (hH6 : Y.Finite) (hH7 : ∀ y ∈ Y, f y ∈ Z) (hH8 : ∀ s ∈ Y, ∀ t ∈ Y, f s = f t → s = t) (hH9 : ∀ z ∈ Z, ∃ y ∈ Y, z = f y) :
    ((Y.ncard : ℕ) : ℕ∞) = Z.encard := by
  set! g : α → β := fun y : α => f y with hD1
  -- 1. proof
  have s1 : ∀ y ∈ Y, g y ∈ Z := by
    intro y hK1
    -- 1.1. instantiate y := y in H7, from K1
    have s1_1 : f y ∈ Z := by exact (hH7 y hK1)
    -- 1.2. D1, from K1
    have s1_2 : g y = f y := by simp (disch := omega) only [hD1]
    -- 1.3. substitute g(y) = f(y) (line 1.2) into line 1.1
    exact Eq.subst (motive := (fun t : β => t ∈ Z)) s1_2.symm s1_1
  -- 2. mun:function-into, from 1
  have s2 : Set.MapsTo g Y Z := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := Y) (Y := Z) s1)
  -- 3. proof
  have s3 : ∀ s ∈ Y, ∀ t ∈ Y, g s = g t → s = t := by
    intro s hK2
    intro t hK3
    intro hA1
    -- 3.1. calculation
    have r1463_1 : s ∈ Y := by exact hK2
    have r1463_2 : t ∈ Y := by exact hK3
    have s3_1 : f s = f t := by
      calc f s = g s := by simp (disch := omega) only [hD1]
        _ = g t := hA1
        _ = f t := by simp (disch := omega) only [hD1]
    -- 3.2. instantiate s := s, t := t in H8, from K2, K3, 3.1
    exact (hH8 s hK2 t hK3 s3_1)
  -- 4. def:one-to-one, from 2, 3
  have s4 : Set.MapsTo g Y Z ∧ Set.InjOn g Y := ((Parley.Items.Stdlib.Functions.def_one_to_one (X := Y) (Y := Z) (f := g) s2)).mpr ⟨s2, s3⟩
  -- 5. proof
  have s5 : ∀ z ∈ Z, ∃ y ∈ Y, z = g y := by
    intro z hK4
    -- 5.1. instantiate z := z in H9, from K4
    have s5_1 : ∃ y ∈ Y, z = f y := by exact (hH9 z hK4)
    -- 5.2. obtain y from line 5.1
    obtain ⟨y, s5_2a, s5_2b⟩ := s5_1
    -- 5.3. restate D1, 5.2
    have s5_3 : z = g y := by exact s5_2b
    -- 5.4. exhibit, from 5.2, 5.3
    exact ⟨y, s5_2a, s5_3⟩
  -- 6. def:onto, from 2, 5
  have s6 : Set.MapsTo g Y Z ∧ Set.SurjOn g Y Z := ((Parley.Items.Stdlib.Functions.def_onto (X := Y) (Y := Z) (f := g) s2)).mpr ⟨s2, s5⟩
  -- 7. def:one-to-one-onto, from 4, 6
  have s7 : Set.MapsTo g Y Z ∧ Set.InjOn g Y ∧ Set.SurjOn g Y Z := ((Parley.Items.Stdlib.Functions.def_one_to_one_onto (X := Y) (Y := Z) (f := g) s4.1)).mpr ⟨s4, s6⟩
  -- 8. def:bijection, from 7
  have s8 : ∃ g : α → β, Set.BijOn g Y Z := by exact (Parley.Items.Stdlib.Functions.def_bijection (X := Y) (Y := Z) (f := g) s7)
  -- 9. mun:card-equal, from H6, 8
  exact (Parley.Items.Stdlib.Counting.mun_card_equal (X := Y) (Y := Z) hH6 s8)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.MatchedParts
