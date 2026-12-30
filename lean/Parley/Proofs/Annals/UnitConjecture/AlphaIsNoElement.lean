module

public import GroupRings
public import Groups
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.TypeStar
public import Parley.Proofs.Annals.UnitConjecture.TheElementItMustBe
public import Parley.Proofs.Annals.UnitConjecture.TheOtherTerms
public import Parley.Proofs.Annals.UnitConjecture.TheSquareIsNotTheIdentity

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.AlphaIsNoElement

lemma alpha_is_no_element.{u} {P : Type u} [Group P] (a : P) (hH2 : a ∈ (Set.univ : Set P)) (b : P) (hH3 : b ∈ (Set.univ : Set P)) (hH4 : ((((a ∈ (Set.univ : Set P) ∧ b ∈ (Set.univ : Set P)) ∧ b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) ∧ a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) ∧ (∀ H ∈ 𝒫 (Set.univ : Set P), (LeanBridges.Groups.IsSubgroup H ∧ a ∈ H) ∧ b ∈ H → H = (Set.univ : Set P))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), v⁻¹ * u ^ (2 : ℤ) * v = u ^ (-2 : ℤ) ∧ u⁻¹ * v ^ (2 : ℤ) * u = v ^ (-2 : ℤ) → (∃ f : P → K, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set K) ∧ ((f a = u ∧ f b = v) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h))))) (α : MonoidAlgebra (ZMod 2) P) (hH5 : α ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) P))) (hH6 : α = ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element (a ^ (2 : ℤ))) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element (b ^ (2 : ℤ))) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element ((a * b) ^ (-2 : ℤ))) + (LeanBridges.GroupRings.element (a ^ (-2 : ℤ) * b ^ (-2 : ℤ)) + LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + LeanBridges.GroupRings.element (b ^ (-2 : ℤ) * (a * b) ^ (2 : ℤ)) + LeanBridges.GroupRings.element ((a * b) ^ (2 : ℤ))) * LeanBridges.GroupRings.element a + ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + LeanBridges.GroupRings.element (b ^ (-2 : ℤ) * (a * b) ^ (2 : ℤ)) + LeanBridges.GroupRings.element (a ^ (2 : ℤ) * b ^ (2 : ℤ) * (a * b) ^ (2 : ℤ))) * LeanBridges.GroupRings.element b + ((1 : MonoidAlgebra (ZMod 2) P) + (LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + LeanBridges.GroupRings.element (a ^ (-2 : ℤ)) + LeanBridges.GroupRings.element (b ^ (2 : ℤ)) + LeanBridges.GroupRings.element (b ^ (-2 : ℤ))) * LeanBridges.GroupRings.element ((a * b) ^ (-2 : ℤ))) * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b) (g : P) (hH7 : g ∈ (Set.univ : Set P)) :
    ¬ α = LeanBridges.GroupRings.element g := by
  -- the theorem. contradiction
  intro hS
  set! w : MonoidAlgebra (ZMod 2) P := LeanBridges.GroupRings.element (b ^ (2 : ℤ)) + LeanBridges.GroupRings.element ((a * b) ^ (-2 : ℤ)) + LeanBridges.GroupRings.element (a ^ (2 : ℤ) * b ^ (2 : ℤ)) + LeanBridges.GroupRings.element (a ^ (2 : ℤ) * (a * b) ^ (-2 : ℤ)) + LeanBridges.GroupRings.element (b ^ (2 : ℤ) * (a * b) ^ (-2 : ℤ)) + LeanBridges.GroupRings.element (a ^ (2 : ℤ) * b ^ (2 : ℤ) * (a * b) ^ (-2 : ℤ)) + LeanBridges.GroupRings.element (a ^ (-2 : ℤ) * b ^ (-2 : ℤ) * a) + LeanBridges.GroupRings.element (a ^ (2 : ℤ) * a) + LeanBridges.GroupRings.element (b ^ (-2 : ℤ) * (a * b) ^ (2 : ℤ) * a) + LeanBridges.GroupRings.element ((a * b) ^ (2 : ℤ) * a) + LeanBridges.GroupRings.element b + LeanBridges.GroupRings.element (a ^ (2 : ℤ) * b) + LeanBridges.GroupRings.element (b ^ (-2 : ℤ) * (a * b) ^ (2 : ℤ) * b) + LeanBridges.GroupRings.element (a ^ (2 : ℤ) * b ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) * b) + LeanBridges.GroupRings.element (a * b) + LeanBridges.GroupRings.element (a ^ (2 : ℤ) * (a * b) ^ (-2 : ℤ) * a * b) + LeanBridges.GroupRings.element (a ^ (-2 : ℤ) * (a * b) ^ (-2 : ℤ) * a * b) + LeanBridges.GroupRings.element (b ^ (2 : ℤ) * (a * b) ^ (-2 : ℤ) * a * b) + LeanBridges.GroupRings.element (b ^ (-2 : ℤ) * (a * b) ^ (-2 : ℤ) * a * b) with hD2
  -- 1. membership, from D2
  have s1 : w ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) P)) := Set.mem_univ _
  -- 2. lem:the-other-terms n := 0, from D2, H2, H3, H4
  have s2 : LeanBridges.GroupRings.coefficient (a ^ (2 * 0 : ℤ)) w = 0 := by exact (Parley.Proofs.Annals.UnitConjecture.TheOtherTerms.the_other_terms.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 (n := (0 : ℤ))).2
  -- 3. lem:the-other-terms n := 1, from D2, H2, H3, H4
  have s3 : LeanBridges.GroupRings.coefficient (a ^ (2 : ℤ)) w = 0 := by
    simp only [hD2] at ⊢
    push_cast at ⊢
    simpa only [mul_one] using (Parley.Proofs.Annals.UnitConjecture.TheOtherTerms.the_other_terms.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 (n := (1 : ℤ))).2
  -- 4. group algebra
  have s4 : a ^ (2 * 0 : ℤ) = (1 : P) := by group_words
  -- 5. substitute a^(2·0) = e (line 4) into line 2
  have s5 : LeanBridges.GroupRings.coefficient (1 : P) w = 0 := Eq.subst (motive := (fun t : P => LeanBridges.GroupRings.coefficient t w = 0)) s4 s2
  -- 6. ring algebra, from D2, H6
  have s6 : LeanBridges.GroupRings.element (1 : P) + LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + w = α := by
    simp only [hD2] at ⊢
    push_cast at ⊢
    exact LeanBridges.GroupRings.used_once 1 1 hH6 (by ring_words [])
  -- 7. substitute α = g (S) into line 6
  have s7 : LeanBridges.GroupRings.element (1 : P) + LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + w = LeanBridges.GroupRings.element g := Eq.subst (motive := (fun t : MonoidAlgebra (ZMod 2) P => LeanBridges.GroupRings.element (1 : P) + LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + w = t)) hS s6
  -- 8. ring algebra, from 1, 7
  have s8 : LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + LeanBridges.GroupRings.element (1 : P) + w = LeanBridges.GroupRings.element g := LeanBridges.GroupRings.used_once 1 1 s7 (by ring_words [])
  -- 9. lem:the-square-is-not-the-identity, from H2, H3, H4
  have s9 : ¬ (1 : P) = a ^ (2 : ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.TheSquareIsNotTheIdentity.the_square_is_not_the_identity.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4)
  -- 10. lem:the-element-it-must-be G := P, h := e, k := a², from H7, 1, 5, 7, 9
  have r3686_1 : a ^ (2 : ℤ) ∈ (Set.univ : Set P) := Set.mem_univ _
  have r3686_2 : (1 : P) ∈ (Set.univ : Set P) := Set.mem_univ _
  have s10 : (1 : P) = g := by exact (Parley.Proofs.Annals.UnitConjecture.TheElementItMustBe.the_element_it_must_be (G := P) (h := (1 : P)) (Set.mem_univ _) (k := a ^ (2 : ℤ)) (Set.mem_univ _) s9 (w := w) (Set.mem_univ _) s5 (g := g) (Set.mem_univ _) s7)
  -- 11. lem:the-element-it-must-be G := P, h := a², k := e, from H7, 1, 3, 8, 9
  have r3691_1 : a ^ (2 : ℤ) ∈ (Set.univ : Set P) := Set.mem_univ _
  have r3691_2 : (1 : P) ∈ (Set.univ : Set P) := Set.mem_univ _
  have s11 : a ^ (2 : ℤ) = g := by exact (Parley.Proofs.Annals.UnitConjecture.TheElementItMustBe.the_element_it_must_be (G := P) (h := a ^ (2 : ℤ)) (Set.mem_univ _) (k := (1 : P)) (Set.mem_univ _) (Ne.symm s9) (w := w) (Set.mem_univ _) s3 (g := g) (Set.mem_univ _) s8)
  -- 12. substitute g = a² (line 11) into line 10
  have s12 : (1 : P) = a ^ (2 : ℤ) := Eq.subst (motive := (fun t : P => (1 : P) = t)) s11.symm s10
  exact s9 s12

end Parley.Proofs.Annals.UnitConjecture.AlphaIsNoElement
