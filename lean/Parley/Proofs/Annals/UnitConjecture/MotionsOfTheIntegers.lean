module

public import Functions
public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Annals.UnitConjecture.AddingOnePermutes
public import Parley.Proofs.Annals.UnitConjecture.ChangingSignPermutes
public import Parley.Proofs.Annals.UnitConjecture.PermutationAsAFunction

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.MotionsOfTheIntegers

lemma motions_of_the_integers.{u} :
    (∃ S : Type u, ∃ _ : Group S, ∃ j : S → ℤ → ℤ, Set.MapsTo j (Set.univ : Set S) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (∃ s ∈ (Set.univ : Set S), ∃ t ∈ (Set.univ : Set S), ((((∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S), ∀ x : ℤ, (j (g * h)) x = (j g) ((j h) x)) ∧ (∀ x : ℤ, (j s) x = x + 1)) ∧ (∀ x : ℤ, (j t) x = -x)) ∧ t * t = (1 : S)) ∧ s * (t * s) = t)) := by
  set! σ : ℤ → ℤ := fun m : ℤ => m + 1 with hD2
  set! τ : ℤ → ℤ := fun m : ℤ => -m with hD3
  -- 1. proof
  have s1 : ∀ m : ℤ, σ m = m + 1 := by
    intro m
    -- 1.1. D2
    simp (disch := omega) only [hD2]
  -- 2. lem:adding-one-permutes s := σ, from 1
  have s2 : LeanBridges.Functions.heldTo σ (Set.univ : Set ℤ) ∈ LeanBridges.Functions.permutations (Set.univ : Set ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.AddingOnePermutes.adding_one_permutes (s := σ) s1)
  -- 3. proof
  have s3 : ∀ m : ℤ, τ m = -m := by
    intro m
    -- 3.1. D3
    simp (disch := omega) only [hD3]
  -- 4. lem:changing-sign-permutes t := τ, from 3
  have s4 : LeanBridges.Functions.heldTo τ (Set.univ : Set ℤ) ∈ LeanBridges.Functions.permutations (Set.univ : Set ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.ChangingSignPermutes.changing_sign_permutes (t := τ) s3)
  -- 5. thm:permutation-group
  have s5 : ∃ S : Type u, ∃ _ : Group S, ∃ j : S → ℤ → ℤ, Set.MapsTo j (Set.univ : Set S) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S), j (g * h) = LeanBridges.Functions.heldTo ((j g) ∘ (j h)) (Set.univ : Set ℤ)) ∧ (∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S), (∀ x : ℤ, (j g) x = (j h) x) → g = h)) ∧ (∀ ρ ∈ LeanBridges.Functions.permutations (Set.univ : Set ℤ), ∃ g ∈ (Set.univ : Set S), j g = ρ)) := by simpa only [Set.mem_univ, forall_const, true_and] using (Parley.Items.Stdlib.Groups.thm_permutation_group.{u} (X := (Set.univ : Set ℤ)))
  -- 6. obtain S, i, j from line 5
  obtain ⟨S, _, j, s6a, ⟨⟨s6b, s6c⟩, s6d⟩⟩ := s5
  -- 7. instantiate ρ := σ in line 6, from 2
  have s7 : ∃ g ∈ (Set.univ : Set S), j g = LeanBridges.Functions.heldTo σ (Set.univ : Set ℤ) := by exact (s6d (LeanBridges.Functions.heldTo σ (Set.univ : Set ℤ)) s2)
  -- 8. obtain s from line 7
  obtain ⟨s, s8a, s8b⟩ := s7
  -- 9. instantiate ρ := τ in line 6, from 4
  have s9 : ∃ g ∈ (Set.univ : Set S), j g = LeanBridges.Functions.heldTo τ (Set.univ : Set ℤ) := by exact (s6d (LeanBridges.Functions.heldTo τ (Set.univ : Set ℤ)) s4)
  -- 10. obtain t from line 9
  obtain ⟨t, s10a, s10b⟩ := s9
  -- 11. proof
  have s11 : ∀ x : ℤ, (j s) x = x + 1 := by
    intro x
    -- 11.1. calculation
    calc (j s) x = σ x := congrArg (fun u : ℤ → ℤ => u x) (funext (fun u => (LeanBridges.Functions.SameFunction.of_eq_heldTo (s8b)).2 (Set.mem_univ u)))
      _ = x + 1 := by simp (disch := omega) only [hD2]
  -- 12. proof
  have s12 : ∀ x : ℤ, (j t) x = -x := by
    intro x
    -- 12.1. calculation
    calc (j t) x = τ x := congrArg (fun u : ℤ → ℤ => u x) (funext (fun u => (LeanBridges.Functions.SameFunction.of_eq_heldTo (s10b)).2 (Set.mem_univ u)))
      _ = -x := by simp (disch := omega) only [hD3]
  -- 13. proof
  have s13 : ∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S), ∀ x : ℤ, (j (g * h)) x = (j g) ((j h) x) := by
    intro g hM3
    intro h hM4
    intro x
    -- 13.1. lem:permutation-as-a-function, from M3
    have s13_1 : Set.MapsTo (j g) (Set.univ : Set ℤ) (Set.univ : Set ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.PermutationAsAFunction.permutation_as_a_function (S := (Set.univ : Set S)) (j := j) s6a (g := g) (Set.mem_univ _))
    -- 13.2. lem:permutation-as-a-function g := h, from M4
    have s13_2 : Set.MapsTo (j h) (Set.univ : Set ℤ) (Set.univ : Set ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.PermutationAsAFunction.permutation_as_a_function (S := (Set.univ : Set S)) (j := j) s6a (g := h) (Set.mem_univ _))
    -- 13.3. instantiate g := g, h := h in line 6, from M3, M4
    have s13_3 : j (g * h) = LeanBridges.Functions.heldTo ((j g) ∘ (j h)) (Set.univ : Set ℤ) := by exact (s6b g (Set.mem_univ _) h (Set.mem_univ _))
    -- 13.4. axi:group-closed a := g, b := h, from M3, M4
    have s13_4 : g * h ∈ (Set.univ : Set S) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := S) (a := g) (b := h) (Set.mem_univ _) (Set.mem_univ _))
    -- 13.5. calculation
    have r1623_1 : g * h ∈ (Set.univ : Set S) := by exact s13_4
    calc (j (g * h)) x = (j g ∘ j h) x := congrArg (fun u : ℤ → ℤ => u x) (funext (fun u => (LeanBridges.Functions.SameFunction.of_eq_heldTo (s13_3)).2 (Set.mem_univ u)))
      _ = (j g) ((j h) x) := by exact (Parley.Items.Stdlib.Functions.mun_composition_value (Y := (Set.univ : Set ℤ)) (X := (Set.univ : Set ℤ)) (f := j h) (g := j g) (x := x) (W := (Set.univ : Set ℤ)) (Set.mem_univ _) (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _))
  -- 14. axi:group-closed a := t, b := s, from 8, 10
  have s14 : t * s ∈ (Set.univ : Set S) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := S) (a := t) (b := s) (Set.mem_univ _) (Set.mem_univ _))
  -- 15. axi:group-closed a := t, b := t·s, from 10, 14
  have s15 : t * (t * s) ∈ (Set.univ : Set S) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := S) (a := t) (b := t * s) (Set.mem_univ _) (Set.mem_univ _))
  -- 16. proof
  have s16 : ∀ x : ℤ, (j (t * (t * s))) x = (j s) x := by
    intro x
    -- 16.1. instantiate x := x in line 11
    have s16_1 : (j s) x = x + 1 := by exact (s11 x)
    -- 16.2. calculation
    have s16_2 : (j (t * s)) x = -(x + 1) := by
      calc (j (t * s)) x = (j t) ((j s) x) := by exact (s13 t (Set.mem_univ _) s (Set.mem_univ _) x)
        _ = (j t) (x + 1) := congrArg (fun u : ℤ => (j t) u) s16_1
        _ = -(x + 1) := by exact (s12 (x + 1))
    -- 16.3. calculation
    calc (j (t * (t * s))) x = (j t) ((j (t * s)) x) := by exact (s13 t (Set.mem_univ _) (t * s) (Set.mem_univ _) x)
      _ = (j t) (-(x + 1)) := congrArg (fun u : ℤ => (j t) u) s16_2
      _ = -(-(x + 1)) := by exact (s12 (-(x + 1)))
      _ = x + 1 := by ring1
      _ = (j s) x := s16_1.symm
  -- 17. instantiate g := t·(t·s), h := s in line 6, from 8, 15, 16
  have s17 : t * (t * s) = s := by exact (s6c (t * (t * s)) (Set.mem_univ _) s (Set.mem_univ _) s16)
  -- 18. group algebra, from 8, 10, 17
  have s18 : t * t = (1 : S) := LeanBridges.Groups.multiplied_equation (1 : S) s⁻¹ s17 (by group_words) (by group_words)
  -- 19. axi:group-closed a := s, b := t·s, from 8, 14
  have s19 : s * (t * s) ∈ (Set.univ : Set S) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := S) (a := s) (b := t * s) (Set.mem_univ _) (Set.mem_univ _))
  -- 20. proof
  have s20 : ∀ x : ℤ, (j (s * (t * s))) x = (j t) x := by
    intro x
    -- 20.1. instantiate x := x in line 11
    have s20_1 : (j s) x = x + 1 := by exact (s11 x)
    -- 20.2. calculation
    have s20_2 : (j (t * s)) x = -(x + 1) := by
      calc (j (t * s)) x = (j t) ((j s) x) := by exact (s13 t (Set.mem_univ _) s (Set.mem_univ _) x)
        _ = (j t) (x + 1) := congrArg (fun u : ℤ => (j t) u) s20_1
        _ = -(x + 1) := by exact (s12 (x + 1))
    -- 20.3. calculation
    calc (j (s * (t * s))) x = (j s) ((j (t * s)) x) := by exact (s13 s (Set.mem_univ _) (t * s) (Set.mem_univ _) x)
      _ = (j s) (-(x + 1)) := congrArg (fun u : ℤ => (j s) u) s20_2
      _ = -(x + 1) + 1 := by exact (s11 (-(x + 1)))
      _ = -x := by ring1
      _ = (j t) x := by exact (s12 x).symm
  -- 21. instantiate g := s·(t·s), h := t in line 6, from 10, 19, 20
  have s21 : s * (t * s) = t := by exact (s6c (s * (t * s)) (Set.mem_univ _) t (Set.mem_univ _) s20)
  -- 22. exhibit, from 6, 8, 10, 11, 12, 13, 18, 21
  exact ⟨S, inferInstance, j, s6a, s, Set.mem_univ _, t, Set.mem_univ _, ⟨⟨⟨⟨s13, s11⟩, s12⟩, s18⟩, s21⟩⟩

end Parley.Proofs.Annals.UnitConjecture.MotionsOfTheIntegers
