module

public import Groups
public import Mathlib.Algebra.Group.Defs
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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Groups
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.FreeOnTwoLetters

lemma free_on_two_letters.{u} :
    (∃ F : Type u, ∃ _ : Group F, ∃ c ∈ (Set.univ : Set F), ∃ d ∈ (Set.univ : Set F), (∀ H ∈ 𝒫 (Set.univ : Set F), (LeanBridges.Groups.IsSubgroup H ∧ c ∈ H) ∧ d ∈ H → H = (Set.univ : Set F)) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), ∃ h : F → K, Set.MapsTo h (Set.univ : Set F) (Set.univ : Set K) ∧ ((h c = u ∧ h d = v) ∧ (∀ y ∈ (Set.univ : Set F), ∀ z ∈ (Set.univ : Set F), h (y * z) = h y * h z)))) := by
  -- 1. thm:free-group X := {1, 2}
  have s1 : ∃ F : Type u, ∃ _ : Group F, ∃ j : ℤ → F, Set.MapsTo j ({(1 : ℤ), (2 : ℤ)} : Set ℤ) (Set.univ : Set F) ∧ ((∀ H ∈ 𝒫 (Set.univ : Set F), LeanBridges.Groups.IsSubgroup H ∧ (∀ x ∈ ({(1 : ℤ), (2 : ℤ)} : Set ℤ), j x ∈ H) → H = (Set.univ : Set F)) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ f : ℤ → K, Set.MapsTo f ({(1 : ℤ), (2 : ℤ)} : Set ℤ) (Set.univ : Set K) → (∃ h : F → K, Set.MapsTo h (Set.univ : Set F) (Set.univ : Set K) ∧ ((∀ x ∈ ({(1 : ℤ), (2 : ℤ)} : Set ℤ), h (j x) = f x) ∧ (∀ y ∈ (Set.univ : Set F), ∀ z ∈ (Set.univ : Set F), h (y * z) = h y * h z))))) := by exact (Parley.Items.Stdlib.Groups.thm_free_group.{u} (X := ({(1 : ℤ), (2 : ℤ)} : Set ℤ)))
  -- 2. obtain F, e, j from line 1
  obtain ⟨F, _, j, s2a, ⟨s2b, s2c⟩⟩ := s1
  -- 3. def:pair x := 1, u := 1, w := 2
  have s3 : (1 : ℤ) ∈ ({(1 : ℤ), (2 : ℤ)} : Set ℤ) := ((Parley.Items.Stdlib.Sets.def_pair (u := (1 : ℤ)) (w := (2 : ℤ)) (x := (1 : ℤ)))).mpr (Or.inl (by norm_num))
  -- 4. def:pair x := 2, u := 1, w := 2
  have s4 : (2 : ℤ) ∈ ({(1 : ℤ), (2 : ℤ)} : Set ℤ) := ((Parley.Items.Stdlib.Sets.def_pair (u := (1 : ℤ)) (w := (2 : ℤ)) (x := (2 : ℤ)))).mpr (Or.inr (by norm_num))
  -- 5. mun:function-value f := j, x := 1, from 3
  have s5 : j (1 : ℤ) ∈ (Set.univ : Set F) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := ({(1 : ℤ), (2 : ℤ)} : Set ℤ)) (E := (Set.univ : Set F)) (f := j) (x := (1 : ℤ)) s3 (Set.mapsTo_univ _ _))
  -- 6. mun:function-value f := j, x := 2, from 4
  have s6 : j (2 : ℤ) ∈ (Set.univ : Set F) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := ({(1 : ℤ), (2 : ℤ)} : Set ℤ)) (E := (Set.univ : Set F)) (f := j) (x := (2 : ℤ)) s4 (Set.mapsTo_univ _ _))
  -- 7. proof
  have s7 : ∀ H ∈ 𝒫 (Set.univ : Set F), (LeanBridges.Groups.IsSubgroup H ∧ j (1 : ℤ) ∈ H) ∧ j (2 : ℤ) ∈ H → H = (Set.univ : Set F) := by
    intro H hK1
    intro hA1
    -- 7.1. proof
    have s7_1 : ∀ x ∈ ({(1 : ℤ), (2 : ℤ)} : Set ℤ), j x ∈ H := by
      intro x hK2
      -- 7.1.1. def:pair u := 1, w := 2, from K2
      have s7_1_1 : x = 1 ∨ x = 2 := by exact ((Parley.Items.Stdlib.Sets.def_pair (u := (1 : ℤ)) (w := (2 : ℤ)) (x := x))).mp hK2
      -- 7.1.2. cases, from 7.1.1
      rcases s7_1_1 with hC1 | hC2
      · skip
        -- 7.1.2.1. substitute 1 = x (C1) into A1
        exact Eq.subst (motive := (fun t : ℤ => j t ∈ H)) hC1.symm hA1.1.2
      · skip
        -- 7.1.2.2. substitute 2 = x (C2) into A1
        exact Eq.subst (motive := (fun t : ℤ => j t ∈ H)) hC2.symm hA1.2
    -- 7.2. instantiate H := H in line 2, from A1, K1, 7.1
    exact (s2b H hK1 ⟨hA1.1.1, s7_1⟩)
  -- 8. proof
  have s8 : ∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), ∃ h : F → K, Set.MapsTo h (Set.univ : Set F) (Set.univ : Set K) ∧ ((h (j (1 : ℤ)) = u ∧ h (j (2 : ℤ)) = v) ∧ (∀ y ∈ (Set.univ : Set F), ∀ z ∈ (Set.univ : Set F), h (y * z) = h y * h z)) := by
    intro K _
    intro u hK4
    intro v hK5
    set! f : ℤ → K := fun x : ℤ => @ite _ (x = 1) (Classical.propDecidable (x = 1)) u v with hD2
    -- 8.1. proof
    have s8_1 : ∀ x ∈ ({(1 : ℤ), (2 : ℤ)} : Set ℤ), f x ∈ (Set.univ : Set K) := by
      intro x hK6
      -- 8.1.1. axi:excluded-middle P := x = 1
      have s8_1_1 : x = 1 ∨ x ≠ 1 := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := x = 1))
      -- 8.1.2. cases, from 8.1.1
      rcases s8_1_1 with hC3 | hC4
      · skip
        -- 8.1.2.1. D2, from C3, K6
        have s8_1_2_1 : f x = u := by simp (disch := omega) only [hD2, ↓ite_eq_left hC3]
        -- 8.1.2.2. substitute u = f(x) (line 8.1.2.1) into K4
        exact Eq.subst (motive := (fun t : K => t ∈ (Set.univ : Set K))) s8_1_2_1.symm hK4
      · skip
        -- 8.1.2.3. D2, from C4, K6
        have s8_1_2_3 : f x = v := by simp (disch := omega) only [hD2, ↓ite_eq_right hC4]
        -- 8.1.2.4. substitute v = f(x) (line 8.1.2.3) into K5
        exact Eq.subst (motive := (fun t : K => t ∈ (Set.univ : Set K))) s8_1_2_3.symm hK5
    -- 8.2. proof
    have s8_2 : ∀ x ∈ ({(1 : ℤ), (2 : ℤ)} : Set ℤ), x = 1 → f x = u := by
      intro x hK7
      intro hA2
      -- 8.2.1. D2, from A2, K7
      simp (disch := omega) only [hD2, ↓ite_eq_left hA2]
    -- 8.3. mun:function-into, from 8.1
    have s8_3 : Set.MapsTo f ({(1 : ℤ), (2 : ℤ)} : Set ℤ) (Set.univ : Set K) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := f) (X := ({(1 : ℤ), (2 : ℤ)} : Set ℤ)) (Y := (Set.univ : Set K)) (by intro x _; exact Set.mem_univ _))
    -- 8.4. instantiate K := K, i := i, f := f in line 2, from K3, 8.3
    have s8_4 : ∃ h : F → K, Set.MapsTo h (Set.univ : Set F) (Set.univ : Set K) ∧ ((∀ x ∈ ({(1 : ℤ), (2 : ℤ)} : Set ℤ), h (j x) = f x) ∧ (∀ y ∈ (Set.univ : Set F), ∀ z ∈ (Set.univ : Set F), h (y * z) = h y * h z)) := by exact (s2c K inferInstance f (Set.mapsTo_univ _ _))
    -- 8.5. obtain h from line 8.4
    obtain ⟨h, s8_5a, ⟨s8_5b, s8_5c⟩⟩ := s8_4
    -- 8.6. arithmetic
    have s8_6 : (2 : ℤ) ≠ 1 := by norm_num
    -- 8.7. instantiate x := 1 in line 8.2, from 3
    have s8_7 : f (1 : ℤ) = u := by exact (s8_2 (1 : ℤ) s3 (by norm_num))
    -- 8.8. D2, from 4, 8.6
    have s8_8 : f (2 : ℤ) = v := by simp (disch := omega) only [hD2, ↓ite_eq_right s8_6]
    -- 8.9. calculation
    have s8_9 : h (j (1 : ℤ)) = u := by
      calc h (j (1 : ℤ)) = f (1 : ℤ) := by exact (s8_5b (1 : ℤ) s3)
        _ = u := s8_7
    -- 8.10. calculation
    have s8_10 : h (j (2 : ℤ)) = v := by
      calc h (j (2 : ℤ)) = f (2 : ℤ) := by exact (s8_5b (2 : ℤ) s4)
        _ = v := s8_8
    -- 8.11. exhibit, from 8.5, 8.9, 8.10
    exact ⟨h, Set.mapsTo_univ _ _, ⟨⟨s8_9, s8_10⟩, s8_5c⟩⟩
  -- 9. exhibit, from 2, 5, 6, 7, 8
  exact ⟨F, inferInstance, j (1 : ℤ), Set.mem_univ _, j (2 : ℤ), Set.mem_univ _, ⟨s7, s8⟩⟩

end Parley.Proofs.Annals.UnitConjecture.FreeOnTwoLetters
