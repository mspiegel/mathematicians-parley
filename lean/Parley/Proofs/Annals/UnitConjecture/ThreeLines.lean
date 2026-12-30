module

public import Functions
public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Annals.UnitConjecture.CarriedToTheIntegers
public import Parley.Proofs.Annals.UnitConjecture.MotionsOfTheIntegers

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.ThreeLines

lemma three_lines.{u} {P : Type u} [Group P] (a : P) (hH2 : a ∈ (Set.univ : Set P)) (b : P) (hH3 : b ∈ (Set.univ : Set P)) (hH4 : ((((a ∈ (Set.univ : Set P) ∧ b ∈ (Set.univ : Set P)) ∧ b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) ∧ a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) ∧ (∀ H ∈ 𝒫 (Set.univ : Set P), (LeanBridges.Groups.IsSubgroup H ∧ a ∈ H) ∧ b ∈ H → H = (Set.univ : Set P))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), v⁻¹ * u ^ (2 : ℤ) * v = u ^ (-2 : ℤ) ∧ u⁻¹ * v ^ (2 : ℤ) * u = v ^ (-2 : ℤ) → (∃ f : P → K, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set K) ∧ ((f a = u ∧ f b = v) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h))))) :
    (∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = x + 1)) ∧ (∀ x : ℤ, (F b) x = -x))) ∧ (∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = -x)) ∧ (∀ x : ℤ, (F b) x = x + 1))) ∧ (∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = -x)) ∧ (∀ x : ℤ, (F b) x = -(x + 1)))) := by
  -- 1. lem:motions-of-the-integers
  have s1 : ∃ S : Type u, ∃ _ : Group S, ∃ j : S → ℤ → ℤ, Set.MapsTo j (Set.univ : Set S) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (∃ s ∈ (Set.univ : Set S), ∃ t ∈ (Set.univ : Set S), ((((∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S), ∀ x : ℤ, (j (g * h)) x = (j g) ((j h) x)) ∧ (∀ x : ℤ, (j s) x = x + 1)) ∧ (∀ x : ℤ, (j t) x = -x)) ∧ t * t = (1 : S)) ∧ s * (t * s) = t) := by exact Parley.Proofs.Annals.UnitConjecture.MotionsOfTheIntegers.motions_of_the_integers.{u}
  -- 2. obtain S, i, j, s, t from line 1
  obtain ⟨S, _, j, s2a, s, s2b, t, s2c, ⟨⟨⟨⟨s2d, s2e⟩, s2f⟩, s2g⟩, s2h⟩⟩ := s1
  -- 3. axi:group-closed a := t, b := s, from 2
  have s3 : t * s ∈ (Set.univ : Set S) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := S) (a := t) (b := s) (Set.mem_univ _) (Set.mem_univ _))
  -- 4. group algebra, from 2
  have s4 : s * t = t * s⁻¹ := LeanBridges.Groups.multiplied_equation (1 : S) s⁻¹ s2h (by group_words) (by group_words)
  -- 5. calculation
  have s5 : t⁻¹ * s ^ (2 : ℤ) * t = s ^ (-2 : ℤ) := by
    calc t⁻¹ * s ^ (2 : ℤ) * t = t⁻¹ * s * (s * t) := by group_words
      _ = t⁻¹ * s * (t * s⁻¹) := congrArg (fun u : S => t⁻¹ * s * u) s4
      _ = t⁻¹ * (s * t) * s⁻¹ := by group_words
      _ = t⁻¹ * (t * s⁻¹) * s⁻¹ := congrArg (fun u : S => t⁻¹ * u * s⁻¹) s4
      _ = s ^ (-2 : ℤ) := by group_words
  -- 6. group algebra, from 2
  have s6 : t ^ (-2 : ℤ) = (1 : S) := LeanBridges.Groups.multiplied_equation (1 : S) (t ^ (-2 : ℤ)) (Eq.symm s2g) (by group_words) (by group_words)
  -- 7. calculation
  have s7 : s⁻¹ * t ^ (2 : ℤ) * s = t ^ (-2 : ℤ) := by
    calc s⁻¹ * t ^ (2 : ℤ) * s = (1 : S) := LeanBridges.Groups.multiplied_equation s⁻¹ s s2g (by group_words) (by group_words)
      _ = t ^ (-2 : ℤ) := s6.symm
  -- 8. calculation
  have s8 : t * s * (t * s) = (1 : S) := by
    calc t * s * (t * s) = t * t := LeanBridges.Groups.multiplied_equation t (1 : S) s2h (by group_words) (by group_words)
      _ = (1 : S) := s2g
  -- 9. calculation
  have s9 : (t * s)⁻¹ * t ^ (2 : ℤ) * (t * s) = t ^ (-2 : ℤ) := by
    calc (t * s)⁻¹ * t ^ (2 : ℤ) * (t * s) = (1 : S) := LeanBridges.Groups.multiplied_equation s⁻¹ s s2g (by group_words) (by group_words)
      _ = t ^ (-2 : ℤ) := s6.symm
  -- 10. group algebra, from 2, 8
  have s10 : (t * s) ^ (-2 : ℤ) = (1 : S) := LeanBridges.Groups.multiplied_equation (1 : S) (s⁻¹ * t⁻¹ * s⁻¹ * t⁻¹) (Eq.symm s8) (by group_words) (by group_words)
  -- 11. calculation
  have s11 : t⁻¹ * (t * s) ^ (2 : ℤ) * t = (t * s) ^ (-2 : ℤ) := by
    calc t⁻¹ * (t * s) ^ (2 : ℤ) * t = (1 : S) := LeanBridges.Groups.multiplied_equation t⁻¹ t s8 (by group_words) (by group_words)
      _ = (t * s) ^ (-2 : ℤ) := s10.symm
  -- 12. lem:carried-to-the-integers u := s, v := t, from H2, H3, H4, 2, 5, 7
  have s12 : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = (j s) x)) ∧ (∀ x : ℤ, (F b) x = (j t) x)) := by exact (Parley.Proofs.Annals.UnitConjecture.CarriedToTheIntegers.carried_to_the_integers.{u} (P := P) (S := S) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 (j := j) s2a s2d (u := s) (Set.mem_univ _) (v := t) (Set.mem_univ _) s5 s7)
  -- 13. obtain E from line 12
  obtain ⟨E, s13a, ⟨⟨s13b, s13c⟩, s13d⟩⟩ := s12
  -- 14. proof
  have s14 : ∀ x : ℤ, (E a) x = x + 1 := by
    intro x
    -- 14.1. calculation
    calc (E a) x = (j s) x := by exact (s13c x)
      _ = x + 1 := by exact (s2e x)
  -- 15. proof
  have s15 : ∀ x : ℤ, (E b) x = -x := by
    intro x
    -- 15.1. calculation
    calc (E b) x = (j t) x := by exact (s13d x)
      _ = -x := by exact (s2f x)
  -- 16. exhibit, from 13, 14, 15
  have s16 : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = x + 1)) ∧ (∀ x : ℤ, (F b) x = -x)) := ⟨E, s13a, ⟨⟨s13b, s14⟩, s15⟩⟩
  -- 17. lem:carried-to-the-integers u := t, v := s, from H2, H3, H4, 2, 5, 7
  have s17 : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = (j t) x)) ∧ (∀ x : ℤ, (F b) x = (j s) x)) := by exact (Parley.Proofs.Annals.UnitConjecture.CarriedToTheIntegers.carried_to_the_integers.{u} (P := P) (S := S) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 (j := j) s2a s2d (u := t) (Set.mem_univ _) (v := s) (Set.mem_univ _) s7 s5)
  -- 18. obtain F from line 17
  obtain ⟨F, s18a, ⟨⟨s18b, s18c⟩, s18d⟩⟩ := s17
  -- 19. proof
  have s19 : ∀ x : ℤ, (F a) x = -x := by
    intro x
    -- 19.1. calculation
    calc (F a) x = (j t) x := by exact (s18c x)
      _ = -x := by exact (s2f x)
  -- 20. proof
  have s20 : ∀ x : ℤ, (F b) x = x + 1 := by
    intro x
    -- 20.1. calculation
    calc (F b) x = (j s) x := by exact (s18d x)
      _ = x + 1 := by exact (s2e x)
  -- 21. exhibit, from 18, 19, 20
  have s21 : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = -x)) ∧ (∀ x : ℤ, (F b) x = x + 1)) := ⟨F, s18a, ⟨⟨s18b, s19⟩, s20⟩⟩
  -- 22. lem:carried-to-the-integers u := t, v := t·s, from H2, H3, H4, 2, 3, 9, 11
  have s22 : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = (j t) x)) ∧ (∀ x : ℤ, (F b) x = (j (t * s)) x)) := by exact (Parley.Proofs.Annals.UnitConjecture.CarriedToTheIntegers.carried_to_the_integers.{u} (P := P) (S := S) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 (j := j) s2a s2d (u := t) (Set.mem_univ _) (v := t * s) (Set.mem_univ _) s9 s11)
  -- 23. obtain H from line 22
  obtain ⟨H, s23a, ⟨⟨s23b, s23c⟩, s23d⟩⟩ := s22
  -- 24. proof
  have s24 : ∀ x : ℤ, (H a) x = -x := by
    intro x
    -- 24.1. calculation
    calc (H a) x = (j t) x := by exact (s23c x)
      _ = -x := by exact (s2f x)
  -- 25. proof
  have s25 : ∀ x : ℤ, (H b) x = -(x + 1) := by
    intro x
    -- 25.1. instantiate x := x in line 2
    have s25_1 : (j s) x = x + 1 := by exact (s2e x)
    -- 25.2. calculation
    calc (H b) x = (j (t * s)) x := by exact (s23d x)
      _ = (j t) ((j s) x) := by exact (s2d t (Set.mem_univ _) s (Set.mem_univ _) x)
      _ = (j t) (x + 1) := congrArg (fun u : ℤ => (j t) u) s25_1
      _ = -(x + 1) := by exact (s2f (x + 1))
  -- 26. exhibit, from 23, 24, 25
  have s26 : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = -x)) ∧ (∀ x : ℤ, (F b) x = -(x + 1))) := ⟨H, s23a, ⟨⟨s23b, s24⟩, s25⟩⟩
  -- 27. join 16, 21, 26
  have s27a : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = x + 1)) ∧ (∀ x : ℤ, (F b) x = -x)) := s16
  have s27b : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = -x)) ∧ (∀ x : ℤ, (F b) x = x + 1)) := s21
  have s27c : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = -x)) ∧ (∀ x : ℤ, (F b) x = -(x + 1))) := s26
  exact ⟨s27a, s27b, s27c⟩

end Parley.Proofs.Annals.UnitConjecture.ThreeLines
