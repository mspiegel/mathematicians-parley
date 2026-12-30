module

public import Groups
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Proofs.Annals.UnitConjecture
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Groups
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Annals.UnitConjecture.FreeOnTwoLetters
public import Parley.Proofs.Annals.UnitConjecture.RelatorInTheGroup
public import Parley.Proofs.Annals.UnitConjecture.RelatorKept
public import Parley.Proofs.Annals.UnitConjecture.TakenIntoASubgroup

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.TheGroupExists

theorem the_group_exists.{u} :
    (∃ P : Type u, ∃ _ : Group P, ∃ a ∈ (Set.univ : Set P), ∃ b ∈ (Set.univ : Set P), ((((a ∈ (Set.univ : Set P) ∧ b ∈ (Set.univ : Set P)) ∧ b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) ∧ a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) ∧ (∀ H ∈ 𝒫 (Set.univ : Set P), (LeanBridges.Groups.IsSubgroup H ∧ a ∈ H) ∧ b ∈ H → H = (Set.univ : Set P))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), v⁻¹ * u ^ (2 : ℤ) * v = u ^ (-2 : ℤ) ∧ u⁻¹ * v ^ (2 : ℤ) * u = v ^ (-2 : ℤ) → (∃ f : P → K, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set K) ∧ ((f a = u ∧ f b = v) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h))))) := by
  -- 1. lem:free-on-two-letters
  have s1 : ∃ F : Type u, ∃ _ : Group F, ∃ c ∈ (Set.univ : Set F), ∃ d ∈ (Set.univ : Set F), (∀ H ∈ 𝒫 (Set.univ : Set F), (LeanBridges.Groups.IsSubgroup H ∧ c ∈ H) ∧ d ∈ H → H = (Set.univ : Set F)) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), ∃ h : F → K, Set.MapsTo h (Set.univ : Set F) (Set.univ : Set K) ∧ ((h c = u ∧ h d = v) ∧ (∀ y ∈ (Set.univ : Set F), ∀ z ∈ (Set.univ : Set F), h (y * z) = h y * h z))) := by exact Parley.Proofs.Annals.UnitConjecture.FreeOnTwoLetters.free_on_two_letters.{u}
  -- 2. obtain F, i, c, d from line 1
  obtain ⟨F, _, c, s2a, d, s2b, ⟨s2c, s2d⟩⟩ := s1
  set! r : F := d⁻¹ * c ^ (2 : ℤ) * d * (c ^ (-2 : ℤ))⁻¹ with hD2
  set! s : F := c⁻¹ * d ^ (2 : ℤ) * c * (d ^ (-2 : ℤ))⁻¹ with hD3
  set! R : Set F := ({r, s} : Set F) with hD4
  have hD4_finite : R.Finite := by rw [hD4]; exact Set.toFinite _
  -- 3. lem:relator-in-the-group G := F, from D2, 2
  have s3 : r ∈ (Set.univ : Set F) := by exact (Parley.Proofs.Annals.UnitConjecture.RelatorInTheGroup.relator_in_the_group (G := F) (c := c) (Set.mem_univ _) (d := d) (Set.mem_univ _))
  -- 4. lem:relator-in-the-group G := F, c := d, d := c, from D3, 2
  have s4 : s ∈ (Set.univ : Set F) := by exact (Parley.Proofs.Annals.UnitConjecture.RelatorInTheGroup.relator_in_the_group (G := F) (c := d) (Set.mem_univ _) (d := c) (Set.mem_univ _))
  -- 5. mun:pair-subset, from 3, 4
  have s5 : ({r, s} : Set F) ⊆ (Set.univ : Set F) := by exact (Parley.Items.Stdlib.Sets.mun_pair_subset (X := (Set.univ : Set F)) (a := r) (b := s) (Set.mem_univ _) (Set.mem_univ _))
  -- 6. substitute {r, s} = R (D4) into line 5
  have s6 : R ⊆ (Set.univ : Set F) := Eq.subst (motive := (fun t : Set F => t ∈ 𝒫 (Set.univ : Set F))) hD4.symm s5
  -- 7. thm:quotient-group G := F, from 6
  have s7 : ∃ P : Type u, ∃ _ : Group P, ∃ q : F → P, Set.MapsTo q (Set.univ : Set F) (Set.univ : Set P) ∧ ((((∀ g ∈ (Set.univ : Set F), ∀ h ∈ (Set.univ : Set F), q (g * h) = q g * q h) ∧ (∀ y ∈ (Set.univ : Set P), ∃ g ∈ (Set.univ : Set F), y = q g)) ∧ (∀ x ∈ R, q x = (1 : P))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ f : F → K, Set.MapsTo f (Set.univ : Set F) (Set.univ : Set K) → (∀ g ∈ (Set.univ : Set F), ∀ h ∈ (Set.univ : Set F), f (g * h) = f g * f h) ∧ (∀ x ∈ R, f x = (1 : K)) → (∃ k : P → K, Set.MapsTo k (Set.univ : Set P) (Set.univ : Set K) ∧ ((∀ g ∈ (Set.univ : Set F), k (q g) = f g) ∧ (∀ y ∈ (Set.univ : Set P), ∀ z ∈ (Set.univ : Set P), k (y * z) = k y * k z))))) := by exact (Parley.Items.Stdlib.Groups.thm_quotient_group.{u} (G := F) (R := R) s6)
  -- 8. obtain P, e, q from line 7
  obtain ⟨P, _, q, s8a, ⟨⟨⟨s8b, s8c⟩, s8d⟩, s8e⟩⟩ := s7
  -- 9. mun:function-value f := q, x := c, from 2
  have s9 : q c ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := (Set.univ : Set F)) (E := (Set.univ : Set P)) (f := q) (x := c) (Set.mem_univ _) (Set.mapsTo_univ _ _))
  -- 10. mun:function-value f := q, x := d, from 2
  have s10 : q d ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := (Set.univ : Set F)) (E := (Set.univ : Set P)) (f := q) (x := d) (Set.mem_univ _) (Set.mapsTo_univ _ _))
  -- 11. inspection, from D4
  have s11 : r ∈ R := by simp [hD4]
  -- 12. inspection, from D4
  have s12 : s ∈ R := by simp [hD4]
  -- 13. instantiate x := r in line 8, from 11
  have s13 : q r = (1 : P) := by exact (s8d r s11)
  -- 14. instantiate x := s in line 8, from 12
  have s14 : q s = (1 : P) := by exact (s8d s s12)
  -- 15. lem:relator-kept G := F, K := P, f := q, from D2, 2, 8, 13
  have s15 : (q d)⁻¹ * q c ^ (2 : ℤ) * q d = q c ^ (-2 : ℤ) := by exact ((Parley.Proofs.Annals.UnitConjecture.RelatorKept.relator_kept (G := F) (K := P) (f := q) (Set.mapsTo_univ _ _) s8b (c := c) (Set.mem_univ _) (d := d) (Set.mem_univ _))).mp s13
  -- 16. lem:relator-kept G := F, K := P, f := q, c := d, d := c, from D3, 2, 8, 14
  have s16 : (q c)⁻¹ * q d ^ (2 : ℤ) * q c = q d ^ (-2 : ℤ) := by exact ((Parley.Proofs.Annals.UnitConjecture.RelatorKept.relator_kept (G := F) (K := P) (f := q) (Set.mapsTo_univ _ _) s8b (c := d) (Set.mem_univ _) (d := c) (Set.mem_univ _))).mp s14
  -- 17. proof
  have s17 : ∀ H ∈ 𝒫 (Set.univ : Set P), (LeanBridges.Groups.IsSubgroup H ∧ q c ∈ H) ∧ q d ∈ H → H = (Set.univ : Set P) := by
    intro H hK1
    intro hA1
    set! S : Set F := {g ∈ (Set.univ : Set F) | q g ∈ H} with hD5
    -- 17.1. lem:taken-into-a-subgroup G := F, K := P, f := q, from A1, D5, 8
    have s17_1 : LeanBridges.Groups.IsSubgroup S := by exact (Parley.Proofs.Annals.UnitConjecture.TakenIntoASubgroup.taken_into_a_subgroup (G := F) (K := P) (f := q) (Set.mapsTo_univ _ _) s8b (H := hA1.1.1.subgroup))
    -- 17.2. mun:set-builder-subset, from D5
    have s17_2 : S ⊆ (Set.univ : Set F) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun g : F => q g ∈ H)) (X := (Set.univ : Set F)))
    -- 17.3. def:set-builder u := c, from A1, D5, 2
    have s17_3 : c ∈ S := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : F => q g ∈ H)) (X := (Set.univ : Set F)) (u := c))).mpr ⟨Set.mem_univ _, hA1.1.2⟩
    -- 17.4. def:set-builder u := d, from A1, D5, 2
    have s17_4 : d ∈ S := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : F => q g ∈ H)) (X := (Set.univ : Set F)) (u := d))).mpr ⟨Set.mem_univ _, hA1.2⟩
    -- 17.5. instantiate H := S in line 2, from 17.1, 17.2, 17.3, 17.4
    have s17_5 : S = (Set.univ : Set F) := by exact (s2c S s17_2 ⟨⟨s17_1, s17_3⟩, s17_4⟩)
    -- 17.6. proof
    have s17_6 : ∀ y ∈ (Set.univ : Set P), y ∈ H := by
      intro y hK2
      -- 17.6.1. instantiate y := y in line 8, from K2
      have s17_6_1 : ∃ g ∈ (Set.univ : Set F), y = q g := by exact (s8c y (Set.mem_univ _))
      -- 17.6.2. obtain g from line 17.6.1
      obtain ⟨g, s17_6_2a, s17_6_2b⟩ := s17_6_1
      -- 17.6.3. substitute F = S (line 17.5) into line 17.6.2
      have s17_6_3 : g ∈ S := Eq.subst (motive := (fun t : Set F => g ∈ t)) s17_5.symm s17_6_2a
      -- 17.6.4. def:set-builder u := g, from D5, 17.6.3
      have s17_6_4 : q g ∈ H := by
        have hI : q g ∈ H := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : F => q g ∈ H)) (X := (Set.univ : Set F)) (u := g))).mp s17_6_3).2)
        exact hI
      -- 17.6.5. substitute q(g) = y (line 17.6.2) into line 17.6.4
      exact Eq.subst (motive := (fun t : P => t ∈ H)) s17_6_2b.symm s17_6_4
    -- 17.7. def:subset, from 17.6
    have s17_7 : (Set.univ : Set P) ⊆ H := ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.univ : Set P)) (Y := H))).mpr s17_6
    -- 17.8. mun:subset-antisymmetric, from K1, 17.7
    exact (Parley.Items.Stdlib.Sets.mun_subset_antisymmetric (X := H) (Y := (Set.univ : Set P)) hK1 s17_7)
  -- 18. proof
  have s18 : ∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), v⁻¹ * u ^ (2 : ℤ) * v = u ^ (-2 : ℤ) ∧ u⁻¹ * v ^ (2 : ℤ) * u = v ^ (-2 : ℤ) → (∃ f : P → K, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set K) ∧ ((f (q c) = u ∧ f (q d) = v) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h))) := by
    intro K _
    intro u hK4
    intro v hK5
    intro hA2
    -- 18.1. instantiate K := K, j := j, u := u, v := v in line 2, from K3, K4, K5
    have s18_1 : ∃ p : F → K, Set.MapsTo p (Set.univ : Set F) (Set.univ : Set K) ∧ ((p c = u ∧ p d = v) ∧ (∀ y ∈ (Set.univ : Set F), ∀ z ∈ (Set.univ : Set F), p (y * z) = p y * p z)) := by exact (s2d K inferInstance u (Set.mem_univ _) v (Set.mem_univ _))
    -- 18.2. obtain p from line 18.1
    obtain ⟨p, s18_2a, ⟨⟨s18_2b, s18_2c⟩, s18_2d⟩⟩ := s18_1
    -- 18.3. substitute
    have s18_3 : (p d)⁻¹ * p c ^ (2 : ℤ) * p d = p c ^ (-2 : ℤ) := by
      have c1 : v = p d := congrArg (fun t : K => t) s18_2c.symm
      have row1 : (p d)⁻¹ * u ^ (2 : ℤ) * p d = u ^ (-2 : ℤ) := Eq.subst (motive := (fun t : K => t⁻¹ * u ^ (2 : ℤ) * t = u ^ (-2 : ℤ))) c1 hA2.1
      have c2 : u = p c := congrArg (fun t : K => t) s18_2b.symm
      have row2 : (p d)⁻¹ * p c ^ (2 : ℤ) * p d = p c ^ (-2 : ℤ) := Eq.subst (motive := (fun t : K => (p d)⁻¹ * t ^ (2 : ℤ) * p d = t ^ (-2 : ℤ))) c2 row1
      exact row2
    -- 18.4. substitute
    have s18_4 : (p c)⁻¹ * p d ^ (2 : ℤ) * p c = p d ^ (-2 : ℤ) := by
      have c1 : u = p c := congrArg (fun t : K => t) s18_2b.symm
      have row1 : (p c)⁻¹ * v ^ (2 : ℤ) * p c = v ^ (-2 : ℤ) := Eq.subst (motive := (fun t : K => t⁻¹ * v ^ (2 : ℤ) * t = v ^ (-2 : ℤ))) c1 hA2.2
      have c2 : v = p d := congrArg (fun t : K => t) s18_2c.symm
      have row2 : (p c)⁻¹ * p d ^ (2 : ℤ) * p c = p d ^ (-2 : ℤ) := Eq.subst (motive := (fun t : K => (p c)⁻¹ * t ^ (2 : ℤ) * p c = t ^ (-2 : ℤ))) c2 row1
      exact row2
    -- 18.5. lem:relator-kept G := F, K := K, f := p, from D2, 2, 18.2, 18.3
    have s18_5 : p r = (1 : K) := ((Parley.Proofs.Annals.UnitConjecture.RelatorKept.relator_kept (G := F) (K := K) (f := p) (Set.mapsTo_univ _ _) s18_2d (c := c) (Set.mem_univ _) (d := d) (Set.mem_univ _))).mpr s18_3
    -- 18.6. lem:relator-kept G := F, K := K, f := p, c := d, d := c, from D3, 2, 18.2, 18.4
    have s18_6 : p s = (1 : K) := ((Parley.Proofs.Annals.UnitConjecture.RelatorKept.relator_kept (G := F) (K := K) (f := p) (Set.mapsTo_univ _ _) s18_2d (c := d) (Set.mem_univ _) (d := c) (Set.mem_univ _))).mpr s18_4
    -- 18.7. proof
    have s18_7 : ∀ x ∈ R, p x = (1 : K) := by
      intro x hK6
      -- 18.7.1. def:pair, from D4, K6
      have s18_7_1 : x = r ∨ x = s := by exact ((Parley.Items.Stdlib.Sets.def_pair (u := r) (w := s) (x := x))).mp hK6
      -- 18.7.2. cases, from 18.7.1
      rcases s18_7_1 with hC1 | hC2
      · skip
        -- 18.7.2.1. substitute r = x (C1) into line 18.5
        exact Eq.subst (motive := (fun t : F => p t = (1 : K))) hC1.symm s18_5
      · skip
        -- 18.7.2.2. substitute s = x (C2) into line 18.6
        exact Eq.subst (motive := (fun t : F => p t = (1 : K))) hC2.symm s18_6
    -- 18.8. instantiate K := K, j := j, f := p in line 8, from K3, 18.2, 18.7
    have s18_8 : ∃ k : P → K, Set.MapsTo k (Set.univ : Set P) (Set.univ : Set K) ∧ ((∀ g ∈ (Set.univ : Set F), k (q g) = p g) ∧ (∀ y ∈ (Set.univ : Set P), ∀ z ∈ (Set.univ : Set P), k (y * z) = k y * k z)) := by exact (s8e K inferInstance p (Set.mapsTo_univ _ _) ⟨s18_2d, s18_7⟩)
    -- 18.9. obtain k from line 18.8
    obtain ⟨k, s18_9a, ⟨s18_9b, s18_9c⟩⟩ := s18_8
    -- 18.10. calculation
    have s18_10 : k (q c) = u := by
      calc k (q c) = p c := by exact (s18_9b c (Set.mem_univ _))
        _ = u := s18_2b
    -- 18.11. calculation
    have s18_11 : k (q d) = v := by
      calc k (q d) = p d := by exact (s18_9b d (Set.mem_univ _))
        _ = v := s18_2c
    -- 18.12. exhibit, from 18.9, 18.10, 18.11
    exact ⟨k, Set.mapsTo_univ _ _, ⟨⟨s18_10, s18_11⟩, s18_9c⟩⟩
  -- 19. D1, from 9, 10, 15, 16, 17, 18
  have s19 : ((((q c ∈ (Set.univ : Set P) ∧ q d ∈ (Set.univ : Set P)) ∧ (q d)⁻¹ * q c ^ (2 : ℤ) * q d = q c ^ (-2 : ℤ)) ∧ (q c)⁻¹ * q d ^ (2 : ℤ) * q c = q d ^ (-2 : ℤ)) ∧ (∀ H ∈ 𝒫 (Set.univ : Set P), (LeanBridges.Groups.IsSubgroup H ∧ q c ∈ H) ∧ q d ∈ H → H = (Set.univ : Set P))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), v⁻¹ * u ^ (2 : ℤ) * v = u ^ (-2 : ℤ) ∧ u⁻¹ * v ^ (2 : ℤ) * u = v ^ (-2 : ℤ) → (∃ f : P → K, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set K) ∧ ((f (q c) = u ∧ f (q d) = v) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h)))) := ⟨⟨⟨⟨⟨Set.mem_univ _, Set.mem_univ _⟩, s15⟩, s16⟩, s17⟩, s18⟩
  -- 20. exhibit, from 8, 9, 10, 19
  exact ⟨P, inferInstance, q c, Set.mem_univ _, q d, Set.mem_univ _, s19⟩

end Parley.Proofs.Annals.UnitConjecture.TheGroupExists
