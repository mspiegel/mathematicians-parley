module

public import Functions
public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Annals.UnitConjecture.NoWayBack
public import Parley.Proofs.Annals.UnitConjecture.NormalForm
public import Parley.Proofs.Annals.UnitConjecture.OneMore
public import Parley.Proofs.Annals.UnitConjecture.TheFirstLine
public import Parley.Proofs.Annals.UnitConjecture.TheSecondLine
public import Parley.Proofs.Annals.UnitConjecture.TheThirdLine
public import Parley.Proofs.Annals.UnitConjecture.ThreeLines

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.OnlyTheIdentity

lemma only_the_identity.{u} {P : Type u} [Group P] (a : P) (hH2 : a ∈ (Set.univ : Set P)) (b : P) (hH3 : b ∈ (Set.univ : Set P)) (hH4 : ((((a ∈ (Set.univ : Set P) ∧ b ∈ (Set.univ : Set P)) ∧ b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) ∧ a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) ∧ (∀ H ∈ 𝒫 (Set.univ : Set P), (LeanBridges.Groups.IsSubgroup H ∧ a ∈ H) ∧ b ∈ H → H = (Set.univ : Set P))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), v⁻¹ * u ^ (2 : ℤ) * v = u ^ (-2 : ℤ) ∧ u⁻¹ * v ^ (2 : ℤ) * u = v ^ (-2 : ℤ) → (∃ f : P → K, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set K) ∧ ((f a = u ∧ f b = v) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h))))) (g : P) (hH5 : g ∈ (Set.univ : Set P)) (n : ℤ) (hH6 : 0 < n) (hH7 : g ^ n = (1 : P)) :
    g = (1 : P) := by
  -- 1. lem:three-lines, from H2, H3, H4
  have s1a : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = x + 1)) ∧ (∀ x : ℤ, (F b) x = -x)) := by exact (Parley.Proofs.Annals.UnitConjecture.ThreeLines.three_lines.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4).1
  have s1b : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = -x)) ∧ (∀ x : ℤ, (F b) x = x + 1)) := by exact (Parley.Proofs.Annals.UnitConjecture.ThreeLines.three_lines.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4).2.1
  have s1c : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = -x)) ∧ (∀ x : ℤ, (F b) x = -(x + 1))) := by exact (Parley.Proofs.Annals.UnitConjecture.ThreeLines.three_lines.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4).2.2
  -- 2. restate 1
  have s2 : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = x + 1)) ∧ (∀ x : ℤ, (F b) x = -x)) := by exact s1a
  -- 3. obtain E from line 2
  obtain ⟨E, s3a, ⟨⟨s3b, s3c⟩, s3d⟩⟩ := s2
  -- 4. restate 1
  have s4 : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = -x)) ∧ (∀ x : ℤ, (F b) x = x + 1)) := by exact s1b
  -- 5. obtain F from line 4
  obtain ⟨F, s5a, ⟨⟨s5b, s5c⟩, s5d⟩⟩ := s4
  -- 6. restate 1
  have s6 : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = -x)) ∧ (∀ x : ℤ, (F b) x = -(x + 1))) := by exact s1c
  -- 7. obtain H from line 6
  obtain ⟨H, s7a, ⟨⟨s7b, s7c⟩, s7d⟩⟩ := s6
  -- 8. lem:normal-form, from H2, H3, H4, H5
  have s8 : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ s ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ t ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), g = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s * b ^ t := by exact (Parley.Proofs.Annals.UnitConjecture.NormalForm.normal_form.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 (g := g) (Set.mem_univ _))
  -- 9. obtain i, j, k, s, t from line 8
  obtain ⟨i, j, k, s, s9a, t, s9b, s9c⟩ := s8
  set! w : P := a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) with hD2
  -- 10. lem:the-first-line G := P, F := E, from D2, H2, H3, 3
  have s10 : ∀ x : ℤ, (E w) x = x + 2 * i := by exact (Parley.Proofs.Annals.UnitConjecture.TheFirstLine.the_first_line (G := P) (F := E) s3a s3b (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s3c s3d (i := i) (j := j) (k := k))
  -- 11. lem:the-second-line G := P, from D2, H2, H3, 5
  have s11 : ∀ x : ℤ, (F w) x = x + 2 * j := by exact (Parley.Proofs.Annals.UnitConjecture.TheSecondLine.the_second_line (G := P) (F := F) s5a s5b (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s5c s5d (i := i) (j := j) (k := k))
  -- 12. lem:the-third-line G := P, F := H, from D2, H2, H3, 7
  have s12 : ∀ x : ℤ, (H w) x = x + 2 * k := by exact (Parley.Proofs.Annals.UnitConjecture.TheThirdLine.the_third_line (G := P) (F := H) s7a s7b (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s7c s7d (i := i) (j := j) (k := k))
  -- 13. mun:power-closed g := a, n := 2i, from H2
  have s13 : a ^ (2 * i) ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := P) (g := a) (Set.mem_univ _) (n := 2 * i))
  -- 14. mun:power-closed g := b, n := 2j, from H3
  have s14 : b ^ (2 * j) ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := P) (g := b) (Set.mem_univ _) (n := 2 * j))
  -- 15. axi:group-closed, from H2, H3
  have s15 : a * b ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := P) (a := a) (b := b) (Set.mem_univ _) (Set.mem_univ _))
  -- 16. mun:power-closed g := a·b, n := 2k, from 15
  have s16 : (a * b) ^ (2 * k) ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := P) (g := a * b) (Set.mem_univ _) (n := 2 * k))
  -- 17. axi:group-closed a := a^(2i), b := b^(2j), from 13, 14
  have s17 : a ^ (2 * i) * b ^ (2 * j) ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := P) (a := a ^ (2 * i)) (b := b ^ (2 * j)) (Set.mem_univ _) (Set.mem_univ _))
  -- 18. axi:group-closed a := a^(2i)·b^(2j), b := (a·b)^(2k), from D2, 16, 17
  have s18 : w ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := P) (a := a ^ (2 * i) * b ^ (2 * j)) (b := (a * b) ^ (2 * k)) (Set.mem_univ _) (Set.mem_univ _))
  -- 19. substitute a^(2i)·b^(2j)·(a·b)^(2k) = w (D2) into line 9
  have s19 : g = w * a ^ s * b ^ t := Eq.subst (motive := (fun u : P => g = u * a ^ s * b ^ t)) hD2.symm s9c
  -- 20. proof
  have s20 : ∀ x : ℤ, (H (a * b)) x = x + 1 := by
    intro x
    -- 20.1. instantiate x := x in line 7
    have s20_1 : (H b) x = -(x + 1) := by exact (s7d x)
    -- 20.2. calculation
    calc (H (a * b)) x = (H a) ((H b) x) := by exact (s7b a (Set.mem_univ _) b (Set.mem_univ _) x)
      _ = (H a) (-(x + 1)) := congrArg (fun u : ℤ => (H a) u) s20_1
      _ = -(-(x + 1)) := by exact (s7c (-(x + 1)))
      _ = x + 1 := by ring1
  -- 21. inspection, from 9
  have s21 : s = 0 ∨ s = 1 := by (have hyp := s9a; simp only [s9c, Set.mem_insert_iff, Set.mem_singleton_iff] at hyp; tauto)
  -- 22. inspection, from 9
  have s22 : t = 0 ∨ t = 1 := by (have hyp := s9b; simp only [s9c, Set.mem_insert_iff, Set.mem_singleton_iff] at hyp; tauto)
  -- 23. cases, from 21
  rcases s21 with hC1 | hC4
  · skip
    -- 23.1. cases, from 22
    rcases s22 with hC2 | hC3
    · skip
      -- 23.1.1. calculation
      have s23_1_1 : g = w := by
        calc g = w * a ^ s * b ^ t := s19
          _ = w * a ^ (0 : ℤ) * b ^ t := by (have hyp := congrArg (fun u : ℤ => w * a ^ u * b ^ t) hC1; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = w * a ^ (0 : ℤ) * b ^ (0 : ℤ) := by (have hyp := congrArg (fun u : ℤ => w * a ^ (0 : ℤ) * b ^ u) hC2; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = w := by group_words
      -- 23.1.2. substitute g = w (line 23.1.1) into H7
      have s23_1_2 : w ^ n = (1 : P) := Eq.subst (motive := (fun u : P => u ^ n = (1 : P))) s23_1_1 hH7
      -- 23.1.3. lem:no-way-back G := P, F := E, g := w, c := 2i, from 3, 10, 18, 23.1.2
      have s23_1_3 : 2 * i = 0 := by exact (Parley.Proofs.Annals.UnitConjecture.NoWayBack.no_way_back (G := P) (F := E) s3a s3b (g := w) (Set.mem_univ _) (c := 2 * i) s10 (n := n) hH6 s23_1_2)
      -- 23.1.4. algebra, from 23.1.3
      have s23_1_4 : i = 0 := by qify at *; linear_combination ((1 / 2 : ℚ)) * s23_1_3
      -- 23.1.5. lem:no-way-back G := P,, g := w, c := 2j, from 5, 11, 18, 23.1.2
      have s23_1_5 : 2 * j = 0 := by exact (Parley.Proofs.Annals.UnitConjecture.NoWayBack.no_way_back (G := P) (F := F) s5a s5b (g := w) (Set.mem_univ _) (c := 2 * j) s11 (n := n) hH6 s23_1_2)
      -- 23.1.6. algebra, from 23.1.5
      have s23_1_6 : j = 0 := by qify at *; linear_combination ((1 / 2 : ℚ)) * s23_1_5
      -- 23.1.7. lem:no-way-back G := P, F := H, g := w, c := 2k, from 7, 12, 18, 23.1.2
      have s23_1_7 : 2 * k = 0 := by exact (Parley.Proofs.Annals.UnitConjecture.NoWayBack.no_way_back (G := P) (F := H) s7a s7b (g := w) (Set.mem_univ _) (c := 2 * k) s12 (n := n) hH6 s23_1_2)
      -- 23.1.8. algebra, from 23.1.7
      have s23_1_8 : k = 0 := by qify at *; linear_combination ((1 / 2 : ℚ)) * s23_1_7
      -- 23.1.9. calculation
      calc g = w := s23_1_1
        _ = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) := by simp (disch := omega) only [hD2]
        _ = a ^ (2 * 0 : ℤ) * b ^ (2 * j) * (a * b) ^ (2 * k) := by (have hyp := congrArg (fun u : ℤ => a ^ (2 * u) * b ^ (2 * j) * (a * b) ^ (2 * k)) s23_1_4; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = a ^ (2 * 0 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * k) := by (have hyp := congrArg (fun u : ℤ => a ^ (2 * 0 : ℤ) * b ^ (2 * u) * (a * b) ^ (2 * k)) s23_1_6; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = a ^ (2 * 0 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) := by (have hyp := congrArg (fun u : ℤ => a ^ (2 * 0 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * u)) s23_1_8; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = (1 : P) := by group_words
    · skip
      -- 23.1.10. calculation
      have s23_1_10 : g = w * b := by
        calc g = w * a ^ s * b ^ t := s19
          _ = w * a ^ (0 : ℤ) * b ^ t := by (have hyp := congrArg (fun u : ℤ => w * a ^ u * b ^ t) hC1; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = w * a ^ (0 : ℤ) * b ^ (1 : ℤ) := by (have hyp := congrArg (fun u : ℤ => w * a ^ (0 : ℤ) * b ^ u) hC3; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = w * b := by group_words
      -- 23.1.11. substitute g = w·b (line 23.1.10) into H7
      have s23_1_11 : (w * b) ^ n = (1 : P) := Eq.subst (motive := (fun u : P => u ^ n = (1 : P))) s23_1_10 hH7
      -- 23.1.12. lem:one-more G := P,, c := b, k := j, from H3, 5, 11, 18
      have s23_1_12 : ¬ (w * b) ^ n = (1 : P) := by exact (Parley.Proofs.Annals.UnitConjecture.OneMore.one_more (G := P) (F := F) s5a s5b (w := w) (Set.mem_univ _) (c := b) (Set.mem_univ _) (k := j) s11 s5d (n := n) hH6)
      exact absurd s23_1_11 s23_1_12
  · skip
    -- 23.2. cases, from 22
    rcases s22 with hC5 | hC6
    · skip
      -- 23.2.1. calculation
      have s23_2_1 : g = w * a := by
        calc g = w * a ^ s * b ^ t := s19
          _ = w * a ^ (1 : ℤ) * b ^ t := by (have hyp := congrArg (fun u : ℤ => w * a ^ u * b ^ t) hC4; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = w * a ^ (1 : ℤ) * b ^ (0 : ℤ) := by (have hyp := congrArg (fun u : ℤ => w * a ^ (1 : ℤ) * b ^ u) hC5; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = w * a := by group_words
      -- 23.2.2. substitute g = w·a (line 23.2.1) into H7
      have s23_2_2 : (w * a) ^ n = (1 : P) := Eq.subst (motive := (fun u : P => u ^ n = (1 : P))) s23_2_1 hH7
      -- 23.2.3. lem:one-more G := P, F := E, c := a, k := i, from H2, 3, 10, 18
      have s23_2_3 : ¬ (w * a) ^ n = (1 : P) := by exact (Parley.Proofs.Annals.UnitConjecture.OneMore.one_more (G := P) (F := E) s3a s3b (w := w) (Set.mem_univ _) (c := a) (Set.mem_univ _) (k := i) s10 s3c (n := n) hH6)
      exact absurd s23_2_2 s23_2_3
    · skip
      -- 23.2.4. calculation
      have s23_2_4 : g = w * (a * b) := by
        calc g = w * a ^ s * b ^ t := s19
          _ = w * a ^ (1 : ℤ) * b ^ t := by (have hyp := congrArg (fun u : ℤ => w * a ^ u * b ^ t) hC4; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = w * a ^ (1 : ℤ) * b ^ (1 : ℤ) := by (have hyp := congrArg (fun u : ℤ => w * a ^ (1 : ℤ) * b ^ u) hC6; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = w * (a * b) := by group_words
      -- 23.2.5. substitute g = w·(a·b) (line 23.2.4) into H7
      have s23_2_5 : (w * (a * b)) ^ n = (1 : P) := Eq.subst (motive := (fun u : P => u ^ n = (1 : P))) s23_2_4 hH7
      -- 23.2.6. lem:one-more G := P, F := H, c := a·b, from 7, 12, 15, 18, 20
      have s23_2_6 : ¬ (w * (a * b)) ^ n = (1 : P) := by exact (Parley.Proofs.Annals.UnitConjecture.OneMore.one_more (G := P) (F := H) s7a s7b (w := w) (Set.mem_univ _) (c := a * b) (Set.mem_univ _) (k := k) s12 s20 (n := n) hH6)
      exact absurd s23_2_5 s23_2_6

end Parley.Proofs.Annals.UnitConjecture.OnlyTheIdentity
