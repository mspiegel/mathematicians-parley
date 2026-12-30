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
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Proofs.Annals.UnitConjecture.HalfAndRemainder
public import Parley.Proofs.Annals.UnitConjecture.ThreeLines
public import Parley.Proofs.Annals.UnitConjecture.WhereTheFirstLineTakes0
public import Parley.Proofs.Annals.UnitConjecture.WhereTheSecondLineTakes0
public import Parley.Proofs.Annals.UnitConjecture.WhereTheThirdLineTakes0

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.Coordinates

lemma coordinates.{u} {P : Type u} [Group P] (a : P) (hH2 : a ∈ (Set.univ : Set P)) (b : P) (hH3 : b ∈ (Set.univ : Set P)) (hH4 : ((((a ∈ (Set.univ : Set P) ∧ b ∈ (Set.univ : Set P)) ∧ b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) ∧ a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) ∧ (∀ H ∈ 𝒫 (Set.univ : Set P), (LeanBridges.Groups.IsSubgroup H ∧ a ∈ H) ∧ b ∈ H → H = (Set.univ : Set P))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), v⁻¹ * u ^ (2 : ℤ) * v = u ^ (-2 : ℤ) ∧ u⁻¹ * v ^ (2 : ℤ) * u = v ^ (-2 : ℤ) → (∃ f : P → K, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set K) ∧ ((f a = u ∧ f b = v) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h))))) (i : ℤ) (j : ℤ) (k : ℤ) (s : ℤ) (hH8 : s ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (t : ℤ) (hH9 : t ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (p : ℤ) (q : ℤ) (r : ℤ) (u : ℤ) (hH13 : u ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (v : ℤ) (hH14 : v ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (hH15 : a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s * b ^ t = a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r) * a ^ u * b ^ v) :
    i = p ∧ j = q ∧ k = r ∧ s = u ∧ t = v := by
  -- 1. lem:three-lines, from H2, H3, H4
  have s1a : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = x + 1)) ∧ (∀ x : ℤ, (F b) x = -x)) := by exact (Parley.Proofs.Annals.UnitConjecture.ThreeLines.three_lines.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4).1
  have s1b : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = -x)) ∧ (∀ x : ℤ, (F b) x = x + 1)) := by exact (Parley.Proofs.Annals.UnitConjecture.ThreeLines.three_lines.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4).2.1
  have s1c : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = -x)) ∧ (∀ x : ℤ, (F b) x = -(x + 1))) := by exact (Parley.Proofs.Annals.UnitConjecture.ThreeLines.three_lines.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4).2.2
  -- 2. restate 1
  have s2 : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = x + 1)) ∧ (∀ x : ℤ, (F b) x = -x)) := by exact s1a
  -- 3. obtain E from line 2
  obtain ⟨E, s3a, ⟨⟨s3b, s3c⟩, s3d⟩⟩ := s2
  -- 4. lem:where-the-first-line-takes-0 G := P, F := E, from H2, H3, H8, H9, 3
  have s4 : (E (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s * b ^ t)) 0 = 2 * i + s := by exact (Parley.Proofs.Annals.UnitConjecture.WhereTheFirstLineTakes0.where_the_first_line_takes_0 (G := P) (F := E) s3a s3b (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s3c s3d (i := i) (j := j) (k := k) (s := s) hH8 (t := t) hH9)
  -- 5. lem:where-the-first-line-takes-0 G := P, F := E, i := p, j := q, k := r, s := u, t := v, from H2, H3, H13, H14, 3
  have s5 : (E (a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r) * a ^ u * b ^ v)) 0 = 2 * p + u := by exact (Parley.Proofs.Annals.UnitConjecture.WhereTheFirstLineTakes0.where_the_first_line_takes_0 (G := P) (F := E) s3a s3b (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s3c s3d (i := p) (j := q) (k := r) (s := u) hH13 (t := v) hH14)
  -- 6. calculation
  have s6 : 2 * i + s = 2 * p + u := by
    calc 2 * i + s = (E (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s * b ^ t)) 0 := s4.symm
      _ = (E (a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r) * a ^ u * b ^ v)) 0 := congrArg (fun w : P => (E w) 0) hH15
      _ = 2 * p + u := s5
  -- 7. restate 1
  have s7 : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = -x)) ∧ (∀ x : ℤ, (F b) x = x + 1)) := by exact s1b
  -- 8. obtain F from line 7
  obtain ⟨F, s8a, ⟨⟨s8b, s8c⟩, s8d⟩⟩ := s7
  -- 9. lem:where-the-second-line-takes-0 G := P, from H2, H3, H8, H9, 8
  have s9 : (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s * b ^ t)) 0 = 2 * j + t * (1 - 2 * s) := by exact (Parley.Proofs.Annals.UnitConjecture.WhereTheSecondLineTakes0.where_the_second_line_takes_0 (G := P) (F := F) s8a s8b (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s8c s8d (i := i) (j := j) (k := k) (s := s) hH8 (t := t) hH9)
  -- 10. lem:where-the-second-line-takes-0 G := P, i := p, j := q, k := r, s := u, t := v, from H2, H3, H13, H14, 8
  have s10 : (F (a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r) * a ^ u * b ^ v)) 0 = 2 * q + v * (1 - 2 * u) := by exact (Parley.Proofs.Annals.UnitConjecture.WhereTheSecondLineTakes0.where_the_second_line_takes_0 (G := P) (F := F) s8a s8b (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s8c s8d (i := p) (j := q) (k := r) (s := u) hH13 (t := v) hH14)
  -- 11. calculation
  have s11 : 2 * j + t * (1 - 2 * s) = 2 * q + v * (1 - 2 * u) := by
    calc 2 * j + t * (1 - 2 * s) = (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s * b ^ t)) 0 := s9.symm
      _ = (F (a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r) * a ^ u * b ^ v)) 0 := congrArg (fun w : P => (F w) 0) hH15
      _ = 2 * q + v * (1 - 2 * u) := s10
  -- 12. restate 1
  have s12 : ∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = -x)) ∧ (∀ x : ℤ, (F b) x = -(x + 1))) := by exact s1c
  -- 13. obtain H from line 12
  obtain ⟨H, s13a, ⟨⟨s13b, s13c⟩, s13d⟩⟩ := s12
  -- 14. lem:where-the-third-line-takes-0 G := P, F := H, from H2, H3, H8, H9, 13
  have s14 : (H (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s * b ^ t)) 0 = 2 * k - t * (1 - 2 * s) := by exact (Parley.Proofs.Annals.UnitConjecture.WhereTheThirdLineTakes0.where_the_third_line_takes_0 (G := P) (F := H) s13a s13b (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s13c s13d (i := i) (j := j) (k := k) (s := s) hH8 (t := t) hH9)
  -- 15. lem:where-the-third-line-takes-0 G := P, F := H, i := p, j := q, k := r, s := u, t := v, from H2, H3, H13, H14, 13
  have s15 : (H (a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r) * a ^ u * b ^ v)) 0 = 2 * r - v * (1 - 2 * u) := by exact (Parley.Proofs.Annals.UnitConjecture.WhereTheThirdLineTakes0.where_the_third_line_takes_0 (G := P) (F := H) s13a s13b (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s13c s13d (i := p) (j := q) (k := r) (s := u) hH13 (t := v) hH14)
  -- 16. calculation
  have s16 : 2 * k - t * (1 - 2 * s) = 2 * r - v * (1 - 2 * u) := by
    calc 2 * k - t * (1 - 2 * s) = (H (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s * b ^ t)) 0 := s14.symm
      _ = (H (a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r) * a ^ u * b ^ v)) 0 := congrArg (fun w : P => (H w) 0) hH15
      _ = 2 * r - v * (1 - 2 * u) := s15
  -- 17. lem:half-and-remainder, from H8, H13, 6
  have s17a : i = p := by exact (Parley.Proofs.Annals.UnitConjecture.HalfAndRemainder.half_and_remainder (i := i) (p := p) (s := s) hH8 (u := u) hH13 s6).1
  have s17b : s = u := by exact (Parley.Proofs.Annals.UnitConjecture.HalfAndRemainder.half_and_remainder (i := i) (p := p) (s := s) hH8 (u := u) hH13 s6).2
  -- 18. algebra, from 11, 17
  have s18 : 2 * (j - t * s) + t = 2 * (q - v * s) + v := by linear_combination s11 + (2 * v) * s17b
  -- 19. lem:half-and-remainder i := j − t·s, p := q − v·s, s := t, u := v, from H9, H14, 18
  have s19a : j - t * s = q - v * s := by exact (Parley.Proofs.Annals.UnitConjecture.HalfAndRemainder.half_and_remainder (i := j - t * s) (p := q - v * s) (s := t) hH9 (u := v) hH14 s18).1
  have s19b : t = v := by exact (Parley.Proofs.Annals.UnitConjecture.HalfAndRemainder.half_and_remainder (i := j - t * s) (p := q - v * s) (s := t) hH9 (u := v) hH14 s18).2
  -- 20. algebra, from 19
  have s20 : j = q := by linear_combination s19a + (s) * s19b
  -- 21. substitute
  have s21 : 2 * k - v * (1 - 2 * u) = 2 * r - v * (1 - 2 * u) := by
    have c1 : s = u := congrArg (fun w : ℤ => w) s17b
    have row1 : 2 * k - t * (1 - 2 * u) = 2 * r - v * (1 - 2 * u) := Eq.subst (motive := (fun w : ℤ => 2 * k - t * (1 - 2 * w) = 2 * r - v * (1 - 2 * u))) c1 s16
    have c2 : t = v := congrArg (fun w : ℤ => w) s19b
    have row2 : 2 * k - v * (1 - 2 * u) = 2 * r - v * (1 - 2 * u) := Eq.subst (motive := (fun w : ℤ => 2 * k - w * (1 - 2 * u) = 2 * r - v * (1 - 2 * u))) c2 row1
    exact row2
  -- 22. algebra, from 21
  have s22 : k = r := by qify at *; linear_combination ((1 / 2 : ℚ)) * s21
  -- 23. join 17, 19, 20, 22
  have s23a : i = p := s17a
  have s23b : j = q := s20
  have s23c : k = r := s22
  have s23d : s = u := s17b
  have s23e : t = v := s19b
  exact ⟨s23a, s23b, s23c, s23d, s23e⟩

end Parley.Proofs.Annals.UnitConjecture.Coordinates
