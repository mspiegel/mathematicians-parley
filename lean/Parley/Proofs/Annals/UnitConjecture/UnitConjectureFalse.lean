module

public import GroupRings
public import Groups
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Defs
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
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Proofs.Annals.UnitConjecture
public import Parley.Proofs.Annals.UnitConjecture.AlphaIsNoElement
public import Parley.Proofs.Annals.UnitConjecture.AlphaTimesBeta
public import Parley.Proofs.Annals.UnitConjecture.BetaTimesAlpha
public import Parley.Proofs.Annals.UnitConjecture.NoTorsion
public import Parley.Proofs.Annals.UnitConjecture.TurnedRound
public import Parley.Proofs.Annals.UnitConjecture.XyzCommute

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.UnitConjectureFalse

theorem unit_conjecture_false.{u} {P : Type u} [Group P] (a : P) (hH2 : a ∈ (Set.univ : Set P)) (b : P) (hH3 : b ∈ (Set.univ : Set P)) (hH4 : ((((a ∈ (Set.univ : Set P) ∧ b ∈ (Set.univ : Set P)) ∧ b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) ∧ a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) ∧ (∀ H ∈ 𝒫 (Set.univ : Set P), (LeanBridges.Groups.IsSubgroup H ∧ a ∈ H) ∧ b ∈ H → H = (Set.univ : Set P))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), v⁻¹ * u ^ (2 : ℤ) * v = u ^ (-2 : ℤ) ∧ u⁻¹ * v ^ (2 : ℤ) * u = v ^ (-2 : ℤ) → (∃ f : P → K, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set K) ∧ ((f a = u ∧ f b = v) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h))))) (α : MonoidAlgebra (ZMod 2) P) (hH5 : α ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) P))) (β : MonoidAlgebra (ZMod 2) P) (hH6 : β ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) P))) (hH7 : α = ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element (a ^ (2 : ℤ))) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element (b ^ (2 : ℤ))) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element ((a * b) ^ (2 : ℤ))⁻¹) + (LeanBridges.GroupRings.element ((a ^ (2 : ℤ))⁻¹ * (b ^ (2 : ℤ))⁻¹) + LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + LeanBridges.GroupRings.element ((b ^ (2 : ℤ))⁻¹ * (a * b) ^ (2 : ℤ)) + LeanBridges.GroupRings.element ((a * b) ^ (2 : ℤ))) * LeanBridges.GroupRings.element a + ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + LeanBridges.GroupRings.element ((b ^ (2 : ℤ))⁻¹ * (a * b) ^ (2 : ℤ)) + LeanBridges.GroupRings.element (a ^ (2 : ℤ) * b ^ (2 : ℤ) * (a * b) ^ (2 : ℤ))) * LeanBridges.GroupRings.element b + ((1 : MonoidAlgebra (ZMod 2) P) + (LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + LeanBridges.GroupRings.element (a ^ (2 : ℤ))⁻¹ + LeanBridges.GroupRings.element (b ^ (2 : ℤ)) + LeanBridges.GroupRings.element (b ^ (2 : ℤ))⁻¹) * LeanBridges.GroupRings.element ((a * b) ^ (2 : ℤ))⁻¹) * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b) (hH8 : β = ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element (a ^ (2 : ℤ))⁻¹) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element (b ^ (2 : ℤ))⁻¹) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element ((a * b) ^ (2 : ℤ))) + LeanBridges.GroupRings.element (a ^ (2 : ℤ))⁻¹ * (LeanBridges.GroupRings.element ((a ^ (2 : ℤ))⁻¹ * (b ^ (2 : ℤ))⁻¹) + LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + LeanBridges.GroupRings.element ((b ^ (2 : ℤ))⁻¹ * (a * b) ^ (2 : ℤ)) + LeanBridges.GroupRings.element ((a * b) ^ (2 : ℤ))) * LeanBridges.GroupRings.element a + LeanBridges.GroupRings.element (b ^ (2 : ℤ))⁻¹ * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + LeanBridges.GroupRings.element ((b ^ (2 : ℤ))⁻¹ * (a * b) ^ (2 : ℤ)) + LeanBridges.GroupRings.element (a ^ (2 : ℤ) * b ^ (2 : ℤ) * (a * b) ^ (2 : ℤ))) * LeanBridges.GroupRings.element b + (LeanBridges.GroupRings.element ((a * b) ^ (2 : ℤ))⁻¹ + LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + LeanBridges.GroupRings.element (a ^ (2 : ℤ))⁻¹ + LeanBridges.GroupRings.element (b ^ (2 : ℤ)) + LeanBridges.GroupRings.element (b ^ (2 : ℤ))⁻¹) * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b) :
    (∀ g ∈ (Set.univ : Set P), ∀ n : ℤ, 0 < n → g ^ n = (1 : P) → g = (1 : P)) ∧ α * β = (1 : MonoidAlgebra (ZMod 2) P) ∧ β * α = (1 : MonoidAlgebra (ZMod 2) P) ∧ (∀ g ∈ (Set.univ : Set P), ¬ α = LeanBridges.GroupRings.element g) := by
  set! x : P := a ^ (2 : ℤ) with hD2
  set! y : P := b ^ (2 : ℤ) with hD3
  set! z : P := (a * b) ^ (2 : ℤ) with hD4
  set! p : MonoidAlgebra (ZMod 2) P := ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element x) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element y) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element z⁻¹) with hD5
  set! q : MonoidAlgebra (ZMod 2) P := LeanBridges.GroupRings.element (x⁻¹ * y⁻¹) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element z with hD6
  set! r : MonoidAlgebra (ZMod 2) P := (1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element (x * y * z) with hD7
  set! s : MonoidAlgebra (ZMod 2) P := (1 : MonoidAlgebra (ZMod 2) P) + (LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element y + LeanBridges.GroupRings.element y⁻¹) * LeanBridges.GroupRings.element z⁻¹ with hD8
  set! k : MonoidAlgebra (ZMod 2) P := ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element x⁻¹) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element y⁻¹) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element z) with hD9
  set! l : MonoidAlgebra (ZMod 2) P := LeanBridges.GroupRings.element x⁻¹ * q with hD10
  set! m : MonoidAlgebra (ZMod 2) P := LeanBridges.GroupRings.element y⁻¹ * r with hD11
  set! n : MonoidAlgebra (ZMod 2) P := LeanBridges.GroupRings.element z⁻¹ + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element y + LeanBridges.GroupRings.element y⁻¹ with hD12
  change α = p + q * LeanBridges.GroupRings.element a + r * LeanBridges.GroupRings.element b + s * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b at hH7
  change β = k + l * LeanBridges.GroupRings.element a + m * LeanBridges.GroupRings.element b + n * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b at hH8
  -- 1. thm:no-torsion, from H2, H3, H4
  have s1 : ∀ g ∈ (Set.univ : Set P), ∀ n : ℤ, 0 < n → g ^ n = (1 : P) → g = (1 : P) := by exact (Parley.Proofs.Annals.UnitConjecture.NoTorsion.no_torsion.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4)
  -- 2. D1, from H4
  have s2a : b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ) := hH4.1.1.1.2
  have s2b : a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ) := hH4.1.1.2
  -- 3. lem:turned-round G := P, from H2, H3, 2
  have s3a : a * b ^ (2 : ℤ) = b ^ (-2 : ℤ) * a := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s2a s2b).1
  have s3b : b * a ^ (2 : ℤ) = a ^ (-2 : ℤ) * b := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s2a s2b).2.1
  have s3c : a * (a * b) ^ (2 : ℤ) = (a * b) ^ (-2 : ℤ) * a := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s2a s2b).2.2.1
  have s3d : b * (a * b) ^ (2 : ℤ) = (a * b) ^ (-2 : ℤ) * b := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s2a s2b).2.2.2
  -- 4. lem:xyz-commute G := P, from H2, H3, 2
  have s4a : a ^ (2 : ℤ) * b ^ (2 : ℤ) = b ^ (2 : ℤ) * a ^ (2 : ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.XyzCommute.xyz_commute (G := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s2a s2b).1
  have s4b : a ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) = (a * b) ^ (2 : ℤ) * a ^ (2 : ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.XyzCommute.xyz_commute (G := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s2a s2b).2.1
  have s4c : b ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) = (a * b) ^ (2 : ℤ) * b ^ (2 : ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.XyzCommute.xyz_commute (G := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s2a s2b).2.2
  -- 5. restate 4, D2, D3, D4
  have s5a : x * y = y * x := by exact s4a
  have s5b : x * z = z * x := by exact s4b
  have s5c : y * z = z * y := by exact s4c
  -- 6. group algebra, from D3, 3
  have s6 : a * y = y⁻¹ * a := by
    simp only [hD3] at ⊢
    push_cast at ⊢
    exact LeanBridges.Groups.multiplied_equation (1 : P) (1 : P) s3a (by group_words) (by group_words)
  -- 7. group algebra, from D4, 3
  have s7 : a * z = z⁻¹ * a := by
    simp only [hD4] at ⊢
    push_cast at ⊢
    exact LeanBridges.Groups.multiplied_equation (1 : P) (1 : P) s3c (by group_words) (by group_words)
  -- 8. group algebra, from D2, 3
  have s8 : b * x = x⁻¹ * b := by
    simp only [hD2] at ⊢
    push_cast at ⊢
    exact LeanBridges.Groups.multiplied_equation (1 : P) (1 : P) s3b (by group_words) (by group_words)
  -- 9. group algebra, from D4, 3
  have s9 : b * z = z⁻¹ * b := by
    simp only [hD4] at ⊢
    push_cast at ⊢
    exact LeanBridges.Groups.multiplied_equation (b * a * b) (b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ * b) s3c (by group_words) (by group_words)
  -- 10. group algebra, from D2
  have s10 : a * x = x * a := by
    simp only [hD2] at ⊢
    push_cast at ⊢
    group_words
  -- 11. group algebra, from D3
  have s11 : b * y = y * b := by
    simp only [hD3] at ⊢
    push_cast at ⊢
    group_words
  -- 12. group algebra, from D2, D3, D4, 3
  have s12 : b * a = x⁻¹ * y * z⁻¹ * a * b := by
    simp only [hD2, hD3, hD4] at ⊢
    push_cast at ⊢
    exact LeanBridges.Groups.multiplied_equation (1 : P) a⁻¹ s3b (by group_words) (by group_words)
  -- 13. restate H7, D5, D6, D7, D8
  have s13 : α = ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element x) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element y) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element z⁻¹) + (LeanBridges.GroupRings.element (x⁻¹ * y⁻¹) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element z) * LeanBridges.GroupRings.element a + ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element (x * y * z)) * LeanBridges.GroupRings.element b + ((1 : MonoidAlgebra (ZMod 2) P) + (LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element y + LeanBridges.GroupRings.element y⁻¹) * LeanBridges.GroupRings.element z⁻¹) * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b := by exact hH7
  -- 14. restate H8, D6, D7, D9, D10, D11, D12
  have s14 : β = ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element x⁻¹) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element y⁻¹) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element z) + LeanBridges.GroupRings.element x⁻¹ * (LeanBridges.GroupRings.element (x⁻¹ * y⁻¹) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element z) * LeanBridges.GroupRings.element a + LeanBridges.GroupRings.element y⁻¹ * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element (x * y * z)) * LeanBridges.GroupRings.element b + (LeanBridges.GroupRings.element z⁻¹ + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element y + LeanBridges.GroupRings.element y⁻¹) * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b := by exact hH8
  -- 15. lem:alpha-times-beta G := P, u := α, v := β, from D2, D3, H2, H3, H5, H6, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14
  have r4147_1 : x ∈ (Set.univ : Set P) := Set.mem_univ _
  have r4147_2 : y ∈ (Set.univ : Set P) := Set.mem_univ _
  have r4147_3 : z ∈ (Set.univ : Set P) := Set.mem_univ _
  have s15 : α * β = (1 : MonoidAlgebra (ZMod 2) P) := by exact (Parley.Proofs.Annals.UnitConjecture.AlphaTimesBeta.alpha_times_beta (G := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) (x := x) (Set.mem_univ _) (y := y) (Set.mem_univ _) (z := z) (Set.mem_univ _) (u := α) (Set.mem_univ _) (v := β) (Set.mem_univ _) s13 s14 s5a s5b s5c s6 s7 s8 s9 s10 s11 s12 (by rw [hD2]) (by rw [hD3]))
  -- 16. lem:beta-times-alpha G := P, u := β, v := α, from D2, D3, H2, H3, H5, H6, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14
  have r4153_1 : x ∈ (Set.univ : Set P) := Set.mem_univ _
  have r4153_2 : y ∈ (Set.univ : Set P) := Set.mem_univ _
  have r4153_3 : z ∈ (Set.univ : Set P) := Set.mem_univ _
  have s16 : β * α = (1 : MonoidAlgebra (ZMod 2) P) := by exact (Parley.Proofs.Annals.UnitConjecture.BetaTimesAlpha.beta_times_alpha (G := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) (x := x) (Set.mem_univ _) (y := y) (Set.mem_univ _) (z := z) (Set.mem_univ _) (u := β) (Set.mem_univ _) (v := α) (Set.mem_univ _) s14 s13 s5a s5b s5c s6 s7 s8 s9 s10 s11 s12 (by rw [hD2]) (by rw [hD3]))
  -- 17. ring algebra, from D2, D3, D4, 13
  have s17 : α = ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element (a ^ (2 : ℤ))) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element (b ^ (2 : ℤ))) * ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element ((a * b) ^ (-2 : ℤ))) + (LeanBridges.GroupRings.element (a ^ (-2 : ℤ) * b ^ (-2 : ℤ)) + LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + LeanBridges.GroupRings.element (b ^ (-2 : ℤ) * (a * b) ^ (2 : ℤ)) + LeanBridges.GroupRings.element ((a * b) ^ (2 : ℤ))) * LeanBridges.GroupRings.element a + ((1 : MonoidAlgebra (ZMod 2) P) + LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + LeanBridges.GroupRings.element (b ^ (-2 : ℤ) * (a * b) ^ (2 : ℤ)) + LeanBridges.GroupRings.element (a ^ (2 : ℤ) * b ^ (2 : ℤ) * (a * b) ^ (2 : ℤ))) * LeanBridges.GroupRings.element b + ((1 : MonoidAlgebra (ZMod 2) P) + (LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + LeanBridges.GroupRings.element (a ^ (-2 : ℤ)) + LeanBridges.GroupRings.element (b ^ (2 : ℤ)) + LeanBridges.GroupRings.element (b ^ (-2 : ℤ))) * LeanBridges.GroupRings.element ((a * b) ^ (-2 : ℤ))) * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b := by
    have e1 := s13
    simp only [hD2, hD3, hD4] at e1
    push_cast at e1
    exact LeanBridges.GroupRings.used_once 1 1 e1 (by ring_words [])
  -- 18. proof
  have s18 : ∀ g ∈ (Set.univ : Set P), ¬ α = LeanBridges.GroupRings.element g := by
    intro g hK1
    -- 18.1. lem:alpha-is-no-element, from H2, H3, H4, H5, K1, 17
    exact (Parley.Proofs.Annals.UnitConjecture.AlphaIsNoElement.alpha_is_no_element.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 (α := α) (Set.mem_univ _) s17 (g := g) (Set.mem_univ _))
  -- 19. join 1, 15, 16, 18
  have s19a : ∀ g ∈ (Set.univ : Set P), ∀ n : ℤ, 0 < n → g ^ n = (1 : P) → g = (1 : P) := s1
  have s19b : α * β = (1 : MonoidAlgebra (ZMod 2) P) := s15
  have s19c : β * α = (1 : MonoidAlgebra (ZMod 2) P) := s16
  have s19d : ∀ g ∈ (Set.univ : Set P), ¬ α = LeanBridges.GroupRings.element g := s18
  exact ⟨s19a, s19b, s19c, s19d⟩

end Parley.Proofs.Annals.UnitConjecture.UnitConjectureFalse
