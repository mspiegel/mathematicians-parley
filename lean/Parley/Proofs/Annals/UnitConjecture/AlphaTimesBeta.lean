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
public import Parley.Proofs.Annals.UnitConjecture.FourParts

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.AlphaTimesBeta

lemma alpha_times_beta {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) (x : G) (hH4 : x ∈ (Set.univ : Set G)) (y : G) (hH5 : y ∈ (Set.univ : Set G)) (z : G) (hH6 : z ∈ (Set.univ : Set G)) (u : MonoidAlgebra (ZMod 2) G) (hH7 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (v : MonoidAlgebra (ZMod 2) G) (hH8 : v ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (hH9 : u = ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element y) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element z⁻¹) + (LeanBridges.GroupRings.element (x⁻¹ * y⁻¹) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element z) * LeanBridges.GroupRings.element a + ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element (x * y * z)) * LeanBridges.GroupRings.element b + ((1 : MonoidAlgebra (ZMod 2) G) + (LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element y + LeanBridges.GroupRings.element y⁻¹) * LeanBridges.GroupRings.element z⁻¹) * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b) (hH10 : v = ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x⁻¹) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element y⁻¹) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element z) + LeanBridges.GroupRings.element x⁻¹ * (LeanBridges.GroupRings.element (x⁻¹ * y⁻¹) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element z) * LeanBridges.GroupRings.element a + LeanBridges.GroupRings.element y⁻¹ * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element (x * y * z)) * LeanBridges.GroupRings.element b + (LeanBridges.GroupRings.element z⁻¹ + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element y + LeanBridges.GroupRings.element y⁻¹) * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b) (hA1 : x * y = y * x) (hA2 : x * z = z * x) (hA3 : y * z = z * y) (hB1 : a * y = y⁻¹ * a) (hB2 : a * z = z⁻¹ * a) (hB3 : b * x = x⁻¹ * b) (hB4 : b * z = z⁻¹ * b) (hB5 : a * x = x * a) (hB6 : b * y = y * b) (hB7 : b * a = x⁻¹ * y * z⁻¹ * a * b) (hB8 : a ^ (2 : ℤ) = x) (hB9 : b ^ (2 : ℤ) = y) :
    u * v = (1 : MonoidAlgebra (ZMod 2) G) := by
  set! k : MonoidAlgebra (ZMod 2) G := ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element y) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element z⁻¹) with hD2
  set! l : MonoidAlgebra (ZMod 2) G := LeanBridges.GroupRings.element (x⁻¹ * y⁻¹) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element z with hD3
  set! m : MonoidAlgebra (ZMod 2) G := (1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element (x * y * z) with hD4
  set! n : MonoidAlgebra (ZMod 2) G := (1 : MonoidAlgebra (ZMod 2) G) + (LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element y + LeanBridges.GroupRings.element y⁻¹) * LeanBridges.GroupRings.element z⁻¹ with hD5
  set! p : MonoidAlgebra (ZMod 2) G := ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x⁻¹) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element y⁻¹) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element z) with hD6
  set! q : MonoidAlgebra (ZMod 2) G := LeanBridges.GroupRings.element x⁻¹ * (LeanBridges.GroupRings.element (x⁻¹ * y⁻¹) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element z) with hD7
  set! r : MonoidAlgebra (ZMod 2) G := LeanBridges.GroupRings.element y⁻¹ * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element (x * y * z)) with hD8
  set! s : MonoidAlgebra (ZMod 2) G := LeanBridges.GroupRings.element z⁻¹ + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element y + LeanBridges.GroupRings.element y⁻¹ with hD9
  set! p₁ : MonoidAlgebra (ZMod 2) G := ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x⁻¹) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element y) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element z⁻¹) with hD10
  set! q₁ : MonoidAlgebra (ZMod 2) G := LeanBridges.GroupRings.element x⁻¹ * (LeanBridges.GroupRings.element (x⁻¹ * y) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y * z⁻¹) + LeanBridges.GroupRings.element z⁻¹) with hD11
  set! r₁ : MonoidAlgebra (ZMod 2) G := LeanBridges.GroupRings.element y * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y * z⁻¹) + LeanBridges.GroupRings.element (x * y⁻¹ * z⁻¹)) with hD12
  set! s₁ : MonoidAlgebra (ZMod 2) G := LeanBridges.GroupRings.element z + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element y⁻¹ + LeanBridges.GroupRings.element y with hD13
  set! p₂ : MonoidAlgebra (ZMod 2) G := ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element y⁻¹) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element z⁻¹) with hD14
  set! q₂ : MonoidAlgebra (ZMod 2) G := LeanBridges.GroupRings.element x * (LeanBridges.GroupRings.element (x * y⁻¹) + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element (y⁻¹ * z⁻¹) + LeanBridges.GroupRings.element z⁻¹) with hD15
  set! r₂ : MonoidAlgebra (ZMod 2) G := LeanBridges.GroupRings.element y⁻¹ * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element (y⁻¹ * z⁻¹) + LeanBridges.GroupRings.element (x⁻¹ * y * z⁻¹)) with hD16
  set! s₂ : MonoidAlgebra (ZMod 2) G := LeanBridges.GroupRings.element z + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element y + LeanBridges.GroupRings.element y⁻¹ with hD17
  set! p₃ : MonoidAlgebra (ZMod 2) G := ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element y) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element z) with hD18
  set! q₃ : MonoidAlgebra (ZMod 2) G := LeanBridges.GroupRings.element x * (LeanBridges.GroupRings.element (x * y) + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element (y * z) + LeanBridges.GroupRings.element z) with hD19
  set! r₃ : MonoidAlgebra (ZMod 2) G := LeanBridges.GroupRings.element y * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element (y * z) + LeanBridges.GroupRings.element (x⁻¹ * y⁻¹ * z)) with hD20
  set! s₃ : MonoidAlgebra (ZMod 2) G := LeanBridges.GroupRings.element z⁻¹ + LeanBridges.GroupRings.element x⁻¹ + LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element y⁻¹ + LeanBridges.GroupRings.element y with hD21
  -- 1. calculation
  have s1 : LeanBridges.GroupRings.element a * v = p₁ * LeanBridges.GroupRings.element a + q₁ * LeanBridges.GroupRings.element x + r₁ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + s₁ * LeanBridges.GroupRings.element x * LeanBridges.GroupRings.element b := by
    calc LeanBridges.GroupRings.element a * v = p₁ * LeanBridges.GroupRings.element a + q₁ * LeanBridges.GroupRings.element (a ^ (2 : ℤ)) + r₁ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + s₁ * LeanBridges.GroupRings.element (a ^ (2 : ℤ)) * LeanBridges.GroupRings.element b := by
          simp only [hD10, hD11, hD12, hD13] at ⊢
          push_cast at ⊢
          have m1 := LeanBridges.Groups.inverting a y (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hB1 (by group_words) (by group_words))
          have m2 := LeanBridges.Groups.inverting a z (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hB2 (by group_words) (by group_words))
          have m3 := LeanBridges.Groups.commuting a x (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hB5 (by group_words) (by group_words))
          exact LeanBridges.GroupRings.used_once (LeanBridges.GroupRings.element a) 1 hH10 (by ring_words [m1, m2, m3])
      _ = p₁ * LeanBridges.GroupRings.element a + q₁ * LeanBridges.GroupRings.element x + r₁ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + s₁ * LeanBridges.GroupRings.element x * LeanBridges.GroupRings.element b := congrArg (fun t : G => p₁ * LeanBridges.GroupRings.element a + q₁ * LeanBridges.GroupRings.element t + r₁ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + s₁ * LeanBridges.GroupRings.element t * LeanBridges.GroupRings.element b) hB8
  -- 2. calculation
  have r4004_1 : p₂ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4004_2 : q₂ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4004_3 : r₂ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4004_4 : s₂ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have s2 : LeanBridges.GroupRings.element b * v = p₂ * LeanBridges.GroupRings.element b + q₂ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element y * LeanBridges.GroupRings.element z⁻¹ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + r₂ * LeanBridges.GroupRings.element y + s₂ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element z⁻¹ * LeanBridges.GroupRings.element a := by
    calc LeanBridges.GroupRings.element b * v = p₂ * LeanBridges.GroupRings.element b + q₂ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element y * LeanBridges.GroupRings.element z⁻¹ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + r₂ * LeanBridges.GroupRings.element (b ^ (2 : ℤ)) + s₂ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element y * LeanBridges.GroupRings.element z⁻¹ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element (b ^ (2 : ℤ)) := by
          simp only [hD14, hD15, hD16, hD17] at ⊢
          push_cast at ⊢
          have m1 := LeanBridges.Groups.inverting b x (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hB3 (by group_words) (by group_words))
          have m2 := LeanBridges.Groups.inverting b z (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hB4 (by group_words) (by group_words))
          have m3 := LeanBridges.Groups.commuting b y (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hB6 (by group_words) (by group_words))
          have m4 := LeanBridges.Groups.leaving b a (x⁻¹ * y * z⁻¹ * a) (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hB7 (by group_words) (by group_words))
          exact LeanBridges.GroupRings.used_once (LeanBridges.GroupRings.element b) 1 hH10 (by ring_words [m1, m2, m3, m4])
      _ = p₂ * LeanBridges.GroupRings.element b + q₂ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element y * LeanBridges.GroupRings.element z⁻¹ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + r₂ * LeanBridges.GroupRings.element y + s₂ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element y * LeanBridges.GroupRings.element z⁻¹ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element y := congrArg (fun t : G => p₂ * LeanBridges.GroupRings.element b + q₂ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element y * LeanBridges.GroupRings.element z⁻¹ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + r₂ * LeanBridges.GroupRings.element t + s₂ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element y * LeanBridges.GroupRings.element z⁻¹ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element t) hB9
      _ = p₂ * LeanBridges.GroupRings.element b + q₂ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element y * LeanBridges.GroupRings.element z⁻¹ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + r₂ * LeanBridges.GroupRings.element y + s₂ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element z⁻¹ * LeanBridges.GroupRings.element a := by
          have m1 := LeanBridges.Groups.commuting y z (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA3 (by group_words) (by group_words))
          have m2 := LeanBridges.Groups.inverting a y (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hB1 (by group_words) (by group_words))
          ring_words [m1, m2]
  -- 3. calculation
  have r4014_1 : p₃ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4014_2 : q₃ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4014_3 : r₃ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4014_4 : s₃ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have s3 : LeanBridges.GroupRings.element a * (LeanBridges.GroupRings.element b * v) = p₃ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + q₃ * LeanBridges.GroupRings.element y⁻¹ * LeanBridges.GroupRings.element z * LeanBridges.GroupRings.element b + r₃ * LeanBridges.GroupRings.element y⁻¹ * LeanBridges.GroupRings.element a + s₃ * LeanBridges.GroupRings.element z := by
    calc LeanBridges.GroupRings.element a * (LeanBridges.GroupRings.element b * v) = LeanBridges.GroupRings.element a * (p₂ * LeanBridges.GroupRings.element b + q₂ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element y * LeanBridges.GroupRings.element z⁻¹ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + r₂ * LeanBridges.GroupRings.element y + s₂ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element z⁻¹ * LeanBridges.GroupRings.element a) := congrArg (fun t : MonoidAlgebra (ZMod 2) G => LeanBridges.GroupRings.element a * t) s2
      _ = p₃ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + q₃ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element y⁻¹ * LeanBridges.GroupRings.element z * LeanBridges.GroupRings.element (a ^ (2 : ℤ)) * LeanBridges.GroupRings.element b + r₃ * LeanBridges.GroupRings.element y⁻¹ * LeanBridges.GroupRings.element a + s₃ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element z * LeanBridges.GroupRings.element (a ^ (2 : ℤ)) := by
          simp only [hD14, hD15, hD16, hD17, hD18, hD19, hD20, hD21] at ⊢
          push_cast at ⊢
          have m1 := LeanBridges.Groups.inverting a y (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hB1 (by group_words) (by group_words))
          have m2 := LeanBridges.Groups.inverting a z (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hB2 (by group_words) (by group_words))
          have m3 := LeanBridges.Groups.commuting a x (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hB5 (by group_words) (by group_words))
          ring_words [m1, m2, m3]
      _ = p₃ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + q₃ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element y⁻¹ * LeanBridges.GroupRings.element z * LeanBridges.GroupRings.element x * LeanBridges.GroupRings.element b + r₃ * LeanBridges.GroupRings.element y⁻¹ * LeanBridges.GroupRings.element a + s₃ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element z * LeanBridges.GroupRings.element x := congrArg (fun t : G => p₃ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + q₃ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element y⁻¹ * LeanBridges.GroupRings.element z * LeanBridges.GroupRings.element t * LeanBridges.GroupRings.element b + r₃ * LeanBridges.GroupRings.element y⁻¹ * LeanBridges.GroupRings.element a + s₃ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element z * LeanBridges.GroupRings.element t) hB8
      _ = p₃ * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b + q₃ * LeanBridges.GroupRings.element y⁻¹ * LeanBridges.GroupRings.element z * LeanBridges.GroupRings.element b + r₃ * LeanBridges.GroupRings.element y⁻¹ * LeanBridges.GroupRings.element a + s₃ * LeanBridges.GroupRings.element z := by
          have m1 := LeanBridges.Groups.commuting x y (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA1 (by group_words) (by group_words))
          have m2 := LeanBridges.Groups.commuting x z (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA2 (by group_words) (by group_words))
          ring_words [m1, m2]
  -- 4. ring algebra, from A1, A2, A3, D2, D3, D4, D5, D6, D11, D16, D21
  have s4 : k * p + l * q₁ * LeanBridges.GroupRings.element x + m * r₂ * LeanBridges.GroupRings.element y + n * s₃ * LeanBridges.GroupRings.element z = (1 : MonoidAlgebra (ZMod 2) G) := by
    simp only [hD2, hD3, hD4, hD5, hD6, hD11, hD16, hD21] at ⊢
    push_cast at ⊢
    have m1 := LeanBridges.Groups.commuting x y (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA1 (by group_words) (by group_words))
    have m2 := LeanBridges.Groups.commuting x z (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA2 (by group_words) (by group_words))
    have m3 := LeanBridges.Groups.commuting y z (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA3 (by group_words) (by group_words))
    ring_words [m1, m2, m3]
  -- 5. ring algebra, from A1, A2, A3, D2, D3, D4, D5, D7, D10, D17, D20
  have s5 : k * q + l * p₁ + m * s₂ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element z⁻¹ + n * r₃ * LeanBridges.GroupRings.element y⁻¹ = (0 : MonoidAlgebra (ZMod 2) G) := by
    simp only [hD2, hD3, hD4, hD5, hD7, hD10, hD17, hD20] at ⊢
    push_cast at ⊢
    have m1 := LeanBridges.Groups.commuting x y (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA1 (by group_words) (by group_words))
    have m2 := LeanBridges.Groups.commuting x z (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA2 (by group_words) (by group_words))
    have m3 := LeanBridges.Groups.commuting y z (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA3 (by group_words) (by group_words))
    ring_words [m1, m2, m3]
  -- 6. ring algebra, from A1, A2, A3, D2, D3, D4, D5, D8, D13, D14, D19
  have s6 : k * r + l * s₁ * LeanBridges.GroupRings.element x + m * p₂ + n * q₃ * LeanBridges.GroupRings.element y⁻¹ * LeanBridges.GroupRings.element z = (0 : MonoidAlgebra (ZMod 2) G) := by
    simp only [hD2, hD3, hD4, hD5, hD8, hD13, hD14, hD19] at ⊢
    push_cast at ⊢
    have m1 := LeanBridges.Groups.commuting x y (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA1 (by group_words) (by group_words))
    have m2 := LeanBridges.Groups.commuting x z (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA2 (by group_words) (by group_words))
    have m3 := LeanBridges.Groups.commuting y z (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA3 (by group_words) (by group_words))
    ring_words [m1, m2, m3]
  -- 7. ring algebra, from A1, A2, A3, D2, D3, D4, D5, D9, D12, D15, D18
  have s7 : k * s + l * r₁ + m * q₂ * LeanBridges.GroupRings.element x⁻¹ * LeanBridges.GroupRings.element y * LeanBridges.GroupRings.element z⁻¹ + n * p₃ = (0 : MonoidAlgebra (ZMod 2) G) := by
    simp only [hD2, hD3, hD4, hD5, hD9, hD12, hD15, hD18] at ⊢
    push_cast at ⊢
    have m1 := LeanBridges.Groups.commuting x y (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA1 (by group_words) (by group_words))
    have m2 := LeanBridges.Groups.commuting x z (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA2 (by group_words) (by group_words))
    have m3 := LeanBridges.Groups.commuting y z (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA3 (by group_words) (by group_words))
    ring_words [m1, m2, m3]
  -- 8. restate H10, D6, D7, D8, D9
  have s8 : v = p + q * LeanBridges.GroupRings.element a + r * LeanBridges.GroupRings.element b + s * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b := by exact hH10
  -- 9. restate H9, D2, D3, D4, D5
  have s9 : u = k + l * LeanBridges.GroupRings.element a + m * LeanBridges.GroupRings.element b + n * LeanBridges.GroupRings.element a * LeanBridges.GroupRings.element b := by exact hH9
  -- 10. lem:four-parts, from H2, H3, H4, H5, H6, H7, H8, 1, 2, 3, 4, 5, 6, 7, 8, 9
  have r4043_1 : k ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_2 : l ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_3 : m ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_4 : n ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_5 : p ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_6 : q ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_7 : r ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_8 : s ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_9 : p₁ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_10 : q₁ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_11 : r₁ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_12 : s₁ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_13 : p₂ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_14 : q₂ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_15 : r₂ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_16 : s₂ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_17 : p₃ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_18 : q₃ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_19 : r₃ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have r4043_20 : s₃ ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  exact (Parley.Proofs.Annals.UnitConjecture.FourParts.four_parts (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) (x := x) (Set.mem_univ _) (y := y) (Set.mem_univ _) (z := z) (Set.mem_univ _) (u := u) (Set.mem_univ _) (v := v) (Set.mem_univ _) (k := k) (Set.mem_univ _) (l := l) (Set.mem_univ _) (m := m) (Set.mem_univ _) (n := n) (Set.mem_univ _) (p := p) (Set.mem_univ _) (q := q) (Set.mem_univ _) (r := r) (Set.mem_univ _) (s := s) (Set.mem_univ _) (p₁ := p₁) (Set.mem_univ _) (q₁ := q₁) (Set.mem_univ _) (r₁ := r₁) (Set.mem_univ _) (s₁ := s₁) (Set.mem_univ _) (p₂ := p₂) (Set.mem_univ _) (q₂ := q₂) (Set.mem_univ _) (r₂ := r₂) (Set.mem_univ _) (s₂ := s₂) (Set.mem_univ _) (p₃ := p₃) (Set.mem_univ _) (q₃ := q₃) (Set.mem_univ _) (r₃ := r₃) (Set.mem_univ _) (s₃ := s₃) (Set.mem_univ _) s9 s8 s1 s2 s3 s4 s5 s6 s7)

end Parley.Proofs.Annals.UnitConjecture.AlphaTimesBeta
