module

public import GroupRings
public import Groups
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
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
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.GroupRings
public import Parley.Proofs.Annals.UnitConjecture.ACoefficientUnchanged
public import Parley.Proofs.Annals.UnitConjecture.NoPowerOfTheSquare

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.OneTermMore

lemma one_term_more.{u} {P : Type u} [Group P] (a : P) (hH2 : a ∈ (Set.univ : Set P)) (b : P) (hH3 : b ∈ (Set.univ : Set P)) (hH4 : ((((a ∈ (Set.univ : Set P) ∧ b ∈ (Set.univ : Set P)) ∧ b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) ∧ a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) ∧ (∀ H ∈ 𝒫 (Set.univ : Set P), (LeanBridges.Groups.IsSubgroup H ∧ a ∈ H) ∧ b ∈ H → H = (Set.univ : Set P))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), v⁻¹ * u ^ (2 : ℤ) * v = u ^ (-2 : ℤ) ∧ u⁻¹ * v ^ (2 : ℤ) * u = v ^ (-2 : ℤ) → (∃ f : P → K, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set K) ∧ ((f a = u ∧ f b = v) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h))))) (n : ℤ) (u : MonoidAlgebra (ZMod 2) P) (hH6 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) P))) (hH7 : LeanBridges.GroupRings.coefficient (a ^ (2 * n)) u = 0) (w : P) (hH8 : w ∈ (Set.univ : Set P)) (i : ℤ) (j : ℤ) (k : ℤ) (s : ℤ) (hH12 : s ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (t : ℤ) (hH13 : t ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (hH14 : w = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s * b ^ t) (hH15 : j ^ 2 + k ^ 2 + s ^ 2 + t ^ 2 ≠ 0) :
    LeanBridges.GroupRings.coefficient (a ^ (2 * n)) (u + LeanBridges.GroupRings.element w) = 0 := by
  -- 1. lem:no-power-of-the-square, from H2, H3, H4, H12, H13, H15
  have s1 : ¬ a ^ (2 * n) = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s * b ^ t := by exact (Parley.Proofs.Annals.UnitConjecture.NoPowerOfTheSquare.no_power_of_the_square.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 (n := n) (i := i) (j := j) (k := k) (s := s) hH12 (t := t) hH13 hH15)
  -- 2. substitute a^(2i)·b^(2j)·(a·b)^(2k)·a^s·b^t = w (H14) into line 1
  have s2 : ¬ a ^ (2 * n) = w := Eq.subst (motive := (fun r : P => ¬ a ^ (2 * n) = r)) hH14.symm s1
  -- 3. thm:coefficient-of-another G := P, g := a^(2n), h := w, from H8, 2
  have r3427_1 : a ^ (2 * n) ∈ (Set.univ : Set P) := Set.mem_univ _
  have s3a : LeanBridges.GroupRings.element w ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) P)) := by exact (Parley.Items.Stdlib.GroupRings.thm_coefficient_of_another_1 (G := P) (g := a ^ (2 * n)) (h := w) (Set.mem_univ _) (Set.mem_univ _) s2)
  have s3b : LeanBridges.GroupRings.coefficient (a ^ (2 * n)) (LeanBridges.GroupRings.element w) = 0 := by exact (Parley.Items.Stdlib.GroupRings.thm_coefficient_of_another_2 (G := P) (g := a ^ (2 * n)) (h := w) (Set.mem_univ _) (Set.mem_univ _) s2)
  -- 4. calculation
  have r3431_1 : a ^ (2 * n) ∈ (Set.univ : Set P) := Set.mem_univ _
  calc LeanBridges.GroupRings.coefficient (a ^ (2 * n)) (u + LeanBridges.GroupRings.element w) = LeanBridges.GroupRings.coefficient (a ^ (2 * n)) u := by exact (Parley.Proofs.Annals.UnitConjecture.ACoefficientUnchanged.a_coefficient_unchanged (G := P) (h := a ^ (2 * n)) (Set.mem_univ _) (u := u) (Set.mem_univ _) (v := LeanBridges.GroupRings.element w) (Set.mem_univ _) s3b)
    _ = 0 := hH7

end Parley.Proofs.Annals.UnitConjecture.OneTermMore
