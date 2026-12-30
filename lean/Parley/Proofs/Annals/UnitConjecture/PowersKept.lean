module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Annals.UnitConjecture.InverseKept
public import Parley.Proofs.Annals.UnitConjecture.MinusTwo
public import Parley.Proofs.Annals.UnitConjecture.Square

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.PowersKept

lemma powers_kept {G : Type*} [Group G] {K : Type*} [Group K] (f : G → K) (hH3 : Set.MapsTo f (Set.univ : Set G) (Set.univ : Set K)) (hH4 : ∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), f (g * h) = f g * f h) (g : G) (hH5 : g ∈ (Set.univ : Set G)) :
    f (g ^ (2 : ℤ)) = f g ^ (2 : ℤ) ∧ f (g ^ (-2 : ℤ)) = f g ^ (-2 : ℤ) := by
  -- 1. mun:power-closed n := 2, from H5
  have s1 : g ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := g) (Set.mem_univ _) (n := (2 : ℤ)))
  -- 2. lem:square, from H5
  have s2 : g ^ (2 : ℤ) = g * g := by exact (Parley.Proofs.Annals.UnitConjecture.Square.square (G := G) (g := g) (Set.mem_univ _))
  -- 3. calculation
  have s3 : f (g ^ (2 : ℤ)) = f g ^ (2 : ℤ) := by
    calc f (g ^ (2 : ℤ)) = f (g * g) := congrArg (fun t : G => f t) s2
      _ = f g * f g := by exact (hH4 g (Set.mem_univ _) g (Set.mem_univ _))
      _ = f g ^ (2 : ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.Square.square (G := K) (g := f g) (Set.mem_univ _)).symm
  -- 4. lem:minus-two, from H5
  have s4 : g ^ (-2 : ℤ) = (g ^ (2 : ℤ))⁻¹ := by exact (Parley.Proofs.Annals.UnitConjecture.MinusTwo.minus_two (G := G) (g := g) (Set.mem_univ _))
  -- 5. calculation
  have s5 : f (g ^ (-2 : ℤ)) = f g ^ (-2 : ℤ) := by
    calc f (g ^ (-2 : ℤ)) = f (g ^ (2 : ℤ))⁻¹ := congrArg (fun t : G => f t) s4
      _ = (f (g ^ (2 : ℤ)))⁻¹ := by exact (Parley.Proofs.Annals.UnitConjecture.InverseKept.inverse_kept (G := G) (K := K) (f := f) (Set.mapsTo_univ _ _) hH4 (g := g ^ (2 : ℤ)) (Set.mem_univ _))
      _ = (f g ^ (2 : ℤ))⁻¹ := congrArg (fun t : K => t⁻¹) s3
      _ = f g ^ (-2 : ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.MinusTwo.minus_two (G := K) (g := f g) (Set.mem_univ _)).symm
  -- 6. join 3, 5
  have s6a : f (g ^ (2 : ℤ)) = f g ^ (2 : ℤ) := s3
  have s6b : f (g ^ (-2 : ℤ)) = f g ^ (-2 : ℤ) := s5
  exact ⟨s6a, s6b⟩

end Parley.Proofs.Annals.UnitConjecture.PowersKept
