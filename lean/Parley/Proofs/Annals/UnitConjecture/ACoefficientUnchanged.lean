module

public import GroupRings
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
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
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.GroupRings
public import Parley.Proofs.Annals.UnitConjecture.BitsThatAgreeModuloTwo

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.ACoefficientUnchanged

lemma a_coefficient_unchanged {G : Type*} [Group G] (h : G) (hH2 : h ∈ (Set.univ : Set G)) (u : MonoidAlgebra (ZMod 2) G) (hH3 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (v : MonoidAlgebra (ZMod 2) G) (hH4 : v ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (hH5 : LeanBridges.GroupRings.coefficient h v = 0) :
    LeanBridges.GroupRings.coefficient h (u + v) = LeanBridges.GroupRings.coefficient h u := by
  -- 1. thm:coefficient-of-a-sum g := h, from H2, H3, H4
  have s1 : LeanBridges.GroupRings.coefficient h (u + v) ≡ LeanBridges.GroupRings.coefficient h u + LeanBridges.GroupRings.coefficient h v [ZMOD (2 : ℤ)] := by exact (Parley.Items.Stdlib.GroupRings.thm_coefficient_of_a_sum (G := G) (g := h) (u := u) (v := v) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _))
  -- 2. mun:coefficient-zero-or-one g := h, from H2, H3
  have s2 : LeanBridges.GroupRings.coefficient h u ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ) := by exact (Parley.Items.Stdlib.GroupRings.mun_coefficient_zero_or_one (G := G) (g := h) (u := u) (Set.mem_univ _) (Set.mem_univ _))
  -- 3. mun:coefficient-zero-or-one g := h, u := u + v, from H2
  have r3373_1 : u + v ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  have s3 : LeanBridges.GroupRings.coefficient h (u + v) ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ) := by exact (Parley.Items.Stdlib.GroupRings.mun_coefficient_zero_or_one (G := G) (g := h) (u := u + v) (Set.mem_univ _) (Set.mem_univ _))
  -- 4. mun:coefficient-zero-or-one g := h, u := v, from H2, H4
  have s4 : LeanBridges.GroupRings.coefficient h v ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ) := by exact (Parley.Items.Stdlib.GroupRings.mun_coefficient_zero_or_one (G := G) (g := h) (u := v) (Set.mem_univ _) (Set.mem_univ _))
  -- 5. lem:bits-that-agree-modulo-two c := the coefficient of h in u + v, d := the coefficient of h in u, z := the coefficient of h in v, from H5, 1, 2, 3, 4
  exact (Parley.Proofs.Annals.UnitConjecture.BitsThatAgreeModuloTwo.bits_that_agree_modulo_two (c := LeanBridges.GroupRings.coefficient h (u + v)) s3 (d := LeanBridges.GroupRings.coefficient h u) s2 (z := LeanBridges.GroupRings.coefficient h v) s4 hH5 s1)

end Parley.Proofs.Annals.UnitConjecture.ACoefficientUnchanged
