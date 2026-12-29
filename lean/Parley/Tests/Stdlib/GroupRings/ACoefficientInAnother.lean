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
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.GroupRings

/-! Written from tests/stdlib/group-rings.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.GroupRings.ACoefficientInAnother

theorem a_coefficient_in_another {G : Type*} [Group G] (g : G) (hH2 : g ∈ (Set.univ : Set G)) (h : G) (hH3 : h ∈ (Set.univ : Set G)) (hH4 : ¬ g = h) :
    LeanBridges.GroupRings.element h ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) ∧ LeanBridges.GroupRings.coefficient g (LeanBridges.GroupRings.element h) = 0 := by
  -- 1. thm:coefficient-of-another, from H2, H3, H4
  have s1a : LeanBridges.GroupRings.element h ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := by exact (Parley.Items.Stdlib.GroupRings.thm_coefficient_of_another_1 (G := G) (g := g) (h := h) (Set.mem_univ _) (Set.mem_univ _) hH4)
  have s1b : LeanBridges.GroupRings.coefficient g (LeanBridges.GroupRings.element h) = 0 := by exact (Parley.Items.Stdlib.GroupRings.thm_coefficient_of_another_2 (G := G) (g := g) (h := h) (Set.mem_univ _) (Set.mem_univ _) hH4)
  exact ⟨s1a, s1b⟩

end Parley.Tests.Stdlib.GroupRings.ACoefficientInAnother
