module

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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Annals.UnitConjecture.MovedPast

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.PowersCommute

lemma powers_commute {G : Type*} [Group G] (u : G) (hH2 : u ∈ (Set.univ : Set G)) (v : G) (hH3 : v ∈ (Set.univ : Set G)) (m : ℤ) (n : ℤ) (hH6 : u * v = v * u) :
    u ^ m * v ^ n = v ^ n * u ^ m := by
  -- 1. lem:moved-past g := u, u := v, from H2, H3, H6
  have s1 : u * v ^ n = v ^ n * u := by exact (Parley.Proofs.Annals.UnitConjecture.MovedPast.moved_past (G := G) (g := u) (Set.mem_univ _) (u := v) (Set.mem_univ _) (v := v) (Set.mem_univ _) (n := n) hH6)
  -- 2. restate 1
  have s2 : v ^ n * u = u * v ^ n := by exact s1.symm
  -- 3. mun:power-closed g := v, from H3
  have s3 : v ^ n ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := v) (Set.mem_univ _) (n := n))
  -- 4. lem:moved-past g := vⁿ, v := u, n := m, from H2, 2, 3
  have s4 : v ^ n * u ^ m = u ^ m * v ^ n := by exact (Parley.Proofs.Annals.UnitConjecture.MovedPast.moved_past (G := G) (g := v ^ n) (Set.mem_univ _) (u := u) (Set.mem_univ _) (v := u) (Set.mem_univ _) (n := m) s2)
  -- 5. restate 4
  exact s4.symm

end Parley.Proofs.Annals.UnitConjecture.PowersCommute
