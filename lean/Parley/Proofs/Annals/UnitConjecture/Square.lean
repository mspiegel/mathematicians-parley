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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.Square

lemma square {G : Type*} [Group G] (g : G) (hH2 : g ∈ (Set.univ : Set G)) :
    g ^ (2 : ℤ) = g * g := by
  -- 1. mun:power-one, from H2
  have s1 : g ^ (1 : ℤ) = g := by exact (Parley.Items.Stdlib.Groups.mun_power_one (G := G) (g := g) (Set.mem_univ _))
  -- 2. calculation
  calc g ^ (2 : ℤ) = g ^ (1 + 1 : ℤ) := by norm_num
    _ = g ^ (1 : ℤ) * g ^ (1 : ℤ) := by exact (Parley.Items.Stdlib.Groups.thm_power_of_a_sum (G := G) (g := g) (Set.mem_univ _) (m := (1 : ℤ)) (n := (1 : ℤ)))
    _ = g * g := congrArg (fun t : G => t * t) s1

end Parley.Proofs.Annals.UnitConjecture.Square
