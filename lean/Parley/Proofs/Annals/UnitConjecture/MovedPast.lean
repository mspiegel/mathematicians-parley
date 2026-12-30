module

public import Functions
public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.MovedPast

lemma moved_past {G : Type*} [Group G] (g : G) (hH2 : g ∈ (Set.univ : Set G)) (u : G) (hH3 : u ∈ (Set.univ : Set G)) (v : G) (hH4 : v ∈ (Set.univ : Set G)) (n : ℤ) (hH6 : g * u = v * g) :
    g * u ^ n = v ^ n * g := by
  -- 1. induction on k starting at 0
  have s1 : ∀ k : ℤ, 0 ≤ k → g * u ^ k = v ^ k * g := by
    intro k h_k
    replace h_k : 0 ≤ k := by omega
    induction k, h_k using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. group algebra
      group_words
    | succ k hK hIH =>
      -- 1.2. calculation
      calc g * u ^ (k + 1) = v ^ k * g * u := LeanBridges.Groups.multiplied_equation (1 : G) u hIH (by group_words) (by group_words)
        _ = v ^ (k + 1) * g := LeanBridges.Groups.multiplied_equation (v ^ k) (1 : G) hH6 (by group_words) (by group_words)
  -- 2. mun:integer-sign
  have s2 : 0 ≤ n ∨ 0 ≤ -n := by exact (Parley.Items.Stdlib.Numbers.mun_integer_sign (n := n))
  -- 3. cases, from 2
  rcases s2 with hC1 | hC2
  · skip
    -- 3.1. instantiate k := n in line 1, from C1
    exact (s1 n hC1)
  · skip
    -- 3.2. instantiate k := −n in line 1, from C2
    have s3_2 : g * u ^ (-n) = v ^ (-n) * g := by exact (s1 (-n) hC2)
    -- 3.3. group algebra, from 3.2
    exact LeanBridges.Groups.multiplied_equation (v ^ n) (u ^ n) (Eq.symm s3_2) (by group_words) (by group_words)

end Parley.Proofs.Annals.UnitConjecture.MovedPast
