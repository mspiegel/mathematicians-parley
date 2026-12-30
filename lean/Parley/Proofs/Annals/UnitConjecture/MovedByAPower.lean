module

public import Functions
public import Groups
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
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Annals.UnitConjecture.IdentityMovesNothing

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.MovedByAPower

lemma moved_by_a_power {G : Type*} [Group G] (F : G → ℤ → ℤ) (hH2 : Set.MapsTo F (Set.univ : Set G) (LeanBridges.Functions.permutations (Set.univ : Set ℤ))) (hH3 : ∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) (g : G) (hH4 : g ∈ (Set.univ : Set G)) (c : ℤ) (hH6 : ∀ x : ℤ, (F g) x = x + c) :
    (∀ n : ℤ, ∀ x : ℤ, (F (g ^ n)) x = x + n * c) := by
  -- 1. lem:identity-moves-nothing, from H3
  have s1 : ∀ x : ℤ, (F (1 : G)) x = x := by exact (Parley.Proofs.Annals.UnitConjecture.IdentityMovesNothing.identity_moves_nothing (G := G) (F := F) hH2 hH3)
  -- 2. induction on n starting at 0
  have s2 : ∀ n : ℤ, 0 ≤ n → (∀ x : ℤ, (F (g ^ n)) x = x + n * c) := by
    intro n h_n
    replace h_n : 0 ≤ n := by omega
    induction n, h_n using LeanBridges.Functions.le_induction with
    | base =>
      -- 2.1. proof
      intro x
      -- 2.1.1. mun:power-zero, from H4
      have s2_1_1 : g ^ (0 : ℤ) = (1 : G) := by exact (Parley.Items.Stdlib.Groups.mun_power_zero (G := G) (g := g) (Set.mem_univ _))
      -- 2.1.2. calculation
      calc (F (g ^ (0 : ℤ))) x = (F (1 : G)) x := congrArg (fun t : G => (F t) x) s2_1_1
        _ = x := by exact (s1 x)
        _ = x + 0 * c := by ring1
    | succ n hK2 hIH =>
      -- 2.2. mun:power-closed, from H4
      have s2_2 : g ^ n ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := g) (Set.mem_univ _) (n := n))
      -- 2.3. group algebra
      have s2_3 : g ^ (n + 1) = g ^ n * g := by group_words
      -- 2.4. proof
      intro x
      -- 2.4.1. instantiate x := x in H6
      have s2_4_1 : (F g) x = x + c := by exact (hH6 x)
      -- 2.4.2. calculation
      calc (F (g ^ (n + 1))) x = (F (g ^ n * g)) x := congrArg (fun t : G => (F t) x) s2_3
        _ = (F (g ^ n)) ((F g) x) := by exact (hH3 (g ^ n) (Set.mem_univ _) g (Set.mem_univ _) x)
        _ = (F (g ^ n)) (x + c) := congrArg (fun t : ℤ => (F (g ^ n)) t) s2_4_1
        _ = x + c + n * c := by exact (hIH (x + c))
        _ = x + (n + 1) * c := by ring1
  -- 3. proof
  intro n
  intro x
  -- 3.1. mun:integer-sign
  have s3_1 : 0 ≤ n ∨ 0 ≤ -n := by exact (Parley.Items.Stdlib.Numbers.mun_integer_sign (n := n))
  -- 3.2. cases, from 3.1
  rcases s3_1 with hC1 | hC2
  · skip
    -- 3.2.1. instantiate n := n, x := x in line 2, from C1
    exact (s2 n hC1 x)
  · skip
    -- 3.2.2. instantiate n := −n, x := x + n·c in line 2, from C2
    have s3_2_2 : (F (g ^ (-n))) (x + n * c) = x + n * c + -n * c := by exact (s2 (-n) hC2 (x + n * c))
    -- 3.2.3. algebra, from 3.2.2
    have s3_2_3 : (F (g ^ (-n))) (x + n * c) = x := by linear_combination s3_2_2
    -- 3.2.4. mun:power-closed, from H4
    have s3_2_4 : g ^ n ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := g) (Set.mem_univ _) (n := n))
    -- 3.2.5. mun:power-closed n := −n, from H4
    have s3_2_5 : g ^ (-n) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := g) (Set.mem_univ _) (n := -n))
    -- 3.2.6. group algebra
    have s3_2_6 : g ^ n * g ^ (-n) = (1 : G) := by group_words
    -- 3.2.7. calculation
    calc (F (g ^ n)) x = (F (g ^ n)) ((F (g ^ (-n))) (x + n * c)) := congrArg (fun t : ℤ => (F (g ^ n)) t) s3_2_3.symm
      _ = (F (g ^ n * g ^ (-n))) (x + n * c) := by exact (hH3 (g ^ n) (Set.mem_univ _) (g ^ (-n)) (Set.mem_univ _) (x + n * c)).symm
      _ = (F (1 : G)) (x + n * c) := congrArg (fun t : G => (F t) (x + n * c)) s3_2_6
      _ = x + n * c := by exact (s1 (x + n * c))

end Parley.Proofs.Annals.UnitConjecture.MovedByAPower
