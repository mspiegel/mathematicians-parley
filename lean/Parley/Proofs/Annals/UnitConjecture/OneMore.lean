module

public import Functions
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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Annals.UnitConjecture.AnOddNumberIsNotZero
public import Parley.Proofs.Annals.UnitConjecture.NoWayBack

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.OneMore

lemma one_more {G : Type*} [Group G] (F : G → ℤ → ℤ) (hH2 : Set.MapsTo F (Set.univ : Set G) (LeanBridges.Functions.permutations (Set.univ : Set ℤ))) (hH3 : ∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) (w : G) (hH4 : w ∈ (Set.univ : Set G)) (c : G) (hH5 : c ∈ (Set.univ : Set G)) (k : ℤ) (hH7 : ∀ x : ℤ, (F w) x = x + 2 * k) (hH8 : ∀ x : ℤ, (F c) x = x + 1) (n : ℤ) (hH9 : 0 < n) :
    ¬ (w * c) ^ n = (1 : G) := by
  -- the theorem. contradiction
  intro hS
  -- 1. axi:group-closed a := w, b := c, from H4, H5
  have s1 : w * c ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := w) (b := c) (Set.mem_univ _) (Set.mem_univ _))
  -- 2. proof
  have s2 : ∀ x : ℤ, (F (w * c)) x = x + (2 * k + 1) := by
    intro x
    -- 2.1. instantiate x := x in H8
    have s2_1 : (F c) x = x + 1 := by exact (hH8 x)
    -- 2.2. calculation
    calc (F (w * c)) x = (F w) ((F c) x) := by exact (hH3 w (Set.mem_univ _) c (Set.mem_univ _) x)
      _ = (F w) (x + 1) := congrArg (fun t : ℤ => (F w) t) s2_1
      _ = x + 1 + 2 * k := by exact (hH7 (x + 1))
      _ = x + (2 * k + 1) := by ring1
  -- 3. lem:no-way-back g := w·c, c := 2k + 1, from H3, S, 1, 2
  have s3 : 2 * k + 1 = 0 := by exact (Parley.Proofs.Annals.UnitConjecture.NoWayBack.no_way_back (G := G) (F := F) hH2 hH3 (g := w * c) (Set.mem_univ _) (c := 2 * k + 1) s2 (n := n) hH9 hS)
  -- 4. lem:an-odd-number-is-not-zero
  have s4 : 2 * k + 1 ≠ 0 := by exact (Parley.Proofs.Annals.UnitConjecture.AnOddNumberIsNotZero.an_odd_number_is_not_zero (k := k))
  exact s4 s3

end Parley.Proofs.Annals.UnitConjecture.OneMore
