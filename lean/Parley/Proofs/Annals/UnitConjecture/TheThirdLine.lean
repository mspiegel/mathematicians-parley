module

public import Functions
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Monoid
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Annals.UnitConjecture.MovedByTheSquares
public import Parley.Proofs.Annals.UnitConjecture.Square

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.TheThirdLine

lemma the_third_line {G : Type*} [Group G] (F : G → ℤ → ℤ) (hH2 : Set.MapsTo F (Set.univ : Set G) (LeanBridges.Functions.permutations (Set.univ : Set ℤ))) (hH3 : ∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) (a : G) (hH4 : a ∈ (Set.univ : Set G)) (b : G) (hH5 : b ∈ (Set.univ : Set G)) (hH6 : ∀ x : ℤ, (F a) x = -x) (hH7 : ∀ x : ℤ, (F b) x = -(x + 1)) (i : ℤ) (j : ℤ) (k : ℤ) :
    (∀ x : ℤ, (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k))) x = x + 2 * k) := by
  -- 1. axi:group-closed, from H4, H5
  have s1 : a * b ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := a) (b := b) (Set.mem_univ _) (Set.mem_univ _))
  -- 2. lem:square g := a, from H4
  have s2 : a ^ (2 : ℤ) = a * a := by exact (Parley.Proofs.Annals.UnitConjecture.Square.square (G := G) (g := a) (Set.mem_univ _))
  -- 3. lem:square g := b, from H5
  have s3 : b ^ (2 : ℤ) = b * b := by exact (Parley.Proofs.Annals.UnitConjecture.Square.square (G := G) (g := b) (Set.mem_univ _))
  -- 4. lem:square g := a·b, from 1
  have s4 : (a * b) ^ (2 : ℤ) = a * b * (a * b) := by exact (Parley.Proofs.Annals.UnitConjecture.Square.square (G := G) (g := a * b) (Set.mem_univ _))
  -- 5. proof
  have s5 : ∀ x : ℤ, (F (a ^ (2 : ℤ))) x = x + 0 := by
    intro x
    -- 5.1. instantiate x := x in H6
    have s5_1 : (F a) x = -x := by exact (hH6 x)
    -- 5.2. calculation
    calc (F (a ^ (2 : ℤ))) x = (F (a * a)) x := congrArg (fun t : G => (F t) x) s2
      _ = (F a) ((F a) x) := by exact (hH3 a (Set.mem_univ _) a (Set.mem_univ _) x)
      _ = (F a) (-x) := congrArg (fun t : ℤ => (F a) t) s5_1
      _ = -(-x) := by exact (hH6 (-x))
      _ = x + 0 := by
          refine (show -(-x) = x + 0 ↔ -(-x) = x by simp only [add_zero]).mpr ?_
          ring1
  -- 6. proof
  have s6 : ∀ x : ℤ, (F (b ^ (2 : ℤ))) x = x + 0 := by
    intro x
    -- 6.1. instantiate x := x in H7
    have s6_1 : (F b) x = -(x + 1) := by exact (hH7 x)
    -- 6.2. calculation
    calc (F (b ^ (2 : ℤ))) x = (F (b * b)) x := congrArg (fun t : G => (F t) x) s3
      _ = (F b) ((F b) x) := by exact (hH3 b (Set.mem_univ _) b (Set.mem_univ _) x)
      _ = (F b) (-(x + 1)) := congrArg (fun t : ℤ => (F b) t) s6_1
      _ = -(-(x + 1) + 1) := by exact (hH7 (-(x + 1)))
      _ = x + 0 := by
          refine (show -(-(x + 1) + 1) = x + 0 ↔ -(-(x + 1) + 1) = x by simp only [add_zero]).mpr ?_
          ring1
  -- 7. proof
  have s7 : ∀ x : ℤ, (F (a * b)) x = x + 1 := by
    intro x
    -- 7.1. instantiate x := x in H7
    have s7_1 : (F b) x = -(x + 1) := by exact (hH7 x)
    -- 7.2. calculation
    calc (F (a * b)) x = (F a) ((F b) x) := by exact (hH3 a (Set.mem_univ _) b (Set.mem_univ _) x)
      _ = (F a) (-(x + 1)) := congrArg (fun t : ℤ => (F a) t) s7_1
      _ = -(-(x + 1)) := by exact (hH6 (-(x + 1)))
      _ = x + 1 := by ring1
  -- 8. proof
  have s8 : ∀ x : ℤ, (F ((a * b) ^ (2 : ℤ))) x = x + 2 := by
    intro x
    -- 8.1. instantiate x := x in line 7
    have s8_1 : (F (a * b)) x = x + 1 := by exact (s7 x)
    -- 8.2. calculation
    calc (F ((a * b) ^ (2 : ℤ))) x = (F (a * b * (a * b))) x := congrArg (fun t : G => (F t) x) s4
      _ = (F (a * b)) ((F (a * b)) x) := by exact (hH3 (a * b) (Set.mem_univ _) (a * b) (Set.mem_univ _) x)
      _ = (F (a * b)) (x + 1) := congrArg (fun t : ℤ => (F (a * b)) t) s8_1
      _ = x + 1 + 1 := by exact (s7 (x + 1))
      _ = x + 2 := by ring1
  -- 9. lem:moved-by-the-squares p := 0, q := 0, r := 2, from H3, H4, H5, 5, 6, 8
  have s9 : ∀ x : ℤ, (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k))) x = x + (i * 0 + j * 0 + k * 2) := by exact (Parley.Proofs.Annals.UnitConjecture.MovedByTheSquares.moved_by_the_squares (G := G) (F := F) hH2 hH3 (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) (p := (0 : ℤ)) (q := (0 : ℤ)) (r := (2 : ℤ)) s5 s6 s8 (i := i) (j := j) (k := k))
  -- 10. proof
  intro x
  -- 10.1. calculation
  calc (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k))) x = x + (i * 0 + j * 0 + k * 2) := by exact (s9 x)
    _ = x + 2 * k := by ring1

end Parley.Proofs.Annals.UnitConjecture.TheThirdLine
