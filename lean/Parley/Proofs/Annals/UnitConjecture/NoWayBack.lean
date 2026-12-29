module

public import Functions
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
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
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Proofs.Annals.UnitConjecture.IdentityMovesNothing
public import Parley.Proofs.Annals.UnitConjecture.MovedByAPower

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.NoWayBack

lemma no_way_back {G : Type*} [Group G] (F : G → ℤ → ℤ) (hH2 : Set.MapsTo F (Set.univ : Set G) (LeanBridges.Functions.permutations (Set.univ : Set ℤ))) (hH3 : ∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) (g : G) (hH4 : g ∈ (Set.univ : Set G)) (c : ℤ) (hH6 : ∀ x : ℤ, (F g) x = x + c) (n : ℤ) (hH7 : 0 < n) (hH8 : g ^ n = (1 : G)) :
    c = 0 := by
  -- 1. lem:moved-by-a-power, from H3, H4, H6
  have s1 : ∀ m : ℤ, ∀ x : ℤ, (F (g ^ m)) x = x + m * c := by exact (Parley.Proofs.Annals.UnitConjecture.MovedByAPower.moved_by_a_power (G := G) (F := F) hH2 hH3 (g := g) (Set.mem_univ _) (c := c) hH6)
  -- 2. instantiate m := n, x := 0 in line 1
  have s2 : (F (g ^ n)) 0 = 0 + n * c := by exact (s1 n (0 : ℤ))
  -- 3. substitute gⁿ = e (H8) into line 2
  have s3 : (F (1 : G)) 0 = 0 + n * c := Eq.subst (motive := (fun t : G => (F t) 0 = 0 + n * c)) hH8 s2
  -- 4. lem:identity-moves-nothing, from H3
  have s4 : ∀ x : ℤ, (F (1 : G)) x = x := by exact (Parley.Proofs.Annals.UnitConjecture.IdentityMovesNothing.identity_moves_nothing (G := G) (F := F) hH2 hH3)
  -- 5. instantiate x := 0 in line 4
  have s5 : (F (1 : G)) 0 = 0 := by exact (s4 (0 : ℤ))
  -- 6. calculation
  qify
  calc (c : ℚ) = (0 + (n : ℚ) * (c : ℚ)) / (n : ℚ) := by
        refine (show (c : ℚ) = (0 + (n : ℚ) * (c : ℚ)) / (n : ℚ) ↔ (c : ℚ) = (n : ℚ) * (c : ℚ) / (n : ℚ) by simp only [zero_add]).mpr ?_
        have hz1 : (n : ℚ) ≠ 0 := (by positivity); field
    _ = ((F (1 : G)) 0 : ℚ) / (n : ℚ) := by
        have e_w : 0 + (n : ℚ) * (c : ℚ) = ((F (1 : G)) 0 : ℚ) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s3.symm; push_cast at hyp ⊢; linear_combination hyp
        exact congrArg (fun t : ℚ => t / (n : ℚ)) e_w
    _ = 0 / (n : ℚ) := by
        have e_w : ((F (1 : G)) 0 : ℚ) = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s5; push_cast at hyp ⊢; linear_combination hyp
        exact congrArg (fun t : ℚ => t / (n : ℚ)) e_w
    _ = 0 := by have hz1 : (n : ℚ) ≠ 0 := (by positivity); field

end Parley.Proofs.Annals.UnitConjecture.NoWayBack
