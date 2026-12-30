module

public import Functions
public import Groups
public import Mathlib.Algebra.Group.Defs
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Groups

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.IdentityMovesNothing

lemma identity_moves_nothing {G : Type*} [Group G] (F : G → ℤ → ℤ) (hH2 : Set.MapsTo F (Set.univ : Set G) (LeanBridges.Functions.permutations (Set.univ : Set ℤ))) (hH3 : ∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) :
    (∀ x : ℤ, (F (1 : G)) x = x) := by
  -- 1. axi:group-identity-closed
  have s1 : (1 : G) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_identity_closed (G := G))
  -- 2. mun:function-value f := F, x := e, from 1
  have s2 : F (1 : G) ∈ LeanBridges.Functions.permutations (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := (Set.univ : Set G)) (E := LeanBridges.Functions.permutations (Set.univ : Set ℤ)) (f := F) (x := (1 : G)) (Set.mem_univ _) hH2)
  -- 3. def:permutation f := F(e), from 2
  have s3 : Set.MapsTo (F (1 : G)) (Set.univ : Set ℤ) (Set.univ : Set ℤ) ∧ Set.InjOn (F (1 : G)) (Set.univ : Set ℤ) ∧ Set.SurjOn (F (1 : G)) (Set.univ : Set ℤ) (Set.univ : Set ℤ) := by exact ((Parley.Items.Stdlib.Groups.def_permutation (X := (Set.univ : Set ℤ)) (f := F (1 : G)))).mp (LeanBridges.Groups.permutation_held s2)
  -- 4. def:one-to-one-onto f := F(e), from 3
  have s4 : Set.MapsTo (F (1 : G)) (Set.univ : Set ℤ) (Set.univ : Set ℤ) ∧ Set.InjOn (F (1 : G)) (Set.univ : Set ℤ) := by exact (((Parley.Items.Stdlib.Functions.def_one_to_one_onto (X := (Set.univ : Set ℤ)) (Y := (Set.univ : Set ℤ)) (f := F (1 : G)) (Set.mapsTo_univ _ _))).mp s3).1
  -- 5. def:one-to-one f := F(e), from 4
  have s5a : Set.MapsTo (F (1 : G)) (Set.univ : Set ℤ) (Set.univ : Set ℤ) := by exact (((Parley.Items.Stdlib.Functions.def_one_to_one (X := (Set.univ : Set ℤ)) (Y := (Set.univ : Set ℤ)) (f := F (1 : G)) (Set.mapsTo_univ _ _))).mp s4).1
  have s5b : ∀ x : ℤ, ∀ y : ℤ, (F (1 : G)) x = (F (1 : G)) y → x = y := by simpa only [Set.mem_univ, forall_const] using (((Parley.Items.Stdlib.Functions.def_one_to_one (X := (Set.univ : Set ℤ)) (Y := (Set.univ : Set ℤ)) (f := F (1 : G)) (Set.mapsTo_univ _ _))).mp s4).2
  -- 6. proof
  intro x
  -- 6.1. axi:group-identity a := e, from 1
  have s6_1 : (1 : G) * (1 : G) = (1 : G) := by exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := G) (a := (1 : G)) (Set.mem_univ _))
  -- 6.2. calculation
  have s6_2 : (F (1 : G)) ((F (1 : G)) x) = (F (1 : G)) x := by
    calc (F (1 : G)) ((F (1 : G)) x) = (F ((1 : G) * (1 : G))) x := by exact (hH3 (1 : G) (Set.mem_univ _) (1 : G) (Set.mem_univ _) x).symm
      _ = (F (1 : G)) x := congrArg (fun t : G => (F t) x) s6_1
  -- 6.3. instantiate x := F(e)(x), y := x in line 5, from 6.2
  exact (s5b ((F (1 : G)) x) x s6_2)

end Parley.Proofs.Annals.UnitConjecture.IdentityMovesNothing
