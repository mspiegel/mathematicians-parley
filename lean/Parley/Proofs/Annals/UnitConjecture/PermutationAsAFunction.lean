module

public import Functions
public import Groups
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Groups

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.PermutationAsAFunction

lemma permutation_as_a_function {α : Type*} [Nonempty α] (S : Set α) (j : α → ℤ → ℤ) (hH2 : Set.MapsTo j S (LeanBridges.Functions.permutations (Set.univ : Set ℤ))) (g : α) (hH3 : g ∈ S) :
    Set.MapsTo (j g) (Set.univ : Set ℤ) (Set.univ : Set ℤ) := by
  -- 1. mun:function-value f := j, x := g, from H3
  have s1 : j g ∈ LeanBridges.Functions.permutations (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := S) (E := LeanBridges.Functions.permutations (Set.univ : Set ℤ)) (f := j) (x := g) hH3 hH2)
  -- 2. def:permutation f := j(g), from 1
  have s2 : Set.MapsTo (j g) (Set.univ : Set ℤ) (Set.univ : Set ℤ) ∧ Set.InjOn (j g) (Set.univ : Set ℤ) ∧ Set.SurjOn (j g) (Set.univ : Set ℤ) (Set.univ : Set ℤ) := by exact ((Parley.Items.Stdlib.Groups.def_permutation (X := (Set.univ : Set ℤ)) (f := j g))).mp (LeanBridges.Groups.permutation_held s1)
  -- 3. def:one-to-one-onto f := j(g), from 2
  have s3 : Set.MapsTo (j g) (Set.univ : Set ℤ) (Set.univ : Set ℤ) ∧ Set.SurjOn (j g) (Set.univ : Set ℤ) (Set.univ : Set ℤ) := by exact (((Parley.Items.Stdlib.Functions.def_one_to_one_onto (X := (Set.univ : Set ℤ)) (Y := (Set.univ : Set ℤ)) (f := j g) (Set.mapsTo_univ _ _))).mp s2).2
  -- 4. def:onto f := j(g), from 3
  exact (((Parley.Items.Stdlib.Functions.def_onto (X := (Set.univ : Set ℤ)) (Y := (Set.univ : Set ℤ)) (f := j g) (Set.mapsTo_univ _ _))).mp s3).1

end Parley.Proofs.Annals.UnitConjecture.PermutationAsAFunction
