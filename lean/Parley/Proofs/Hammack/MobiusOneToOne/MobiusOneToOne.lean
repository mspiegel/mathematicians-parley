module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/hammack/mobius-one-to-one.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.MobiusOneToOne.MobiusOneToOne

theorem mobius_one_to_one (f : ℝ → ℝ) (hH1 : Set.MapsTo f ((Set.univ : Set ℝ) \ ({(2 : ℝ)} : Set ℝ)) (Set.univ : Set ℝ)) (hH2 : ∀ x ∈ (Set.univ : Set ℝ) \ ({(2 : ℝ)} : Set ℝ), f x = (5 * x + 1) / (x - 2)) :
    (Set.MapsTo f ((Set.univ : Set ℝ) \ ({(2 : ℝ)} : Set ℝ)) (Set.univ : Set ℝ) ∧ Set.InjOn f ((Set.univ : Set ℝ) \ ({(2 : ℝ)} : Set ℝ))) := by
  -- 1. proof
  have s1 : ∀ s ∈ (Set.univ : Set ℝ) \ ({(2 : ℝ)} : Set ℝ), ∀ t ∈ (Set.univ : Set ℝ) \ ({(2 : ℝ)} : Set ℝ), f s = f t → s = t := by
    intro s hK1
    intro t hK2
    intro hA1
    -- 1.1. mun:remove-member u := s, Y := ℝ, a := 2, from K1
    have s1_1 : s ≠ 2 := by
      have hI : s ≠ 2 := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (2 : ℝ)) (u := s))).mp hK1).2)
      exact hI
    -- 1.2. mun:remove-member u := t, Y := ℝ, a := 2, from K2
    have s1_2 : t ≠ 2 := by
      have hI : t ≠ 2 := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (2 : ℝ)) (u := t))).mp hK2).2)
      exact hI
    -- 1.3. calculation
    have r23_1 : s - 2 ≠ 0 := fun h => s1_1 (by linarith only [h])
    have r23_2 : t - 2 ≠ 0 := fun h => s1_2 (by linarith only [h])
    have s1_3 : (5 * s + 1) / (s - 2) = (5 * t + 1) / (t - 2) := by
      calc (5 * s + 1) / (s - 2) = f s := by exact (hH2 s hK1).symm
        _ = f t := hA1
        _ = (5 * t + 1) / (t - 2) := by exact (hH2 t hK2)
    -- 1.4. algebra, from 1.3
    have r31_1 : s - 2 ≠ 0 := fun h => s1_1 (by linarith only [h])
    have r31_2 : t - 2 ≠ 0 := fun h => s1_2 (by linarith only [h])
    have hz1 : s - 2 ≠ 0 := r31_1; have hz2 : t - 2 ≠ 0 := r31_2; linear_combination (norm := (field)) (-((1 / 11 : ℝ) * s * t) + (2 / 11 : ℝ) * s + (2 / 11 : ℝ) * t - (4 / 11 : ℝ)) * s1_3
  -- 2. def:one-to-one, from H1, 1
  exact ((Parley.Items.Stdlib.Functions.def_one_to_one (X := (Set.univ : Set ℝ) \ ({(2 : ℝ)} : Set ℝ)) (Y := (Set.univ : Set ℝ)) (f := f) (Set.mapsTo_univ _ _))).mpr ⟨Set.mapsTo_univ _ _, s1⟩

end Parley.Proofs.Hammack.MobiusOneToOne.MobiusOneToOne
