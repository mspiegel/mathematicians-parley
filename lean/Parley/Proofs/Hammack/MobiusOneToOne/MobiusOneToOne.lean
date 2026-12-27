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
  have r8_1 : ∀ x ∈ (Set.univ : Set ℝ) \ ({(2 : ℝ)} : Set ℝ), x ≠ 2 := by
    intro x h_x
    have hI : x ≠ 2 := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (2 : ℝ)) (u := x))).mp h_x).2)
    exact hI
  -- the theorem. proof
  have hG : ∀ s ∈ (Set.univ : Set ℝ) \ ({(2 : ℝ)} : Set ℝ), ∀ t ∈ (Set.univ : Set ℝ) \ ({(2 : ℝ)} : Set ℝ), f s = f t → s = t := by
    intro s hK1
    intro t hK2
    intro hA1
    -- 1. mun:remove-member u := s, Y := ℝ, a := 2, from K1
    have s1 : s ≠ 2 := by
      have hI : s ≠ 2 := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (2 : ℝ)) (u := s))).mp hK1).2)
      exact hI
    -- 2. mun:remove-member u := t, Y := ℝ, a := 2, from K2
    have s2 : t ≠ 2 := by
      have hI : t ≠ 2 := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (2 : ℝ)) (u := t))).mp hK2).2)
      exact hI
    -- 3. calculation
    have r25_1 : s - 2 ≠ 0 := fun hyp => s1 (by linarith only [hyp])
    have r25_2 : t - 2 ≠ 0 := fun hyp => s2 (by linarith only [hyp])
    have s3 : (5 * s + 1) / (s - 2) = (5 * t + 1) / (t - 2) := by
      calc (5 * s + 1) / (s - 2) = f s := by exact (hH2 s hK1).symm
        _ = f t := hA1
        _ = (5 * t + 1) / (t - 2) := by exact (hH2 t hK2)
    -- 4. algebra, from 3
    have r33_1 : s - 2 ≠ 0 := fun hyp => s1 (by linarith only [hyp])
    have r33_2 : t - 2 ≠ 0 := fun hyp => s2 (by linarith only [hyp])
    have hz1 : s - 2 ≠ 0 := r33_1; have hz2 : t - 2 ≠ 0 := r33_2; linear_combination (norm := (field)) (-((1 / 11 : ℝ) * s * t) + (2 / 11 : ℝ) * s + (2 / 11 : ℝ) * t - (4 / 11 : ℝ)) * s3
  -- the suffices line. def:one-to-one, from G, H1
  exact ((Parley.Items.Stdlib.Functions.def_one_to_one (X := (Set.univ : Set ℝ) \ ({(2 : ℝ)} : Set ℝ)) (Y := (Set.univ : Set ℝ)) (f := f) (Set.mapsTo_univ _ _))).mpr ⟨Set.mapsTo_univ _ _, hG⟩

end Parley.Proofs.Hammack.MobiusOneToOne.MobiusOneToOne
