module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Hammack.CubeRootInjective.CubeInjective

/-! Written from proofs/hammack/cube-root-injective.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.CubeRootInjective.CubedMobiusOneToOne

theorem cubed_mobius_one_to_one (f : ℝ → ℝ) (hH1 : Set.MapsTo f ((Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ)) ((Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ))) (hH2 : ∀ x ∈ (Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ), f x = ((x + 1) / (x - 1)) ^ 3) :
    (Set.MapsTo f ((Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ)) ((Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ)) ∧ Set.InjOn f ((Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ))) := by
  have r67_1 : ∀ x ∈ (Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ), x ≠ 1 := by
    intro x h_x
    have hI : x ≠ 1 := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (1 : ℝ)) (u := x))).mp h_x).2)
    exact hI
  -- the theorem. proof
  have hG : ∀ s ∈ (Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ), ∀ t ∈ (Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ), f s = f t → s = t := by
    intro s hK1
    intro t hK2
    intro hA1
    -- 1. mun:remove-member u := s, Y := ℝ, a := 1, from K1
    have s1 : s ≠ 1 := by
      have hI : s ≠ 1 := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (1 : ℝ)) (u := s))).mp hK1).2)
      exact hI
    -- 2. mun:remove-member u := t, Y := ℝ, a := 1, from K2
    have s2 : t ≠ 1 := by
      have hI : t ≠ 1 := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (1 : ℝ)) (u := t))).mp hK2).2)
      exact hI
    -- 3. algebra, from 1
    have s3 : s - 1 ≠ 0 := by intro hyp; exact s1 (by linear_combination hyp)
    -- 4. algebra, from 2
    have s4 : t - 1 ≠ 0 := by intro hyp; exact s2 (by linear_combination hyp)
    -- 5. calculation
    have r90_1 : s - 1 ≠ 0 := by exact s3
    have r90_2 : t - 1 ≠ 0 := by exact s4
    have s5 : ((s + 1) / (s - 1)) ^ 3 = ((t + 1) / (t - 1)) ^ 3 := by
      calc ((s + 1) / (s - 1)) ^ 3 = f s := by exact (hH2 s hK1).symm
        _ = f t := hA1
        _ = ((t + 1) / (t - 1)) ^ 3 := by exact (hH2 t hK2)
    -- 6. lem:cube-injective a := (s + 1)/(s − 1), b := (t + 1)/(t − 1), from 5
    have r98_1 : s - 1 ≠ 0 := by exact s3
    have r98_2 : t - 1 ≠ 0 := by exact s4
    have s6 : (s + 1) / (s - 1) = (t + 1) / (t - 1) := by exact (Parley.Proofs.Hammack.CubeRootInjective.CubeInjective.cube_injective (a := (s + 1) / (s - 1)) (b := (t + 1) / (t - 1)) s5)
    -- 7. algebra, from 3, 4, 6
    have hz1 : s - 1 ≠ 0 := s3; have hz2 : t - 1 ≠ 0 := s4; linear_combination (norm := (field)) (-((1 / 2 : ℝ) * s * t) + (1 / 2 : ℝ) * s + (1 / 2 : ℝ) * t - (1 / 2 : ℝ)) * s6
  -- the suffices line. def:one-to-one, from G, H1
  exact ((Parley.Items.Stdlib.Functions.def_one_to_one (X := (Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ)) (Y := (Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ)) (f := f) hH1)).mpr ⟨hH1, hG⟩

end Parley.Proofs.Hammack.CubeRootInjective.CubedMobiusOneToOne
