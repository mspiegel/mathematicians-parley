module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/hammack/compose-rational-and-line.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.ComposeRationalAndLine.ComposeRationalAndLine

theorem compose_rational_and_line (f : ℝ → ℝ) (g : ℝ → ℝ) (hH3 : ∀ x : ℝ, f x = 1 / (x ^ 2 + 1)) (hH4 : ∀ x : ℝ, g x = 3 * x + 2) :
    (∀ x : ℝ, (g ∘ f) x = 3 / (x ^ 2 + 1) + 2 ∧ (f ∘ g) x = 1 / ((3 * x + 2) ^ 2 + 1)) := by
  -- 1. proof
  intro x
  -- 1.1. mun:function-value
  -- 1.2. mun:square-nonneg
  have s1_2 : x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := x))
  -- 1.3. inequalities, from 1.2
  have s1_3 : x ^ 2 + 1 > 0 := by linarith only [s1_2]
  -- 1.4. calculation
  have r29_1 : x ^ 2 + 1 > 0 := by exact s1_3
  have s1_4 : (g ∘ f) x = 3 / (x ^ 2 + 1) + 2 := by
    calc (g ∘ f) x = g (f x) := by exact (Parley.Items.Stdlib.Functions.mun_composition_value (Y := (Set.univ : Set ℝ)) (X := (Set.univ : Set ℝ)) (f := f) (g := g) (x := x) (W := (Set.univ : Set ℝ)) (Set.mem_univ _) (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _))
      _ = 3 * f x + 2 := by exact (hH4 (f x))
      _ = 3 * (1 / (x ^ 2 + 1)) + 2 := congrArg (fun t : ℝ => 3 * t + 2) (hH3 x)
      _ = 3 / (x ^ 2 + 1) + 2 := by have hz1 : x ^ 2 + 1 ≠ 0 := r29_1.ne'; field
  -- 1.5. mun:function-value f := g
  -- 1.6. mun:square-nonneg, from 1.5
  have s1_6 : g x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := g x))
  -- 1.7. inequalities, from 1.5, 1.6
  have s1_7 : g x ^ 2 + 1 > 0 := by linarith only [s1_6]
  -- 1.8. mun:square-nonneg
  have s1_8 : (3 * x + 2) ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := 3 * x + 2))
  -- 1.9. inequalities, from 1.8
  have s1_9 : (3 * x + 2) ^ 2 + 1 > 0 := by linarith only [s1_8]
  -- 1.10. calculation
  have r52_1 : g x ^ 2 + 1 > 0 := by exact s1_7
  have r52_2 : (3 * x + 2) ^ 2 + 1 > 0 := by exact s1_9
  have s1_10 : (f ∘ g) x = 1 / ((3 * x + 2) ^ 2 + 1) := by
    calc (f ∘ g) x = f (g x) := by exact (Parley.Items.Stdlib.Functions.mun_composition_value (Y := (Set.univ : Set ℝ)) (X := (Set.univ : Set ℝ)) (f := g) (g := f) (x := x) (W := (Set.univ : Set ℝ)) (Set.mem_univ _) (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _))
      _ = 1 / (g x ^ 2 + 1) := by exact (hH3 (g x))
      _ = 1 / ((3 * x + 2) ^ 2 + 1) := congrArg (fun t : ℝ => 1 / (t ^ 2 + 1)) (hH4 x)
  -- 1.11. join 1.4, 1.10
  have s1_11a : (g ∘ f) x = 3 / (x ^ 2 + 1) + 2 := s1_4
  have s1_11b : (f ∘ g) x = 1 / ((3 * x + 2) ^ 2 + 1) := s1_10
  exact ⟨s1_11a, s1_11b⟩

end Parley.Proofs.Hammack.ComposeRationalAndLine.ComposeRationalAndLine
