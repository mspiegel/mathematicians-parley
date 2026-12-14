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
public import Parley.Proofs.Hammack.ComposeRationalAndLine.SquarePlusOnePositive

/-! Written from proofs/hammack/compose-rational-and-line.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.ComposeRationalAndLine.ComposeRationalAndLine

theorem compose_rational_and_line (f : ℝ → ℝ) (g : ℝ → ℝ) (hH3 : ∀ x : ℝ, f x = 1 / (x ^ 2 + 1)) (hH4 : ∀ x : ℝ, g x = 3 * x + 2) :
    (∀ x : ℝ, (g ∘ f) x = 3 / (x ^ 2 + 1) + 2 ∧ (f ∘ g) x = 1 / ((3 * x + 2) ^ 2 + 1)) := by
  have r20_1 : ∀ x : ℝ, x ^ 2 + 1 > 0 := by intro x; (exact (Parley.Proofs.Hammack.ComposeRationalAndLine.SquarePlusOnePositive.square_plus_one_positive (x := x)))
  -- the theorem. proof
  intro x
  -- 1. mun:function-value
  -- 2. mun:square-nonneg
  have s2 : x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := x))
  -- 3. inequalities, from 2
  have s3 : x ^ 2 + 1 > 0 := by linarith only [s2]
  -- 4. calculation
  have r39_1 : x ^ 2 + 1 > 0 := by exact s3
  have s4 : (g ∘ f) x = 3 / (x ^ 2 + 1) + 2 := by
    calc (g ∘ f) x = g (f x) := by exact (Parley.Items.Stdlib.Functions.mun_composition_value (Y := (Set.univ : Set ℝ)) (X := (Set.univ : Set ℝ)) (f := f) (g := g) (x := x) (W := (Set.univ : Set ℝ)) (Set.mem_univ _) (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _))
      _ = 3 * f x + 2 := by exact (hH4 (f x))
      _ = 3 * (1 / (x ^ 2 + 1)) + 2 := congrArg (fun t : ℝ => 3 * t + 2) (hH3 x)
      _ = 3 / (x ^ 2 + 1) + 2 := by have hz1 : x ^ 2 + 1 ≠ 0 := r39_1.ne'; field
  -- 5. mun:function-value f := g
  -- 6. mun:square-nonneg, from 5
  have s6 : g x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := g x))
  -- 7. inequalities, from 5, 6
  have s7 : g x ^ 2 + 1 > 0 := by linarith only [s6]
  -- 8. mun:square-nonneg
  have s8 : (3 * x + 2) ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := 3 * x + 2))
  -- 9. inequalities, from 8
  have s9 : (3 * x + 2) ^ 2 + 1 > 0 := by linarith only [s8]
  -- 10. calculation
  have r62_1 : g x ^ 2 + 1 > 0 := by exact s7
  have r62_2 : (3 * x + 2) ^ 2 + 1 > 0 := by exact s9
  have s10 : (f ∘ g) x = 1 / ((3 * x + 2) ^ 2 + 1) := by
    calc (f ∘ g) x = f (g x) := by exact (Parley.Items.Stdlib.Functions.mun_composition_value (Y := (Set.univ : Set ℝ)) (X := (Set.univ : Set ℝ)) (f := g) (g := f) (x := x) (W := (Set.univ : Set ℝ)) (Set.mem_univ _) (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _))
      _ = 1 / (g x ^ 2 + 1) := by exact (hH3 (g x))
      _ = 1 / ((3 * x + 2) ^ 2 + 1) := congrArg (fun t : ℝ => 1 / (t ^ 2 + 1)) (hH4 x)
  -- 11. join 4, 10
  have s11a : (g ∘ f) x = 3 / (x ^ 2 + 1) + 2 := s4
  have s11b : (f ∘ g) x = 1 / ((3 * x + 2) ^ 2 + 1) := s10
  exact ⟨s11a, s11b⟩

end Parley.Proofs.Hammack.ComposeRationalAndLine.ComposeRationalAndLine
