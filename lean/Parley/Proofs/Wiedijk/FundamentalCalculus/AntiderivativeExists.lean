module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Proofs.Wiedijk.FundamentalCalculus.DerivativeOfTheRise
public import Parley.Proofs.Wiedijk.FundamentalCalculus.RiseIsContinuous
public import Parley.Proofs.Wiedijk.FundamentalCalculus.RisingFunction

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.AntiderivativeExists

lemma antiderivative_exists (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) :
    (∃ G : ℝ → ℝ, Set.MapsTo G (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ (((Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (G x - G c) < ε)))) ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((G d - G x) / (d - x) - f x) < ε))))) := by
  -- 1. obtain G: lem:rising-function, from H3, H5
  obtain ⟨G, s1a, s1b⟩ := (Parley.Proofs.Wiedijk.FundamentalCalculus.RisingFunction.rising_function (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) hH5)
  -- 2. lem:rise-is-continuous, from H3, H5, 1
  have s2 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (G x - G c) < ε))) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.RiseIsContinuous.rise_is_continuous (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) hH5 (G := G) (Set.mapsTo_univ _ _) s1b)
  -- 3. proof
  have s3 : ∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((G d - G x) / (d - x) - f x) < ε)) := by
    intro x hK1
    -- 3.1. lem:derivative-of-the-rise, from H5, K1, 1
    exact (Parley.Proofs.Wiedijk.FundamentalCalculus.DerivativeOfTheRise.derivative_of_the_rise (a := a) (b := b) (f := f) (Set.mapsTo_univ _ _) hH5 (G := G) (Set.mapsTo_univ _ _) s1b (x := x) hK1)
  -- 4. exhibit, from 1, 2, 3
  exact ⟨G, Set.mapsTo_univ _ _, ⟨s2, s3⟩⟩

end Parley.Proofs.Wiedijk.FundamentalCalculus.AntiderivativeExists
