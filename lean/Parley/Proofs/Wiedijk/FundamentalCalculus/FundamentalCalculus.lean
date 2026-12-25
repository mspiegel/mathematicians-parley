module

public import Reasoning
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Proofs.Wiedijk.FundamentalCalculus
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.FundamentalCalculus.DerivativeOfTheRise
public import Parley.Proofs.Wiedijk.FundamentalCalculus.IntegralFromAntiderivative
public import Parley.Proofs.Wiedijk.FundamentalCalculus.IntegralWithinADomain
public import Parley.Proofs.Wiedijk.FundamentalCalculus.IntervalWithin
public import Parley.Proofs.Wiedijk.FundamentalCalculus.RiseIsContinuous
public import Parley.Proofs.Wiedijk.FundamentalCalculus.RisingFunction
public import Parley.Stdlib.Continuity.ContinuousOnPart
public import Parley.Stdlib.Integrals.IntegralValue

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.FundamentalCalculus

theorem fundamental_calculus (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) (A : ℝ → ℝ) (hD4 : ∀ x : ℝ, x ∈ (Set.Icc a b : Set ℝ) → A x = LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a x : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → ((c 0 = a ∧ c n = x) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ c k - c (k - 1) ∧ c k - c (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → c (k - 1) ≤ t k ∧ t k ≤ c k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (c k - c (k - 1)) : ℝ)) - I) < ε)))))) :
    (∀ x ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a x : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → ((c 0 = a ∧ c n = x) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ c k - c (k - 1) ∧ c k - c (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → c (k - 1) ≤ t k ∧ t k ≤ c k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (c k - c (k - 1)) : ℝ)) - A x) < ε))))) ∧ ((Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (A x - A c) < ε)))) ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((A d - A x) / (d - x) - f x) < ε))) ∧ (∀ F : ℝ → ℝ, Set.MapsTo F (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) → ((Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε)))) ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((F d - F x) / (d - x) - f x) < ε))) → LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε))))) = F b - F a) := by
  -- 1. obtain G: lem:rising-function, from H3, H5
  obtain ⟨G, s1a, s1b⟩ := (Parley.Proofs.Wiedijk.FundamentalCalculus.RisingFunction.rising_function (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) hH5)
  -- 2. lem:rise-is-continuous, from H3, H5, 1
  have s2 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (G x - G c) < ε))) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.RiseIsContinuous.rise_is_continuous (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) hH5 (G := G) (Set.mapsTo_univ _ _) s1b)
  -- 3. proof
  have s3 : ∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((G d - G x) / (d - x) - f x) < ε)) := by
    intro x hK1
    -- 3.1. lem:derivative-of-the-rise, from H5, K1, 1
    exact (Parley.Proofs.Wiedijk.FundamentalCalculus.DerivativeOfTheRise.derivative_of_the_rise (a := a) (b := b) (f := f) (Set.mapsTo_univ _ _) hH5 (G := G) (Set.mapsTo_univ _ _) s1b (x := x) hK1)
  -- 4. mun:interval-real
  have s4 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  -- 5. def:interval x := a, from H3
  have r2491_1 : a ≤ a := by linarith
  have s5 : a ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := a) (a := a) (b := b))).mpr ⟨⟨by trivial, r2491_1⟩, hH3⟩
  -- 6. membership, from 1, 5
  -- 7. proof
  have s7 : ∀ x ∈ (Set.Icc a b : Set ℝ), (True ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a x : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → ((c 0 = a ∧ c n = x) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ c k - c (k - 1) ∧ c k - c (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → c (k - 1) ≤ t k ∧ t k ≤ c k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (c k - c (k - 1)) : ℝ)) - (G x - G a)) < ε)))))) ∧ A x = G x - G a := by
    intro x hK2
    -- 7.1. def:interval, from K2
    have s7_1 : (True ∧ a ≤ x) ∧ x ≤ b := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := a) (b := b))).mp hK2).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := a) (b := b))).mp hK2).2⟩
    -- 7.2. lem:interval-within, from K2, 5
    have s7_2 : (Set.Icc a x : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.IntervalWithin.interval_within (a := a) (b := b) (u := a) s5 (v := x) hK2)
    -- 7.3. thm:continuous-on-part, from H5, 4, 7.2
    have s7_3 : (Set.Icc a x : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a x : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ d ∈ (Set.Icc a x : Set ℝ), abs (d - c) < δ → abs (f d - f c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.Icc a b : Set ℝ)) s4 (E := (Set.Icc a x : Set ℝ)) s7_2 (f := f) (Set.mapsTo_univ _ _) hH5)
    -- 7.4. thm:continuous-on-part f := G, from 2, 4, 7.2
    have s7_4 : (Set.Icc a x : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a x : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ d ∈ (Set.Icc a x : Set ℝ), abs (d - c) < δ → abs (G d - G c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.Icc a b : Set ℝ)) s4 (E := (Set.Icc a x : Set ℝ)) s7_2 (f := G) (Set.mapsTo_univ _ _) s2)
    -- 7.5. proof
    have s7_5 : ∀ u ∈ (Set.Ioo a x : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (u - δ) (u + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - u) ∧ abs (x - u) < δ → abs ((G x - G u) / (x - u) - f u) < ε)) := by
      intro u hK3
      -- 7.5.1. def:open-interval, from K3
      have s7_5_1 : (True ∧ a < u) ∧ u < x := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := u) (a := a) (b := x))).mp hK3).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := u) (a := a) (b := x))).mp hK3).2⟩
      -- 7.5.2. transitivity, from 7.1, 7.5.1
      have s7_5_2 : u < b := by exact lt_of_lt_of_le s7_5_1.2 s7_1.2
      -- 7.5.3. def:open-interval, from 7.5.1, 7.5.2
      have s7_5_3 : u ∈ (Set.Ioo a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := u) (a := a) (b := b))).mpr ⟨⟨by trivial, s7_5_1.1.2⟩, s7_5_2⟩
      -- 7.5.4. instantiate x := u in line 3, from 7.5.3
      exact (s3 u s7_5_3)
    -- 7.6. lem:integral-within-a-domain, from 4, 7.1, 7.2, 7.3, 7.4, 7.5
    have s7_6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a x : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → ((c 0 = a ∧ c n = x) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ c k - c (k - 1) ∧ c k - c (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → c (k - 1) ≤ t k ∧ t k ≤ c k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (c k - c (k - 1)) : ℝ)) - (G x - G a)) < ε)))) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.IntegralWithinADomain.integral_within_a_domain (a := a) (b := x) s7_1.1.2 (D := (Set.Icc a b : Set ℝ)) s4 s7_2 (f := f) (Set.mapsTo_univ _ _) s7_3 (F := G) (Set.mapsTo_univ _ _) s7_4 s7_5)
    -- 7.7. membership, from K2, 1
    -- 7.8. membership, from 6, 7.7
    -- 7.9. calculation
    have r2539_1 : x ∈ (Set.Icc a b : Set ℝ) := by exact hK2
    have s7_9 : A x = G x - G a := by
      calc A x = LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a x : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → ((c 0 = a ∧ c n = x) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ c k - c (k - 1) ∧ c k - c (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → c (k - 1) ≤ t k ∧ t k ≤ c k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (c k - c (k - 1)) : ℝ)) - I) < ε))))) := by simp (disch := omega) only [hD4 _ r2539_1]
        _ = G x - G a := by exact (Parley.Stdlib.Integrals.IntegralValue.integral_value (a := a) (b := x) s7_1.1.2 (D := (Set.Icc a b : Set ℝ)) s4 s7_2 (f := f) (Set.mapsTo_univ _ _) (I := G x - G a) s7_6)
    -- 7.10. join 7.8, 7.6, 7.9
    exact ⟨⟨trivial, s7_6⟩, s7_9⟩
  -- 8. proof
  have s8 : ∀ x ∈ (Set.Icc a b : Set ℝ), True := by
    intro x hK4
    -- 8.1. instantiate x := x in line 7, from K4
    have s8_1 : (True ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a x : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → ((c 0 = a ∧ c n = x) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ c k - c (k - 1) ∧ c k - c (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → c (k - 1) ≤ t k ∧ t k ≤ c k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (c k - c (k - 1)) : ℝ)) - (G x - G a)) < ε)))))) ∧ A x = G x - G a := by exact (s7 x hK4)
    -- 8.2. substitute A(x) = G(x) − G(a) (line 8.1) into line 8.1
    exact trivial
  -- 9. mun:function-into, from 8
  have s9 : Set.MapsTo A (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := A) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 10. proof
  have s10 : ∀ x ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a x : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → ((c 0 = a ∧ c n = x) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ c k - c (k - 1) ∧ c k - c (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → c (k - 1) ≤ t k ∧ t k ≤ c k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (c k - c (k - 1)) : ℝ)) - A x) < ε)))) := by
    intro x hK5
    -- 10.1. instantiate x := x in line 7, from K5
    have s10_1 : (True ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a x : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → ((c 0 = a ∧ c n = x) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ c k - c (k - 1) ∧ c k - c (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → c (k - 1) ≤ t k ∧ t k ≤ c k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (c k - c (k - 1)) : ℝ)) - (G x - G a)) < ε)))))) ∧ A x = G x - G a := by exact (s7 x hK5)
    -- 10.2. substitute A(x) = G(x) − G(a) (line 10.1) into line 10.1
    exact Eq.subst (motive := (fun u : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a x : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → ((c 0 = a ∧ c n = x) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ c k - c (k - 1) ∧ c k - c (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → c (k - 1) ≤ t k ∧ t k ≤ c k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (c k - c (k - 1)) : ℝ)) - u) < ε)))))) s10_1.2.symm s10_1.1.2
  -- 11. D3 g := G, from 1
  have s11 : ∀ s ∈ (Set.Icc a b : Set ℝ), ∀ t ∈ (Set.Icc a b : Set ℝ), ∀ m : ℝ, ∀ M : ℝ, s ≤ t ∧ (∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w ∧ f w ≤ M) → (t - s) * m ≤ G t - G s ∧ G t - G s ≤ (t - s) * M := s1b
  -- 12. proof
  have s12 : ∀ s ∈ (Set.Icc a b : Set ℝ), ∀ t ∈ (Set.Icc a b : Set ℝ), ∀ m : ℝ, ∀ M : ℝ, s ≤ t ∧ (∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w ∧ f w ≤ M) → (t - s) * m ≤ A t - A s ∧ A t - A s ≤ (t - s) * M := by
    intro s hK6
    intro t hK7
    intro m
    intro M
    intro hK10
    -- 12.1. instantiate s := s, t := t, m := m, M := M in line 11, from K6, K7, K10
    have s12_1 : (t - s) * m ≤ G t - G s ∧ G t - G s ≤ (t - s) * M := by exact (s11 s hK6 t hK7 m M hK10)
    -- 12.2. instantiate x := s in line 7, from K6
    have s12_2 : (True ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a s : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a s : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a s : Set ℝ) → ((x 0 = a ∧ x n = s) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - (G s - G a)) < ε)))))) ∧ A s = G s - G a := by exact (s7 s hK6)
    -- 12.3. instantiate x := t in line 7, from K7
    have s12_3 : (True ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a t : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a t : Set ℝ) → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a t : Set ℝ) → ((x 0 = a ∧ x n = t) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ c k ∧ c k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (c k) * (x k - x (k - 1)) : ℝ)) - (G t - G a)) < ε)))))) ∧ A t = G t - G a := by exact (s7 t hK7)
    -- 12.4. calculation
    have s12_4 : A t - A s = G t - G s := by
      calc A t - A s = G t - G a - A s := congrArg (fun u : ℝ => u - A s) s12_3.2
        _ = G t - G a - (G s - G a) := congrArg (fun u : ℝ => G t - G a - u) s12_2.2
        _ = G t - G s := by ring1
    -- 12.5. substitute A(t) − A(s) = G(t) − G(s) (line 12.4) into line 12.1
    exact Eq.subst (motive := (fun u : ℝ => (t - s) * m ≤ u ∧ u ≤ (t - s) * M)) s12_4.symm s12_1
  -- 13. D3 g := A, from 12
  have s13 : ∀ s ∈ (Set.Icc a b : Set ℝ), ∀ t ∈ (Set.Icc a b : Set ℝ), ∀ m : ℝ, ∀ M : ℝ, s ≤ t ∧ (∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w ∧ f w ≤ M) → (t - s) * m ≤ A t - A s ∧ A t - A s ≤ (t - s) * M := s12
  -- 14. lem:rise-is-continuous G := A, from H3, H5, 9, 13
  have s14 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (A x - A c) < ε))) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.RiseIsContinuous.rise_is_continuous (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) hH5 (G := A) (Set.mapsTo_univ _ _) s13)
  -- 15. proof
  have s15 : ∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((A d - A x) / (d - x) - f x) < ε)) := by
    intro x hK11
    -- 15.1. lem:derivative-of-the-rise G := A, from H5, K11, 9, 13
    exact (Parley.Proofs.Wiedijk.FundamentalCalculus.DerivativeOfTheRise.derivative_of_the_rise (a := a) (b := b) (f := f) (Set.mapsTo_univ _ _) hH5 (G := A) (Set.mapsTo_univ _ _) s13 (x := x) hK11)
  -- 16. mun:subset-self
  have s16 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.Icc a b : Set ℝ)))
  -- 17. proof
  have s17 : ∀ F : ℝ → ℝ, Set.MapsTo F (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) → ((Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε)))) ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((F d - F x) / (d - x) - f x) < ε))) → LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε))))) = F b - F a := by
    intro F hK12
    intro hK13
    -- 17.1. lem:integral-from-antiderivative, from H3, H5, K13
    have s17_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - (F b - F a)) < ε)))) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.IntegralFromAntiderivative.integral_from_antiderivative (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) hH5 (F := F) (Set.mapsTo_univ _ _) hK13.1 hK13.2)
    -- 17.2. def:interval x := b, from H3
    have r2628_1 : b ≤ b := by linarith
    have s17_2 : b ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := b) (a := a) (b := b))).mpr ⟨⟨by trivial, hH3⟩, r2628_1⟩
    -- 17.3. membership, from K12, 5, 17.2
    -- 17.4. thm:integral-value, from H3, 4, 16, 17.1, 17.3
    exact (Parley.Stdlib.Integrals.IntegralValue.integral_value (a := a) (b := b) hH3 (D := (Set.Icc a b : Set ℝ)) s4 s16 (f := f) (Set.mapsTo_univ _ _) (I := F b - F a) s17_1)
  -- 18. join 10, 14, 15, 17
  have s18a : ∀ x ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a x : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a x : Set ℝ) → ((c 0 = a ∧ c n = x) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ c k - c (k - 1) ∧ c k - c (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → c (k - 1) ≤ t k ∧ t k ≤ c k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (c k - c (k - 1)) : ℝ)) - A x) < ε)))) := s10
  have s18b : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (A x - A c) < ε))) := s14
  have s18c : ∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((A d - A x) / (d - x) - f x) < ε)) := s15
  have s18d : ∀ F : ℝ → ℝ, Set.MapsTo F (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) → ((Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε)))) ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((F d - F x) / (d - x) - f x) < ε))) → LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε))))) = F b - F a := s17
  exact ⟨s18a, s18b, s18c, s18d⟩

end Parley.Proofs.Wiedijk.FundamentalCalculus.FundamentalCalculus
