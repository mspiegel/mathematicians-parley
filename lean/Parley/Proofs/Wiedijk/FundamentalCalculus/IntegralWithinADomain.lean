module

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
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.FundamentalCalculus.ContinuousWhenEqual
public import Parley.Proofs.Wiedijk.FundamentalCalculus.IntegralFromAntiderivative
public import Parley.Stdlib.Derivatives.DerivativeLocal
public import Parley.Stdlib.Derivatives.OpenIntervalOpen
public import Parley.Stdlib.Derivatives.OpenWithinClosed
public import Parley.Stdlib.Integrals.IntegralOfAnEqualFunction

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.IntegralWithinADomain

lemma integral_within_a_domain (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (D : Set ℝ) (hH4 : D ⊆ (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ D) (f : ℝ → ℝ) (hH6 : Set.MapsTo f D (Set.univ : Set ℝ)) (hH7 : (Set.Icc a b : Set ℝ) ⊆ D ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) (F : ℝ → ℝ) (hH8 : Set.MapsTo F D (Set.univ : Set ℝ)) (hH9 : (Set.Icc a b : Set ℝ) ⊆ D ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε)))) (hH10 : ∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ D) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - f x) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ D) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - (F b - F a)) < ε))))) := by
  set! g : ℝ → ℝ := fun x : ℝ => f x with hD4
  set! G : ℝ → ℝ := fun x : ℝ => F x with hD5
  -- 1. mun:interval-real
  have s1 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  -- 2. mun:subset-self
  have s2 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.Icc a b : Set ℝ)))
  -- 3. proof
  have s3 : ∀ x ∈ (Set.Icc a b : Set ℝ), True := by
    intro x hK1
    -- 3.1. mun:in-subset, from H5, K1
    have s3_1 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := x) hH5 hK1)
    -- 3.2. membership, from H6, 3.1
    -- 3.3. D4, from K1
    have s3_3 : g x = f x := by simp (disch := omega) only [hD4]
    -- 3.4. substitute g(x) = f(x) (line 3.3) into line 3.2
    exact trivial
  -- 4. proof
  have s4 : ∀ x ∈ (Set.Icc a b : Set ℝ), True := by
    intro x hK2
    -- 4.1. mun:in-subset, from H5, K2
    have s4_1 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := x) hH5 hK2)
    -- 4.2. membership, from H8, 4.1
    -- 4.3. D5, from K2
    have s4_3 : G x = F x := by simp (disch := omega) only [hD5]
    -- 4.4. substitute G(x) = F(x) (line 4.3) into line 4.2
    exact trivial
  -- 5. mun:function-into, from 3
  have s5 : Set.MapsTo g (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 6. mun:function-into, from 4
  have s6 : Set.MapsTo G (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := G) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 7. proof
  have s7 : ∀ u ∈ (Set.Icc a b : Set ℝ), f u = g u := by
    intro u hK3
    -- 7.1. D4, from K3
    simp (disch := omega) only [hD4]
  -- 8. proof
  have s8 : ∀ u ∈ (Set.Icc a b : Set ℝ), F u = G u := by
    intro u hK4
    -- 8.1. D5, from K4
    simp (disch := omega) only [hD5]
  -- 9. lem:continuous-when-equal, from H4, H5, H7, 1, 2, 5, 7
  have s9 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (g x - g c) < ε))) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.ContinuousWhenEqual.continuous_when_equal (D := D) hH4 (E := (Set.Icc a b : Set ℝ)) s1 (S := (Set.Icc a b : Set ℝ)) s1 hH5 s2 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) s7 hH7)
  -- 10. lem:continuous-when-equal f := F, g := G, from H4, H5, H9, 1, 2, 6, 8
  have s10 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (G x - G c) < ε))) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.ContinuousWhenEqual.continuous_when_equal (D := D) hH4 (E := (Set.Icc a b : Set ℝ)) s1 (S := (Set.Icc a b : Set ℝ)) s1 hH5 s2 (f := F) (Set.mapsTo_univ _ _) (g := G) (Set.mapsTo_univ _ _) s8 hH9)
  -- 11. mun:open-within-closed
  have s11 : (Set.Ioo a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := a) (b := b))
  -- 12. mun:open-interval-open
  have s12 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) := by exact (Parley.Stdlib.Derivatives.OpenIntervalOpen.open_interval_open (a := a) (b := b))
  -- 13. def:open, from 12
  have s13 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ y ∈ (Set.Ioo a b : Set ℝ), ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (y - δ) (y + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) := ⟨s12.1, s12.2⟩
  -- 14. proof
  have s14 : ∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((G d - G x) / (d - x) - g x) < ε)) := by
    intro x hK5
    -- 14.1. mun:in-subset, from K5, 11
    have s14_1 : x ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := x) s11 hK5)
    -- 14.2. instantiate y := x in line 13, from K5
    have s14_2 : ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) := by exact (s13.2 x hK5)
    -- 14.3. obtain r from line 14.2
    obtain ⟨r, ⟨s14_3a, s14_3b⟩⟩ := s14_2
    -- 14.4. mun:subset-transitive, from 11, 14.3
    have s14_4 : (Set.Ioo (x - r) (x + r) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo (x - r) (x + r) : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (Z := (Set.Icc a b : Set ℝ)) s14_3b s11)
    -- 14.5. proof
    have s14_5 : ∀ y ∈ (Set.Ioo (x - r) (x + r) : Set ℝ), y ∈ D ∩ (Set.Icc a b : Set ℝ) := by
      intro y hK6
      -- 14.5.1. mun:in-subset, from K6, 14.4
      have s14_5_1 : y ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (x - r) (x + r) : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := y) s14_4 hK6)
      -- 14.5.2. mun:in-subset, from H5, 14.5.1
      have s14_5_2 : y ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := y) hH5 s14_5_1)
      -- 14.5.3. def:intersection, from 14.5.1, 14.5.2
      exact ((Parley.Items.Stdlib.Sets.def_intersection (Y := D) (Z := (Set.Icc a b : Set ℝ)) (u := y))).mpr ⟨s14_5_2, s14_5_1⟩
    -- 14.6. def:subset, from 14.5
    have s14_6 : (Set.Ioo (x - r) (x + r) : Set ℝ) ⊆ D ∩ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Ioo (x - r) (x + r) : Set ℝ)) (Y := D ∩ (Set.Icc a b : Set ℝ)))).mpr s14_5
    -- 14.7. proof
    have s14_7 : ∀ y ∈ (Set.Ioo (x - r) (x + r) : Set ℝ), F y = G y := by
      intro y hK7
      -- 14.7.1. mun:in-subset, from K7, 14.4
      have s14_7_1 : y ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (x - r) (x + r) : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := y) s14_4 hK7)
      -- 14.7.2. instantiate u := y in line 8, from 14.7.1
      exact (s8 y s14_7_1)
    -- 14.8. mun:in-subset, from H5, 14.1
    have s14_8 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := x) hH5 s14_1)
    -- 14.9. membership, from H6, 14.8
    -- 14.10. instantiate x := x in H10, from K5
    have s14_10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ D) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - f x) < ε)) := by exact (hH10 x hK5)
    -- 14.11. thm:derivative-local E := [a, b], f := F, g := G, c := x, L := f(x), from H4, 1, 6, 14.3, 14.6, 14.7, 14.9, 14.10
    have s14_11 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((G d - G x) / (d - x) - f x) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeLocal.derivative_local (D := D) hH4 (E := (Set.Icc a b : Set ℝ)) s1 (f := F) (Set.mapsTo_univ _ _) (g := G) (Set.mapsTo_univ _ _) (c := x) (L := f x) (r := r) s14_3a s14_6 s14_7 s14_10)
    -- 14.12. instantiate u := x in line 7, from 14.1
    have s14_12 : f x = g x := by exact (s7 x s14_1)
    -- 14.13. substitute f(x) = g(x) (line 14.12) into line 14.11
    have r2425_1 : x ∈ (Set.Icc a b : Set ℝ) := by exact s14_1
    exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((G d - G x) / (d - x) - t) < ε)))) s14_12 s14_11
  -- 15. def:interval x := a, from H3
  have r2429_1 : a ≤ a := by linarith
  have s15 : a ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := a) (a := a) (b := b))).mpr ⟨⟨by trivial, r2429_1⟩, hH3⟩
  -- 16. def:interval x := b, from H3
  have r2433_1 : b ≤ b := by linarith
  have s16 : b ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := b) (a := a) (b := b))).mpr ⟨⟨by trivial, hH3⟩, r2433_1⟩
  -- 17. lem:integral-from-antiderivative f := g, F := G, from H3, 5, 6, 9, 10, 14
  have r2437_1 : a ∈ (Set.Icc a b : Set ℝ) := by exact s15
  have r2437_2 : b ∈ (Set.Icc a b : Set ℝ) := by exact s16
  have s17 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (g (t k) * (x k - x (k - 1)) : ℝ)) - (G b - G a)) < ε)))) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.IntegralFromAntiderivative.integral_from_antiderivative (a := a) (b := b) hH3 (f := g) (Set.mapsTo_univ _ _) s9 (F := G) (Set.mapsTo_univ _ _) s10 s14)
  -- 18. calculation
  have r2442_1 : a ∈ (Set.Icc a b : Set ℝ) := by exact s15
  have r2442_2 : b ∈ (Set.Icc a b : Set ℝ) := by exact s16
  have s18 : G b - G a = F b - F a := by
    calc G b - G a = F b - G a := by simp (disch := omega) only [hD5]
      _ = F b - F a := by simp (disch := omega) only [hD5]
  -- 19. substitute G(b) − G(a) = F(b) − F(a) (line 18) into line 17
  have s19 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (g (t k) * (x k - x (k - 1)) : ℝ)) - (F b - F a)) < ε)))) := Eq.subst (motive := (fun u : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (g (t k) * (x k - x (k - 1)) : ℝ)) - u) < ε)))))) s18 s17
  -- 20. membership, from H8
  have r2452_1 : a ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := a) hH5 s15)
  have r2452_2 : b ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := b) hH5 s16)
  -- 21. thm:integral-of-an-equal-function E := [a, b], from H4, H5, 1, 2, 5, 7, 19, 20
  exact (Parley.Stdlib.Integrals.IntegralOfAnEqualFunction.integral_of_an_equal_function (a := a) (b := b) (D := D) hH4 (E := (Set.Icc a b : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) hH5 s2 s7 (I := F b - F a) s19)

end Parley.Proofs.Wiedijk.FundamentalCalculus.IntegralWithinADomain
