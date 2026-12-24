module

public import Functions
public import Polynomials
public import PowerTactics
public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Polynomials
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Liouville.ContinuousBoundedBothWays
public import Parley.Proofs.Wiedijk.Liouville.NearARoot
public import Parley.Proofs.Wiedijk.Liouville.ValueAtAFraction
public import Parley.Stdlib.Continuity.ContinuousOnPart
public import Parley.Stdlib.Derivatives.ContinuousRestricted
public import Parley.Stdlib.Derivatives.DerivativeRealOn
public import Parley.Stdlib.Polynomials.PolynomialOnTheReals

/-! Written from proofs/wiedijk/liouville.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Liouville.Liouville

theorem liouville (F : ℂ → ℂ) (hH2 : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧ (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ))))) (N : ℤ) (hH3 : 0 < N) (hH4 : (LeanBridges.Polynomials.degree F : ℤ) = N) (α : ℝ) (hH6 : F (α : ℂ) = 0) :
    (∃ c : ℝ, c > 0 ∧ (∀ p : ℤ, ∀ q : ℤ, 0 < q → α = (p : ℝ) / (q : ℝ) ∨ c / (q : ℝ) ^ N.toNat < abs (α - (p : ℝ) / (q : ℝ)))) := by
  set f : ℝ → ℂ := fun x : ℝ => F (x : ℂ) with hD1
  -- 1. D1
  have s1 : ∀ x : ℝ, f x = F (x : ℂ) := by simp (disch := omega) only [hD1, implies_true]
  -- 2. mun:integer-polynomial-real, from D1, H2
  have s2 : ∀ x : ℝ, ∃ m : ℝ, (m : ℂ) = f x := by intro x; (exact (Parley.Items.Stdlib.Polynomials.mun_integer_polynomial_real (F := F) hH2 (x := x)))
  obtain ⟨f, s2_eq⟩ : ∃ f' : ℝ → ℝ, ∀ x : ℝ, (f' x : ℂ) = f x := ⟨fun x => (s2 x).choose, fun x => (s2 x).choose_spec⟩
  have hD1_f : ∀ x : ℝ, (f x : ℂ) = F (x : ℂ) := fun x => (s2_eq x).trans (by simp only [hD1])
  -- 3. mun:function-into, from 2
  -- 4. thm:polynomial-on-the-reals, from H2, 1, 3
  have s4a : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (f x - f c) < ε))) := by exact (Parley.Stdlib.Polynomials.PolynomialOnTheReals.polynomial_on_the_reals (F := F) hH2 (f := f) (show ∀ x : ℝ, (f x : ℂ) = F (x : ℂ) by have h := s1; simp only [← s2_eq] at h; exact_mod_cast h)).1
  have s4b : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := by exact (Parley.Stdlib.Polynomials.PolynomialOnTheReals.polynomial_on_the_reals (F := F) hH2 (f := f) (show ∀ x : ℝ, (f x : ℂ) = F (x : ℂ) by have h := s1; simp only [← s2_eq] at h; exact_mod_cast h)).2.1
  have s4c : LeanBridges.Functions.HasType (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} (Set.univ : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Polynomials.PolynomialOnTheReals.polynomial_on_the_reals (F := F) hH2 (f := f) (show ∀ x : ℝ, (f x : ℂ) = F (x : ℂ) by have h := s1; simp only [← s2_eq] at h; exact_mod_cast h)).2.2.1
  have s4d : (Set.univ : Set ℝ) ⊆ {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) < ε))) := by exact (Parley.Stdlib.Polynomials.PolynomialOnTheReals.polynomial_on_the_reals (F := F) hH2 (f := f) (show ∀ x : ℝ, (f x : ℂ) = F (x : ℂ) by have h := s1; simp only [← s2_eq] at h; exact_mod_cast h)).2.2.2
  -- 5. D1, from H5
  have s5 : (f α : ℂ) = F (α : ℂ) := by simp (disch := omega) only [hD1_f]
  -- 6. calculation
  have s6 : f α = 0 := by
    have h := by
      calc (f α : ℂ) = F (α : ℂ) := s5
        _ = 0 := hH6
    exact_mod_cast h
  -- 7. obtain δ: thm:roots-isolated, from H2, H4, H6
  obtain ⟨δ, ⟨s7a, s7b⟩⟩ := (Parley.Items.Stdlib.Polynomials.thm_roots_isolated (F := F) hH2 (N := (LeanBridges.Polynomials.degree F : ℤ)) (lt_of_lt_of_eq (hH3) (hH4).symm) rfl (α := α) hH6)
  -- 8. mun:interval-real
  have s8 : (Set.Icc (α - 1) (α + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := α - 1) (b := α + 1))
  -- 9. mun:subset-self
  have s9 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 10. thm:continuous-on-part D := ℝ, E := [α − 1, α + 1], f := f′, from 4, 8, 9
  have s10 : (Set.Icc (α - 1) (α + 1) : Set ℝ) ⊆ {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} ∧ (∀ c ∈ (Set.Icc (α - 1) (α + 1) : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (α - 1) (α + 1) : Set ℝ), abs (x - c) < δ → abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) < ε))) := by simpa only [s4c.1] using (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.univ : Set ℝ)) s9 (E := (Set.Icc (α - 1) (α + 1) : Set ℝ)) s8 (f := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))))) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using (by simpa only [s4c.1] using s4d : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) < ε))))))
  -- 11. mun:derivative-real-on D := ℝ, U := ℝ, x := t, from 3, 4, 9
  have s11 : ∀ t ∈ (Set.Icc (α - 1) (α + 1) : Set ℝ), True := by intro t h_t; (exact_mod_cast (Parley.Stdlib.Derivatives.DerivativeRealOn.derivative_real_on (D := (Set.univ : Set ℝ)) s9 (f := f) (Set.mapsTo_univ _ _) (U := (Set.univ : Set ℝ)) s9 (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s4b) (x := t) (Set.mem_univ _)))
  set u : ℝ → ℝ := fun t : ℝ => (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t with hD2
  -- 12. D2
  have s12 : ∀ t ∈ (Set.Icc (α - 1) (α + 1) : Set ℝ), u t = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t := by simp (disch := omega) only [hD2, implies_true]
  -- 13. proof
  have s13 : ∀ t ∈ (Set.Icc (α - 1) (α + 1) : Set ℝ), True := by
    intro t hK1
    -- 13.1. instantiate t := t in line 11, from K1
    -- 13.2. membership, from D2, K1, 13.1
    exact trivial
  -- 14. mun:function-into, from 13
  have s14 : Set.MapsTo u (Set.Icc (α - 1) (α + 1) : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := u) (X := (Set.Icc (α - 1) (α + 1) : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 15. mun:continuous-restricted D := ℝ, E := [α − 1, α + 1], f := f′, from 4, 8, 9, 10, 12, 14
  have s15 : (Set.Icc (α - 1) (α + 1) : Set ℝ) ⊆ (Set.Icc (α - 1) (α + 1) : Set ℝ) ∧ (∀ c ∈ (Set.Icc (α - 1) (α + 1) : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (α - 1) (α + 1) : Set ℝ), abs (x - c) < δ → abs (u x - u c) < ε))) := by exact (Parley.Stdlib.Derivatives.ContinuousRestricted.continuous_restricted (D := (Set.univ : Set ℝ)) s9 (E := (Set.Icc (α - 1) (α + 1) : Set ℝ)) s8 (f := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))))) (Set.mapsTo_univ _ _) (g := u) (Set.mapsTo_univ _ _) s12 (by simpa only [s4c.1] using s10))
  -- 16. obtain M: lem:continuous-bounded-both-ways a := α − 1, b := α + 1, f := u, from 14, 15
  have r592_1 : α - 1 ≤ α + 1 := by linarith
  obtain ⟨M, s16⟩ := (Parley.Proofs.Wiedijk.Liouville.ContinuousBoundedBothWays.continuous_bounded_both_ways (a := α - 1) (b := α + 1) r592_1 (f := u) (Set.mapsTo_univ _ _) s15)
  set K : ℝ := max M 1 with hD3
  -- 17. mun:le-max x := M, y := 1, from D3
  have s17 : 1 ≤ K := by exact (Parley.Items.Stdlib.Numbers.mun_le_max_2 (x := M) (y := (1 : ℝ)))
  -- 18. inequalities, from 17
  have s18 : K > 0 := by linarith only [s17]
  -- 19. proof
  have s19 : ∀ t ∈ (Set.Icc (α - 1) (α + 1) : Set ℝ), abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t) ≤ K := by
    intro t hK2
    -- 19.1. instantiate x := t in line 16, from K2
    have s19_1 : abs (u t) ≤ M := by exact (s16 t hK2)
    -- 19.2. D2, from K2
    have s19_2 : u t = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t := by simp (disch := omega) only [hD2]
    -- 19.3. substitute u(t) = f′(t) (line 19.2) into line 19.1
    have s19_3 : abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t) ≤ M := Eq.subst (motive := (fun w : ℝ => abs w ≤ M)) s19_2 s19_1
    -- 19.4. mun:le-max x := M, y := 1, from D3
    have s19_4 : M ≤ K := by exact (Parley.Items.Stdlib.Numbers.mun_le_max_1 (x := M) (y := (1 : ℝ)))
    -- 19.5. transitivity, from 19.3, 19.4
    exact le_trans s19_3 s19_4
  -- 20. mun:min-real x := 1, y := δ
  -- 21. inequalities
  have s21 : 2 * K > 0 := by linarith only [s18]
  -- 22. membership
  have r634_1 : 2 * K ≠ 0 := ne_of_gt (by linarith only [s21])
  have r638_1 : 2 * K ≠ 0 := ne_of_gt (by linarith only [s21])
  set c : ℝ := min (min 1 δ) (1 / (2 * K)) with hD4
  -- 23. mun:reciprocal-positive x := 2K, from 21
  have s23 : 0 < 1 / (2 * K) := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := 2 * K) s21)
  -- 24. mun:lt-min z := 0, x := 1, y := δ, from 7
  have s24 : 0 < min 1 δ := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := (1 : ℝ)) (y := δ))).mpr ⟨by norm_num, s7a⟩
  -- 25. mun:lt-min z := 0, x := min(1, δ), y := 1/(2K), from D4, 20, 22, 23, 24
  have s25 : 0 < c := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := min 1 δ) (y := 1 / (2 * K)))).mpr ⟨s24, s23⟩
  -- 26. mun:min-le x := min(1, δ), y := 1/(2K), from D4, 20
  have r652_1 : K > 0 := by exact s18
  have s26a : c ≤ min 1 δ := by exact (Parley.Items.Stdlib.Numbers.mun_min_le_1 (x := min 1 δ) (y := 1 / (2 * K)))
  have s26b : c ≤ 1 / (2 * K) := by exact (Parley.Items.Stdlib.Numbers.mun_min_le_2 (x := min 1 δ) (y := 1 / (2 * K)))
  -- 27. mun:min-le x := 1, y := δ
  have s27a : min 1 δ ≤ 1 := by exact (Parley.Items.Stdlib.Numbers.mun_min_le_1 (x := (1 : ℝ)) (y := δ))
  have s27b : min 1 δ ≤ δ := by exact (Parley.Items.Stdlib.Numbers.mun_min_le_2 (x := (1 : ℝ)) (y := δ))
  -- 28. proof
  have s28 : ∀ p : ℤ, ∀ q : ℤ, 0 < q → α = (p : ℝ) / (q : ℝ) ∨ c / (q : ℝ) ^ N.toNat < abs (α - (p : ℝ) / (q : ℝ)) := by
    intro p
    intro q hK4
    -- 28.1. axi:excluded-middle
    have s28_1 : abs (α - (p : ℝ) / (q : ℝ)) ≤ min 1 δ ∨ ¬ abs (α - (p : ℝ) / (q : ℝ)) ≤ min 1 δ := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := abs (α - (p : ℝ) / (q : ℝ)) ≤ min 1 δ))
    -- 28.2. mun:power-positive a := q, m := N
    have r667_1 : q > 0 := by linarith only [hK4]
    have s28_2 : q ^ N.toNat > 0 := by (have h := (Parley.Items.Stdlib.Numbers.mun_power_positive (a := (q : ℚ)) (m := N) (by exact_mod_cast r667_1)); simp only [parley_zpow_toNat (n := N) (h := le_of_lt hH3)] at h ⊢; exact_mod_cast h)
    -- 28.3. cases, from 28.1
    rcases s28_1 with hC1 | hC4
    · skip
      -- 28.3.1. transitivity, from C1, 27
      have s28_3_1 : abs (α - (p : ℝ) / (q : ℝ)) ≤ 1 := by exact le_trans hC1 s27a
      -- 28.3.2. transitivity, from C1, 27
      have s28_3_2 : abs (α - (p : ℝ) / (q : ℝ)) ≤ δ := by exact le_trans hC1 s27b
      -- 28.3.3. axi:excluded-middle
      have s28_3_3 : F ((p : ℂ) / (q : ℂ)) = 0 ∨ F ((p : ℂ) / (q : ℂ)) ≠ 0 := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := F ((p : ℂ) / (q : ℂ)) = 0))
      -- 28.3.4. cases, from 28.3.3
      rcases s28_3_3 with hC2 | hC3
      · skip
        -- 28.3.4.1. instantiate r := p/q in line 7, from C2, 28.3.2
        have s28_3_4_1 : (p : ℝ) / (q : ℝ) = α := by exact (s7b ((p : ℝ) / (q : ℝ)) ⟨s28_3_2, by (have h := hC2; push_cast at h ⊢; exact h)⟩)
        -- 28.3.4.2. mun:or-left, from 28.3.4.1
        exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := α = (p : ℝ) / (q : ℝ)) (Q := c / (q : ℝ) ^ N.toNat < abs (α - (p : ℝ) / (q : ℝ))) s28_3_4_1.symm)
      · skip
        -- 28.3.4.3. lem:value-at-a-fraction, from C3, H2, H4
        have s28_3_4_3 : ‖F ((p : ℂ) / (q : ℂ))‖ ≥ 1 / (q : ℝ) ^ N.toNat := by exact (Parley.Proofs.Wiedijk.Liouville.ValueAtAFraction.value_at_a_fraction (F := F) hH2 (N := N) hH3 hH4 (p := p) (q := q) hK4 hC3)
        -- 28.3.4.4. D1
        have s28_3_4_4 : (f ((p : ℝ) / (q : ℝ)) : ℂ) = F ((p : ℂ) / (q : ℂ)) := by simp (disch := omega) only [hD1_f]; push_cast; norm_num
        -- 28.3.4.5. lem:near-a-root x := p/q, from 3, 4, 6, 18, 19, 28.3.1
        have s28_3_4_5 : abs (f ((p : ℝ) / (q : ℝ))) ≤ K * abs (α - (p : ℝ) / (q : ℝ)) := by exact (Parley.Proofs.Wiedijk.Liouville.NearARoot.near_a_root (f := f) s4a s4b (α := α) s6 (K := K) s18 s19 (x := (p : ℝ) / (q : ℝ)) s28_3_1)
        -- 28.3.4.6. substitute f(p/q) = F(p/q) (line 28.3.4.4) into line 28.3.4.5
        have s28_3_4_6 : ‖F ((p : ℂ) / (q : ℂ))‖ ≤ K * abs (α - (p : ℝ) / (q : ℝ)) := by
          have e_line : ‖(f ((p : ℝ) / (q : ℝ)) : ℂ)‖ ≤ K * abs (α - (p : ℝ) / (q : ℝ)) := by exact_mod_cast s28_3_4_5
          exact Eq.subst (motive := (fun t : ℂ => ‖t‖ ≤ K * abs (α - (p : ℝ) / (q : ℝ)))) s28_3_4_4 e_line
        -- 28.3.4.7. transitivity, from 28.3.4.3, 28.3.4.6
        have r715_1 : ∃ m : ℝ, (m : ℂ) = F ((p : ℂ) / (q : ℂ)) := by
          have hI : ∃ m : ℝ, (m : ℂ) = F ((p : ℂ) / (q : ℂ)) := by (have h := ((Parley.Items.Stdlib.Polynomials.mun_integer_polynomial_real (F := F) hH2 (x := (p : ℝ) / (q : ℝ)))); push_cast at h ⊢; exact h)
          exact hI
        have s28_3_4_7 : 1 / (q : ℝ) ^ N.toNat ≤ K * abs (α - (p : ℝ) / (q : ℝ)) := by exact le_trans s28_3_4_3 s28_3_4_6
        -- 28.3.4.8. mun:divide-le x := 1/qᴺ, y := K·|α − p/q|, c := K, from 18, 28.3.4.7
        have s28_3_4_8 : 1 / (q : ℝ) ^ N.toNat / K ≤ K * abs (α - (p : ℝ) / (q : ℝ)) / K := by exact (Parley.Items.Stdlib.Numbers.mun_divide_le (x := 1 / (q : ℝ) ^ N.toNat) (y := K * abs (α - (p : ℝ) / (q : ℝ))) (c := K) s28_3_4_7 s18)
        -- 28.3.4.9. algebra
        have r722_1 : K ≠ 0 := ne_of_gt (by linarith only [s18])
        have s28_3_4_9 : K * abs (α - (p : ℝ) / (q : ℝ)) / K = abs (α - (p : ℝ) / (q : ℝ)) := by have hz1 : K ≠ 0 := r722_1; have hz2 : (q : ℝ) ≠ 0 := (by positivity); field
        -- 28.3.4.10. mun:divide-le x := c, y := 1/(2K), c := qᴺ, from 26, 28.2
        have r726_1 : K > 0 := by exact s18
        have s28_3_4_10 : c / (q : ℝ) ^ N.toNat ≤ 1 / (2 * K) / (q : ℝ) ^ N.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_divide_le (x := c) (y := 1 / (2 * K)) (c := (q : ℝ) ^ N.toNat) s26b (by exact_mod_cast s28_2))
        -- 28.3.4.11. algebra
        have r730_1 : K ≠ 0 := ne_of_gt (by linarith only [s18])
        have s28_3_4_11 : 1 / (2 * K) / (q : ℝ) ^ N.toNat = 1 / (q : ℝ) ^ N.toNat / K / 2 := by have hz1 : K ≠ 0 := r730_1; have hz2 : (q : ℝ) ^ N.toNat ≠ 0 := (by positivity); field
        -- 28.3.4.12. mun:reciprocal-positive x := qᴺ, from 28.2
        have s28_3_4_12 : 1 / (q : ℚ) ^ N.toNat > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := (q : ℚ) ^ N.toNat) (by exact_mod_cast s28_2))
        -- 28.3.4.13. mun:quotient-positive x := 1/qᴺ, y := K, from 18, 28.3.4.12
        have s28_3_4_13 : 1 / (q : ℝ) ^ N.toNat / K > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := 1 / (q : ℝ) ^ N.toNat) (y := K) (show 1 / (q : ℝ) ^ N.toNat > 0 by have h := (Rat.cast_lt (K := ℝ)).mpr s28_3_4_12; simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_zero, Rat.cast_one, Rat.cast_intCast] at h; exact h) s18)
        -- 28.3.4.14. inequalities
        have r740_1 : K ≠ 0 := ne_of_gt (by linarith only [s18])
        have s28_3_4_14 : 1 / (q : ℝ) ^ N.toNat / K / 2 < 1 / (q : ℝ) ^ N.toNat / K := by linarith only [s28_3_4_13]
        -- 28.3.4.15. transitivity, from 28.3.4.10, 28.3.4.11, 28.3.4.14, 28.3.4.8, 28.3.4.9
        have r748_1 : K ≠ 0 := ne_of_gt (by linarith only [s18])
        have s28_3_4_15 : c / (q : ℝ) ^ N.toNat < abs (α - (p : ℝ) / (q : ℝ)) := by exact LT.lt.trans_eq (lt_of_lt_of_le (lt_of_le_of_lt (LE.le.trans_eq s28_3_4_10 s28_3_4_11) s28_3_4_14) s28_3_4_8) s28_3_4_9
        -- 28.3.4.16. mun:or-right, from 28.3.4.15
        exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := α = (p : ℝ) / (q : ℝ)) (Q := c / (q : ℝ) ^ N.toNat < abs (α - (p : ℝ) / (q : ℝ))) s28_3_4_15)
    · skip
      -- 28.3.5. inequalities, from C4
      have s28_3_5 : min 1 δ < abs (α - (p : ℝ) / (q : ℝ)) := by linarith only [hC4]
      -- 28.3.6. mun:power-at-least-one a := q, n := N
      have r762_1 : 1 ≤ q := by linarith only [hK4]
      have s28_3_6 : 1 ≤ q ^ N.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_at_least_one (a := q) (n := N) (le_of_lt hH3) r762_1)
      -- 28.3.7. mun:quotients-compared x := c, y := qᴺ, z := c, w := 1, from 28.3.6
      have r766_1 : 0 ≤ c := by linarith only [s25]
      have r766_2 : c ≤ c := by linarith
      have s28_3_7 : c / (q : ℝ) ^ N.toNat ≤ c / 1 := by exact (Parley.Items.Stdlib.Numbers.mun_quotients_compared (x := c) (y := (q : ℝ) ^ N.toNat) (z := c) (w := (1 : ℝ)) r766_1 r766_2 (by norm_num) (by exact_mod_cast s28_3_6))
      -- 28.3.8. algebra
      have s28_3_8 : c / 1 = c := by
        refine (show c / 1 = c ↔ c = c by simp only [div_one]).mpr ?_
        ring1
      -- 28.3.9. transitivity, from 28.3.7, 28.3.8, 26, 28.3.5
      have s28_3_9 : c / (q : ℝ) ^ N.toNat < abs (α - (p : ℝ) / (q : ℝ)) := by exact lt_of_le_of_lt (le_trans (LE.le.trans_eq s28_3_7 s28_3_8) s26a) s28_3_5
      -- 28.3.10. mun:or-right, from 28.3.9
      exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := α = (p : ℝ) / (q : ℝ)) (Q := c / (q : ℝ) ^ N.toNat < abs (α - (p : ℝ) / (q : ℝ))) s28_3_9)
  -- 29. exhibit, from 25, 28
  exact ⟨c, ⟨s25, s28⟩⟩

end Parley.Proofs.Wiedijk.Liouville.Liouville
