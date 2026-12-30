module

public import Reasoning
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.CircleArea.AngleLessProduct
public import Parley.Proofs.Wiedijk.CircleArea.ChordContinuous
public import Parley.Proofs.Wiedijk.CircleArea.ChordInside
public import Parley.Proofs.Wiedijk.CircleArea.ChordMoving
public import Parley.Proofs.Wiedijk.CircleArea.ChordWithin
public import Parley.Proofs.Wiedijk.CircleArea.DerivativeEverywhere
public import Parley.Proofs.Wiedijk.CircleArea.RootAtAnAngle
public import Parley.Proofs.Wiedijk.CircleArea.RootDefined
public import Parley.Proofs.Wiedijk.FundamentalCalculus.AntiderivativeExists
public import Parley.Proofs.Wiedijk.FundamentalCalculus.FundamentalCalculus
public import Parley.Stdlib.Continuity.ContinuousComposite
public import Parley.Stdlib.Continuity.ContinuousOnPart
public import Parley.Stdlib.Derivatives.ChainRule
public import Parley.Stdlib.Derivatives.ContinuousCombination
public import Parley.Stdlib.Derivatives.DerivativeCombination
public import Parley.Stdlib.Derivatives.ZeroDerivativeEnds

/-! Written from proofs/wiedijk/circle-area.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.CircleArea.CircleArea

theorem circle_area (r : ℝ) (hH2 : r > 0) :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → ((x 0 = -r ∧ x n = r) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ c k ∧ c k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (2 * Real.sqrt (r ^ 2 - c k ^ 2) * (x k - x (k - 1)) : ℝ)) - I) < ε))))) = Real.pi * r ^ 2 := by
  have r528_1 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), r ^ 2 - t ^ 2 ≥ 0 := by intro t h_t; (exact (Parley.Proofs.Wiedijk.CircleArea.RootDefined.root_defined (r := r) (t := t) h_t))
  set! f : ℝ → ℝ := fun t : ℝ => 2 * Real.sqrt (r ^ 2 - t ^ 2) with hD1
  set! g : ℝ → ℝ := fun θ : ℝ => -(r * Real.cos θ) with hD2
  set! w : ℝ → ℝ := fun θ : ℝ => θ - Real.sin θ * Real.cos θ with hD3
  -- 1. inequalities
  have s1 : -r ≤ r := by linarith only [hH2]
  -- 2. D1
  have r546_1 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), r ^ 2 - t ^ 2 ≥ 0 := by intro t h_t; (exact (Parley.Proofs.Wiedijk.CircleArea.RootDefined.root_defined (r := r) (t := t) h_t))
  have s2 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), f t = 2 * Real.sqrt (r ^ 2 - t ^ 2) := by simp (disch := omega) only [hD1, implies_true]
  -- 3. proof
  have s3 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), r ^ 2 - t ^ 2 ≥ 0 := by
    intro t hK1
    -- 3.1. lem:root-defined, from K1
    exact (Parley.Proofs.Wiedijk.CircleArea.RootDefined.root_defined (r := r) (t := t) hK1)
  -- 4. proof
  have s4 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), True := by
    intro t hK2
    -- 4.1. instantiate t := t in line 3, from K2
    have s4_1 : r ^ 2 - t ^ 2 ≥ 0 := by exact (s3 t hK2)
    -- 4.2. def:sqrt x := r² − t², from 4.1
    -- 4.3. membership, from D1, K2, 4.2
    exact trivial
  -- 5. mun:function-into, from 4
  have s5 : Set.MapsTo f (Set.Icc (-r) r : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := f) (X := (Set.Icc (-r) r : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 6. lem:chord-continuous, from 2, 5
  have s6 : (Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ) ∧ (∀ c ∈ (Set.Icc (-r) r : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (-r) r : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε))) := by exact (Parley.Proofs.Wiedijk.CircleArea.ChordContinuous.chord_continuous (r := r) (f := f) (Set.mapsTo_univ _ _) s2)
  -- 7. obtain G: lem:antiderivative-exists a := −r, b := r, from 1, 5, 6
  obtain ⟨G, s7a, ⟨s7b, s7c⟩⟩ := (Parley.Proofs.Wiedijk.FundamentalCalculus.AntiderivativeExists.antiderivative_exists (a := -r) (b := r) s1 (f := f) (Set.mapsTo_univ _ _) s6)
  -- 8. thm:fundamental-calculus a := −r, b := r, from 1, 5, 6
  have s8 : ∀ F : ℝ → ℝ, Set.MapsTo F (Set.Icc (-r) r : Set ℝ) (Set.univ : Set ℝ) → ((Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ) ∧ (∀ c ∈ (Set.Icc (-r) r : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (-r) r : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε)))) ∧ (∀ t ∈ (Set.Ioo (-r) r : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((F x - F t) / (x - t) - f t) < ε))) → LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → ((x 0 = -r ∧ x n = r) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε))))) = F r - F (-r) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.FundamentalCalculus.fundamental_calculus (a := -r) (b := r) s1 (f := f) (Set.mapsTo_univ _ _) s6 (A := (fun x : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (-r) x : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (-r) x : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (-r) x : Set ℝ) → ((c 0 = -r ∧ c n = x) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ c k - c (k - 1) ∧ c k - c (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → c (k - 1) ≤ t k ∧ t k ≤ c k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (c k - c (k - 1)) : ℝ)) - I) < ε))))))) (fun _ _ => rfl)).2.2.2
  -- 9. instantiate F := G in line 8, from 7
  have s9 : LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → ((x 0 = -r ∧ x n = r) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε))))) = G r - G (-r) := by exact (s8 G (Set.mapsTo_univ _ _) ⟨s7b, s7c⟩)
  -- 10. def:interval a := −r, b := r, x := r, from 1
  have r586_1 : r ≤ r := by linarith
  have s10 : r ∈ (Set.Icc (-r) r : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := r) (a := -r) (b := r))).mpr ⟨⟨by trivial, s1⟩, r586_1⟩
  -- 11. membership, from 7, 10
  -- 12. mun:interval-real a := −r, b := r
  have s12 : (Set.Icc (-r) r : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := -r) (b := r))
  -- 13. mun:subset-self
  have s13 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 14. D2
  have s14 : ∀ θ : ℝ, g θ = -(r * Real.cos θ) := by simp (disch := omega) only [hD2, implies_true]
  -- 15. proof
  have s15 : ∀ θ : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (θ - δ) (θ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - θ) ∧ abs (x - θ) < δ → abs ((g x - g θ) / (x - θ) - r * Real.sin θ) < ε)) := by
    intro θ
    -- 15.1. lem:chord-moving, from 14
    exact (Parley.Proofs.Wiedijk.CircleArea.ChordMoving.chord_moving (r := r) (g := g) s14 (c := θ))
  -- 16. proof
  have s16 : ∀ θ : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (θ - δ) (θ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - θ) ∧ abs (x - θ) < δ → abs ((g x - g θ) / (x - θ) - L) < ε)) := by
    intro θ
    -- 16.1. instantiate θ := θ in line 15
    have s16_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (θ - δ) (θ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - θ) ∧ abs (x - θ) < δ → abs ((g x - g θ) / (x - θ) - r * Real.sin θ) < ε)) := by exact (s15 θ)
    -- 16.2. def:differentiable-at f := g, c := θ, from 16.1
    exact ⟨r * Real.sin θ, s16_1⟩
  -- 17. lem:derivative-everywhere, from 16
  have s17 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (g x - g c) < ε))) := by exact (Parley.Proofs.Wiedijk.CircleArea.DerivativeEverywhere.derivative_everywhere (f := g) s16)
  -- 18. D3
  have s18 : ∀ θ : ℝ, w θ = θ - Real.sin θ * Real.cos θ := by simp (disch := omega) only [hD3, implies_true]
  -- 19. proof
  have s19 : ∀ θ : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (θ - δ) (θ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - θ) ∧ abs (x - θ) < δ → abs ((w x - w θ) / (x - θ) - 2 * Real.sin θ ^ 2) < ε)) := by
    intro θ
    -- 19.1. lem:angle-less-product, from 18
    exact (Parley.Proofs.Wiedijk.CircleArea.AngleLessProduct.angle_less_product (w := w) s18 (c := θ))
  -- 20. proof
  have s20 : ∀ θ : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (θ - δ) (θ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - θ) ∧ abs (x - θ) < δ → abs ((w x - w θ) / (x - θ) - L) < ε)) := by
    intro θ
    -- 20.1. instantiate θ := θ in line 19
    have s20_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (θ - δ) (θ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - θ) ∧ abs (x - θ) < δ → abs ((w x - w θ) / (x - θ) - 2 * Real.sin θ ^ 2) < ε)) := by exact (s19 θ)
    -- 20.2. def:differentiable-at f := w, c := θ, from 20.1
    exact ⟨2 * Real.sin θ ^ 2, s20_1⟩
  -- 21. lem:derivative-everywhere, from 20
  have s21 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (w x - w c) < ε))) := by exact (Parley.Proofs.Wiedijk.CircleArea.DerivativeEverywhere.derivative_everywhere (f := w) s20)
  -- 22. proof
  have s22 : ∀ θ : ℝ, g θ ∈ (Set.Icc (-r) r : Set ℝ) := by
    intro θ
    -- 22.1. lem:chord-within, from H2
    have s22_1 : -(r * Real.cos θ) ∈ (Set.Icc (-r) r : Set ℝ) := by exact (Parley.Proofs.Wiedijk.CircleArea.ChordWithin.chord_within (r := r) hH2 (θ := θ))
    -- 22.2. D2
    have s22_2 : g θ = -(r * Real.cos θ) := by simp (disch := omega) only [hD2]
    -- 22.3. substitute g(θ) = −r·cos(θ) (line 22.2) into line 22.1
    exact Eq.subst (motive := (fun t : ℝ => t ∈ (Set.Icc (-r) r : Set ℝ))) s22_2.symm s22_1
  -- 23. mun:function-into, from 22
  have s23 : Set.MapsTo g (Set.univ : Set ℝ) (Set.Icc (-r) r : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := (Set.univ : Set ℝ)) (Y := (Set.Icc (-r) r : Set ℝ)) (by simpa only [Set.mem_univ, forall_const] using s22))
  set! P : ℝ → ℝ := fun θ : ℝ => G (g θ) with hD4
  -- 24. D4
  have s24 : ∀ θ : ℝ, P θ = G (g θ) := by simp (disch := omega) only [hD4, implies_true]
  -- 25. proof
  -- what this block shows, Lean's types give
  -- 26. mun:function-into, from 25
  -- 27. thm:continuous-composite D := ℝ, E := [−r, r], f := G, h := P, from 7, 12, 13, 17, 23, 24, 26
  have s27 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (P x - P c) < ε))) := by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Continuity.ContinuousComposite.continuous_composite (D := (Set.univ : Set ℝ)) s13 (E := (Set.Icc (-r) r : Set ℝ)) s12 (g := g) s23 (f := G) (Set.mapsTo_univ _ _) (h := P) (Set.mapsTo_univ _ _) (by simpa only [Set.mem_univ, forall_const] using s24) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s17) s7b)
  -- 28. membership, from D3
  set! H : ℝ → ℝ := fun θ : ℝ => 1 * P θ - r ^ 2 * w θ with hD5
  -- 29. D5
  have s29 : ∀ θ : ℝ, H θ = 1 * P θ - r ^ 2 * w θ := by simp (disch := omega) only [hD5, implies_true]
  -- 30. proof
  -- what this block shows, Lean's types give
  -- 31. mun:function-into, from 30
  -- 32. mun:continuous-combination D := ℝ, E := ℝ, f := P, g := w, h := H, p := 1, q := r², from 13, 21, 26, 27, 29, 31
  have s32 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (H x - H c) < ε))) := by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Derivatives.ContinuousCombination.continuous_combination (D := (Set.univ : Set ℝ)) s13 (f := P) (Set.mapsTo_univ _ _) (g := w) (Set.mapsTo_univ _ _) (h := H) (Set.mapsTo_univ _ _) (p := (1 : ℝ)) (q := r ^ 2) (by simpa only [Set.mem_univ, forall_const] using s29) (E := (Set.univ : Set ℝ)) s13 (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s27) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s21))
  -- 33. mun:interval-real a := 0, b := π
  have s33 : (Set.Icc (0 : ℝ) Real.pi : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := (0 : ℝ)) (b := Real.pi))
  -- 34. thm:continuous-on-part D := ℝ, E := [0, π], f := H, from 13, 31, 32, 33
  have s34 : (Set.Icc (0 : ℝ) Real.pi : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c ∈ (Set.Icc (0 : ℝ) Real.pi : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (0 : ℝ) Real.pi : Set ℝ), abs (x - c) < δ → abs (H x - H c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.univ : Set ℝ)) s13 (E := (Set.Icc (0 : ℝ) Real.pi : Set ℝ)) s33 (f := H) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s32))
  -- 35. proof
  have s35 : ∀ θ ∈ (Set.Ioo (0 : ℝ) Real.pi : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (θ - δ) (θ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - θ) ∧ abs (x - θ) < δ → abs ((H x - H θ) / (x - θ) - 0) < ε)) := by
    intro θ hK10
    -- 35.1. lem:chord-inside, from H2, K10
    have s35_1 : -(r * Real.cos θ) ∈ (Set.Ioo (-r) r : Set ℝ) := by exact (Parley.Proofs.Wiedijk.CircleArea.ChordInside.chord_inside (r := r) hH2 (θ := θ) hK10)
    -- 35.2. D2
    have s35_2 : g θ = -(r * Real.cos θ) := by simp (disch := omega) only [hD2]
    -- 35.3. substitute g(θ) = −r·cos(θ) (line 35.2) into line 35.1
    have s35_3 : g θ ∈ (Set.Ioo (-r) r : Set ℝ) := Eq.subst (motive := (fun t : ℝ => t ∈ (Set.Ioo (-r) r : Set ℝ))) s35_2.symm s35_1
    -- 35.4. instantiate θ := θ in line 22
    have s35_4 : g θ ∈ (Set.Icc (-r) r : Set ℝ) := by exact (s22 θ)
    -- 35.5. membership, from 5, 35.4
    -- 35.6. instantiate t := g(θ) in line 7, from 35.3
    have r731_1 : g θ ∈ (Set.Icc (-r) r : Set ℝ) := by exact s35_4
    have s35_6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (g θ - δ) (g θ + δ) : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - g θ) ∧ abs (x - g θ) < δ → abs ((G x - G (g θ)) / (x - g θ) - f (g θ)) < ε)) := by exact (s7c (g θ) s35_3)
    -- 35.7. instantiate θ := θ in line 15
    have s35_7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (θ - δ) (θ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - θ) ∧ abs (x - θ) < δ → abs ((g x - g θ) / (x - θ) - r * Real.sin θ) < ε)) := by exact (s15 θ)
    -- 35.8. thm:chain-rule D := ℝ, E := [−r, r], f := G, h := P, c := θ, L := r·sin(θ), M := f(g(θ)), from 12, 13, 23, 24, 26, 35.5, 35.6, 35.7
    have s35_8 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (θ - δ) (θ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - θ) ∧ abs (x - θ) < δ → abs ((P x - P θ) / (x - θ) - f (g θ) * (r * Real.sin θ)) < ε)) := by exact (Parley.Stdlib.Derivatives.ChainRule.chain_rule (D := (Set.univ : Set ℝ)) s13 (E := (Set.Icc (-r) r : Set ℝ)) s12 (g := g) s23 (f := G) (Set.mapsTo_univ _ _) (h := P) (Set.mapsTo_univ _ _) (by simpa only [Set.mem_univ, forall_const] using s24) (c := θ) (Set.mem_univ _) (L := r * Real.sin θ) (M := f (g θ)) s35_7 s35_6)
    -- 35.9. lem:chord-within, from H2
    have s35_9 : -(r * Real.cos θ) ∈ (Set.Icc (-r) r : Set ℝ) := by exact (Parley.Proofs.Wiedijk.CircleArea.ChordWithin.chord_within (r := r) hH2 (θ := θ))
    -- 35.10. lem:root-defined t := −r·cos(θ), from 35.9
    have s35_10 : r ^ 2 - (-(r * Real.cos θ)) ^ 2 ≥ 0 := by exact (Parley.Proofs.Wiedijk.CircleArea.RootDefined.root_defined (r := r) (t := -(r * Real.cos θ)) s35_9)
    -- 35.11. lem:root-at-an-angle, from H2, K10, 35.10
    have s35_11 : Real.sqrt (r ^ 2 - (-(r * Real.cos θ)) ^ 2) = r * Real.sin θ := by exact (Parley.Proofs.Wiedijk.CircleArea.RootAtAnAngle.root_at_an_angle (r := r) hH2 (θ := θ) hK10 s35_10)
    -- 35.12. calculation
    have r750_1 : g θ ∈ (Set.Icc (-r) r : Set ℝ) := by exact s35_4
    have r750_2 : -(r * Real.cos θ) ∈ (Set.Icc (-r) r : Set ℝ) := by exact s35_9
    have r750_3 : r ^ 2 - (-(r * Real.cos θ)) ^ 2 ≥ 0 := by exact s35_10
    have s35_12 : f (g θ) = 2 * (r * Real.sin θ) := by
      calc f (g θ) = f (-(r * Real.cos θ)) := congrArg (fun t : ℝ => f t) s35_2
        _ = 2 * Real.sqrt (r ^ 2 - (-(r * Real.cos θ)) ^ 2) := by simp (disch := omega) only [hD1]
        _ = 2 * (r * Real.sin θ) := congrArg (fun t : ℝ => 2 * t) s35_11
    -- 35.13. substitute f(g(θ)) = 2·(r·sin(θ)) (line 35.12) into line 35.8
    have s35_13 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (θ - δ) (θ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - θ) ∧ abs (x - θ) < δ → abs ((P x - P θ) / (x - θ) - 2 * (r * Real.sin θ) * (r * Real.sin θ)) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (θ - δ) (θ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - θ) ∧ abs (x - θ) < δ → abs ((P x - P θ) / (x - θ) - t * (r * Real.sin θ)) < ε)))) s35_12 s35_8
    -- 35.14. instantiate θ := θ in line 19
    have s35_14 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (θ - δ) (θ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - θ) ∧ abs (x - θ) < δ → abs ((w x - w θ) / (x - θ) - 2 * Real.sin θ ^ 2) < ε)) := by exact (s19 θ)
    -- 35.15. mun:derivative-combination D := ℝ, f := P, g := w, h := H, c := θ, p := 1, q := r², L := 2·(r·sin(θ))·(r·sin(θ)), M := 2·sin(θ)², from 13, 26, 29, 31, 35.13, 35.14
    have s35_15 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (θ - δ) (θ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - θ) ∧ abs (x - θ) < δ → abs ((H x - H θ) / (x - θ) - (1 * (2 * (r * Real.sin θ) * (r * Real.sin θ)) - r ^ 2 * (2 * Real.sin θ ^ 2))) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeCombination.derivative_combination (D := (Set.univ : Set ℝ)) s13 (f := P) (Set.mapsTo_univ _ _) (g := w) (Set.mapsTo_univ _ _) (h := H) (Set.mapsTo_univ _ _) (c := θ) (Set.mem_univ _) (p := (1 : ℝ)) (q := r ^ 2) (L := 2 * (r * Real.sin θ) * (r * Real.sin θ)) (M := 2 * Real.sin θ ^ 2) (by simpa only [Set.mem_univ, forall_const] using s29) s35_13 s35_14)
    -- 35.16. algebra
    have s35_16 : 1 * (2 * (r * Real.sin θ) * (r * Real.sin θ)) - r ^ 2 * (2 * Real.sin θ ^ 2) = 0 := by
      refine (show 1 * (2 * (r * Real.sin θ) * (r * Real.sin θ)) - r ^ 2 * (2 * Real.sin θ ^ 2) = 0 ↔ 2 * (r * Real.sin θ) * (r * Real.sin θ) - r ^ 2 * (2 * Real.sin θ ^ 2) = 0 by simp only [one_mul]).mpr ?_
      ring1
    -- 35.17. substitute 1·(2·(r·sin(θ))·(r·sin(θ))) − r²·(2·sin(θ)²) = 0 (line 35.16) into line 35.15
    exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (θ - δ) (θ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - θ) ∧ abs (x - θ) < δ → abs ((H x - H θ) / (x - θ) - t) < ε)))) s35_16 s35_15
  -- 36. real arithmetic
  have s36 : 0 < Real.pi := by
    have hf1 : 3 < Real.pi := Real.pi_gt_three
    have hf2 : Real.pi < 4 := Real.pi_lt_four
    linarith only [hf1, hf2]
  -- 37. thm:zero-derivative-ends D := ℝ, a := 0, b := π, f := H, from 13, 31, 33, 34, 35, 36
  have s37 : H 0 = H Real.pi := by exact (Parley.Stdlib.Derivatives.ZeroDerivativeEnds.zero_derivative_ends (D := (Set.univ : Set ℝ)) s13 (a := (0 : ℝ)) (b := Real.pi) s36 s33 (f := H) (Set.mapsTo_univ _ _) s34 s35)
  -- 38. calculation
  have s38 : g 0 = -r := by
    calc g 0 = -(r * Real.cos (0 : ℝ)) := by simp (disch := omega) only [hD2]
      _ = -(r * 1) := by
          have hv1 : Real.cos (0 : ℝ) = 1 := by rw [Real.cos_zero]
          linear_combination (-r) * hv1
      _ = -r := by
          refine (show -(r * 1) = -r ↔ -r = -r by simp only [mul_one]).mpr ?_
          ring1
  -- 39. calculation
  have s39 : g Real.pi = r := by
    calc g Real.pi = -(r * Real.cos Real.pi) := by simp (disch := omega) only [hD2]
      _ = -(r * -1) := by
          have hv1 : Real.cos Real.pi = -(1) := by rw [congrArg Real.cos (show Real.pi = 0 + Real.pi by ring1), Real.cos_add_pi, Real.cos_zero]
          linear_combination (-r) * hv1
      _ = r := by ring1
  -- 40. calculation
  have s40 : H 0 = G (-r) := by
    calc H 0 = 1 * P 0 - r ^ 2 * w 0 := by simp (disch := omega) only [hD5]
      _ = 1 * P 0 - r ^ 2 * (0 - Real.sin (0 : ℝ) * Real.cos (0 : ℝ)) := by simp (disch := omega) only [hD3]
      _ = 1 * P 0 - r ^ 2 * (0 - 0 * Real.cos (0 : ℝ)) := by
          have hv1 : Real.cos (0 : ℝ) = 1 := by rw [Real.cos_zero]
          have hv2 : Real.sin (0 : ℝ) = 0 := by rw [Real.sin_zero]
          linear_combination (Real.sin (0 : ℝ) * r ^ 2) * hv1 + (r ^ 2) * hv2
      _ = P 0 := by
          refine (show 1 * P 0 - r ^ 2 * (0 - 0 * Real.cos (0 : ℝ)) = P 0 ↔ P 0 - r ^ 2 * (0 - 0 * Real.cos (0 : ℝ)) = P 0 by simp only [one_mul]).mpr ?_
          ring1
      _ = G (g 0) := by simp (disch := omega) only [hD4]
      _ = G (-r) := congrArg (fun t : ℝ => G t) s38
  -- 41. calculation
  have s41 : H Real.pi = G r - Real.pi * r ^ 2 := by
    calc H Real.pi = 1 * P Real.pi - r ^ 2 * w Real.pi := by simp (disch := omega) only [hD5]
      _ = 1 * P Real.pi - r ^ 2 * (Real.pi - Real.sin Real.pi * Real.cos Real.pi) := by simp (disch := omega) only [hD3]
      _ = 1 * P Real.pi - r ^ 2 * (Real.pi - 0 * Real.cos Real.pi) := by
          have hv1 : Real.cos Real.pi = -(1) := by rw [congrArg Real.cos (show Real.pi = 0 + Real.pi by ring1), Real.cos_add_pi, Real.cos_zero]
          have hv2 : Real.sin Real.pi = -(0) := by rw [congrArg Real.sin (show Real.pi = 0 + Real.pi by ring1), Real.sin_add_pi, Real.sin_zero]
          linear_combination (Real.sin Real.pi * r ^ 2) * hv1 + (-(r ^ 2)) * hv2
      _ = P Real.pi - Real.pi * r ^ 2 := by
          refine (show 1 * P Real.pi - r ^ 2 * (Real.pi - 0 * Real.cos Real.pi) = P Real.pi - Real.pi * r ^ 2 ↔ P Real.pi - r ^ 2 * (Real.pi - 0 * Real.cos Real.pi) = P Real.pi - Real.pi * r ^ 2 by simp only [one_mul]).mpr ?_
          ring1
      _ = G (g Real.pi) - Real.pi * r ^ 2 := by simp (disch := omega) only [hD4]
      _ = G r - Real.pi * r ^ 2 := congrArg (fun t : ℝ => G t - Real.pi * r ^ 2) s39
  -- 42. calculation
  have s42 : G (-r) = G r - Real.pi * r ^ 2 := by
    calc G (-r) = H 0 := s40.symm
      _ = H Real.pi := s37
      _ = G r - Real.pi * r ^ 2 := s41
  -- 43. calculation
  have r818_1 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), r ^ 2 - t ^ 2 ≥ 0 := by exact s3
  calc LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → ((x 0 = -r ∧ x n = r) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ c k ∧ c k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (2 * Real.sqrt (r ^ 2 - c k ^ 2) * (x k - x (k - 1)) : ℝ)) - I) < ε))))) = LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → ((x 0 = -r ∧ x n = r) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε))))) := by simp (disch := omega) only [hD1]
    _ = G r - G (-r) := s9
    _ = Real.pi * r ^ 2 := by linear_combination (-1) * s42

end Parley.Proofs.Wiedijk.CircleArea.CircleArea
