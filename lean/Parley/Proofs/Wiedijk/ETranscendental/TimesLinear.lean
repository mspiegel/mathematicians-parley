module

public import Counting
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Proofs.Wiedijk.ETranscendental
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Wiedijk.ETranscendental.WeightedIntegralCombination

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.TimesLinear

lemma times_linear (g : ℝ → ℝ) (hH2 : (∃ m : ℤ, (m : ℝ) = g 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * g x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) (r : ℤ) (h : ℝ → ℝ) (hH5 : ∀ x : ℝ, h x = (x - (r : ℝ)) * g x) :
    ((∃ m : ℤ, (m : ℝ) = h 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * h x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * h 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) := by
  -- 1. D2, from H2
  have s1 : (∃ m : ℤ, (m : ℝ) = g 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * g x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))))) := ⟨hH2.1, hH2.2⟩
  -- 2. restate 1
  have s2 : ∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * g x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))) := by exact s1.2
  have hD3_kind : ∃ m : ℤ, (m : ℝ) = g 0 := by exact s1.1
  obtain ⟨G, hD3⟩ := hD3_kind
  -- 3. calculation
  have s3 : h 0 = -((r : ℝ) * (G : ℝ)) := by
    calc h 0 = (0 - (r : ℝ)) * g 0 := by exact (hH5 (0 : ℝ))
      _ = -((r : ℝ) * (G : ℝ)) := by
          simp only [hD3] at ⊢
          push_cast at ⊢
          ring1
  -- 4. membership, from 3
  have s4 : ∃ m : ℤ, (m : ℝ) = h 0 := ⟨-(r * G), by exact_mod_cast (s3).symm⟩
  -- 5. proof
  have s5 : ∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * h x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * h 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))) := by
    intro q hK1
    intro p hK2
    intro hA1
    set! a : ℝ → ℝ := fun x : ℝ => x ^ (q + 1).toNat * g x with hD4
    set! b : ℝ → ℝ := fun x : ℝ => x ^ q.toNat * g x with hD5
    -- 5.1. membership, from D4, H1
    -- 5.2. mun:function-into, from 5.1
    -- 5.3. membership, from D5, H1
    -- 5.4. mun:function-into, from 5.3
    -- 5.5. D4
    have s5_5 : ∀ x : ℝ, a x = x ^ (q + 1).toNat * g x := by simp (disch := omega) only [hD4, implies_true]
    -- 5.6. D5
    have s5_6 : ∀ x : ℝ, b x = x ^ q.toNat * g x := by simp (disch := omega) only [hD5, implies_true]
    -- 5.7. instantiate q := q + 1, p := a in line 2, from 5.2, 5.5
    have s5_7 : ∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial (q + 1) : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1 + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ b : ℝ, 0 < abs (b - x) ∧ abs (b - x) < δ → abs ((u b - u x) / (b - x) - -(a x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by exact (s2 (q + 1) (add_nonneg (hK1) (by norm_num)) a (Set.mapsTo_univ _ _) s5_5)
    -- 5.8. instantiate p := b in line 2, from 5.4, 5.6
    have s5_8 : ∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(b x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by exact ((s2 q hK1) b (Set.mapsTo_univ _ _) s5_6)
    -- 5.9. obtain S from line 5.7
    obtain ⟨S, s5_9⟩ := s5_7
    -- 5.10. obtain T from line 5.8
    obtain ⟨T, s5_10⟩ := s5_8
    set! A : ℤ := (LeanBridges.Counting.factorial (q + 1) : ℤ) * G + (LeanBridges.Counting.factorial (q + 1 + 1) : ℤ) * S with hD6
    set! B : ℤ := (LeanBridges.Counting.factorial q : ℤ) * G + (LeanBridges.Counting.factorial (q + 1) : ℤ) * T with hD7
    -- 5.11. restate D3, D6, 5.9
    have s5_11 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (A : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ b : ℝ, 0 < abs (b - x) ∧ abs (b - x) < δ → abs ((u b - u x) / (b - x) - -(a x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by (have hyp := s5_9; simp only [hD6] at hyp ⊢; push_cast at hyp ⊢; simp only [hD3] at hyp ⊢; exact hyp)
    -- 5.12. restate D3, D7, 5.10
    have s5_12 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (B : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(b x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by (have hyp := s5_10; simp only [hD7] at hyp ⊢; push_cast at hyp ⊢; simp only [hD3] at hyp ⊢; exact hyp)
    -- 5.13. proof
    have s5_13 : ∀ x : ℝ, p x = 1 * a x - (r : ℝ) * b x := by
      intro x
      -- 5.13.1. mun:exponent-step a := x, m := q
      have s5_13_1 : x ^ (q + 1).toNat = x ^ q.toNat * x := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := x) (m := q) hK1)
      -- 5.13.2. calculation
      calc p x = x ^ q.toNat * h x := by exact (hA1 x)
        _ = x ^ q.toNat * ((x - (r : ℝ)) * g x) := congrArg (fun t : ℝ => x ^ q.toNat * t) (hH5 x)
        _ = x ^ q.toNat * x * g x - (r : ℝ) * (x ^ q.toNat * g x) := by ring1
        _ = x ^ (q + 1).toNat * g x - (r : ℝ) * (x ^ q.toNat * g x) := congrArg (fun t : ℝ => t * g x - (r : ℝ) * (x ^ q.toNat * g x)) s5_13_1.symm
        _ = 1 * a x - (r : ℝ) * b x := by
            simp only [hD4, hD5] at ⊢
            push_cast at ⊢
            ring1
    -- 5.14. lem:weighted-integral-combination f := a, g := b, from 5.2, 5.4, 5.11, 5.12, 5.13
    have s5_14 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = 1 * (A : ℝ) - (r : ℝ) * (B : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by exact (Parley.Proofs.Wiedijk.ETranscendental.WeightedIntegralCombination.weighted_integral_combination (f := a) (g := b) (h := p) (p := (1 : ℝ)) (q := (r : ℝ)) s5_13 (L := (A : ℝ)) (M := (B : ℝ)) s5_11 s5_12)
    -- 5.15. def:factorial n := q + 1
    have s5_15 : (LeanBridges.Counting.factorial (q + 1 + 1) : ℤ) = (LeanBridges.Counting.factorial (q + 1) : ℤ) * (q + 1 + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := q + 1) (add_nonneg (hK1) (by norm_num)))
    set! N : ℤ := G + (q + 2) * S - r * T with hD8
    -- 5.16. D6
    have s5_16 : A = (LeanBridges.Counting.factorial (q + 1) : ℤ) * G + (LeanBridges.Counting.factorial (q + 1 + 1) : ℤ) * S := by simp (disch := omega) only [hD6]
    -- 5.17. substitute
    have s5_17 : A = (LeanBridges.Counting.factorial (q + 1) : ℤ) * G + (LeanBridges.Counting.factorial (q + 1) : ℤ) * (q + 1 + 1) * S := by
      have c1 : (LeanBridges.Counting.factorial (q + 1 + 1) : ℤ) = (LeanBridges.Counting.factorial (q + 1) : ℤ) * (q + 1 + 1) := congrArg (fun t : ℤ => t) s5_15
      have row1 : A = (LeanBridges.Counting.factorial (q + 1) : ℤ) * G + (LeanBridges.Counting.factorial (q + 1) : ℤ) * (q + 1 + 1) * S := Eq.subst (motive := (fun t : ℤ => A = (LeanBridges.Counting.factorial (q + 1) : ℤ) * G + t * S)) c1 s5_16
      exact row1
    -- 5.18. algebra, from D7, D8, 5.17
    have s5_18 : 1 * A - r * B = (LeanBridges.Counting.factorial q : ℤ) * -(r * G) + (LeanBridges.Counting.factorial (q + 1) : ℤ) * N := by
      simp only [hD7, hD8] at ⊢
      push_cast at ⊢
      linear_combination s5_17
    -- 5.19. substitute
    have s5_19 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * h 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by
      have c1 : 1 * A - r * B = (LeanBridges.Counting.factorial q : ℤ) * -(r * G) + (LeanBridges.Counting.factorial (q + 1) : ℤ) * N := congrArg (fun t : ℤ => t) s5_18
      have row1 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * -((r : ℝ) * (G : ℝ)) + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by
        have e_w : 1 * (A : ℝ) - (r : ℝ) * (B : ℝ) = (LeanBridges.Counting.factorial q : ℝ) * -((r : ℝ) * (G : ℝ)) + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) c1; push_cast at hyp ⊢; linear_combination hyp
        (have hyp := Eq.subst (motive := (fun t : ℝ => True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = t ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℤ, 0 < a ∧ (∀ n : ℤ, 0 < n → n ≥ a → abs (u (n : ℝ) - 0) < ε))))))) e_w s5_14; push_cast at hyp ⊢; exact_mod_cast hyp)
      have c2 : -((r : ℝ) * (G : ℝ)) = h 0 := congrArg (fun t : ℝ => t) s3.symm
      have row2 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * h 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by (have hyp := Eq.subst (motive := (fun t : ℝ => True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * t + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℤ, 0 < a ∧ (∀ n : ℤ, 0 < n → n ≥ a → abs (u (n : ℝ) - 0) < ε))))))) c2 row1; push_cast at hyp ⊢; exact_mod_cast hyp)
      exact row2
    -- 5.20. exhibit, from 5.19
    exact ⟨N, s5_19⟩
  -- 6. D2 g := h, from 4, 5
  exact ⟨s4, s5⟩

end Parley.Proofs.Wiedijk.ETranscendental.TimesLinear
