module

public import Counting
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Proofs.Wiedijk.ETranscendental
public import Parley.Proofs.Wiedijk.ETranscendental.WeightedIntegralPower

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.OneHasIntegerMoments

lemma one_has_integer_moments (g : ℝ → ℝ) (hH2 : ∀ x : ℝ, g x = 1) :
    ((∃ m : ℤ, (m : ℝ) = g 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * g x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) := by
  -- 1. instantiate x := 0 in H2
  have s1 : g 0 = 1 := by exact (hH2 (0 : ℝ))
  -- 2. membership, from 1
  have s2 : ∃ m : ℤ, (m : ℝ) = g 0 := ⟨(1 : ℤ), by exact_mod_cast (s1).symm⟩
  -- 3. proof
  have s3 : ∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * g x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))) := by
    intro q hK1
    intro p hK2
    intro hA1
    -- 3.1. proof
    have s3_1 : ∀ x : ℝ, p x = x ^ q.toNat := by
      intro x
      -- 3.1.1. calculation
      calc p x = x ^ q.toNat * g x := by exact (hA1 x)
        _ = x ^ q.toNat * 1 := congrArg (fun t : ℝ => x ^ q.toNat * t) (hH2 x)
        _ = x ^ q.toNat := by
            refine (show x ^ q.toNat * 1 = x ^ q.toNat ↔ x ^ q.toNat = x ^ q.toNat by simp only [mul_one]).mpr ?_
            ring1
    -- 3.2. lem:weighted-integral-power
    have s3_2 : ∀ m : ℤ, 0 ≤ m → (∀ f : ℝ → ℝ, Set.MapsTo f (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, f x = x ^ m.toNat) → True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial m : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(f x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))) := by exact Parley.Proofs.Wiedijk.ETranscendental.WeightedIntegralPower.weighted_integral_power
    -- 3.3. instantiate m := q, f := p in line 3.2, from K2, 3.1
    have s3_3 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := by exact (s3_2 q hK1 p (Set.mapsTo_univ _ _) s3_1)
    -- 3.4. algebra, from 1
    have s3_4 : (LeanBridges.Counting.factorial q : ℝ) = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * 0 := by linear_combination (-(LeanBridges.Counting.factorial q : ℝ)) * s1
    -- 3.5. substitute q! = q!·g(0) + (q + 1)!·0 (line 3.4) into line 3.3
    have s3_5 : True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * 0 ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))) := Eq.subst (motive := (fun t : ℝ => True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = t ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))) s3_4 s3_3
    -- 3.6. exhibit, from 3.5
    exact ⟨(0 : ℤ), by simpa only [Int.cast_zero, sub_zero] using s3_5⟩
  -- 4. D2, from 2, 3
  exact ⟨s2, s3⟩

end Parley.Proofs.Wiedijk.ETranscendental.OneHasIntegerMoments
