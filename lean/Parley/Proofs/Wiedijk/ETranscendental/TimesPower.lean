module

public import Counting
public import Functions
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
public import Mathlib.Data.Nat.Cast.Defs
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Wiedijk.ETranscendental.SameValuesSameMoments
public import Parley.Proofs.Wiedijk.ETranscendental.TimesLinear

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.TimesPower

lemma times_power (g : ℝ → ℝ) (hH2 : (∃ m : ℤ, (m : ℝ) = g 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * g x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) (r : ℤ) :
    (∀ m : ℤ, 0 ≤ m → (∀ h : ℝ → ℝ, Set.MapsTo h (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, h x = (x - (r : ℝ)) ^ m.toNat * g x) → (∃ m : ℤ, (m : ℝ) = h 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * h x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * h 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))))))) := by
  -- the theorem. induction on m starting at 0
  intro m h_m
  replace h_m : 0 ≤ m := by omega
  induction m, h_m using LeanBridges.Functions.le_induction with
  | base =>
    -- 1. proof
    have s1 : ∀ h : ℝ → ℝ, Set.MapsTo h (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, h x = (x - (r : ℝ)) ^ 0 * g x) → (∃ m : ℤ, (m : ℝ) = h 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * h x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * h 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))))) := by
      intro h hK1
      intro hA1
      -- 1.1. proof
      have s1_1 : ∀ x : ℝ, h x = g x := by
        intro x
        -- 1.1.1. calculation
        calc h x = (x - (r : ℝ)) ^ 0 * g x := by exact (hA1 x)
          _ = g x := by ring1
      -- 1.2. lem:same-values-same-moments, from H1, H2, K1, 1.1
      exact (Parley.Proofs.Wiedijk.ETranscendental.SameValuesSameMoments.same_values_same_moments (g := g) hH2 (h := h) s1_1)
    simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s1
  | succ m hK hIH =>
    intro h hK3
    intro hA2
    set G : ℝ → ℝ := fun x : ℝ => (x - (r : ℝ)) ^ m.toNat * g x with hD3
    -- 2. membership, from D3, H1
    -- 3. mun:function-into, from 2
    -- 4. D3
    have s4 : ∀ x : ℝ, G x = (x - (r : ℝ)) ^ m.toNat * g x := by simp (disch := omega) only [hD3, implies_true]
    -- 5. instantiate h := G in IH, from 3, 4
    have s5 : (∃ m : ℤ, (m : ℝ) = G 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * G x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * G 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))))) := by exact (hIH G (Set.mapsTo_univ _ _) s4)
    -- 6. proof
    have s6 : ∀ x : ℝ, h x = (x - (r : ℝ)) * G x := by
      intro x
      -- 6.1. mun:exponent-step a := x − r
      have s6_1 : (x - (r : ℝ)) ^ (m + 1).toNat = (x - (r : ℝ)) ^ m.toNat * (x - (r : ℝ)) := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := x - (r : ℝ)) (m := m) hK)
      -- 6.2. calculation
      calc h x = (x - (r : ℝ)) ^ (m + 1).toNat * g x := by exact (hA2 x)
        _ = (x - (r : ℝ)) ^ m.toNat * (x - (r : ℝ)) * g x := congrArg (fun t : ℝ => t * g x) s6_1
        _ = (x - (r : ℝ)) * G x := by
            simp only [hD3] at ⊢
            push_cast at ⊢
            ring1
    -- 7. lem:times-linear g := G, from K3, 3, 5, 6
    exact (Parley.Proofs.Wiedijk.ETranscendental.TimesLinear.times_linear (g := G) s5 (r := r) (h := h) s6)

end Parley.Proofs.Wiedijk.ETranscendental.TimesPower
