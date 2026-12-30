module

public import Counting
public import Functions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
public import Mathlib.Tactic.Lemma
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.ETranscendental.OneHasIntegerMoments
public import Parley.Proofs.Wiedijk.ETranscendental.TimesPower

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.ProductHasIntegerMoments

lemma product_has_integer_moments (t : ℤ) (p : ℤ) (hH2 : 0 ≤ p) :
    (∀ m : ℤ, 0 ≤ m → (∀ h : ℝ → ℝ, Set.MapsTo h (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, h x = (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x + (t : ℝ) - (i : ℝ)) ^ p.toNat : ℝ))) → (∃ m : ℤ, (m : ℝ) = h 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * h x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * h 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))))))) := by
  -- the theorem. induction on m starting at 0
  intro m h_m
  replace h_m : 0 ≤ m := by omega
  induction m, h_m using LeanBridges.Functions.le_induction with
  | base =>
    -- 1. proof
    intro h hK1
    intro hA1
    -- 1.1. proof
    have s1_1 : ∀ x : ℝ, h x = 1 := by
      intro x
      -- 1.1.1. calculation
      calc h x = (∏ i ∈ Finset.Icc (1 : ℤ) (0 : ℤ), ((x + (t : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) := by exact (hA1 x)
        _ = 1 := by exact (Parley.Items.Stdlib.Sums.mun_product_empty_range (t := (fun i : ℤ => (x + (t : ℝ) - (i : ℝ)) ^ p.toNat)) (a := (1 : ℤ)) (b := (0 : ℤ)) (by norm_num))
    -- 1.2. lem:one-has-integer-moments, from 1.1
    exact (Parley.Proofs.Wiedijk.ETranscendental.OneHasIntegerMoments.one_has_integer_moments (g := h) s1_1)
  | succ m hK hIH =>
    intro h hK3
    intro hA2
    set! G : ℝ → ℝ := fun x : ℝ => ∏ i ∈ Finset.Icc (1 : ℤ) m, ((x + (t : ℝ) - (i : ℝ)) ^ p.toNat : ℝ) with hD3
    -- 2. proof
    -- what this block shows, Lean's types give
    -- 3. mun:function-into, from 2
    -- 4. D3
    have s4 : ∀ x : ℝ, G x = (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x + (t : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) := by simp (disch := omega) only [hD3, implies_true]
    -- 5. instantiate h := G in IH, from 3, 4
    have s5 : (∃ m : ℤ, (m : ℝ) = G 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * G x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * G 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))))) := by exact (hIH G (Set.mapsTo_univ _ _) s4)
    -- 6. lem:times-power g := G, r := m + 1 − t, from 3, 5
    have s6 : ∀ j : ℤ, 0 ≤ j → (∀ f : ℝ → ℝ, Set.MapsTo f (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, f x = (x - ((m : ℝ) + 1 - (t : ℝ))) ^ j.toNat * G x) → (∃ m : ℤ, (m : ℝ) = f 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * f x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * f 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) := by intro j h_j f h_f; exact_mod_cast (Parley.Proofs.Wiedijk.ETranscendental.TimesPower.times_power (g := G) s5 (r := m + 1 - t)) j h_j f h_f
    -- 7. proof
    have s7 : ∀ x : ℝ, h x = (x - ((m : ℝ) + 1 - (t : ℝ))) ^ p.toNat * G x := by
      intro x
      -- 7.1. algebra
      have s7_1 : x + (t : ℝ) - ((m : ℝ) + 1) = x - ((m : ℝ) + 1 - (t : ℝ)) := by ring1
      -- 7.2. calculation
      have r1396_1 : 1 ≤ m + 1 := by linarith only [hK]
      calc h x = (∏ i ∈ Finset.Icc (1 : ℤ) (m + 1), ((x + (t : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) := by exact (hA2 x)
        _ = (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x + (t : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) * (x + (t : ℝ) - ((m : ℝ) + 1)) ^ p.toNat := by
            have hI : (∏ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((x + (t : ℝ) - (k : ℝ)) ^ p.toNat : ℝ)) = (∏ k ∈ Finset.Icc (1 : ℤ) m, ((x + (t : ℝ) - (k : ℝ)) ^ p.toNat : ℝ)) * (x + (t : ℝ) - ((m : ℝ) + 1)) ^ p.toNat := by (have hyp := ((Parley.Items.Stdlib.Sums.mun_product_extended (t := (fun i : ℤ => (x + (t : ℝ) - (i : ℝ)) ^ p.toNat)) (a := (1 : ℤ)) (n := m) r1396_1)); push_cast at hyp ⊢; exact hyp)
            exact hI
        _ = G x * (x + (t : ℝ) - ((m : ℝ) + 1)) ^ p.toNat := by simp (disch := omega) only [hD3]
        _ = G x * (x - ((m : ℝ) + 1 - (t : ℝ))) ^ p.toNat := congrArg (fun u : ℝ => G x * u ^ p.toNat) s7_1
        _ = (x - ((m : ℝ) + 1 - (t : ℝ))) ^ p.toNat * G x := by ring1
    -- 8. instantiate j := p, f := h in line 6, from K3, 7
    exact (s6 p hH2 h (Set.mapsTo_univ _ _) s7)

end Parley.Proofs.Wiedijk.ETranscendental.ProductHasIntegerMoments
