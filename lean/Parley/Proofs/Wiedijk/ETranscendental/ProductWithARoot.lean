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
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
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
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.ETranscendental.ProductHasIntegerMoments
public import Parley.Proofs.Wiedijk.ETranscendental.TimesPower

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.ProductWithARoot

lemma product_with_a_root (p : ℤ) (hH1 : 0 ≤ p) (k : ℤ) (hH2 : 0 < k) :
    (∀ m : ℤ, 0 ≤ m → k ≤ m → (∃ g : ℝ → ℝ, Set.MapsTo g (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (((∃ m : ℤ, (m : ℝ) = g 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * g x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) ∧ (∀ x : ℝ, (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) = x ^ p.toNat * g x)))) := by
  -- the theorem. induction on m starting at 0
  intro m h_m
  replace h_m : 0 ≤ m := by omega
  induction m, h_m using LeanBridges.Functions.le_induction with
  | base =>
    -- 1. proof
    intro hA1
    -- 1.1. inequalities, from H2
    have s1_1 : ¬ k ≤ 0 := by linarith only [hH2]
    exact absurd hA1 s1_1
  | succ m hK hIH =>
    intro hA2
    -- 2. proof
    have s2 : ∀ x : ℝ, (∏ i ∈ Finset.Icc (1 : ℤ) (m + 1), ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) = (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) * (x + (k : ℝ) - ((m : ℝ) + 1)) ^ p.toNat := by
      intro x
      -- 2.1. mun:product-extended a := 1, n := m
      have r1434_1 : 1 ≤ m + 1 := by linarith only [hK]
      have hI : (∏ b ∈ Finset.Icc (1 : ℤ) (m + 1), ((x + (k : ℝ) - (b : ℝ)) ^ p.toNat : ℝ)) = (∏ b ∈ Finset.Icc (1 : ℤ) m, ((x + (k : ℝ) - (b : ℝ)) ^ p.toNat : ℝ)) * (x + (k : ℝ) - ((m : ℝ) + 1)) ^ p.toNat := by (have hyp := ((Parley.Items.Stdlib.Sums.mun_product_extended (t := (fun i : ℤ => (x + (k : ℝ) - (i : ℝ)) ^ p.toNat)) (a := (1 : ℤ)) (n := m) r1434_1)); push_cast at hyp ⊢; exact hyp)
      exact hI
    -- 3. mun:le-cases x := k, y := m + 1, from A2
    have s3 : k < m + 1 ∨ k = m + 1 := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := k) (y := m + 1))).mp hA2
    -- 4. cases, from 3
    rcases s3 with hC1 | hC2
    · skip
      -- 4.1. mun:integer-step m := k, n := m + 1, from C1
      have s4_1 : k + 1 ≤ m + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := k) (n := m + 1) hC1)
      -- 4.2. inequalities
      have s4_2 : k ≤ m := by linarith only [s4_1]
      -- 4.3. mun:modus-ponens P := k ≤ m, from IH, 4.2
      have s4_3 : ∃ g : ℝ → ℝ, Set.MapsTo g (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (((∃ m : ℤ, (m : ℝ) = g 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * g x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) ∧ (∀ x : ℝ, (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) = x ^ p.toNat * g x)) := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := k ≤ m) (Q := ∃ g : ℝ → ℝ, Set.MapsTo g (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (((∃ m : ℤ, (m : ℝ) = g 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * g x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) ∧ (∀ x : ℝ, (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) = x ^ p.toNat * g x))) hIH s4_2)
      -- 4.4. obtain G from line 4.3
      obtain ⟨G, _, ⟨s4_4a, s4_4b⟩⟩ := s4_3
      set! g : ℝ → ℝ := fun x : ℝ => (x - ((m : ℝ) + 1 - (k : ℝ))) ^ p.toNat * G x with hD3
      -- 4.5. membership, from D3, 4.4
      -- 4.6. mun:function-into, from 4.5
      -- 4.7. D3
      have s4_7 : ∀ x : ℝ, g x = (x - ((m : ℝ) + 1 - (k : ℝ))) ^ p.toNat * G x := by simp (disch := omega) only [hD3, implies_true]
      -- 4.8. lem:times-power g := G, r := m + 1 − k, from 4.4
      have s4_8 : ∀ j : ℤ, 0 ≤ j → (∀ f : ℝ → ℝ, Set.MapsTo f (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, f x = (x - ((m : ℝ) + 1 - (k : ℝ))) ^ j.toNat * G x) → (∃ m : ℤ, (m : ℝ) = f 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * f x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * f 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) := by intro j h_j f h_f; exact_mod_cast (Parley.Proofs.Wiedijk.ETranscendental.TimesPower.times_power (g := G) s4_4a (r := m + 1 - k)) j h_j f h_f
      -- 4.9. instantiate j := p, f := g in line 4.8, from 4.6, 4.7
      have s4_9 : (∃ m : ℤ, (m : ℝ) = g 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * g x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * g 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))))) := by exact (s4_8 p hH1 g (Set.mapsTo_univ _ _) s4_7)
      -- 4.10. proof
      have s4_10 : ∀ x : ℝ, (∏ i ∈ Finset.Icc (1 : ℤ) (m + 1), ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) = x ^ p.toNat * g x := by
        intro x
        -- 4.10.1. algebra
        have s4_10_1 : x + (k : ℝ) - ((m : ℝ) + 1) = x - ((m : ℝ) + 1 - (k : ℝ)) := by ring1
        -- 4.10.2. calculation
        calc (∏ i ∈ Finset.Icc (1 : ℤ) (m + 1), ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) = (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) * (x + (k : ℝ) - ((m : ℝ) + 1)) ^ p.toNat := by exact (s2 x)
          _ = x ^ p.toNat * G x * (x + (k : ℝ) - ((m : ℝ) + 1)) ^ p.toNat := congrArg (fun t : ℝ => t * (x + (k : ℝ) - ((m : ℝ) + 1)) ^ p.toNat) (s4_4b x)
          _ = x ^ p.toNat * G x * (x - ((m : ℝ) + 1 - (k : ℝ))) ^ p.toNat := congrArg (fun t : ℝ => x ^ p.toNat * G x * t ^ p.toNat) s4_10_1
          _ = x ^ p.toNat * g x := by
              simp only [hD3] at ⊢
              push_cast at ⊢
              ring1
      -- 4.11. exhibit, from 4.6, 4.9, 4.10
      exact ⟨g, Set.mapsTo_univ _ _, ⟨s4_9, s4_10⟩⟩
    · skip
      set! h : ℝ → ℝ := fun x : ℝ => ∏ i ∈ Finset.Icc (1 : ℤ) m, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ) with hD4
      -- 4.12. proof
      -- what this block shows, Lean's types give
      -- 4.13. mun:function-into, from 4.12
      -- 4.14. D4
      have s4_14 : ∀ x : ℝ, h x = (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) := by simp (disch := omega) only [hD4, implies_true]
      -- 4.15. lem:product-has-integer-moments t := k
      have s4_15 : ∀ j : ℤ, 0 ≤ j → (∀ f : ℝ → ℝ, Set.MapsTo f (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, f x = (∏ i ∈ Finset.Icc (1 : ℤ) j, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ))) → (∃ m : ℤ, (m : ℝ) = f 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * f x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * f 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε))))))))) := by exact (Parley.Proofs.Wiedijk.ETranscendental.ProductHasIntegerMoments.product_has_integer_moments (t := k) (p := p) hH1)
      -- 4.16. instantiate j := m, f := h in line 4.15, from 4.13, 4.14
      have s4_16 : (∃ m : ℤ, (m : ℝ) = h 0) ∧ (∀ q : ℤ, 0 ≤ q → (∀ p : ℝ → ℝ, Set.MapsTo p (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (∀ x : ℝ, p x = x ^ q.toNat * h x) → (∃ N : ℤ, True ∧ (∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((u 0 = (LeanBridges.Counting.factorial q : ℝ) * h 0 + (LeanBridges.Counting.factorial (q + 1) : ℝ) * (N : ℝ) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((u a - u x) / (a - x) - -(p x * Real.exp (-x))) < ε)))) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (n : ℝ) - 0) < ε)))))))) := by exact (s4_15 m hK h (Set.mapsTo_univ _ _) s4_14)
      -- 4.17. proof
      have s4_17 : ∀ x : ℝ, (∏ i ∈ Finset.Icc (1 : ℤ) (m + 1), ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) = x ^ p.toNat * h x := by
        intro x
        -- 4.17.1. algebra, from C2
        have s4_17_1 : x + (k : ℝ) - ((m : ℝ) + 1) = x := by
          have hC2_w : (k : ℝ) = (m : ℝ) + 1 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) hC2; push_cast at hyp; linear_combination hyp
          linear_combination hC2_w
        -- 4.17.2. calculation
        calc (∏ i ∈ Finset.Icc (1 : ℤ) (m + 1), ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) = (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x + (k : ℝ) - (i : ℝ)) ^ p.toNat : ℝ)) * (x + (k : ℝ) - ((m : ℝ) + 1)) ^ p.toNat := by exact (s2 x)
          _ = h x * (x + (k : ℝ) - ((m : ℝ) + 1)) ^ p.toNat := by simp (disch := omega) only [hD4]
          _ = h x * x ^ p.toNat := congrArg (fun t : ℝ => h x * t ^ p.toNat) s4_17_1
          _ = x ^ p.toNat * h x := by ring1
      -- 4.18. exhibit, from 4.13, 4.16, 4.17
      exact ⟨h, Set.mapsTo_univ _ _, ⟨s4_16, s4_17⟩⟩

end Parley.Proofs.Wiedijk.ETranscendental.ProductWithARoot
