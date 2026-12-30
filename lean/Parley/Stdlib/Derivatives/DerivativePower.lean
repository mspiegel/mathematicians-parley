module

public import Functions
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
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
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativeIdentity
public import Parley.Stdlib.Derivatives.DerivativeProductByRule
public import Parley.Stdlib.Derivatives.IntervalCentre

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativePower

theorem derivative_power (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH2 : Set.MapsTo h D (Set.univ : Set ℝ)) (n : ℤ) (hH3 : 0 < n) (c : ℝ) (r : ℝ) (hH6 : r > 0) (hH7 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ D) (hH8 : ∀ x ∈ D, h x = x ^ n.toNat) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - (n : ℝ) * c ^ (n - 1).toNat) < ε))) := by
  -- 1. mun:in-subset, from H1
  have s1 : ∀ x ∈ D, True := by intro x h_x; (trivial)
  -- 2. mun:interval-centre a := c, δ := r, from H6
  have s2 : c ∈ (Set.Ioo (c - r) (c + r) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalCentre.interval_centre (a := c) (δ := r) hH6)
  -- 3. mun:in-subset, from H7, 2
  have s3 : c ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - r) (c + r) : Set ℝ)) (Y := D) (u := c) hH7 s2)
  set! v : ℝ → ℝ := fun t : ℝ => t with hD6
  -- 4. D6
  have s4 : ∀ x ∈ D, v x = x := by simp (disch := omega) only [hD6, implies_true]
  -- 5. proof
  have s5 : ∀ x ∈ D, True := by
    intro x hK1
    -- 5.1. mun:in-subset, from H1, K1
    -- 5.2. membership, from D6, K1, 5.1
    exact trivial
  -- 6. mun:function-into, from 5
  have s6 : Set.MapsTo v D (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := v) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 7. thm:derivative-identity h := v, from H1, H6, H7, 4, 6
  have s7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((v x - v c) / (x - c) - 1) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeIdentity.derivative_identity (D := D) hH1 (h := v) (Set.mapsTo_univ _ _) (c := c) (r := r) hH6 hH7 s4)
  -- 8. induction on k starting at 0
  have s8 : ∀ k : ℤ, 0 ≤ k → (∀ p : ℝ → ℝ, Set.MapsTo p D (Set.univ : Set ℝ) → (∀ x ∈ D, p x = x ^ (k + 1).toNat) → (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((p x - p c) / (x - c) - ((k : ℝ) + 1) * c ^ k.toNat) < ε)))) := by
    intro k h_k
    replace h_k : 0 ≤ k := by omega
    induction k, h_k using LeanBridges.Functions.le_induction with
    | base =>
      -- 8.1. proof
      have s8_1 : ∀ p : ℝ → ℝ, Set.MapsTo p D (Set.univ : Set ℝ) → (∀ x ∈ D, p x = x ^ (0 + 1)) → (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((p x - p c) / (x - c) - (0 + 1) * c ^ 0) < ε))) := by
        intro p hK1
        intro hA1
        -- 8.1.1. proof
        have s8_1_1 : ∀ x ∈ D, p x = x := by
          intro x hK2
          -- 8.1.1.1. instantiate x := x in A1, from K2
          have s8_1_1_1 : p x = x ^ (0 + 1) := by exact (hA1 x hK2)
          -- 8.1.1.2. calculation
          have hyp := by
            calc p x = x ^ (0 + 1) := s8_1_1_1
              _ = x ^ 1 := by norm_num
          exact by simpa only [pow_one] using hyp
        -- 8.1.2. thm:derivative-identity h := p, from H1, H6, H7, 8.1.1
        have s8_1_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((p x - p c) / (x - c) - 1) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeIdentity.derivative_identity (D := D) hH1 (h := p) (Set.mapsTo_univ _ _) (c := c) (r := r) hH6 hH7 s8_1_1)
        -- 8.1.3. substitute
        have c1 : 1 = (0 + 1) * c ^ 0 := by
          refine (show 1 = (0 + 1) * c ^ 0 ↔ 1 = c ^ 0 by simp only [zero_add, one_mul]).mpr ?_
          ring1
        have row1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((p x - p c) / (x - c) - (0 + 1) * c ^ 0) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((p x - p c) / (x - c) - t) < ε)))) c1 s8_1_2
        exact row1
      simpa only [Int.reduceAdd, Int.reduceToNat, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s8_1
    | succ k hK3 hIH =>
      intro p hK4
      intro hA2
      set! u : ℝ → ℝ := fun t : ℝ => t ^ (k + 1).toNat with hD7
      -- 8.2. D7
      have s8_2 : ∀ x ∈ D, u x = x ^ (k + 1).toNat := by simp (disch := omega) only [hD7, implies_true]
      -- 8.3. proof
      have s8_3 : ∀ x ∈ D, True := by
        intro x hK5
        -- 8.3.1. mun:in-subset, from H1, K5
        -- 8.3.2. membership, from D7, K5, 8.3.1
        exact trivial
      -- 8.4. mun:function-into, from 8.3
      have s8_4 : Set.MapsTo u D (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := u) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
      -- 8.5. instantiate p := u in IH, from 8.2, 8.4
      have s8_5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((u x - u c) / (x - c) - ((k : ℝ) + 1) * c ^ k.toNat) < ε)) := by exact (hIH u (Set.mapsTo_univ _ _) s8_2)
      -- 8.6. proof
      have s8_6 : ∀ x ∈ D, p x = u x * v x := by
        intro x hK6
        -- 8.6.1. mun:in-subset, from H1, K6
        -- 8.6.2. instantiate x := x in A2, from K6
        have s8_6_2 : p x = x ^ (k + 1 + 1).toNat := by exact (hA2 x hK6)
        -- 8.6.3. instantiate x := x in line 8.2, from K6
        have s8_6_3 : u x = x ^ (k + 1).toNat := by exact (s8_2 x hK6)
        -- 8.6.4. instantiate x := x in line 4, from K6
        have s8_6_4 : v x = x := by exact (s4 x hK6)
        -- 8.6.5. calculation
        calc p x = x ^ (k + 1 + 1).toNat := s8_6_2
          _ = x ^ (k + 1).toNat * x := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := x) (m := k + 1) (add_nonneg (hK3) (by norm_num)))
          _ = u x * x := congrArg (fun t : ℝ => t * x) s8_6_3.symm
          _ = u x * v x := congrArg (fun t : ℝ => u x * t) s8_6_4.symm
      -- 8.7. thm:derivative-product-by-rule f := u, g := v, h := p, L := (k + 1)·c^k, M := 1, from H1, 6, 7, 8.4, 8.5, 8.6
      have r1954_1 : c ∈ D := by exact s3
      have s8_7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((p x - p c) / (x - c) - (((k : ℝ) + 1) * c ^ k.toNat * v c + u c * 1)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeProductByRule.derivative_product_by_rule (D := D) hH1 (f := u) (Set.mapsTo_univ _ _) (g := v) (Set.mapsTo_univ _ _) (h := p) (Set.mapsTo_univ _ _) (c := c) (L := ((k : ℝ) + 1) * c ^ k.toNat) (M := (1 : ℝ)) s8_6 s8_5 s7)
      -- 8.8. instantiate x := c in line 8.2, from 3
      have s8_8 : u c = c ^ (k + 1).toNat := by exact (s8_2 c s3)
      -- 8.9. instantiate x := c in line 4, from 3
      have s8_9 : v c = c := by exact (s4 c s3)
      -- 8.10. mun:exponent-step a := c, m := k
      have s8_10 : c ^ (k + 1).toNat = c ^ k.toNat * c := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := c) (m := k) hK3)
      -- 8.11. calculation
      have r1967_1 : c ∈ D := by exact s3
      have s8_11 : ((k : ℝ) + 1) * c ^ k.toNat * v c + u c * 1 = ((k : ℝ) + 1 + 1) * c ^ (k + 1).toNat := by
        calc ((k : ℝ) + 1) * c ^ k.toNat * v c + u c * 1 = ((k : ℝ) + 1) * c ^ k.toNat * c + u c * 1 := congrArg (fun t : ℝ => ((k : ℝ) + 1) * c ^ k.toNat * t + u c * 1) s8_9
          _ = ((k : ℝ) + 1) * c ^ k.toNat * c + c ^ (k + 1).toNat * 1 := congrArg (fun t : ℝ => ((k : ℝ) + 1) * c ^ k.toNat * c + t * 1) s8_8
          _ = ((k : ℝ) + 1) * c ^ k.toNat * c + c ^ k.toNat * c * 1 := congrArg (fun t : ℝ => ((k : ℝ) + 1) * c ^ k.toNat * c + t * 1) s8_10
          _ = ((k : ℝ) + 1 + 1) * (c ^ k.toNat * c) := by
              refine (show ((k : ℝ) + 1) * c ^ k.toNat * c + c ^ k.toNat * c * 1 = ((k : ℝ) + 1 + 1) * (c ^ k.toNat * c) ↔ ((k : ℝ) + 1) * c ^ k.toNat * c + c ^ k.toNat * c = ((k : ℝ) + 1 + 1) * (c ^ k.toNat * c) by simp only [mul_one]).mpr ?_
              ring1
          _ = ((k : ℝ) + 1 + 1) * c ^ (k + 1).toNat := congrArg (fun t : ℝ => ((k : ℝ) + 1 + 1) * t) s8_10.symm
      -- 8.12. substitute ((k + 1)·c^k)·v(c) + u(c)·1 = ((k + 1) + 1)·c^(k + 1) (line 8.11) into line 8.7
      have s8_12 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((p x - p c) / (x - c) - ((k : ℝ) + 1 + 1) * c ^ (k + 1).toNat) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((p x - p c) / (x - c) - t) < ε)))) s8_11 s8_7
      exact_mod_cast s8_12
  -- 9. mun:nat-minus-one
  have s9 : 0 ≤ n - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := n) hH3)
  -- 10. algebra
  have s10 : n - 1 + 1 = n := by ring1
  -- 11. substitute (n − 1) + 1 = n (line 10) into H8
  have s11 : ∀ x ∈ D, h x = x ^ (n - 1 + 1).toNat := Eq.subst (motive := (fun t : ℤ => ∀ x ∈ D, h x = x ^ t.toNat)) s10.symm hH8
  -- 12. instantiate k := n − 1, p := h in line 8, from H2, 9, 11
  have s12 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - ((n : ℝ) - 1 + 1) * c ^ (n - 1).toNat) < ε)) := by exact_mod_cast (s8 (n - 1) s9 h (Set.mapsTo_univ _ _) s11)
  -- 13. substitute (n − 1) + 1 = n (line 10) into line 12
  have r1992_1 : 0 ≤ n - 1 := by exact s9
  have e_w : (n : ℝ) - 1 + 1 = (n : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s10; push_cast at hyp; linear_combination hyp
  exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - t * c ^ (n - 1).toNat) < ε)))) e_w s12

end Parley.Stdlib.Derivatives.DerivativePower
