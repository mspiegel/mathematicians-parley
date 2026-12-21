module

public import Functions
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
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
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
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
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Continuity.ProductClose

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ContinuousPower

theorem continuous_power (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (n : ℤ) (hH2 : 0 ≤ n) :
    (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ a ∈ D, abs (a - c) < δ → abs ((fun x : ℝ => x ^ n.toNat) a - (fun x : ℝ => x ^ n.toNat) c) < ε)))) := by
  -- 1. mun:in-subset, from H1
  have s1 : ∀ x ∈ D, True := by intro x h_x; (trivial)
  -- 2. proof
  have s2 : ∀ x ∈ D, True := by
    intro x hK1
    -- 2.1. membership, from 1
    exact trivial
  -- 3. mun:function-into, from 2
  have s3 : Set.MapsTo (fun x : ℝ => x ^ n.toNat) D (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := (fun x : ℝ => x ^ n.toNat)) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 4. mun:function-domain Y := ℝ, from 3
  have s4 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := (fun x : ℝ => x ^ n.toNat)) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 5. mun:subset-self
  have s5 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 6. substitute
  have s6 : D ⊆ D := by
    have c1 : D = D := congrArg (fun t : Set ℝ => t) s4.symm
    have row1 : D ⊆ D := Eq.subst (motive := (fun t : Set ℝ => D ⊆ t)) c1 s5
    exact row1
  -- 7. induction on k starting at 0
  have s7 : ∀ k : ℤ, 0 ≤ k → (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (x ^ k.toNat - c ^ k.toNat) < ε))) := by
    intro k h_k
    replace h_k : 0 ≤ k := by omega
    induction k, h_k using LeanBridges.Functions.le_induction with
    | base =>
      -- 7.1. proof
      have s7_1 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (x ^ 0 - c ^ 0) < ε)) := by
        intro c hK2
        intro ε
        intro hK4
        -- 7.1.1. proof
        have s7_1_1 : ∀ x ∈ D, abs (x - c) < 1 → abs (x ^ 0 - c ^ 0) < ε := by
          intro x hK5
          intro hK6
          -- 7.1.1.1. mun:in-subset, from H1, K5
          -- 7.1.1.2. mun:in-subset, from H1, K2
          -- 7.1.1.3. algebra, from 7.1.1.1, 7.1.1.2
          have s7_1_1_3 : x ^ 0 - c ^ 0 = 0 := by ring1
          -- 7.1.1.4. calculation
          have s7_1_1_4 : abs (x ^ 0 - c ^ 0) = 0 := by
            calc abs (x ^ 0 - c ^ 0) = abs 0 := congrArg (fun t : ℝ => abs t) s7_1_1_3
              _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
          -- 7.1.1.5. transitivity, from 7.1.1.4, K4
          exact Eq.trans_lt s7_1_1_4 hK4
        -- 7.1.2. exhibit, from 7.1.1
        exact ⟨(1 : ℝ), ⟨by norm_num, s7_1_1⟩⟩
      simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s7_1
    | succ k hK7 hIH =>
      -- 7.2. proof
      intro c hK8
      intro ε
      intro hK10
      -- 7.2.1. mun:in-subset, from H1, K8
      -- 7.2.2. thm:product-close a := c^k, b := c, from K10, 7.2.1
      have s7_2_2 : ∃ η : ℝ, η > 0 ∧ (∀ u : ℝ, ∀ v : ℝ, abs (u - c ^ k.toNat) < η ∧ abs (v - c) < η → abs (u * v - c ^ k.toNat * c) < ε) := by exact (Parley.Stdlib.Continuity.ProductClose.product_close (a := c ^ k.toNat) (b := c) (ε := ε) hK10)
      -- 7.2.3. obtain r from line 7.2.2
      obtain ⟨r, ⟨s7_2_3a, s7_2_3b⟩⟩ := s7_2_2
      -- 7.2.4. restate 7.2.3
      have s7_2_4 : ∀ u : ℝ, ∀ v : ℝ, abs (u - c ^ k.toNat) < r ∧ abs (v - c) < r → abs (u * v - c ^ k.toNat * c) < ε := by exact s7_2_3b
      -- 7.2.5. instantiate c := c, ε := r in IH, from K8, 7.2.3
      have s7_2_5 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (x ^ k.toNat - c ^ k.toNat) < r) := by exact (hIH c hK8 r s7_2_3a)
      -- 7.2.6. obtain p from line 7.2.5
      obtain ⟨p, ⟨s7_2_6a, s7_2_6b⟩⟩ := s7_2_5
      set m : ℝ := min p r with hD3
      -- 7.2.7. mun:lt-min z := 0, x := p, y := r, from D3, 7.2.3, 7.2.6
      have s7_2_7 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := r))).mpr ⟨s7_2_6a, s7_2_3a⟩
      -- 7.2.8. proof
      have s7_2_8 : ∀ x ∈ D, abs (x - c) < m → abs (x ^ (k + 1).toNat - c ^ (k + 1).toNat) < ε := by
        intro x hK11
        intro hK12
        -- 7.2.8.1. mun:in-subset, from H1, K11
        -- 7.2.8.2. mun:lt-min z := |x − c|, x := p, y := r, from D3, K12, 7.2.1, 7.2.8.1
        have s7_2_8_2a : abs (x - c) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := r))).mp hK12).1
        have s7_2_8_2b : abs (x - c) < r := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := r))).mp hK12).2
        -- 7.2.8.3. instantiate x := x in line 7.2.6, from K11, 7.2.8.2
        have s7_2_8_3 : abs (x ^ k.toNat - c ^ k.toNat) < r := by exact (s7_2_6b x hK11 s7_2_8_2a)
        -- 7.2.8.4. instantiate u := x^k, v := x in line 7.2.4, from 7.2.8.1, 7.2.8.2, 7.2.8.3
        have s7_2_8_4 : abs (x ^ k.toNat * x - c ^ k.toNat * c) < ε := by exact (s7_2_4 (x ^ k.toNat) x ⟨s7_2_8_3, s7_2_8_2b⟩)
        -- 7.2.8.5. mun:exponent-step a := x, m := k, from 7.2.8.1
        have s7_2_8_5 : x ^ (k + 1).toNat = x ^ k.toNat * x := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := x) (m := k) hK7)
        -- 7.2.8.6. mun:exponent-step a := c, m := k, from 7.2.1
        have s7_2_8_6 : c ^ (k + 1).toNat = c ^ k.toNat * c := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := c) (m := k) hK7)
        -- 7.2.8.7. substitute
        have c1 : x ^ k.toNat * x = x ^ (k + 1).toNat := congrArg (fun t : ℝ => t) s7_2_8_5.symm
        have row1 : abs (x ^ (k + 1).toNat - c ^ k.toNat * c) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - c ^ k.toNat * c) < ε)) c1 s7_2_8_4
        have c2 : c ^ k.toNat * c = c ^ (k + 1).toNat := congrArg (fun t : ℝ => t) s7_2_8_6.symm
        have row2 : abs (x ^ (k + 1).toNat - c ^ (k + 1).toNat) < ε := Eq.subst (motive := (fun t : ℝ => abs (x ^ (k + 1).toNat - t) < ε)) c2 row1
        exact row2
      -- 7.2.9. exhibit, from 7.2.7, 7.2.8
      exact ⟨m, ⟨s7_2_7, s7_2_8⟩⟩
  -- 8. instantiate k := n in line 7, from H2
  have s8 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (x ^ n.toNat - c ^ n.toNat) < ε)) := by intro c h_c; exact (s7 n hH2 c h_c)
  -- 9. D2 f := (the function h on D with h(x) = x^n), from 6, 8
  exact ⟨s6, s8⟩

end Parley.Stdlib.Continuity.ContinuousPower
