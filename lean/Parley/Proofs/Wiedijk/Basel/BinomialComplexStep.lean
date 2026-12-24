module

public import Counting
public import PowerTactics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.BinomialComplexStep

lemma binomial_complex_step (x : ℂ) (y : ℂ) (m : ℤ) (hH3 : 0 ≤ m) :
    (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ k.toNat : ℂ)) * (x + y) = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1) k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) := by
  set t : ℤ → ℂ := fun k : ℤ => (LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ k.toNat with hD1
  set p : ℤ → ℂ := fun k : ℤ => (LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat with hD2
  set q : ℤ → ℂ := fun k : ℤ => (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat with hD3
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. mun:function-into, from 1
  -- 3. proof
  -- what this block shows, Lean's types give
  -- 4. mun:function-into, from 3
  -- 5. proof
  -- what this block shows, Lean's types give
  -- 6. mun:function-into, from 5
  -- 7. mun:sum-complex a := 0, b := m
  -- 8. proof
  -- what this block shows, Lean's types give
  -- 9. proof
  have s9 : ∀ k : ℤ, k ∈ Finset.Icc 0 m → x * t k = (LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat := by
    intro k hJ
    have hJ_bounds := Finset.mem_Icc.mp hJ
    -- 9.1. D1, from J
    have r161_1 : 0 ≤ m - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m) (k := k) hJ)
    have s9_1 : t k = (LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ k.toNat := by simp (disch := omega) only [hD1]
    -- 9.2. algebra
    have s9_2 : m - k + 1 = m + 1 - k := by ring1
    -- 9.3. calculation
    have r168_1 : 0 ≤ m - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m) (k := k) hJ)
    have r168_2 : m - k + 1 = m + 1 - k := by exact s9_2
    have s9_3 : x ^ (m - k) * x = x ^ (m + 1 - k) := by
      calc x ^ (m - k) * x = x ^ (m - k + 1) := by (have h := (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := x) (m := m - k) r168_1); simp only [parley_zpow_toNat (n := m - k) (h := r168_1), parley_zpow_toNat (n := m - k + 1) (h := add_nonneg (r168_1) (by norm_num))] at h ⊢; exact_mod_cast h.symm)
        _ = x ^ (m + 1 - k) := by (have h := congrArg (fun u : ℤ => x ^ u) s9_2; push_cast at h ⊢; exact_mod_cast h)
    -- 9.4. calculation
    have r175_1 : 0 ≤ m - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m) (k := k) hJ)
    have r175_2 : m - k + 1 = m + 1 - k := by exact s9_2
    calc x * t k = x * ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ k.toNat) := congrArg (fun u : ℂ => x * u) s9_1
      _ = (LeanBridges.Counting.choose m k : ℂ) * (x ^ (m - k) * x) * y ^ k.toNat := by
          simp only [parley_zpow_toNat (n := m - k) (h := r175_1)]
          ring_nf
      _ = (LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat := congrArg (fun u : ℂ => (LeanBridges.Counting.choose m k : ℂ) * u * y ^ k.toNat) s9_3
  -- 10. inequalities
  have s10 : m < m + 1 := by linarith
  -- 11. def:C n := m, k := m + 1, from 10
  have s11 : (LeanBridges.Counting.choose m (m + 1) : ℤ) = 0 := by exact (Parley.Items.Stdlib.Counting.def_C_3 (n := m) hH3 (k := m + 1)) s10
  -- 12. algebra
  have s12 : m + 1 - (m + 1) = 0 := by ring1
  -- 13. calculation
  have r192_1 : m + 1 - (m + 1) = 0 := by exact s12
  have s13 : (LeanBridges.Counting.choose m (m + 1) : ℂ) * x ^ (m + 1 - (m + 1)) * y ^ (m + 1).toNat = 0 := by
    calc (LeanBridges.Counting.choose m (m + 1) : ℂ) * x ^ (m + 1 - (m + 1)) * y ^ (m + 1).toNat = (LeanBridges.Counting.choose m (m + 1) : ℂ) * x ^ 0 * y ^ (m + 1).toNat := by (have h := congrArg (fun u : ℤ => (LeanBridges.Counting.choose m (m + 1) : ℂ) * x ^ u * y ^ (m + 1).toNat) s12; push_cast at h ⊢; exact_mod_cast h)
      _ = 0 * x ^ 0 * y ^ (m + 1).toNat := by
          have e_w : (LeanBridges.Counting.choose m (m + 1) : ℂ) = 0 := by have h := congrArg (fun x : ℤ => (x : ℂ)) s11; push_cast at h ⊢; linear_combination h
          exact congrArg (fun u : ℂ => u * x ^ 0 * y ^ (m + 1).toNat) e_w
      _ = 0 := by ring1
  -- 14. mun:sum-extended-complex a := 0, n := m
  have r199_1 : m ≥ 0 := by exact hH3
  have r199_2 : m + 1 - (m + 1) = 0 := by exact s12
  have s14 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) + (LeanBridges.Counting.choose m (m + 1) : ℂ) * x ^ (m + 1 - (m + 1)) * y ^ (m + 1).toNat := by exact (Parley.Items.Stdlib.Sums.mun_sum_extended_complex (t := (fun k : ℤ => (LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat)) (a := (0 : ℤ)) (n := m) r199_1)
  -- 15. substitute C(m, m + 1)·x⁽ᵐ⁺¹⁾⁻⁽ᵐ⁺¹⁾·yᵐ⁺¹ = 0 (line 13) into line 14
  have s15 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) + 0 := Eq.subst (motive := (fun u : ℂ => (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) + u)) s13 s14
  -- 16. calculation
  have s16 : x * (∑ k ∈ Finset.Icc (0 : ℤ) m, (t k : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) := by
    calc x * (∑ k ∈ Finset.Icc (0 : ℤ) m, (t k : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (x * t k : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_scaled_complex (t := t) (a := (0 : ℤ)) (b := m) (c := x))
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => x * t k)) (u := (fun k : ℤ => (LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat)) (a := (0 : ℤ)) (b := m) s9)
  -- 17. substitute x·(Σ(k = 0 to m) t(k)) = Σ(k = 0 to m) C(m, k)·x⁽ᵐ⁺¹⁾⁻ᵏ·yᵏ (line 16) into line 15
  have s17 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) = x * (∑ k ∈ Finset.Icc (0 : ℤ) m, (t k : ℂ)) := by (have h := Eq.subst (motive := (fun u : ℂ => (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) = u + 0)) s16.symm s15; push_cast [add_zero] at h ⊢; exact_mod_cast h)
  -- 18. proof
  have s18 : ∀ k : ℤ, k ∈ Finset.Icc 0 (m + 1) → p k = (LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat := by
    intro k hJ
    have hJ_bounds := Finset.mem_Icc.mp hJ
    -- 18.1. D2, from J
    have r223_1 : 0 ≤ m + 1 - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m + 1) (k := k) hJ)
    simp (disch := omega) only [hD2]
  -- 19. calculation
  have s19 : x * (∑ k ∈ Finset.Icc (0 : ℤ) m, (t k : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (p k : ℂ)) := by
    calc x * (∑ k ∈ Finset.Icc (0 : ℤ) m, (t k : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) := s17.symm
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (p k : ℂ)) := by
          have hI : (∑ c ∈ Finset.Icc (0 : ℤ) (m + 1), (p c : ℂ)) = (∑ c ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose m c : ℂ) * x ^ (m + 1 - c) * y ^ c.toNat : ℂ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := p) (u := (fun k : ℤ => (LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat)) (a := (0 : ℤ)) (b := m + 1) s18))
          exact hI.symm
  -- 20. proof
  have s20 : ∀ k : ℤ, k ∈ Finset.Icc 0 m → y * t k = (LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ (k + 1).toNat := by
    intro k hJ
    have hJ_bounds := Finset.mem_Icc.mp hJ
    -- 20.1. D1, from J
    have r238_1 : 0 ≤ m - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m) (k := k) hJ)
    have s20_1 : t k = (LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ k.toNat := by simp (disch := omega) only [hD1]
    -- 20.2. mun:exponent-step a := y, m := k
    have s20_2 : y ^ (k + 1).toNat = y ^ k.toNat * y := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := y) (m := k) (le_trans (by norm_num) (Finset.mem_Icc.mp hJ).1))
    -- 20.3. calculation
    have r245_1 : 0 ≤ m - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m) (k := k) hJ)
    calc y * t k = y * ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ k.toNat) := congrArg (fun u : ℂ => y * u) s20_1
      _ = (LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * (y ^ k.toNat * y) := by
          simp only [parley_zpow_toNat (n := m - k) (h := r245_1)]
          ring_nf
      _ = (LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ (k + 1).toNat := congrArg (fun u : ℂ => (LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * u) s20_2.symm
  -- 21. proof
  -- what this block shows, Lean's types give
  -- 22. proof
  have s22 : ∀ k : ℤ, k ∈ Finset.Icc 1 (m + 1) → (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m - (k - 1)) * y ^ (k - 1 + 1) = (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat := by
    intro k hJ
    have hJ_bounds := Finset.mem_Icc.mp hJ
    -- 22.1. algebra
    have s22_1 : m - (k - 1) = m + 1 - k := by ring1
    -- 22.2. algebra
    have s22_2 : k - 1 + 1 = k := by ring1
    -- 22.3. calculation
    have r288_1 : 0 ≤ m + 1 - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (1 : ℤ)) (n := m + 1) (k := k) hJ)
    have r288_2 : m - (k - 1) = m + 1 - k := by exact s22_1
    have r288_3 : k - 1 + 1 = k := by exact s22_2
    calc (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m - (k - 1)) * y ^ (k - 1 + 1) = (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ (k - 1 + 1) := by (have h := congrArg (fun u : ℤ => (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ u * y ^ (k - 1 + 1)) s22_1; push_cast at h ⊢; exact_mod_cast h)
      _ = (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat := by (have h := congrArg (fun u : ℤ => (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ u) s22_2; simp only [parley_zpow_toNat (n := m + 1 - k) (h := r288_1), parley_zpow_toNat (n := k) (h := le_trans (by norm_num) (Finset.mem_Icc.mp hJ).1)] at h ⊢; exact_mod_cast h)
  -- 23. calculation
  have s23 : (LeanBridges.Counting.choose m (0 - 1 : ℤ) : ℤ) = 0 := by
    calc (LeanBridges.Counting.choose m (0 - 1 : ℤ) : ℤ) = (LeanBridges.Counting.choose m (-1 : ℤ) : ℤ) := by norm_num
      _ = 0 := by exact (Parley.Items.Stdlib.Counting.def_C_1 (n := m) hH3)
  -- 24. calculation
  have s24 : (LeanBridges.Counting.choose m (0 - 1 : ℤ) : ℂ) * x ^ (m + 1).toNat * y ^ 0 = 0 := by
    calc (LeanBridges.Counting.choose m (0 - 1 : ℤ) : ℂ) * x ^ (m + 1).toNat * y ^ 0 = 0 * x ^ (m + 1).toNat * y ^ 0 := by
          have e_w : (LeanBridges.Counting.choose m (0 - 1 : ℤ) : ℂ) = 0 := by have h := congrArg (fun x : ℤ => (x : ℂ)) s23; push_cast at h ⊢; linear_combination h
          exact congrArg (fun u : ℂ => u * x ^ (m + 1).toNat * y ^ 0) e_w
      _ = 0 := by ring1
  -- 25. mun:sum-first-complex n := m + 1
  have s25 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) = (LeanBridges.Counting.choose m (0 - 1 : ℤ) : ℂ) * x ^ (m + 1).toNat * y ^ 0 + (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) := by (have h := (Parley.Items.Stdlib.Sums.mun_sum_first_complex (t := (fun k : ℤ => (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat)) (n := m + 1) (add_nonneg (hH3) (by norm_num))); simp only [parley_zpow_toNat (n := m + 1) (h := add_nonneg (hH3) (by norm_num)), sub_zero, zero_add, Int.reduceToNat] at h ⊢; exact_mod_cast h)
  -- 26. substitute C(m, 0 − 1)·xᵐ⁺¹·y⁰ = 0 (line 24) into line 25
  have s26 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) = (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) := by (have h := Eq.subst (motive := (fun u : ℂ => (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) = u + (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)))) s24 s25; push_cast [zero_add] at h ⊢; exact_mod_cast h)
  -- 27. proof
  have s27 : ∀ k : ℤ, k ∈ Finset.Icc 0 (m + 1) → q k = (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat := by
    intro k hJ
    have hJ_bounds := Finset.mem_Icc.mp hJ
    -- 27.1. D3, from J
    have r316_1 : 0 ≤ m + 1 - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m + 1) (k := k) hJ)
    simp (disch := omega) only [hD3]
  -- 28. calculation
  have s28 : y * (∑ k ∈ Finset.Icc (0 : ℤ) m, (t k : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (q k : ℂ)) := by
    calc y * (∑ k ∈ Finset.Icc (0 : ℤ) m, (t k : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (y * t k : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_scaled_complex (t := t) (a := (0 : ℤ)) (b := m) (c := y))
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ (k + 1).toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => y * t k)) (u := (fun k : ℤ => (LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ (k + 1).toNat)) (a := (0 : ℤ)) (b := m) s20)
      _ = (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m - (k - 1)) * y ^ (k - 1 + 1) : ℂ)) := by (have h := (Parley.Items.Stdlib.Sums.mun_sum_shift_complex (t := (fun k : ℤ => (LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ (k + 1).toNat)) (a := (0 : ℤ)) (b := m) (c := (1 : ℤ))); have hb1 : ∀ k ∈ Finset.Icc (1 : ℤ) (m + 1), y ^ (k - 1 + 1) = y ^ ((k - 1 + 1)).toNat := fun k hk => parley_zpow_toNat (y) ((k - 1 + 1)) (by linarith [(Finset.mem_Icc.mp hk).1]); simp +contextual only [hb1, zero_add] at h ⊢; exact_mod_cast h)
      _ = (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m - (k - 1)) * y ^ (k - 1 + 1))) (u := (fun k : ℤ => (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat)) (a := (1 : ℤ)) (b := m + 1) s22)
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) := s26.symm
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (q k : ℂ)) := by
          have hI : (∑ c ∈ Finset.Icc (0 : ℤ) (m + 1), (q c : ℂ)) = (∑ c ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (c - 1) : ℂ) * x ^ (m + 1 - c) * y ^ c.toNat : ℂ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := q) (u := (fun k : ℤ => (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat)) (a := (0 : ℤ)) (b := m + 1) s27))
          exact hI.symm
  -- 29. proof
  have s29 : ∀ k : ℤ, k ∈ Finset.Icc 0 (m + 1) → p k + q k = (LeanBridges.Counting.choose (m + 1) k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat := by
    intro k hJ
    have hJ_bounds := Finset.mem_Icc.mp hJ
    -- 29.1. D2, from J
    have r337_1 : 0 ≤ m + 1 - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m + 1) (k := k) hJ)
    have s29_1 : p k = (LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat := by simp (disch := omega) only [hD2]
    -- 29.2. D3, from J
    have r341_1 : 0 ≤ m + 1 - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m + 1) (k := k) hJ)
    have s29_2 : q k = (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat := by simp (disch := omega) only [hD3]
    -- 29.3. thm:pascal n := m
    have s29_3 : (LeanBridges.Counting.choose m k : ℤ) + (LeanBridges.Counting.choose m (k - 1) : ℤ) = (LeanBridges.Counting.choose (m + 1) k : ℤ) := by exact (Parley.Items.Stdlib.Counting.thm_pascal (n := m) hH3 (k := k))
    -- 29.4. calculation
    have r348_1 : 0 ≤ m + 1 - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m + 1) (k := k) hJ)
    calc p k + q k = (LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat + q k := congrArg (fun u : ℂ => u + q k) s29_1
      _ = (LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat + (LeanBridges.Counting.choose m (k - 1) : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat := congrArg (fun u : ℂ => (LeanBridges.Counting.choose m k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat + u) s29_2
      _ = ((LeanBridges.Counting.choose m k : ℂ) + (LeanBridges.Counting.choose m (k - 1) : ℂ)) * x ^ (m + 1 - k) * y ^ k.toNat := by
          simp only [parley_zpow_toNat (n := m + 1 - k) (h := r348_1)]
          ring_nf
      _ = (LeanBridges.Counting.choose (m + 1) k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat := by
          have e_w : (LeanBridges.Counting.choose m k : ℂ) + (LeanBridges.Counting.choose m (k - 1) : ℂ) = (LeanBridges.Counting.choose (m + 1) k : ℂ) := by have h := congrArg (fun x : ℤ => (x : ℂ)) s29_3; push_cast at h ⊢; linear_combination h
          exact congrArg (fun u : ℂ => u * x ^ (m + 1 - k) * y ^ k.toNat) e_w
  -- 30. proof
  have s30 : ∀ k : ℤ, k ∈ Finset.Icc 0 m → t k = (LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ k.toNat := by
    intro k hJ
    have hJ_bounds := Finset.mem_Icc.mp hJ
    -- 30.1. D1, from J
    have r360_1 : 0 ≤ m - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m) (k := k) hJ)
    simp (disch := omega) only [hD1]
  -- 31. mun:sum-termwise-complex a := 0, b := m, from 30
  have s31 : (∑ k ∈ Finset.Icc (0 : ℤ) m, (t k : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ k.toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := t) (u := (fun k : ℤ => (LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ k.toNat)) (a := (0 : ℤ)) (b := m) s30)
  -- 32. calculation
  calc (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ k.toNat : ℂ)) * (x + y) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (t k : ℂ)) * (x + y) := congrArg (fun u : ℂ => u * (x + y)) s31.symm
    _ = x * (∑ k ∈ Finset.Icc (0 : ℤ) m, (t k : ℂ)) + y * (∑ k ∈ Finset.Icc (0 : ℤ) m, (t k : ℂ)) := by ring1
    _ = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (p k : ℂ)) + y * (∑ k ∈ Finset.Icc (0 : ℤ) m, (t k : ℂ)) := congrArg (fun u : ℂ => u + y * (∑ k ∈ Finset.Icc (0 : ℤ) m, (t k : ℂ))) s19
    _ = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (p k : ℂ)) + (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (q k : ℂ)) := congrArg (fun u : ℂ => (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (p k : ℂ)) + u) s28
    _ = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (p k + q k : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_add_complex (t := p) (u := q) (a := (0 : ℤ)) (b := m + 1)).symm
    _ = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1) k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => p k + q k)) (u := (fun k : ℤ => (LeanBridges.Counting.choose (m + 1) k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat)) (a := (0 : ℤ)) (b := m + 1) s29)

end Parley.Proofs.Wiedijk.Basel.BinomialComplexStep
