module

public import Functions
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums

/-! Written from corpus/stdlib/divisibility.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Divisibility.SquareTimesDistinctPrimes

theorem square_times_distinct_primes (n : ℤ) (hH1 : 0 < n) :
    (∃ Y ∈ 𝒫 {p ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime p.toNat ∧ p ∣ n}, ∃ s : ℤ, 0 < s ∧ n = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2) := by
  -- 1. mun:product-empty X := ℕ
  have s1 : (∏ᶠ y ∈ (∅ : Set ℤ), (y : ℤ)) = 1 := by
    have hI : (∏ᶠ x ∈ (∅ : Set ℤ), (x : ℤ)) = 1 := by exact ((Parley.Items.Stdlib.Sums.mun_product_empty (X := {n : ℤ | 0 < n}) (t := (fun y : ℤ => y))))
    exact hI
  -- 2. calculation
  have s2 : 1 = (∏ᶠ y ∈ (∅ : Set ℤ), (y : ℤ)) * 1 ^ 2 := by
    calc (1 : ℤ) = 1 * 1 ^ 2 := by norm_num
      _ = (∏ᶠ y ∈ (∅ : Set ℤ), (y : ℤ)) * 1 ^ 2 := congrArg (fun t : ℤ => t * 1 ^ 2) s1.symm
  -- 3. mun:empty-subset
  have s3 : ∅ ⊆ {p ∈ (Set.Icc (1 : ℤ) (1 : ℤ) : Set ℤ) | Nat.Prime p.toNat ∧ p ∣ (1 : ℤ)} := by exact (Parley.Items.Stdlib.Sets.mun_empty_subset (X := {p ∈ (Set.Icc (1 : ℤ) (1 : ℤ) : Set ℤ) | Nat.Prime p.toNat ∧ p ∣ (1 : ℤ)}))
  -- 4. exhibit, from 2, 3
  have s4 : ∃ Y ∈ 𝒫 {p ∈ (Set.Icc (1 : ℤ) (1 : ℤ) : Set ℤ) | Nat.Prime p.toNat ∧ p ∣ (1 : ℤ)}, ∃ s : ℤ, 0 < s ∧ 1 = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2 := ⟨(∅ : Set ℤ), s3, (1 : ℤ), by norm_num, s2⟩
  -- 5. induction on N starting at 1
  have s5 : ∀ N : ℤ, 0 < N → (∀ m : ℤ, 0 < m → m ≤ N → (∃ Y ∈ 𝒫 {p ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime p.toNat ∧ p ∣ m}, ∃ s : ℤ, 0 < s ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2)) := by
    intro N h_N
    replace h_N : 1 ≤ N := by omega
    induction N, h_N using LeanBridges.Functions.le_induction with
    | base =>
      intro m hK1
      intro hC1
      -- 5.1. inequalities, from K1
      have s5_1 : 1 ≤ m := by linarith only [hK1]
      -- 5.2. antisymmetry, from C1, 5.1
      have s5_2 : m = 1 := le_antisymm hC1 s5_1
      -- 5.3. substitute m = 1 (line 5.2) into line 4
      exact Eq.subst (motive := (fun t : ℤ => ∃ Y ∈ 𝒫 {p ∈ (Set.Icc (1 : ℤ) t : Set ℤ) | Nat.Prime p.toNat ∧ p ∣ t}, ∃ s : ℤ, 0 < s ∧ t = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2)) s5_2.symm s4
    | succ N hK2 hIH =>
      intro m hK3
      intro hC2
      -- 5.4. mun:le-cases, from K3
      have s5_4 : 1 < m ∨ 1 = m := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := (1 : ℤ)) (y := m))).mp hK3
      -- 5.5. cases, from 5.4
      rcases s5_4 with hC3 | hC6
      · skip
        -- 5.5.1. obtain p: thm:prime-factor, from C3
        obtain ⟨p, s5_5_1a, s5_5_1b⟩ := (Parley.Items.Stdlib.Divisibility.thm_prime_factor (m := m) hK3 hC3)
        -- 5.5.2. obtain k: def:divides, from 5.5.1
        obtain ⟨k, s5_5_2⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := p) (n := m))).mp s5_5_1b.2
        -- 5.5.3. inequalities, from K3
        have s5_5_3 : m > 0 := by linarith only [hK3]
        -- 5.5.4. substitute m = p·k (line 5.5.2) into line 5.5.3
        have s5_5_4 : p * k > 0 := Eq.subst (motive := (fun t : ℤ => t > 0)) s5_5_2 s5_5_3
        -- 5.5.5. mun:factor-positive a := p, b := k, from 5.5.4
        have r1082_1 : p ≥ 0 := by linarith only [s5_5_1a]
        have s5_5_5 : k > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_factor_positive (a := p) (b := k) r1082_1 s5_5_4)
        -- 5.5.6. mun:pos-int-nat, from 5.5.5
        have s5_5_6 : 0 < k := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := k) s5_5_5)
        -- 5.5.7. def:prime, from 5.5.1
        have s5_5_7 : p > 1 := by exact (((Parley.Items.Stdlib.Divisibility.def_prime (p := p) s5_5_1a)).mp s5_5_1b.1).1
        -- 5.5.8. mun:less-scaled, from 5.5.5, 5.5.7
        have s5_5_8 : k * 1 < k * p := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := (1 : ℤ)) (y := p) (c := k) s5_5_5)).mp s5_5_7
        -- 5.5.9. calculation
        have s5_5_9 : k < p * k := by
          calc k = k * 1 := by
                refine (show k = k * 1 ↔ k = k by simp only [mul_one]).mpr ?_
                ring1
            _ < k * p := s5_5_8
            _ = p * k := by ring1
        -- 5.5.10. calculation
        have s5_5_10 : k < m := by
          calc k < p * k := s5_5_9
            _ = m := s5_5_2.symm
        -- 5.5.11. mun:integer-step, from 5.5.10
        have s5_5_11 : k + 1 ≤ m := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := k) (n := m) s5_5_10)
        -- 5.5.12. transitivity, from 5.5.11, C2
        have s5_5_12 : k + 1 ≤ N + 1 := by exact le_trans s5_5_11 hC2
        -- 5.5.13. inequalities
        have s5_5_13 : k ≤ N := by linarith only [s5_5_12]
        -- 5.5.14. instantiate m := k in IH, from 5.5.6, 5.5.13
        have s5_5_14 : ∃ Y ∈ 𝒫 {q ∈ (Set.Icc (1 : ℤ) k : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ k}, ∃ s : ℤ, 0 < s ∧ k = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2 := by exact (hIH k s5_5_6 s5_5_13)
        -- 5.5.15. obtain Y, s from line 5.5.14
        obtain ⟨Y, s5_5_15a, s, s5_5_15b, s5_5_15c⟩ := s5_5_14
        -- 5.5.16. mun:divides-le, from 5.5.1
        have s5_5_16 : p ≤ m := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_le (e := p) s5_5_1a (m := m) hK3 s5_5_1b.2)
        -- 5.5.17. def:range, from 5.5.16
        have s5_5_17 : p ∈ Finset.Icc (1 : ℤ) m := ((Parley.Items.Stdlib.Sums.def_range (k := p) (n := m))).mpr ⟨s5_5_1a, s5_5_16⟩
        -- 5.5.18. def:set-builder u := p, from 5.5.1, 5.5.17
        have s5_5_18 : p ∈ {q ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ m} := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun q : ℤ => Nat.Prime q.toNat ∧ q ∣ m)) (X := (Set.Icc (1 : ℤ) m : Set ℤ)) (u := p))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s5_5_17, s5_5_1b.1, s5_5_1b.2⟩
        -- 5.5.19. inequalities
        have s5_5_19 : k ≤ m := by linarith only [s5_5_10]
        -- 5.5.20. algebra, from 5.5.2
        have s5_5_20 : m = k * p := by linear_combination s5_5_2
        -- 5.5.21. def:divides d := k, n := m, from 5.5.20
        have s5_5_21 : k ∣ m := ((Parley.Items.Stdlib.Divisibility.def_divides (d := k) (n := m))).mpr ⟨p, s5_5_20⟩
        -- 5.5.22. proof
        have s5_5_22 : ∀ u ∈ Y, u ∈ {q ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ m} := by
          intro u hK4
          -- 5.5.22.1. mun:in-subset, from K4, 5.5.15
          have s5_5_22_1 : u ∈ {q ∈ (Set.Icc (1 : ℤ) k : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ k} := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := Y) (Y := {q ∈ (Set.Icc (1 : ℤ) k : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ k}) (u := u) s5_5_15a hK4)
          -- 5.5.22.2. def:set-builder, from 5.5.22.1
          have s5_5_22_2 : u ∈ Finset.Icc (1 : ℤ) k ∧ Nat.Prime u.toNat ∧ u ∣ k := ⟨by
            have hI : u ∈ Finset.Icc (1 : ℤ) k := by (have hyp := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun q : ℤ => Nat.Prime q.toNat ∧ q ∣ k)) (X := (Set.Icc (1 : ℤ) k : Set ℤ)) (u := u))).mp s5_5_22_1).1); simp only [Finset.mem_Icc]; exact hyp)
            exact hI, ⟨((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun q : ℤ => Nat.Prime q.toNat ∧ q ∣ k)) (X := (Set.Icc (1 : ℤ) k : Set ℤ)) (u := u))).mp s5_5_22_1).2).1, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun q : ℤ => Nat.Prime q.toNat ∧ q ∣ k)) (X := (Set.Icc (1 : ℤ) k : Set ℤ)) (u := u))).mp s5_5_22_1).2).2⟩⟩
          -- 5.5.22.3. mun:range-within, from 5.5.19
          have s5_5_22_3 : (Set.Icc (1 : ℤ) k : Set ℤ) ⊆ (Set.Icc (1 : ℤ) m : Set ℤ) := by exact (Parley.Items.Stdlib.Sums.mun_range_within (a := (1 : ℤ)) (k := k) (n := m) s5_5_19)
          -- 5.5.22.4. mun:in-subset, from 5.5.22.2, 5.5.22.3
          have s5_5_22_4 : u ∈ Finset.Icc (1 : ℤ) m := by
            have hI : u ∈ Finset.Icc (1 : ℤ) m := by (have hyp := ((Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := (Set.Icc (1 : ℤ) m : Set ℤ)) (u := u) s5_5_22_3 (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s5_5_22_2.1))); simp only [Finset.mem_Icc]; exact hyp)
            exact hI
          -- 5.5.22.5. mun:divides-transitive e := k, from 5.5.21, 5.5.22.2
          have s5_5_22_5 : u ∣ m := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_transitive (d := u) (e := k) (n := m) s5_5_22_2.2.2 s5_5_21)
          -- 5.5.22.6. join 5.5.22.2, 5.5.22.5
          have s5_5_22_6 : Nat.Prime u.toNat ∧ u ∣ m := ⟨s5_5_22_2.2.1, s5_5_22_5⟩
          -- 5.5.22.7. def:set-builder, from 5.5.22.4, 5.5.22.6
          exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun q : ℤ => Nat.Prime q.toNat ∧ q ∣ m)) (X := (Set.Icc (1 : ℤ) m : Set ℤ)) (u := u))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s5_5_22_4, s5_5_22_6.1, s5_5_22_6.2⟩
        -- 5.5.23. def:subset, from 5.5.22
        have s5_5_23 : Y ⊆ {q ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ m} := ((Parley.Items.Stdlib.Sets.def_subset (X := Y) (Y := {q ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ m}))).mpr s5_5_22
        -- 5.5.24. mun:set-builder-subset
        have s5_5_24 : {q ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ m} ⊆ (Set.Icc (1 : ℤ) m : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun q : ℤ => Nat.Prime q.toNat ∧ q ∣ m)) (X := (Set.Icc (1 : ℤ) m : Set ℤ)))
        -- 5.5.25. mun:subset-transitive, from 5.5.23, 5.5.24
        have s5_5_25 : Y ⊆ (Set.Icc (1 : ℤ) m : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := Y) (Y := {q ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ m}) (Z := (Set.Icc (1 : ℤ) m : Set ℤ)) s5_5_23 s5_5_24)
        -- 5.5.26. mun:range-finite
        have s5_5_26 : (Set.Icc (1 : ℤ) m : Set ℤ).Finite := by exact (Parley.Items.Stdlib.Sums.mun_range_finite (a := (1 : ℤ)) (b := m))
        -- 5.5.27. mun:range-in-integers
        have s5_5_27 : (Set.Icc (1 : ℤ) m : Set ℤ) ⊆ (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Sums.mun_range_in_integers (a := (1 : ℤ)) (b := m))
        -- 5.5.28. mun:finite-part, from 5.5.25, 5.5.26
        have s5_5_28 : Y.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) m : Set ℤ)) (Y := Y) s5_5_26 s5_5_25)
        -- 5.5.29. axi:excluded-middle P := p ∈ Y
        have s5_5_29 : p ∈ Y ∨ ¬ p ∈ Y := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := p ∈ Y))
        -- 5.5.30. cases, from 5.5.29
        rcases s5_5_29 with hC4 | hC5
        · skip
          -- 5.5.30.1. mun:difference-subset
          have s5_5_30_1 : Y \ ({p} : Set ℤ) ⊆ Y := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := Y) (Y := ({p} : Set ℤ)))
          -- 5.5.30.2. mun:subset-transitive, from 5.5.23, 5.5.30.1
          have s5_5_30_2 : Y \ ({p} : Set ℤ) ⊆ {q ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ m} := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := Y \ ({p} : Set ℤ)) (Y := Y) (Z := {q ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ m}) s5_5_30_1 s5_5_23)
          -- 5.5.30.3. mun:subset-transitive, from 5.5.25, 5.5.30.1
          have s5_5_30_3 : Y \ ({p} : Set ℤ) ⊆ (Set.Icc (1 : ℤ) m : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := Y \ ({p} : Set ℤ)) (Y := Y) (Z := (Set.Icc (1 : ℤ) m : Set ℤ)) s5_5_30_1 s5_5_25)
          -- 5.5.30.4. mun:finite-part, from 5.5.28, 5.5.30.1
          have s5_5_30_4 : (Y \ ({p} : Set ℤ)).Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := Y) (Y := Y \ ({p} : Set ℤ)) s5_5_28 s5_5_30_1)
          -- 5.5.30.5. mun:not-in-difference
          have s5_5_30_5 : ¬ p ∈ Y \ ({p} : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_not_in_difference (X := Y) (a := p))
          -- 5.5.30.6. mun:remove-and-restore, from C4
          have s5_5_30_6 : Y \ ({p} : Set ℤ) ∪ ({p} : Set ℤ) = Y := by exact (Parley.Items.Stdlib.Sets.mun_remove_and_restore (Y := Y) (a := p) hC4)
          -- 5.5.30.7. mun:product-add-one X := {1, …, m}, from 5.5.17, 5.5.30.3, 5.5.30.4, 5.5.30.5
          have s5_5_30_7 : (∏ᶠ y ∈ (Y \ ({p} : Set ℤ) ∪ ({p} : Set ℤ)), (y : ℤ)) = (∏ᶠ y ∈ (Y \ ({p} : Set ℤ)), (y : ℤ)) * p := by
            have hI : (∏ᶠ x ∈ (Y \ ({p} : Set ℤ) ∪ ({p} : Set ℤ)), (x : ℤ)) = (∏ᶠ x ∈ (Y \ ({p} : Set ℤ)), (x : ℤ)) * p := by exact ((Parley.Items.Stdlib.Sums.mun_product_add_one (t := (fun y : ℤ => y)) (X := (Set.Icc (1 : ℤ) m : Set ℤ)) (Y := Y \ ({p} : Set ℤ)) (a := p) s5_5_30_3 s5_5_30_4 (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s5_5_17) s5_5_30_5))
            exact hI
          -- 5.5.30.8. substitute (Y ∖ {p}) ∪ {p} = Y (line 5.5.30.6) into line 5.5.30.7
          have s5_5_30_8 : (∏ᶠ y ∈ Y, (y : ℤ)) = (∏ᶠ y ∈ (Y \ ({p} : Set ℤ)), (y : ℤ)) * p := Eq.subst (motive := (fun t : Set ℤ => (∏ᶠ y ∈ t, (y : ℤ)) = (∏ᶠ y ∈ (Y \ ({p} : Set ℤ)), (y : ℤ)) * p)) s5_5_30_6 s5_5_30_7
          -- 5.5.30.9. mun:subset-transitive, from 5.5.27, 5.5.30.3
          have s5_5_30_9 : Y \ ({p} : Set ℤ) ⊆ (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := Y \ ({p} : Set ℤ)) (Y := (Set.Icc (1 : ℤ) m : Set ℤ)) (Z := (Set.univ : Set ℤ)) s5_5_30_3 s5_5_27)
          -- 5.5.30.10. calculation
          have s5_5_30_10 : m = (∏ᶠ y ∈ (Y \ ({p} : Set ℤ)), (y : ℤ)) * (p * s) ^ 2 := by
            calc m = p * k := s5_5_2
              _ = p * ((∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2) := congrArg (fun t : ℤ => p * t) s5_5_15c
              _ = p * ((∏ᶠ y ∈ (Y \ ({p} : Set ℤ)), (y : ℤ)) * p * s ^ 2) := congrArg (fun t : ℤ => p * (t * s ^ 2)) s5_5_30_8
              _ = (∏ᶠ y ∈ (Y \ ({p} : Set ℤ)), (y : ℤ)) * (p * s) ^ 2 := by ring1
          -- 5.5.30.11. exhibit, from 5.5.30.2, 5.5.30.10
          exact ⟨Y \ ({p} : Set ℤ), s5_5_30_2, p * s, mul_pos (s5_5_1a) (s5_5_15b), s5_5_30_10⟩
        · skip
          -- 5.5.30.12. mun:singleton-subset, from 5.5.18
          have s5_5_30_12 : ({p} : Set ℤ) ⊆ {q ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ m} := by exact (Parley.Items.Stdlib.Sets.mun_singleton_subset (X := {q ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ m}) (a := p) s5_5_18)
          -- 5.5.30.13. mun:union-subset, from 5.5.23, 5.5.30.12
          have s5_5_30_13 : Y ∪ ({p} : Set ℤ) ⊆ {q ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ m} := by exact (Parley.Items.Stdlib.Sets.mun_union_subset (X := Y) (Y := ({p} : Set ℤ)) (Z := {q ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ m}) s5_5_23 s5_5_30_12)
          -- 5.5.30.14. mun:product-add-one X := {1, …, m}, from C5, 5.5.17, 5.5.25, 5.5.28
          have s5_5_30_14 : (∏ᶠ y ∈ (Y ∪ ({p} : Set ℤ)), (y : ℤ)) = (∏ᶠ y ∈ Y, (y : ℤ)) * p := by
            have hI : (∏ᶠ x ∈ (Y ∪ ({p} : Set ℤ)), (x : ℤ)) = (∏ᶠ x ∈ Y, (x : ℤ)) * p := by exact ((Parley.Items.Stdlib.Sums.mun_product_add_one (t := (fun y : ℤ => y)) (X := (Set.Icc (1 : ℤ) m : Set ℤ)) (Y := Y) (a := p) s5_5_25 s5_5_28 (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s5_5_17) hC5))
            exact hI
          -- 5.5.30.15. mun:subset-transitive, from 5.5.25, 5.5.27
          have s5_5_30_15 : Y ⊆ (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := Y) (Y := (Set.Icc (1 : ℤ) m : Set ℤ)) (Z := (Set.univ : Set ℤ)) s5_5_25 s5_5_27)
          -- 5.5.30.16. calculation
          have s5_5_30_16 : m = (∏ᶠ y ∈ (Y ∪ ({p} : Set ℤ)), (y : ℤ)) * s ^ 2 := by
            calc m = p * k := s5_5_2
              _ = p * ((∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2) := congrArg (fun t : ℤ => p * t) s5_5_15c
              _ = (∏ᶠ y ∈ Y, (y : ℤ)) * p * s ^ 2 := by ring1
              _ = (∏ᶠ y ∈ (Y ∪ ({p} : Set ℤ)), (y : ℤ)) * s ^ 2 := congrArg (fun t : ℤ => t * s ^ 2) s5_5_30_14.symm
          -- 5.5.30.17. exhibit, from 5.5.30.13, 5.5.30.16
          exact ⟨Y ∪ ({p} : Set ℤ), s5_5_30_13, s, s5_5_15b, s5_5_30_16⟩
      · skip
        -- 5.5.31. substitute 1 = m (C6) into line 4
        exact Eq.subst (motive := (fun t : ℤ => ∃ Y ∈ 𝒫 {p ∈ (Set.Icc (1 : ℤ) t : Set ℤ) | Nat.Prime p.toNat ∧ p ∣ t}, ∃ s : ℤ, 0 < s ∧ t = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2)) hC6 s4
  -- 6. instantiate N := n, m := n in line 5
  have r1267_1 : n ≤ n := by linarith
  exact (s5 n hH1 n hH1 r1267_1)

end Parley.Stdlib.Divisibility.SquareTimesDistinctPrimes
