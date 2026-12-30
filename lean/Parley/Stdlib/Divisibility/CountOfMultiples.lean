module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Counting.CardBijection

/-! Written from corpus/stdlib/divisibility.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Divisibility.CountOfMultiples

theorem count_of_multiples (x : ℤ) (hH1 : 0 ≤ x) (d : ℤ) (hH2 : 0 < d) :
    ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m}.ncard : ℤ) = ⌊(x : ℝ) / (d : ℝ)⌋ := by
  set! q : ℤ := ⌊(x : ℝ) / (d : ℝ)⌋ with hD3
  -- 1. mun:quotient-nonneg, from H1, H2
  have s1 : (x : ℝ) / (d : ℝ) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_nonneg (x := (x : ℝ)) (y := (d : ℝ)) (by exact_mod_cast hH1) (by exact_mod_cast hH2))
  -- 2. mun:floor-above x := x/d, from D3
  have s2 : (x : ℝ) / (d : ℝ) < (q : ℝ) + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_floor_above (x := (x : ℝ) / (d : ℝ)))
  -- 3. transitivity, from 1, 2
  have s3 : 0 < q + 1 := by exact_mod_cast lt_of_le_of_lt s1 s2
  -- 4. mun:integer-step m := 0, n := q + 1, from 3
  have s4 : 0 + 1 ≤ q + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := (0 : ℤ)) (n := q + 1) s3)
  -- 5. inequalities
  have s5 : 0 ≤ q := by linarith only [(show 1 ≤ q + 1 by simpa only [zero_add] using s4)]
  -- 6. mun:nat0-as-int, from 5
  have s6 : 0 ≤ q := by
    have hI : 0 ≤ q := by (have hyp := (((Parley.Items.Stdlib.Numbers.mun_nat0_as_int (n := q))).mpr ⟨⟨_, rfl⟩, s5⟩); simp only [Int.cast_id, exists_eq_right] at hyp; exact hyp)
    exact hI
  set! g : ℤ → ℤ := fun j : ℤ => d * j with hD4
  -- 7. proof
  have s7 : ∀ j : ℤ, j ∈ Finset.Icc 1 q → g j ∈ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m} := by
    intro j hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 7.1. def:range, from K1
    have s7_1 : 0 < j ∧ j ≤ q := ⟨by exact (((Parley.Items.Stdlib.Sums.def_range (k := j) (n := q))).mp hK1).1, by exact (((Parley.Items.Stdlib.Sums.def_range (k := j) (n := q))).mp hK1).2⟩
    -- 7.2. calculation
    have s7_2 : (j : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
      calc (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast s7_1.2
        _ ≤ (x : ℝ) / (d : ℝ) := by exact (Parley.Items.Stdlib.Numbers.mun_floor_below (x := (x : ℝ) / (d : ℝ)))
    -- 7.3. calculation
    have s7_3 : d * j ≤ x := by
      rify
      calc (d : ℝ) * (j : ℝ) ≤ (d : ℝ) * ((x : ℝ) / (d : ℝ)) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := (j : ℝ)) (y := (x : ℝ) / (d : ℝ)) (c := (d : ℝ)) s7_2 (by exact_mod_cast hH2))
        _ = (x : ℝ) := by have hz1 : (d : ℝ) ≠ 0 := (by positivity); field
    -- 7.4. def:range, from 7.3
    have s7_4 : d * j ∈ Finset.Icc (1 : ℤ) x := ((Parley.Items.Stdlib.Sums.def_range (k := d * j) (n := x))).mpr ⟨mul_pos (hH2) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hK1).1), s7_3⟩
    -- 7.5. def:divides n := d·j, k := j
    have s7_5 : d ∣ d * j := ((Parley.Items.Stdlib.Divisibility.def_divides (d := d) (n := d * j))).mpr ⟨j, rfl⟩
    -- 7.6. def:set-builder u := d·j, from 7.4, 7.5
    have s7_6 : d * j ∈ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m} := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => d ∣ m)) (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (u := d * j))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s7_4, s7_5⟩
    -- 7.7. substitute d·j = g(j) (D4) into line 7.6
    have r905_1 : j ∈ Finset.Icc (1 : ℤ) q := by exact hK1
    exact Eq.subst (motive := (fun t : ℤ => t ∈ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m})) (show d * j = g j by simp only [hD4]) s7_6
  -- 8. mun:function-into E := g, from 7
  have s8 : Set.MapsTo g (Set.Icc (1 : ℤ) q : Set ℤ) {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m} := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := (Set.Icc (1 : ℤ) q : Set ℤ)) (Y := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m}) (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s7))
  -- 9. proof
  have s9 : ∀ s : ℤ, s ∈ Finset.Icc 1 q → (∀ t : ℤ, t ∈ Finset.Icc 1 q → g s = g t → s = t) := by
    intro s hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    intro t hK3
    have hK3_bounds := Finset.mem_Icc.mp hK3
    intro hK4
    -- 9.1. D4, from K2
    have s9_1 : g s = d * s := by simp (disch := omega) only [hD4]
    -- 9.2. D4, from K3
    have s9_2 : g t = d * t := by simp (disch := omega) only [hD4]
    -- 9.3. calculation
    have s9_3 : d * s = d * t := by
      calc d * s = g s := s9_1.symm
        _ = g t := hK4
        _ = d * t := s9_2
    -- 9.4. algebra, from 9.3
    have s9_4 : s * d = t * d := by linear_combination s9_3
    -- 9.5. mun:multiply-cancel, from H2, 9.4
    exact (Parley.Items.Stdlib.Numbers.mun_multiply_cancel (a := s) (b := t) (c := d) s9_4 hH2.ne')
  -- 10. def:one-to-one, from 8, 9
  have s10 : Set.MapsTo g (Set.Icc (1 : ℤ) q : Set ℤ) {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m} ∧ Set.InjOn g (Set.Icc (1 : ℤ) q : Set ℤ) := ((Parley.Items.Stdlib.Functions.def_one_to_one (X := (Set.Icc (1 : ℤ) q : Set ℤ)) (Y := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m}) (f := g) s8)).mpr ⟨s8, by simpa only [Finset.mem_Icc, Set.mem_Icc] using s9⟩
  -- 11. proof
  have s11 : ∀ y ∈ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m}, ∃ j : ℤ, j ∈ Finset.Icc 1 q ∧ y = g j := by
    intro y hK5
    -- 11.1. def:set-builder, from K5
    have s11_1 : y ∈ Finset.Icc (1 : ℤ) x ∧ d ∣ y := ⟨by
      have hI : y ∈ Finset.Icc (1 : ℤ) x := by (have hyp := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => d ∣ m)) (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (u := y))).mp hK5).1); simp only [Finset.mem_Icc]; exact hyp)
      exact hI, by
      have hI : d ∣ y := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => d ∣ m)) (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (u := y))).mp hK5).2)
      exact hI⟩
    -- 11.2. def:range, from 11.1
    have s11_2 : 0 < y ∧ y ≤ x := ⟨by exact (((Parley.Items.Stdlib.Sums.def_range (k := y) (n := x))).mp s11_1.1).1, by exact (((Parley.Items.Stdlib.Sums.def_range (k := y) (n := x))).mp s11_1.1).2⟩
    -- 11.3. obtain k: def:divides n := y, from 11.1
    obtain ⟨k, s11_3⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := d) (n := y))).mp s11_1.2
    -- 11.4. algebra, from 11.3
    have s11_4 : (k : ℚ) = (y : ℚ) / (d : ℚ) := by
      have s11_3_w : (y : ℚ) = (d : ℚ) * (k : ℚ) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s11_3; push_cast at hyp; linear_combination hyp
      have hz1 : (d : ℚ) ≠ 0 := (by positivity); linear_combination (norm := (field)) ((-1) / (((d : ℚ)))) * s11_3_w
    -- 11.5. mun:quotient-positive, from H2, 11.2
    have s11_5 : (y : ℚ) / (d : ℚ) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := (y : ℚ)) (y := (d : ℚ)) (by exact_mod_cast s11_2.1) (by exact_mod_cast hH2))
    -- 11.6. substitute y/d = k (line 11.4) into line 11.5
    have s11_6 : 0 < k := by (have hyp := Eq.subst (motive := (fun t : ℚ => t > 0)) s11_4.symm s11_5; push_cast at hyp ⊢; exact_mod_cast hyp)
    -- 11.7. mun:pos-int-nat, from 11.6
    have s11_7 : 0 < k := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := k) s11_6)
    -- 11.8. mun:divide-le, from H2, 11.2
    have s11_8 : (y : ℝ) / (d : ℝ) ≤ (x : ℝ) / (d : ℝ) := by exact (Parley.Items.Stdlib.Numbers.mun_divide_le (x := (y : ℝ)) (y := (x : ℝ)) (c := (d : ℝ)) (by exact_mod_cast s11_2.2) (by exact_mod_cast hH2))
    -- 11.9. substitute y/d = k (line 11.4) into line 11.8
    have s11_9 : (k : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
      have e_w : (y : ℝ) / (d : ℝ) = (k : ℝ) := by have hyp := congrArg (fun x : ℚ => (x : ℝ)) s11_4.symm; push_cast at hyp; linear_combination hyp
      exact Eq.subst (motive := (fun t : ℝ => t ≤ (x : ℝ) / (d : ℝ))) e_w s11_8
    -- 11.10. transitivity, from 11.9, 2
    have s11_10 : k < q + 1 := by exact_mod_cast lt_of_le_of_lt s11_9 s2
    -- 11.11. mun:integer-step, from 11.10
    have s11_11 : k + 1 ≤ q + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := k) (n := q + 1) s11_10)
    -- 11.12. inequalities
    have s11_12 : k ≤ q := by linarith only [s11_11]
    -- 11.13. def:range, from 11.7, 11.12
    have s11_13 : k ∈ Finset.Icc (1 : ℤ) q := ((Parley.Items.Stdlib.Sums.def_range (k := k) (n := q))).mpr ⟨s11_7, s11_12⟩
    -- 11.14. D4, from 11.13
    have s11_14 : g k = d * k := by simp (disch := omega) only [hD4]
    -- 11.15. transitivity, from 11.3, 11.14
    have r988_1 : k ∈ Finset.Icc (1 : ℤ) q := by exact s11_13
    have s11_15 : y = g k := by exact Eq.trans s11_3 s11_14.symm
    -- 11.16. exhibit, from 11.13, 11.15
    exact ⟨k, s11_13, s11_15⟩
  -- 12. def:onto, from 8, 11
  have s12 : Set.MapsTo g (Set.Icc (1 : ℤ) q : Set ℤ) {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m} ∧ Set.SurjOn g (Set.Icc (1 : ℤ) q : Set ℤ) {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m} := ((Parley.Items.Stdlib.Functions.def_onto (X := (Set.Icc (1 : ℤ) q : Set ℤ)) (Y := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m}) (f := g) s8)).mpr ⟨s8, by simpa only [Finset.mem_Icc, Set.mem_Icc] using s11⟩
  -- 13. def:one-to-one-onto, from 10, 12
  have s13 : Set.MapsTo g (Set.Icc (1 : ℤ) q : Set ℤ) {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m} ∧ Set.InjOn g (Set.Icc (1 : ℤ) q : Set ℤ) ∧ Set.SurjOn g (Set.Icc (1 : ℤ) q : Set ℤ) {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m} := ((Parley.Items.Stdlib.Functions.def_one_to_one_onto (X := (Set.Icc (1 : ℤ) q : Set ℤ)) (Y := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m}) (f := g) s10.1)).mpr ⟨s10, s12⟩
  -- 14. def:bijection, from 13
  have s14 : ∃ g : ℤ → ℤ, Set.BijOn g (Set.Icc (1 : ℤ) q : Set ℤ) {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m} := by exact (Parley.Items.Stdlib.Functions.def_bijection (X := (Set.Icc (1 : ℤ) q : Set ℤ)) (Y := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m}) (f := g) s13)
  -- 15. mun:range-size, from 6
  have s15 : ((Set.Icc (1 : ℤ) q : Set ℤ).ncard : ℤ) = q := by exact (Parley.Items.Stdlib.Counting.mun_range_size (n := q) s6)
  -- 16. mun:card-bijection X := {1, …, q}, from 6, 14, 15
  have s16 : ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m}.ncard : ℤ) = q := by rw [Set.ncard_def, (Parley.Stdlib.Counting.CardBijection.card_bijection (X := (Set.Icc (1 : ℤ) q : Set ℤ)) (Y := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m}) (m := q) s6 (by (have hyp := congrArg Int.toNat (s15); rw [Int.toNat_natCast] at hyp; rw [← Set.Finite.cast_ncard_eq ((Set.finite_Icc _ _ : ((Set.Icc (1 : ℤ) q : Set ℤ) : Set ℤ).Finite)), hyp])) s14), ENat.toNat_coe, Int.toNat_of_nonneg s6]
  -- 17. substitute q = ⌊x/d⌋ (D3) into line 16
  exact Eq.subst (motive := (fun t : ℤ => ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m}.ncard : ℤ) = t)) hD3 s16

end Parley.Stdlib.Divisibility.CountOfMultiples
