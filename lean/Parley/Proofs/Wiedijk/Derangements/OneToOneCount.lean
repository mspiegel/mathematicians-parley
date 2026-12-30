module

public import Counting
public import Functions
public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.OneToOneCount

lemma one_to_one_count {α : Type*} [Nonempty α] (A : Set α) (hH2 : A.Finite) :
    ({σ ∈ LeanBridges.Functions.functions_from A A | Set.MapsTo σ A A ∧ Set.InjOn σ A}.ncard : ℤ) = (LeanBridges.Counting.factorial (A.ncard : ℤ) : ℤ) := by
  have hD1_kind : 0 ≤ (A.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := A) hH2)
  set! n : ℤ := (A.ncard : ℤ) with hD1
  have hD1_pos := hD1_kind
  set! r : ℤ → ℤ := fun k : ℤ => n - k with hD2
  -- 1. proof
  have s1 : ∀ k : ℤ, k ∈ Finset.Icc 0 (n - 1) → r k ∈ Finset.Icc (1 : ℤ) n := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 1.1. inequalities, from K1
    have s1_1 : 1 ≤ n - k := by linarith only [(Finset.mem_Icc.mp hK1).2]
    -- 1.2. inequalities, from K1
    have s1_2 : n - k ≤ n := by linarith only [(Finset.mem_Icc.mp hK1).1]
    -- 1.3. def:range-between, from 1.1, 1.2
    have s1_3 : n - k ∈ Finset.Icc (1 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range_between (k := n - k) (a := (1 : ℤ)) (b := n))).mpr ⟨s1_1, s1_2⟩
    -- 1.4. D2, from K1
    have s1_4 : r k = n - k := by simp (disch := omega) only [hD2]
    -- 1.5. substitute r(k) = n − k (line 1.4) into line 1.3
    exact Eq.subst (motive := (fun t : ℤ => t ∈ Finset.Icc (1 : ℤ) n)) s1_4.symm s1_3
  -- 2. mun:function-into, from 1
  have s2 : Set.MapsTo r (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.Icc (1 : ℤ) n : Set ℤ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := r) (X := (Set.Icc (0 : ℤ) (n - 1) : Set ℤ)) (Y := (Set.Icc (1 : ℤ) n : Set ℤ)) (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s1))
  -- 3. proof
  have s3 : ∀ s : ℤ, s ∈ Finset.Icc 0 (n - 1) → (∀ t : ℤ, t ∈ Finset.Icc 0 (n - 1) → r s = r t → s = t) := by
    intro s hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    intro t hK3
    have hK3_bounds := Finset.mem_Icc.mp hK3
    intro hA1
    -- 3.1. calculation
    have r1003_1 : s ∈ Finset.Icc (0 : ℤ) (n - 1) := by exact hK2
    have r1003_2 : t ∈ Finset.Icc (0 : ℤ) (n - 1) := by exact hK3
    have s3_1 : n - s = n - t := by
      calc n - s = r s := by simp (disch := omega) only [hD2]
        _ = r t := hA1
        _ = n - t := by simp (disch := omega) only [hD2]
    -- 3.2. algebra, from 3.1
    linear_combination (-1) * s3_1
  -- 4. def:one-to-one, from 2, 3
  have s4 : Set.MapsTo r (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.Icc (1 : ℤ) n : Set ℤ) ∧ Set.InjOn r (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) := ((Parley.Items.Stdlib.Functions.def_one_to_one (X := (Set.Icc (0 : ℤ) (n - 1) : Set ℤ)) (Y := (Set.Icc (1 : ℤ) n : Set ℤ)) (f := r) s2)).mpr ⟨s2, by simpa only [Finset.mem_Icc, Set.mem_Icc] using s3⟩
  -- 5. proof
  have s5 : ∀ y : ℤ, y ∈ Finset.Icc 1 n → (∃ x : ℤ, x ∈ Finset.Icc 0 (n - 1) ∧ y = r x) := by
    intro y hK4
    have hK4_bounds := Finset.mem_Icc.mp hK4
    -- 5.1. inequalities, from K4
    have s5_1 : 0 ≤ n - y := by linarith only [(Finset.mem_Icc.mp hK4).2]
    -- 5.2. inequalities, from K4
    have s5_2 : n - y ≤ n - 1 := by linarith only [(Finset.mem_Icc.mp hK4).1]
    -- 5.3. def:range-between, from 5.1, 5.2
    have s5_3 : n - y ∈ Finset.Icc (0 : ℤ) (n - 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := n - y) (a := (0 : ℤ)) (b := n - 1))).mpr ⟨s5_1, s5_2⟩
    -- 5.4. calculation
    have r1030_1 : n - y ∈ Finset.Icc (0 : ℤ) (n - 1) := by exact s5_3
    have s5_4 : y = r (n - y) := by
      calc y = n - (n - y) := by ring1
        _ = r (n - y) := by simp (disch := omega) only [hD2]
    -- 5.5. exhibit, from 5.3, 5.4
    exact ⟨n - y, s5_3, s5_4⟩
  -- 6. def:onto, from 2, 5
  have s6 : Set.MapsTo r (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.Icc (1 : ℤ) n : Set ℤ) ∧ Set.SurjOn r (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.Icc (1 : ℤ) n : Set ℤ) := ((Parley.Items.Stdlib.Functions.def_onto (X := (Set.Icc (0 : ℤ) (n - 1) : Set ℤ)) (Y := (Set.Icc (1 : ℤ) n : Set ℤ)) (f := r) s2)).mpr ⟨s2, by simpa only [Finset.mem_Icc, Set.mem_Icc] using s5⟩
  -- 7. def:one-to-one-onto, from 4, 6
  have s7 : Set.MapsTo r (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.Icc (1 : ℤ) n : Set ℤ) ∧ Set.InjOn r (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) ∧ Set.SurjOn r (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.Icc (1 : ℤ) n : Set ℤ) := ((Parley.Items.Stdlib.Functions.def_one_to_one_onto (X := (Set.Icc (0 : ℤ) (n - 1) : Set ℤ)) (Y := (Set.Icc (1 : ℤ) n : Set ℤ)) (f := r) s4.1)).mpr ⟨s4, s6⟩
  -- 8. mun:range-finite
  have s8 : (Set.Icc (0 : ℤ) (n - 1) : Set ℤ).Finite := by exact (Parley.Items.Stdlib.Sums.mun_range_finite (a := (0 : ℤ)) (b := n - 1))
  -- 9. membership
  -- 10. mun:product-reindex t := (z ∈ {1, …, n} ↦ z), g := r, from D2, 7, 8
  have s10 : (∏ z ∈ Finset.Icc (1 : ℤ) n, (z : ℤ)) = (∏ k ∈ Finset.Icc (0 : ℤ) (n - 1), (n - k : ℤ)) := by
    have hI : (∏ a ∈ Finset.Icc (1 : ℤ) n, (a : ℤ)) = (∏ y ∈ Finset.Icc (0 : ℤ) (n - 1), (r y : ℤ)) := by (have hyp := ((Parley.Items.Stdlib.Sums.mun_product_reindex (t := (fun z : ℤ => z)) (Y := (Set.Icc (0 : ℤ) (n - 1) : Set ℤ)) (Z := (Set.Icc (1 : ℤ) n : Set ℤ)) (g := r) s8 s7)); simp only [LeanBridges.Sums.finprod_Icc] at hyp; exact hyp)
    exact hI
  -- 11. thm:count-one-to-one X := A, Y := A, from D1, H2
  have r1055_1 : (A.ncard : ℤ) ≤ (A.ncard : ℤ) := by linarith only [hD1]
  have s11 : ({σ ∈ LeanBridges.Functions.functions_from A A | Set.MapsTo σ A A ∧ Set.InjOn σ A}.ncard : ℤ) = (∏ k ∈ Finset.Icc (0 : ℤ) (n - 1), (n - k : ℤ)) := by exact (Parley.Items.Stdlib.Counting.thm_count_one_to_one (X := A) (Y := A) hH2 hH2 r1055_1)
  -- 12. calculation
  calc ({σ ∈ LeanBridges.Functions.functions_from A A | Set.MapsTo σ A A ∧ Set.InjOn σ A}.ncard : ℤ) = (∏ k ∈ Finset.Icc (0 : ℤ) (n - 1), (n - k : ℤ)) := s11
    _ = (∏ z ∈ Finset.Icc (1 : ℤ) n, (z : ℤ)) := s10.symm
    _ = (LeanBridges.Counting.factorial n : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_product (n := n) hD1_pos).symm
    _ = (LeanBridges.Counting.factorial (A.ncard : ℤ) : ℤ) := by simp (disch := omega) only [hD1]

end Parley.Proofs.Wiedijk.Derangements.OneToOneCount
