module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Integrals
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Sums.FirstAndLast
public import Parley.Stdlib.Sums.StepEnds

/-! Written from corpus/stdlib/integrals.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Integrals.DivisionExists

theorem division_exists (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (δ : ℝ) (hH5 : δ > 0) :
    (∃ m : ℤ, 0 < m ∧ (∃ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) m : Set ℤ) (Set.Icc a b : Set ℝ) ∧ ((x 0 = a ∧ x m = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 m → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)))) := by
  -- 1. inequalities
  have s1 : δ ≠ 0 := ne_of_gt (by linarith only [hH5])
  -- 2. obtain n: thm:archimedean-natural x := (b − a)/δ, from 1
  obtain ⟨n, s2a, s2b⟩ := (Parley.Items.Stdlib.Numbers.thm_archimedean_natural (x := (b - a) / δ))
  -- 3. inequalities, from 2
  have s3 : n > 0 := by linarith only [s2a]
  set! h : ℝ := (b - a) / (n : ℝ) with hD4
  set! p : ℤ → ℝ := fun k : ℤ => a + (k : ℝ) * h with hD5
  -- 4. algebra, from D4
  have s4 : (n : ℝ) * h = b - a := by
    simp only [hD4] at ⊢
    push_cast at ⊢
    have hz1 : (n : ℝ) ≠ 0 := (by positivity); field
  -- 5. inequalities
  have r73_1 : δ ≠ 0 := by exact s1
  have s5 : (b - a) / δ < (n : ℝ) := by linarith only [s2b]
  -- 6. mun:less-scaled x := (b − a)/δ, y := n, c := δ, from H5, 5
  have s6 : δ * ((b - a) / δ) < δ * (n : ℝ) := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := (b - a) / δ) (y := (n : ℝ)) (c := δ) hH5)).mp s5
  -- 7. calculation
  have s7 : (n : ℝ) * h < (n : ℝ) * δ := by
    calc (n : ℝ) * h = b - a := s4
      _ = δ * ((b - a) / δ) := by have hz1 : δ ≠ 0 := s1; field
      _ < δ * (n : ℝ) := s6
      _ = (n : ℝ) * δ := by ring1
  -- 8. mun:less-scaled x := h, y := δ, c := n, from 3, 7
  have s8 : h < δ := ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := h) (y := δ) (c := (n : ℝ)) (by exact_mod_cast s3))).mpr s7
  -- 9. inequalities
  have s9 : 0 ≤ b - a := by linarith only [hH3]
  -- 10. mun:quotient-nonneg x := b − a, y := n, from D4, 3, 9
  have s10 : 0 ≤ h := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_nonneg (x := b - a) (y := (n : ℝ)) s9 (by exact_mod_cast s3))
  -- 11. proof
  have s11 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → a + (k : ℝ) * h ∈ (Set.Icc a b : Set ℝ) := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 11.1. mun:range-bounds, from K1
    have s11_1 : 0 ≤ k ∧ k ≤ n := ⟨by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (0 : ℤ)) (b := n) (k := k) hK1), by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := n) (k := k) hK1)⟩
    -- 11.2. mun:multiply-le-nonneg x := 0, y := k, c := h, from 10, 11.1
    have s11_2 : 0 * h ≤ (k : ℝ) * h := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := (0 : ℝ)) (y := (k : ℝ)) (c := h) (by exact_mod_cast s11_1.1) s10)
    -- 11.3. mun:multiply-le-nonneg x := k, y := n, c := h, from 10, 11.1
    have s11_3 : (k : ℝ) * h ≤ (n : ℝ) * h := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := (k : ℝ)) (y := (n : ℝ)) (c := h) (by exact_mod_cast s11_1.2) s10)
    -- 11.4. inequalities
    have s11_4 : a ≤ a + (k : ℝ) * h := by linarith only [s11_2]
    -- 11.5. substitute n·h = b − a (line 4) into line 11.3
    have s11_5 : (k : ℝ) * h ≤ b - a := Eq.subst (motive := (fun t : ℝ => (k : ℝ) * h ≤ t)) s4 s11_3
    -- 11.6. inequalities
    have s11_6 : a + (k : ℝ) * h ≤ b := by linarith only [s11_5]
    -- 11.7. def:interval x := a + k·h, from 11.4, 11.6
    exact ((Parley.Items.Stdlib.Calculus.def_interval (x := a + (k : ℝ) * h) (a := a) (b := b))).mpr ⟨⟨by trivial, s11_4⟩, s11_6⟩
  -- 12. proof
  have s12 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → p k ∈ (Set.Icc a b : Set ℝ) := by
    intro k hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 12.1. instantiate k := k in line 11, from K2
    have s12_1 : a + (k : ℝ) * h ∈ (Set.Icc a b : Set ℝ) := by exact (s11 k hK2)
    -- 12.2. D5, from K2
    have s12_2 : p k = a + (k : ℝ) * h := by simp (disch := omega) only [hD5]
    -- 12.3. substitute p(k) = a + k·h (line 12.2) into line 12.1
    exact Eq.subst (motive := (fun t : ℝ => t ∈ (Set.Icc a b : Set ℝ))) s12_2.symm s12_1
  -- 13. mun:function-into, from 12
  have s13 : Set.MapsTo p (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := p) (X := (Set.Icc (0 : ℤ) n : Set ℤ)) (Y := (Set.Icc a b : Set ℝ)) (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s12))
  -- 14. mun:first-and-last
  have s14a : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Stdlib.Sums.FirstAndLast.first_and_last (n := n) s2a).1
  have s14b : n ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Stdlib.Sums.FirstAndLast.first_and_last (n := n) s2a).2
  -- 15. calculation
  have r149_1 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) n := by exact s14a
  have s15 : p 0 = a := by
    calc p 0 = a + 0 * h := by simp (disch := omega) only [hD5]; push_cast; norm_num
      _ = a := by ring1
  -- 16. calculation
  have r155_1 : n ∈ Finset.Icc (0 : ℤ) n := by exact s14b
  have s16 : p n = b := by
    calc p n = a + (n : ℝ) * h := by simp (disch := omega) only [hD5]
      _ = a + (b - a) := congrArg (fun t : ℝ => a + t) s4
      _ = b := by ring1
  -- 17. proof
  have s17 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ p k - p (k - 1) ∧ p k - p (k - 1) < δ := by
    intro k hK3
    have hK3_bounds := Finset.mem_Icc.mp hK3
    -- 17.1. mun:step-ends, from K3
    have s17_1a : k ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Stdlib.Sums.StepEnds.step_ends (n := n) s2a (k := k) hK3).1
    have s17_1b : k - 1 ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Stdlib.Sums.StepEnds.step_ends (n := n) s2a (k := k) hK3).2
    -- 17.2. calculation
    have r169_1 : k ∈ Finset.Icc (0 : ℤ) n := by exact s17_1a
    have r169_2 : k - 1 ∈ Finset.Icc (0 : ℤ) n := by exact s17_1b
    have s17_2 : p k - p (k - 1) = h := by
      calc p k - p (k - 1) = a + (k : ℝ) * h - p (k - 1) := by simp (disch := omega) only [hD5]
        _ = a + (k : ℝ) * h - (a + ((k : ℝ) - 1) * h) := by simp (disch := omega) only [hD5]; push_cast; norm_num
        _ = h := by ring1
    -- 17.3. substitute p(k) − p(k − 1) = h (line 17.2) into line 10
    have r177_1 : k ∈ Finset.Icc (0 : ℤ) n := by exact s17_1a
    have r177_2 : k - 1 ∈ Finset.Icc (0 : ℤ) n := by exact s17_1b
    have s17_3 : 0 ≤ p k - p (k - 1) := Eq.subst (motive := (fun t : ℝ => 0 ≤ t)) s17_2.symm s10
    -- 17.4. substitute p(k) − p(k − 1) = h (line 17.2) into line 8
    have r182_1 : k ∈ Finset.Icc (0 : ℤ) n := by exact s17_1a
    have r182_2 : k - 1 ∈ Finset.Icc (0 : ℤ) n := by exact s17_1b
    have s17_4 : p k - p (k - 1) < δ := Eq.subst (motive := (fun t : ℝ => t < δ)) s17_2.symm s8
    -- 17.5. join 17.3, 17.4
    exact ⟨s17_3, s17_4⟩
  -- 18. D1 x := p, from 15, 16, 17
  have s18 : (p 0 = a ∧ p n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ p k - p (k - 1) ∧ p k - p (k - 1) < δ) := ⟨⟨s15, s16⟩, s17⟩
  -- 19. exhibit, from 13, 18
  exact ⟨n, s2a, p, s13, s18⟩

end Parley.Stdlib.Integrals.DivisionExists
