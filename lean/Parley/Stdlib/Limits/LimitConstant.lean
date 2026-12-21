module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.PuncturedIntervalMember

/-! Written from corpus/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Limits.LimitConstant

theorem limit_constant (A : Set ℝ) (hH1 : A ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f A (Set.univ : Set ℝ)) (a : ℝ) (C : ℝ) (r : ℝ) (hH6 : r > 0) (hH7 : (Set.Ioo (a - r) (a + r) : Set ℝ) \ ({a} : Set ℝ) ⊆ A) (hH8 : ∀ x ∈ A, f x = C) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - C) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - C) < ε)) := by
    intro ε
    intro hA1
    -- 1. substitute
    have s1 : (Set.Ioo (a - r) (a + r) : Set ℝ) \ ({a} : Set ℝ) ⊆ A := by
      have c1 : A = A := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := A) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (a - r) (a + r) : Set ℝ) \ ({a} : Set ℝ) ⊆ A := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (a - r) (a + r) : Set ℝ) \ ({a} : Set ℝ) ⊆ t)) c1 hH7
      exact row1
    -- 2. proof
    have s2 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < r → abs (f x - C) < ε := by
      intro x
      intro hA2
      -- 2.1. mun:punctured-interval-member δ := r, from A2
      have s2_1 : x ∈ (Set.Ioo (a - r) (a + r) : Set ℝ) \ ({a} : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalMember.punctured_interval_member (x := x) (a := a) (δ := r) hA2)
      -- 2.2. mun:in-subset, from H7, 2.1
      have s2_2 : x ∈ A := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (a - r) (a + r) : Set ℝ) \ ({a} : Set ℝ)) (Y := A) (u := x) hH7 s2_1)
      -- 2.3. instantiate x := x in H8, from 2.2
      have s2_3 : f x = C := by exact (hH8 x s2_2)
      -- 2.4. algebra, from 2.3
      have s2_4 : f x - C = 0 := by linear_combination s2_3
      -- 2.5. calculation
      calc abs (f x - C) = abs 0 := congrArg (fun t : ℝ => abs t) s2_4
        _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
        _ < ε := hA1
    -- 3. exhibit, from H6, 1, 2
    exact ⟨r, ⟨⟨hH6, s1⟩, s2⟩⟩
  -- the suffices line. def:limit L := C, from G
  exact hG

end Parley.Stdlib.Limits.LimitConstant
