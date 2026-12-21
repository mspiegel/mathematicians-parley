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
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.PuncturedIntervalMember
public import Parley.Stdlib.Limits.PuncturedIntervalShrinks

/-! Written from corpus/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Limits.LimitIdentity

theorem limit_identity (A : Set ℝ) (hH1 : A ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f A (Set.univ : Set ℝ)) (a : ℝ) (r : ℝ) (hH5 : r > 0) (hH6 : (Set.Ioo (a - r) (a + r) : Set ℝ) \ ({a} : Set ℝ) ⊆ A) (hH7 : ∀ x ∈ A, f x = x) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - a) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - a) < ε)) := by
    intro ε
    intro hA1
    set m : ℝ := min r ε with hD2
    -- 1. mun:lt-min z := 0, x := r, y := ε, from A1, D2, H5
    have s1 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := r) (y := ε))).mpr ⟨hH5, hA1⟩
    -- 2. mun:punctured-interval-shrinks D := A, p := r, q := ε, from D2, H6
    have s2 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ A := by
      simp only [hD2] at ⊢
      push_cast at ⊢
      (have h := (Parley.Stdlib.Limits.PuncturedIntervalShrinks.punctured_interval_shrinks (D := A) (a := a) (p := r) (q := ε) hH6); push_cast at h; exact h)
    -- 3. substitute
    have s3 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ A := by
      have c1 : A = A := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := A) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ A := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ t)) c1 s2
      exact row1
    -- 4. proof
    have s4 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < m → abs (f x - a) < ε := by
      intro x
      intro hA2
      -- 4.1. mun:lt-min z := |x − a|, x := r, y := ε, from A2, D2
      have s4_1a : abs (x - a) < r := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := r) (y := ε))).mp hA2.2).1
      have s4_1b : abs (x - a) < ε := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := r) (y := ε))).mp hA2.2).2
      -- 4.2. mun:punctured-interval-member δ := r, from A2, 4.1
      have s4_2 : x ∈ (Set.Ioo (a - r) (a + r) : Set ℝ) \ ({a} : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalMember.punctured_interval_member (x := x) (a := a) (δ := r) ⟨hA2.1, s4_1a⟩)
      -- 4.3. mun:in-subset, from H6, 4.2
      have s4_3 : x ∈ A := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (a - r) (a + r) : Set ℝ) \ ({a} : Set ℝ)) (Y := A) (u := x) hH6 s4_2)
      -- 4.4. instantiate x := x in H7, from 4.3
      have s4_4 : f x = x := by exact (hH7 x s4_3)
      -- 4.5. substitute
      have c1 : x = f x := congrArg (fun t : ℝ => t) s4_4.symm
      have row1 : abs (f x - a) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - a) < ε)) c1 s4_1b
      exact row1
    -- 5. exhibit, from 1, 3, 4
    exact ⟨m, ⟨⟨s1, s3⟩, s4⟩⟩
  -- the suffices line. def:limit L := a, from G
  exact hG

end Parley.Stdlib.Limits.LimitIdentity
