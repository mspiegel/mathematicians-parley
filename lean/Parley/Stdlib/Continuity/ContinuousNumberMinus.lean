module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ContinuousNumberMinus

theorem continuous_number_minus (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (k : ℝ) (hH5 : D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)))) (hH6 : ∀ x ∈ D, g x = k - f x) :
    (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)))) := by
  -- 1. mun:function-domain, from H3
  have s1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 2. mun:subset-self
  have s2 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 3. substitute
  have s3 : D ⊆ D := by
    have c1 : D = D := congrArg (fun t : Set ℝ => t) s1.symm
    have row1 : D ⊆ D := Eq.subst (motive := (fun t : Set ℝ => D ⊆ t)) c1 s2
    exact row1
  -- 4. D2, from H5
  have s4 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)) := hH5.2
  -- 5. proof
  have s5 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 5.1. instantiate ε := ε in line 4, from K3
    have s5_1 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε) := by exact ((s4 c hK1) ε hK3)
    -- 5.2. obtain p from line 5.1
    obtain ⟨p, ⟨s5_2a, s5_2b⟩⟩ := s5_1
    -- 5.3. proof
    have s5_3 : ∀ x ∈ D, abs (x - c) < p → abs (g x - g c) < ε := by
      intro x hK4
      intro hK5
      -- 5.3.1. instantiate x := x in line 5.2, from K4, K5
      have s5_3_1 : abs (f x - f c) < ε := by exact (s5_2b x hK4 hK5)
      -- 5.3.2. instantiate x := x in H6, from K4
      have s5_3_2 : g x = k - f x := by exact (hH6 x hK4)
      -- 5.3.3. instantiate x := c in H6, from K1
      have s5_3_3 : g c = k - f c := by exact (hH6 c hK1)
      -- 5.3.4. algebra
      have s5_3_4 : k - f x - (k - f c) = -(f x - f c) := by ring1
      -- 5.3.5. mun:abs-negative x := f(x) − f(c)
      have s5_3_5 : abs (-(f x - f c)) = abs (f x - f c) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_negative (x := f x - f c))
      -- 5.3.6. calculation
      calc abs (g x - g c) = abs (k - f x - g c) := congrArg (fun t : ℝ => abs (t - g c)) s5_3_2
        _ = abs (k - f x - (k - f c)) := congrArg (fun t : ℝ => abs (k - f x - t)) s5_3_3
        _ = abs (-(f x - f c)) := congrArg (fun t : ℝ => abs t) s5_3_4
        _ = abs (f x - f c) := s5_3_5
        _ < ε := s5_3_1
    -- 5.4. exhibit, from 5.2, 5.3
    exact ⟨p, ⟨s5_2a, s5_3⟩⟩
  -- 6. D2 f := g, from 3, 5
  exact ⟨s3, s5⟩

end Parley.Stdlib.Continuity.ContinuousNumberMinus
