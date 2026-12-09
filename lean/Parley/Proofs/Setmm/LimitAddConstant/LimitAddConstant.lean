module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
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
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus

/-! Written from proofs/setmm/limit-add-constant.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.LimitAddConstant.LimitAddConstant

theorem limit_add_constant (x : ℤ → ℝ) (L : ℝ) (C : ℝ) (hH4 : Filter.Tendsto (fun n : ℤ => (x n : ℝ)) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun n : ℤ => (x n + C : ℝ)) Filter.atTop (nhds (L + C)) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n + C - (L + C)) < ε)) := by
    intro ε
    intro hA1
    -- 1. def:tends-to, from H4
    have s1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n - L) < ε)) := by exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := x) (L := L))).mp hH4
    -- 2. instantiate ε := ε in line 1, from A1
    have s2 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n - L) < ε) := by exact (s1 ε hA1)
    -- 3. obtain N from line 2
    obtain ⟨N, s3a, s3b⟩ := s2
    -- 4. proof
    have s4 : ∀ n : ℤ, 0 < n → n ≥ N → abs (x n + C - (L + C)) < ε := by
      intro n hK2
      intro hA2
      -- 4.1. instantiate n := n in line 3, from A2
      have s4_1 : abs (x n - L) < ε := by exact (s3b n hK2 hA2)
      -- 4.2. substitute
      have c1 : x n - L = x n + C - (L + C) := by ring1
      have row1 : abs (x n + C - (L + C)) < ε := Eq.subst (motive := (fun t : ℝ => abs t < ε)) c1 s4_1
      exact row1
    -- 5. exhibit, from 4
    exact ⟨N, s3a, s4⟩
  -- the suffices line. def:tends-to L := L + C, from G
  exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := (fun n : ℤ => x n + C)) (L := L + C))).mpr hG

end Parley.Proofs.Setmm.LimitAddConstant.LimitAddConstant
