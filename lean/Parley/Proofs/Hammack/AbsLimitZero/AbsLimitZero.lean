module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/hammack/abs-limit-zero.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.AbsLimitZero.AbsLimitZero

theorem abs_limit_zero (a : ℤ → ℝ) (hH2 : Filter.Tendsto (fun n : ℤ => (abs (a n) : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℤ => (a n : ℝ)) Filter.atTop (nhds 0) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n) < ε)) := by
    intro ε
    intro hA1
    -- 1. def:tends-to L := 0, from H2
    have s1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (abs (a n) - 0) < ε)) := by exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := (fun n : ℤ => abs (a n))) (L := (0 : ℝ)))).mp hH2
    -- 2. instantiate ε := ε in line 1, from A1, H1
    have s2 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (abs (a n)) < ε) := by simpa only [sub_zero] using (s1 ε hA1)
    -- 3. obtain N from line 2
    obtain ⟨N, s3a, s3b⟩ := s2
    -- 4. proof
    have s4 : ∀ n : ℤ, 0 < n → n ≥ N → abs (a n) < ε := by
      intro n hK2
      intro hA2
      -- 4.1. instantiate n := n in line 3, from A2
      have s4_1 : abs (abs (a n)) < ε := by exact (s3b n hK2 hA2)
      -- 4.2. membership, from H1
      -- 4.3. mun:abs-nonneg x := a(n), from 4.2
      have s4_3 : abs (a n) ≥ 0 := by
        have hI : abs (a n) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (a n : ℂ))))
        exact hI
      -- 4.4. mun:abs-real x := a(n), from 4.2
      -- 4.5. def:abs x := |a(n)|, from 4.3, 4.4
      have s4_5 : abs (abs (a n)) = abs (a n) := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := abs (a n))) s4_3
      -- 4.6. substitute ||a(n)|| = |a(n)| (line 4.5) into line 4.1
      exact Eq.subst (motive := (fun t : ℝ => t < ε)) s4_5 s4_1
    -- 5. exhibit, from 4
    exact ⟨N, s3a, s4⟩
  -- the suffices line. def:tends-to L := 0, from G, H1
  exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := a) (L := (0 : ℝ)))).mpr (by simpa only [sub_zero] using hG)

end Parley.Proofs.Hammack.AbsLimitZero.AbsLimitZero
