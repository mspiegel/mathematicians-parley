module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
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

/-! Written from proofs/hammack/sum-of-limits.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.SumOfLimits.SumOfLimits

theorem sum_of_limits (a : ℤ → ℝ) (b : ℤ → ℝ) (L : ℝ) (M : ℝ) (hH5 : Filter.Tendsto (fun n : ℤ => (a n : ℝ)) Filter.atTop (nhds L)) (hH6 : Filter.Tendsto (fun n : ℤ => (b n : ℝ)) Filter.atTop (nhds M)) :
    Filter.Tendsto (fun n : ℤ => (a n + b n : ℝ)) Filter.atTop (nhds (L + M)) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n + b n - (L + M)) < ε)) := by
    intro ε
    intro hA1
    -- 1. inequalities
    have s1 : ε / 2 > 0 := by linarith only [hA1]
    -- 2. def:tends-to, from H5
    have s2 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε)) := by exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := a) (L := L))).mp hH5
    -- 3. def:tends-to x := b, L := M, from H6
    have s3 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (b n - M) < ε)) := by exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := b) (L := M))).mp hH6
    -- 4. instantiate ε := ε/2 in line 2, from 1
    have s4 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε / 2) := by exact (s2 (ε / 2) s1)
    -- 5. instantiate ε := ε/2 in line 3, from 1
    have s5 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (b n - M) < ε / 2) := by exact (s3 (ε / 2) s1)
    -- 6. obtain P from line 4
    obtain ⟨P, s6a, s6b⟩ := s4
    -- 7. obtain Q from line 5
    obtain ⟨Q, s7a, s7b⟩ := s5
    -- 8. inequalities, from 7
    have s8 : Q > 0 := by linarith only [s7a]
    -- 9. inequalities
    have s9 : P + Q ≥ P := by linarith only [s8]
    -- 10. inequalities, from 6
    have s10 : P > 0 := by linarith only [s6a]
    -- 11. inequalities
    have s11 : P + Q ≥ Q := by linarith only [s10]
    -- 12. proof
    have s12 : ∀ n : ℤ, 0 < n → n ≥ P + Q → abs (a n + b n - (L + M)) < ε := by
      intro n hK2
      intro hA2
      -- 12.1. transitivity, from A2, 9
      have s12_1 : n ≥ P := by exact le_trans s9 hA2
      -- 12.2. transitivity, from A2, 11
      have s12_2 : n ≥ Q := by exact le_trans s11 hA2
      -- 12.3. instantiate n := n in line 6, from 12.1
      have s12_3 : abs (a n - L) < ε / 2 := by exact (s6b n hK2 s12_1)
      -- 12.4. instantiate n := n in line 7, from 12.2
      have s12_4 : abs (b n - M) < ε / 2 := by exact (s7b n hK2 s12_2)
      -- 12.5. mun:abs-difference-lt x := a(n), c := L, δ := ε/2, from 12.3
      have s12_5 : L - ε / 2 < a n ∧ a n < L + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := a n) (c := L) (δ := ε / 2))).mp s12_3).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := a n) (c := L) (δ := ε / 2))).mp s12_3).2⟩
      -- 12.6. mun:abs-difference-lt x := b(n), c := M, δ := ε/2, from 12.4
      have s12_6 : M - ε / 2 < b n ∧ b n < M + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := b n) (c := M) (δ := ε / 2))).mp s12_4).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := b n) (c := M) (δ := ε / 2))).mp s12_4).2⟩
      -- 12.7. inequalities, from 12.5, 12.6
      have s12_7 : L + M - ε < a n + b n := by linarith only [s12_5.1, s12_6.1]
      -- 12.8. inequalities, from 12.5, 12.6
      have s12_8 : a n + b n < L + M + ε := by linarith only [s12_5.2, s12_6.2]
      -- 12.9. join 12.7, 12.8
      have s12_9 : L + M - ε < a n + b n ∧ a n + b n < L + M + ε := ⟨s12_7, s12_8⟩
      -- 12.10. mun:abs-difference-lt x := a(n) + b(n), c := L + M, δ := ε, from 12.9
      exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := a n + b n) (c := L + M) (δ := ε))).mpr ⟨s12_9.1, s12_9.2⟩
    -- 13. exhibit, from 12
    exact ⟨P + Q, add_pos (s6a) (s7a), s12⟩
  -- the suffices line. def:tends-to L := L + M, from G
  exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := (fun n : ℤ => a n + b n)) (L := L + M))).mpr hG

end Parley.Proofs.Hammack.SumOfLimits.SumOfLimits
