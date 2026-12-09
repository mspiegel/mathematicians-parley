module

public import Mathlib.Algebra.Group.Monoid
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

/-! Written from proofs/hammack/squeeze-for-sequences.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.SqueezeForSequences.SqueezeForSequences

theorem squeeze_for_sequences (a : ℤ → ℝ) (b : ℤ → ℝ) (c : ℤ → ℝ) (L : ℝ) (hH5 : ∃ M : ℤ, ∀ n : ℤ, 0 < n → n > M → a n ≤ b n ∧ b n ≤ c n) (hH6 : Filter.Tendsto (fun n : ℤ => (a n : ℝ)) Filter.atTop (nhds L)) (hH7 : Filter.Tendsto (fun n : ℤ => (c n : ℝ)) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun n : ℤ => (b n : ℝ)) Filter.atTop (nhds L) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (b n - L) < ε)) := by
    intro ε
    intro hA1
    -- 1. def:tends-to x := a, from H6
    have s1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε)) := by exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := a) (L := L))).mp hH6
    -- 2. def:tends-to x := c, from H7
    have s2 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (c n - L) < ε)) := by exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := c) (L := L))).mp hH7
    -- 3. instantiate ε := ε in line 1, from A1
    have s3 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε) := by exact (s1 ε hA1)
    -- 4. instantiate ε := ε in line 2, from A1
    have s4 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (c n - L) < ε) := by exact (s2 ε hA1)
    -- 5. obtain P from line 3
    obtain ⟨P, s5a, s5b⟩ := s3
    -- 6. obtain Q from line 4
    obtain ⟨Q, s6a, s6b⟩ := s4
    -- 7. obtain M from H5
    obtain ⟨M, s7⟩ := hH5
    -- 8. obtain R: thm:archimedean-natural x := M
    obtain ⟨R, s8a, s8b_obtained⟩ := (Parley.Items.Stdlib.Numbers.thm_archimedean_natural (x := (M : ℝ)))
    have s8b : R > M := by exact_mod_cast s8b_obtained
    -- 9. inequalities, from 6, 8
    have s9 : Q + R > 0 := by linarith only [s6a, s8a]
    -- 10. inequalities
    have s10 : P + Q + R ≥ P := by linarith only [s9]
    -- 11. inequalities, from 5, 8
    have s11 : P + R > 0 := by linarith only [s5a, s8a]
    -- 12. inequalities
    have s12 : P + Q + R ≥ Q := by linarith only [s11]
    -- 13. inequalities, from 5, 6
    have s13 : P + Q > 0 := by linarith only [s5a, s6a]
    -- 14. inequalities
    have s14 : P + Q + R > R := by linarith only [s13]
    -- 15. proof
    have s15 : ∀ n : ℤ, 0 < n → n ≥ P + Q + R → abs (b n - L) < ε := by
      intro n hK2
      intro hA2
      -- 15.1. transitivity, from A2, 10
      have s15_1 : n ≥ P := by exact le_trans s10 hA2
      -- 15.2. transitivity, from A2, 12
      have s15_2 : n ≥ Q := by exact le_trans s12 hA2
      -- 15.3. transitivity, from A2, 14, 8
      have s15_3 : n > M := by exact lt_of_lt_of_le (lt_trans s8b s14) hA2
      -- 15.4. instantiate n := n in line 5, from 15.1
      have s15_4 : abs (a n - L) < ε := by exact (s5b n hK2 s15_1)
      -- 15.5. instantiate n := n in line 6, from 15.2
      have s15_5 : abs (c n - L) < ε := by exact (s6b n hK2 s15_2)
      -- 15.6. instantiate n := n in line 7, from 15.3
      have s15_6 : a n ≤ b n ∧ b n ≤ c n := by exact (s7 n hK2 s15_3)
      -- 15.7. mun:abs-difference-lt x := a(n), c := L, δ := ε, from 15.4
      have s15_7 : L - ε < a n := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := a n) (c := L) (δ := ε))).mp s15_4).1
      -- 15.8. mun:abs-difference-lt x := c(n), c := L, δ := ε, from 15.5
      have s15_8 : c n < L + ε := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := c n) (c := L) (δ := ε))).mp s15_5).2
      -- 15.9. transitivity, from 15.7, 15.6
      have s15_9 : L - ε < b n := by exact lt_of_lt_of_le s15_7 s15_6.1
      -- 15.10. transitivity, from 15.6, 15.8
      have s15_10 : b n < L + ε := by exact lt_of_le_of_lt s15_6.2 s15_8
      -- 15.11. join 15.9, 15.10
      have s15_11 : L - ε < b n ∧ b n < L + ε := ⟨s15_9, s15_10⟩
      -- 15.12. mun:abs-difference-lt x := b(n), c := L, δ := ε, from 15.11
      exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := b n) (c := L) (δ := ε))).mpr ⟨s15_11.1, s15_11.2⟩
    -- 16. exhibit, from 15
    exact ⟨P + Q + R, add_pos (add_pos (s5a) (s6a)) (s8a), s15⟩
  -- the suffices line. def:tends-to x := b, from G
  exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := b) (L := L))).mpr hG

end Parley.Proofs.Hammack.SqueezeForSequences.SqueezeForSequences
