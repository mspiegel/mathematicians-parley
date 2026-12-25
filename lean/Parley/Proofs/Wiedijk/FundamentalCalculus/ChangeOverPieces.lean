module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.FundamentalCalculus.FirstAndLast
public import Parley.Proofs.Wiedijk.FundamentalCalculus.StepEnds
public import Parley.Stdlib.Sums.SumOfSteps

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.ChangeOverPieces

lemma change_over_pieces {α : Type*} [Nonempty α] (X : Set α) (G : α → ℝ) (hH2 : Set.MapsTo G X (Set.univ : Set ℝ)) (n : ℤ) (hH3 : 0 < n) (p : ℤ → α) (hH4 : Set.MapsTo p (Set.Icc (0 : ℤ) n : Set ℤ) X) :
    (∑ k ∈ Finset.Icc (1 : ℤ) n, (G (p k) - G (p (k - 1)) : ℝ)) = G (p n) - G (p (0 : ℤ)) := by
  set q : ℤ → ℝ := fun k : ℤ => G (p k) with hD1
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. mun:function-into, from 1
  -- 3. proof
  have s3 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → G (p k) - G (p (k - 1)) = q k - q (k - 1) := by
    intro k hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 3.1. lem:step-ends, from K2
    have s3_1a : k ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.StepEnds.step_ends (n := n) hH3 (k := k) hK2).1
    have s3_1b : k - 1 ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.StepEnds.step_ends (n := n) hH3 (k := k) hK2).2
    -- 3.2. calculation
    have r143_1 : k ∈ Finset.Icc (0 : ℤ) n := by exact s3_1a
    have r143_2 : k - 1 ∈ Finset.Icc (0 : ℤ) n := by exact s3_1b
    calc G (p k) - G (p (k - 1)) = q k - G (p (k - 1)) := by simp (disch := omega) only [hD1]
      _ = q k - q (k - 1) := by simp (disch := omega) only [hD1]
  -- 4. proof
  -- what this block shows, Lean's types give
  -- 5. proof
  -- what this block shows, Lean's types give
  -- 6. lem:first-and-last
  have s6a : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.FirstAndLast.first_and_last (n := n) hH3).1
  have s6b : n ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.FirstAndLast.first_and_last (n := n) hH3).2
  -- 7. calculation
  have r175_1 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) n := by exact s6a
  have r175_2 : n ∈ Finset.Icc (0 : ℤ) n := by exact s6b
  calc (∑ k ∈ Finset.Icc (1 : ℤ) n, (G (p k) - G (p (k - 1)) : ℝ)) = (∑ k ∈ Finset.Icc (1 : ℤ) n, (q k - q (k - 1) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => G (p k) - G (p (k - 1)))) (u := (fun k : ℤ => q k - q (k - 1))) (a := (1 : ℤ)) (b := n) s3)
    _ = q n - q 0 := by exact (Parley.Stdlib.Sums.SumOfSteps.sum_of_steps (n := n) hH3 (u := q))
    _ = G (p n) - q 0 := by simp (disch := omega) only [hD1]
    _ = G (p n) - G (p (0 : ℤ)) := by simp (disch := omega) only [hD1]

end Parley.Proofs.Wiedijk.FundamentalCalculus.ChangeOverPieces
