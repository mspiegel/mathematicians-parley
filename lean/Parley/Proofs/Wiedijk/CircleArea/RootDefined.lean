module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Calculus
public import Parley.Proofs.Wiedijk.CircleArea.UnderTheRoot

/-! Written from proofs/wiedijk/circle-area.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.CircleArea.RootDefined

lemma root_defined (r : ℝ) (t : ℝ) (hH2 : t ∈ (Set.Icc (-r) r : Set ℝ)) :
    r ^ 2 - t ^ 2 ≥ 0 := by
  -- 1. lem:under-the-root, from H2
  have s1 : r ^ 2 - t ^ 2 ∈ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ) := by exact (Parley.Proofs.Wiedijk.CircleArea.UnderTheRoot.under_the_root (r := r) (t := t) hH2)
  -- 2. def:interval a := 0, b := r², x := r² − t², from 1
  exact (((Parley.Items.Stdlib.Calculus.def_interval (x := r ^ 2 - t ^ 2) (a := (0 : ℝ)) (b := r ^ 2))).mp s1).1.2

end Parley.Proofs.Wiedijk.CircleArea.RootDefined
