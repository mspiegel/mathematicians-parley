module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Calculus

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.LeftPart

lemma left_part (a : ℝ) (b : ℝ) (x : ℝ) (hH3 : x ∈ (Set.Icc a b : Set ℝ)) (w : ℝ) (hH4 : w ∈ (Set.Icc a x : Set ℝ)) :
    w ∈ (Set.Icc a b : Set ℝ) := by
  -- 1. def:interval, from H3
  have s1 : (True ∧ a ≤ x) ∧ x ≤ b := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := a) (b := b))).mp hH3).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := a) (b := b))).mp hH3).2⟩
  -- 2. def:interval b := x, x := w, from H4
  have s2 : (True ∧ a ≤ w) ∧ w ≤ x := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := w) (a := a) (b := x))).mp hH4).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := w) (a := a) (b := x))).mp hH4).2⟩
  -- 3. transitivity, from 1, 2
  have s3 : w ≤ b := by exact le_trans s2.2 s1.2
  -- 4. def:interval x := w, from 2, 3
  exact ((Parley.Items.Stdlib.Calculus.def_interval (x := w) (a := a) (b := b))).mpr ⟨⟨by trivial, s2.1.2⟩, s3⟩

end Parley.Proofs.Wiedijk.FundamentalCalculus.LeftPart
