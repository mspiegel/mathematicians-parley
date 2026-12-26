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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.IntervalWithin

lemma interval_within (a : ℝ) (b : ℝ) (u : ℝ) (hH3 : u ∈ (Set.Icc a b : Set ℝ)) (v : ℝ) (hH4 : v ∈ (Set.Icc a b : Set ℝ)) :
    (Set.Icc u v : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by
  -- 1. def:interval x := u, from H3
  have s1 : (True ∧ a ≤ u) ∧ u ≤ b := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := u) (a := a) (b := b))).mp hH3).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := u) (a := a) (b := b))).mp hH3).2⟩
  -- 2. def:interval x := v, from H4
  have s2 : (True ∧ a ≤ v) ∧ v ≤ b := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := v) (a := a) (b := b))).mp hH4).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := v) (a := a) (b := b))).mp hH4).2⟩
  -- 3. proof
  have s3 : ∀ x ∈ (Set.Icc u v : Set ℝ), x ∈ (Set.Icc a b : Set ℝ) := by
    intro x hK1
    -- 3.1. def:interval a := u, b := v, from K1
    have s3_1 : (True ∧ u ≤ x) ∧ x ≤ v := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := u) (b := v))).mp hK1).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := u) (b := v))).mp hK1).2⟩
    -- 3.2. transitivity, from 1, 3.1
    have s3_2 : a ≤ x := by exact le_trans s1.1.2 s3_1.1.2
    -- 3.3. transitivity, from 2, 3.1
    have s3_3 : x ≤ b := by exact le_trans s3_1.2 s2.2
    -- 3.4. def:interval, from 3.2, 3.3
    exact ((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := a) (b := b))).mpr ⟨⟨by trivial, s3_2⟩, s3_3⟩
  -- 4. def:subset, from 3
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Icc u v : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)))).mpr s3

end Parley.Proofs.Wiedijk.FundamentalCalculus.IntervalWithin
