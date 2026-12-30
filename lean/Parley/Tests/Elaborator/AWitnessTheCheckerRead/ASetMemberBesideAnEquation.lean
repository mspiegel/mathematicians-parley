module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-witness-the-checker-read.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AWitnessTheCheckerRead.ASetMemberBesideAnEquation

theorem a_set_member_beside_an_equation (a : ℤ) (b : ℤ) (c : ℤ) (hH4 : a ≠ b ∧ c = a + b) :
    c ∈ {u : ℤ | ∃ x : ℤ, ∃ y : ℤ, x ≠ y ∧ u = x + y} := by
  set! S : Set ℤ := {u : ℤ | ∃ x : ℤ, ∃ y : ℤ, x ≠ y ∧ u = x + y} with hD1
  change c ∈ S
  -- 1. def:set-builder u := c, from D1, H4
  have hI : c ∈ {t : ℤ | ∃ x : ℤ, ∃ y : ℤ, x ≠ y ∧ t = x + y} := by (have hyp := (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun u : ℤ => ∃ x : ℤ, ∃ y : ℤ, x ≠ y ∧ u = x + y)) (X := (Set.univ : Set ℤ)) (u := c))).mpr ⟨Set.mem_univ _, a, b, hH4.1, hH4.2⟩); simp only [Set.mem_univ, true_and] at hyp; exact hyp)
  exact hI

end Parley.Tests.Elaborator.AWitnessTheCheckerRead.ASetMemberBesideAnEquation
