module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Tests.Elaborator.ASymbolDefineReadAtAPoint

/-! Written from tests/elaborator/a-symbol-define-read-at-a-point.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASymbolDefineReadAtAPoint.ASymbolDefineReadAtAPoint

theorem a_symbol_define_read_at_a_point (f : ℝ → ℝ) (c : ℝ) (hH3 : c > 0) :
    (fun x : ℝ => f x / 2) c = f c / 2 := by
  -- 1. def:set-builder u := c, from H3
  have s1 : c ∈ {t : ℝ | t > 0} := by
    have hI : c ∈ {a : ℝ | a > 0} := by (have h := (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun t : ℝ => t > 0)) (X := (Set.univ : Set ℝ)) (u := c))).mpr ⟨Set.mem_univ _, hH3⟩); simp only [Set.mem_univ, true_and] at h; exact h)
    exact hI
  -- 2. D1, from 1
  exact rfl

end Parley.Tests.Elaborator.ASymbolDefineReadAtAPoint.ASymbolDefineReadAtAPoint
