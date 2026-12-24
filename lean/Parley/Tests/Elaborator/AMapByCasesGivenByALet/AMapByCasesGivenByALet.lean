module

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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.TypeStar
public import Parley.Tests.Elaborator.AMapByCasesGivenByALet.ASwapIsAFunction

/-! Written from tests/elaborator/a-map-by-cases-given-by-a-let.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapByCasesGivenByALet.AMapByCasesGivenByALet

theorem a_map_by_cases_given_by_a_let {α : Type*} [Nonempty α] (A : Set α) (c : α) (hH2 : c ∈ A) (d : α) (hH3 : d ∈ A) :
    (∃ f : α → α, Set.MapsTo f A A ∧ f c = d) := by
  set r : α → α := fun x : α => @ite _ (x = c) (Classical.propDecidable (x = c)) d x with hD1
  -- 1. lem:a-swap-is-a-function a := c, b := d, from D1, H2, H3
  have s1a : Set.MapsTo r A A := by exact (Parley.Tests.Elaborator.AMapByCasesGivenByALet.ASwapIsAFunction.a_swap_is_a_function (A := A) (a := c) hH2 (b := d) hH3 (s := (fun x : α => @ite _ (x = c) (Classical.propDecidable (x = c)) d x)) (fun _ _ => rfl)).1
  have s1b : r c = d := by
    simp only [hD1] at ⊢
    push_cast at ⊢
    (have h := (Parley.Tests.Elaborator.AMapByCasesGivenByALet.ASwapIsAFunction.a_swap_is_a_function (A := A) (a := c) hH2 (b := d) hH3 (s := (fun x : α => @ite _ (x = c) (Classical.propDecidable (x = c)) d x)) (fun _ _ => rfl)).2; push_cast at h; exact h)
  -- 2. exhibit, from 1
  exact ⟨r, s1a, s1b⟩

end Parley.Tests.Elaborator.AMapByCasesGivenByALet.AMapByCasesGivenByALet
