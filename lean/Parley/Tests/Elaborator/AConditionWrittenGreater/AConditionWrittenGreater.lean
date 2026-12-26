module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions

/-! Written from tests/elaborator/a-condition-written-greater.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AConditionWrittenGreater.AConditionWrittenGreater

theorem a_condition_written_greater (n : ℤ) (hH1 : 0 < n) (a : ℤ) (g : ℤ → ℤ) (hD1 : ∀ x : ℤ, x ∈ Finset.Icc (1 : ℤ) n → g x = @ite _ (2 * (a * x % n) > n) (Classical.propDecidable (2 * (a * x % n) > n)) (n - a * x % n) (a * x % n)) (hH3 : ∀ s : ℤ, s ∈ Finset.Icc 1 n → (∀ t : ℤ, t ∈ Finset.Icc 1 n → g s = g t → s = t)) (hH4 : Set.MapsTo g (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (1 : ℤ) n : Set ℤ)) :
    (Set.MapsTo g (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (1 : ℤ) n : Set ℤ) ∧ Set.InjOn g (Set.Icc (1 : ℤ) n : Set ℤ)) := by
  -- 1. def:one-to-one, from H3, H4
  exact ((Parley.Items.Stdlib.Functions.def_one_to_one (X := (Set.Icc (1 : ℤ) n : Set ℤ)) (Y := (Set.Icc (1 : ℤ) n : Set ℤ)) (f := g) hH4)).mpr ⟨hH4, by simpa only [Finset.mem_Icc, Set.mem_Icc] using hH3⟩

end Parley.Tests.Elaborator.AConditionWrittenGreater.AConditionWrittenGreater
