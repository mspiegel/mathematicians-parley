module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.SProd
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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/defines-on-pairs.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.DefinesOnPairs.APairInASetCutByAFunction

theorem a_pair_in_a_set_cut_by_a_function (X : Set ℤ) (hH1 : X ⊆ (Set.univ : Set ℤ)) (Y : Set ℤ) (hH2 : Y ⊆ (Set.univ : Set ℤ)) (v : ℤ × ℤ → ℤ) (hD1 : ∀ x : ℤ, x ∈ X → (∀ y : ℤ, y ∈ Y → v (x, y) = 5 * x - 3 * y)) (a : ℤ) (hH3 : a ∈ X) (b : ℤ) (hH4 : b ∈ Y) (hH5 : 5 * a < 3 * b) :
    (a, b) ∈ {z ∈ X ×ˢ Y | v z < 0} := by
  set! R : Set (ℤ × ℤ) := {z ∈ X ×ˢ Y | v z < 0} with hD2
  change (a, b) ∈ R
  -- 1. mun:in-subset, from H1, H3
  -- 2. mun:in-subset, from H2, H4
  -- 3. inequalities
  have s3 : 5 * a - 3 * b < 0 := by linarith only [hH5]
  -- 4. substitute v(a, b) = 5·a − 3·b (D1) into line 3
  have r88_1 : a ∈ X := by exact hH3
  have r88_2 : b ∈ Y := by exact hH4
  have s4 : v (a, b) < 0 := Eq.subst (motive := (fun t : ℤ => t < 0)) (hD1 _ r88_1 _ r88_2).symm s3
  -- 5. mun:pair-in-product, from H3, H4
  have s5 : (a, b) ∈ X ×ˢ Y := ((Parley.Items.Stdlib.Sets.mun_pair_in_product (X := X) (Y := Y) (a := a) (b := b))).mpr ⟨hH3, hH4⟩
  -- 6. def:set-builder u := (a, b), from D2, 4, 5
  exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : ℤ × ℤ => v z < 0)) (X := X ×ˢ Y) (u := (a, b)))).mpr ⟨s5, s4⟩

end Parley.Tests.Elaborator.DefinesOnPairs.APairInASetCutByAFunction
