module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Annals.MarkedCircles.FiveMore
public import Parley.Proofs.Annals.MarkedCircles.ThreeMore

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.SizeOdd

lemma size_odd (a : ℤ) (hH2 : (8 : ℤ) ∣ a - 5) (n : ℤ) (hH3 : 0 < n) (hH4 : a = n ∨ a = -n) :
    (True ∧ ¬ (2 : ℤ) ∣ n) := by
  -- 1. cases, from H4
  rcases hH4 with hC1 | hC2
  · skip
    -- 1.1. substitute a = n (C1) into H2
    have s1_1 : (8 : ℤ) ∣ n - 5 := Eq.subst (motive := (fun t : ℤ => (8 : ℤ) ∣ t - 5)) hC1 hH2
    -- 1.2. obtain j: lem:five-more, from 1.1
    obtain ⟨j, s1_2a, s1_2b⟩ := (Parley.Proofs.Annals.MarkedCircles.FiveMore.five_more (n := n) hH3 s1_1)
    -- 1.3. algebra, from 1.2
    have s1_3 : n = 2 * (4 * j + 2) + 1 := by linear_combination s1_2b
    -- 1.4. mun:odd-form, from 1.3
    exact ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := n))).mpr ⟨4 * j + 2, s1_3⟩
  · skip
    -- 1.5. substitute a = −n (C2) into H2
    have s1_5 : (8 : ℤ) ∣ -n - 5 := Eq.subst (motive := (fun t : ℤ => (8 : ℤ) ∣ t - 5)) hC2 hH2
    -- 1.6. obtain j: lem:three-more, from 1.5
    obtain ⟨j, s1_6a, s1_6b⟩ := (Parley.Proofs.Annals.MarkedCircles.ThreeMore.three_more (n := n) hH3 s1_5)
    -- 1.7. algebra, from 1.6
    have s1_7 : n = 2 * (4 * j + 1) + 1 := by linear_combination s1_6b
    -- 1.8. mun:odd-form, from 1.7
    exact ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := n))).mpr ⟨4 * j + 1, s1_7⟩

end Parley.Proofs.Annals.MarkedCircles.SizeOdd
