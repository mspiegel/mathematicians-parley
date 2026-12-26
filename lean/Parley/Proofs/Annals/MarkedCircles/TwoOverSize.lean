module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Proofs.Annals.MarkedCircles.FiveMore
public import Parley.Proofs.Annals.MarkedCircles.ThreeMore
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfTwoAtFive
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfTwoAtThree

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.TwoOverSize

lemma two_over_size (a : ℤ) (hH2 : (8 : ℤ) ∣ a - 5) (n : ℤ) (hH3 : 0 < n) (hH4 : a = n ∨ a = -n) :
    jacobiSym (2 : ℤ) n.toNat = -1 := by
  -- 1. cases, from H4
  rcases hH4 with hC1 | hC2
  · skip
    -- 1.1. substitute a = n (C1) into H2
    have s1_1 : (8 : ℤ) ∣ n - 5 := Eq.subst (motive := (fun t : ℤ => (8 : ℤ) ∣ t - 5)) hC1 hH2
    -- 1.2. obtain j: lem:five-more, from 1.1
    obtain ⟨j, s1_2a, s1_2b⟩ := (Parley.Proofs.Annals.MarkedCircles.FiveMore.five_more (n := n) hH3 s1_1)
    -- 1.3. thm:symbol-of-two-at-five, from 1.2
    exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfTwoAtFive.symbol_of_two_at_five (n := n) hH3 (j := j) s1_2a s1_2b)
  · skip
    -- 1.4. substitute a = −n (C2) into H2
    have s1_4 : (8 : ℤ) ∣ -n - 5 := Eq.subst (motive := (fun t : ℤ => (8 : ℤ) ∣ t - 5)) hC2 hH2
    -- 1.5. obtain j: lem:three-more, from 1.4
    obtain ⟨j, s1_5a, s1_5b⟩ := (Parley.Proofs.Annals.MarkedCircles.ThreeMore.three_more (n := n) hH3 s1_4)
    -- 1.6. thm:symbol-of-two-at-three, from 1.5
    exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfTwoAtThree.symbol_of_two_at_three (n := n) hH3 (j := j) s1_5a s1_5b)

end Parley.Proofs.Annals.MarkedCircles.TwoOverSize
