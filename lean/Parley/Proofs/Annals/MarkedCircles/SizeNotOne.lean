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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Annals.MarkedCircles.TwoOverSize

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.SizeNotOne

lemma size_not_one (a : ℤ) (hH2 : (8 : ℤ) ∣ a - 5) (n : ℤ) (hH3 : 0 < n) (hH4 : a = n ∨ a = -n) :
    n ≠ 1 := by
  -- 1. lem:two-over-size, from H2, H4
  have s1 : jacobiSym (2 : ℤ) n.toNat = -1 := by exact (Parley.Proofs.Annals.MarkedCircles.TwoOverSize.two_over_size (a := a) hH2 (n := n) hH3 hH4)
  -- 2. contradiction
  intro hS
  -- 2.1. substitute n = 1 (S) into line 1
  have s2_1 : jacobiSym (2 : ℤ) (1 : ℤ).toNat = -1 := Eq.subst (motive := (fun t : ℤ => jacobiSym (2 : ℤ) t.toNat = -1)) hS s1
  -- 2.2. mun:symbol-over-one
  have s2_2 : jacobiSym (2 : ℤ) (1 : ℤ).toNat = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_symbol_over_one (a := (2 : ℤ)))
  -- 2.3. substitute (2 | 1) = 1 (line 2.2) into line 2.1
  have s2_3 : (1 : ℤ) = -1 := by (have hyp := Eq.subst (motive := (fun t : ℤ => t = -1)) s2_2 s2_1; revert hyp; norm_num)
  exact absurd s2_3 (by norm_num)

end Parley.Proofs.Annals.MarkedCircles.SizeNotOne
