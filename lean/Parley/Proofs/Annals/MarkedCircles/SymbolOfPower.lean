module

public import Functions
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.SymbolOfPower

lemma symbol_of_power (a : ℤ) (n : ℤ) (hH2 : 0 < n) (i : ℤ) (hH3 : 0 ≤ i) :
    jacobiSym (a ^ i.toNat) n.toNat = jacobiSym a n.toNat ^ i.toNat := by
  -- 1. mun:legendre-symbol-integer
  -- 2. induction on j starting at 0
  have s2 : ∀ j : ℤ, 0 ≤ j → jacobiSym (a ^ j.toNat) n.toNat = jacobiSym a n.toNat ^ j.toNat := by
    intro j h_j
    replace h_j : 0 ≤ j := by omega
    induction j, h_j using LeanBridges.Functions.le_induction with
    | base =>
      -- 2.1. algebra
      have s2_1 : a ^ 0 = 1 := by ring1
      -- 2.2. calculation
      have s2_2 : jacobiSym (a ^ 0) n.toNat = jacobiSym a n.toNat ^ 0 := by
        calc jacobiSym (a ^ 0) n.toNat = jacobiSym (1 : ℤ) n.toNat := by (have hyp := congrArg (fun t : ℤ => jacobiSym t n.toNat) s2_1; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_symbol_of_one (n := n) hH2)
          _ = jacobiSym a n.toNat ^ 0 := by ring1
      simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s2_2
    | succ j hK1 hIH =>
      -- 2.3. mun:exponent-step
      have s2_3 : a ^ (j + 1).toNat = a ^ j.toNat * a := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := a) (m := j) hK1)
      -- 2.4. mun:exponent-step, from 1
      have s2_4 : jacobiSym a n.toNat ^ (j + 1).toNat = jacobiSym a n.toNat ^ j.toNat * jacobiSym a n.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := jacobiSym a n.toNat) (m := j) hK1)
      -- 2.5. calculation
      calc jacobiSym (a ^ (j + 1).toNat) n.toNat = jacobiSym (a ^ j.toNat * a) n.toNat := congrArg (fun t : ℤ => jacobiSym t n.toNat) s2_3
        _ = jacobiSym (a ^ j.toNat) n.toNat * jacobiSym a n.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_product (a := a ^ j.toNat) (b := a) (n := n) hH2)
        _ = jacobiSym a n.toNat ^ j.toNat * jacobiSym a n.toNat := congrArg (fun t : ℤ => t * jacobiSym a n.toNat) hIH
        _ = jacobiSym a n.toNat ^ (j + 1).toNat := s2_4.symm
  -- 3. instantiate j := i in line 2
  exact (s2 i hH3)

end Parley.Proofs.Annals.MarkedCircles.SymbolOfPower
