module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.DividesTimes

lemma divides_times (n : ℤ) (hH1 : 0 < n) (m : ℤ) (hH2 : 0 < m) :
    m ∣ n * m := by
  -- 1. mun:divides-multiple
  have r133_1 : m ∣ m := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := m))
  have s1 : m ∣ m * n := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := m) (a := m) (x := n) r133_1)
  -- 2. substitute
  have c1 : m * n = n * m := by ring1
  have row1 : m ∣ n * m := Eq.subst (motive := (fun t : ℤ => m ∣ t)) c1 s1
  exact row1

end Parley.Proofs.Annals.CirclePacking.DividesTimes
