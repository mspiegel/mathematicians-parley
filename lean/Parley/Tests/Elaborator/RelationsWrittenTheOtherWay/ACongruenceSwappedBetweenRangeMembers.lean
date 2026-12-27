module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/relations-written-the-other-way.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.ACongruenceSwappedBetweenRangeMembers

theorem a_congruence_swapped_between_range_members (n : ℤ) (hH1 : 0 < n) :
    (∀ s ∈ {r ∈ (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) | (Int.gcd r n : ℤ) = 1}, ∀ t ∈ {r ∈ (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) | (Int.gcd r n : ℤ) = 1}, s ≡ t [ZMOD n] → t = s) := by
  -- 1. proof
  intro s hK1
  intro t hK2
  intro hK3
  -- 1.1. def:set-builder u := s, from K1
  have s1_1a : s ∈ Finset.Icc (0 : ℤ) (n - 1) := by
    have hI : s ∈ Finset.Icc (0 : ℤ) (n - 1) := by (have hyp := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun r : ℤ => (Int.gcd r n : ℤ) = 1)) (X := (Set.Icc (0 : ℤ) (n - 1) : Set ℤ)) (u := s))).mp hK1).1); simp only [Finset.mem_Icc]; exact hyp)
    exact hI
  have s1_1b : (Int.gcd s n : ℤ) = 1 := by
    have hI : (Int.gcd s n : ℤ) = 1 := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun r : ℤ => (Int.gcd r n : ℤ) = 1)) (X := (Set.Icc (0 : ℤ) (n - 1) : Set ℤ)) (u := s))).mp hK1).2)
    exact hI
  -- 1.2. def:set-builder u := t, from K2
  have s1_2a : t ∈ Finset.Icc (0 : ℤ) (n - 1) := by
    have hI : t ∈ Finset.Icc (0 : ℤ) (n - 1) := by (have hyp := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun r : ℤ => (Int.gcd r n : ℤ) = 1)) (X := (Set.Icc (0 : ℤ) (n - 1) : Set ℤ)) (u := t))).mp hK2).1); simp only [Finset.mem_Icc]; exact hyp)
    exact hI
  have s1_2b : (Int.gcd t n : ℤ) = 1 := by
    have hI : (Int.gcd t n : ℤ) = 1 := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun r : ℤ => (Int.gcd r n : ℤ) = 1)) (X := (Set.Icc (0 : ℤ) (n - 1) : Set ℤ)) (u := t))).mp hK2).2)
    exact hI
  -- 1.3. mun:congruent-in-range, from K3, 1.1, 1.2
  exact (Parley.Items.Stdlib.Divisibility.mun_congruent_in_range (n := n) hH1 (x := t) s1_2a (y := s) s1_1a hK3.symm)

end Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.ACongruenceSwappedBetweenRangeMembers
