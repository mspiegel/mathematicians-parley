module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Parley.Items.Proofs.Annals.TouchingCircles
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Annals.CirclePacking.FiveMoreNotSquare
public import Parley.Proofs.Annals.CirclePacking.SidesCoprime
public import Parley.Proofs.Annals.CirclePacking.SizeOfInteger
public import Parley.Proofs.Annals.CirclePacking.SizeSquared
public import Parley.Proofs.Annals.MarkedCircles.PositiveSide
public import Parley.Proofs.Annals.TouchingCircles.SideNotZero
public import Parley.Proofs.Annals.TouchingCircles.SidesSum
public import Parley.Stdlib.Divisibility.CoprimeSquare

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.EndNotZero

theorem end_not_zero (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) :
    c ≠ 0 := by
  -- the theorem. contradiction
  intro hS
  -- 1. lem:sides-coprime, from H5, S
  have s1 : (Int.gcd a b : ℤ) = 1 := by exact (Parley.Proofs.Annals.CirclePacking.SidesCoprime.sides_coprime (a := a) (b := b) (c := c) (d := d) hH5 hS)
  -- 2. def:touching, from H5
  have s2 : (8 : ℤ) ∣ a - 5 := hH5.1.1.1.1.1.1
  -- 3. def:touching, from H5
  have s3 : (8 : ℤ) ∣ b - 5 := hH5.1.1.1.1.1.2
  -- 4. lem:side-not-zero, from 2
  have s4 : a ≠ 0 := by exact (Parley.Proofs.Annals.TouchingCircles.SideNotZero.side_not_zero (x := a) s2)
  -- 5. lem:side-not-zero, from 3
  have s5 : b ≠ 0 := by exact (Parley.Proofs.Annals.TouchingCircles.SideNotZero.side_not_zero (x := b) s3)
  -- 6. obtain i: def:divides, from 2
  obtain ⟨i, s6⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (8 : ℤ)) (n := a - 5))).mp s2
  -- 7. obtain j: def:divides, from 3
  obtain ⟨j, s7⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (8 : ℤ)) (n := b - 5))).mp s3
  -- 8. def:touching, from H5
  have s8 : (4 : ℤ) ∣ d := hH5.1.1.1.2
  -- 9. obtain k: def:divides, from 8
  obtain ⟨k, s9⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (4 : ℤ)) (n := d))).mp s8
  -- 10. def:touching, from H5
  have s10 : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2 := hH5.1.1.2
  -- 11. substitute c = 0 (S) into line 10
  have s11 : 2 * (a ^ 2 + b ^ 2 + 0 ^ 2 + d ^ 2) = (a + b + 0 + d) ^ 2 := Eq.subst (motive := (fun t : ℤ => 2 * (a ^ 2 + b ^ 2 + t ^ 2 + d ^ 2) = (a + b + t + d) ^ 2)) hS s10
  -- 12. algebra, from 11
  have s12 : (a : ℚ) * (b : ℚ) = (((a : ℚ) + (b : ℚ) - (d : ℚ)) / 2) ^ 2 := by
    have s11_w : 2 * ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 0 ^ 2 + (d : ℚ) ^ 2) = ((a : ℚ) + (b : ℚ) + 0 + (d : ℚ)) ^ 2 := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s11; push_cast at hyp; linear_combination hyp
    linear_combination (norm := ring_nf) ((-1) / ((4))) * s11_w
  -- 13. calculation
  have s13 : a * b = (4 * i + 4 * j + 5 - 2 * k) ^ 2 := by
    qify
    calc (a : ℚ) * (b : ℚ) = (((a : ℚ) + (b : ℚ) - (d : ℚ)) / 2) ^ 2 := s12
      _ = (((a : ℚ) - 5 + ((b : ℚ) - 5) + 10 - (d : ℚ)) / 2) ^ 2 := by ring1
      _ = ((8 * (i : ℚ) + ((b : ℚ) - 5) + 10 - (d : ℚ)) / 2) ^ 2 := by
          have e_w : (a : ℚ) - 5 = 8 * (i : ℚ) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s6; push_cast at hyp; linear_combination hyp
          exact congrArg (fun t : ℚ => ((t + ((b : ℚ) - 5) + 10 - (d : ℚ)) / 2) ^ 2) e_w
      _ = ((8 * (i : ℚ) + 8 * (j : ℚ) + 10 - (d : ℚ)) / 2) ^ 2 := by
          have e_w : (b : ℚ) - 5 = 8 * (j : ℚ) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s7; push_cast at hyp; linear_combination hyp
          exact congrArg (fun t : ℚ => ((8 * (i : ℚ) + t + 10 - (d : ℚ)) / 2) ^ 2) e_w
      _ = ((8 * (i : ℚ) + 8 * (j : ℚ) + 10 - 4 * (k : ℚ)) / 2) ^ 2 := by
          have e_w : (d : ℚ) = 4 * (k : ℚ) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s9; push_cast at hyp; linear_combination hyp
          exact congrArg (fun t : ℚ => ((8 * (i : ℚ) + 8 * (j : ℚ) + 10 - t) / 2) ^ 2) e_w
      _ = (4 * (i : ℚ) + 4 * (j : ℚ) + 5 - 2 * (k : ℚ)) ^ 2 := by ring1
  -- 14. mun:product-nonzero, from 4, 5
  have s14 : a * b ≠ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonzero (x := a) (y := b) s4 s5)
  -- 15. contradiction
  have s15 : 4 * i + 4 * j + 5 - 2 * k ≠ 0 := by
    intro hS1
    -- 15.1. substitute 4·i + 4·j + 5 − 2·k = 0 (S1) into line 13
    have s15_1 : a * b = 0 ^ 2 := Eq.subst (motive := (fun t : ℤ => a * b = t ^ 2)) hS1 s13
    -- 15.2. algebra, from 15.1
    have s15_2 : a * b = 0 := by linear_combination s15_1
    exact s14 s15_2
  -- 16. mun:square-positive, from 15
  have s16 : (4 * i + 4 * j + 5 - 2 * k) ^ 2 > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_positive (x := 4 * i + 4 * j + 5 - 2 * k) s15)
  -- 17. substitute
  have s17 : a * b > 0 := by
    have c1 : (4 * i + 4 * j + 5 - 2 * k) ^ 2 = a * b := congrArg (fun t : ℤ => t) s13.symm
    have row1 : a * b > 0 := Eq.subst (motive := (fun t : ℤ => t > 0)) c1 s16
    exact row1
  -- 18. thm:sides-sum, from H5
  have s18 : a + b > 0 := by exact (Parley.Proofs.Annals.TouchingCircles.SidesSum.sides_sum (a := a) (b := b) (c := c) (d := d) hH5)
  -- 19. obtain n: lem:size-of-integer, from 4
  obtain ⟨n, s19a, s19b⟩ := (Parley.Proofs.Annals.CirclePacking.SizeOfInteger.size_of_integer (a := a) s4)
  -- 20. lem:positive-side, from 17, 18, 19
  have s20 : a = n := by exact (Parley.Proofs.Annals.MarkedCircles.PositiveSide.positive_side (a := a) (b := b) s18 s17 (n := n) s19a s19b)
  -- 21. obtain m: lem:size-of-integer, from 5
  obtain ⟨m, s21a, s21b⟩ := (Parley.Proofs.Annals.CirclePacking.SizeOfInteger.size_of_integer (a := b) s5)
  -- 22. substitute
  have s22 : b + a > 0 := by
    have c1 : a + b = b + a := by ring1
    have row1 : b + a > 0 := Eq.subst (motive := (fun t : ℤ => t > 0)) c1 s18
    exact row1
  -- 23. substitute
  have s23 : b * a > 0 := by
    have c1 : a * b = b * a := by ring1
    have row1 : b * a > 0 := Eq.subst (motive := (fun t : ℤ => t > 0)) c1 s17
    exact row1
  -- 24. lem:positive-side a := b, b := a, n := m, from 21, 22, 23
  have s24 : b = m := by exact (Parley.Proofs.Annals.MarkedCircles.PositiveSide.positive_side (a := b) (b := a) s22 s23 (n := m) s21a s21b)
  -- 25. obtain r: lem:size-of-integer, from 15
  obtain ⟨r, s25a, s25b⟩ := (Parley.Proofs.Annals.CirclePacking.SizeOfInteger.size_of_integer (a := 4 * i + 4 * j + 5 - 2 * k) s15)
  -- 26. lem:size-squared, from 25
  have s26 : (4 * i + 4 * j + 5 - 2 * k) ^ 2 = r ^ 2 := by exact (Parley.Proofs.Annals.CirclePacking.SizeSquared.size_squared (a := 4 * i + 4 * j + 5 - 2 * k) (n := r) s25a s25b)
  -- 27. calculation
  have s27 : (Int.gcd n m : ℤ) = 1 := by
    calc (Int.gcd n m : ℤ) = (Int.gcd a m : ℤ) := congrArg (fun t : ℤ => (Int.gcd t m : ℤ)) s20.symm
      _ = (Int.gcd a b : ℤ) := congrArg (fun t : ℤ => (Int.gcd a t : ℤ)) s24.symm
      _ = 1 := s1
  -- 28. calculation
  have s28 : r ^ 2 = n * m := by
    calc r ^ 2 = (4 * i + 4 * j + 5 - 2 * k) ^ 2 := s26.symm
      _ = a * b := s13.symm
      _ = n * b := congrArg (fun t : ℤ => t * b) s20
      _ = n * m := congrArg (fun t : ℤ => n * t) s24
  -- 29. thm:coprime-square, from 27, 28
  have s29 : n = (Int.gcd n r : ℤ) ^ 2 := by exact (Parley.Stdlib.Divisibility.CoprimeSquare.coprime_square (s := n) s19a (t := m) s21a (w := r) s25a s27 s28).1
  -- 30. transitivity, from 20, 29
  have s30 : a = (Int.gcd n r : ℤ) ^ 2 := by exact Eq.trans s20 s29
  -- 31. thm:five-more-not-square, from 2
  have s31 : a ≠ (Int.gcd n r : ℤ) ^ 2 := by exact (Parley.Proofs.Annals.CirclePacking.FiveMoreNotSquare.five_more_not_square (a := a) s2 (w := (Int.gcd n r : ℤ)))
  exact s31 s30

end Parley.Proofs.Annals.CirclePacking.EndNotZero
