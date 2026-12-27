module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Annals.TouchingCircles.NeighboursProductEven

/-! Written from proofs/annals/touching-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.TouchingCircles.FurtherRemainders

lemma further_remainders (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : (8 : ℤ) ∣ a - 5) (hH6 : (8 : ℤ) ∣ b - 5) (hH7 : (4 : ℤ) ∣ c) (hH8 : (4 : ℤ) ∣ d) (k : ℤ) (n : ℤ) (hH11 : n = (a + c) * (2 * k) ^ 2 - (a + c + b - d) * (2 * k) + b) (y : ℤ) (hH13 : y = (a + c) * (2 * k - 1) ^ 2 - (a + c + b - d) * (2 * k - 1) + b) :
    ((8 : ℤ) ∣ n - 5 ∧ (4 : ℤ) ∣ y) := by
  -- 1. obtain r: def:divides, from H5
  obtain ⟨r, s1⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (8 : ℤ)) (n := a - 5))).mp hH5
  -- 2. obtain s: def:divides, from H6
  obtain ⟨s, s2⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (8 : ℤ)) (n := b - 5))).mp hH6
  -- 3. obtain u: def:divides, from H7
  obtain ⟨u, s3⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (4 : ℤ)) (n := c))).mp hH7
  -- 4. obtain v: def:divides, from H8
  obtain ⟨v, s4⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (4 : ℤ)) (n := d))).mp hH8
  -- 5. algebra, from 1
  have s5 : a = 8 * r + 5 := by linear_combination s1
  -- 6. algebra, from 2
  have s6 : b = 8 * s + 5 := by linear_combination s2
  -- 7. obtain m: lem:neighbours-product-even
  obtain ⟨m, s7⟩ := (Parley.Proofs.Annals.TouchingCircles.NeighboursProductEven.neighbours_product_even (k := k))
  -- 8. calculation
  have s8 : n - 5 = 8 * (s * (1 - 2 * k) + r * (4 * k ^ 2 - 2 * k) + u * (2 * k ^ 2 - k) + v * k + 5 * m) := by
    calc n - 5 = (a + c) * (2 * k) ^ 2 - (a + c + b - d) * (2 * k) + b - 5 := congrArg (fun t : ℤ => t - 5) hH11
      _ = (8 * r + 5 + c) * (2 * k) ^ 2 - (8 * r + 5 + c + b - d) * (2 * k) + b - 5 := congrArg (fun t : ℤ => (t + c) * (2 * k) ^ 2 - (t + c + b - d) * (2 * k) + b - 5) s5
      _ = (8 * r + 5 + c) * (2 * k) ^ 2 - (8 * r + 5 + c + (8 * s + 5) - d) * (2 * k) + (8 * s + 5) - 5 := congrArg (fun t : ℤ => (8 * r + 5 + c) * (2 * k) ^ 2 - (8 * r + 5 + c + t - d) * (2 * k) + t - 5) s6
      _ = (8 * r + 5 + 4 * u) * (2 * k) ^ 2 - (8 * r + 5 + 4 * u + (8 * s + 5) - d) * (2 * k) + (8 * s + 5) - 5 := congrArg (fun t : ℤ => (8 * r + 5 + t) * (2 * k) ^ 2 - (8 * r + 5 + t + (8 * s + 5) - d) * (2 * k) + (8 * s + 5) - 5) s3
      _ = (8 * r + 5 + 4 * u) * (2 * k) ^ 2 - (8 * r + 5 + 4 * u + (8 * s + 5) - 4 * v) * (2 * k) + (8 * s + 5) - 5 := congrArg (fun t : ℤ => (8 * r + 5 + 4 * u) * (2 * k) ^ 2 - (8 * r + 5 + 4 * u + (8 * s + 5) - t) * (2 * k) + (8 * s + 5) - 5) s4
      _ = 8 * (s * (1 - 2 * k) + r * (4 * k ^ 2 - 2 * k) + u * (2 * k ^ 2 - k) + v * k + 5 * m) := by linear_combination (20) * s7
  -- 9. def:divides d := 8, from 8
  have s9 : (8 : ℤ) ∣ n - 5 := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (8 : ℤ)) (n := n - 5))).mpr ⟨s * (1 - 2 * k) + r * (4 * k ^ 2 - 2 * k) + u * (2 * k ^ 2 - k) + v * k + 5 * m, s8⟩
  -- 10. calculation
  have s10 : y = 4 * ((k - 1) * (4 * r * (2 * k - 1) - 4 * s + 5 * k - 5) + 2 * u * (2 * k - 1) * (k - 1) + v * (2 * k - 1)) := by
    calc y = (a + c) * (2 * k - 1) ^ 2 - (a + c + b - d) * (2 * k - 1) + b := hH13
      _ = (8 * r + 5 + c) * (2 * k - 1) ^ 2 - (8 * r + 5 + c + b - d) * (2 * k - 1) + b := congrArg (fun t : ℤ => (t + c) * (2 * k - 1) ^ 2 - (t + c + b - d) * (2 * k - 1) + b) s5
      _ = (8 * r + 5 + c) * (2 * k - 1) ^ 2 - (8 * r + 5 + c + (8 * s + 5) - d) * (2 * k - 1) + (8 * s + 5) := congrArg (fun t : ℤ => (8 * r + 5 + c) * (2 * k - 1) ^ 2 - (8 * r + 5 + c + t - d) * (2 * k - 1) + t) s6
      _ = (8 * r + 5 + 4 * u) * (2 * k - 1) ^ 2 - (8 * r + 5 + 4 * u + (8 * s + 5) - d) * (2 * k - 1) + (8 * s + 5) := congrArg (fun t : ℤ => (8 * r + 5 + t) * (2 * k - 1) ^ 2 - (8 * r + 5 + t + (8 * s + 5) - d) * (2 * k - 1) + (8 * s + 5)) s3
      _ = (8 * r + 5 + 4 * u) * (2 * k - 1) ^ 2 - (8 * r + 5 + 4 * u + (8 * s + 5) - 4 * v) * (2 * k - 1) + (8 * s + 5) := congrArg (fun t : ℤ => (8 * r + 5 + 4 * u) * (2 * k - 1) ^ 2 - (8 * r + 5 + 4 * u + (8 * s + 5) - t) * (2 * k - 1) + (8 * s + 5)) s4
      _ = 4 * ((k - 1) * (4 * r * (2 * k - 1) - 4 * s + 5 * k - 5) + 2 * u * (2 * k - 1) * (k - 1) + v * (2 * k - 1)) := by ring1
  -- 11. def:divides d := 4, from 10
  have s11 : (4 : ℤ) ∣ y := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (4 : ℤ)) (n := y))).mpr ⟨(k - 1) * (4 * r * (2 * k - 1) - 4 * s + 5 * k - 5) + 2 * u * (2 * k - 1) * (k - 1) + v * (2 * k - 1), s10⟩
  -- 12. join 9, 11
  exact ⟨s9, s11⟩

end Parley.Proofs.Annals.TouchingCircles.FurtherRemainders
