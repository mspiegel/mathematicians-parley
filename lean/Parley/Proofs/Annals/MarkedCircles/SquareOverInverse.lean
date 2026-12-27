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
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Proofs.Hammack.CongruentProducts.CongruentProducts
public import Parley.Proofs.Wiedijk.DivisibilityByThree.CongruentTimes

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.SquareOverInverse

lemma square_over_inverse (n : ℤ) (hH1 : 0 < n) (e : ℤ) (u : ℤ) (hH4 : 2 * e * u ≡ (1 : ℤ) [ZMOD n]) (w : ℤ) (z : ℤ) (hH7 : z ^ 2 ≡ 2 ^ 2 * (w * e) [ZMOD n]) :
    w ≡ e * (u * z) ^ 2 [ZMOD n] := by
  -- 1. thm:congruent-products, from H4
  have s1 : 2 * e * u * (2 * e * u) ≡ (1 * 1 : ℤ) [ZMOD n] := by exact (Parley.Proofs.Hammack.CongruentProducts.CongruentProducts.congruent_products (a := 2 * e * u) (b := (1 : ℤ)) (c := 2 * e * u) (d := (1 : ℤ)) (n := n) hH1 hH4 hH4)
  -- 2. thm:congruent-times, from 1
  have s2 : 2 * e * u * (2 * e * u) * w ≡ 1 * 1 * w [ZMOD n] := by exact (Parley.Proofs.Wiedijk.DivisibilityByThree.CongruentTimes.congruent_times (a := 2 * e * u * (2 * e * u)) (b := (1 * 1 : ℤ)) (c := w) (n := n) hH1 s1)
  -- 3. thm:congruent-times, from H7
  have s3 : z ^ 2 * (e * u ^ 2) ≡ 2 ^ 2 * (w * e) * (e * u ^ 2) [ZMOD n] := by exact (Parley.Proofs.Wiedijk.DivisibilityByThree.CongruentTimes.congruent_times (a := z ^ 2) (b := 2 ^ 2 * (w * e)) (c := e * u ^ 2) (n := n) hH1 hH7)
  -- 4. algebra
  have s4 : e * (u * z) ^ 2 = z ^ 2 * (e * u ^ 2) := by ring1
  -- 5. algebra
  have s5 : 2 ^ 2 * (w * e) * (e * u ^ 2) = 2 * e * u * (2 * e * u) * w := by ring1
  -- 6. substitute 2²·(w·e)·(e·u²) = (2·e)·u·((2·e)·u)·w (line 5) into line 3
  have s6 : z ^ 2 * (e * u ^ 2) ≡ 2 * e * u * (2 * e * u) * w [ZMOD n] := Eq.subst (motive := (fun t : ℤ => z ^ 2 * (e * u ^ 2) ≡ t [ZMOD n])) s5 s3
  -- 7. algebra
  have s7 : 1 * 1 * w = w := by
    refine (show 1 * 1 * w = w ↔ w = w by simp only [one_mul]).mpr ?_
    ring1
  -- 8. substitute 1·1·w = w (line 7) into line 2
  have s8 : 2 * e * u * (2 * e * u) * w ≡ w [ZMOD n] := Eq.subst (motive := (fun t : ℤ => 2 * e * u * (2 * e * u) * w ≡ t [ZMOD n])) s7 s2
  -- 9. calculation
  have s9 : e * (u * z) ^ 2 ≡ w [ZMOD n] := by
    calc e * (u * z) ^ 2 = z ^ 2 * (e * u ^ 2) := s4
      _ ≡ 2 * e * u * (2 * e * u) * w [ZMOD n] := s6
      _ ≡ w [ZMOD n] := s8
  -- 10. restate 9
  exact s9.symm

end Parley.Proofs.Annals.MarkedCircles.SquareOverInverse
