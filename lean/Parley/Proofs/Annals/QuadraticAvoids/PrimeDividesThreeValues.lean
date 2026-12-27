module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Reasoning

/-! Written from proofs/annals/quadratic-avoids.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.QuadraticAvoids.PrimeDividesThreeValues

lemma prime_divides_three_values (p : ℤ) (hH1 : 0 < p) (hH2 : Nat.Prime p.toNat) (hH3 : ¬ p ∣ (2 : ℤ)) (M : ℤ) (hH4 : 0 < M) (hH5 : ¬ p ∣ M) (A : ℤ) (B : ℤ) (C : ℤ) (y : ℤ) (hH10 : p ∣ A * y ^ 2 + B * y + C) (hH11 : p ∣ A * (y + M) ^ 2 + B * (y + M) + C) (hH12 : p ∣ A * (y - M) ^ 2 + B * (y - M) + C) :
    ((p ∣ A ∧ p ∣ B) ∧ p ∣ C) := by
  -- 1. mun:divides-difference, from H10, H11
  have s1 : p ∣ A * (y + M) ^ 2 + B * (y + M) + C - (A * y ^ 2 + B * y + C) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_difference (d := p) (a := A * (y + M) ^ 2 + B * (y + M) + C) (b := A * y ^ 2 + B * y + C) hH11 hH10)
  -- 2. mun:divides-difference, from H10, H12
  have s2 : p ∣ A * (y - M) ^ 2 + B * (y - M) + C - (A * y ^ 2 + B * y + C) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_difference (d := p) (a := A * (y - M) ^ 2 + B * (y - M) + C) (b := A * y ^ 2 + B * y + C) hH12 hH10)
  -- 3. mun:divides-sum, from 1, 2
  have s3 : p ∣ A * (y + M) ^ 2 + B * (y + M) + C - (A * y ^ 2 + B * y + C) + (A * (y - M) ^ 2 + B * (y - M) + C - (A * y ^ 2 + B * y + C)) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := p) (a := A * (y + M) ^ 2 + B * (y + M) + C - (A * y ^ 2 + B * y + C)) (b := A * (y - M) ^ 2 + B * (y - M) + C - (A * y ^ 2 + B * y + C)) s1 s2)
  -- 4. substitute
  have s4 : p ∣ 2 * (M * (M * A)) := by
    have c1 : A * (y + M) ^ 2 + B * (y + M) + C - (A * y ^ 2 + B * y + C) + (A * (y - M) ^ 2 + B * (y - M) + C - (A * y ^ 2 + B * y + C)) = 2 * (M * (M * A)) := by ring1
    have row1 : p ∣ 2 * (M * (M * A)) := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s3
    exact row1
  -- 5. thm:prime-divides-product, from H2, 4
  have s5 : p ∣ (2 : ℤ) ∨ p ∣ M * (M * A) := by exact ((Parley.Items.Stdlib.Divisibility.thm_prime_divides_product (p := p) hH1 hH2 (m := (2 : ℤ)) (n := M * (M * A)))).mp s4
  -- 6. mun:disjunctive-syllogism-left, from H3, 5
  have s6 : p ∣ M * (M * A) := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := p ∣ (2 : ℤ)) (Q := p ∣ M * (M * A)) s5 hH3)
  -- 7. thm:prime-divides-product, from H2, 6
  have s7 : p ∣ M ∨ p ∣ M * A := by exact ((Parley.Items.Stdlib.Divisibility.thm_prime_divides_product (p := p) hH1 hH2 (m := M) (n := M * A))).mp s6
  -- 8. mun:disjunctive-syllogism-left, from H5, 7
  have s8 : p ∣ M * A := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := p ∣ M) (Q := p ∣ M * A) s7 hH5)
  -- 9. thm:prime-divides-product, from H2, 8
  have s9 : p ∣ M ∨ p ∣ A := by exact ((Parley.Items.Stdlib.Divisibility.thm_prime_divides_product (p := p) hH1 hH2 (m := M) (n := A))).mp s8
  -- 10. mun:disjunctive-syllogism-left, from H5, 9
  have s10 : p ∣ A := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := p ∣ M) (Q := p ∣ A) s9 hH5)
  -- 11. mun:divides-multiple, from 10
  have s11 : p ∣ A * (2 * y * M + M ^ 2) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := p) (a := A) (x := 2 * y * M + M ^ 2) s10)
  -- 12. mun:divides-difference, from 1, 11
  have s12 : p ∣ A * (y + M) ^ 2 + B * (y + M) + C - (A * y ^ 2 + B * y + C) - A * (2 * y * M + M ^ 2) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_difference (d := p) (a := A * (y + M) ^ 2 + B * (y + M) + C - (A * y ^ 2 + B * y + C)) (b := A * (2 * y * M + M ^ 2)) s1 s11)
  -- 13. substitute
  have s13 : p ∣ M * B := by
    have c1 : A * (y + M) ^ 2 + B * (y + M) + C - (A * y ^ 2 + B * y + C) - A * (2 * y * M + M ^ 2) = M * B := by ring1
    have row1 : p ∣ M * B := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s12
    exact row1
  -- 14. thm:prime-divides-product, from H2, 13
  have s14 : p ∣ M ∨ p ∣ B := by exact ((Parley.Items.Stdlib.Divisibility.thm_prime_divides_product (p := p) hH1 hH2 (m := M) (n := B))).mp s13
  -- 15. mun:disjunctive-syllogism-left, from H5, 14
  have s15 : p ∣ B := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := p ∣ M) (Q := p ∣ B) s14 hH5)
  -- 16. mun:divides-multiple, from 10
  have s16 : p ∣ A * y ^ 2 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := p) (a := A) (x := y ^ 2) s10)
  -- 17. mun:divides-multiple, from 15
  have s17 : p ∣ B * y := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := p) (a := B) (x := y) s15)
  -- 18. mun:divides-sum, from 16, 17
  have s18 : p ∣ A * y ^ 2 + B * y := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := p) (a := A * y ^ 2) (b := B * y) s16 s17)
  -- 19. mun:divides-difference, from H10, 18
  have s19 : p ∣ A * y ^ 2 + B * y + C - (A * y ^ 2 + B * y) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_difference (d := p) (a := A * y ^ 2 + B * y + C) (b := A * y ^ 2 + B * y) hH10 s18)
  -- 20. substitute
  have s20 : p ∣ C := by
    have c1 : A * y ^ 2 + B * y + C - (A * y ^ 2 + B * y) = C := by ring1
    have row1 : p ∣ C := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s19
    exact row1
  -- 21. join 10, 15, 20
  exact ⟨⟨s10, s15⟩, s20⟩

end Parley.Proofs.Annals.QuadraticAvoids.PrimeDividesThreeValues
