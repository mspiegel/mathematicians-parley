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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Reasoning
public import Parley.Proofs.Wiedijk.DivisibilityByThree.CongruentTimes

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.SameUpToSign

lemma same_up_to_sign (n : ℤ) (hH1 : 0 < n) (u : ℤ) (v : ℤ) (d : ℤ) (hH5 : u ≡ d [ZMOD n] ∨ u ≡ -1 * d [ZMOD n]) (hH6 : v ≡ d [ZMOD n] ∨ v ≡ -1 * d [ZMOD n]) :
    (u ≡ v [ZMOD n] ∨ u ≡ -v [ZMOD n]) := by
  -- the theorem. cases, from H5
  rcases hH5 with hC1 | hC4
  · skip
    -- 1. cases, from H6
    rcases hH6 with hC2 | hC3
    · skip
      -- 1.1. calculation
      have s1_1 : u ≡ v [ZMOD n] := by
        calc u ≡ d [ZMOD n] := hC1
          _ ≡ v [ZMOD n] := hC2.symm
      -- 1.2. mun:or-left, from 1.1
      exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := u ≡ v [ZMOD n]) (Q := u ≡ -v [ZMOD n]) s1_1)
    · skip
      -- 1.3. thm:congruent-times c := −1, from C3
      have s1_3 : v * -1 ≡ -1 * d * -1 [ZMOD n] := by exact (Parley.Proofs.Wiedijk.DivisibilityByThree.CongruentTimes.congruent_times (a := v) (b := -1 * d) (c := (-1 : ℤ)) (n := n) hH1 hC3)
      -- 1.4. substitute
      have s1_4 : -v ≡ d [ZMOD n] := by
        have c1 : v * -1 = -v := by ring1
        have row1 : -v ≡ -1 * d * -1 [ZMOD n] := Eq.subst (motive := (fun t : ℤ => t ≡ -1 * d * -1 [ZMOD n])) c1 s1_3
        have c2 : -1 * d * -1 = d := by ring1
        have row2 : -v ≡ d [ZMOD n] := Eq.subst (motive := (fun t : ℤ => -v ≡ t [ZMOD n])) c2 row1
        exact row2
      -- 1.5. calculation
      have s1_5 : u ≡ -v [ZMOD n] := by
        calc u ≡ d [ZMOD n] := hC1
          _ ≡ -v [ZMOD n] := s1_4.symm
      -- 1.6. mun:or-right, from 1.5
      exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := u ≡ v [ZMOD n]) (Q := u ≡ -v [ZMOD n]) s1_5)
  · skip
    -- 2. cases, from H6
    rcases hH6 with hC5 | hC6
    · skip
      -- 2.1. thm:congruent-times c := −1, from C5
      have s2_1 : v * -1 ≡ d * -1 [ZMOD n] := by exact (Parley.Proofs.Wiedijk.DivisibilityByThree.CongruentTimes.congruent_times (a := v) (b := d) (c := (-1 : ℤ)) (n := n) hH1 hC5)
      -- 2.2. substitute
      have s2_2 : -v ≡ -1 * d [ZMOD n] := by
        have c1 : v * -1 = -v := by ring1
        have row1 : -v ≡ d * -1 [ZMOD n] := Eq.subst (motive := (fun t : ℤ => t ≡ d * -1 [ZMOD n])) c1 s2_1
        have c2 : d * -1 = -1 * d := by ring1
        have row2 : -v ≡ -1 * d [ZMOD n] := Eq.subst (motive := (fun t : ℤ => -v ≡ t [ZMOD n])) c2 row1
        exact row2
      -- 2.3. calculation
      have s2_3 : u ≡ -v [ZMOD n] := by
        calc u ≡ -1 * d [ZMOD n] := hC4
          _ ≡ -v [ZMOD n] := s2_2.symm
      -- 2.4. mun:or-right, from 2.3
      exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := u ≡ v [ZMOD n]) (Q := u ≡ -v [ZMOD n]) s2_3)
    · skip
      -- 2.5. calculation
      have s2_5 : u ≡ v [ZMOD n] := by
        calc u ≡ -1 * d [ZMOD n] := hC4
          _ ≡ v [ZMOD n] := hC6.symm
      -- 2.6. mun:or-left, from 2.5
      exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := u ≡ v [ZMOD n]) (Q := u ≡ -v [ZMOD n]) s2_5)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.SameUpToSign
