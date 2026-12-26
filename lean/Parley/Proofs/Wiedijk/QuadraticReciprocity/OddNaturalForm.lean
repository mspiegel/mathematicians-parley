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
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.OddNaturalForm

lemma odd_natural_form (n : ℤ) (hH1 : 0 < n) (hH2 : True ∧ ¬ (2 : ℤ) ∣ n) :
    (∃ h : ℤ, 0 ≤ h ∧ n = 2 * h + 1) := by
  -- 1. obtain h: mun:odd-form, from H2
  obtain ⟨h, s1⟩ := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := n))).mp hH2
  -- 2. inequalities, from H1
  have s2 : 1 ≤ n := by linarith only [hH1]
  -- 3. substitute n = 2h + 1 (line 1) into line 2
  have s3 : 1 ≤ 2 * h + 1 := Eq.subst (motive := (fun t : ℤ => 1 ≤ t)) s1 s2
  -- 4. inequalities
  have s4 : 0 ≤ h := by linarith only [s3]
  -- 5. mun:nat0-as-int, from 4
  have s5 : 0 ≤ h := by
    have hI : 0 ≤ h := by (have hyp := (((Parley.Items.Stdlib.Numbers.mun_nat0_as_int (n := h))).mpr ⟨⟨_, rfl⟩, s4⟩); simp only [Int.cast_id, exists_eq_right] at hyp; exact hyp)
    exact hI
  -- 6. exhibit, from 1, 5
  exact ⟨h, s5, s1⟩

end Parley.Proofs.Wiedijk.QuadraticReciprocity.OddNaturalForm
