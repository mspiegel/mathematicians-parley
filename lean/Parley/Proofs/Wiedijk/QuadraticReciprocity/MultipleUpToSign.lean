module

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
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
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.MultipleUpToSign

lemma multiple_up_to_sign (n : ℤ) (hH1 : 0 < n) (h : ℤ) (hH2 : 0 < h) (a : ℤ) (g : ℤ → ℤ) (hD1 : ∀ x : ℤ, x ∈ Finset.Icc (1 : ℤ) h → g x = @ite _ (2 * (a * x % n) > n) (Classical.propDecidable (2 * (a * x % n) > n)) (n - a * x % n) (a * x % n)) :
    (∀ x : ℤ, x ∈ Finset.Icc 1 h → 2 * (a * x % n) > n → a * x ≡ -1 * g x [ZMOD n]) ∧ (∀ x : ℤ, x ∈ Finset.Icc 1 h → ¬ 2 * (a * x % n) > n → a * x ≡ g x [ZMOD n]) := by
  -- 1. proof
  have s1 : ∀ x : ℤ, x ∈ Finset.Icc 1 h → 2 * (a * x % n) > n → a * x ≡ -1 * g x [ZMOD n] := by
    intro x hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    intro hA1
    -- 1.1. D1, from A1, K1
    have s1_1 : g x = n - a * x % n := by simp (disch := omega) only [hD1 _ hK1, ↓ite_eq_left hA1]
    -- 1.2. mun:mod-congruent
    have s1_2 : a * x ≡ a * x % n [ZMOD n] := by exact (Parley.Items.Stdlib.Divisibility.mun_mod_congruent (x := a * x) (n := n) hH1)
    -- 1.3. def:congruent-mod, from 1.2
    have s1_3 : n ∣ a * x - a * x % n := by exact ((Parley.Items.Stdlib.Divisibility.def_congruent_mod (n := n) (a := a * x) (b := a * x % n))).mp s1_2
    -- 1.4. mun:divides-self
    have s1_4 : n ∣ n := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := n))
    -- 1.5. mun:divides-sum, from 1.3, 1.4
    have s1_5 : n ∣ a * x - a * x % n + n := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := n) (a := a * x - a * x % n) (b := n) s1_3 s1_4)
    -- 1.6. substitute
    have s1_6 : n ∣ a * x - -1 * (n - a * x % n) := by
      have c1 : a * x - a * x % n + n = a * x - -1 * (n - a * x % n) := by ring1
      have row1 : n ∣ a * x - -1 * (n - a * x % n) := Eq.subst (motive := (fun t : ℤ => n ∣ t)) c1 s1_5
      exact row1
    -- 1.7. def:congruent-mod, from 1.6
    have s1_7 : a * x ≡ -1 * (n - a * x % n) [ZMOD n] := ((Parley.Items.Stdlib.Divisibility.def_congruent_mod (n := n) (a := a * x) (b := -1 * (n - a * x % n)))).mpr s1_6
    -- 1.8. substitute g(x) = n − (a·x) mod n (line 1.1) into line 1.7
    exact Eq.subst (motive := (fun t : ℤ => a * x ≡ -1 * t [ZMOD n])) s1_1.symm s1_7
  -- 2. proof
  have s2 : ∀ x : ℤ, x ∈ Finset.Icc 1 h → ¬ 2 * (a * x % n) > n → a * x ≡ g x [ZMOD n] := by
    intro x hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    intro hA2
    -- 2.1. D1, from A2, K2
    have s2_1 : g x = a * x % n := by simp (disch := omega) only [hD1 _ hK2, ↓ite_eq_right hA2]
    -- 2.2. mun:mod-congruent
    have s2_2 : a * x ≡ a * x % n [ZMOD n] := by exact (Parley.Items.Stdlib.Divisibility.mun_mod_congruent (x := a * x) (n := n) hH1)
    -- 2.3. substitute g(x) = (a·x) mod n (line 2.1) into line 2.2
    exact Eq.subst (motive := (fun t : ℤ => a * x ≡ t [ZMOD n])) s2_1.symm s2_2
  -- 3. join 1, 2
  have s3a : ∀ x : ℤ, x ∈ Finset.Icc 1 h → 2 * (a * x % n) > n → a * x ≡ -1 * g x [ZMOD n] := s1
  have s3b : ∀ x : ℤ, x ∈ Finset.Icc 1 h → ¬ 2 * (a * x % n) > n → a * x ≡ g x [ZMOD n] := s2
  exact ⟨s3a, s3b⟩

end Parley.Proofs.Wiedijk.QuadraticReciprocity.MultipleUpToSign
