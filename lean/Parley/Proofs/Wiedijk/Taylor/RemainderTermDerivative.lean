module

public import Counting
public import PowerTactics
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativeCombination
public import Parley.Stdlib.Derivatives.DerivativePower
public import Parley.Stdlib.Derivatives.DerivativeShift

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.RemainderTermDerivative

theorem remainder_term_derivative (c : ℝ) (K : ℝ) (n : ℤ) (hH3 : 0 ≤ n) (r : ℝ → ℝ) (hH5 : ∀ t : ℝ, r t = K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (t - c) ^ (n + 1).toNat) :
    (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((r a - r x) / (a - x) - K / (LeanBridges.Counting.factorial n : ℝ) * (x - c) ^ n.toNat) < ε))) := by
  set p : ℝ → ℝ := fun t : ℝ => t ^ (n + 1).toNat with hD1
  set s : ℝ → ℝ := fun t : ℝ => (t - c) ^ (n + 1).toNat with hD2
  -- 1. D1
  have s1 : ∀ t : ℝ, p t = t ^ (n + 1).toNat := by simp (disch := omega) only [hD1, implies_true]
  -- 2. mun:function-into
  -- 3. mun:function-into
  -- 4. proof
  have s4 : ∀ t : ℝ, s t = p (t - c) := by
    intro t
    -- 4.1. calculation
    calc s t = (t - c) ^ (n + 1).toNat := by simp (disch := omega) only [hD2]
      _ = p (t - c) := by simp (disch := omega) only [hD1]
  -- 5. mun:subset-self X := ℝ
  have s5 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 6. mun:nat0-successor k := n
  have s6 : 0 < n + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := n) hH3)
  -- 7. def:factorial
  have s7 : (LeanBridges.Counting.factorial (n + 1) : ℤ) = (LeanBridges.Counting.factorial n : ℤ) * (n + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := n) hH3)
  -- 8. proof
  intro x
  -- 8.1. mun:open-interval-real a := (x − c) − 1, b := (x − c) + 1
  have s8_1 : (Set.Ioo (x - c - 1) (x - c + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := x - c - 1) (b := x - c + 1))
  -- 8.2. thm:derivative-power D := ℝ, h := p, n := n + 1, c := x − c, r := 1, from 1, 2, 5, 6, 8.1
  have r520_1 : 0 ≤ n + 1 - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := n + 1) s6)
  have s8_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - c - δ) (x - c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - (x - c)) ∧ abs (a - (x - c)) < δ → abs ((p a - p (x - c)) / (a - (x - c)) - ((n : ℝ) + 1) * (x - c) ^ (n + 1 - 1)) < ε)) := by (have h := (Parley.Stdlib.Derivatives.DerivativePower.derivative_power (D := (Set.univ : Set ℝ)) s5 (h := p) (Set.mapsTo_univ _ _) (n := n + 1) s6 (c := x - c) (r := (1 : ℝ)) (by norm_num) s8_1 (by simpa only [Set.mem_univ, forall_const] using s1)); simp only [parley_zpow_toNat (n := n + 1 - 1) (h := r520_1)] at h ⊢; exact_mod_cast h)
  -- 8.3. thm:derivative-shift g := p, h := s, b := c, c := x, from 2, 3, 4, 8.2
  have r524_1 : 0 ≤ n + 1 - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := n + 1) s6)
  have s8_3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((s a - s x) / (a - x) - ((n : ℝ) + 1) * (x - c) ^ (n + 1 - 1)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeShift.derivative_shift (g := p) (h := s) (b := c) (c := x) (L := ((n : ℝ) + 1) * (x - c) ^ (n + 1 - 1)) s4 s8_2)
  -- 8.4. substitute
  have s8_4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((s a - s x) / (a - x) - ((n : ℝ) + 1) * (x - c) ^ n.toNat) < ε)) := by
    have c1 : n + 1 - 1 = n := by ring1
    have row1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((s a - s x) / (a - x) - ((n : ℝ) + 1) * (x - c) ^ n.toNat) < ε)) := by (have h := Eq.subst (motive := (fun t : ℤ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((s a - s x) / (a - x) - ((n : ℝ) + 1) * (x - c) ^ t) < ε)))) c1 s8_3; simp only [parley_zpow_toNat (n := n) (h := hH3)] at h ⊢; exact_mod_cast h)
    exact row1
  -- 8.5. proof
  have s8_5 : ∀ t : ℝ, r t = K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * s t - 0 * s t := by
    intro t
    -- 8.5.1. calculation
    calc r t = K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (t - c) ^ (n + 1).toNat := by exact (hH5 t)
      _ = K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * s t := by simp (disch := omega) only [hD2]
      _ = K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * s t - 0 * s t := by have hz1 : (LeanBridges.Counting.factorial (n + 1) : ℝ) ≠ 0 := (by positivity); field
  -- 8.6. mun:derivative-combination D := ℝ, f := s, g := s, h := r, c := x, p := K/(n + 1)!, q := 0, L := (n + 1)·(x − c)ⁿ, M := (n + 1)·(x − c)ⁿ, from H4, 3, 5, 8.4, 8.5
  have s8_6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((r a - r x) / (a - x) - (K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (((n : ℝ) + 1) * (x - c) ^ n.toNat) - 0 * (((n : ℝ) + 1) * (x - c) ^ n.toNat))) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeCombination.derivative_combination (D := (Set.univ : Set ℝ)) s5 (f := s) (Set.mapsTo_univ _ _) (g := s) (Set.mapsTo_univ _ _) (h := r) (Set.mapsTo_univ _ _) (c := x) (Set.mem_univ _) (p := K / (LeanBridges.Counting.factorial (n + 1) : ℝ)) (q := (0 : ℝ)) (L := ((n : ℝ) + 1) * (x - c) ^ n.toNat) (M := ((n : ℝ) + 1) * (x - c) ^ n.toNat) (by simpa only [Set.mem_univ, forall_const] using s8_5) s8_4 s8_4)
  -- 8.7. calculation
  have r547_1 : 0 < n + 1 := by exact s6
  have s8_7 : K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (((n : ℝ) + 1) * (x - c) ^ n.toNat) - 0 * (((n : ℝ) + 1) * (x - c) ^ n.toNat) = K / (LeanBridges.Counting.factorial n : ℝ) * (x - c) ^ n.toNat := by
    calc K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (((n : ℝ) + 1) * (x - c) ^ n.toNat) - 0 * (((n : ℝ) + 1) * (x - c) ^ n.toNat) = K / ((LeanBridges.Counting.factorial n : ℝ) * ((n : ℝ) + 1)) * (((n : ℝ) + 1) * (x - c) ^ n.toNat) - 0 * (((n : ℝ) + 1) * (x - c) ^ n.toNat) := by
          have e_w : (LeanBridges.Counting.factorial (n + 1) : ℝ) = (LeanBridges.Counting.factorial n : ℝ) * ((n : ℝ) + 1) := by have h := congrArg (fun x : ℤ => (x : ℝ)) s7; push_cast at h ⊢; linear_combination h
          exact congrArg (fun t : ℝ => K / t * (((n : ℝ) + 1) * (x - c) ^ n.toNat) - 0 * (((n : ℝ) + 1) * (x - c) ^ n.toNat)) e_w
      _ = K / (LeanBridges.Counting.factorial n : ℝ) * (x - c) ^ n.toNat := by have hz1 : (LeanBridges.Counting.factorial n : ℝ) ≠ 0 := (by positivity); have hz2 : (n : ℝ) + 1 ≠ 0 := (by exact_mod_cast r547_1.ne'); field
  -- 8.8. substitute K/(n + 1)!·((n + 1)·(x − c)ⁿ) − 0·((n + 1)·(x − c)ⁿ) = K/n!·(x − c)ⁿ (line 8.7) into line 8.6
  exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((r a - r x) / (a - x) - t) < ε)))) s8_7 s8_6

end Parley.Proofs.Wiedijk.Taylor.RemainderTermDerivative
