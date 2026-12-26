module

public import Functions
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF

/-! Written from proofs/hammack/fibonacci-numbers.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.FibonacciNumbers.FibonacciNatural

theorem fibonacci_natural (F : ℤ → ℤ) (G : ℤ → ℤ) (hD1 : F 0 = (0 : ℤ) ∧ G 0 = (1 : ℤ) ∧ (∀ k : ℤ, 0 ≤ k → F (k + 1) = G k) ∧ (∀ k : ℤ, 0 ≤ k → G (k + 1) = F k + G k)) :
    (∀ k : ℤ, 0 ≤ k → 0 ≤ F k ∧ 0 ≤ G k) := by
  -- the theorem. induction on k starting at 0
  intro k h_k
  replace h_k : 0 ≤ k := by omega
  induction k, h_k using LeanBridges.Functions.le_induction with
  | base =>
    -- 1. D1
    have s1 : F 0 = 0 := by have hyp := hD1.1; ring_nf at hyp ⊢; linarith
    -- 2. D1
    have s2 : G 0 = 1 := by have hyp := hD1.2.1; ring_nf at hyp ⊢; linarith
    -- 3. membership, from 1
    have s3 : 0 ≤ F 0 := le_of_le_of_eq (by norm_num) (s1).symm
    -- 4. membership, from 2
    have s4 : 0 ≤ G 0 := le_of_le_of_eq (by norm_num) (s2).symm
    -- 5. join 3, 4
    exact ⟨s3, s4⟩
  | succ k hK hIH =>
    -- 6. D1
    have s6 : F (k + 1) = G k := by have hyp := hD1.2.2.1 k hK; ring_nf at hyp ⊢; linarith
    -- 7. D1
    have s7 : G (k + 1) = F k + G k := by have hyp := hD1.2.2.2 k hK; ring_nf at hyp ⊢; linarith
    -- 8. membership, from IH, 6
    have s8 : 0 ≤ F (k + 1) := le_of_le_of_eq (hIH.2) (s6).symm
    -- 9. membership, from IH, 7
    have s9 : 0 ≤ G (k + 1) := le_of_le_of_eq (add_nonneg (hIH.1) (hIH.2)) (s7).symm
    -- 10. join 8, 9
    exact ⟨s8, s9⟩

end Parley.Proofs.Hammack.FibonacciNumbers.FibonacciNatural
