module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Integrals
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.FundamentalCalculus.ChangeOverPieces
public import Parley.Proofs.Wiedijk.FundamentalCalculus.LengthOfThePieces
public import Parley.Proofs.Wiedijk.FundamentalCalculus.PieceCloseToChange
public import Parley.Proofs.Wiedijk.FundamentalCalculus.StepEnds
public import Parley.Stdlib.Sums.SumAbsAtMost

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.SumCloseToChange

lemma sum_close_to_change (a : ℝ) (b : ℝ) (f : ℝ → ℝ) (hH3 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (F : ℝ → ℝ) (hH4 : Set.MapsTo F (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε)))) (hH6 : ∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((F d - F x) / (d - x) - f x) < ε))) (η : ℝ) (δ : ℝ) (hH9 : ∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), abs (x - y) < δ → abs (f x - f y) < η) (n : ℤ) (hH10 : 0 < n) (p : ℤ → ℝ) (hH11 : Set.MapsTo p (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ)) (t : ℤ → ℝ) (hH12 : Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ)) (hH13 : (p 0 = a ∧ p n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ p k - p (k - 1) ∧ p k - p (k - 1) < δ)) (hH14 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → p (k - 1) ≤ t k ∧ t k ≤ p k) (ε : ℝ) (hH16 : η * (b - a) < ε) :
    abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) : ℝ)) - (F b - F a)) < ε := by
  -- 1. def:division, from H13
  have s1 : (p 0 = a ∧ p n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ p k - p (k - 1) ∧ p k - p (k - 1) < δ) := ⟨⟨hH13.1.1, hH13.1.2⟩, hH13.2⟩
  -- 2. mun:interval-real
  have s2 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  -- 3. proof
  have s3 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → k ∈ Finset.Icc (0 : ℤ) n := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 3.1. lem:step-ends, from K1
    exact (Parley.Proofs.Wiedijk.FundamentalCalculus.StepEnds.step_ends (n := n) hH10 (k := k) hK1).1
  -- 4. proof
  have s4 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → k - 1 ∈ Finset.Icc (0 : ℤ) n := by
    intro k hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 4.1. lem:step-ends, from K2
    exact (Parley.Proofs.Wiedijk.FundamentalCalculus.StepEnds.step_ends (n := n) hH10 (k := k) hK2).2
  -- 5. proof
  -- what this block shows, Lean's types give
  -- 6. proof
  -- what this block shows, Lean's types give
  -- 7. proof
  -- what this block shows, Lean's types give
  -- 8. proof
  -- what this block shows, Lean's types give
  -- 9. proof
  -- what this block shows, Lean's types give
  -- 10. proof
  have s10 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → abs (f (t k) * (p k - p (k - 1)) - (F (p k) - F (p (k - 1)))) ≤ η * (p k - p (k - 1)) := by
    intro k hK8
    have hK8_bounds := Finset.mem_Icc.mp hK8
    -- 10.1. instantiate k := k in H14, from K8
    have s10_1 : p (k - 1) ≤ t k ∧ t k ≤ p k := by exact (hH14 k hK8)
    -- 10.2. instantiate k := k in line 1, from K8
    have s10_2 : 0 ≤ p k - p (k - 1) ∧ p k - p (k - 1) < δ := by exact (s1.2 k hK8)
    -- 10.3. lem:piece-close-to-change u := p(k − 1), v := p(k), s := t(k), from H5, H6, H9, 10.1, 10.2
    have r599_1 : p (k - 1) ∈ (Set.Icc a b : Set ℝ) := hH11 (Finset.mem_Icc.mp (s4 k hK8))
    have r599_2 : p k ∈ (Set.Icc a b : Set ℝ) := hH11 (Finset.mem_Icc.mp (s3 k hK8))
    have r599_3 : t k ∈ (Set.Icc a b : Set ℝ) := hH12 (Finset.mem_Icc.mp hK8)
    exact (Parley.Proofs.Wiedijk.FundamentalCalculus.PieceCloseToChange.piece_close_to_change (a := a) (b := b) (f := f) (Set.mapsTo_univ _ _) (F := F) (Set.mapsTo_univ _ _) hH5 hH6 (η := η) (δ := δ) hH9 (u := p (k - 1)) r599_1 (v := p k) r599_2 (s := t k) r599_3 s10_1.1 s10_1.2 s10_2.2)
  -- 11. calculation
  have s11 : (∑ k ∈ Finset.Icc (1 : ℤ) n, (p k - p (k - 1) : ℝ)) = b - a := by
    calc (∑ k ∈ Finset.Icc (1 : ℤ) n, (p k - p (k - 1) : ℝ)) = p n - p 0 := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.LengthOfThePieces.length_of_the_pieces (X := (Set.Icc a b : Set ℝ)) s2 (n := n) hH10 (p := p) hH11)
      _ = b - p 0 := congrArg (fun u : ℝ => u - p 0) s1.1.2
      _ = b - a := congrArg (fun u : ℝ => b - u) s1.1.1
  -- 12. calculation
  have s12 : (∑ k ∈ Finset.Icc (1 : ℤ) n, (F (p k) - F (p (k - 1)) : ℝ)) = F b - F a := by
    calc (∑ k ∈ Finset.Icc (1 : ℤ) n, (F (p k) - F (p (k - 1)) : ℝ)) = F (p n) - F (p 0) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.ChangeOverPieces.change_over_pieces (X := (Set.Icc a b : Set ℝ)) (G := F) (Set.mapsTo_univ _ _) (n := n) hH10 (p := p) hH11)
      _ = F b - F (p 0) := congrArg (fun u : ℝ => F u - F (p 0)) s1.1.2
      _ = F b - F a := congrArg (fun u : ℝ => F b - F u) s1.1.1
  -- 13. proof
  -- what this block shows, Lean's types give
  -- 14. proof
  -- what this block shows, Lean's types give
  -- 15. thm:sum-abs-at-most a := 1, b := n, from 10, 13, 14
  have s15 : abs (∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) - (F (p k) - F (p (k - 1))) : ℝ)) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) n, (η * (p k - p (k - 1)) : ℝ)) := by exact (Parley.Stdlib.Sums.SumAbsAtMost.sum_abs_at_most (a := (1 : ℤ)) (b := n) (t := (fun k : ℤ => f (t k) * (p k - p (k - 1)) - (F (p k) - F (p (k - 1))))) (u := (fun k : ℤ => η * (p k - p (k - 1)))) s10)
  -- 16. mun:sum-difference a := 1, b := n, from 8, 9
  have s16 : (∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) - (F (p k) - F (p (k - 1))) : ℝ)) = (∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) : ℝ)) - (∑ k ∈ Finset.Icc (1 : ℤ) n, (F (p k) - F (p (k - 1)) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_difference (t := (fun k : ℤ => f (t k) * (p k - p (k - 1)))) (u := (fun k : ℤ => F (p k) - F (p (k - 1)))) (a := (1 : ℤ)) (b := n))
  -- 17. substitute
  have s17 : abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) : ℝ)) - (F b - F a)) ≤ η * (b - a) := by
    have c1 : (∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) - (F (p k) - F (p (k - 1))) : ℝ)) = (∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) : ℝ)) - (∑ k ∈ Finset.Icc (1 : ℤ) n, (F (p k) - F (p (k - 1)) : ℝ)) := congrArg (fun u : ℝ => u) s16
    have row1 : abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) : ℝ)) - (∑ k ∈ Finset.Icc (1 : ℤ) n, (F (p k) - F (p (k - 1)) : ℝ))) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) n, (η * (p k - p (k - 1)) : ℝ)) := Eq.subst (motive := (fun u : ℝ => abs u ≤ (∑ k ∈ Finset.Icc (1 : ℤ) n, (η * (p k - p (k - 1)) : ℝ)))) c1 s15
    have c2 : (∑ k ∈ Finset.Icc (1 : ℤ) n, (F (p k) - F (p (k - 1)) : ℝ)) = F b - F a := congrArg (fun u : ℝ => u) s12
    have row2 : abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) : ℝ)) - (F b - F a)) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) n, (η * (p k - p (k - 1)) : ℝ)) := Eq.subst (motive := (fun u : ℝ => abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) : ℝ)) - u) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) n, (η * (p k - p (k - 1)) : ℝ)))) c2 row1
    have c3 : (∑ k ∈ Finset.Icc (1 : ℤ) n, (η * (p k - p (k - 1)) : ℝ)) = η * (∑ k ∈ Finset.Icc (1 : ℤ) n, (p k - p (k - 1) : ℝ)) := by
      have hI : η * (∑ c ∈ Finset.Icc (1 : ℤ) n, (p c - p (c - 1) : ℝ)) = (∑ d ∈ Finset.Icc (1 : ℤ) n, (η * (p d - p (d - 1)) : ℝ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_scaled (t := (fun k : ℤ => p k - p (k - 1))) (a := (1 : ℤ)) (b := n) (c := η)))
      exact hI.symm
    have row3 : abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) : ℝ)) - (F b - F a)) ≤ η * (∑ k ∈ Finset.Icc (1 : ℤ) n, (p k - p (k - 1) : ℝ)) := Eq.subst (motive := (fun u : ℝ => abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) : ℝ)) - (F b - F a)) ≤ u)) c3 row2
    have c4 : (∑ k ∈ Finset.Icc (1 : ℤ) n, (p k - p (k - 1) : ℝ)) = b - a := congrArg (fun u : ℝ => u) s11
    have row4 : abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) : ℝ)) - (F b - F a)) ≤ η * (b - a) := Eq.subst (motive := (fun u : ℝ => abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) : ℝ)) - (F b - F a)) ≤ η * u)) c4 row3
    exact row4
  -- 18. mun:sum-real a := 1, b := n, from 9
  -- 19. mun:sum-real a := 1, b := n, from 8
  -- 20. substitute Σ(k = 1 to n) (F(p(k)) − F(p(k − 1))) = F(b) − F(a) (line 12) into line 19
  -- 21. mun:abs-real x := Σ(k = 1 to n) f(t(k))·(p(k) − p(k − 1)) − (F(b) − F(a))
  -- 22. transitivity, from H16, 17
  exact lt_of_le_of_lt s17 hH16

end Parley.Proofs.Wiedijk.FundamentalCalculus.SumCloseToChange
