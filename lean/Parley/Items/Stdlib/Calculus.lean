module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Defs
public import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar

/-! Written from corpus/stdlib/calculus.records by parley build lean. -/

public section

namespace Parley.Items.Stdlib.Calculus

theorem def_interval (x : ℝ) (a : ℝ) (b : ℝ) :
    x ∈ (Set.Icc a b : Set ℝ) ↔ (True ∧ a ≤ x) ∧ x ≤ b :=
  by simp [Set.mem_Icc]

theorem def_open_interval (x : ℝ) (a : ℝ) (b : ℝ) :
    x ∈ (Set.Ioo a b : Set ℝ) ↔ (True ∧ a < x) ∧ x < b :=
  by (simp_all; done)

theorem mun_interval_real (a : ℝ) (b : ℝ) :
    (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) :=
  Set.subset_univ _

theorem mun_open_interval_real (a : ℝ) (b : ℝ) :
    (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) :=
  by (simp_all; done)

theorem mun_closed_within_open (p : ℝ) (q : ℝ) (a : ℝ) (b : ℝ) (h3 : p ∈ (Set.Ioo a b : Set ℝ)) (h4 : q ∈ (Set.Ioo a b : Set ℝ)) :
    (Set.Icc p q : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) :=
  Set.Icc_subset_Ioo h3.1 h4.2

theorem axi_completeness (S : Set ℝ) (h1 : S ⊆ (Set.univ : Set ℝ)) (h2 : ∃ s ∈ S, True) (h3 : ∃ u : ℝ, ∀ s ∈ S, s ≤ u) :
    ∃ c : ℝ, (∀ s ∈ S, s ≤ c) ∧ (∀ u : ℝ, (∀ s ∈ S, s ≤ u) → c ≤ u) :=
  by obtain ⟨s, hs, -⟩ := h2; obtain ⟨u, hu⟩ := h3; exact ⟨sSup S, fun x hx => le_csSup ⟨u, fun y hy => hu y hy⟩ hx, fun v hv => csSup_le ⟨s, hs⟩ (fun y hy => hv y hy)⟩

theorem mun_integer_sup_member (S : Set ℤ) (h1 : S ⊆ (Set.univ : Set ℤ)) (h2 : ∃ s ∈ S, True) (h3 : ∃ u : ℤ, ∀ s ∈ S, s ≤ u) :
    sSup S ∈ S :=
  Int.csSup_mem (h2.imp fun _ h => h.1) h3

theorem mun_integer_sup_above (S : Set ℤ) (x : ℤ) (h1 : S ⊆ (Set.univ : Set ℤ)) (h2 : ∃ u : ℤ, ∀ s ∈ S, s ≤ u) (h3 : x ∈ S) :
    x ≤ sSup S :=
  le_csSup h2 h3

theorem mun_integral_point (f : ℝ → ℝ) (X : Set ℝ) (a : ℝ) :
    (∫ t in a..a, (f t : ℝ)) = 0 :=
  by (simp_all; done)

theorem mun_first_terms_bounded (x : ℤ → ℝ) :
    ∀ K : ℤ, 0 < K → (∃ C : ℝ, ∀ m : ℤ, m ∈ Finset.Icc 1 K → abs (x m) ≤ C) :=
  fun K _ => ⟨∑ m ∈ Finset.Icc 1 (K : ℤ), |x m|, fun m hm => Finset.single_le_sum (f := fun m => |x m|) (fun i _ => abs_nonneg _) hm⟩

theorem def_upper_bound {K : Type*} [CommRing K] [IsDomain K] [LinearOrder K] [IsStrictOrderedRing K] (S : Set K) (u : K) :
    (∀ s ∈ S, s ≤ u) ↔ (∀ s ∈ S, s ≤ u) :=
  Iff.rfl

theorem def_least_upper_bound {K : Type*} [CommRing K] [IsDomain K] [LinearOrder K] [IsStrictOrderedRing K] [CharZero K] (S : Set K) (c : K) :
    (∀ s ∈ S, s ≤ c) ∧ (∀ u : K, (∀ s ∈ S, s ≤ u) → c ≤ u) ↔ (∀ s ∈ S, s ≤ c) ∧ (∀ u : K, (∀ s ∈ S, s ≤ u) → c ≤ u) :=
  Iff.rfl

theorem def_open (U : Set ℝ) :
    U ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ U, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ U) ↔ U ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ U, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ U) :=
  Iff.rfl

theorem def_between_numbers {K : Type*} [CommRing K] [IsDomain K] [LinearOrder K] [IsStrictOrderedRing K] (c : K) (x : K) (ξ : K) :
    c < ξ ∧ ξ < x ∨ x < ξ ∧ ξ < c ↔ c < ξ ∧ ξ < x ∨ x < ξ ∧ ξ < c :=
  Iff.rfl

end Parley.Items.Stdlib.Calculus
