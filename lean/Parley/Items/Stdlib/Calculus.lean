module

public import Calculus
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Defs
public import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.UniformSpace.Defs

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

theorem def_tends_to (x : ℤ → ℝ) (L : ℝ) :
    Filter.Tendsto (fun n : ℤ => (x n : ℝ)) Filter.atTop (nhds L) ↔ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n - L) < ε))) :=
  LeanBridges.Calculus.tends_to x L

theorem def_series_sum (t : ℤ → ℝ) (L : ℝ) (h2 : Filter.Tendsto (fun n : ℤ => (∑ k ∈ Finset.Icc (1 : ℤ) n, (t k : ℝ) : ℝ)) Filter.atTop (nhds L)) :
    Filter.limUnder Filter.atTop (fun n : ℤ => ∑ k ∈ Finset.Icc (1 : ℤ) n, (t k : ℝ)) = L :=
  LeanBridges.Calculus.series_sum t L h2

theorem def_series_sum_from_zero (t : ℤ → ℝ) (L : ℝ) (h2 : Filter.Tendsto (fun n : ℤ => (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ) : ℝ)) Filter.atTop (nhds L)) :
    Filter.limUnder Filter.atTop (fun n : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ)) = L :=
  LeanBridges.Calculus.series_sum_from_zero t L h2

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

theorem thm_limit_at_most (x : ℤ → ℝ) (L : ℝ) (h2 : Filter.Tendsto (fun n : ℤ => (x n : ℝ)) Filter.atTop (nhds L)) (B : ℝ) (N : ℤ) (h4 : 0 < N) (h5 : ∀ n : ℤ, 0 < n → n ≥ N → x n ≤ B) :
    L ≤ B :=
  le_of_tendsto h2 (Filter.eventually_atTop.2 ⟨N, fun n hn => h5 n (by omega) hn⟩)

theorem thm_limit_at_least (x : ℤ → ℝ) (L : ℝ) (h2 : Filter.Tendsto (fun n : ℤ => (x n : ℝ)) Filter.atTop (nhds L)) (B : ℝ) (N : ℤ) (h4 : 0 < N) (h5 : ∀ n : ℤ, 0 < n → n ≥ N → B ≤ x n) :
    B ≤ L :=
  ge_of_tendsto h2 (Filter.eventually_atTop.2 ⟨N, fun n hn => h5 n (by omega) hn⟩)

theorem mun_first_terms_bounded (x : ℤ → ℝ) :
    ∀ K : ℤ, 0 < K → (∃ C : ℝ, ∀ m : ℤ, m ∈ Finset.Icc 1 K → abs (x m) ≤ C) :=
  fun K _ => ⟨∑ m ∈ Finset.Icc 1 (K : ℤ), |x m|, fun m hm => Finset.single_le_sum (f := fun m => |x m|) (fun i _ => abs_nonneg _) hm⟩

theorem thm_convergent_abs_bounded (x : ℤ → ℝ) (L : ℝ) (h2 : Filter.Tendsto (fun n : ℤ => (x n : ℝ)) Filter.atTop (nhds L)) :
    ∃ B : ℝ, ∀ m : ℤ, 0 < m → abs (x m) ≤ B :=
  by have h := h2.comp tendsto_natCast_atTop_atTop; obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ h); exact ⟨C, fun m hm => by have := hC _ ⟨m.toNat, rfl⟩; simpa [Real.norm_eq_abs, Int.toNat_of_nonneg hm.le] using this⟩

theorem thm_convergent_bounded (x : ℤ → ℝ) (L : ℝ) (h2 : Filter.Tendsto (fun n : ℤ => (x n : ℝ)) Filter.atTop (nhds L)) :
    ∃ B : ℝ, ∀ m : ℤ, 0 < m → x m ≤ B :=
  by have h := h2.comp tendsto_natCast_atTop_atTop; obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ h); exact ⟨C, fun m hm => le_trans (le_abs_self _) (by have := hC _ ⟨m.toNat, rfl⟩; simpa [Real.norm_eq_abs, Int.toNat_of_nonneg hm.le] using this)⟩

theorem thm_monotone_limit (x : ℤ → ℝ) (h1 : ∀ n : ℤ, 0 < n → x n ≤ x (n + 1)) (B : ℝ) (h3 : ∀ n : ℤ, 0 < n → x n ≤ B) :
    ∃ L : ℝ, Filter.Tendsto (fun n : ℤ => (x n : ℝ)) Filter.atTop (nhds L) :=
  by have hmono : Monotone (fun n : ℤ => x (max n 1)) := (monotone_int_of_le_succ (fun n => by rcases le_or_gt n 0 with h | h; (rw [max_eq_right (by omega), max_eq_right (by omega)]); (rw [max_eq_left (by omega), max_eq_left (by omega)]; exact h1 n h))); have hbdd : BddAbove (Set.range fun n : ℤ => x (max n 1)) := ⟨B, by rintro _ ⟨n, rfl⟩; exact h3 _ (by omega)⟩; exact ⟨⨆ n : ℤ, x (max n 1), (tendsto_atTop_ciSup hmono hbdd).congr' (Filter.eventually_atTop.2 ⟨1, fun n hn => by simp only [max_eq_left hn]⟩)⟩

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
