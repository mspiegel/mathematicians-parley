module

public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Proofs.Wiedijk.FundamentalCalculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.FundamentalCalculus.HeightsHaveALeastBound
public import Parley.Proofs.Wiedijk.FundamentalCalculus.LeastBoundsEqual
public import Parley.Proofs.Wiedijk.FundamentalCalculus.RiseOfTheLeastBound

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.RisingFunction

lemma rising_function (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) :
    (∃ G : ℝ → ℝ, Set.MapsTo G (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ (∀ s ∈ (Set.Icc a b : Set ℝ), ∀ t ∈ (Set.Icc a b : Set ℝ), ∀ m : ℝ, ∀ M : ℝ, s ≤ t ∧ (∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w ∧ f w ≤ M) → (t - s) * m ≤ G t - G s ∧ G t - G s ≤ (t - s) * M)) := by
  set! G : ℝ → ℝ := fun x : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun c => (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ c) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ u) → c ≤ u)) with hD4
  -- 1. proof
  have s1 : ∀ x ∈ (Set.Icc a b : Set ℝ), True ∧ (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ G x) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ u) → G x ≤ u) := by
    intro x hK1
    -- 1.1. lem:heights-have-a-least-bound, from H3, H5, K1
    have s1_1 : ∃ c : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ c) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ u) → c ≤ u) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.HeightsHaveALeastBound.heights_have_a_least_bound (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) hH5 (x := x) hK1)
    -- 1.2. obtain c from line 1.1
    obtain ⟨c, s1_2⟩ := s1_1
    -- 1.3. mun:set-builder-subset
    have s1_3 : {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)} ⊆ (Set.univ : Set ℝ) := by simpa only [Set.sep_univ, Set.mem_ofPred_eq] using (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun y : ℝ => ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y))) (X := (Set.univ : Set ℝ)))
    -- 1.4. proof
    have s1_4 : ∀ d : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ d) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ u) → d ≤ u) → d = c := by
      intro d
      intro hK3
      -- 1.4.1. lem:least-bounds-equal, from K3, 1.2, 1.3
      exact (Parley.Proofs.Wiedijk.FundamentalCalculus.LeastBoundsEqual.least_bounds_equal (S := {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}) s1_3 (c := c) (d := d) s1_2 hK3)
    -- 1.5. thm:the-one, from 1.2, 1.4
    have s1_5 : LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun c => (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ c) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ u) → c ≤ u)) = c := by exact (Parley.Items.Stdlib.Reasoning.thm_the_one (P := (fun c : ℝ => (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ c) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ u) → c ≤ u))) (v := c) s1_2 s1_4)
    -- 1.6. calculation
    have r1519_1 : x ∈ (Set.Icc a b : Set ℝ) := by exact hK1
    have s1_6 : G x = c := by
      calc G x = LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun c => (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ c) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ u) → c ≤ u)) := by simp (disch := omega) only [hD4]
        _ = c := s1_5
    -- 1.7. substitute G(x) = c (line 1.6) into line 1.2
    -- 1.8. substitute G(x) = c (line 1.6) into line 1.2
    have s1_8 : (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ G x) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ u) → G x ≤ u) := Eq.subst (motive := (fun t : ℝ => (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ t) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ u) → t ≤ u))) s1_6.symm s1_2
    -- 1.9. join 1.7, 1.8
    exact ⟨trivial, s1_8⟩
  -- 2. proof
  have s2 : ∀ x ∈ (Set.Icc a b : Set ℝ), True := by
    intro x hK4
    -- 2.1. instantiate x := x in line 1, from K4
    have s2_1 : True ∧ (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ G x) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ u) → G x ≤ u) := by exact (s1 x hK4)
    -- 2.2. restate 2.1
    exact trivial
  -- 3. mun:function-into, from 2
  have s3 : Set.MapsTo G (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := G) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 4. proof
  have s4 : ∀ s ∈ (Set.Icc a b : Set ℝ), ∀ t ∈ (Set.Icc a b : Set ℝ), ∀ m : ℝ, ∀ M : ℝ, s ≤ t ∧ (∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w ∧ f w ≤ M) → (t - s) * m ≤ G t - G s ∧ G t - G s ≤ (t - s) * M := by
    intro s hK5
    intro t hK6
    intro m
    intro M
    intro hK9
    -- 4.1. instantiate x := s in line 1, from K5
    have s4_1 : True ∧ (∀ c ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h s = y)}, c ≤ G s) ∧ (∀ u : ℝ, (∀ c ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h s = y)}, c ≤ u) → G s ≤ u) := by exact (s1 s hK5)
    -- 4.2. instantiate x := t in line 1, from K6
    have s4_2 : True ∧ (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h t = y)}, s ≤ G t) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h t = y)}, s ≤ u) → G t ≤ u) := by exact (s1 t hK6)
    -- 4.3. proof
    have s4_3 : ∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w := by
      intro w hK10
      -- 4.3.1. instantiate w := w in K9, from K10
      have s4_3_1 : m ≤ f w ∧ f w ≤ M := by exact (hK9.2 w hK10)
      -- 4.3.2. restate 4.3.1
      exact s4_3_1.1
    -- 4.4. proof
    have s4_4 : ∀ w ∈ (Set.Icc s t : Set ℝ), f w ≤ M := by
      intro w hK11
      -- 4.4.1. instantiate w := w in K9, from K11
      have s4_4_1 : m ≤ f w ∧ f w ≤ M := by exact (hK9.2 w hK11)
      -- 4.4.2. restate 4.4.1
      exact s4_4_1.2
    -- 4.5. lem:rise-of-the-least-bound c := G(s), d := G(t), from H3, K5, K6, K9, 4.1, 4.2, 4.3, 4.4
    exact ⟨by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.RiseOfTheLeastBound.rise_of_the_least_bound (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) (s := s) hK5 (t := t) hK6 hK9.1 (m := m) (M := M) s4_3 s4_4 (c := G s) (d := G t) s4_1.2 s4_2.2).1, by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.RiseOfTheLeastBound.rise_of_the_least_bound (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) (s := s) hK5 (t := t) hK6 hK9.1 (m := m) (M := M) s4_3 s4_4 (c := G s) (d := G t) s4_1.2 s4_2.2).2⟩
  -- 5. D3 g := G, from 4
  have s5 : ∀ s ∈ (Set.Icc a b : Set ℝ), ∀ t ∈ (Set.Icc a b : Set ℝ), ∀ m : ℝ, ∀ M : ℝ, s ≤ t ∧ (∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w ∧ f w ≤ M) → (t - s) * m ≤ G t - G s ∧ G t - G s ≤ (t - s) * M := s4
  -- 6. exhibit, from 3, 5
  exact ⟨G, Set.mapsTo_univ _ _, s5⟩

end Parley.Proofs.Wiedijk.FundamentalCalculus.RisingFunction
