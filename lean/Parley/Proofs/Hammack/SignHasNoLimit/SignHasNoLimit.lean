module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Defs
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/hammack/sign-has-no-limit.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.SignHasNoLimit.SignHasNoLimit

theorem sign_has_no_limit (f : ℝ → ℝ) (hH1 : Set.MapsTo f ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) (Set.univ : Set ℝ)) (hH2 : ∀ x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ), f x = abs x / x) :
    ¬ (∃ L : ℝ, Filter.Tendsto f (nhdsWithin 0 (((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) \ {0})) (nhds L)) := by
  have r15_1 : ∀ x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ), x ≠ 0 := by
    intro x h_x
    have hI : x ≠ 0 := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (0 : ℝ)) (u := x))).mp h_x).2)
    exact hI
  -- the theorem. contradiction
  intro hS
  -- 1. obtain L from S
  obtain ⟨L, s1⟩ := hS
  -- 2. def:limit-at D := ℝ ∖ {0}, c := 0, from 1
  have r25_1 : (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := (Set.univ : Set ℝ)) (Y := ({(0 : ℝ)} : Set ℝ)))
  have s2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ), x ≠ 0 ∧ abs x < δ → abs (f x - L) < ε)) := by simpa only [sub_zero] using ((Parley.Items.Stdlib.Calculus.def_limit_at (f := f) (D := (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) r25_1 (c := (0 : ℝ)) (L := L))).mp s1
  -- 3. instantiate ε := 1 in line 2
  have r29_1 : (0 : ℤ) < 1 := by norm_num
  have s3 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ), x ≠ 0 ∧ abs x < δ → abs (f x - L) < 1) := by exact (s2 (1 : ℝ) (by norm_num))
  -- 4. obtain p from line 3
  obtain ⟨p, ⟨s4a, s4b⟩⟩ := s3
  -- 5. inequalities
  have s5 : p / 2 > 0 := by linarith only [s4a]
  -- 6. inequalities
  have s6 : p / 2 ≠ 0 := ne_of_gt (by linarith only [s5])
  -- 7. mun:remove-member u := p/2, from 6
  have s7 : p / 2 ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) := ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (0 : ℝ)) (u := p / 2))).mpr ⟨Set.mem_univ _, s6⟩
  -- 8. def:abs x := p/2
  have r49_1 : p / 2 ≥ 0 := by linarith only [s5]
  have s8 : abs (p / 2) = p / 2 := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := p / 2)) r49_1
  -- 9. inequalities
  have s9 : p / 2 < p := by linarith only [s5]
  -- 10. transitivity, from 8, 9
  have s10 : abs (p / 2) < p := by exact Eq.trans_lt s8 s9
  -- 11. instantiate x := p/2 in line 4, from 6, 7, 10
  have s11 : abs (f (p / 2) - L) < 1 := by exact (s4b (p / 2) s7 ⟨s6, s10⟩)
  -- 12. calculation
  have r66_1 : p / 2 ≠ 0 := by exact s6
  have s12 : f (p / 2) = 1 := by
    calc f (p / 2) = abs (p / 2) / (p / 2) := by exact (hH2 (p / 2) s7)
      _ = 1 := by have hz1 : p ≠ 0 := left_ne_zero_of_mul r66_1; linear_combination (norm := (field)) ((4) / ((p) * ((2 : ℝ)))) * s8
  -- 13. mun:abs-difference-lt x := f(p/2), c := L, δ := 1, from 11
  have s13 : f (p / 2) < L + 1 := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f (p / 2)) (c := L) (δ := (1 : ℝ)))).mp s11).2
  -- 14. transitivity, from 12, 13
  have s14 : 1 < L + 1 := by exact Eq.trans_lt s12.symm s13
  -- 15. inequalities
  have s15 : 0 < L := by linarith only [s14]
  -- 16. inequalities
  have s16 : -p / 2 ≠ 0 := ne_of_lt (by linarith only [s5])
  -- 17. mun:remove-member u := (−p)/2, from 16
  have s17 : -p / 2 ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) := ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (0 : ℝ)) (u := -p / 2))).mpr ⟨Set.mem_univ _, s16⟩
  -- 18. mun:abs-negative x := p/2
  have s18 : abs (-(p / 2)) = abs (p / 2) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_negative (x := p / 2))
  -- 19. substitute
  have s19 : abs (-p / 2) = abs (p / 2) := by
    have c1 : -(p / 2) = -p / 2 := by ring1
    have row1 : abs (-p / 2) = abs (p / 2) := Eq.subst (motive := (fun t : ℝ => abs t = abs (p / 2))) c1 s18
    exact row1
  -- 20. transitivity, from 19, 8, 9
  have s20 : abs (-p / 2) < p := by exact Eq.trans_lt (Eq.trans s19 s8) s9
  -- 21. instantiate x := (−p)/2 in line 4, from 16, 17, 20
  have s21 : abs (f (-p / 2) - L) < 1 := by exact (s4b (-p / 2) s17 ⟨s16, s20⟩)
  -- 22. calculation
  have r107_1 : -p / 2 ≠ 0 := by exact s16
  have s22 : f (-p / 2) = -1 := by
    calc f (-p / 2) = abs (-p / 2) / (-p / 2) := by exact (hH2 (-p / 2) s17)
      _ = -1 := by have hz1 : p ≠ 0 := neg_ne_zero.mp (left_ne_zero_of_mul r107_1); linear_combination (norm := (field)) ((4) / ((p) * (-1) * ((2 : ℝ)))) * s8 + ((2) / ((p) * (-1))) * s19
  -- 23. mun:abs-difference-lt x := f((−p)/2), c := L, δ := 1, from 21
  have s23 : L - 1 < f (-p / 2) := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f (-p / 2)) (c := L) (δ := (1 : ℝ)))).mp s21).1
  -- 24. transitivity, from 23, 22
  have s24 : L - 1 < -1 := by exact LT.lt.trans_eq s23 s22
  -- 25. inequalities
  have s25 : L < 0 := by linarith only [s24]
  -- 26. inequalities
  have s26 : L ≤ 0 := by linarith only [s25]
  -- 27. inequalities, from 26
  have s27 : ¬ 0 < L := by linarith only [s26]
  exact s27 s15

end Parley.Proofs.Hammack.SignHasNoLimit.SignHasNoLimit
