module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/hammack/sign-has-no-limit.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.SignHasNoLimit.SignHasNoLimit

theorem sign_has_no_limit (f : ℝ → ℝ) (hH1 : Set.MapsTo f ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) (Set.univ : Set ℝ)) (hH2 : ∀ x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ), f x = abs x / x) :
    ¬ (∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (0 - δ) (0 + δ) : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 0) ∧ abs (x - 0) < δ → abs (f x - L) < ε))) := by
  have r14_1 : ∀ x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ), x ≠ 0 := by
    intro x h_x
    have hI : x ≠ 0 := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (0 : ℝ)) (u := x))).mp h_x).2)
    exact hI
  -- the theorem. contradiction
  intro (hS : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (0 - δ) (0 + δ) : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 0) ∧ abs (x - 0) < δ → abs (f x - L) < ε)))
  -- 1. obtain L from S
  obtain ⟨L, s1⟩ := hS
  -- 2. def:limit a := 0, from 1
  have s2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (0 - δ) (0 + δ) : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs x ∧ abs x < δ → abs (f x - L) < ε)) := by simpa only [sub_zero, zero_add] using s1
  -- 3. instantiate ε := 1 in line 2
  have r27_1 : (0 : ℤ) < 1 := by norm_num
  have s3 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (0 - δ) (0 + δ) : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs x ∧ abs x < δ → abs (f x - L) < 1) := by exact (s2 (1 : ℝ) (by norm_num))
  -- 4. obtain p from line 3
  obtain ⟨p, ⟨⟨s4a, s4b⟩, s4c⟩⟩ := s3
  -- 5. inequalities
  have s5 : p / 2 > 0 := by linarith only [s4a]
  -- 6. inequalities
  have s6 : p / 2 ≠ 0 := ne_of_gt (by linarith only [s5])
  -- 7. mun:remove-member u := p/2, from 6
  have s7 : p / 2 ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) := ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (0 : ℝ)) (u := p / 2))).mpr ⟨Set.mem_univ _, s6⟩
  -- 8. def:abs x := p/2
  have r47_1 : p / 2 ≥ 0 := by linarith only [s5]
  have s8 : abs (p / 2) = p / 2 := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := p / 2)) r47_1
  -- 9. inequalities
  have s9 : p / 2 < p := by linarith only [s5]
  -- 10. transitivity, from 8, 9
  have s10 : abs (p / 2) < p := by exact Eq.trans_lt s8 s9
  -- 11. transitivity, from 5, 8
  have s11 : 0 < abs (p / 2) := by exact LT.lt.trans_eq s5 s8.symm
  -- 12. instantiate x := p/2 in line 4, from 10, 11
  have s12 : abs (f (p / 2) - L) < 1 := by exact (s4c (p / 2) ⟨s11, s10⟩)
  -- 13. calculation
  have r67_1 : p / 2 ≠ 0 := by exact s6
  have s13 : f (p / 2) = 1 := by
    calc f (p / 2) = abs (p / 2) / (p / 2) := by exact (hH2 (p / 2) s7)
      _ = 1 := by have hz1 : p ≠ 0 := left_ne_zero_of_mul r67_1; linear_combination (norm := (field)) ((4) / ((p) * ((2 : ℝ)))) * s8
  -- 14. mun:abs-difference-lt x := f(p/2), c := L, δ := 1, from 12
  have s14 : f (p / 2) < L + 1 := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f (p / 2)) (c := L) (δ := (1 : ℝ)))).mp s12).2
  -- 15. transitivity, from 13, 14
  have s15 : 1 < L + 1 := by exact Eq.trans_lt s13.symm s14
  -- 16. inequalities
  have s16 : 0 < L := by linarith only [s15]
  -- 17. inequalities
  have s17 : -p / 2 ≠ 0 := ne_of_lt (by linarith only [s5])
  -- 18. mun:remove-member u := (−p)/2, from 17
  have s18 : -p / 2 ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) := ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (0 : ℝ)) (u := -p / 2))).mpr ⟨Set.mem_univ _, s17⟩
  -- 19. mun:abs-negative x := p/2
  have s19 : abs (-(p / 2)) = abs (p / 2) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_negative (x := p / 2))
  -- 20. substitute
  have s20 : abs (-p / 2) = abs (p / 2) := by
    have c1 : -(p / 2) = -p / 2 := by ring1
    have row1 : abs (-p / 2) = abs (p / 2) := Eq.subst (motive := (fun t : ℝ => abs t = abs (p / 2))) c1 s19
    exact row1
  -- 21. transitivity, from 20, 8, 9
  have s21 : abs (-p / 2) < p := by exact Eq.trans_lt (Eq.trans s20 s8) s9
  -- 22. transitivity, from 11, 20
  have s22 : 0 < abs (-p / 2) := by exact LT.lt.trans_eq s11 s20.symm
  -- 23. instantiate x := (−p)/2 in line 4, from 21, 22
  have s23 : abs (f (-p / 2) - L) < 1 := by exact (s4c (-p / 2) ⟨s22, s21⟩)
  -- 24. calculation
  have r111_1 : -p / 2 ≠ 0 := by exact s17
  have s24 : f (-p / 2) = -1 := by
    calc f (-p / 2) = abs (-p / 2) / (-p / 2) := by exact (hH2 (-p / 2) s18)
      _ = -1 := by have hz1 : p ≠ 0 := neg_ne_zero.mp (left_ne_zero_of_mul r111_1); linear_combination (norm := (field)) ((4) / ((p) * (-1) * ((2 : ℝ)))) * s8 + ((2) / ((p) * (-1))) * s20
  -- 25. mun:abs-difference-lt x := f((−p)/2), c := L, δ := 1, from 23
  have s25 : L - 1 < f (-p / 2) := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f (-p / 2)) (c := L) (δ := (1 : ℝ)))).mp s23).1
  -- 26. transitivity, from 25, 24
  have s26 : L - 1 < -1 := by exact LT.lt.trans_eq s25 s24
  -- 27. inequalities
  have s27 : L < 0 := by linarith only [s26]
  -- 28. inequalities
  have s28 : L ≤ 0 := by linarith only [s27]
  -- 29. inequalities, from 28
  have s29 : ¬ 0 < L := by linarith only [s28]
  exact s29 s16

end Parley.Proofs.Hammack.SignHasNoLimit.SignHasNoLimit
