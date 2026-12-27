module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/hammack/divisors-of-k-divide-k-squared.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.DivisorsOfKDivideKSquared.DivisorsOfKDivideKSquared

theorem divisors_of_k_divide_k_squared (k : ℤ) :
    {n : ℤ | n ∣ k} ⊆ {n : ℤ | n ∣ k ^ 2} := by
  -- the theorem. proof
  have hG : ∀ t ∈ {n : ℤ | n ∣ k}, t ∈ {n : ℤ | n ∣ k ^ 2} := by
    intro t hK1
    -- 1. def:set-builder, from K1
    have s1 : t ∣ k := by
      have hI : t ∣ k := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun n : ℤ => n ∣ k)) (X := (Set.univ : Set ℤ)) (u := t))).mp (by simpa only [Set.mem_ofPred_eq, Set.sep_univ] using hK1)).2)
      exact hI
    -- 2. obtain c: def:divides d := t, n := k, from 1
    obtain ⟨c, s2⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := t) (n := k))).mp s1
    -- 3. algebra, from 1, 2
    have s3 : k ^ 2 = t * (c * k) := by linear_combination (k) * s2
    -- 4. def:divides d := t, n := k², from 1, 3
    have s4 : t ∣ k ^ 2 := ((Parley.Items.Stdlib.Divisibility.def_divides (d := t) (n := k ^ 2))).mpr ⟨c * k, s3⟩
    -- 5. def:set-builder, from 1, 4
    have hI : t ∈ {a : ℤ | a ∣ k ^ 2} := by (have hyp := (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun n : ℤ => n ∣ k ^ 2)) (X := (Set.univ : Set ℤ)) (u := t))).mpr ⟨Set.mem_univ _, s4⟩); simp only [Set.mem_univ, true_and] at hyp; exact hyp)
    exact hI
  -- the suffices line. def:subset, from G
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := {n : ℤ | n ∣ k}) (Y := {n : ℤ | n ∣ k ^ 2}))).mpr hG

end Parley.Proofs.Hammack.DivisorsOfKDivideKSquared.DivisorsOfKDivideKSquared
