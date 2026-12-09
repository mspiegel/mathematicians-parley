module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/hammack/multiples-of-twelve.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.MultiplesOfTwelve.MultiplesOfTwelve

theorem multiples_of_twelve :
    (fun n : ℤ => 12 * n) '' (Set.univ : Set ℤ) ⊆ (fun n : ℤ => 2 * n) '' (Set.univ : Set ℤ) ∩ (fun n : ℤ => 3 * n) '' (Set.univ : Set ℤ) := by
  -- the theorem. proof
  have hG : ∀ t ∈ (fun n : ℤ => 12 * n) '' (Set.univ : Set ℤ), t ∈ (fun n : ℤ => 2 * n) '' (Set.univ : Set ℤ) ∩ (fun n : ℤ => 3 * n) '' (Set.univ : Set ℤ) := by
    intro t hK1
    -- 1. obtain m: def:set-image u := t, from K1
    obtain ⟨m, _, s1⟩ := ((Parley.Items.Stdlib.Functions.def_set_image (E := (fun n : ℤ => 12 * n)) (Y := (Set.univ : Set ℤ)) (u := t) (Z := Set.univ) (Set.mapsTo_univ _ _))).mp hK1
    -- 2. algebra, from 1
    have s2 : t = 2 * (6 * m) := by linear_combination s1
    -- 3. exhibit, from 2
    have s3 : ∃ n : ℤ, t = 2 * n := ⟨6 * m, s2⟩
    -- 4. def:set-image u := t, from 3
    have s4 : t ∈ (fun n : ℤ => 2 * n) '' (Set.univ : Set ℤ) := ((Parley.Items.Stdlib.Functions.def_set_image (E := (fun n : ℤ => 2 * n)) (Y := (Set.univ : Set ℤ)) (u := t) (Z := Set.univ) (Set.mapsTo_univ _ _))).mpr (by simpa only [Set.mem_univ, true_and] using s3)
    -- 5. algebra, from 1
    have s5 : t = 3 * (4 * m) := by linear_combination s1
    -- 6. exhibit, from 5
    have s6 : ∃ n : ℤ, t = 3 * n := ⟨4 * m, s5⟩
    -- 7. def:set-image u := t, from 6
    have s7 : t ∈ (fun n : ℤ => 3 * n) '' (Set.univ : Set ℤ) := ((Parley.Items.Stdlib.Functions.def_set_image (E := (fun n : ℤ => 3 * n)) (Y := (Set.univ : Set ℤ)) (u := t) (Z := Set.univ) (Set.mapsTo_univ _ _))).mpr (by simpa only [Set.mem_univ, true_and] using s6)
    -- 8. def:intersection u := t, from 4, 7
    exact ((Parley.Items.Stdlib.Sets.def_intersection (Y := (fun n : ℤ => 2 * n) '' (Set.univ : Set ℤ)) (Z := (fun n : ℤ => 3 * n) '' (Set.univ : Set ℤ)) (u := t))).mpr ⟨s4, s7⟩
  -- the suffices line. def:subset, from G
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := (fun n : ℤ => 12 * n) '' (Set.univ : Set ℤ)) (Y := (fun n : ℤ => 2 * n) '' (Set.univ : Set ℤ) ∩ (fun n : ℤ => 3 * n) '' (Set.univ : Set ℤ)))).mpr hG

end Parley.Proofs.Hammack.MultiplesOfTwelve.MultiplesOfTwelve
