module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/hammack/multiples-of-a-product.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.MultiplesOfAProduct.MultiplesOfAProduct

theorem multiples_of_a_product (m : ℤ) (n : ℤ) :
    {x : ℤ | m * n ∣ x} ⊆ {x : ℤ | m ∣ x} ∩ {x : ℤ | n ∣ x} := by
  -- the theorem. proof
  have hG : ∀ t ∈ {x : ℤ | m * n ∣ x}, t ∈ {x : ℤ | m ∣ x} ∩ {x : ℤ | n ∣ x} := by
    intro t hK1
    -- 1. def:set-builder, from K1
    have s1 : m * n ∣ t := by
      have hI : m * n ∣ t := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℤ => m * n ∣ x)) (X := (Set.univ : Set ℤ)) (u := t))).mp (by simpa only [Set.mem_ofPred_eq, Set.sep_univ] using hK1)).2)
      exact hI
    -- 2. obtain c: def:divides d := m·n, n := t, from 1
    obtain ⟨c, s2⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := m * n) (n := t))).mp s1
    -- 3. algebra, from 2
    have s3 : t = m * (n * c) := by linear_combination s2
    -- 4. def:divides d := m, n := t, from 3
    have s4 : m ∣ t := ((Parley.Items.Stdlib.Divisibility.def_divides (d := m) (n := t))).mpr ⟨n * c, s3⟩
    -- 5. def:set-builder, from 1, 4
    have s5 : t ∈ {x : ℤ | m ∣ x} := by
      have hI : t ∈ {a : ℤ | m ∣ a} := by (have hyp := (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℤ => m ∣ x)) (X := (Set.univ : Set ℤ)) (u := t))).mpr ⟨Set.mem_univ _, s4⟩); simp only [Set.mem_univ, true_and] at hyp; exact hyp)
      exact hI
    -- 6. algebra, from 2
    have s6 : t = n * (m * c) := by linear_combination s2
    -- 7. def:divides d := n, n := t, from 6
    have s7 : n ∣ t := ((Parley.Items.Stdlib.Divisibility.def_divides (d := n) (n := t))).mpr ⟨m * c, s6⟩
    -- 8. def:set-builder, from 1, 7
    have s8 : t ∈ {x : ℤ | n ∣ x} := by
      have hI : t ∈ {a : ℤ | n ∣ a} := by (have hyp := (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℤ => n ∣ x)) (X := (Set.univ : Set ℤ)) (u := t))).mpr ⟨Set.mem_univ _, s7⟩); simp only [Set.mem_univ, true_and] at hyp; exact hyp)
      exact hI
    -- 9. def:intersection u := t, from 5, 8
    exact ((Parley.Items.Stdlib.Sets.def_intersection (Y := {x : ℤ | m ∣ x}) (Z := {x : ℤ | n ∣ x}) (u := t))).mpr ⟨s5, s8⟩
  -- the suffices line. def:subset, from G
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := {x : ℤ | m * n ∣ x}) (Y := {x : ℤ | m ∣ x} ∩ {x : ℤ | n ∣ x}))).mpr hG

end Parley.Proofs.Hammack.MultiplesOfAProduct.MultiplesOfAProduct
