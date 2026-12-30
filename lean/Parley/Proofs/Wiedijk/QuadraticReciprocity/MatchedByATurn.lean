module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.MatchedParts

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.MatchedByATurn

lemma matched_by_a_turn {α : Type*} [Nonempty α] (R : Set α) (hH2 : R.Finite) (v : α → ℤ) (hH3 : Set.MapsTo v R (Set.univ : Set ℤ)) (g : α → α) (hH4 : Set.MapsTo g R R) (p : ℤ) (hH5 : 0 < p) (q : ℤ) (hH6 : 0 < q) (hH7 : ∀ z ∈ R, 2 * v (g z) = q - p - 2 * v z) (hH8 : ∀ z ∈ R, g (g z) = z) :
    (({a ∈ R | v a < 0} \ {a ∈ {a ∈ R | v a < 0} | -p < 2 * v a}).ncard : ℤ) = (((R \ {a ∈ R | v a < 0}) \ {a ∈ R \ {z ∈ R | v z < 0} | 2 * v a < q}).ncard : ℤ) := by
  set! L : Set α := {z ∈ R | v z < 0} with hD1
  have hD1_finite : L.Finite := by rw [hD1]; exact (hH2).subset (fun _ hyp => hyp.1)
  set! A : Set α := {z ∈ L | -p < 2 * v z} with hD2
  have hD2_finite : A.Finite := by rw [hD2]; exact (hD1_finite).subset (fun _ hyp => hyp.1)
  set! U : Set α := R \ L with hD3
  have hD3_finite : U.Finite := by rw [hD3]; exact (hH2).subset (fun _ hyp => hyp.1)
  set! B : Set α := {z ∈ U | 2 * v z < q} with hD4
  have hD4_finite : B.Finite := by rw [hD4]; exact (hD3_finite).subset (fun _ hyp => hyp.1)
  -- 1. mun:set-builder-subset, from D1
  have s1 : L ⊆ R := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun z : α => v z < 0)) (X := R))
  -- 2. mun:difference-subset, from D3
  have s2 : U ⊆ R := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := R) (Y := L))
  -- 3. proof
  have s3 : ∀ z ∈ L \ A, g z ∈ U \ B := by
    intro z hK1
    -- 3.1. def:difference, from K1
    have s3_1 : z ∈ L ∧ ¬ z ∈ A := ⟨by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := L) (Z := A) (u := z))).mp hK1).1, by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := L) (Z := A) (u := z))).mp hK1).2⟩
    -- 3.2. mun:in-subset, from 1, 3.1
    have s3_2 : z ∈ R := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := L) (Y := R) (u := z) s1 s3_1.1)
    -- 3.3. mun:function-value, from 3.2
    -- 3.4. contradiction
    have s3_4 : ¬ -p < 2 * v z := by
      intro hS1
      -- 3.4.1. def:set-builder, from D2, S1, 3.1
      have s3_4_1 : z ∈ A := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : α => -p < 2 * v z)) (X := L) (u := z))).mpr ⟨s3_1.1, hS1⟩
      exact s3_1.2 s3_4_1
    -- 3.5. inequalities, from 3.4
    have s3_5 : 2 * v z ≤ -p := by linarith only [s3_4]
    -- 3.6. mun:function-value, from 3.2
    have s3_6 : g z ∈ R := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := R) (E := R) (f := g) (x := z) s3_2 hH4)
    -- 3.7. mun:function-value, from 3.6
    -- 3.8. instantiate z := z in H7, from 3.2
    have s3_8 : 2 * v (g z) = q - p - 2 * v z := by exact (hH7 z s3_2)
    -- 3.9. inequalities
    have s3_9 : q ≤ q - p - 2 * v z := by linarith only [s3_5]
    -- 3.10. substitute 2·v(g(z)) = q − p − 2·v(z) (line 3.8) into line 3.9
    have s3_10 : q ≤ 2 * v (g z) := Eq.subst (motive := (fun t : ℤ => q ≤ t)) s3_8.symm s3_9
    -- 3.11. inequalities, from 3.10
    have s3_11 : ¬ 2 * v (g z) < q := by linarith only [s3_10]
    -- 3.12. transitivity, from H6, 3.10
    have s3_12 : 0 < 2 * v (g z) := by exact lt_of_lt_of_le hH6 s3_10
    -- 3.13. inequalities
    have s3_13 : 0 ≤ v (g z) := by linarith only [s3_12]
    -- 3.14. inequalities, from 3.13
    have s3_14 : ¬ v (g z) < 0 := by linarith only [s3_13]
    -- 3.15. contradiction
    have s3_15 : ¬ g z ∈ L := by
      intro hS2
      -- 3.15.1. def:set-builder, from D1, S2
      have s3_15_1 : v (g z) < 0 := by
        have hI : v (g z) < 0 := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : α => v z < 0)) (X := R) (u := g z))).mp hS2).2)
        exact hI
      exact s3_14 s3_15_1
    -- 3.16. def:difference, from D3, 3.6, 3.15
    have s3_16 : g z ∈ U := ((Parley.Items.Stdlib.Sets.def_difference (Y := R) (Z := L) (u := g z))).mpr ⟨s3_6, s3_15⟩
    -- 3.17. contradiction
    have s3_17 : ¬ g z ∈ B := by
      intro hS3
      -- 3.17.1. def:set-builder, from D4, S3
      have s3_17_1 : 2 * v (g z) < q := by
        have hI : 2 * v (g z) < q := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : α => 2 * v z < q)) (X := U) (u := g z))).mp hS3).2)
        exact hI
      exact s3_11 s3_17_1
    -- 3.18. def:difference, from 3.16, 3.17
    exact ((Parley.Items.Stdlib.Sets.def_difference (Y := U) (Z := B) (u := g z))).mpr ⟨s3_16, s3_17⟩
  -- 4. proof
  have s4 : ∀ z ∈ U \ B, g z ∈ L \ A := by
    intro z hK2
    -- 4.1. def:difference, from K2
    have s4_1 : z ∈ U ∧ ¬ z ∈ B := ⟨by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := U) (Z := B) (u := z))).mp hK2).1, by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := U) (Z := B) (u := z))).mp hK2).2⟩
    -- 4.2. mun:in-subset, from 2, 4.1
    have s4_2 : z ∈ R := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := U) (Y := R) (u := z) s2 s4_1.1)
    -- 4.3. mun:function-value, from 4.2
    -- 4.4. contradiction
    have s4_4 : ¬ 2 * v z < q := by
      intro hS4
      -- 4.4.1. def:set-builder, from D4, S4, 4.1
      have s4_4_1 : z ∈ B := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : α => 2 * v z < q)) (X := U) (u := z))).mpr ⟨s4_1.1, hS4⟩
      exact s4_1.2 s4_4_1
    -- 4.5. inequalities, from 4.4
    have s4_5 : q ≤ 2 * v z := by linarith only [s4_4]
    -- 4.6. mun:function-value, from 4.2
    have s4_6 : g z ∈ R := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := R) (E := R) (f := g) (x := z) s4_2 hH4)
    -- 4.7. mun:function-value, from 4.6
    -- 4.8. instantiate z := z in H7, from 4.2
    have s4_8 : 2 * v (g z) = q - p - 2 * v z := by exact (hH7 z s4_2)
    -- 4.9. inequalities
    have s4_9 : q - p - 2 * v z ≤ -p := by linarith only [s4_5]
    -- 4.10. substitute 2·v(g(z)) = q − p − 2·v(z) (line 4.8) into line 4.9
    have s4_10 : 2 * v (g z) ≤ -p := Eq.subst (motive := (fun t : ℤ => t ≤ -p)) s4_8.symm s4_9
    -- 4.11. inequalities, from 4.10
    have s4_11 : ¬ -p < 2 * v (g z) := by linarith only [s4_10]
    -- 4.12. inequalities
    have s4_12 : -p < 0 := by linarith only [hH5]
    -- 4.13. transitivity, from 4.10, 4.12
    have s4_13 : 2 * v (g z) < 0 := by exact lt_of_le_of_lt s4_10 s4_12
    -- 4.14. inequalities
    have s4_14 : v (g z) < 0 := by linarith only [s4_13]
    -- 4.15. def:set-builder, from D1, 4.6, 4.14
    have s4_15 : g z ∈ L := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : α => v z < 0)) (X := R) (u := g z))).mpr ⟨s4_6, s4_14⟩
    -- 4.16. contradiction
    have s4_16 : ¬ g z ∈ A := by
      intro hS5
      -- 4.16.1. def:set-builder, from D2, S5
      have s4_16_1 : -p < 2 * v (g z) := by
        have hI : -p < 2 * v (g z) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : α => -p < 2 * v z)) (X := L) (u := g z))).mp hS5).2)
        exact hI
      exact s4_11 s4_16_1
    -- 4.17. def:difference, from 4.15, 4.16
    exact ((Parley.Items.Stdlib.Sets.def_difference (Y := L) (Z := A) (u := g z))).mpr ⟨s4_15, s4_16⟩
  -- 5. mun:subset-transitive, from 1
  have r2126_1 : L \ A ⊆ L := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := L) (Y := A))
  have s5 : L \ A ⊆ R := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := L \ A) (Y := L) (Z := R) r2126_1 s1)
  -- 6. mun:subset-transitive, from 2
  have r2130_1 : U \ B ⊆ U := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := U) (Y := B))
  have s6 : U \ B ⊆ R := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := U \ B) (Y := U) (Z := R) r2130_1 s2)
  -- 7. proof
  have s7 : ∀ s ∈ L \ A, ∀ t ∈ L \ A, g s = g t → s = t := by
    intro s hK3
    intro t hK4
    intro hA1
    -- 7.1. mun:in-subset, from K3, 5
    have s7_1 : s ∈ R := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := L \ A) (Y := R) (u := s) s5 hK3)
    -- 7.2. mun:in-subset, from K4, 5
    have s7_2 : t ∈ R := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := L \ A) (Y := R) (u := t) s5 hK4)
    -- 7.3. instantiate z := s in H8, from 7.1
    have s7_3 : g (g s) = s := by exact (hH8 s s7_1)
    -- 7.4. instantiate z := t in H8, from 7.2
    have s7_4 : g (g t) = t := by exact (hH8 t s7_2)
    -- 7.5. calculation
    calc s = g (g s) := s7_3.symm
      _ = g (g t) := congrArg (fun u : α => g u) hA1
      _ = t := s7_4
  -- 8. proof
  have s8 : ∀ z ∈ U \ B, ∃ y ∈ L \ A, z = g y := by
    intro z hK5
    -- 8.1. mun:in-subset, from K5, 6
    have s8_1 : z ∈ R := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := U \ B) (Y := R) (u := z) s6 hK5)
    -- 8.2. instantiate z := z in line 4, from K5
    have s8_2 : g z ∈ L \ A := by exact (s4 z hK5)
    -- 8.3. instantiate z := z in H8, from 8.1
    have s8_3 : g (g z) = z := by exact (hH8 z s8_1)
    -- 8.4. exhibit, from 8.2, 8.3
    exact ⟨g z, s8_2, s8_3.symm⟩
  -- 9. mun:finite-part, from H2, 5
  have s9 : (L \ A).Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := R) (Y := L \ A) hH2 s5)
  -- 10. lem:matched-parts, from 3, 5, 6, 7, 8, 9
  (have hyp := (Parley.Proofs.Wiedijk.QuadraticReciprocity.MatchedParts.matched_parts (A := R) (B := R) (f := g) hH4 (Y := L \ A) s5 (Z := U \ B) s6 s9 s3 s7 s8); simp only [← Set.Finite.cast_ncard_eq ((s9 : (L \ A : Set α).Finite)), ← Set.Finite.cast_ncard_eq (((hH2).subset s6 : (U \ B : Set α).Finite))] at hyp ⊢; exact_mod_cast hyp)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.MatchedByATurn
