module

public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Hammack.CongruentProducts.CongruentProducts
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.MultipleUpToSign
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.NearestMultipleOneToOne
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.ProductOfMultiples

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.SignedMultiples

theorem signed_multiples (n : ℤ) (hH1 : 0 < n) (h : ℤ) (hH2 : 0 < h) (hH3 : n = 2 * h + 1) (a : ℤ) (hH5 : (Int.gcd a n : ℤ) = 1) :
    a ^ h.toNat * (∏ b ∈ Finset.Icc (1 : ℤ) h, (b : ℤ)) ≡ (-1) ^ {x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (a * x % n) > n}.ncard * (∏ b ∈ Finset.Icc (1 : ℤ) h, (b : ℤ)) [ZMOD n] := by
  set N : ℤ := ({x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (a * x % n) > n}.ncard : ℤ) with hD1
  set K : Set ℤ := {x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (a * x % n) > n} with hD2
  have hD2_finite : K.Finite := by rw [hD2]; exact (Set.finite_Icc _ _).subset (fun _ hyp => hyp.1)
  set M : Set ℤ := {x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | ¬ 2 * (a * x % n) > n} with hD3
  have hD3_finite : M.Finite := by rw [hD3]; exact (Set.finite_Icc _ _).subset (fun _ hyp => hyp.1)
  set g : ℤ → ℤ := fun x : ℤ => @ite _ (n < 2 * (a * x % n)) (Classical.propDecidable (n < 2 * (a * x % n))) (n - a * x % n) (a * x % n) with hD4
  -- 1. mun:range-finite
  have s1 : (Set.Icc (1 : ℤ) h : Set ℤ).Finite := by exact (Parley.Items.Stdlib.Sums.mun_range_finite (a := (1 : ℤ)) (b := h))
  -- 2. mun:range-in-integers
  have s2 : (Set.Icc (1 : ℤ) h : Set ℤ) ⊆ (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Sums.mun_range_in_integers (a := (1 : ℤ)) (b := h))
  -- 3. mun:set-builder-subset, from D2
  have s3 : K ⊆ (Set.Icc (1 : ℤ) h : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun x : ℤ => n < 2 * (a * x % n))) (X := (Set.Icc (1 : ℤ) h : Set ℤ)))
  -- 4. mun:set-builder-subset, from D3
  have s4 : M ⊆ (Set.Icc (1 : ℤ) h : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun x : ℤ => ¬ n < 2 * (a * x % n))) (X := (Set.Icc (1 : ℤ) h : Set ℤ)))
  -- 5. mun:finite-part, from 1, 3
  have s5 : K.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := K) s1 s3)
  -- 6. mun:finite-part, from 1, 4
  have s6 : M.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := M) s1 s4)
  -- 7. mun:set-builder-split, from D2, D3
  have s7 : (Set.Icc (1 : ℤ) h : Set ℤ) = K ∪ M := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_split (P := (fun x : ℤ => n < 2 * (a * x % n))) (X := (Set.Icc (1 : ℤ) h : Set ℤ)))
  -- 8. mun:set-builder-split-disjoint, from D2, D3
  have s8 : K ∩ M = ∅ := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_split_disjoint (P := (fun x : ℤ => n < 2 * (a * x % n))) (X := (Set.Icc (1 : ℤ) h : Set ℤ)))
  -- 9. thm:nearest-multiple-one-to-one, from D4, H3, H5
  have s9 : Set.MapsTo g (Set.Icc (1 : ℤ) h : Set ℤ) (Set.Icc (1 : ℤ) h : Set ℤ) ∧ Set.InjOn g (Set.Icc (1 : ℤ) h : Set ℤ) := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.NearestMultipleOneToOne.nearest_multiple_one_to_one (n := n) hH1 (h := h) hH2 hH3 (a := a) hH5 (g := (fun x : ℤ => @ite _ (n < 2 * (a * x % n)) (Classical.propDecidable (n < 2 * (a * x % n))) (n - a * x % n) (a * x % n))) (fun _ _ => rfl))
  -- 10. thm:product-reorder, from 1, 2, 9
  have s10 : (∏ x ∈ Finset.Icc (1 : ℤ) h, (g x : ℤ)) = (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) := by
    have hI : (∏ x ∈ Finset.Icc (1 : ℤ) h, (g x : ℤ)) = (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) := by (have hyp := ((Parley.Items.Stdlib.Sums.thm_product_reorder (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (f := g) s2 s1 s9)); simp only [LeanBridges.Sums.finprod_Icc] at hyp; exact hyp)
    exact hI
  -- 11. proof
  -- what this block shows, Lean's types give
  -- 12. lem:multiple-up-to-sign, from D4
  have s12a : ∀ x : ℤ, x ∈ Finset.Icc 1 h → n < 2 * (a * x % n) → a * x ≡ -1 * g x [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.MultipleUpToSign.multiple_up_to_sign (n := n) hH1 (h := h) hH2 (a := a) (g := (fun x : ℤ => @ite _ (n < 2 * (a * x % n)) (Classical.propDecidable (n < 2 * (a * x % n))) (n - a * x % n) (a * x % n))) (fun _ _ => rfl)).1
  have s12b : ∀ x : ℤ, x ∈ Finset.Icc 1 h → ¬ n < 2 * (a * x % n) → a * x ≡ g x [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.MultipleUpToSign.multiple_up_to_sign (n := n) hH1 (h := h) hH2 (a := a) (g := (fun x : ℤ => @ite _ (n < 2 * (a * x % n)) (Classical.propDecidable (n < 2 * (a * x % n))) (n - a * x % n) (a * x % n))) (fun _ _ => rfl)).2
  -- 13. mun:subset-transitive, from 2, 3
  have s13 : K ⊆ (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := K) (Y := (Set.Icc (1 : ℤ) h : Set ℤ)) (Z := (Set.univ : Set ℤ)) s3 s2)
  -- 14. mun:subset-transitive, from 2, 4
  have s14 : M ⊆ (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := M) (Y := (Set.Icc (1 : ℤ) h : Set ℤ)) (Z := (Set.univ : Set ℤ)) s4 s2)
  -- 15. proof
  have s15 : ∀ x ∈ K, a * x ≡ -1 * g x [ZMOD n] := by
    intro x hK2
    -- 15.1. def:set-builder u := x, from D2, K2
    have s15_1a : x ∈ Finset.Icc (1 : ℤ) h := by
      have hI : x ∈ Finset.Icc (1 : ℤ) h := by (have hyp := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℤ => n < 2 * (a * x % n))) (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (u := x))).mp hK2).1); simp only [Finset.mem_Icc]; exact hyp)
      exact hI
    have s15_1b : 2 * (a * x % n) > n := by
      have hI : n < 2 * (a * x % n) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℤ => n < 2 * (a * x % n))) (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (u := x))).mp hK2).2)
      exact hI
    -- 15.2. instantiate x := x in line 12, from 15.1
    exact (s12a x s15_1a s15_1b)
  -- 16. proof
  have s16 : ∀ x ∈ M, a * x ≡ g x [ZMOD n] := by
    intro x hK3
    -- 16.1. def:set-builder u := x, from D3, K3
    have s16_1a : x ∈ Finset.Icc (1 : ℤ) h := by
      have hI : x ∈ Finset.Icc (1 : ℤ) h := by (have hyp := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℤ => ¬ n < 2 * (a * x % n))) (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (u := x))).mp hK3).1); simp only [Finset.mem_Icc]; exact hyp)
      exact hI
    have s16_1b : ¬ 2 * (a * x % n) > n := by
      have hI : ¬ n < 2 * (a * x % n) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℤ => ¬ n < 2 * (a * x % n))) (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (u := x))).mp hK3).2)
      exact hI
    -- 16.2. instantiate x := x in line 12, from 16.1
    exact (s12b x s16_1a s16_1b)
  -- 17. proof
  have s17 : ∀ x ∈ K, True := by
    intro x hK4
    -- 17.1. mun:in-subset, from K4, 3
    have s17_1 : x ∈ Finset.Icc (1 : ℤ) h := by
      have hI : x ∈ Finset.Icc (1 : ℤ) h := by (have hyp := ((Parley.Items.Stdlib.Sets.mun_in_subset (X := K) (Y := (Set.Icc (1 : ℤ) h : Set ℤ)) (u := x) s3 hK4)); simp only [Finset.mem_Icc]; exact hyp)
      exact hI
    -- 17.2. instantiate x := x in line 11, from 17.1
    exact trivial
  -- 18. proof
  have s18 : ∀ x ∈ M, True := by
    intro x hK5
    -- 18.1. mun:in-subset, from K5, 4
    have s18_1 : x ∈ Finset.Icc (1 : ℤ) h := by
      have hI : x ∈ Finset.Icc (1 : ℤ) h := by (have hyp := ((Parley.Items.Stdlib.Sets.mun_in_subset (X := M) (Y := (Set.Icc (1 : ℤ) h : Set ℤ)) (u := x) s4 hK5)); simp only [Finset.mem_Icc]; exact hyp)
      exact hI
    -- 18.2. instantiate x := x in line 11, from 18.1
    exact trivial
  -- 19. proof
  have s19 : ∀ x ∈ K, True := by
    intro x hK6
    -- 19.1. mun:in-subset, from K6, 3
    have s19_1 : x ∈ Finset.Icc (1 : ℤ) h := by
      have hI : x ∈ Finset.Icc (1 : ℤ) h := by (have hyp := ((Parley.Items.Stdlib.Sets.mun_in_subset (X := K) (Y := (Set.Icc (1 : ℤ) h : Set ℤ)) (u := x) s3 hK6)); simp only [Finset.mem_Icc]; exact hyp)
      exact hI
    -- 19.2. instantiate x := x in line 11, from 19.1
    -- 19.3. membership, from 19.2
    have r1330_1 : x ∈ Finset.Icc (1 : ℤ) h := by exact s19_1
    exact trivial
  -- 20. thm:product-congruent-termwise, from 5, 13, 15, 19
  have s20 : (∏ᶠ x ∈ K, (a * x : ℤ)) ≡ (∏ᶠ x ∈ K, (-1 * g x : ℤ)) [ZMOD n] := by exact (Parley.Items.Stdlib.Divisibility.thm_product_congruent_termwise (t := (fun x : ℤ => a * x)) (u := (fun x : ℤ => -1 * g x)) (X := K) s5 (n := n) hH1 s15)
  -- 21. thm:product-congruent-termwise u := (the map sending x ∈ M to g(x)), from 6, 14, 16
  have r1337_1 : Set.MapsTo (fun x : ℤ => g x) M (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := (fun x : ℤ => g x)) (X := M) (Y := (Set.univ : Set ℤ)) (by intro x _; exact Set.mem_univ _))
  have s21 : (∏ᶠ x ∈ M, (a * x : ℤ)) ≡ (∏ᶠ x ∈ M, (g x : ℤ)) [ZMOD n] := by exact (Parley.Items.Stdlib.Divisibility.thm_product_congruent_termwise (t := (fun x : ℤ => a * x)) (u := (fun x : ℤ => g x)) (X := M) s6 (n := n) hH1 s16)
  -- 22. D1, from D2
  have s22 : N = (K.ncard : ℤ) := rfl
  -- 23. mun:card-nat0, from 5
  have s23 : 0 ≤ (K.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := K) s5)
  -- 24. substitute N = |K| (line 22) into line 23
  have s24 : 0 ≤ N := Eq.subst (motive := (fun t : ℤ => 0 ≤ t)) s22.symm s23
  -- 25. calculation
  have s25 : (∏ᶠ x ∈ K, (-1 : ℤ)) = (-1) ^ N.toNat := by
    calc (∏ᶠ x ∈ K, (-1 : ℤ)) = (-1) ^ K.ncard := by exact (Parley.Items.Stdlib.Sums.mun_product_constant (X := K) s5 (c := (-1 : ℤ)))
      _ = (-1) ^ N.toNat := by
          have e_nat : K.ncard = (N).toNat := by (have hyp := s22.symm; omega)
          (have hyp := congrArg (fun t : ℕ => (((-1) ^ t) : ℤ)) e_nat; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 26. calculation
  have s26 : (∏ᶠ x ∈ K, (-1 * g x : ℤ)) = (-1) ^ N.toNat * (∏ᶠ x ∈ K, (g x : ℤ)) := by
    calc (∏ᶠ x ∈ K, (-1 * g x : ℤ)) = (∏ᶠ x ∈ K, (-1 : ℤ)) * (∏ᶠ x ∈ K, (g x : ℤ)) := by exact (Parley.Items.Stdlib.Sums.mun_product_of_products (t := (fun x : ℤ => (-1 : ℤ))) (u := g) (X := K) s5)
      _ = (-1) ^ N.toNat * (∏ᶠ x ∈ K, (g x : ℤ)) := congrArg (fun t : ℤ => t * (∏ᶠ x ∈ K, (g x : ℤ))) s25
  -- 27. mun:product-integer-terms, from 1
  have s27 : ∀ Y ∈ 𝒫 (Set.Icc (1 : ℤ) h : Set ℤ), True := by exact (Parley.Items.Stdlib.Sums.mun_product_integer_terms (t := g) (X := (Set.Icc (1 : ℤ) h : Set ℤ)) s1)
  -- 28. instantiate Y := K in line 27, from 3
  -- 29. instantiate Y := M in line 27, from 4
  -- 30. lem:product-of-multiples, from 5, 13
  -- 31. lem:product-of-multiples, from 6, 14
  -- 32. substitute ∏(x ∈ K) (−1)·g(x) = (−1)^N·∏(x ∈ K) g(x) (line 26) into line 20
  have s32 : (∏ᶠ x ∈ K, (a * x : ℤ)) ≡ (-1) ^ N.toNat * (∏ᶠ x ∈ K, (g x : ℤ)) [ZMOD n] := Eq.subst (motive := (fun t : ℤ => (∏ᶠ x ∈ K, (a * x : ℤ)) ≡ t [ZMOD n])) s26 s20
  -- 33. thm:congruent-products, from 21, 24, 28, 29, 30, 31, 32
  have s33 : (∏ᶠ x ∈ K, (a * x : ℤ)) * (∏ᶠ x ∈ M, (a * x : ℤ)) ≡ (-1) ^ N.toNat * (∏ᶠ x ∈ K, (g x : ℤ)) * (∏ᶠ x ∈ M, (g x : ℤ)) [ZMOD n] := by exact (Parley.Proofs.Hammack.CongruentProducts.CongruentProducts.congruent_products (a := ∏ᶠ x ∈ K, (a * x : ℤ)) (b := (-1) ^ N.toNat * (∏ᶠ x ∈ K, (g x : ℤ))) (c := ∏ᶠ x ∈ M, (a * x : ℤ)) (d := ∏ᶠ x ∈ M, (g x : ℤ)) (n := n) hH1 s32 s21)
  -- 34. mun:range-size
  have s34 : ((Set.Icc (1 : ℤ) h : Set ℤ).ncard : ℤ) = h := by exact (Parley.Items.Stdlib.Counting.mun_range_size (n := h) (le_of_lt hH2))
  -- 35. calculation
  have r1384_1 : 0 ≤ ((Set.Icc (1 : ℤ) h : Set ℤ).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := (Set.Icc (1 : ℤ) h : Set ℤ)) s1)
  have s35 : (∏ᶠ x ∈ K, (a * x : ℤ)) * (∏ᶠ x ∈ M, (a * x : ℤ)) = a ^ h.toNat * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) := by
    calc (∏ᶠ x ∈ K, (a * x : ℤ)) * (∏ᶠ x ∈ M, (a * x : ℤ)) = (∏ x ∈ Finset.Icc (1 : ℤ) h, (a * x : ℤ)) := by
          have hI : (∏ b ∈ Finset.Icc (1 : ℤ) h, (a * b : ℤ)) = (∏ᶠ b ∈ K, (a * b : ℤ)) * (∏ᶠ b ∈ M, (a * b : ℤ)) := by (have hyp := ((Parley.Items.Stdlib.Sums.mun_product_split (t := (fun x : ℤ => a * x)) (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := K) (Z := M) s1 s7 s8)); simp only [LeanBridges.Sums.finprod_Icc] at hyp; exact hyp)
          exact hI.symm
      _ = a ^ (Set.Icc (1 : ℤ) h : Set ℤ).ncard * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) := by
          have hI : (∏ x ∈ Finset.Icc (1 : ℤ) h, (a * x : ℤ)) = a ^ (Set.Icc (1 : ℤ) h : Set ℤ).ncard * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) := by (have hyp := ((Parley.Proofs.Wiedijk.QuadraticReciprocity.ProductOfMultiples.product_of_multiples (X := (Set.Icc (1 : ℤ) h : Set ℤ)) s2 s1 (a := a)).1); simp only [LeanBridges.Sums.finprod_Icc] at hyp; exact hyp)
          exact hI
      _ = a ^ h.toNat * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) := by
          have e_nat : (Set.Icc (1 : ℤ) h : Set ℤ).ncard = (h).toNat := by (have hyp := s34; omega)
          exact congrArg (fun t : ℕ => a ^ t * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ))) e_nat
  -- 36. calculation
  have s36 : (∏ᶠ x ∈ K, (g x : ℤ)) * (∏ᶠ x ∈ M, (g x : ℤ)) = (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) := by
    calc (∏ᶠ x ∈ K, (g x : ℤ)) * (∏ᶠ x ∈ M, (g x : ℤ)) = (∏ x ∈ Finset.Icc (1 : ℤ) h, (g x : ℤ)) := by
          have hI : (∏ x ∈ Finset.Icc (1 : ℤ) h, (g x : ℤ)) = (∏ᶠ x ∈ K, (g x : ℤ)) * (∏ᶠ x ∈ M, (g x : ℤ)) := by (have hyp := ((Parley.Items.Stdlib.Sums.mun_product_split (t := g) (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := K) (Z := M) s1 s7 s8)); simp only [LeanBridges.Sums.finprod_Icc] at hyp; exact hyp)
          exact hI.symm
      _ = (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) := s10
  -- 37. substitute
  have r1396_1 : 0 ≤ N := by exact s24
  have s37 : a ^ h.toNat * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) ≡ (-1) ^ N.toNat * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) [ZMOD n] := by
    have c1 : (∏ᶠ x ∈ K, (a * x : ℤ)) * (∏ᶠ x ∈ M, (a * x : ℤ)) = a ^ h.toNat * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) := congrArg (fun t : ℤ => t) s35
    have row1 : a ^ h.toNat * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) ≡ (-1) ^ N.toNat * (∏ᶠ x ∈ K, (g x : ℤ)) * (∏ᶠ x ∈ M, (g x : ℤ)) [ZMOD n] := Eq.subst (motive := (fun t : ℤ => t ≡ (-1) ^ N.toNat * (∏ᶠ x ∈ K, (g x : ℤ)) * (∏ᶠ x ∈ M, (g x : ℤ)) [ZMOD n])) c1 s33
    have c2 : (-1) ^ N.toNat * (∏ᶠ x ∈ K, (g x : ℤ)) * (∏ᶠ x ∈ M, (g x : ℤ)) = (-1) ^ N.toNat * ((∏ᶠ x ∈ K, (g x : ℤ)) * (∏ᶠ x ∈ M, (g x : ℤ))) := by ring1
    have row2 : a ^ h.toNat * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) ≡ (-1) ^ N.toNat * ((∏ᶠ x ∈ K, (g x : ℤ)) * (∏ᶠ x ∈ M, (g x : ℤ))) [ZMOD n] := Eq.subst (motive := (fun t : ℤ => a ^ h.toNat * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) ≡ t [ZMOD n])) c2 row1
    have c3 : (∏ᶠ x ∈ K, (g x : ℤ)) * (∏ᶠ x ∈ M, (g x : ℤ)) = (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) := congrArg (fun t : ℤ => t) s36
    have row3 : a ^ h.toNat * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) ≡ (-1) ^ N.toNat * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) [ZMOD n] := Eq.subst (motive := (fun t : ℤ => a ^ h.toNat * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) ≡ (-1) ^ N.toNat * t [ZMOD n])) c3 row2
    exact row3
  rw [hD1] at s37; exact_mod_cast s37

end Parley.Proofs.Wiedijk.QuadraticReciprocity.SignedMultiples
