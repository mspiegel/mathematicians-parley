module

public import Functions
public import Matrices
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Matrices
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums

/-! Written from corpus/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Matrices.EntrywisePolynomialComplex

theorem entrywise_polynomial_complex (n : ℤ) (hH1 : 0 < n) (d : ℤ) (hH2 : 0 ≤ d) (M : ℂ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hH3 : Set.MapsTo M (Set.univ : Set ℂ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) (hH4 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → (∀ j : ℤ, j ∈ Finset.Icc 1 n → (∃ c : ℤ → ℂ, Set.MapsTo c (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ t : ℂ, LeanBridges.Matrices.entry (M t) i j = (∑ k ∈ Finset.Icc (0 : ℤ) d, (c k * t ^ k.toNat : ℂ)))))) :
    (∃ B : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ, Set.MapsTo B (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) ∧ (∀ t : ℂ, M t = (∑ k ∈ Finset.Icc (0 : ℤ) d, t ^ k.toNat • B k))) := by
  -- 1. induction on m starting at 0
  have s1 : ∀ m : ℤ, 0 ≤ m → m ≤ n → (∃ B : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ, Set.MapsTo B (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) ∧ (∀ x : ℤ, x ∈ Finset.Icc 1 n → (∀ y : ℤ, y ∈ Finset.Icc 1 n → (∀ t : ℂ, x ≤ m → LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (B k) x y : ℂ)))))) := by
    intro m h_m
    replace h_m : 0 ≤ m := by omega
    induction m, h_m using LeanBridges.Functions.le_induction with
    | base =>
      intro hC1
      set Z : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ := fun k : ℤ => (0 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) with hD1
      -- 1.1. membership, from D1
      -- 1.2. mun:function-into, from 1.1
      have s1_2 : Set.MapsTo Z (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := Z) (X := (Set.Icc (0 : ℤ) d : Set ℤ)) (Y := (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) (by intro x _; exact Set.mem_univ _))
      -- 1.3. proof
      have s1_3 : ∀ x : ℤ, x ∈ Finset.Icc 1 n → (∀ y : ℤ, y ∈ Finset.Icc 1 n → (∀ t : ℂ, x ≤ 0 → LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (Z k) x y : ℂ)))) := by
        intro x hK1
        have hK1_bounds := Finset.mem_Icc.mp hK1
        intro y hK2
        have hK2_bounds := Finset.mem_Icc.mp hK2
        intro t
        intro hC2
        -- 1.3.1. mun:range-bounds a := 1, b := n, k := x, from K1
        have s1_3_1a : 1 ≤ x := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (1 : ℤ)) (b := n) (k := x) hK1)
        have s1_3_1b : x ≤ n := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (1 : ℤ)) (b := n) (k := x) hK1)
        -- 1.3.2. inequalities, from 1.3.1
        have s1_3_2 : ¬ x ≤ 0 := by linarith only [s1_3_1a]
        exact absurd hC2 s1_3_2
      -- 1.4. exhibit, from 1.2, 1.3
      exact ⟨Z, Set.mapsTo_univ _ _, s1_3⟩
    | succ m hK hIH =>
      intro hC3
      -- 1.5. inequalities, from C3
      have s1_5 : m ≤ n := by linarith only [hC3]
      -- 1.6. mun:modus-ponens, from IH, 1.5
      have s1_6 : ∃ B : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ, Set.MapsTo B (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) ∧ (∀ x : ℤ, x ∈ Finset.Icc 1 n → (∀ y : ℤ, y ∈ Finset.Icc 1 n → (∀ t : ℂ, x ≤ m → LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (B k) x y : ℂ))))) := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := m ≤ n) (Q := ∃ B : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ, Set.MapsTo B (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) ∧ (∀ x : ℤ, x ∈ Finset.Icc 1 n → (∀ y : ℤ, y ∈ Finset.Icc 1 n → (∀ t : ℂ, x ≤ m → LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (B k) x y : ℂ)))))) hIH s1_5)
      -- 1.7. obtain B from line 1.6
      obtain ⟨B, s1_7a, s1_7b⟩ := s1_6
      -- 1.8. def:range-between k := m + 1, a := 1, b := n
      have r1007_1 : 1 ≤ m + 1 := by linarith only [hK]
      have r1007_2 : m + 1 ≤ n := by exact hC3
      have s1_8 : m + 1 ∈ Finset.Icc (1 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range_between (k := m + 1) (a := (1 : ℤ)) (b := n))).mpr ⟨r1007_1, r1007_2⟩
      -- 1.9. induction on l starting at 0
      have s1_9 : ∀ l : ℤ, 0 ≤ l → l ≤ n → (∃ C : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ, Set.MapsTo C (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) ∧ (∀ x : ℤ, x ∈ Finset.Icc 1 n → (∀ y : ℤ, y ∈ Finset.Icc 1 n → (∀ t : ℂ, x ≤ m ∨ x = m + 1 ∧ y ≤ l → LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (C k) x y : ℂ)))))) := by
        intro l h_l
        replace h_l : 0 ≤ l := by omega
        induction l, h_l using LeanBridges.Functions.le_induction with
        | base =>
          intro hC4
          -- 1.9.1. proof
          have s1_9_1 : ∀ x : ℤ, x ∈ Finset.Icc 1 n → (∀ y : ℤ, y ∈ Finset.Icc 1 n → (∀ t : ℂ, x ≤ m ∨ x = m + 1 ∧ y ≤ 0 → LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (B k) x y : ℂ)))) := by
            intro x hK4
            have hK4_bounds := Finset.mem_Icc.mp hK4
            intro y hK5
            have hK5_bounds := Finset.mem_Icc.mp hK5
            intro t
            intro hC5
            -- 1.9.1.1. cases, from C5
            rcases hC5 with hC6 | hC7
            · skip
              -- 1.9.1.1.1. instantiate x := x, y := y, t := t in line 1.7, from C6, K4, K5
              exact (s1_7b x hK4 y hK5 t hC6)
            · skip
              -- 1.9.1.1.2. restate C7
              have s1_9_1_1_2 : y ≤ 0 := by exact hC7.2
              -- 1.9.1.1.3. mun:range-bounds a := 1, b := n, k := y, from K5
              have s1_9_1_1_3a : 1 ≤ y := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (1 : ℤ)) (b := n) (k := y) hK5)
              have s1_9_1_1_3b : y ≤ n := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (1 : ℤ)) (b := n) (k := y) hK5)
              -- 1.9.1.1.4. inequalities, from 1.9.1.1.3
              have s1_9_1_1_4 : ¬ y ≤ 0 := by linarith only [s1_9_1_1_3a]
              exact absurd s1_9_1_1_2 s1_9_1_1_4
          -- 1.9.2. exhibit, from 1.7, 1.9.1
          exact ⟨B, Set.mapsTo_univ _ _, s1_9_1⟩
        | succ l hK7 hIH1 =>
          intro hC8
          -- 1.9.3. inequalities, from C8
          have s1_9_3 : l ≤ n := by linarith only [hC8]
          -- 1.9.4. mun:modus-ponens, from IH1, 1.9.3
          have s1_9_4 : ∃ C : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ, Set.MapsTo C (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) ∧ (∀ x : ℤ, x ∈ Finset.Icc 1 n → (∀ y : ℤ, y ∈ Finset.Icc 1 n → (∀ t : ℂ, x ≤ m ∨ x = m + 1 ∧ y ≤ l → LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (C k) x y : ℂ))))) := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := l ≤ n) (Q := ∃ C : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ, Set.MapsTo C (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) ∧ (∀ x : ℤ, x ∈ Finset.Icc 1 n → (∀ y : ℤ, y ∈ Finset.Icc 1 n → (∀ t : ℂ, x ≤ m ∨ x = m + 1 ∧ y ≤ l → LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (C k) x y : ℂ)))))) hIH1 s1_9_3)
          -- 1.9.5. obtain C from line 1.9.4
          obtain ⟨C, s1_9_5a, s1_9_5b⟩ := s1_9_4
          -- 1.9.6. def:range-between k := l + 1, a := 1, b := n
          have r1065_1 : 1 ≤ l + 1 := by linarith only [hK7]
          have r1065_2 : l + 1 ≤ n := by exact hC8
          have s1_9_6 : l + 1 ∈ Finset.Icc (1 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range_between (k := l + 1) (a := (1 : ℤ)) (b := n))).mpr ⟨r1065_1, r1065_2⟩
          -- 1.9.7. instantiate i := m + 1, j := l + 1 in H4, from 1.8, 1.9.6
          have s1_9_7 : ∃ c : ℤ → ℂ, Set.MapsTo c (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ t : ℂ, LeanBridges.Matrices.entry (M t) (m + 1) (l + 1) = (∑ k ∈ Finset.Icc (0 : ℤ) d, (c k * t ^ k.toNat : ℂ))) := by exact (hH4 (m + 1) s1_8 (l + 1) s1_9_6)
          -- 1.9.8. obtain c from line 1.9.7
          obtain ⟨c, _, s1_9_8⟩ := s1_9_7
          set E : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ := LeanBridges.Matrices.ofEntries (fun i : ℤ => fun j : ℤ => @ite _ (i = m + 1 ∧ j = l + 1) (Classical.propDecidable (i = m + 1 ∧ j = l + 1)) 1 0) with hD2
          have r1079_1 : m + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_8
          have r1079_2 : l + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_9_6
          set w : ℤ → ℂ := fun k : ℤ => c k - LeanBridges.Matrices.entry (C k) (m + 1) (l + 1) with hD3
          set F : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ := fun k : ℤ => C k + w k • LeanBridges.Matrices.complexOf E with hD4
          -- 1.9.9. membership, from D2
          -- 1.9.10. membership, from D3, 1.9.8
          -- 1.9.11. mun:function-into, from 1.9.10
          -- 1.9.12. membership, from D4, 1.9.5, 1.9.9, 1.9.11
          -- 1.9.13. mun:function-into, from 1.9.12
          have s1_9_13 : Set.MapsTo F (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := F) (X := (Set.Icc (0 : ℤ) d : Set ℤ)) (Y := (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) (by intro x _; exact Set.mem_univ _))
          -- 1.9.14. proof
          have s1_9_14 : ∀ x : ℤ, x ∈ Finset.Icc 1 n → (∀ y : ℤ, y ∈ Finset.Icc 1 n → (∀ t : ℂ, x ≤ m ∨ x = m + 1 ∧ y ≤ l → LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (F k) x y : ℂ)))) := by
            intro x hK8
            have hK8_bounds := Finset.mem_Icc.mp hK8
            intro y hK9
            have hK9_bounds := Finset.mem_Icc.mp hK9
            intro t
            intro hC9
            -- 1.9.14.1. cases, from C9
            have s1_9_14_1 : ¬ (x = m + 1 ∧ y = l + 1) := by
              rcases hC9 with hC10 | hC11
              · skip
                -- 1.9.14.1.1. contradiction
                intro hS1
                -- 1.9.14.1.1.1. substitute x = m + 1 (S1) into C10
                have s1_9_14_1_1_1 : m + 1 ≤ m := Eq.subst (motive := (fun u : ℤ => u ≤ m)) hS1.1 hC10
                -- 1.9.14.1.1.2. inequalities
                have s1_9_14_1_1_2 : ¬ m + 1 ≤ m := by linarith
                exact s1_9_14_1_1_2 s1_9_14_1_1_1
              · skip
                -- 1.9.14.1.2. contradiction
                intro hS2
                -- 1.9.14.1.2.1. restate C11
                have s1_9_14_1_2_1 : y ≤ l := by exact hC11.2
                -- 1.9.14.1.2.2. substitute y = l + 1 (S2) into line 1.9.14.1.2.1
                have s1_9_14_1_2_2 : l + 1 ≤ l := Eq.subst (motive := (fun u : ℤ => u ≤ l)) hS2.2 s1_9_14_1_2_1
                -- 1.9.14.1.2.3. inequalities
                have s1_9_14_1_2_3 : ¬ l + 1 ≤ l := by linarith
                exact s1_9_14_1_2_3 s1_9_14_1_2_2
            -- 1.9.14.2. D2, from K8, K9, 1.9.14.1
            have s1_9_14_2 : LeanBridges.Matrices.entry E x y = 0 := by simp (disch := omega) only [hD2, LeanBridges.Matrices.entry_ofEntries _ hK8 hK9, ↓ite_eq_right s1_9_14_1]
            -- 1.9.14.3. instantiate x := x, y := y, t := t in line 1.9.5, from C9, K8, K9
            have s1_9_14_3 : LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (C k) x y : ℂ)) := by exact (s1_9_5b x hK8 y hK9 t hC9)
            -- 1.9.14.4. proof
            have s1_9_14_4 : ∀ k : ℤ, k ∈ Finset.Icc 0 d → t ^ k.toNat * LeanBridges.Matrices.entry (F k) x y = t ^ k.toNat * LeanBridges.Matrices.entry (C k) x y := by
              intro k hK11
              have hK11_bounds := Finset.mem_Icc.mp hK11
              -- 1.9.14.4.1. mun:function-value f := w, from K11, 1.9.11
              -- 1.9.14.4.2. calculation
              have r1155_1 : k ∈ Finset.Icc (0 : ℤ) d := by exact hK11
              have s1_9_14_4_2 : LeanBridges.Matrices.entry (F k) x y = LeanBridges.Matrices.entry (C k) x y := by
                calc LeanBridges.Matrices.entry (F k) x y = LeanBridges.Matrices.entry (C k + w k • LeanBridges.Matrices.complexOf E) x y := by simp (disch := omega) only [hD4]
                  _ = LeanBridges.Matrices.entry (C k) x y + w k * ((LeanBridges.Matrices.entry E x y : ℝ) : ℂ) := by
                      have hI : LeanBridges.Matrices.entry (C k + w k • LeanBridges.Matrices.complexOf E) x y = LeanBridges.Matrices.entry (C k) x y + w k * ((LeanBridges.Matrices.entry E x y : ℝ) : ℂ) := by (have h := ((Parley.Items.Stdlib.Matrices.mun_matrix_entry_of_a_sum (n := n) hH1 (m := n) hH1 (c := w k) (X := C k) (Y := LeanBridges.Matrices.complexOf E) (i := x) hK8 (j := y) hK9)); simp only [LeanBridges.Matrices.entry_complexOf] at h; exact h)
                      exact hI
                  _ = LeanBridges.Matrices.entry (C k) x y + w k * 0 := by
                      have e_w : ((LeanBridges.Matrices.entry E x y : ℝ) : ℂ) = 0 := by have h := congrArg (fun x : ℝ => (x : ℂ)) s1_9_14_2; push_cast at h ⊢; linear_combination h
                      exact congrArg (fun u : ℂ => LeanBridges.Matrices.entry (C k) x y + w k * u) e_w
                  _ = LeanBridges.Matrices.entry (C k) x y := by ring1
              -- 1.9.14.4.3. substitute F(k)(x, y) = C(k)(x, y) (line 1.9.14.4.2)
              exact congrArg (fun u : ℂ => t ^ k.toNat * u) s1_9_14_4_2
            -- 1.9.14.5. calculation
            calc LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (C k) x y : ℂ)) := s1_9_14_3
              _ = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (F k) x y : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => t ^ k.toNat * LeanBridges.Matrices.entry (C k) x y)) (u := (fun k : ℤ => t ^ k.toNat * LeanBridges.Matrices.entry (F k) x y)) (a := (0 : ℤ)) (b := d) (fun k h_k => (s1_9_14_4 k h_k).symm))
          -- 1.9.15. algebra
          have s1_9_15 : m + 1 = m + 1 := by ring1
          -- 1.9.16. algebra
          have s1_9_16 : l + 1 = l + 1 := by ring1
          -- 1.9.17. join 1.9.15, 1.9.16
          have s1_9_17 : m + 1 = m + 1 ∧ l + 1 = l + 1 := ⟨s1_9_15, s1_9_16⟩
          -- 1.9.18. D2, from 1.8, 1.9.6, 1.9.17
          have s1_9_18 : LeanBridges.Matrices.entry E (m + 1) (l + 1) = 1 := by simp (disch := omega) only [hD2, LeanBridges.Matrices.entry_ofEntries _ s1_8 s1_9_6, ↓ite_eq_left s1_9_17]
          -- 1.9.19. proof
          have r1184_1 : m + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_8
          have r1184_2 : l + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_9_6
          have s1_9_19 : ∀ k : ℤ, k ∈ Finset.Icc 0 d → LeanBridges.Matrices.entry (F k) (m + 1) (l + 1) = c k := by
            intro k hK12
            have hK12_bounds := Finset.mem_Icc.mp hK12
            -- 1.9.19.1. mun:function-value f := w, from K12, 1.9.11
            -- 1.9.19.2. mun:function-value f := c, from K12, 1.9.8
            -- 1.9.19.3. D3, from K12
            have r1196_1 : m + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_8
            have r1196_2 : l + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_9_6
            have s1_9_19_3 : w k = c k - LeanBridges.Matrices.entry (C k) (m + 1) (l + 1) := by simp (disch := omega) only [hD3]
            -- 1.9.19.4. calculation
            have r1201_1 : k ∈ Finset.Icc (0 : ℤ) d := by exact hK12
            have r1201_2 : m + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_8
            have r1201_3 : l + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_9_6
            calc LeanBridges.Matrices.entry (F k) (m + 1) (l + 1) = LeanBridges.Matrices.entry (C k + w k • LeanBridges.Matrices.complexOf E) (m + 1) (l + 1) := by simp (disch := omega) only [hD4]
              _ = LeanBridges.Matrices.entry (C k) (m + 1) (l + 1) + w k * ((LeanBridges.Matrices.entry E (m + 1) (l + 1) : ℝ) : ℂ) := by
                  have hI : LeanBridges.Matrices.entry (C k + w k • LeanBridges.Matrices.complexOf E) (m + 1) (l + 1) = LeanBridges.Matrices.entry (C k) (m + 1) (l + 1) + w k * ((LeanBridges.Matrices.entry E (m + 1) (l + 1) : ℝ) : ℂ) := by (have h := ((Parley.Items.Stdlib.Matrices.mun_matrix_entry_of_a_sum (n := n) hH1 (m := n) hH1 (c := w k) (X := C k) (Y := LeanBridges.Matrices.complexOf E) (i := m + 1) r1201_2 (j := l + 1) r1201_3)); simp only [LeanBridges.Matrices.entry_complexOf] at h; exact h)
                  exact hI
              _ = LeanBridges.Matrices.entry (C k) (m + 1) (l + 1) + w k * 1 := by
                  have e_w : ((LeanBridges.Matrices.entry E (m + 1) (l + 1) : ℝ) : ℂ) = 1 := by have h := congrArg (fun x : ℝ => (x : ℂ)) s1_9_18; push_cast at h ⊢; linear_combination h
                  exact congrArg (fun t : ℂ => LeanBridges.Matrices.entry (C k) (m + 1) (l + 1) + w k * t) e_w
              _ = LeanBridges.Matrices.entry (C k) (m + 1) (l + 1) + (c k - LeanBridges.Matrices.entry (C k) (m + 1) (l + 1)) * 1 := congrArg (fun t : ℂ => LeanBridges.Matrices.entry (C k) (m + 1) (l + 1) + t * 1) s1_9_19_3
              _ = c k := by
                  refine (show LeanBridges.Matrices.entry (C k) (m + 1) (l + 1) + (c k - LeanBridges.Matrices.entry (C k) (m + 1) (l + 1)) * 1 = c k ↔ LeanBridges.Matrices.entry (C k) (m + 1) (l + 1) + (c k - LeanBridges.Matrices.entry (C k) (m + 1) (l + 1)) = c k by simp only [mul_one]).mpr ?_
                  ring1
          -- 1.9.20. proof
          have s1_9_20 : ∀ x : ℤ, x ∈ Finset.Icc 1 n → (∀ y : ℤ, y ∈ Finset.Icc 1 n → (∀ t : ℂ, x ≤ m ∨ x = m + 1 ∧ y ≤ l + 1 → LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (F k) x y : ℂ)))) := by
            intro x hK13
            have hK13_bounds := Finset.mem_Icc.mp hK13
            intro y hK14
            have hK14_bounds := Finset.mem_Icc.mp hK14
            intro t
            intro hC12
            -- 1.9.20.1. cases, from C12
            rcases hC12 with hC13 | hC14
            · skip
              -- 1.9.20.1.1. mun:or-left, from C13
              have s1_9_20_1_1 : x ≤ m ∨ x = m + 1 ∧ y ≤ l := by exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := x ≤ m) (Q := x = m + 1 ∧ y ≤ l) hC13)
              -- 1.9.20.1.2. instantiate x := x, y := y, t := t in line 1.9.14, from K13, K14, 1.9.20.1.1
              exact (s1_9_14 x hK13 y hK14 t s1_9_20_1_1)
            · skip
              -- 1.9.20.1.3. restate C14
              have s1_9_20_1_3 : x = m + 1 := by exact hC14.1
              -- 1.9.20.1.4. restate C14
              have s1_9_20_1_4 : y ≤ l + 1 := by exact hC14.2
              -- 1.9.20.1.5. mun:le-cases x := y, y := l + 1, from 1.9.20.1.4
              have s1_9_20_1_5 : y < l + 1 ∨ y = l + 1 := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := y) (y := l + 1))).mp s1_9_20_1_4
              -- 1.9.20.1.6. cases, from 1.9.20.1.5
              rcases s1_9_20_1_5 with hC15 | hC16
              · skip
                -- 1.9.20.1.6.1. mun:integer-step m := y, n := l + 1, from C15
                have s1_9_20_1_6_1 : y + 1 ≤ l + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := y) (n := l + 1) hC15)
                -- 1.9.20.1.6.2. inequalities, from 1.9.20.1.6.1
                have s1_9_20_1_6_2 : y ≤ l := by linarith only [s1_9_20_1_6_1]
                -- 1.9.20.1.6.3. join 1.9.20.1.3, 1.9.20.1.6.2
                have s1_9_20_1_6_3 : x = m + 1 ∧ y ≤ l := ⟨s1_9_20_1_3, s1_9_20_1_6_2⟩
                -- 1.9.20.1.6.4. mun:or-right, from 1.9.20.1.6.3
                have s1_9_20_1_6_4 : x ≤ m ∨ x = m + 1 ∧ y ≤ l := by exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := x ≤ m) (Q := x = m + 1 ∧ y ≤ l) s1_9_20_1_6_3)
                -- 1.9.20.1.6.5. instantiate x := x, y := y, t := t in line 1.9.14, from K13, K14, 1.9.20.1.6.4
                exact (s1_9_14 x hK13 y hK14 t s1_9_20_1_6_4)
              · skip
                -- 1.9.20.1.6.6. proof
                have r1269_1 : m + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_8
                have r1269_2 : l + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_9_6
                have s1_9_20_1_6_6 : ∀ k : ℤ, k ∈ Finset.Icc 0 d → t ^ k.toNat * LeanBridges.Matrices.entry (F k) (m + 1) (l + 1) = c k * t ^ k.toNat := by
                  intro k hK16
                  have hK16_bounds := Finset.mem_Icc.mp hK16
                  -- 1.9.20.1.6.6.1. instantiate k := k in line 1.9.19, from K16
                  have r1275_1 : m + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_8
                  have r1275_2 : l + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_9_6
                  have s1_9_20_1_6_6_1 : LeanBridges.Matrices.entry (F k) (m + 1) (l + 1) = c k := by exact (s1_9_19 k hK16)
                  -- 1.9.20.1.6.6.2. calculation
                  have r1280_1 : m + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_8
                  have r1280_2 : l + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_9_6
                  calc t ^ k.toNat * LeanBridges.Matrices.entry (F k) (m + 1) (l + 1) = t ^ k.toNat * c k := congrArg (fun u : ℂ => t ^ k.toNat * u) s1_9_20_1_6_6_1
                    _ = c k * t ^ k.toNat := by ring1
                -- 1.9.20.1.6.7. calculation
                have r1288_1 : m + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_8
                have r1288_2 : l + 1 ∈ Finset.Icc (1 : ℤ) n := by exact s1_9_6
                calc LeanBridges.Matrices.entry (M t) x y = LeanBridges.Matrices.entry (M t) (m + 1) y := congrArg (fun u : ℤ => LeanBridges.Matrices.entry (M t) u y) s1_9_20_1_3
                  _ = LeanBridges.Matrices.entry (M t) (m + 1) (l + 1) := congrArg (fun u : ℤ => LeanBridges.Matrices.entry (M t) (m + 1) u) hC16
                  _ = (∑ k ∈ Finset.Icc (0 : ℤ) d, (c k * t ^ k.toNat : ℂ)) := by exact (s1_9_8 t)
                  _ = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (F k) (m + 1) (l + 1) : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => c k * t ^ k.toNat)) (u := (fun k : ℤ => t ^ k.toNat * LeanBridges.Matrices.entry (F k) (m + 1) (l + 1))) (a := (0 : ℤ)) (b := d) (fun k h_k => (s1_9_20_1_6_6 k h_k).symm))
                  _ = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (F k) x (l + 1) : ℂ)) := congrArg (fun u : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (F k) u (l + 1) : ℂ)) s1_9_20_1_3.symm
                  _ = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (F k) x y : ℂ)) := congrArg (fun u : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (F k) x u : ℂ)) hC16.symm
          -- 1.9.21. exhibit, from 1.9.13, 1.9.20
          exact ⟨F, Set.mapsTo_univ _ _, s1_9_20⟩
      -- 1.10. instantiate l := n in line 1.9
      have r1302_1 : n ≤ n := by linarith
      have s1_10 : ∃ C : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ, Set.MapsTo C (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) ∧ (∀ x : ℤ, x ∈ Finset.Icc 1 n → (∀ y : ℤ, y ∈ Finset.Icc 1 n → (∀ t : ℂ, x ≤ m ∨ x = m + 1 ∧ y ≤ n → LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (C k) x y : ℂ))))) := by exact (s1_9 n (le_of_lt hH1) r1302_1)
      -- 1.11. obtain C from line 1.10
      obtain ⟨C, s1_11a, s1_11b⟩ := s1_10
      -- 1.12. proof
      have s1_12 : ∀ x : ℤ, x ∈ Finset.Icc 1 n → (∀ y : ℤ, y ∈ Finset.Icc 1 n → (∀ t : ℂ, x ≤ m + 1 → LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (C k) x y : ℂ)))) := by
        intro x hK17
        have hK17_bounds := Finset.mem_Icc.mp hK17
        intro y hK18
        have hK18_bounds := Finset.mem_Icc.mp hK18
        intro t
        intro hC17
        -- 1.12.1. mun:le-cases y := m + 1, from C17
        have s1_12_1 : x < m + 1 ∨ x = m + 1 := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := x) (y := m + 1))).mp hC17
        -- 1.12.2. cases, from 1.12.1
        have s1_12_2 : x ≤ m ∨ x = m + 1 ∧ y ≤ n := by
          rcases s1_12_1 with hC18 | hC19
          · skip
            -- 1.12.2.1. mun:integer-step m := x, n := m + 1, from C18
            have s1_12_2_1 : x + 1 ≤ m + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := x) (n := m + 1) hC18)
            -- 1.12.2.2. inequalities, from 1.12.2.1
            have s1_12_2_2 : x ≤ m := by linarith only [s1_12_2_1]
            -- 1.12.2.3. mun:or-left, from 1.12.2.2
            exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := x ≤ m) (Q := x = m + 1 ∧ y ≤ n) s1_12_2_2)
          · skip
            -- 1.12.2.4. mun:range-bounds a := 1, b := n, k := y, from K18
            have s1_12_2_4a : 1 ≤ y := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (1 : ℤ)) (b := n) (k := y) hK18)
            have s1_12_2_4b : y ≤ n := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (1 : ℤ)) (b := n) (k := y) hK18)
            -- 1.12.2.5. join C19, 1.12.2.4
            have s1_12_2_5 : x = m + 1 ∧ y ≤ n := ⟨hC19, s1_12_2_4b⟩
            -- 1.12.2.6. mun:or-right, from 1.12.2.5
            exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := x ≤ m) (Q := x = m + 1 ∧ y ≤ n) s1_12_2_5)
        -- 1.12.3. instantiate x := x, y := y, t := t in line 1.11, from K17, K18, 1.12.2
        exact (s1_11b x hK17 y hK18 t s1_12_2)
      -- 1.13. exhibit, from 1.11, 1.12
      exact ⟨C, Set.mapsTo_univ _ _, s1_12⟩
  -- 2. instantiate m := n in line 1
  have r1352_1 : n ≤ n := by linarith
  have s2 : ∃ B : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ, Set.MapsTo B (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) ∧ (∀ x : ℤ, x ∈ Finset.Icc 1 n → (∀ y : ℤ, y ∈ Finset.Icc 1 n → (∀ t : ℂ, x ≤ n → LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (B k) x y : ℂ))))) := by exact (s1 n (le_of_lt hH1) r1352_1)
  -- 3. obtain B from line 2
  obtain ⟨B, s3a, s3b⟩ := s2
  -- 4. proof
  have s4 : ∀ t : ℂ, M t = (∑ k ∈ Finset.Icc (0 : ℤ) d, t ^ k.toNat • B k) := by
    intro t
    -- 4.1. proof
    have s4_1 : ∀ x : ℤ, x ∈ Finset.Icc 1 n → (∀ y : ℤ, y ∈ Finset.Icc 1 n → LeanBridges.Matrices.entry (M t) x y = LeanBridges.Matrices.entry (∑ k ∈ Finset.Icc (0 : ℤ) d, t ^ k.toNat • B k) x y) := by
      intro x hK21
      have hK21_bounds := Finset.mem_Icc.mp hK21
      intro y hK22
      have hK22_bounds := Finset.mem_Icc.mp hK22
      -- 4.1.1. mun:range-bounds a := 1, b := n, k := x, from K21
      have s4_1_1a : 1 ≤ x := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (1 : ℤ)) (b := n) (k := x) hK21)
      have s4_1_1b : x ≤ n := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (1 : ℤ)) (b := n) (k := x) hK21)
      -- 4.1.2. calculation
      calc LeanBridges.Matrices.entry (M t) x y = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (B k) x y : ℂ)) := by exact (s3b x hK21 y hK22 t (Finset.mem_Icc.mp hK21).2)
        _ = LeanBridges.Matrices.entry (∑ k ∈ Finset.Icc (0 : ℤ) d, t ^ k.toNat • B k) x y := by
            have hI : LeanBridges.Matrices.entry (∑ e ∈ Finset.Icc (0 : ℤ) d, t ^ e.toNat • B e) x y = (∑ e ∈ Finset.Icc (0 : ℤ) d, (t ^ e.toNat * LeanBridges.Matrices.entry (B e) x y : ℂ)) := by exact ((Parley.Items.Stdlib.Matrices.mun_matrix_entry_of_a_sum_of_multiples (c := (fun k : ℤ => t ^ k.toNat)) (n := n) hH1 (a := (0 : ℤ)) (b := d) (X := B) (Set.mapsTo_univ _ _) (i := x) hK21 (j := y) hK22))
            exact hI.symm
    -- 4.2. mun:matrices-equal-by-entries m := n, X := M(t), Y := Σ(k = 0 to d) t^k·B(k), from 4.1
    exact (Parley.Items.Stdlib.Matrices.mun_matrices_equal_by_entries (n := n) hH1 (m := n) hH1 (X := M t) (Y := ∑ k ∈ Finset.Icc (0 : ℤ) d, t ^ k.toNat • B k) s4_1)
  -- 5. exhibit, from 3, 4
  exact ⟨B, Set.mapsTo_univ _ _, s4⟩

end Parley.Stdlib.Matrices.EntrywisePolynomialComplex
