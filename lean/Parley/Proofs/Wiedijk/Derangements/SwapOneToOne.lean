module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Reasoning

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.SwapOneToOne

lemma swap_one_to_one {α : Type*} [Nonempty α] (A : Set α) (a : α) (hH2 : a ∈ A) (b : α) (hH3 : b ∈ A) (s : α → α) (hD1 : ∀ x : α, x ∈ A → s x = @ite _ (x = a) (Classical.propDecidable (x = a)) b (@ite _ (x = b) (Classical.propDecidable (x = b)) a x)) :
    (Set.MapsTo s A A ∧ Set.InjOn s A) ∧ s a = b := by
  -- 1. proof
  have s1 : ∀ x ∈ A, x = a → s x = b := by
    intro x hK1
    intro hA1
    -- 1.1. D1, from A1, K1
    simp (disch := omega) only [hD1 _ hK1, ↓ite_eq_left hA1]
  -- 2. instantiate x := a in line 1, from H2
  have s2 : s a = b := by exact (s1 a hH2 rfl)
  -- 3. proof
  have s3 : ∀ x ∈ A, ¬ x = a ∧ x = b → s x = a := by
    intro x hK2
    intro hA2
    -- 3.1. D1, from A2, K2
    simp (disch := omega) only [hD1 _ hK2, ↓ite_eq_right hA2.1, ↓ite_eq_left hA2.2]
  -- 4. proof
  have s4 : ∀ x ∈ A, s x ∈ A ∧ s (s x) = x := by
    intro x hK3
    -- 4.1. axi:excluded-middle P := x = a
    have s4_1 : x = a ∨ ¬ x = a := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := x = a))
    -- 4.2. axi:excluded-middle P := x = b
    have s4_2 : x = b ∨ ¬ x = b := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := x = b))
    -- 4.3. axi:excluded-middle P := b = a
    have s4_3 : b = a ∨ ¬ b = a := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := b = a))
    -- 4.4. cases, from 4.1
    rcases s4_1 with hC1 | hC4
    · skip
      -- 4.4.1. cases, from 4.3
      have s4_4_1 : s b = a := by
        rcases s4_3 with hC2 | hC3
        · skip
          -- 4.4.1.1. calculation
          calc s b = s a := congrArg (fun t : α => s t) hC2
            _ = b := s2
            _ = a := hC2
        · skip
          -- 4.4.1.2. instantiate x := b in line 3, from C3, H3
          exact (s3 b hH3 ⟨hC3, rfl⟩)
      -- 4.4.2. calculation
      have s4_4_2 : s x = b := by
        calc s x = s a := congrArg (fun t : α => s t) hC1
          _ = b := s2
      -- 4.4.3. substitute s(x) = b (line 4.4.2) into H3
      have s4_4_3 : s x ∈ A := Eq.subst (motive := (fun t : α => t ∈ A)) s4_4_2.symm hH3
      -- 4.4.4. calculation
      have r314_1 : s x ∈ A := by exact s4_4_3
      have s4_4_4 : s (s x) = x := by
        calc s (s x) = s b := congrArg (fun t : α => s t) s4_4_2
          _ = a := s4_4_1
          _ = x := hC1.symm
      -- 4.4.5. join 4.4.3, 4.4.4
      exact ⟨s4_4_3, s4_4_4⟩
    · skip
      -- 4.4.6. cases, from 4.2
      rcases s4_2 with hC5 | hC6
      · skip
        -- 4.4.6.1. D1, from C4, C5, K3
        have s4_4_6_1 : s x = a := by simp (disch := omega) only [hD1 _ hK3, ↓ite_eq_right hC4, ↓ite_eq_left hC5]
        -- 4.4.6.2. substitute s(x) = a (line 4.4.6.1) into H2
        have s4_4_6_2 : s x ∈ A := Eq.subst (motive := (fun t : α => t ∈ A)) s4_4_6_1.symm hH2
        -- 4.4.6.3. calculation
        have r339_1 : s x ∈ A := by exact s4_4_6_2
        have s4_4_6_3 : s (s x) = x := by
          calc s (s x) = s a := congrArg (fun t : α => s t) s4_4_6_1
            _ = b := s2
            _ = x := hC5.symm
        -- 4.4.6.4. join 4.4.6.2, 4.4.6.3
        exact ⟨s4_4_6_2, s4_4_6_3⟩
      · skip
        -- 4.4.6.5. D1, from C4, C6, K3
        have s4_4_6_5 : s x = x := by simp (disch := omega) only [hD1 _ hK3, ↓ite_eq_right hC4, ↓ite_eq_right hC6]
        -- 4.4.6.6. substitute s(x) = x (line 4.4.6.5) into K3
        have s4_4_6_6 : s x ∈ A := Eq.subst (motive := (fun t : α => t ∈ A)) s4_4_6_5.symm hK3
        -- 4.4.6.7. calculation
        have r358_1 : s x ∈ A := by exact s4_4_6_6
        have s4_4_6_7 : s (s x) = x := by
          calc s (s x) = s x := congrArg (fun t : α => s t) s4_4_6_5
            _ = x := s4_4_6_5
        -- 4.4.6.8. join 4.4.6.6, 4.4.6.7
        exact ⟨s4_4_6_6, s4_4_6_7⟩
  -- 5. proof
  have s5 : ∀ x ∈ A, s x ∈ A := by
    intro x hK4
    -- 5.1. restate 4
    have s5_1 : s x ∈ A ∧ s (s x) = x := by exact (s4 x hK4)
    -- 5.2. restate 5.1
    exact s5_1.1
  -- 6. mun:function-into, from 5
  have s6 : Set.MapsTo s A A := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := s) (X := A) (Y := A) s5)
  -- 7. proof
  have s7 : ∀ x ∈ A, ∀ y ∈ A, s x = s y → x = y := by
    intro x hK5
    intro y hK6
    intro hA3
    -- 7.1. instantiate x := x in line 4, from K5
    have s7_1 : s x ∈ A ∧ s (s x) = x := by exact (s4 x hK5)
    -- 7.2. instantiate x := y in line 4, from K6
    have s7_2 : s y ∈ A ∧ s (s y) = y := by exact (s4 y hK6)
    -- 7.3. calculation
    have r393_1 : s x ∈ A := by exact s7_1.1
    have r393_2 : s y ∈ A := by exact s7_2.1
    calc x = s (s x) := s7_1.2.symm
      _ = s (s y) := congrArg (fun t : α => s t) hA3
      _ = y := s7_2.2
  -- 8. def:one-to-one, from 6, 7
  have s8 : Set.MapsTo s A A ∧ Set.InjOn s A := ((Parley.Items.Stdlib.Functions.def_one_to_one (X := A) (Y := A) (f := s) s6)).mpr ⟨s6, s7⟩
  -- 9. join 2, 8
  have s9a : Set.MapsTo s A A ∧ Set.InjOn s A := s8
  have s9b : s a = b := s2
  exact ⟨s9a, s9b⟩

end Parley.Proofs.Wiedijk.Derangements.SwapOneToOne
