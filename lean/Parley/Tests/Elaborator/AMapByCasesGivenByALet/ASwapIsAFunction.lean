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

/-! Written from tests/elaborator/a-map-by-cases-given-by-a-let.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapByCasesGivenByALet.ASwapIsAFunction

lemma a_swap_is_a_function {α : Type*} [Nonempty α] (A : Set α) (a : α) (hH2 : a ∈ A) (b : α) (hH3 : b ∈ A) (s : α → α) (hD1 : ∀ x : α, x ∈ A → s x = @ite _ (x = a) (Classical.propDecidable (x = a)) b x) :
    Set.MapsTo s A A ∧ s a = b := by
  -- 1. proof
  have s1 : ∀ x ∈ A, x = a → s x = b := by
    intro x hK1
    intro hA1
    -- 1.1. D1, from A1, K1
    simp (disch := omega) only [hD1 _ hK1, ↓ite_eq_left hA1]
  -- 2. instantiate x := a in line 1, from H2
  have s2 : s a = b := by exact (s1 a hH2 rfl)
  -- 3. proof
  have s3 : ∀ x ∈ A, s x ∈ A := by
    intro x hK2
    -- 3.1. axi:excluded-middle P := x = a
    have s3_1 : x = a ∨ ¬ x = a := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := x = a))
    -- 3.2. cases, from 3.1
    rcases s3_1 with hC1 | hC2
    · skip
      -- 3.2.1. D1, from C1, K2
      have s3_2_1 : s x = b := by simp (disch := omega) only [hD1 _ hK2, ↓ite_eq_left hC1]
      -- 3.2.2. substitute s(x) = b (line 3.2.1) into H3
      exact Eq.subst (motive := (fun t : α => t ∈ A)) s3_2_1.symm hH3
    · skip
      -- 3.2.3. D1, from C2, K2
      have s3_2_3 : s x = x := by simp (disch := omega) only [hD1 _ hK2, ↓ite_eq_right hC2]
      -- 3.2.4. substitute s(x) = x (line 3.2.3) into K2
      exact Eq.subst (motive := (fun t : α => t ∈ A)) s3_2_3.symm hK2
  -- 4. mun:function-into, from 3
  have s4 : Set.MapsTo s A A := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := s) (X := A) (Y := A) s3)
  -- 5. join 2, 4
  have s5a : Set.MapsTo s A A := s4
  have s5b : s a = b := s2
  exact ⟨s5a, s5b⟩

end Parley.Tests.Elaborator.AMapByCasesGivenByALet.ASwapIsAFunction
