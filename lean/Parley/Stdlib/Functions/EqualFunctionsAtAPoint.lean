module

public import Functions
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Functions

/-! Written from corpus/stdlib/functions.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Functions.EqualFunctionsAtAPoint

theorem equal_functions_at_a_point {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Y : Set α) (Z : Set β) (f : α → β) (hH4 : Set.MapsTo f X Z) (g : α → β) (hH5 : Set.MapsTo g Y Z) (hH6 : LeanBridges.Functions.SameFunction f g X Y) (c : α) (hH7 : c ∈ X) :
    c ∈ Y ∧ f c = g c := by
  -- 1. substitute
  have s1 : c ∈ X := by
    have c1 : X = X := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := X) (f := f) (Y := Z) hH4).symm
    have row1 : c ∈ X := by exact hH7
    exact row1
  -- 2. substitute f = g (H6) into line 1
  have s2 : c ∈ Y := by simpa only [(hH6).1] using s1
  -- 3. mun:function-domain f := g, from H5
  have s3 : Y = Y := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := Y) (f := g) (Y := Z) hH5)
  -- 4. substitute the domain of g = Y (line 3) into line 2
  have s4 : c ∈ Y := by exact s2
  -- 5. substitute H6
  have s5 : f c = g c := by simp only [(hH6).value (hH7)]
  -- 6. join 4, 5
  have s6a : c ∈ Y := s4
  have s6b : f c = g c := s5
  exact ⟨s6a, s6b⟩

end Parley.Stdlib.Functions.EqualFunctionsAtAPoint
