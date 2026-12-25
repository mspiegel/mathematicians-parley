module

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
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/setmm/constant-map-is-not-one-to-one.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.ConstantMapIsNotOneToOne.ConstantMapIsNotOneToOne

theorem constant_map_is_not_one_to_one {α β : Type*} [Nonempty α] [Nonempty β] (A : Set α) (C : Set β) (B : β) (F : α → β) (hH4 : Set.MapsTo F A ({B} : Set β)) (X : α) (hH5 : X ∈ A) (Y : α) (hH6 : Y ∈ A) (hH7 : ¬ X = Y) :
    ¬ (Set.MapsTo F A C ∧ Set.InjOn F A) := by
  -- 1. mun:function-value f := F, x := X, from H5
  have s1 : F X ∈ ({B} : Set β) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := A) (E := ({B} : Set β)) (f := F) (x := X) hH5 hH4)
  -- 2. mun:function-value f := F, x := Y, from H6
  have s2 : F Y ∈ ({B} : Set β) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := A) (E := ({B} : Set β)) (f := F) (x := Y) hH6 hH4)
  -- 3. calculation
  have s3 : F X = F Y := by
    calc F X = B := by exact ((Parley.Items.Stdlib.Sets.def_singleton (a := B) (x := F X))).mp s1
      _ = F Y := by exact (((Parley.Items.Stdlib.Sets.def_singleton (a := B) (x := F Y))).mp s2).symm
  -- 4. contradiction
  intro hS
  -- 4.1. def:one-to-one f := F, X := A, Y := C, from S
  have s4_1a : Set.MapsTo F A C := by exact (((Parley.Items.Stdlib.Functions.def_one_to_one (X := A) (Y := C) (f := F) hS.1)).mp hS).1
  have s4_1b : ∀ s ∈ A, ∀ t ∈ A, F s = F t → s = t := by exact (((Parley.Items.Stdlib.Functions.def_one_to_one (X := A) (Y := C) (f := F) hS.1)).mp hS).2
  -- 4.2. instantiate s := X, t := Y in line 4.1, from H5, H6, 3
  have s4_2 : X = Y := by exact (s4_1b X hH5 Y hH6 s3)
  -- 4.3. restate H7
  have s4_3 : ¬ X = Y := by exact hH7
  exact s4_3 s4_2

end Parley.Proofs.Setmm.ConstantMapIsNotOneToOne.ConstantMapIsNotOneToOne
