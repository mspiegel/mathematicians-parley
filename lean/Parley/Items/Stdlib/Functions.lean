module

public import Functions
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Image
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar

/-! Written from corpus/stdlib/functions.records by parley build lean. -/

public section

namespace Parley.Items.Stdlib.Functions

theorem def_set_image {α β : Type*} [Nonempty α] [Nonempty β] (E : α → β) (Y : Set α) (u : β) (Z : Set β) (hE : Set.MapsTo E Y Z) :
    u ∈ (fun s : α => E s) '' Y ↔ (∃ s ∈ Y, u = E s) :=
  LeanBridges.Functions.set_image E Y u Z hE

theorem mun_added_elements_are_new {α : Type*} [Nonempty α] (Y : Set (Set α)) (Z : Set (Set α)) (a : α) (h1 : ∀ s ∈ Y, ¬ s ∪ ({a} : Set α) ∈ Z) :
    ∀ u ∈ (fun s : Set α => s ∪ ({a} : Set α)) '' Y, ¬ u ∈ Z :=
  by simp_all

theorem mun_function_value {α β : Type*} [Nonempty α] [Nonempty β] (D : Set α) (E : Set β) (f : α → β) (x : α) (h1 : x ∈ D) (hf : Set.MapsTo f D E) :
    f x ∈ E :=
  hf h1

theorem mun_image_of_injection {α : Type*} [Nonempty α] (Y : Set (Set α)) (a : α) (h1 : ∀ S ∈ Y, ∀ T ∈ Y, S ∪ ({a} : Set α) = T ∪ ({a} : Set α) → S = T) :
    ∃ g : Set α → Set α, Set.BijOn g Y ((fun S : Set α => S ∪ ({a} : Set α)) '' Y) :=
  ⟨fun S => S ∪ ({a} : Set α), Set.mapsTo_image _ _, fun S hS T hT h => h1 S hS T hT h, Set.surjOn_image _ _⟩

theorem mun_added_element_in_image {α : Type*} [Nonempty α] (Y : Set (Set α)) (s : Set α) (a : α) (h1 : s ∈ Y) :
    s ∪ ({a} : Set α) ∈ (fun t : Set α => t ∪ ({a} : Set α)) '' Y :=
  by aesop

theorem mun_added_elements_stay_inside {α : Type*} [Nonempty α] (Y : Set (Set α)) (Z : Set (Set α)) (a : α) (h1 : ∀ s ∈ Y, s ∪ ({a} : Set α) ∈ Z) :
    (fun s : Set α => s ∪ ({a} : Set α)) '' Y ⊆ Z :=
  by aesop

theorem def_image {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Y : Set α) (f : α → β) (u : β) (W : Set β) (h1 : Y ⊆ X) (hf : Set.MapsTo f X W) :
    u ∈ f '' (X ∩ Y) ↔ (∃ s ∈ Y, u = f s) :=
  LeanBridges.Functions.image X Y f u W h1 hf

theorem mun_image_within {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (W : Set β) (Y : Set α) (f : α → β) (hf : Set.MapsTo f X W) :
    f '' (X ∩ Y) ⊆ W :=
  (hf.mono_left Set.inter_subset_left).image_subset

theorem mun_image_monotone {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Y : Set α) (Z : Set α) (f : α → β) (W : Set β) (h1 : Y ⊆ Z) (hf : Set.MapsTo f X W) :
    f '' (X ∩ Y) ⊆ f '' (X ∩ Z) :=
  Set.image_mono (Set.inter_subset_inter_right X h1)

theorem mun_function_domain {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (f : α → β) (Y : Set β) (hf : Set.MapsTo f X Y) :
    X = X :=
  rfl

theorem mun_function_by_rule_domain {α : Type*} [Nonempty α] (A : Set α) (E : α → α) :
    A = A :=
  rfl

theorem mun_function_by_rule_on {α : Type*} [Nonempty α] (A : Set α) (E : α → α) :
    True :=
  trivial

theorem mun_function_sum_value {α : Type*} [Nonempty α] (f : α → ℝ) (g : α → ℝ) (X : Set α) (Y : Set α) (x : α) (h1 : x ∈ X) (h2 : x ∈ Y) :
    (f + g) x = f x + g x :=
  rfl

theorem mun_function_sum_domain {α : Type*} [Nonempty α] (X : Set α) (f : α → ℝ) (Y : Set α) (g : α → ℝ) :
    X ∩ Y = X ∩ Y :=
  rfl

theorem mun_function_difference_value {α : Type*} [Nonempty α] (f : α → ℝ) (g : α → ℝ) (X : Set α) (Y : Set α) (x : α) (h1 : x ∈ X) (h2 : x ∈ Y) :
    (f - g) x = f x - g x :=
  rfl

theorem mun_function_difference_domain {α : Type*} [Nonempty α] (X : Set α) (f : α → ℝ) (Y : Set α) (g : α → ℝ) :
    X ∩ Y = X ∩ Y :=
  rfl

theorem mun_function_product_value {α : Type*} [Nonempty α] (f : α → ℝ) (g : α → ℝ) (X : Set α) (Y : Set α) (x : α) (h1 : x ∈ X) (h2 : x ∈ Y) :
    (f * g) x = f x * g x :=
  rfl

theorem mun_function_product_domain {α : Type*} [Nonempty α] (X : Set α) (f : α → ℝ) (Y : Set α) (g : α → ℝ) :
    X ∩ Y = X ∩ Y :=
  rfl

theorem mun_number_times_function_value {α : Type*} [Nonempty α] (f : α → ℝ) (X : Set α) (x : α) (c : ℝ) (h2 : x ∈ X) :
    ((fun _ : α => (c : ℝ)) * f) x = c * f x :=
  rfl

theorem mun_number_times_function_domain {α : Type*} [Nonempty α] (X : Set α) (f : α → ℝ) (c : ℝ) :
    X = X :=
  rfl

theorem mun_function_plus_number_value {α : Type*} [Nonempty α] (f : α → ℝ) (X : Set α) (x : α) (c : ℝ) (h2 : x ∈ X) :
    (f + (fun _ : α => (c : ℝ))) x = f x + c :=
  rfl

theorem mun_function_plus_number_domain {α : Type*} [Nonempty α] (X : Set α) (f : α → ℝ) (c : ℝ) :
    X = X :=
  rfl

theorem mun_number_plus_function_value {α : Type*} [Nonempty α] (f : α → ℝ) (X : Set α) (x : α) (c : ℝ) (h2 : x ∈ X) :
    ((fun _ : α => (c : ℝ)) + f) x = c + f x :=
  rfl

theorem mun_number_plus_function_domain {α : Type*} [Nonempty α] (X : Set α) (f : α → ℝ) (c : ℝ) :
    X = X :=
  rfl

theorem mun_function_minus_number_value {α : Type*} [Nonempty α] (f : α → ℝ) (X : Set α) (x : α) (c : ℝ) (h2 : x ∈ X) :
    (f - (fun _ : α => (c : ℝ))) x = f x - c :=
  rfl

theorem mun_function_minus_number_domain {α : Type*} [Nonempty α] (X : Set α) (f : α → ℝ) (c : ℝ) :
    X = X :=
  rfl

theorem mun_number_minus_function_value {α : Type*} [Nonempty α] (f : α → ℝ) (X : Set α) (x : α) (c : ℝ) (h2 : x ∈ X) :
    ((fun _ : α => (c : ℝ)) - f) x = c - f x :=
  rfl

theorem mun_number_minus_function_domain {α : Type*} [Nonempty α] (X : Set α) (f : α → ℝ) (c : ℝ) :
    X = X :=
  rfl

theorem mun_function_sum_on {α : Type*} [Nonempty α] (f : α → ℝ) (g : α → ℝ) (X : Set α) (Y : Set α) :
    True :=
  trivial

theorem mun_function_difference_on {α : Type*} [Nonempty α] (f : α → ℝ) (g : α → ℝ) (X : Set α) (Y : Set α) :
    True :=
  trivial

theorem mun_function_product_on {α : Type*} [Nonempty α] (f : α → ℝ) (g : α → ℝ) (X : Set α) (Y : Set α) :
    True :=
  trivial

theorem mun_number_times_function_on {α : Type*} [Nonempty α] (f : α → ℝ) (X : Set α) (c : ℝ) :
    True :=
  trivial

theorem mun_function_plus_number_on {α : Type*} [Nonempty α] (f : α → ℝ) (X : Set α) (c : ℝ) :
    True :=
  trivial

theorem mun_number_plus_function_on {α : Type*} [Nonempty α] (f : α → ℝ) (X : Set α) (c : ℝ) :
    True :=
  trivial

theorem mun_function_minus_number_on {α : Type*} [Nonempty α] (f : α → ℝ) (X : Set α) (c : ℝ) :
    True :=
  trivial

theorem mun_number_minus_function_on {α : Type*} [Nonempty α] (f : α → ℝ) (X : Set α) (c : ℝ) :
    True :=
  trivial

theorem mun_function_into {α β : Type*} [Nonempty α] [Nonempty β] (E : α → β) (X : Set α) (Y : Set β) (h2 : ∀ x ∈ X, E x ∈ Y) :
    Set.MapsTo E X Y :=
  fun x hx => h2 x hx

theorem mun_function_on_domain {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (f : α → β) (Y : Set β) (hf : Set.MapsTo f X Y) :
    True :=
  by (simp_all; done)

theorem mun_value_in_image {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Y : Set α) (f : α → β) (s : α) (W : Set β) (h1 : Y ⊆ X) (h2 : s ∈ Y) (hf : Set.MapsTo f X W) :
    f s ∈ f '' (X ∩ Y) :=
  Set.mem_image_of_mem f ⟨h1 h2, h2⟩

theorem def_one_to_one {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Y : Set β) (f : α → β) (hf : Set.MapsTo f X Y) :
    Set.MapsTo f X Y ∧ Set.InjOn f X ↔ Set.MapsTo f X Y ∧ (∀ s ∈ X, ∀ t ∈ X, f s = f t → s = t) :=
  Iff.rfl

theorem def_onto {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Y : Set β) (f : α → β) (hf : Set.MapsTo f X Y) :
    Set.MapsTo f X Y ∧ Set.SurjOn f X Y ↔ Set.MapsTo f X Y ∧ (∀ y ∈ Y, ∃ x ∈ X, y = f x) :=
  LeanBridges.Functions.onto X Y f hf

theorem def_one_to_one_onto {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Y : Set β) (f : α → β) (hf : Set.MapsTo f X Y) :
    Set.MapsTo f X Y ∧ Set.InjOn f X ∧ Set.SurjOn f X Y ↔ (Set.MapsTo f X Y ∧ Set.InjOn f X) ∧ Set.MapsTo f X Y ∧ Set.SurjOn f X Y :=
  LeanBridges.Functions.one_to_one_onto X Y f hf

theorem mun_inverse_value {α β : Type*} [Nonempty α] [Nonempty β] (X : Set β) (Y : Set α) (g : α → β) (y : α) (h1 : Set.MapsTo g Y X ∧ Set.InjOn g Y) (h2 : y ∈ Y) :
    LeanBridges.Functions.inverse g Y (g y) = y :=
  LeanBridges.Functions.inverse_of_value g Y y h1.2 h2

theorem def_preimage {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Z : Set β) (f : α → β) (u : α) (W : Set β) (hf : Set.MapsTo f X W) :
    u ∈ X ∩ f ⁻¹' Z ↔ u ∈ X ∧ f u ∈ Z :=
  Iff.rfl

theorem mun_preimage_within {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Z : Set β) (f : α → β) (W : Set β) (hf : Set.MapsTo f X W) :
    X ∩ f ⁻¹' Z ⊆ X :=
  Set.inter_subset_left

theorem mun_inverse_function {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Y : Set β) (f : α → β) (h1 : Set.MapsTo f X Y ∧ Set.InjOn f X) (h2 : f '' (X ∩ X) = Y) :
    Set.MapsTo (LeanBridges.Functions.inverse f X) Y X :=
  LeanBridges.Functions.inverse_function X Y f h1 h2

theorem mun_composition_function {α β γ : Type*} [Nonempty α] [Nonempty β] [Nonempty γ] (Y : Set β) (W : Set γ) (X : Set α) (f : α → β) (g : β → γ) (hf : Set.MapsTo f X Y) (hg : Set.MapsTo g Y W) :
    Set.MapsTo (g ∘ f) X W :=
  hg.comp hf

theorem mun_composition_value {α β γ : Type*} [Nonempty α] [Nonempty β] [Nonempty γ] (Y : Set β) (X : Set α) (f : α → β) (g : β → γ) (x : α) (W : Set γ) (h1 : x ∈ X) (hf : Set.MapsTo f X Y) (hg : Set.MapsTo g Y W) :
    (g ∘ f) x = g (f x) :=
  rfl

theorem mun_composition_one_to_one {α β γ : Type*} [Nonempty α] [Nonempty β] [Nonempty γ] (W : Set γ) (X : Set α) (Y : Set β) (f : α → β) (g : β → γ) (h1 : Set.MapsTo f X Y ∧ Set.InjOn f X) (h2 : Set.MapsTo g Y W ∧ Set.InjOn g Y) :
    Set.MapsTo (g ∘ f) X W ∧ Set.InjOn (g ∘ f) X :=
  ⟨h2.1.comp h1.1, h2.2.comp h1.2 h1.1⟩

theorem def_bijection {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Y : Set β) (f : α → β) (h1 : Set.MapsTo f X Y ∧ Set.InjOn f X ∧ Set.SurjOn f X Y) :
    ∃ g : α → β, Set.BijOn g X Y :=
  ⟨f, h1.1, h1.2.1, h1.2.2⟩

theorem mun_bijection_onto {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Y : Set β) (h1 : ∃ g : α → β, Set.BijOn g X Y) :
    ∃ f : α → β, Set.MapsTo f X Y ∧ (Set.MapsTo f X Y ∧ Set.SurjOn f X Y) :=
  by obtain ⟨f, hf⟩ := h1; exact ⟨f, hf.mapsTo, hf.mapsTo, hf.surjOn⟩

theorem mun_equal_functions_at_a_point_1 {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Y : Set α) (f : α → β) (g : α → β) (c : α) (Z : Set β) (h1 : LeanBridges.Functions.SameFunction f g X Y) (h2 : c ∈ X) (hf : Set.MapsTo f X Z) (hg : Set.MapsTo g Y Z) :
    c ∈ Y :=
  h1.1 ▸ h2

theorem mun_equal_functions_at_a_point_2 {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Y : Set α) (f : α → β) (g : α → β) (c : α) (Z : Set β) (h1 : LeanBridges.Functions.SameFunction f g X Y) (h2 : c ∈ X) (hf : Set.MapsTo f X Z) (hg : Set.MapsTo g Y Z) :
    f c = g c :=
  h1.2 h2

end Parley.Items.Stdlib.Functions
