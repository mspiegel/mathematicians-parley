module

public import Functions
public import Groups
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Small.Defs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar

/-! Written from corpus/stdlib/groups.records by parley build lean. -/

public section

namespace Parley.Items.Stdlib.Groups

theorem axi_group_closed {G : Type*} [Group G] (a : G) (b : G) (h1 : a ∈ (Set.univ : Set G)) (h2 : b ∈ (Set.univ : Set G)) :
    a * b ∈ (Set.univ : Set G) :=
  Set.mem_univ _

theorem axi_group_associative {G : Type*} [Group G] (a : G) (b : G) (c : G) (h1 : a ∈ (Set.univ : Set G)) (h2 : b ∈ (Set.univ : Set G)) (h3 : c ∈ (Set.univ : Set G)) :
    a * b * c = a * (b * c) :=
  mul_assoc a b c

theorem axi_group_identity {G : Type*} [Group G] (a : G) (h1 : a ∈ (Set.univ : Set G)) :
    a * (1 : G) = a :=
  mul_one a

theorem axi_group_identity_closed {G : Type*} [Group G] :
    (1 : G) ∈ (Set.univ : Set G) :=
  Set.mem_univ _

theorem axi_group_inverse {G : Type*} [Group G] (a : G) (h1 : a ∈ (Set.univ : Set G)) :
    a * a⁻¹ = (1 : G) :=
  mul_inv_cancel a

theorem axi_group_inverse_closed {G : Type*} [Group G] (a : G) (h1 : a ∈ (Set.univ : Set G)) :
    a⁻¹ ∈ (Set.univ : Set G) :=
  Set.mem_univ _

theorem thm_group_cancel {G : Type*} [Group G] (a : G) (b : G) (g : G) (h1 : a ∈ (Set.univ : Set G)) (h2 : b ∈ (Set.univ : Set G)) (h3 : g ∈ (Set.univ : Set G)) (h4 : g * a = g * b) :
    a = b :=
  mul_left_cancel h4

theorem mun_power_closed {G : Type*} [Group G] (g : G) (h1 : g ∈ (Set.univ : Set G)) (n : ℤ) :
    g ^ n ∈ (Set.univ : Set G) :=
  Set.mem_univ _

theorem mun_power_zero {G : Type*} [Group G] (g : G) (h1 : g ∈ (Set.univ : Set G)) :
    g ^ (0 : ℤ) = (1 : G) :=
  zpow_zero g

theorem mun_power_one {G : Type*} [Group G] (g : G) (h1 : g ∈ (Set.univ : Set G)) :
    g ^ (1 : ℤ) = g :=
  zpow_one g

theorem mun_power_minus_one {G : Type*} [Group G] (g : G) (h1 : g ∈ (Set.univ : Set G)) :
    g ^ (-1 : ℤ) = g⁻¹ :=
  zpow_neg_one g

theorem thm_power_of_a_sum {G : Type*} [Group G] (g : G) (h1 : g ∈ (Set.univ : Set G)) (m : ℤ) (n : ℤ) :
    g ^ (m + n) = g ^ m * g ^ n :=
  zpow_add g m n

theorem thm_power_of_a_power {G : Type*} [Group G] (g : G) (h1 : g ∈ (Set.univ : Set G)) (m : ℤ) (n : ℤ) :
    g ^ (m * n) = (g ^ m) ^ n :=
  zpow_mul g m n

theorem mun_subgroup_within {G : Type*} [Group G] (H : Subgroup G) :
    (H : Set G) ⊆ (Set.univ : Set G) :=
  Set.subset_univ _

theorem mun_subgroup_identity {G : Type*} [Group G] (H : Subgroup G) :
    (1 : G) ∈ (H : Set G) :=
  H.one_mem

theorem mun_subgroup_closed {G : Type*} [Group G] (H : Subgroup G) (a : G) (h2 : a ∈ (H : Set G)) (b : G) (h3 : b ∈ (H : Set G)) :
    a * b ∈ (H : Set G) :=
  H.mul_mem h2 h3

theorem mun_subgroup_inverse {G : Type*} [Group G] (H : Subgroup G) (a : G) (h2 : a ∈ (H : Set G)) :
    a⁻¹ ∈ (H : Set G) :=
  H.inv_mem h2

theorem thm_subgroup_from_its_laws {G : Type*} [Group G] (H : Set G) (h1 : H ∈ 𝒫 (Set.univ : Set G)) (h2 : (1 : G) ∈ H) (h3 : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (h4 : ∀ a ∈ H, a⁻¹ ∈ H) :
    LeanBridges.Groups.IsSubgroup H :=
  LeanBridges.Groups.subgroup_from_its_laws H h1 h2 h3 h4

theorem def_coset {G : Type*} [Group G] (g : G) (u : G) (H : Subgroup G) (h2 : g ∈ (Set.univ : Set G)) :
    u ∈ (g * ·) '' (H : Set G) ↔ (∃ h ∈ (H : Set G), u = g * h) :=
  LeanBridges.Groups.coset g u H h2

theorem thm_free_group.{u} {β : Type*} [Nonempty β] [Small.{u} β] (X : Set β) :
    ∃ F : Type u, ∃ _ : Group F, ∃ j : β → F, Set.MapsTo j X (Set.univ : Set F) ∧ ((∀ H ∈ 𝒫 (Set.univ : Set F), LeanBridges.Groups.IsSubgroup H ∧ (∀ x ∈ X, j x ∈ H) → H = (Set.univ : Set F)) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ f : β → K, Set.MapsTo f X (Set.univ : Set K) → (∃ h : F → K, Set.MapsTo h (Set.univ : Set F) (Set.univ : Set K) ∧ ((∀ x ∈ X, h (j x) = f x) ∧ (∀ y ∈ (Set.univ : Set F), ∀ z ∈ (Set.univ : Set F), h (y * z) = h y * h z))))) :=
  LeanBridges.Groups.free_group X

theorem thm_quotient_group.{u} {G : Type u} [Group G] (R : Set G) (h1 : R ∈ 𝒫 (Set.univ : Set G)) :
    ∃ Q : Type u, ∃ _ : Group Q, ∃ q : G → Q, Set.MapsTo q (Set.univ : Set G) (Set.univ : Set Q) ∧ ((((∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), q (g * h) = q g * q h) ∧ (∀ y ∈ (Set.univ : Set Q), ∃ g ∈ (Set.univ : Set G), y = q g)) ∧ (∀ r ∈ R, q r = (1 : Q))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ f : G → K, Set.MapsTo f (Set.univ : Set G) (Set.univ : Set K) → (∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), f (g * h) = f g * f h) ∧ (∀ r ∈ R, f r = (1 : K)) → (∃ k : Q → K, Set.MapsTo k (Set.univ : Set Q) (Set.univ : Set K) ∧ ((∀ g ∈ (Set.univ : Set G), k (q g) = f g) ∧ (∀ y ∈ (Set.univ : Set Q), ∀ z ∈ (Set.univ : Set Q), k (y * z) = k y * k z))))) :=
  LeanBridges.Groups.quotient_group R h1

theorem thm_permutation_group.{u} {β : Type*} [Nonempty β] [Small.{u} β] (X : Set β) :
    ∃ S : Type u, ∃ _ : Group S, ∃ j : S → β → β, Set.MapsTo j (Set.univ : Set S) (LeanBridges.Functions.permutations X) ∧ (((∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S), j (g * h) = LeanBridges.Functions.heldTo ((j g) ∘ (j h)) X) ∧ (∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S), (∀ x ∈ X, (j g) x = (j h) x) → g = h)) ∧ (∀ σ ∈ LeanBridges.Functions.permutations X, ∃ g ∈ (Set.univ : Set S), j g = σ)) :=
  LeanBridges.Groups.permutation_group X

theorem def_permutation {α : Type*} [Nonempty α] (X : Set α) (f : α → α) :
    LeanBridges.Functions.heldTo f X ∈ LeanBridges.Functions.permutations X ↔ Set.MapsTo f X X ∧ Set.InjOn f X ∧ Set.SurjOn f X X :=
  LeanBridges.Groups.permutation X f

end Parley.Items.Stdlib.Groups
