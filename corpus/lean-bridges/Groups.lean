module

public import Lean.Parser.Command
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Logic.Small.Basic
public import Functions

/-!
# Groups

What the library says of groups, each item said in
Lean as the build writes it.
-/

public section

namespace LeanBridges.Groups

/-- `def:stdlib/groups/coset`. -/
theorem coset {G : Type*} [Group G] (g : G) (u : G) (H : Subgroup G) (h2 : g ∈ (Set.univ : Set G)) :
    u ∈ (g * ·) '' (H : Set G) ↔ (∃ h ∈ (H : Set G), u = g * h) :=
  ⟨fun ⟨h, hh, e⟩ => ⟨h, hh, e.symm⟩, fun ⟨h, hh, e⟩ => ⟨h, hh, e.symm⟩⟩

/-- H, a set of G's elements, is a subgroup of G. A letter the page
introduces as a subgroup is a `Subgroup G`; this says it of any other set. -/
@[expose] def IsSubgroup {G : Type*} [Group G] (H : Set G) : Prop :=
  ∃ K : Subgroup G, (K : Set G) = H

/-- The set H as the `Subgroup G` it is, for an item that takes one. -/
@[expose] def IsSubgroup.subgroup {G : Type*} [Group G] {H : Set G} (h : IsSubgroup H) :
    Subgroup G where
  carrier := H
  mul_mem' := by obtain ⟨K, rfl⟩ := h; exact K.mul_mem
  one_mem' := by obtain ⟨K, rfl⟩ := h; exact K.one_mem
  inv_mem' := by obtain ⟨K, rfl⟩ := h; exact K.inv_mem

/-- `thm:stdlib/groups/subgroup-from-its-laws`. -/
theorem subgroup_from_its_laws {G : Type*} [Group G] (H : Set G) (_h2 : H ⊆ (Set.univ : Set G))
    (h3 : (1 : G) ∈ H) (h4 : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (h5 : ∀ a ∈ H, a⁻¹ ∈ H) :
    IsSubgroup H :=
  ⟨{ carrier := H, one_mem' := h3, mul_mem' := fun ha hb => h4 _ ha _ hb,
     inv_mem' := fun ha => h5 _ ha }, rfl⟩

/-- `thm:stdlib/groups/free-group`: Mathlib's `FreeGroup` on the members of X.
X is of any type as large as the groups' at most, as a set of numbers is, and
`Shrink` carries its members to a type of the groups' universe. A subgroup that holds each j(x) is all of it by induction on words. -/
theorem free_group.{u} {α : Type*} [Nonempty α] [Small.{u} α] (X : Set α) :
    ∃ F : Type u, ∃ _ : Group F, ∃ j : α → F, Set.MapsTo j X (Set.univ : Set F) ∧ ((∀ H ∈ 𝒫
      (Set.univ : Set F), IsSubgroup H ∧ (∀ x ∈ X, j x ∈ H) → H = (Set.univ : Set F)) ∧ (∀ K :
      Type u, ∀ _ : Group K, ∀ f : α → K, Set.MapsTo f X (Set.univ : Set K) → (∃ h : F → K,
      Set.MapsTo h (Set.univ : Set F) (Set.univ : Set K) ∧ ((∀ x ∈ X, h (j x) = f x) ∧ (∀ y ∈
      (Set.univ : Set F), ∀ z ∈ (Set.univ : Set F), h (y * z) = h y * h z))))) := by
  classical
  refine ⟨FreeGroup (Shrink.{u} ↥X), inferInstance,
    fun x => if h : x ∈ X then FreeGroup.of (equivShrink ↥X ⟨x, h⟩) else 1,
    fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · rintro _ - ⟨⟨K, rfl⟩, hK⟩
    refine Set.eq_univ_of_forall fun w => ?_
    have hof : ∀ s : Shrink.{u} ↥X, FreeGroup.of s ∈ K := fun s => by
      simpa using hK ((equivShrink ↥X).symm s) ((equivShrink ↥X).symm s).2
    induction w using FreeGroup.induction_on with
    | one => exact K.one_mem
    | of x => exact hof x
    | inv_of x h => exact K.inv_mem h
    | mul a b ha hb => exact K.mul_mem ha hb
  · intro K _ f _
    refine ⟨FreeGroup.lift fun s => f ((equivShrink ↥X).symm s), fun _ _ => Set.mem_univ _, fun x hx => ?_,
      fun y _ z _ => map_mul _ y z⟩
    simp [hx]

/-- `thm:stdlib/groups/quotient-group`: G over the smallest normal subgroup
that holds R, Mathlib's `Subgroup.normalClosure`. -/
theorem quotient_group.{u} {G : Type u} [Group G] (R : Set G) (_h1 : R ⊆ (Set.univ : Set G)) :
    ∃ Q : Type u, ∃ _ : Group Q, ∃ q : G → Q, Set.MapsTo q (Set.univ : Set G) (Set.univ : Set Q)
      ∧ ((((∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), q (g * h) = q g * q h) ∧ (∀ y ∈
      (Set.univ : Set Q), ∃ g ∈ (Set.univ : Set G), y = q g)) ∧ (∀ r ∈ R, q r = (1 : Q))) ∧ (∀ K
      : Type u, ∀ _ : Group K, ∀ f : G → K, Set.MapsTo f (Set.univ : Set G) (Set.univ : Set K) →
      (∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), f (g * h) = f g * f h) ∧ (∀ r ∈ R, f
      r = (1 : K)) → (∃ k : Q → K, Set.MapsTo k (Set.univ : Set Q) (Set.univ : Set K) ∧ ((∀ g ∈
      (Set.univ : Set G), k (q g) = f g) ∧ (∀ y ∈ (Set.univ : Set Q), ∀ z ∈ (Set.univ : Set Q),
      k (y * z) = k y * k z))))) := by
  refine ⟨G ⧸ Subgroup.normalClosure R, inferInstance, QuotientGroup.mk, fun _ _ => Set.mem_univ _,
    ⟨⟨fun _ _ _ _ => rfl, fun y _ => ?_⟩, fun r hr => ?_⟩, ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨g, Set.mem_univ _, rfl⟩
  · exact (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)
  · intro K _ f _ ⟨hmul, hone⟩
    let φ : G →* K := MonoidHom.mk' f fun a b => hmul a (Set.mem_univ _) b (Set.mem_univ _)
    have hker : Subgroup.normalClosure R ≤ φ.ker :=
      Subgroup.normalClosure_le_normal fun r hr => hone r hr
    exact ⟨QuotientGroup.lift _ φ hker, fun _ _ => Set.mem_univ _, fun _ _ => rfl,
      fun y _ z _ => map_mul _ y z⟩

/-- `thm:stdlib/groups/permutation-group`: Mathlib's `Equiv.Perm` of the
members of X, moved to the groups' universe as `free_group` moves them, each
as the page's permutation of X (`Functions.ofSub`). -/
theorem permutation_group.{u} {α : Type*} [Nonempty α] [Small.{u} α] (X : Set α) :
    ∃ S : Type u, ∃ _ : Group S, ∃ j : S → α → α,
      Set.MapsTo j (Set.univ : Set S) (LeanBridges.Functions.permutations X) ∧
        ((∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S),
          j (g * h) = LeanBridges.Functions.heldTo (j g ∘ j h) X) ∧
        (∀ σ ∈ LeanBridges.Functions.permutations X, ∃ g ∈ (Set.univ : Set S), j g = σ)) := by
  rw [LeanBridges.Functions.permutations_eq_range]
  let φ : Equiv.Perm (Shrink.{u} ↥X) ≃* Equiv.Perm ↥X := (equivShrink ↥X).symm.permCongrHom
  refine ⟨Equiv.Perm (Shrink.{u} ↥X), inferInstance,
    fun e => LeanBridges.Functions.ofSub (φ e), fun e _ => ⟨φ e, rfl⟩,
    fun g _ h _ => funext fun x => ?_, ?_⟩
  · by_cases hx : x ∈ X
    · simp only [LeanBridges.Functions.heldTo_apply _ hx, Function.comp_apply,
        LeanBridges.Functions.ofSub_apply _ hx, map_mul, Equiv.Perm.mul_apply]
      exact (LeanBridges.Functions.ofSub_apply _ (φ h ⟨x, hx⟩).2).symm
    · have hof : ∀ e : Equiv.Perm ↥X, LeanBridges.Functions.ofSub e ∈
          LeanBridges.Functions.permutations X := fun e => by
        rw [LeanBridges.Functions.permutations_eq_range]
        exact ⟨e, rfl⟩
      have hinto : ∀ e : Equiv.Perm ↥X, Set.MapsTo (LeanBridges.Functions.ofSub e) X X := by
        intro e y hy
        rw [LeanBridges.Functions.ofSub_apply _ hy]
        exact (e ⟨y, hy⟩).2
      exact ((hof (φ (g * h))).2 x hx).trans
        ((LeanBridges.Functions.heldTo_mem.mpr ((hinto (φ g)).comp (hinto (φ h)))).2 x hx).symm
  · rintro _ ⟨e, rfl⟩
    exact ⟨φ.symm e, Set.mem_univ _, by simp only [MulEquiv.apply_symm_apply]⟩

/-- `def:stdlib/groups/permutation`. f is held to X (`Functions.heldTo`), as a
function is where it is one of a set of functions. -/
theorem permutation {α : Type*} [Nonempty α] (X : Set α) (f : α → α) :
    LeanBridges.Functions.heldTo f X ∈ LeanBridges.Functions.permutations X ↔ Set.BijOn f X X := by
  constructor
  · rintro ⟨⟨e, he⟩, -⟩
    have hv : ∀ x : ↥X, f x = e x := fun x => by
      rw [← he x, LeanBridges.Functions.heldTo_apply f x.2]
    refine ⟨fun x hx => hv ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).2, fun x hx y hy h => ?_, fun y hy => ?_⟩
    · have : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Subtype.ext ((hv ⟨x, hx⟩).symm.trans (h.trans (hv ⟨y, hy⟩)))
      exact congrArg Subtype.val (e.injective this)
    · exact ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).2, by rw [hv, Equiv.apply_symm_apply]⟩
  · intro h
    exact ⟨⟨h.equiv f, fun x => LeanBridges.Functions.heldTo_apply f x.2⟩,
      (LeanBridges.Functions.heldTo_mem.mpr h.mapsTo).2⟩

/-- One of the permutations of X takes X into X. -/
theorem permutation_maps {α : Type*} [Nonempty α] {X : Set α} {f : α → α}
    (h : f ∈ LeanBridges.Functions.permutations X) : Set.MapsTo f X X := by
  obtain ⟨⟨e, he⟩, -⟩ := h
  exact fun x hx => he ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).2

/-- One of the permutations of X is itself held to X, and so is one held. -/
theorem permutation_held {α : Type*} [Nonempty α] {X : Set α} {f : α → α}
    (h : f ∈ LeanBridges.Functions.permutations X) :
    LeanBridges.Functions.heldTo f X ∈ LeanBridges.Functions.permutations X := by
  have e : LeanBridges.Functions.heldTo f X = f := funext fun x => by
    by_cases hx : x ∈ X
    · exact LeanBridges.Functions.heldTo_apply f hx
    · exact ((LeanBridges.Functions.heldTo_mem (Y := X)).mpr
        ((permutation_maps h)) |>.2 x hx).trans (h.2 x hx).symm
  exact e.symm ▸ h

end LeanBridges.Groups
