module

public import Lean.Parser.Command
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Logic.Small.Basic
public import Mathlib.Tactic.Ring
public import Functions

/-!
# Groups

What the library says of groups, each item said in
Lean as the build writes it.
-/

public section

namespace LeanBridges.Groups

section Words

variable {G : Type*} [Group G]

/-! A product to a numeral, as many factors. A power of a letter stays. -/

theorem product_numeral (a b : G) (n : ℕ) [n.AtLeastTwo] :
    (a * b) ^ (ofNat(n) : ℤ) = (a * b) ^ (OfNat.ofNat n : ℕ) := zpow_ofNat _ _
theorem product_neg (a b : G) (n : ℤ) : (a * b) ^ (-n) = ((a * b) ^ n)⁻¹ := zpow_neg _ _
theorem product_succ (a b : G) (n : ℕ) : (a * b) ^ (n + 1) = (a * b) ^ n * (a * b) := pow_succ _ _

/-! Neighbouring powers of one element are one power, at the end of a product
and before the rest of it. -/

theorem merge_one (a : G) : a * a = a ^ (2 : ℤ) := (zpow_two a).symm
theorem merge_left (a : G) (n : ℤ) : a * a ^ n = a ^ (1 + n) := (zpow_one_add a n).symm
theorem merge_right (a : G) (n : ℤ) : a ^ n * a = a ^ (n + 1) := (zpow_add_one a n).symm
theorem merge (a : G) (m n : ℤ) : a ^ m * a ^ n = a ^ (m + n) := (zpow_add a m n).symm
theorem merge_one_before (a t : G) : a * (a * t) = a ^ (2 : ℤ) * t := by rw [← mul_assoc, merge_one]
theorem merge_left_before (a t : G) (n : ℤ) : a * (a ^ n * t) = a ^ (1 + n) * t := by
  rw [← mul_assoc, merge_left]
theorem merge_right_before (a t : G) (n : ℤ) : a ^ n * (a * t) = a ^ (n + 1) * t := by
  rw [← mul_assoc, merge_right]
theorem merge_before (a t : G) (m n : ℤ) : a ^ m * (a ^ n * t) = a ^ (m + n) * t := by
  rw [← mul_assoc, merge]

/-! One element moved past another, for `ring algebra`. -/

/-- What a leaves of b's power, where g·h = k·g says what it leaves of b: that
power of k. -/
theorem past_power {a b k : G} (h : a * b = k * a) (n : ℤ) : a * b ^ n = k ^ n * a :=
  SemiconjBy.zpow_right (a := a) (x := b) (y := k) h n

/-- a·b = b·a, as `ring_words` uses it: a power of a moved past a power of b,
at the end of a product and before the rest of it. -/
theorem commuting (a b : G) (h : a * b = b * a) :
    (a * b = b * a) ∧ (∀ t, a * (b * t) = b * (a * t)) ∧
    (∀ n : ℤ, a * b ^ n = b ^ n * a) ∧ (∀ (n : ℤ) t, a * (b ^ n * t) = b ^ n * (a * t)) ∧
    (∀ m : ℤ, a ^ m * b = b * a ^ m) ∧ (∀ (m : ℤ) t, a ^ m * (b * t) = b * (a ^ m * t)) ∧
    (∀ m n : ℤ, a ^ m * b ^ n = b ^ n * a ^ m) ∧
    (∀ (m n : ℤ) t, a ^ m * (b ^ n * t) = b ^ n * (a ^ m * t)) := by
  have c : ∀ m n : ℤ, a ^ m * b ^ n = b ^ n * a ^ m := fun m n => Commute.zpow_zpow h m n
  have c1 := fun n => c 1 n
  have c2 := fun m => c m 1
  simp only [zpow_one] at c1 c2
  refine ⟨h, fun t => ?_, c1, fun n t => ?_, c2, fun m t => ?_, c, fun m n t => ?_⟩
  · rw [← mul_assoc, h, mul_assoc]
  · rw [← mul_assoc, c1, mul_assoc]
  · rw [← mul_assoc, c2, mul_assoc]
  · rw [← mul_assoc, c, mul_assoc]

/-- An even power of a, which turns b into its inverse, leaves b's powers as
they are. -/
theorem flip_even {a b : G} (h : a * b = b⁻¹ * a) (m : ℤ) (hm : m % 2 = 0) (n : ℤ) :
    a ^ m * b ^ n = b ^ n * a ^ m := by
  have h1 : ∀ n : ℤ, a * b ^ n = b ^ (-n) * a := fun n => by
    rw [past_power h, inv_zpow']
  have h2 : Commute (a ^ (2 : ℤ)) (b ^ n) := by
    show a ^ (2 : ℤ) * b ^ n = b ^ n * a ^ (2 : ℤ)
    rw [zpow_two, mul_assoc, h1, ← mul_assoc, h1, neg_neg, mul_assoc]
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
  rw [zpow_mul]
  exact h2.zpow_left j

/-- An odd power of a turns b's powers into their inverses. -/
theorem flip_odd {a b : G} (h : a * b = b⁻¹ * a) (m : ℤ) (hm : m % 2 = 1) (n : ℤ) :
    a ^ m * b ^ n = b ^ (-n) * a ^ m := by
  have e : a ^ m = a ^ (m - 1) * a := by rw [← zpow_add_one]; congr 1; omega
  rw [e, mul_assoc, past_power h, inv_zpow', ← mul_assoc, flip_even h (m - 1) (by omega), mul_assoc]

/-- a·b = b⁻¹·a, as `commuting`. -/
theorem inverting (a b : G) (h : a * b = b⁻¹ * a) :
    (a * b = b ^ (-1 : ℤ) * a) ∧ (∀ t, a * (b * t) = b ^ (-1 : ℤ) * (a * t)) ∧
    (∀ n : ℤ, a * b ^ n = b ^ (-n) * a) ∧ (∀ (n : ℤ) t, a * (b ^ n * t) = b ^ (-n) * (a * t)) ∧
    (∀ m : ℤ, m % 2 = 0 → a ^ m * b = b * a ^ m) ∧
    (∀ m : ℤ, m % 2 = 0 → ∀ t, a ^ m * (b * t) = b * (a ^ m * t)) ∧
    (∀ m : ℤ, m % 2 = 1 → a ^ m * b = b ^ (-1 : ℤ) * a ^ m) ∧
    (∀ m : ℤ, m % 2 = 1 → ∀ t, a ^ m * (b * t) = b ^ (-1 : ℤ) * (a ^ m * t)) ∧
    (∀ m : ℤ, m % 2 = 0 → ∀ n : ℤ, a ^ m * b ^ n = b ^ n * a ^ m) ∧
    (∀ m : ℤ, m % 2 = 0 → ∀ (n : ℤ) t, a ^ m * (b ^ n * t) = b ^ n * (a ^ m * t)) ∧
    (∀ m : ℤ, m % 2 = 1 → ∀ n : ℤ, a ^ m * b ^ n = b ^ (-n) * a ^ m) ∧
    (∀ m : ℤ, m % 2 = 1 → ∀ (n : ℤ) t, a ^ m * (b ^ n * t) = b ^ (-n) * (a ^ m * t)) := by
  have p := past_power h
  simp only [inv_zpow'] at p
  have e := flip_even h
  have o := flip_odd h
  have e1 := fun m hm => e m hm 1
  have o1 := fun m hm => o m hm 1
  have p1 := p 1
  simp only [zpow_one] at e1 o1 p1
  refine ⟨p1, fun t => ?_, p, fun n t => ?_, e1, fun m hm t => ?_, o1, fun m hm t => ?_,
    e, fun m hm n t => ?_, o, fun m hm n t => ?_⟩ <;> rw [← mul_assoc] <;>
    first
      | rw [p1, mul_assoc] | rw [p, mul_assoc] | rw [e1 m hm, mul_assoc] | rw [o1 m hm, mul_assoc]
      | rw [e m hm, mul_assoc] | rw [o m hm, mul_assoc]

/-- a·b = k·a, as `commuting`: past b a power of a is moved one a at a time,
and only a power above 0, since the line says nothing of a⁻¹. -/
theorem leaving (a b k : G) (h : a * b = k * a) :
    (a * b = k * a) ∧ (∀ t, a * (b * t) = k * (a * t)) ∧
    (∀ n : ℤ, a * b ^ n = k ^ n * a) ∧ (∀ (n : ℤ) t, a * (b ^ n * t) = k ^ n * (a * t)) ∧
    (∀ m : ℤ, 1 < m → a ^ m * b = a ^ (m - 1) * (k * a)) ∧
    (∀ m : ℤ, 1 < m → ∀ t, a ^ m * (b * t) = a ^ (m - 1) * (k * (a * t))) ∧
    (∀ m : ℤ, 1 < m → ∀ n : ℤ, a ^ m * b ^ n = a ^ (m - 1) * (k ^ n * a)) ∧
    (∀ m : ℤ, 1 < m → ∀ (n : ℤ) t, a ^ m * (b ^ n * t) = a ^ (m - 1) * (k ^ n * (a * t))) := by
  have p := past_power h
  have e : ∀ m : ℤ, a ^ m = a ^ (m - 1) * a := fun m => by rw [← zpow_add_one]; congr 1; omega
  refine ⟨h, fun t => ?_, p, fun n t => ?_, fun m _ => ?_, fun m _ t => ?_, fun m _ n => ?_,
    fun m _ n t => ?_⟩
  · rw [← mul_assoc, h, mul_assoc]
  · rw [← mul_assoc, p, mul_assoc]
  · rw [e, mul_assoc, h]
  · rw [e, mul_assoc, ← mul_assoc a b, h, mul_assoc]
  · rw [e, mul_assoc, p]
  · rw [e, mul_assoc, ← mul_assoc a (b ^ n), p, mul_assoc]

/-- a⁻¹·b = k·a⁻¹, as `leaving`, of the powers of a below 0. -/
theorem inverse_leaving (a b k : G) (h : a⁻¹ * b = k * a⁻¹) :
    (∀ m : ℤ, m < 0 → a ^ m * b = a ^ (m + 1) * (k * a ^ (-1 : ℤ))) ∧
    (∀ m : ℤ, m < 0 → ∀ t, a ^ m * (b * t) = a ^ (m + 1) * (k * (a ^ (-1 : ℤ) * t))) ∧
    (∀ m : ℤ, m < 0 → ∀ n : ℤ, a ^ m * b ^ n = a ^ (m + 1) * (k ^ n * a ^ (-1 : ℤ))) ∧
    (∀ m : ℤ, m < 0 → ∀ (n : ℤ) t,
      a ^ m * (b ^ n * t) = a ^ (m + 1) * (k ^ n * (a ^ (-1 : ℤ) * t))) := by
  have p := past_power h
  have e : ∀ m : ℤ, a ^ m = a ^ (m + 1) * a⁻¹ := fun m => by
    rw [← zpow_sub_one]; congr 1; omega
  simp only [zpow_neg_one]
  refine ⟨fun m _ => ?_, fun m _ t => ?_, fun m _ n => ?_, fun m _ n t => ?_⟩
  · rw [e, mul_assoc, h]
  · rw [e, mul_assoc, ← mul_assoc a⁻¹ b, h, mul_assoc]
  · rw [e, mul_assoc, p]
  · rw [e, mul_assoc, ← mul_assoc a⁻¹ (b ^ n), p, mul_assoc]

end Words

/-- One pass of `group_words`: a power of a power one power; products to
numerals written out; brackets, the
identity and inverses of products gone; neighbouring powers put together; and
the exponents that leaves put in one form. -/
macro "group_pass" : tactic => `(tactic|
  ((try simp only [← zpow_mul, Int.reduceMul, Int.reduceNeg]);
   (try simp only [
      LeanBridges.Groups.product_numeral, LeanBridges.Groups.product_neg,
      LeanBridges.Groups.product_succ, pow_zero]);
   (try simp only [
      mul_inv_rev, inv_inv, inv_one, one_mul, mul_one, mul_assoc, one_zpow, zpow_zero, zpow_one,
      ← zpow_neg, ← zpow_mul]);
   (try simp only [
      ← zpow_neg_one, ← zpow_mul, LeanBridges.Groups.merge_one, LeanBridges.Groups.merge_left,
      LeanBridges.Groups.merge_right, LeanBridges.Groups.merge,
      LeanBridges.Groups.merge_one_before, LeanBridges.Groups.merge_left_before,
      LeanBridges.Groups.merge_right_before, LeanBridges.Groups.merge_before, zpow_zero,
      one_mul, mul_one, Int.reduceAdd, Int.reduceNeg]);
   (try ring_nf)))

/-- What closes an equation between two products that holds in every group, of
a `group algebra` step: passes while one changes the goal. Mathlib's `group`
does not put a·a after another factor together, nor write out (a·b)². -/
macro "group_words" : tactic => `(tactic| repeat (fail_if_no_progress group_pass))

/-- An equation u = v multiplied by p on the left and q on the right, and the
equation l = r its two sides are: how a `group algebra` step uses the
equation it cites. -/
theorem multiplied_equation {G : Type*} [Group G] (p q : G) {u v l r : G} (h : u = v)
    (hl : l = p * u * q) (hr : p * v * q = r) : l = r := by
  rw [hl, h, hr]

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
        (((∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S),
          j (g * h) = LeanBridges.Functions.heldTo (j g ∘ j h) X) ∧
        (∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S),
          (∀ x ∈ X, j g x = j h x) → g = h)) ∧
        (∀ σ ∈ LeanBridges.Functions.permutations X, ∃ g ∈ (Set.univ : Set S), j g = σ)) := by
  rw [LeanBridges.Functions.permutations_eq_range]
  let φ : Equiv.Perm (Shrink.{u} ↥X) ≃* Equiv.Perm ↥X := (equivShrink ↥X).symm.permCongrHom
  refine ⟨Equiv.Perm (Shrink.{u} ↥X), inferInstance,
    fun e => LeanBridges.Functions.ofSub (φ e), fun e _ => ⟨φ e, rfl⟩,
    ⟨fun g _ h _ => funext fun x => ?_, fun g _ h _ hgh => ?_⟩, ?_⟩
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
  · refine φ.injective (Equiv.ext fun x => Subtype.ext ?_)
    simpa only [LeanBridges.Functions.ofSub_apply _ x.2] using hgh x x.2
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
