module

public import Lean.Parser.Command
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Basic.Finite.Prod
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Functions

What the library says of functions, each item said in
Lean as the build writes it.
-/

public section

namespace LeanBridges.Functions

/-- g⁻¹(y) of a map g on A: the x in A that g sends to y, where there is
one, Mathlib's `Function.invFunOn`. α is nonempty, as each statement's
things are; what g⁻¹ gives off g's image is never used, as set.mm's
converse leaves it unsaid. -/
noncomputable def inverse {α β : Type*} [Nonempty α] (g : α → β) (A : Set α) (y : β) : α :=
  Function.invFunOn g A y

/-- The functions from X to Y: functions on X itself whose values are in Y.
A page's function has values on X alone, so these are the page's functions
one for one, and as many, X empty among them; a function on X's whole type
would have values off X besides. -/
@[expose] def functions_from {α β : Type*} (X : Set α) (Y : Set β) : Set (↥X → β) :=
  {g | ∀ x, g x ∈ Y}

/-- The functions from a finite X to a finite Y are finitely many: each is
one from X's members to Y's, of which there are finitely many. -/
theorem functions_from_finite {α β : Type*} {X : Set α} {Y : Set β}
    (hX : X.Finite) (hY : Y.Finite) : (functions_from X Y).Finite := by
  have := hX.to_subtype
  have := hY.to_subtype
  refine (Set.finite_range (fun (g : ↥X → ↥Y) (x : ↥X) => (g x : β))).subset ?_
  intro g hg
  exact ⟨fun x => ⟨g x, hg x⟩, rfl⟩

/-- The permutations of X, set.mm's base of the symmetric group on X:
functions on X itself that take X one-to-one onto X, as the functions from
X to Y are functions on X itself. -/
@[expose] def permutations {α : Type*} (X : Set α) : Set (↥X → α) :=
  {g | ∃ e : Equiv.Perm ↥X, ∀ x, g x = e x}

/-- The value at x of a function on X itself, g(x) as the page writes it;
0 off X, as a vector's entry is off the vector. -/
@[expose] noncomputable def valueOf {α β : Type*} [Zero β] {X : Set α} (g : ↥X → β) (x : α) : β := by
  classical
  exact if h : x ∈ X then g ⟨x, h⟩ else 0

/-- The sign of a permutation of a finite X, 1 or −1, Mathlib's
`Equiv.Perm.sign`; 0 of a map that is none or of an infinite X, as
`x / 0` is 0: that the map is a permutation of a finite set is the sign's
condition, which the checker asks wherever the sign is written. -/
@[expose] noncomputable def sgn {α : Type*} {X : Set α} (g : ↥X → α) : ℤ := by
  classical
  exact if h : X.Finite ∧ ∃ e : Equiv.Perm ↥X, ∀ x, g x = e x then
    haveI := h.1.fintype
    ((Equiv.Perm.sign h.2.choose : ℤˣ) : ℤ)
  else 0

/-- g⁻¹ undoes a one-to-one g on its domain. -/
theorem inverse_of_value {α β : Type*} [Nonempty α] (g : α → β) (A : Set α) (x : α)
    (hg : Set.InjOn g A) (hx : x ∈ A) : inverse g A (g x) = x :=
  hg.leftInvOn_invFunOn hx

/-- `mun:stdlib/functions/inverse-function`: each y of Y is f(x) for some x
of X, which f⁻¹ gives back. -/
theorem inverse_function {α β : Type*} [Nonempty α] (X : Set α) (Y : Set β) (f : α → β)
    (h1 : Set.MapsTo f X Y ∧ Set.InjOn f X) (h2 : f '' (X ∩ X) = Y) :
    Set.MapsTo (inverse f X) Y X := by
  intro y hy
  rw [← h2, Set.inter_self] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [inverse_of_value f X x h1.2 hx]
  exact hx

/-- `def:stdlib/functions/image`. -/
theorem image {α β : Type*} (X : Set α) (Y : Set α) (f : α → β) (u : β) (W : Set β) (h1 : Y ⊆ X) (_hf : Set.MapsTo f X W) :
    u ∈ f '' (X ∩ Y) ↔ (∃ s ∈ Y, u = f s) :=
  ⟨fun ⟨s, ⟨_, hs⟩, e⟩ => ⟨s, hs, e.symm⟩, fun ⟨s, hs, e⟩ => ⟨s, ⟨h1 hs, hs⟩, e.symm⟩⟩

/-- `def:stdlib/functions/set-image`. -/
theorem set_image {α β : Type*} (E : α → β) (Y : Set α) (u : β) (Z : Set β) (_hE : Set.MapsTo E Y Z) :
    u ∈ (fun s : α => E s) '' Y ↔ (∃ s ∈ Y, u = E s) :=
  ⟨fun ⟨s, hs, e⟩ => ⟨s, hs, e.symm⟩, fun ⟨s, hs, e⟩ => ⟨s, hs, e.symm⟩⟩

/-- `def:stdlib/functions/onto`. -/
theorem onto {α β : Type*} (X : Set α) (Y : Set β) (f : α → β) (_hf : Set.MapsTo f X Y) :
    Set.MapsTo f X Y ∧ Set.SurjOn f X Y ↔ Set.MapsTo f X Y ∧ (∀ y ∈ Y, ∃ x ∈ X, y = f x) :=
  and_congr_right fun _ => ⟨fun h _y hy => let ⟨x, hx, e⟩ := h hy; ⟨x, hx, e.symm⟩, fun h y hy => let ⟨x, hx, e⟩ := h y hy; ⟨x, hx, e.symm⟩⟩

/-- `def:stdlib/functions/one-to-one-onto`. -/
theorem one_to_one_onto {α β : Type*} (X : Set α) (Y : Set β) (f : α → β) (_hf : Set.MapsTo f X Y) :
    Set.MapsTo f X Y ∧ Set.InjOn f X ∧ Set.SurjOn f X Y ↔ (Set.MapsTo f X Y ∧ Set.InjOn f X) ∧ Set.MapsTo f X Y ∧ Set.SurjOn f X Y :=
  ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, a, c⟩, fun ⟨⟨a, b⟩, _, c⟩ => ⟨a, b, c⟩⟩

/-- Induction over the integers from m up, as the page's induction over ℕ
from 1 or ℕ₀ from 0 is of its integer letter: what holds at m, and at
n + 1 wherever it holds at n ≥ m, holds at every n ≥ m. Its cases are
`base` and `succ`, as `Nat.le_induction`'s are. -/
@[elab_as_elim]
theorem le_induction {m : ℤ} {P : ∀ n : ℤ, m ≤ n → Prop}
    (base : P m (le_refl m))
    (succ : ∀ n (hmn : m ≤ n), P n hmn → P (n + 1) (le_trans hmn (Int.le_add_one (le_refl n)))) :
    ∀ n (hmn : m ≤ n), P n hmn := by
  intro n hmn
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = m + k := ⟨(n - m).toNat, by omega⟩
  subst hk
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have := succ (m + k) (by omega) (ih (by omega))
    simpa [add_assoc] using this

/-- A recursion a proof lets, `let N(0) = 0, N(k + 1) = 10·N(k) + d(k + 1),
for k ∈ ℕ₀`: some function on the integers starts at a and takes each step
from 0 on, as the build's sequences take integers. Its values below 0 are
none of the page's. -/
theorem recursion_exists {R : Type*} (a : R) (g : ℤ → R → R) :
    ∃ F : ℤ → R, F 0 = a ∧ ∀ k : ℤ, 0 ≤ k → F (k + 1) = g k (F k) := by
  refine ⟨fun k => Nat.rec (motive := fun _ => R) a (fun m v => g m v) k.toNat, rfl, ?_⟩
  intro k hk
  show Nat.rec (motive := fun _ => R) a (fun m v => g m v) (k + 1).toNat = _
  rw [show (k + 1).toNat = k.toNat + 1 by omega]
  show g (k.toNat : ℤ) _ = _
  rw [Int.toNat_of_nonneg hk]

end LeanBridges.Functions
