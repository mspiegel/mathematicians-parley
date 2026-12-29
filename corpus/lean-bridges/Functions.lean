module

public import Lean.Parser.Command
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Basic.Finite.Prod
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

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

/-- f = g of a function f on A and g on B: one domain, and one value at each
of its points. One predicate, not the two parts written out, so that an
equation of functions turns and chains by `.symm` and `.trans` as any
equation does. -/
@[expose] def SameFunction {α β : Type*} (f g : α → β) (A B : Set α) : Prop :=
  A = B ∧ Set.EqOn f g A

/-- g = f from f = g. -/
theorem SameFunction.symm {α β : Type*} {f g : α → β} {A B : Set α}
    (h : SameFunction f g A B) : SameFunction g f B A := by
  obtain ⟨rfl, e⟩ := h
  exact ⟨rfl, e.symm⟩

/-- f = k from f = g and g = k. -/
theorem SameFunction.trans {α β : Type*} {f g k : α → β} {A B C : Set α}
    (h1 : SameFunction f g A B) (h2 : SameFunction g k B C) : SameFunction f k A C := by
  obtain ⟨rfl, e1⟩ := h1
  obtain ⟨rfl, e2⟩ := h2
  exact ⟨rfl, e1.trans e2⟩

/-- f = f. Lean's `rfl` takes it, so that one proof of a value phrase's
item, `by rfl`, holds whether its equation is one of functions or not. -/
@[refl] theorem SameFunction.refl {α β : Type*} (f : α → β) (A : Set α) : SameFunction f f A A :=
  ⟨rfl, fun _ _ => rfl⟩

/-- f(x) = g(x) from f = g, at a point x of their domain. -/
theorem SameFunction.value {α β : Type*} {f g : α → β} {A B : Set α}
    (h : SameFunction f g A B) {x : α} (hx : x ∈ A) : f x = g x :=
  h.2 hx

/-- f(x) = g(x) from f = g, at a point x of g's domain. -/
theorem SameFunction.value_right {α β : Type*} {f g : α → β} {A B : Set α}
    (h : SameFunction f g A B) {x : α} (hx : x ∈ B) : f x = g x :=
  h.2 (h.1.symm ▸ hx)

/-- f takes A into Z just where g does, from f = g. -/
theorem SameFunction.mapsTo {α β : Type*} {f g : α → β} {A B : Set α}
    (h : SameFunction f g A B) {Z : Set β} : Set.MapsTo f A Z ↔ Set.MapsTo g A Z :=
  ⟨fun m => m.congr h.2, fun m => m.congr h.2.symm⟩

/-- `rule : x ∈ A → f x = g x` puts g(x) for f(x) in the goal `P ↔ Q`, two
statements alike but for that, where x is a letter a "for all x ∈ A" or a
"there is x ∈ A" gives: the two are walked together to each point, and
x ∈ A is what was met on the way. From f = g the rule is
`SameFunction.value`, or `SameFunction.value_right` in statements where g's
domain has been put for f's. -/
macro "agrees_at_members" rule:term : tactic =>
  `(tactic| (
    repeat' first
      | exact Iff.rfl
      | refine and_congr_right fun _ => ?_
      | refine and_congr ?_ ?_
      | refine or_congr ?_ ?_
      | refine not_congr ?_
      | refine iff_congr ?_ ?_
      | refine forall_congr' fun _ => ?_
      | refine imp_congr ?_ ?_
      | refine exists_congr fun _ => ?_
    all_goals simp (disch := assumption) only [$rule:term]))

/-- A phrase says the same of f as of g, from `h : SameFunction f g A B`:
f has derivative L at c just where g does. The two statements are walked
together under each "for all", "there is" and "and", keeping what each
says on the way, and where they part f is applied at points that puts in A,
where f and g agree; a sum of f's values, as an integral takes, has each of
its terms so. The equation of the domains is put in by `subst`: a
`rfl` pattern written in a macro is a name, and puts in nothing. -/
macro "respects_function" h:ident : tactic =>
  `(tactic| (
    obtain ⟨same, agree⟩ := $h
    subst same
    repeat' first
      | refine and_congr_right fun _ => ?_
      | refine forall_congr' fun _ => ?_
      | refine exists_congr fun _ => ?_
      | exact Iff.rfl
    all_goals first
      | (refine iff_of_eq (congrArg (fun s : ℝ => |s - _| < _)
          (Finset.sum_congr rfl fun k hk => ?_))
         grind [Set.EqOn, Set.MapsTo])
      | grind [Set.EqOn, abs_lt]))

/-- g : D → Y of a function g whose own definition gives its domain A, the
derivative f′, defined where f is differentiable: A is D, and g sends D into
Y. A function a statement lets has its type said by `Set.MapsTo` alone, D
being its domain. -/
@[expose] def HasType {α β : Type*} (g : α → β) (A D : Set α) (Y : Set β) : Prop :=
  A = D ∧ Set.MapsTo g D Y

/-- f takes A into Z just where g, whose own domain is B, is typed on A, from
f = g. -/
theorem SameFunction.hasType {α β : Type*} {f g : α → β} {A B : Set α}
    (h : SameFunction f g A B) {Z : Set β} : Set.MapsTo f A Z ↔ HasType g B A Z :=
  ⟨fun m => ⟨h.1.symm, m.congr h.2⟩, fun m => m.2.congr h.2.symm⟩

/-- f held to X: what f gives on X, and one value everywhere off it, the
same for every function. A page's function has values on X alone, and this
is the one Lean function that stands for it among the members of a set of
functions. -/
noncomputable def heldTo {α β : Type*} [Nonempty β] (f : α → β) (X : Set α) (x : α) : β := by
  classical
  exact if x ∈ X then f x else Classical.arbitrary β

/-- On X, f held to X is f. -/
theorem heldTo_apply {α β : Type*} [Nonempty β] (f : α → β) {X : Set α} {x : α} (hx : x ∈ X) :
    heldTo f X x = f x := by
  simp [heldTo, hx]

/-- The functions from X to Y: those that take X into Y and have the one
value of `heldTo` everywhere off X. A page's function has values on X
alone, so these are the page's functions one for one, and as many, X empty
among them; with any values off X there would be more. -/
@[expose] def functions_from {α β : Type*} [Nonempty β] (X : Set α) (Y : Set β) : Set (α → β) :=
  {g | Set.MapsTo g X Y ∧ ∀ x ∉ X, g x = Classical.arbitrary β}

/-- f held to X is one of the functions from X to Y just where f takes X
into Y. -/
theorem heldTo_mem {α β : Type*} [Nonempty β] {f : α → β} {X : Set α} {Y : Set β} :
    heldTo f X ∈ functions_from X Y ↔ Set.MapsTo f X Y := by
  constructor
  · intro h x hx
    exact heldTo_apply f hx ▸ h.1 hx
  · intro h
    exact ⟨fun x hx => (heldTo_apply f hx).symm ▸ h hx, fun x hx => by simp [heldTo, hx]⟩

/-- One of the functions from X to Y is itself held to X. -/
theorem heldTo_self {α β : Type*} [Nonempty β] {g : α → β} {X : Set α} {Y : Set β}
    (h : g ∈ functions_from X Y) : heldTo g X = g := by
  funext x
  by_cases hx : x ∈ X
  · exact heldTo_apply g hx
  · simp [heldTo, hx, h.2 x hx]

/-- Two functions held to X are one just where they agree on X. -/
theorem heldTo_eq {α β : Type*} [Nonempty β] {f g : α → β} {X : Set α} :
    heldTo f X = heldTo g X ↔ SameFunction f g X X := by
  constructor
  · intro h
    exact ⟨rfl, fun x hx => by
      rw [← heldTo_apply f hx, ← heldTo_apply g hx, h]⟩
  · rintro ⟨-, h⟩
    funext x
    by_cases hx : x ∈ X
    · rw [heldTo_apply f hx, heldTo_apply g hx, h hx]
    · simp [heldTo, hx]

/-- f and g agree on X where f, one of the functions on X, is g held to X. -/
theorem SameFunction.of_eq_heldTo {α β : Type*} [Nonempty β] {f g : α → β} {X : Set α}
    (h : f = heldTo g X) : SameFunction f g X X :=
  ⟨rfl, fun _ hx => h ▸ heldTo_apply g hx⟩

/-- f and g agree on X where g, one of the functions on X, is f held to X. -/
theorem SameFunction.of_heldTo_eq {α β : Type*} [Nonempty β] {f g : α → β} {X : Set α}
    (h : heldTo f X = g) : SameFunction f g X X :=
  (SameFunction.of_eq_heldTo h.symm).symm

/-- f held to X takes a part of X where f does. -/
theorem heldTo_mapsTo {α β : Type*} [Nonempty β] {f : α → β} {X Z : Set α} {Y : Set β}
    (hZ : Z ⊆ X) : Set.MapsTo (heldTo f X) Z Y ↔ Set.MapsTo f Z Y :=
  forall₂_congr fun _ hx => by rw [heldTo_apply f (hZ hx)]

/-- f held to X is one-to-one on a part of X where f is. -/
theorem heldTo_injOn {α β : Type*} [Nonempty β] {f : α → β} {X Z : Set α} (hZ : Z ⊆ X) :
    Set.InjOn (heldTo f X) Z ↔ Set.InjOn f Z :=
  Set.EqOn.injOn_iff fun _ hx => heldTo_apply f (hZ hx)

/-- f held to X takes a part of X onto Y where f does. -/
theorem heldTo_surjOn {α β : Type*} [Nonempty β] {f : α → β} {X Z : Set α} {Y : Set β}
    (hZ : Z ⊆ X) : Set.SurjOn (heldTo f X) Z Y ↔ Set.SurjOn f Z Y :=
  Set.EqOn.surjOn_iff fun _ hx => heldTo_apply f (hZ hx)

/-- What a statement says of f held to X, said of f: `h : … heldTo f X …`
closes the goal it is but for that. -/
macro "reads_held" h:term : tactic =>
  `(tactic| simpa (config := { contextual := true }) only [heldTo_mem, heldTo_eq,
      heldTo_mapsTo subset_rfl, heldTo_injOn subset_rfl, heldTo_surjOn subset_rfl,
      heldTo_apply] using $h)

/-- `h`, said of each of the functions from X to Y, said of every function
that takes X into Y, which held to X is one of them. -/
macro "reads_functions" h:term : tactic =>
  `(tactic| (
    intro f hf
    reads_held ($h (heldTo f _) (heldTo_mem.mpr hf))))

/-- A function from ↥X to ↥Y as one of the functions from X to Y. -/
noncomputable def ofSub {α β : Type*} [Nonempty β] {X : Set α} {Y : Set β} (h : ↥X → ↥Y)
    (x : α) : β := by
  classical
  exact if hx : x ∈ X then h ⟨x, hx⟩ else Classical.arbitrary β

/-- On X, it is what the function from ↥X gives. -/
theorem ofSub_apply {α β : Type*} [Nonempty β] {X : Set α} {Y : Set β} (h : ↥X → ↥Y)
    {x : α} (hx : x ∈ X) : ofSub h x = h ⟨x, hx⟩ := by
  simp [ofSub, hx]

/-- The functions from X to Y are the functions from ↥X to ↥Y. -/
theorem functions_from_eq_range {α β : Type*} [Nonempty β] (X : Set α) (Y : Set β) :
    functions_from X Y = Set.range (fun h : ↥X → ↥Y => ofSub h) := by
  ext g
  constructor
  · rintro ⟨m, off⟩
    refine ⟨fun x => ⟨g x, m x.2⟩, funext fun x => ?_⟩
    by_cases hx : x ∈ X
    · exact ofSub_apply _ hx
    · simp [ofSub, hx, off x hx]
  · rintro ⟨h, rfl⟩
    refine ⟨fun x hx => ?_, fun x hx => by simp [ofSub, hx]⟩
    simp only [ofSub_apply h hx]
    exact (h ⟨x, hx⟩).2

/-- Different functions from ↥X are different functions from X. -/
theorem ofSub_injective {α β : Type*} [Nonempty β] {X : Set α} {Y : Set β} :
    Function.Injective (fun h : ↥X → ↥Y => ofSub h) := by
  intro h k e
  funext x
  have hx := congrFun e x
  simp only [ofSub_apply _ x.2] at hx
  exact Subtype.ext hx

/-- The functions from a finite X to a finite Y are finitely many: each is
one from X's members to Y's, of which there are finitely many. -/
theorem functions_from_finite {α β : Type*} [Nonempty β] {X : Set α} {Y : Set β}
    (hX : X.Finite) (hY : Y.Finite) : (functions_from X Y).Finite := by
  have := hX.to_subtype
  have := hY.to_subtype
  rw [functions_from_eq_range]
  exact Set.finite_range _

/-- The permutations of X, set.mm's base of the symmetric group on X: the
functions from X to X that take X one-to-one onto X. -/
@[expose] def permutations {α : Type*} [Nonempty α] (X : Set α) : Set (α → α) :=
  {g | (∃ e : Equiv.Perm ↥X, ∀ x : ↥X, g x = e x) ∧ ∀ x ∉ X, g x = Classical.arbitrary α}

/-- The permutations of X are the `Equiv.Perm`s of ↥X. -/
theorem permutations_eq_range {α : Type*} [Nonempty α] (X : Set α) :
    permutations X = Set.range (fun e : Equiv.Perm ↥X => ofSub e) := by
  ext g
  constructor
  · rintro ⟨⟨e, he⟩, off⟩
    refine ⟨e, funext fun x => ?_⟩
    by_cases hx : x ∈ X
    · exact (ofSub_apply _ hx).trans (he ⟨x, hx⟩).symm
    · simp [ofSub, hx, off x hx]
  · rintro ⟨e, rfl⟩
    exact ⟨⟨e, fun x => ofSub_apply _ x.2⟩, fun x hx => by simp [ofSub, hx]⟩

/-- The sign of a permutation of a finite X, 1 or −1, Mathlib's
`Equiv.Perm.sign`; 0 of a map that is none or of an infinite X, as
`x / 0` is 0: that the map is a permutation of a finite set is the sign's
condition, which the checker asks wherever the sign is written. -/
@[expose] noncomputable def sgn {α : Type*} (X : Set α) (g : α → α) : ℤ := by
  classical
  exact if h : X.Finite ∧ ∃ e : Equiv.Perm ↥X, ∀ x : ↥X, g x = e x then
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

/-- `Below a b`: of two values of a recursion's index, which the build
writes as integers, a is one the recursion reaches from b, at least 0 and
less than b. -/
def Below (a b : ℤ) : Prop := 0 ≤ a ∧ a < b

/-- Below is well founded, as the order of the natural numbers is. -/
theorem below_wf : WellFounded Below :=
  Subrelation.wf (fun {a b} (h : Below a b) => show a.toNat < b.toNat by
    unfold Below at h; omega) (InvImage.wf Int.toNat Nat.lt_wfRel.wf)

/-- A call of a recursion of one index below its head, F(k) of the rule
for F(k + 1): its index at least 0 and less than the head's. -/
theorem below {a b : ℤ} (h0 : 0 ≤ a) (h1 : a < b) : Below a b := ⟨h0, h1⟩

/-- Indices compared in bracket order, the first by `Below` and the rest
by `s`: well founded where `s` is, as a recursion of several indices
reaches each value from the values before it. -/
theorem lex_wf {β : Type*} {s : β → β → Prop} (hs : WellFounded s) :
    WellFounded (Prod.Lex Below s) :=
  WellFounded.prod_lex below_wf hs

/-- A call below its head at the first index, C(n, k + 1) of the rule for
C(n + 1, k + 1), whatever its later indices are. -/
theorem lex_left {β : Type*} {s : β → β → Prop} {a b : ℤ} {y x : β} (h0 : 0 ≤ a)
    (h1 : a < b) : Prod.Lex Below s (a, y) (b, x) :=
  Prod.Lex.left _ _ ⟨h0, h1⟩

/-- A call whose first index is the head's, A(m + 1, n) of the rule for
A(m + 1, n + 1), and below it at a later one. -/
theorem lex_right {β : Type*} {s : β → β → Prop} {a b : ℤ} {y x : β} (e : a = b)
    (h : s y x) : Prod.Lex Below s (a, y) (b, x) :=
  e ▸ Prod.Lex.right _ h

/-- A recursion a proof lets, `let B(n, 0) = 1, B(0, k + 1) = 0, B(n + 1,
k + 1) = B(n, k) + B(n, k + 1), for n ∈ ℕ₀, k ∈ ℕ₀`: of its arguments α,
the indices `index` takes out of them, compared by a well-founded `r`, and
a step giving the value at x from x and the values at the arguments below
it, some function takes at each x the value the step gives there. A
parameter is no index, and a call may put any value at one. -/
theorem recursion_exists {α ι R : Type*} {r : ι → ι → Prop} (hr : WellFounded r)
    (index : α → ι) (step : ∀ x : α, (∀ y : α, r (index y) (index x) → R) → R) :
    ∃ F : α → R, ∀ x, F x = step x (fun y _ => F y) :=
  ⟨(InvImage.wf index hr).fix step, (InvImage.wf index hr).fix_eq step⟩

end LeanBridges.Functions
