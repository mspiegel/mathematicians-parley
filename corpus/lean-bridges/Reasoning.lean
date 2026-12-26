module

public import Lean.Parser.Command
public import Mathlib.Data.Set.Defs
public import Mathlib.Tactic.TypeStar

/-!
# Reasoning

The one member of a set that a property holds of, `the x ∈ A such that
P(x)`, as the build writes it: Hilbert's choice of a member of A with the
property, which is that member wherever there is exactly one. Where there
is none, it is some thing of the type, a value no statement reads, as
set.mm's restricted description is ∅ there.
-/

public section

namespace LeanBridges.Reasoning

/-- The member of `A` that `P` holds of: Hilbert's choice among the members
of `A` with `P`. -/
noncomputable def the {α : Type*} [Nonempty α] (A : Set α) (P : α → Prop) : α :=
  Classical.epsilon (fun x => x ∈ A ∧ P x)

/-- `thm:stdlib/reasoning/the-one`, over any set: a member `v` of `A` that
`P` holds of, where no other member of `A` has `P`, is the one `the A P`
names. -/
theorem the_one {α : Type*} [Nonempty α] (A : Set α) (P : α → Prop) (v : α)
    (h2 : v ∈ A) (h3 : P v) (h4 : ∀ y ∈ A, P y → y = v) : the A P = v := by
  have h : the A P ∈ A ∧ P (the A P) := Classical.epsilon_spec (p := fun x => x ∈ A ∧ P x) ⟨v, h2, h3⟩
  exact h4 _ h.1 h.2

end LeanBridges.Reasoning
