module

public import Lean.Parser.Command
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# The ring of a group, modulo 2

𝔽₂[G] is Mathlib's `MonoidAlgebra (ZMod 2) G`. An element of G standing in
it, and the coefficient of one as a number, are said here, with what the
library says of them, each item as the build writes it.
-/

public section

namespace LeanBridges.GroupRings

variable {G : Type*}

/-- An element of G as an element of 𝔽₂[G]: x in the page's 1 + x. -/
@[expose] noncomputable def element (g : G) : MonoidAlgebra (ZMod 2) G :=
  MonoidAlgebra.single g 1

/-- The coefficient of g in u as a number, 0 or 1. -/
@[expose] def coefficient (g : G) (u : MonoidAlgebra (ZMod 2) G) : ℤ :=
  ((u.coeff g).val : ℤ)

/-- `thm:stdlib/group-rings/ring-one`, its equation. -/
theorem ring_one [Group G] : (1 : MonoidAlgebra (ZMod 2) G) = element (1 : G) := rfl

/-- `mun:stdlib/group-rings/coefficient-zero-or-one`. -/
theorem coefficient_zero_or_one (g : G) (u : MonoidAlgebra (ZMod 2) G)
    (_h2 : g ∈ (Set.univ : Set G))
    (_h3 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) :
    coefficient g u ∈ ({0, 1} : Set ℤ) := by
  have h : ∀ c : ZMod 2, (c.val : ℤ) = 0 ∨ (c.val : ℤ) = 1 := by decide
  exact h _

/-- `thm:stdlib/group-rings/coefficient-of-a-sum`. -/
theorem coefficient_of_a_sum (g : G) (u v : MonoidAlgebra (ZMod 2) G)
    (_h2 : g ∈ (Set.univ : Set G))
    (_h3 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)))
    (_h4 : v ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) :
    coefficient g (u + v) ≡ coefficient g u + coefficient g v [ZMOD 2] := by
  have h : ∀ c d : ZMod 2, ((c + d).val : ℤ) ≡ c.val + d.val [ZMOD 2] := by decide
  exact h _ _

/-- `thm:stdlib/group-rings/coefficient-of-itself`, its equation. -/
theorem coefficient_of_itself (g : G) (_h2 : g ∈ (Set.univ : Set G)) :
    coefficient g (element g) = 1 := by
  simp [coefficient, element, ZMod.val_one]

/-- `thm:stdlib/group-rings/coefficient-of-another`, its equation. -/
theorem coefficient_of_another (g h : G) (_h2 : g ∈ (Set.univ : Set G))
    (_h3 : h ∈ (Set.univ : Set G)) (hne : g ≠ h) :
    coefficient g (element h) = 0 := by
  simp [coefficient, element, Finsupp.single_eq_of_ne hne]

/-- `thm:stdlib/group-rings/coefficient-in-zero`, its equation. -/
theorem coefficient_in_zero (g : G) (_h2 : g ∈ (Set.univ : Set G)) :
    coefficient g (0 : MonoidAlgebra (ZMod 2) G) = 0 := by
  simp [coefficient]

end LeanBridges.GroupRings
