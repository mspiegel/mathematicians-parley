module

public import Lean.Parser.Command
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Module
public import Groups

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

/-! Products multiplied out, for `ring algebra`. -/

section Sums

variable {G : Type*} [Group G]

theorem one_element : (1 : MonoidAlgebra (ZMod 2) G) = element 1 := rfl
theorem element_mul (a b : G) : (element a : MonoidAlgebra (ZMod 2) G) * element b = element (a * b) := by
  simp [element, MonoidAlgebra.single_mul_single]
theorem element_mul_before (a b : G) (t : MonoidAlgebra (ZMod 2) G) : element a * (element b * t) = element (a * b) * t := by
  rw [← mul_assoc, element_mul]
theorem element_one_mul (t : MonoidAlgebra (ZMod 2) G) : element 1 * t = t := by rw [← one_element, one_mul]
theorem mul_element_one (t : MonoidAlgebra (ZMod 2) G) : t * element 1 = t := by rw [← one_element, mul_one]
/-- An equation of the ring with its coefficients written modulo 2, which is how
`ring_words` compares two sums. -/
theorem modulo_two {l r : MonoidAlgebra (ZMod 2) G} (h : (1 : ZMod 2) • l = (1 : ZMod 2) • r) : l = r := by
  simpa only [one_smul] using h
/-- A cited equation u = v used once: the claim's sides, added, are p·u·q and
p·v·q added, which is 0. -/
theorem used_once (p q : MonoidAlgebra (ZMod 2) G) {u v l r : MonoidAlgebra (ZMod 2) G} (h : u = v) (hl : l + r = p * u * q + p * v * q) : l = r := by
  have z : ∀ x : MonoidAlgebra (ZMod 2) G, x + x = 0 := fun x => by
    have : (1 : ZMod 2) • x + (1 : ZMod 2) • x = 0 := by
      rw [← add_smul]; exact (by decide : (1 : ZMod 2) + 1 = 0) ▸ zero_smul _ x
    simpa only [one_smul] using this
  rw [h, z] at hl
  calc l = l + (r + r) := by rw [z, add_zero]
    _ = r := by rw [← add_assoc, hl, zero_add]

end Sums

end LeanBridges.GroupRings

/-- Products of sums multiplied out, each run of elements of G in a product
one element. -/
macro "sum_expand" : tactic => `(tactic|
  (try simp only [
    mul_add, add_mul, mul_zero, zero_mul, add_zero, zero_add, mul_assoc,
    LeanBridges.GroupRings.one_element, LeanBridges.GroupRings.element_mul,
    LeanBridges.GroupRings.element_mul_before, LeanBridges.GroupRings.element_one_mul,
    LeanBridges.GroupRings.mul_element_one]))

/-- What closes an equation of 𝔽₂[G] of a `ring algebra` step: products
multiplied out, each word taken to one form as `group_words` does with
elements moved as the facts named say (`Groups.commuting` and its like), and
the two sums compared term by term, the coefficients modulo 2. -/
syntax "ring_words" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ring_words [$ls,*]) => `(tactic|
    (sum_expand
     repeat (fail_if_no_progress (
       group_pass
       (try simp (discharger := decide) only [$ls,*, Int.reduceNeg, Int.reduceSub, Int.reduceAdd,
         zpow_one, zpow_zero, one_mul, mul_one, mul_assoc])
       (try simp only [
         LeanBridges.GroupRings.element_one_mul, LeanBridges.GroupRings.mul_element_one])))
     all_goals (refine LeanBridges.GroupRings.modulo_two ?_; match_scalars <;> decide)))
