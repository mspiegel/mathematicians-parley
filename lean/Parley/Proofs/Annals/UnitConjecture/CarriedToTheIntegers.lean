module

public import Functions
public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Proofs.Annals.UnitConjecture
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Annals.UnitConjecture.PermutationAsAFunction

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.CarriedToTheIntegers

lemma carried_to_the_integers.{u} {P : Type u} [Group P] {S : Type u} [Group S] (a : P) (hH2 : a ∈ (Set.univ : Set P)) (b : P) (hH3 : b ∈ (Set.univ : Set P)) (hH4 : ((((a ∈ (Set.univ : Set P) ∧ b ∈ (Set.univ : Set P)) ∧ b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) ∧ a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) ∧ (∀ H ∈ 𝒫 (Set.univ : Set P), (LeanBridges.Groups.IsSubgroup H ∧ a ∈ H) ∧ b ∈ H → H = (Set.univ : Set P))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), v⁻¹ * u ^ (2 : ℤ) * v = u ^ (-2 : ℤ) ∧ u⁻¹ * v ^ (2 : ℤ) * u = v ^ (-2 : ℤ) → (∃ f : P → K, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set K) ∧ ((f a = u ∧ f b = v) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h))))) (j : S → ℤ → ℤ) (hH6 : Set.MapsTo j (Set.univ : Set S) (LeanBridges.Functions.permutations (Set.univ : Set ℤ))) (hH7 : ∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S), ∀ x : ℤ, (j (g * h)) x = (j g) ((j h) x)) (u : S) (hH8 : u ∈ (Set.univ : Set S)) (v : S) (hH9 : v ∈ (Set.univ : Set S)) (hH10 : v⁻¹ * u ^ (2 : ℤ) * v = u ^ (-2 : ℤ)) (hH11 : u⁻¹ * v ^ (2 : ℤ) * u = v ^ (-2 : ℤ)) :
    (∃ F : P → ℤ → ℤ, Set.MapsTo F (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) ∧ (∀ x : ℤ, (F a) x = (j u) x)) ∧ (∀ x : ℤ, (F b) x = (j v) x))) := by
  -- 1. D1, from H4
  have s1 : ∀ K : Type u, ∀ _ : Group K, ∀ c ∈ (Set.univ : Set K), ∀ d ∈ (Set.univ : Set K), d⁻¹ * c ^ (2 : ℤ) * d = c ^ (-2 : ℤ) ∧ c⁻¹ * d ^ (2 : ℤ) * c = d ^ (-2 : ℤ) → (∃ f : P → K, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set K) ∧ ((f a = c ∧ f b = d) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h))) := hH4.2
  -- 2. instantiate K := S, k := i, c := u, d := v in line 1, from H5, H8, H9, H10, H11
  have s2 : ∃ f : P → S, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set S) ∧ ((f a = u ∧ f b = v) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h)) := by exact (s1 S inferInstance u (Set.mem_univ _) v (Set.mem_univ _) ⟨hH10, hH11⟩)
  -- 3. obtain f from line 2
  obtain ⟨f, s3a, ⟨⟨s3b, s3c⟩, s3d⟩⟩ := s2
  set! q : P → ℤ → ℤ := fun g : P => j (f g) with hD2
  -- 4. proof
  have s4 : ∀ g ∈ (Set.univ : Set P), q g = j (f g) := by
    intro g hK1
    -- 4.1. D2, from K1
    simp (disch := omega) only [hD2]
  -- 5. proof
  have s5 : ∀ g ∈ (Set.univ : Set P), q g ∈ LeanBridges.Functions.permutations (Set.univ : Set ℤ) := by
    intro g hK2
    -- 5.1. mun:function-value x := g, from K2
    have s5_1 : f g ∈ (Set.univ : Set S) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := (Set.univ : Set P)) (E := (Set.univ : Set S)) (f := f) (x := g) (Set.mem_univ _) (Set.mapsTo_univ _ _))
    -- 5.2. mun:function-value f := j, x := f(g), from 5.1
    have s5_2 : j (f g) ∈ LeanBridges.Functions.permutations (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := (Set.univ : Set S)) (E := LeanBridges.Functions.permutations (Set.univ : Set ℤ)) (f := j) (x := f g) (Set.mem_univ _) hH6)
    -- 5.3. instantiate g := g in line 4, from K2
    have s5_3 : q g = j (f g) := by exact (s4 g (Set.mem_univ _))
    -- 5.4. substitute j(f(g)) = q(g) (line 5.3) into line 5.2
    exact Eq.subst (motive := (fun t : ℤ → ℤ => t ∈ LeanBridges.Functions.permutations (Set.univ : Set ℤ))) s5_3.symm s5_2
  -- 6. mun:function-into, from 5
  have s6 : Set.MapsTo q (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := q) (X := (Set.univ : Set P)) (Y := LeanBridges.Functions.permutations (Set.univ : Set ℤ)) s5)
  -- 7. proof
  have s7 : ∀ g ∈ (Set.univ : Set P), ∀ x : ℤ, (q g) x = (j (f g)) x := by
    intro g hK3
    intro x
    -- 7.1. instantiate g := g in line 4, from K3
    have s7_1 : q g = j (f g) := by exact (s4 g (Set.mem_univ _))
    -- 7.2. substitute line 7.1
    have r1884_1 : Set.MapsTo q (Set.univ : Set P) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) := by exact s6
    exact congrArg (fun t : ℤ → ℤ => t x) s7_1
  -- 8. proof
  have s8 : ∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), ∀ x : ℤ, (q (g * h)) x = (q g) ((q h) x) := by
    intro g hK5
    intro h hK6
    intro x
    -- 8.1. axi:group-closed a := g, b := h, from K5, K6
    have s8_1 : g * h ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := P) (a := g) (b := h) (Set.mem_univ _) (Set.mem_univ _))
    -- 8.2. mun:function-value x := g, from K5
    have s8_2 : f g ∈ (Set.univ : Set S) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := (Set.univ : Set P)) (E := (Set.univ : Set S)) (f := f) (x := g) (Set.mem_univ _) (Set.mapsTo_univ _ _))
    -- 8.3. mun:function-value x := h, from K6
    have s8_3 : f h ∈ (Set.univ : Set S) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := (Set.univ : Set P)) (E := (Set.univ : Set S)) (f := f) (x := h) (Set.mem_univ _) (Set.mapsTo_univ _ _))
    -- 8.4. instantiate g := g, h := h in line 3, from K5, K6
    have s8_4 : f (g * h) = f g * f h := by exact (s3d g (Set.mem_univ _) h (Set.mem_univ _))
    -- 8.5. lem:permutation-as-a-function S := P, j := q, g := h, from K6, 6
    have s8_5 : Set.MapsTo (q h) (Set.univ : Set ℤ) (Set.univ : Set ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.PermutationAsAFunction.permutation_as_a_function (S := (Set.univ : Set P)) (j := q) s6 (g := h) (Set.mem_univ _))
    -- 8.6. mun:function-value f := q(h), from 8.5
    -- 8.7. instantiate g := f(g), h := f(h), x := x in H7, from 8.2, 8.3
    have s8_7 : (j (f g * f h)) x = (j (f g)) ((j (f h)) x) := by exact (hH7 (f g) (Set.mem_univ _) (f h) (Set.mem_univ _) x)
    -- 8.8. substitute f(g)·f(h) = f(g·h) (line 8.4) into line 8.7
    have s8_8 : (j (f (g * h))) x = (j (f g)) ((j (f h)) x) := Eq.subst (motive := (fun t : S => (j t) x = (j (f g)) ((j (f h)) x))) s8_4.symm s8_7
    -- 8.9. instantiate g := h, x := x in line 7, from K6
    have s8_9 : (q h) x = (j (f h)) x := by exact (s7 h (Set.mem_univ _) x)
    -- 8.10. calculation
    calc (q (g * h)) x = (j (f (g * h))) x := by exact (s7 (g * h) (Set.mem_univ _) x)
      _ = (j (f g)) ((j (f h)) x) := s8_8
      _ = (j (f g)) ((q h) x) := congrArg (fun t : ℤ => (j (f g)) t) s8_9.symm
      _ = (q g) ((q h) x) := by exact (s7 g (Set.mem_univ _) ((q h) x)).symm
  -- 9. proof
  have s9 : ∀ x : ℤ, (q a) x = (j u) x := by
    intro x
    -- 9.1. instantiate g := a, x := x in line 7, from H2
    have s9_1 : (q a) x = (j (f a)) x := by exact (s7 a (Set.mem_univ _) x)
    -- 9.2. substitute f(a) = u (line 3) into line 9.1
    exact Eq.subst (motive := (fun t : S => (q a) x = (j t) x)) s3b s9_1
  -- 10. proof
  have s10 : ∀ x : ℤ, (q b) x = (j v) x := by
    intro x
    -- 10.1. instantiate g := b, x := x in line 7, from H3
    have s10_1 : (q b) x = (j (f b)) x := by exact (s7 b (Set.mem_univ _) x)
    -- 10.2. substitute f(b) = v (line 3) into line 10.1
    exact Eq.subst (motive := (fun t : S => (q b) x = (j t) x)) s3c s10_1
  -- 11. exhibit, from 6, 8, 9, 10
  exact ⟨q, s6, ⟨⟨s8, s9⟩, s10⟩⟩

end Parley.Proofs.Annals.UnitConjecture.CarriedToTheIntegers
