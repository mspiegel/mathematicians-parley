module

public import Groups
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Proofs.Annals.UnitConjecture
public import Parley.Items.Stdlib.Groups
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Annals.UnitConjecture.ATimesAForm
public import Parley.Proofs.Annals.UnitConjecture.BTimesAForm
public import Parley.Proofs.Annals.UnitConjecture.SquaresTimesAForm

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.NormalForm

lemma normal_form.{u} {P : Type u} [Group P] (a : P) (hH2 : a ∈ (Set.univ : Set P)) (b : P) (hH3 : b ∈ (Set.univ : Set P)) (hH4 : ((((a ∈ (Set.univ : Set P) ∧ b ∈ (Set.univ : Set P)) ∧ b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) ∧ a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) ∧ (∀ H ∈ 𝒫 (Set.univ : Set P), (LeanBridges.Groups.IsSubgroup H ∧ a ∈ H) ∧ b ∈ H → H = (Set.univ : Set P))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), v⁻¹ * u ^ (2 : ℤ) * v = u ^ (-2 : ℤ) ∧ u⁻¹ * v ^ (2 : ℤ) * u = v ^ (-2 : ℤ) → (∃ f : P → K, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set K) ∧ ((f a = u ∧ f b = v) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h))))) (g : P) (hH5 : g ∈ (Set.univ : Set P)) :
    (∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), g = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n) := by
  -- 1. D1, from H4
  have s1a : b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ) := hH4.1.1.1.2
  have s1b : a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ) := hH4.1.1.2
  have s1c : ∀ H ∈ 𝒫 (Set.univ : Set P), (LeanBridges.Groups.IsSubgroup H ∧ a ∈ H) ∧ b ∈ H → H = (Set.univ : Set P) := hH4.1.2
  set! N : Set P := {h ∈ (Set.univ : Set P) | ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n} with hD2
  set! S : Set P := {x ∈ (Set.univ : Set P) | ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N} with hD3
  -- 2. proof
  have s2 : ∀ h ∈ N, h ∈ (Set.univ : Set P) := by
    intro h hK1
    -- 2.1. def:set-builder u := h, from D2, K1
    exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun h : P => ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n)) (X := (Set.univ : Set P)) (u := h))).mp hK1).1
  -- 3. proof
  have s3 : ∀ h ∈ N, a * h ∈ N ∧ a⁻¹ * h ∈ N := by
    intro h hK2
    -- 3.1. def:set-builder u := h, from D2, K2
    have s3_1a : h ∈ (Set.univ : Set P) := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun h : P => ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n)) (X := (Set.univ : Set P)) (u := h))).mp hK2).1
    have s3_1b : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n := by
      have hI : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun h : P => ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n)) (X := (Set.univ : Set P)) (u := h))).mp hK2).2)
      exact hI
    -- 3.2. axi:group-closed b := h, from H2, 3.1
    have s3_2 : a * h ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := P) (a := a) (b := h) (Set.mem_univ _) (Set.mem_univ _))
    -- 3.3. lem:a-times-a-form g := h, from H2, H3, 1, 3.1
    have s3_3 : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), a * h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n := by exact (Parley.Proofs.Annals.UnitConjecture.ATimesAForm.a_times_a_form (G := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s1a s1b (g := h) (Set.mem_univ _) s3_1b)
    -- 3.4. def:set-builder u := a·h, from D2, 3.2, 3.3
    have s3_4 : a * h ∈ N := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun h : P => ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n)) (X := (Set.univ : Set P)) (u := a * h))).mpr ⟨Set.mem_univ _, s3_3⟩
    -- 3.5. lem:squares-times-a-form g := a·h, p := −1, q := 0, r := 0, from H2, H3, 1, 3.2, 3.3
    have s3_5 : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), a ^ (2 * -1 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * (a * h) = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n := by exact (Parley.Proofs.Annals.UnitConjecture.SquaresTimesAForm.squares_times_a_form (G := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s1a s1b (g := a * h) (Set.mem_univ _) (p := (-1 : ℤ)) (q := (0 : ℤ)) (r := (0 : ℤ)) s3_3)
    -- 3.6. group algebra, from 3.1
    have s3_6 : a ^ (2 * -1 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * (a * h) = a⁻¹ * h := by group_words
    -- 3.7. substitute a^(2·(−1))·b^(2·0)·(a·b)^(2·0)·(a·h) = a⁻¹·h (line 3.6) into line 3.5
    have s3_7 : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), a⁻¹ * h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n := Eq.subst (motive := (fun t : P => ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), t = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n)) s3_6 s3_5
    -- 3.8. axi:group-inverse-closed, from H2
    have s3_8 : a⁻¹ ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := P) (a := a) (Set.mem_univ _))
    -- 3.9. axi:group-closed a := a⁻¹, b := h, from 3.1, 3.8
    have s3_9 : a⁻¹ * h ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := P) (a := a⁻¹) (b := h) (Set.mem_univ _) (Set.mem_univ _))
    -- 3.10. def:set-builder u := a⁻¹·h, from D2, 3.7, 3.9
    have s3_10 : a⁻¹ * h ∈ N := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun h : P => ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n)) (X := (Set.univ : Set P)) (u := a⁻¹ * h))).mpr ⟨Set.mem_univ _, s3_7⟩
    -- 3.11. join 3.4, 3.10
    exact ⟨s3_4, s3_10⟩
  -- 4. def:set-builder u := a, from D3, H2, 3
  have s4 : a ∈ S := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : P => ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N)) (X := (Set.univ : Set P)) (u := a))).mpr ⟨Set.mem_univ _, s3⟩
  -- 5. proof
  have s5 : ∀ h ∈ N, b * h ∈ N ∧ b⁻¹ * h ∈ N := by
    intro h hK3
    -- 5.1. def:set-builder u := h, from D2, K3
    have s5_1a : h ∈ (Set.univ : Set P) := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun h : P => ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n)) (X := (Set.univ : Set P)) (u := h))).mp hK3).1
    have s5_1b : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n := by
      have hI : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun h : P => ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n)) (X := (Set.univ : Set P)) (u := h))).mp hK3).2)
      exact hI
    -- 5.2. axi:group-closed a := b, b := h, from H3, 5.1
    have s5_2 : b * h ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := P) (a := b) (b := h) (Set.mem_univ _) (Set.mem_univ _))
    -- 5.3. lem:b-times-a-form g := h, from H2, H3, 1, 5.1
    have s5_3 : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), b * h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n := by exact (Parley.Proofs.Annals.UnitConjecture.BTimesAForm.b_times_a_form (G := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s1a s1b (g := h) (Set.mem_univ _) s5_1b)
    -- 5.4. def:set-builder u := b·h, from D2, 5.2, 5.3
    have s5_4 : b * h ∈ N := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun h : P => ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n)) (X := (Set.univ : Set P)) (u := b * h))).mpr ⟨Set.mem_univ _, s5_3⟩
    -- 5.5. lem:squares-times-a-form g := b·h, p := 0, q := −1, r := 0, from H2, H3, 1, 5.2, 5.3
    have s5_5 : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), a ^ (2 * 0 : ℤ) * b ^ (2 * -1 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * (b * h) = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n := by exact (Parley.Proofs.Annals.UnitConjecture.SquaresTimesAForm.squares_times_a_form (G := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) s1a s1b (g := b * h) (Set.mem_univ _) (p := (0 : ℤ)) (q := (-1 : ℤ)) (r := (0 : ℤ)) s5_3)
    -- 5.6. group algebra, from 5.1
    have s5_6 : a ^ (2 * 0 : ℤ) * b ^ (2 * -1 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * (b * h) = b⁻¹ * h := by group_words
    -- 5.7. substitute a^(2·0)·b^(2·(−1))·(a·b)^(2·0)·(b·h) = b⁻¹·h (line 5.6) into line 5.5
    have s5_7 : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), b⁻¹ * h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n := Eq.subst (motive := (fun t : P => ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), t = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n)) s5_6 s5_5
    -- 5.8. axi:group-inverse-closed a := b, from H3
    have s5_8 : b⁻¹ ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := P) (a := b) (Set.mem_univ _))
    -- 5.9. axi:group-closed a := b⁻¹, b := h, from 5.1, 5.8
    have s5_9 : b⁻¹ * h ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := P) (a := b⁻¹) (b := h) (Set.mem_univ _) (Set.mem_univ _))
    -- 5.10. def:set-builder u := b⁻¹·h, from D2, 5.7, 5.9
    have s5_10 : b⁻¹ * h ∈ N := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun h : P => ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n)) (X := (Set.univ : Set P)) (u := b⁻¹ * h))).mpr ⟨Set.mem_univ _, s5_7⟩
    -- 5.11. join 5.4, 5.10
    exact ⟨s5_4, s5_10⟩
  -- 6. def:set-builder u := b, from D3, H3, 5
  have s6 : b ∈ S := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : P => ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N)) (X := (Set.univ : Set P)) (u := b))).mpr ⟨Set.mem_univ _, s5⟩
  -- 7. mun:set-builder-subset, from D3
  have s7 : S ⊆ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun x : P => ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N)) (X := (Set.univ : Set P)))
  -- 8. axi:group-identity-closed
  have s8 : (1 : P) ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.axi_group_identity_closed (G := P))
  -- 9. proof
  have s9 : ∀ h ∈ N, (1 : P) * h ∈ N ∧ (1 : P)⁻¹ * h ∈ N := by
    intro h hK4
    -- 9.1. instantiate h := h in line 2, from K4
    have s9_1 : h ∈ (Set.univ : Set P) := by exact (s2 h hK4)
    -- 9.2. group algebra, from 9.1
    have s9_2 : (1 : P) * h = h := by group_words
    -- 9.3. group algebra, from 9.1
    have s9_3 : (1 : P)⁻¹ * h = h := by group_words
    -- 9.4. substitute h = e·h (line 9.2) into K4
    have s9_4 : (1 : P) * h ∈ N := Eq.subst (motive := (fun t : P => t ∈ N)) s9_2.symm hK4
    -- 9.5. substitute h = e⁻¹·h (line 9.3) into K4
    have s9_5 : (1 : P)⁻¹ * h ∈ N := Eq.subst (motive := (fun t : P => t ∈ N)) s9_3.symm hK4
    -- 9.6. join 9.4, 9.5
    exact ⟨s9_4, s9_5⟩
  -- 10. def:set-builder u := e, from D3, 8, 9
  have s10 : (1 : P) ∈ S := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : P => ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N)) (X := (Set.univ : Set P)) (u := (1 : P)))).mpr ⟨Set.mem_univ _, s9⟩
  -- 11. proof
  have s11 : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    intro x hK5
    intro y hK6
    -- 11.1. def:set-builder u := x, from D3, K5
    have s11_1a : x ∈ (Set.univ : Set P) := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : P => ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N)) (X := (Set.univ : Set P)) (u := x))).mp hK5).1
    have s11_1b : ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N := by
      have hI : ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : P => ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N)) (X := (Set.univ : Set P)) (u := x))).mp hK5).2)
      exact hI
    -- 11.2. def:set-builder u := y, from D3, K6
    have s11_2a : y ∈ (Set.univ : Set P) := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : P => ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N)) (X := (Set.univ : Set P)) (u := y))).mp hK6).1
    have s11_2b : ∀ h ∈ N, y * h ∈ N ∧ y⁻¹ * h ∈ N := by
      have hI : ∀ h ∈ N, y * h ∈ N ∧ y⁻¹ * h ∈ N := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : P => ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N)) (X := (Set.univ : Set P)) (u := y))).mp hK6).2)
      exact hI
    -- 11.3. axi:group-closed a := x, b := y, from 11.1, 11.2
    have s11_3 : x * y ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := P) (a := x) (b := y) (Set.mem_univ _) (Set.mem_univ _))
    -- 11.4. proof
    have s11_4 : ∀ h ∈ N, x * y * h ∈ N ∧ (x * y)⁻¹ * h ∈ N := by
      intro h hK7
      -- 11.4.1. instantiate h := h in line 2, from K7
      have s11_4_1 : h ∈ (Set.univ : Set P) := by exact (s2 h hK7)
      -- 11.4.2. instantiate h := h in line 11.2, from K7
      have s11_4_2 : y * h ∈ N ∧ y⁻¹ * h ∈ N := by exact (s11_2b h hK7)
      -- 11.4.3. instantiate h := h in line 11.1, from K7
      have s11_4_3 : x * h ∈ N ∧ x⁻¹ * h ∈ N := by exact (s11_1b h hK7)
      -- 11.4.4. instantiate h := y·h in line 11.1, from 11.4.2
      have s11_4_4 : x * (y * h) ∈ N ∧ x⁻¹ * (y * h) ∈ N := by exact (s11_1b (y * h) s11_4_2.1)
      -- 11.4.5. instantiate h := x⁻¹·h in line 11.2, from 11.4.3
      have s11_4_5 : y * (x⁻¹ * h) ∈ N ∧ y⁻¹ * (x⁻¹ * h) ∈ N := by exact (s11_2b (x⁻¹ * h) s11_4_3.2)
      -- 11.4.6. group algebra, from 11.1, 11.2, 11.4.1
      have s11_4_6 : x * (y * h) = x * y * h := by group_words
      -- 11.4.7. group algebra, from 11.1, 11.2, 11.4.1
      have s11_4_7 : y⁻¹ * (x⁻¹ * h) = (x * y)⁻¹ * h := by group_words
      -- 11.4.8. substitute x·(y·h) = x·y·h (line 11.4.6) into line 11.4.4
      have s11_4_8 : x * y * h ∈ N := Eq.subst (motive := (fun t : P => t ∈ N)) s11_4_6 s11_4_4.1
      -- 11.4.9. substitute y⁻¹·(x⁻¹·h) = (x·y)⁻¹·h (line 11.4.7) into line 11.4.5
      have s11_4_9 : (x * y)⁻¹ * h ∈ N := Eq.subst (motive := (fun t : P => t ∈ N)) s11_4_7 s11_4_5.2
      -- 11.4.10. join 11.4.8, 11.4.9
      exact ⟨s11_4_8, s11_4_9⟩
    -- 11.5. def:set-builder u := x·y, from D3, 11.3, 11.4
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : P => ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N)) (X := (Set.univ : Set P)) (u := x * y))).mpr ⟨Set.mem_univ _, s11_4⟩
  -- 12. proof
  have s12 : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hK8
    -- 12.1. def:set-builder u := x, from D3, K8
    have s12_1a : x ∈ (Set.univ : Set P) := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : P => ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N)) (X := (Set.univ : Set P)) (u := x))).mp hK8).1
    have s12_1b : ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N := by
      have hI : ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : P => ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N)) (X := (Set.univ : Set P)) (u := x))).mp hK8).2)
      exact hI
    -- 12.2. axi:group-inverse-closed a := x, from 12.1
    have s12_2 : x⁻¹ ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := P) (a := x) (Set.mem_univ _))
    -- 12.3. proof
    have s12_3 : ∀ h ∈ N, x⁻¹ * h ∈ N ∧ x⁻¹⁻¹ * h ∈ N := by
      intro h hK9
      -- 12.3.1. instantiate h := h in line 2, from K9
      have s12_3_1 : h ∈ (Set.univ : Set P) := by exact (s2 h hK9)
      -- 12.3.2. instantiate h := h in line 12.1, from K9
      have s12_3_2 : x * h ∈ N ∧ x⁻¹ * h ∈ N := by exact (s12_1b h hK9)
      -- 12.3.3. group algebra, from 12.1, 12.3.1
      have s12_3_3 : x * h = x⁻¹⁻¹ * h := by group_words
      -- 12.3.4. substitute x·h = (x⁻¹)⁻¹·h (line 12.3.3) into line 12.3.2
      have s12_3_4 : x⁻¹⁻¹ * h ∈ N ∧ x⁻¹ * h ∈ N := Eq.subst (motive := (fun t : P => t ∈ N ∧ x⁻¹ * h ∈ N)) s12_3_3 s12_3_2
      -- 12.3.5. restate 12.3.4
      exact ⟨s12_3_4.2, s12_3_4.1⟩
    -- 12.4. def:set-builder u := x⁻¹, from D3, 12.2, 12.3
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : P => ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N)) (X := (Set.univ : Set P)) (u := x⁻¹))).mpr ⟨Set.mem_univ _, s12_3⟩
  -- 13. thm:subgroup-from-its-laws H := S, from 7, 10, 11, 12
  have s13 : LeanBridges.Groups.IsSubgroup S := by exact (Parley.Items.Stdlib.Groups.thm_subgroup_from_its_laws (G := P) (H := S) s7 s10 s11 s12)
  -- 14. instantiate H := S in line 1, from 4, 6, 7, 13
  have s14 : S = (Set.univ : Set P) := by exact (s1c S s7 ⟨⟨s13, s4⟩, s6⟩)
  -- 15. substitute P = S (line 14) into H5
  have s15 : g ∈ S := Eq.subst (motive := (fun t : Set P => g ∈ t)) s14.symm hH5
  -- 16. inspection
  have s16 : (0 : ℤ) ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ) := by simp
  -- 17. group algebra
  have s17 : (1 : P) = a ^ (2 * 0 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ (0 : ℤ) := by group_words
  -- 18. exhibit, from 16, 17
  have s18 : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), (1 : P) = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n := ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), s16, (0 : ℤ), s16, s17⟩
  -- 19. def:set-builder u := e, from D2, 8, 18
  have s19 : (1 : P) ∈ N := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun h : P => ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n)) (X := (Set.univ : Set P)) (u := (1 : P)))).mpr ⟨Set.mem_univ _, s18⟩
  -- 20. def:set-builder u := g, from D3, 15
  have s20a : g ∈ (Set.univ : Set P) := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : P => ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N)) (X := (Set.univ : Set P)) (u := g))).mp s15).1
  have s20b : ∀ h ∈ N, g * h ∈ N ∧ g⁻¹ * h ∈ N := by
    have hI : ∀ h ∈ N, g * h ∈ N ∧ g⁻¹ * h ∈ N := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : P => ∀ h ∈ N, x * h ∈ N ∧ x⁻¹ * h ∈ N)) (X := (Set.univ : Set P)) (u := g))).mp s15).2)
    exact hI
  -- 21. instantiate h := e in line 20, from 19
  have s21 : g * (1 : P) ∈ N ∧ g⁻¹ * (1 : P) ∈ N := by exact (s20b (1 : P) s19)
  -- 22. group algebra
  have s22 : g * (1 : P) = g := by group_words
  -- 23. substitute g·e = g (line 22) into line 21
  have s23 : g ∈ N := Eq.subst (motive := (fun t : P => t ∈ N)) s22 s21.1
  -- 24. def:set-builder u := g, from D2, 23
  have hI : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), g = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun h : P => ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), h = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n)) (X := (Set.univ : Set P)) (u := g))).mp s23).2)
  exact hI

end Parley.Proofs.Annals.UnitConjecture.NormalForm
