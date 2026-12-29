module

public import Groups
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
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Annals.UnitConjecture.ATimesAShortOne
public import Parley.Proofs.Annals.UnitConjecture.PastTheSquares
public import Parley.Proofs.Annals.UnitConjecture.SquaresTimesAForm

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.ATimesAForm

lemma a_times_a_form {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) (hH4 : b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) (hH5 : a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) (g : G) (hH6 : g ∈ (Set.univ : Set G)) (hH7 : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), g = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n) :
    (∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), a * g = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n) := by
  -- 1. obtain p, q, r, s, t from H7
  obtain ⟨p, q, r, s, s1a, t, s1b, s1c⟩ := hH7
  -- 2. lem:past-the-squares i := p, j := q, k := r, from H2, H3, H4, H5
  have s2a : a * (a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r)) = a ^ (2 * p) * b ^ (-(2 * q)) * (a * b) ^ (-(2 * r)) * a := by exact (Parley.Proofs.Annals.UnitConjecture.PastTheSquares.past_the_squares (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5 (i := p) (j := q) (k := r)).1
  have s2b : b * (a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r)) = a ^ (-(2 * p)) * b ^ (2 * q) * (a * b) ^ (-(2 * r)) * b := by exact (Parley.Proofs.Annals.UnitConjecture.PastTheSquares.past_the_squares (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5 (i := p) (j := q) (k := r)).2
  -- 3. lem:a-times-a-short-one, from H2, H3, 1
  have s3 : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), a * a ^ s * b ^ t = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n := by exact (Parley.Proofs.Annals.UnitConjecture.ATimesAShortOne.a_times_a_short_one (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) (s := s) s1a (t := t) s1b)
  -- 4. mun:power-closed g := a, n := s, from H2
  have s4 : a ^ s ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := a) (Set.mem_univ _) (n := s))
  -- 5. mun:power-closed g := b, from H3
  have s5 : b ^ t ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := b) (Set.mem_univ _) (n := t))
  -- 6. axi:group-closed b := a^s, from H2, 4
  have s6 : a * a ^ s ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := a) (b := a ^ s) (Set.mem_univ _) (Set.mem_univ _))
  -- 7. axi:group-closed a := a·a^s, b := b^t, from 5, 6
  have s7 : a * a ^ s * b ^ t ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := a * a ^ s) (b := b ^ t) (Set.mem_univ _) (Set.mem_univ _))
  -- 8. lem:squares-times-a-form g := a·a^s·b^t, q := −q, r := −r, from H2, H3, H4, H5, 3, 7
  have s8 : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), a ^ (2 * p) * b ^ (2 * -q) * (a * b) ^ (2 * -r) * (a * a ^ s * b ^ t) = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n := by exact (Parley.Proofs.Annals.UnitConjecture.SquaresTimesAForm.squares_times_a_form (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5 (g := a * a ^ s * b ^ t) (Set.mem_univ _) (p := p) (q := -q) (r := -r) s3)
  -- 9. calculation
  have s9 : a * g = a ^ (2 * p) * b ^ (2 * -q) * (a * b) ^ (2 * -r) * (a * a ^ s * b ^ t) := by
    calc a * g = a * (a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r) * a ^ s * b ^ t) := congrArg (fun u : G => a * u) s1c
      _ = a ^ (2 * p) * b ^ (2 * -q) * (a * b) ^ (2 * -r) * (a * a ^ s * b ^ t) := LeanBridges.Groups.multiplied_equation (1 : G) (a ^ s * b ^ t) s2a (by group_words) (by group_words)
  -- 10. substitute a^(2p)·b^(2·(−q))·(a·b)^(2·(−r))·(a·a^s·b^t) = a·g (line 9) into line 8
  exact Eq.subst (motive := (fun u : G => ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), u = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n)) s9.symm s8

end Parley.Proofs.Annals.UnitConjecture.ATimesAForm
