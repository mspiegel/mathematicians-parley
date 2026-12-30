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
public import Parley.Proofs.Annals.UnitConjecture.MovedPast
public import Parley.Proofs.Annals.UnitConjecture.TurnedRound

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.PastTheSquares

lemma past_the_squares {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) (hH4 : b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) (hH5 : a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) (i : ℤ) (j : ℤ) (k : ℤ) :
    a * (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k)) = a ^ (2 * i) * b ^ (-(2 * j)) * (a * b) ^ (-(2 * k)) * a ∧ b * (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k)) = a ^ (-(2 * i)) * b ^ (2 * j) * (a * b) ^ (-(2 * k)) * b := by
  -- 1. lem:turned-round, from H2, H3, H4, H5
  have s1a : a * b ^ (2 : ℤ) = b ^ (-2 : ℤ) * a := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).1
  have s1b : b * a ^ (2 : ℤ) = a ^ (-2 : ℤ) * b := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).2.1
  have s1c : a * (a * b) ^ (2 : ℤ) = (a * b) ^ (-2 : ℤ) * a := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).2.2.1
  have s1d : b * (a * b) ^ (2 : ℤ) = (a * b) ^ (-2 : ℤ) * b := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).2.2.2
  -- 2. axi:group-closed, from H2, H3
  have s2 : a * b ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := a) (b := b) (Set.mem_univ _) (Set.mem_univ _))
  -- 3. mun:power-closed g := a, n := 2, from H2
  have s3 : a ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := a) (Set.mem_univ _) (n := (2 : ℤ)))
  -- 4. mun:power-closed g := a, n := −2, from H2
  have s4 : a ^ (-2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := a) (Set.mem_univ _) (n := (-2 : ℤ)))
  -- 5. mun:power-closed g := b, n := 2, from H3
  have s5 : b ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := b) (Set.mem_univ _) (n := (2 : ℤ)))
  -- 6. mun:power-closed g := b, n := −2, from H3
  have s6 : b ^ (-2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := b) (Set.mem_univ _) (n := (-2 : ℤ)))
  -- 7. mun:power-closed g := a·b, n := 2, from 2
  have s7 : (a * b) ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := a * b) (Set.mem_univ _) (n := (2 : ℤ)))
  -- 8. mun:power-closed g := a·b, n := −2, from 2
  have s8 : (a * b) ^ (-2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := a * b) (Set.mem_univ _) (n := (-2 : ℤ)))
  -- 9. lem:moved-past g := a, u := b², v := b⁻², n := j, from H2, 1, 5, 6
  have s9 : a * (b ^ (2 : ℤ)) ^ j = (b ^ (-2 : ℤ)) ^ j * a := by exact (Parley.Proofs.Annals.UnitConjecture.MovedPast.moved_past (G := G) (g := a) (Set.mem_univ _) (u := b ^ (2 : ℤ)) (Set.mem_univ _) (v := b ^ (-2 : ℤ)) (Set.mem_univ _) (n := j) s1a)
  -- 10. lem:moved-past g := a, u := (a·b)², v := (a·b)⁻², n := k, from H2, 1, 7, 8
  have s10 : a * ((a * b) ^ (2 : ℤ)) ^ k = ((a * b) ^ (-2 : ℤ)) ^ k * a := by exact (Parley.Proofs.Annals.UnitConjecture.MovedPast.moved_past (G := G) (g := a) (Set.mem_univ _) (u := (a * b) ^ (2 : ℤ)) (Set.mem_univ _) (v := (a * b) ^ (-2 : ℤ)) (Set.mem_univ _) (n := k) s1c)
  -- 11. lem:moved-past g := b, u := a², v := a⁻², n := i, from H3, 1, 3, 4
  have s11 : b * (a ^ (2 : ℤ)) ^ i = (a ^ (-2 : ℤ)) ^ i * b := by exact (Parley.Proofs.Annals.UnitConjecture.MovedPast.moved_past (G := G) (g := b) (Set.mem_univ _) (u := a ^ (2 : ℤ)) (Set.mem_univ _) (v := a ^ (-2 : ℤ)) (Set.mem_univ _) (n := i) s1b)
  -- 12. lem:moved-past g := b, u := (a·b)², v := (a·b)⁻², n := k, from H3, 1, 7, 8
  have s12 : b * ((a * b) ^ (2 : ℤ)) ^ k = ((a * b) ^ (-2 : ℤ)) ^ k * b := by exact (Parley.Proofs.Annals.UnitConjecture.MovedPast.moved_past (G := G) (g := b) (Set.mem_univ _) (u := (a * b) ^ (2 : ℤ)) (Set.mem_univ _) (v := (a * b) ^ (-2 : ℤ)) (Set.mem_univ _) (n := k) s1d)
  -- 13. calculation
  have s13 : a * (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k)) = a ^ (2 * i) * b ^ (-(2 * j)) * (a * b) ^ (-(2 * k)) * a := by
    calc a * (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k)) = a ^ (2 * i) * b ^ (-(2 * j)) * a * (a * b) ^ (2 * k) := LeanBridges.Groups.multiplied_equation (a ^ (2 * i)) ((a * b) ^ (2 * k)) s9 (by group_words) (by group_words)
      _ = a ^ (2 * i) * b ^ (-(2 * j)) * (a * b) ^ (-(2 * k)) * a := LeanBridges.Groups.multiplied_equation (a ^ (2 * i) * b ^ (-(2 * j))) (1 : G) s10 (by group_words) (by group_words)
  -- 14. calculation
  have s14 : b * (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k)) = a ^ (-(2 * i)) * b ^ (2 * j) * (a * b) ^ (-(2 * k)) * b := by
    calc b * (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k)) = a ^ (-(2 * i)) * b * b ^ (2 * j) * (a * b) ^ (2 * k) := LeanBridges.Groups.multiplied_equation (1 : G) (b ^ (2 * j) * (a * b) ^ (2 * k)) s11 (by group_words) (by group_words)
      _ = a ^ (-(2 * i)) * b ^ (2 * j) * (a * b) ^ (-(2 * k)) * b := LeanBridges.Groups.multiplied_equation (a ^ (-(2 * i)) * b ^ (2 * j)) (1 : G) s12 (by group_words) (by group_words)
  -- 15. join 13, 14
  have s15a : a * (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k)) = a ^ (2 * i) * b ^ (-(2 * j)) * (a * b) ^ (-(2 * k)) * a := s13
  have s15b : b * (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k)) = a ^ (-(2 * i)) * b ^ (2 * j) * (a * b) ^ (-(2 * k)) * b := s14
  exact ⟨s15a, s15b⟩

end Parley.Proofs.Annals.UnitConjecture.PastTheSquares
