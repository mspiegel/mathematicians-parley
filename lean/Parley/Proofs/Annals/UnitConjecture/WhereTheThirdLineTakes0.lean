module

public import Functions
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Annals.UnitConjecture.IdentityMovesNothing
public import Parley.Proofs.Annals.UnitConjecture.TheThirdLine

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.WhereTheThirdLineTakes0

lemma where_the_third_line_takes_0 {G : Type*} [Group G] (F : G → ℤ → ℤ) (hH2 : Set.MapsTo F (Set.univ : Set G) (LeanBridges.Functions.permutations (Set.univ : Set ℤ))) (hH3 : ∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) (a : G) (hH4 : a ∈ (Set.univ : Set G)) (b : G) (hH5 : b ∈ (Set.univ : Set G)) (hH6 : ∀ x : ℤ, (F a) x = -x) (hH7 : ∀ x : ℤ, (F b) x = -(x + 1)) (i : ℤ) (j : ℤ) (k : ℤ) (s : ℤ) (hH11 : s ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (t : ℤ) (hH12 : t ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) :
    (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s * b ^ t)) 0 = 2 * k - t * (1 - 2 * s) := by
  -- 1. lem:identity-moves-nothing, from H3
  have s1 : ∀ x : ℤ, (F (1 : G)) x = x := by exact (Parley.Proofs.Annals.UnitConjecture.IdentityMovesNothing.identity_moves_nothing (G := G) (F := F) hH2 hH3)
  -- 2. lem:the-third-line, from H3, H4, H5, H6, H7
  have s2 : ∀ x : ℤ, (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k))) x = x + 2 * k := by exact (Parley.Proofs.Annals.UnitConjecture.TheThirdLine.the_third_line (G := G) (F := F) hH2 hH3 (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH6 hH7 (i := i) (j := j) (k := k))
  -- 3. inspection, from H11
  have s3 : s = 0 ∨ s = 1 := by (have hyp := hH11; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyp; tauto)
  -- 4. inspection, from H12
  have s4 : t = 0 ∨ t = 1 := by (have hyp := hH12; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyp; tauto)
  -- 5. proof
  have s5 : ∀ x : ℤ, (F (a ^ s)) x = x * (1 - 2 * s) := by
    intro x
    -- 5.1. cases, from 3
    rcases s3 with hC1 | hC2
    · skip
      -- 5.1.1. mun:power-zero, from H4
      have s5_1_1 : a ^ (0 : ℤ) = (1 : G) := by exact (Parley.Items.Stdlib.Groups.mun_power_zero (G := G) (g := a) (Set.mem_univ _))
      -- 5.1.2. calculation
      calc (F (a ^ s)) x = (F (a ^ (0 : ℤ))) x := by (have hyp := congrArg (fun u : ℤ => (F (a ^ u)) x) hC1; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = (F (1 : G)) x := congrArg (fun u : G => (F u) x) s5_1_1
        _ = x := by exact (s1 x)
        _ = x * (1 - 2 * s) := by linear_combination (2 * x) * hC1
    · skip
      -- 5.1.3. mun:power-one, from H4
      have s5_1_3 : a ^ (1 : ℤ) = a := by exact (Parley.Items.Stdlib.Groups.mun_power_one (G := G) (g := a) (Set.mem_univ _))
      -- 5.1.4. calculation
      calc (F (a ^ s)) x = (F (a ^ (1 : ℤ))) x := by (have hyp := congrArg (fun u : ℤ => (F (a ^ u)) x) hC2; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = (F a) x := congrArg (fun u : G => (F u) x) s5_1_3
        _ = -x := by exact (hH6 x)
        _ = x * (1 - 2 * s) := by linear_combination (2 * x) * hC2
  -- 6. cases, from 4
  have s6 : (F (b ^ t)) 0 = -t := by
    rcases s4 with hC3 | hC4
    · skip
      -- 6.1. mun:power-zero, from H5
      have s6_1 : b ^ (0 : ℤ) = (1 : G) := by exact (Parley.Items.Stdlib.Groups.mun_power_zero (G := G) (g := b) (Set.mem_univ _))
      -- 6.2. calculation
      calc (F (b ^ t)) 0 = (F (b ^ (0 : ℤ))) 0 := by (have hyp := congrArg (fun u : ℤ => (F (b ^ u)) 0) hC3; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = (F (1 : G)) 0 := congrArg (fun u : G => (F u) 0) s6_1
        _ = 0 := by exact (s1 (0 : ℤ))
        _ = -t := by linear_combination hC3
    · skip
      -- 6.3. mun:power-one, from H5
      have s6_3 : b ^ (1 : ℤ) = b := by exact (Parley.Items.Stdlib.Groups.mun_power_one (G := G) (g := b) (Set.mem_univ _))
      -- 6.4. calculation
      calc (F (b ^ t)) 0 = (F (b ^ (1 : ℤ))) 0 := by (have hyp := congrArg (fun u : ℤ => (F (b ^ u)) 0) hC4; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = (F b) 0 := congrArg (fun u : G => (F u) 0) s6_3
        _ = -(0 + 1) := by exact (hH7 (0 : ℤ))
        _ = -t := by
            refine (show -(0 + 1) = -t ↔ -1 = -t by simp only [zero_add]).mpr ?_
            linear_combination hC4
  -- 7. mun:power-closed g := a, n := 2i, from H4
  have s7 : a ^ (2 * i) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := a) (Set.mem_univ _) (n := 2 * i))
  -- 8. mun:power-closed g := b, n := 2j, from H5
  have s8 : b ^ (2 * j) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := b) (Set.mem_univ _) (n := 2 * j))
  -- 9. axi:group-closed, from H4, H5
  have s9 : a * b ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := a) (b := b) (Set.mem_univ _) (Set.mem_univ _))
  -- 10. mun:power-closed g := a·b, n := 2k, from 9
  have s10 : (a * b) ^ (2 * k) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := a * b) (Set.mem_univ _) (n := 2 * k))
  -- 11. axi:group-closed a := a^(2i), b := b^(2j), from 7, 8
  have s11 : a ^ (2 * i) * b ^ (2 * j) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := a ^ (2 * i)) (b := b ^ (2 * j)) (Set.mem_univ _) (Set.mem_univ _))
  -- 12. axi:group-closed a := a^(2i)·b^(2j), b := (a·b)^(2k), from 10, 11
  have s12 : a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := a ^ (2 * i) * b ^ (2 * j)) (b := (a * b) ^ (2 * k)) (Set.mem_univ _) (Set.mem_univ _))
  -- 13. mun:power-closed g := a, n := s, from H4
  have s13 : a ^ s ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := a) (Set.mem_univ _) (n := s))
  -- 14. mun:power-closed g := b, n := t, from H5
  have s14 : b ^ t ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := b) (Set.mem_univ _) (n := t))
  -- 15. axi:group-closed a := a^(2i)·b^(2j)·(a·b)^(2k), b := a^s, from 12, 13
  have s15 : a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k)) (b := a ^ s) (Set.mem_univ _) (Set.mem_univ _))
  -- 16. instantiate x := −t in line 5
  have s16 : (F (a ^ s)) (-t) = -t * (1 - 2 * s) := by exact (s5 (-t))
  -- 17. calculation
  calc (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s * b ^ t)) 0 = (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s)) ((F (b ^ t)) 0) := by exact (hH3 (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s) (Set.mem_univ _) (b ^ t) (Set.mem_univ _) (0 : ℤ))
    _ = (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s)) (-t) := congrArg (fun u : ℤ => (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s)) u) s6
    _ = (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k))) ((F (a ^ s)) (-t)) := by exact (hH3 (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k)) (Set.mem_univ _) (a ^ s) (Set.mem_univ _) (-t))
    _ = (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k))) (-t * (1 - 2 * s)) := congrArg (fun u : ℤ => (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k))) u) s16
    _ = -t * (1 - 2 * s) + 2 * k := by exact (s2 (-t * (1 - 2 * s)))
    _ = 2 * k - t * (1 - 2 * s) := by ring1

end Parley.Proofs.Annals.UnitConjecture.WhereTheThirdLineTakes0
