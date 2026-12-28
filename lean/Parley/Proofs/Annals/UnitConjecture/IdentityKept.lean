module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Int.ModEq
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.IdentityKept

lemma identity_kept {G : Type*} [Group G] {K : Type*} [Group K] (f : G → K) (hH3 : Set.MapsTo f (Set.univ : Set G) (Set.univ : Set K)) (hH4 : ∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), f (g * h) = f g * f h) :
    f (1 : G) = (1 : K) := by
  -- 1. axi:group-identity-closed
  have s1 : (1 : G) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_identity_closed (G := G))
  -- 2. axi:group-identity-closed
  have s2 : (1 : K) ∈ (Set.univ : Set K) := by exact (Parley.Items.Stdlib.Groups.axi_group_identity_closed (G := K))
  -- 3. instantiate g := e, h := e in H4, from 1
  have s3 : f ((1 : G) * (1 : G)) = f (1 : G) * f (1 : G) := by exact (hH4 (1 : G) (Set.mem_univ _) (1 : G) (Set.mem_univ _))
  -- 4. axi:group-identity a := e, from 1
  have s4 : (1 : G) * (1 : G) = (1 : G) := by exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := G) (a := (1 : G)) (Set.mem_univ _))
  -- 5. calculation
  have s5 : f (1 : G) * f (1 : G) = f (1 : G) * (1 : K) := by
    calc f (1 : G) * f (1 : G) = f ((1 : G) * (1 : G)) := s3.symm
      _ = f (1 : G) := congrArg (fun t : G => f t) s4
      _ = f (1 : G) * (1 : K) := by exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := K) (a := f (1 : G)) (Set.mem_univ _)).symm
  -- 6. thm:group-cancel G := K, a := f(e), b := i, g := f(e), from H3, 1, 2, 5
  exact (Parley.Items.Stdlib.Groups.thm_group_cancel (G := K) (a := f (1 : G)) (b := (1 : K)) (g := f (1 : G)) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) s5)

end Parley.Proofs.Annals.UnitConjecture.IdentityKept
