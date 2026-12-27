module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/hammack/cube-congruent-mod-three.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.CubeCongruentModThree.ResidueModThree

lemma residue_mod_three (r : ℤ) (hH1 : 0 ≤ r) (hH2 : r < 3) :
    ((r = 0 ∨ r = 1) ∨ r = 2) := by
  -- 1. mun:range-from-bounds, from H2
  have s1 : r ∈ Finset.Icc (0 : ℤ) (3 - 1 : ℤ) := by exact (Parley.Items.Stdlib.Sums.mun_range_from_bounds (m := (3 : ℤ)) (by norm_num) (x := r) hH1 hH2)
  -- 2. inspection, from 1
  (have hyp := s1; norm_num [Finset.mem_Icc, Set.mem_Icc] at hyp; norm_cast at hyp; omega)

end Parley.Proofs.Hammack.CubeCongruentModThree.ResidueModThree
