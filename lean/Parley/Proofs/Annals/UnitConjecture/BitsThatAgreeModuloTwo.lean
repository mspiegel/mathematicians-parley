module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Annals.UnitConjecture.HalfAndRemainder

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.BitsThatAgreeModuloTwo

lemma bits_that_agree_modulo_two (c : ℤ) (hH1 : c ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (d : ℤ) (hH2 : d ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (z : ℤ) (hH3 : z ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (hH4 : z = 0) (hH5 : c ≡ d + z [ZMOD (2 : ℤ)]) :
    c = d := by
  -- 1. def:congruent-mod, from H5
  have s1 : (2 : ℤ) ∣ c - (d + z) := by exact ((Parley.Items.Stdlib.Divisibility.def_congruent_mod (n := (2 : ℤ)) (a := c) (b := d + z))).mp hH5
  -- 2. obtain m: def:divides, from 1
  obtain ⟨m, s2⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (2 : ℤ)) (n := c - (d + z)))).mp s1
  -- 3. algebra, from H4, 2
  have s3 : 2 * 0 + c = 2 * m + d := by linear_combination hH4 + s2
  -- 4. lem:half-and-remainder i := 0, p := m, s := c, u := d, from H1, H2, 3
  have s4a : 0 = m := by exact (Parley.Proofs.Annals.UnitConjecture.HalfAndRemainder.half_and_remainder (i := (0 : ℤ)) (p := m) (s := c) hH1 (u := d) hH2 s3).1
  have s4b : c = d := by exact (Parley.Proofs.Annals.UnitConjecture.HalfAndRemainder.half_and_remainder (i := (0 : ℤ)) (p := m) (s := c) hH1 (u := d) hH2 s3).2
  -- 5. restate 4
  exact s4b

end Parley.Proofs.Annals.UnitConjecture.BitsThatAgreeModuloTwo
