module

public import Batteries.Classes.RatCast
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/hammack/rational-times-irrational.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.RationalTimesIrrational.RationalTimesIrrational

theorem rational_times_irrational (a : ℝ) (b : ℝ) (hH3 : ∃ m : ℚ, (m : ℝ) = a) (hH4 : Irrational (a * b)) :
    Irrational b := by
  -- the theorem. contradiction
  have hG : ¬ (∃ m : ℚ, (m : ℝ) = b) := by
    intro hS
    -- 1. obtain p, q: def:rational x := a, from H3
    obtain ⟨p, q, s1a, s1b⟩ := ((Parley.Items.Stdlib.Numbers.def_rational (x := a))).mp hH3
    -- 2. obtain r, s: def:rational x := b, from S
    obtain ⟨r, s, s2a, s2b⟩ := ((Parley.Items.Stdlib.Numbers.def_rational (x := b))).mp hS
    -- 3. calculation
    have s3 : a * b = (p : ℝ) * (r : ℝ) / ((q : ℝ) * (s : ℝ)) := by
      calc a * b = (p : ℝ) / (q : ℝ) * b := congrArg (fun t : ℝ => t * b) s1b
        _ = (p : ℝ) / (q : ℝ) * ((r : ℝ) / (s : ℝ)) := congrArg (fun t : ℝ => (p : ℝ) / (q : ℝ) * t) s2b
        _ = (p : ℝ) * (r : ℝ) / ((q : ℝ) * (s : ℝ)) := by have hz1 : (q : ℝ) ≠ 0 := (by positivity); have hz2 : (s : ℝ) ≠ 0 := (by positivity); field
    -- 4. def:rational x := a·b, from 3
    have s4 : ∃ m : ℚ, (m : ℝ) = a * b := ((Parley.Items.Stdlib.Numbers.def_rational (x := a * b))).mpr ⟨p * r, q * s, mul_pos (s1a) (s2a), by (have h := s3; push_cast at h ⊢; exact h)⟩
    -- 5. def:irrational x := a·b, from H4
    have s5 : ¬ (∃ m : ℚ, (m : ℝ) = a * b) := by exact (((Parley.Items.Stdlib.Numbers.def_irrational (x := a * b))).mp hH4).2
    -- 6. restate 5
    have s6 : ¬ (∃ m : ℚ, (m : ℝ) = a * b) := by exact s5
    exact s6 s4
  -- the suffices line. def:irrational x := b, from G
  exact ((Parley.Items.Stdlib.Numbers.def_irrational (x := b))).mpr ⟨by trivial, hG⟩

end Parley.Proofs.Hammack.RationalTimesIrrational.RationalTimesIrrational
