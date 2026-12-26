module

public import Counting
public import Polynomials
public import Batteries.Logic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Hom
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Tactic.Lift
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.TypeStar

/-! Written from corpus/stdlib/polynomials.records by parley build lean. -/

public section

namespace Parley.Items.Stdlib.Polynomials

theorem thm_remainder (p : ℂ → ℂ) (h1 : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℂ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ z : ℂ, p z = (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * z ^ k.toNat : ℂ))))) (a : ℂ) :
    ∃ q : ℂ → ℂ, Set.MapsTo q (Set.univ : Set ℂ) (Set.univ : Set ℂ) ∧ ((∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℂ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ z : ℂ, q z = (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * z ^ k.toNat : ℂ))))) ∧ (∀ x : ℂ, p x = (x - a) * q x + p a)) :=
  LeanBridges.Polynomials.remainder p h1 a

theorem thm_coefficients_of_equal_polynomials {K : Type*} [CommRing K] [IsDomain K] [CharZero K] (a : ℤ → K) (b : ℤ → K) (d : ℤ) (h1 : 0 ≤ d) (h2 : ∀ t : K, (∑ j ∈ Finset.Icc (0 : ℤ) d, (a j * t ^ j.toNat : K)) = (∑ j ∈ Finset.Icc (0 : ℤ) d, (b j * t ^ j.toNat : K))) (k : ℤ) (h3 : k ∈ Finset.Icc (0 : ℤ) d) :
    a k = b k :=
  LeanBridges.Polynomials.coefficients_of_equal_polynomials a b d h1 h2 k h3

theorem thm_coefficients_of_equal_polynomials_complex {K : Type*} [CommRing K] [IsDomain K] [CharZero K] (a : ℤ → K) (b : ℤ → K) (d : ℤ) (h1 : 0 ≤ d) (h2 : ∀ t : K, (∑ j ∈ Finset.Icc (0 : ℤ) d, (a j * t ^ j.toNat : K)) = (∑ j ∈ Finset.Icc (0 : ℤ) d, (b j * t ^ j.toNat : K))) (k : ℤ) (h3 : k ∈ Finset.Icc (0 : ℤ) d) :
    a k = b k :=
  LeanBridges.Polynomials.coefficients_of_equal_polynomials a b d h1 h2 k h3

theorem def_B (n : ℤ) (h1 : 0 ≤ n) (x : ℂ) :
    Polynomial.aeval x (Polynomial.bernoulli n.toNat) = x ^ n.toNat - (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), ((LeanBridges.Counting.choose n k : ℂ) * (Polynomial.aeval x (Polynomial.bernoulli k.toNat) / ((n : ℂ) - (k : ℂ) + 1)) : ℂ)) :=
  LeanBridges.Polynomials.B n h1 x

theorem mun_bernoulli_complex (n : ℤ) (h1 : 0 ≤ n) (x : ℂ) :
    True :=
  by trivial

theorem thm_bernoulli_difference (n : ℤ) (h1 : 0 < n) (x : ℂ) :
    Polynomial.aeval (x + 1) (Polynomial.bernoulli n.toNat) - Polynomial.aeval x (Polynomial.bernoulli n.toNat) = (n : ℂ) * x ^ (n - 1) :=
  by lift n to ℕ using h1.le; simp only [Int.toNat_natCast]; have h := congr_arg (Polynomial.aeval x) (Polynomial.bernoulli_comp_one_add_X n); simp only [Polynomial.aeval_comp, map_add, nsmul_eq_mul, map_mul, map_natCast, map_pow, Polynomial.aeval_X, map_one] at h; push_cast; rw [add_comm x 1, h, (show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega), zpow_natCast]; ring

theorem thm_algebraic_root (α : ℂ) (h2 : IsAlgebraic ℤ α) :
    ∃ F : ℂ → ℂ, Set.MapsTo F (Set.univ : Set ℂ) (Set.univ : Set ℂ) ∧ (((∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧ (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ))))) ∧ 0 < (LeanBridges.Polynomials.degree F : ℤ)) ∧ F α = 0) :=
  by obtain ⟨F, hF, hd, hα⟩ := LeanBridges.Polynomials.algebraic_root α h2; exact ⟨F, Set.mapsTo_univ _ _, ⟨hF, by exact_mod_cast hd⟩, hα⟩

theorem def_transcendental (α : ℂ) :
    Transcendental ℤ α ↔ ¬ IsAlgebraic ℤ α :=
  by (aesop)

theorem thm_integer_polynomial_at_a_fraction (F : ℂ → ℂ) (h1 : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧ (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ))))) (p : ℤ) (q : ℤ) (h3 : 0 < q) :
    ∃ m : ℤ, (m : ℂ) = (q : ℂ) ^ LeanBridges.Polynomials.degree F * F ((p : ℂ) / (q : ℂ)) :=
  LeanBridges.Polynomials.integer_polynomial_at_a_fraction F h1 p q h3

theorem mun_integer_polynomial_real (F : ℂ → ℂ) (h1 : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧ (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ))))) (x : ℝ) :
    ∃ m : ℝ, (m : ℂ) = F (x : ℂ) :=
  LeanBridges.Polynomials.integer_polynomial_real F h1 x

theorem thm_roots_isolated (F : ℂ → ℂ) (h1 : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧ (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ))))) (N : ℤ) (h2 : 0 < N) (h3 : (LeanBridges.Polynomials.degree F : ℤ) = N) (α : ℝ) (h5 : F (α : ℂ) = 0) :
    ∃ δ : ℝ, δ > 0 ∧ (∀ r : ℝ, abs (α - r) ≤ δ ∧ F (r : ℂ) = 0 → r = α) :=
  LeanBridges.Polynomials.roots_isolated F h1 (by rw [← h3] at h2; exact_mod_cast h2) α

theorem def_polynomial (F : ℂ → ℂ) :
    (∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℂ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * z ^ k.toNat : ℂ))))) ↔ (∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℂ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * z ^ k.toNat : ℂ))))) :=
  Iff.rfl

theorem def_integer_polynomial (F : ℂ → ℂ) :
    (∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧ (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ))))) ↔ (∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧ (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ))))) :=
  Iff.rfl

end Parley.Items.Stdlib.Polynomials
