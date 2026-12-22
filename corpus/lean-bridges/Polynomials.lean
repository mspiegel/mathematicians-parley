module

public import Mathlib.Tactic.Ring
public import Lean.Elab.MutualDef
public import Lean.Parser.Command
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.LinearAlgebra.Complex.Module
public import Factorials

/-!
# Polynomials

A page's polynomial is a function finitely many coefficients give at every
complex number, which the build writes out. `given_by_coefficients` says
that is a function a Mathlib polynomial gives, over ℂ or over ℤ as its
coefficients are. Its degree is set.mm's `deg`, of the one polynomial over
ℂ that gives it. Each item is said in Lean as the build writes it.
-/

public section

namespace LeanBridges.Polynomials

/-- A sum over the integers 0 to N − 1 is one over the naturals below N. -/
theorem sum_Icc_zero_toNat {M : Type*} [AddCommMonoid M] (f : ℤ → M) (N : ℤ) :
    (∑ k ∈ Finset.Icc (0 : ℤ) (N - 1), f k) = ∑ m ∈ Finset.range N.toNat, f m := by
  refine Finset.sum_nbij' (fun k => k.toNat) (fun m => (m : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro m _; simp
  · intro k hk; simp only [Finset.mem_Icc] at hk; rw [Int.toNat_of_nonneg hk.1]

open Polynomial in
/-- F is what the coefficients a(0), …, a(n) in K give at every complex
number exactly when some Mathlib polynomial over K gives F. -/
theorem given_by_coefficients {K : Type*} [CommRing K] [Algebra K ℂ] (F : ℂ → ℂ) :
    (∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → K, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set K) ∧
      (∀ z : ℂ, F z = ∑ k ∈ Finset.Icc (0 : ℤ) n, (algebraMap K ℂ (a k) * z ^ k.toNat)))) ↔
    ∃ P : K[X], ∀ x, F x = aeval x P := by
  constructor
  · rintro ⟨n, -, a, -, h⟩
    refine ⟨∑ m ∈ Finset.range (n + 1).toNat, C (a m) * X ^ m, fun x => ?_⟩
    have e := sum_Icc_zero_toNat (fun j => algebraMap K ℂ (a j) * x ^ j.toNat) (n + 1)
    rw [add_sub_cancel_right] at e
    rw [h, e]
    simp [map_sum]
  · rintro ⟨P, h⟩
    refine ⟨P.natDegree, by positivity, fun k => P.coeff k.toNat, Set.mapsTo_univ _ _, fun x => ?_⟩
    have e := sum_Icc_zero_toNat
      (fun j => algebraMap K ℂ (P.coeff j.toNat) * x ^ j.toNat) ((P.natDegree : ℤ) + 1)
    rw [add_sub_cancel_right] at e
    rw [h, e, aeval_eq_sum_range]
    have hN : ((P.natDegree : ℤ) + 1).toNat = P.natDegree + 1 := by omega
    rw [hN]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def, Int.toNat_natCast]

/-- The polynomial functions with complex coefficients, set.mm's `Poly ℂ`:
each is a function from ℂ to ℂ that some Mathlib polynomial gives by
evaluation. -/
@[expose] def polynomials : Set (ℂ → ℂ) :=
  {f | ∃ P : Polynomial ℂ, ∀ x, f x = P.eval x}

/-- "F is a polynomial", as the build writes it out. -/
theorem complex_coefficients (F : ℂ → ℂ) :
    (∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℂ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℂ) ∧
      (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * z ^ k.toNat : ℂ))))) ↔ F ∈ polynomials :=
  given_by_coefficients F

/-- `thm:stdlib/polynomials/remainder`: dividing by x − a leaves p(a), from
Mathlib's division by the monic x − a. -/
theorem remainder (p : ℂ → ℂ)
    (h1 : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℂ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℂ) ∧
      (∀ z : ℂ, p z = (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * z ^ k.toNat : ℂ)))))
    (a : ℂ) :
    ∃ q : ℂ → ℂ, Set.MapsTo q (Set.univ : Set ℂ) (Set.univ : Set ℂ) ∧
      ((∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℂ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℂ) ∧
      (∀ z : ℂ, q z = (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * z ^ k.toNat : ℂ))))) ∧
      (∀ x : ℂ, p x = (x - a) * q x + p a)) := by
  obtain ⟨P, hP⟩ := (complex_coefficients p).mp h1
  refine ⟨fun x => (P /ₘ (Polynomial.X - Polynomial.C a)).eval x, Set.mapsTo_univ _ _,
    (complex_coefficients _).mpr ⟨_, fun _ => rfl⟩, fun x => ?_⟩
  have h := Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
  rw [hP x, hP a]
  conv_lhs => rw [← h]
  simp [Polynomial.eval_add, Polynomial.eval_mul]
  ring

section Integer

open Polynomial

/-- The polynomial functions with integer coefficients, set.mm's `Poly ℤ`:
each is a function from ℂ to ℂ that some polynomial over ℤ gives. -/
@[expose] def integerPolynomials : Set (ℂ → ℂ) :=
  {f | ∃ P : Polynomial ℤ, ∀ x, f x = aeval x P}

/-- "F is a polynomial with integer coefficients", as the build writes it
out. -/
theorem integer_coefficients (F : ℂ → ℂ) :
    (∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧
      (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ))))) ↔ F ∈ integerPolynomials :=
  given_by_coefficients F

open Classical in
/-- The degree of a function, set.mm's `deg`: of the polynomial over ℂ that
gives it, which is one as ℂ is infinite, and 0 where none does. -/
@[expose] noncomputable def degree (f : ℂ → ℂ) : ℕ :=
  if h : ∃ P : Polynomial ℂ, ∀ x, f x = P.eval x then (Classical.choose h).natDegree else 0

theorem aeval_eq_eval_map (P : Polynomial ℤ) (x : ℂ) :
    aeval x P = (P.map (Int.castRingHom ℂ)).eval x := by
  rw [aeval_def, eval_map]; rfl

/-- The degree of the function a polynomial over ℤ gives is that
polynomial's. -/
theorem degree_of {f : ℂ → ℂ} {P : Polynomial ℤ} (hf : ∀ x, f x = aeval x P) :
    degree f = P.natDegree := by
  have h : ∃ Q : Polynomial ℂ, ∀ x, f x = Q.eval x :=
    ⟨P.map (Int.castRingHom ℂ), fun x => by rw [hf, aeval_eq_eval_map]⟩
  unfold degree
  rw [dite_eq_left h]
  have e : Classical.choose h = P.map (Int.castRingHom ℂ) :=
    Polynomial.funext fun x => by rw [← Classical.choose_spec h x, hf, aeval_eq_eval_map]
  rw [e, natDegree_map_eq_of_injective (RingHom.injective_int _)]

/-- At a real, a polynomial over ℤ takes the value of the same polynomial
over ℝ. -/
theorem aeval_real (P : Polynomial ℤ) (x : ℝ) :
    aeval (x : ℂ) P = (((P.map (Int.castRingHom ℝ)).eval x : ℝ) : ℂ) := by
  have h := Polynomial.aeval_algebraMap_apply ℂ x P
  rw [eval_map, ← algebraMap_int_eq, ← aeval_def]
  exact h

/-- `mun:stdlib/polynomials/integer-polynomial-real`. -/
theorem integer_polynomial_real (F : ℂ → ℂ)
    (h1 : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧
      (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ))))) (x : ℝ) :
    ∃ m : ℝ, (m : ℂ) = F x := by
  obtain ⟨P, hP⟩ := (integer_coefficients F).mp h1
  exact ⟨_, (hP x ▸ aeval_real P x).symm⟩

/-- `thm:stdlib/polynomials/integer-polynomial-at-a-fraction`: each term
a·(p/q)^k times q^deg(F) is the integer a·p^k·q^(deg(F) − k). -/
theorem integer_polynomial_at_a_fraction (F : ℂ → ℂ)
    (h1 : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧
      (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ)))))
    (p q : ℤ) (hq : 0 < q) :
    ∃ m : ℤ, (m : ℂ) = (q : ℂ) ^ degree F * F ((p : ℂ) / q) := by
  obtain ⟨P, hP⟩ := (integer_coefficients F).mp h1
  rw [degree_of hP, hP]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * p ^ i * q ^ (P.natDegree - i), ?_⟩
  rw [aeval_eq_sum_range, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Algebra.smul_def, div_pow]
  simp only [algebraMap_int_eq, eq_intCast]
  field_simp
  rw [mul_assoc (_ * _), ← pow_add, Nat.sub_add_cancel hi]

/-- `thm:stdlib/polynomials/roots-isolated`: a polynomial of positive
degree has finitely many roots, so one root has a neighbourhood with no
other. -/
theorem roots_isolated (F : ℂ → ℂ)
    (h1 : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧
      (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ))))) (hdeg : 0 < degree F)
    (α : ℝ) : ∃ δ : ℝ, δ > 0 ∧ ∀ r : ℝ, (|α - r| ≤ δ ∧ F r = 0) → r = α := by
  obtain ⟨P, hP⟩ := (integer_coefficients F).mp h1
  rw [degree_of hP] at hdeg
  have hP0 : P.map (Int.castRingHom ℝ) ≠ 0 := by
    intro h
    rw [Polynomial.map_eq_zero_iff (RingHom.injective_int _)] at h
    simp [h] at hdeg
  set Q := P.map (Int.castRingHom ℝ)
  have hroot : ∀ r : ℝ, F r = 0 → Q.IsRoot r := by
    intro r hr
    have : ((Q.eval r : ℝ) : ℂ) = F r := by rw [hP, aeval_real]
    rw [hr] at this
    exact_mod_cast this
  set S := (Q.roots.toFinset.erase α)
  by_cases hS : S.Nonempty
  · refine ⟨(S.image fun r => |α - r|).min' (hS.image _) / 2, ?_, ?_⟩
    · have : 0 < (S.image fun r => |α - r|).min' (hS.image _) := by
        rw [Finset.lt_min'_iff]
        intro y hy
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hr).symm)
      linarith
    · rintro r ⟨hd, hr⟩
      by_contra hne
      have hrS : r ∈ S := Finset.mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr
        ((mem_roots hP0).mpr (hroot r hr))⟩
      have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem (fun r => |α - r|) hrS)
      have hpos : 0 < |α - r| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
      linarith
  · refine ⟨1, one_pos, ?_⟩
    rintro r ⟨-, hr⟩
    by_contra hne
    exact hS ⟨r, Finset.mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr
      ((mem_roots hP0).mpr (hroot r hr))⟩⟩

/-- `thm:stdlib/polynomials/algebraic-root`: an algebraic number is a root
of a polynomial over ℤ other than 0, which has a root, so is of positive
degree. -/
theorem algebraic_root (α : ℂ) (h : IsAlgebraic ℤ α) :
    ∃ F : ℂ → ℂ, (∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧
      (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ))))) ∧
      0 < degree F ∧ F α = 0 := by
  obtain ⟨P, hP0, hPα⟩ := h
  refine ⟨fun x => aeval x P, (integer_coefficients _).mpr ⟨P, fun _ => rfl⟩, ?_, hPα⟩
  rw [degree_of (fun _ => rfl)]
  by_contra hd
  push Not at hd
  rw [Nat.le_zero, natDegree_eq_zero] at hd
  obtain ⟨c, rfl⟩ := hd
  have : (c : ℂ) = 0 := by simpa using hPα
  have hc : c = 0 := by exact_mod_cast this
  exact hP0 (by rw [hc, map_zero])

end Integer

/-- `def:stdlib/polynomials/B`: the page's recursion for the Bernoulli
polynomials, from Mathlib's `bernoulli_eq_sub_sum`, (n + 1)·Bₙ = (n + 1)·xⁿ −
Σ(k < n) C(n + 1, k)·Bₖ, divided by n + 1, as C(n + 1, k)·(n + 1 − k) =
C(n, k)·(n + 1). -/
theorem B (n : ℤ) (h1 : 0 ≤ n) (x : ℂ) :
    Polynomial.aeval x (Polynomial.bernoulli n.toNat) = x ^ n.toNat - (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), ((LeanBridges.Counting.choose n k : ℂ) * (Polynomial.aeval x (Polynomial.bernoulli k.toNat) / ((n : ℂ) - (k : ℂ) + 1)) : ℂ)) := by
  lift n to ℕ using h1
  have key := congrArg (Polynomial.aeval x) (Polynomial.bernoulli_eq_sub_sum n)
  simp only [nsmul_eq_mul, map_sub, map_sum, map_mul, map_natCast, map_pow,
    Polynomial.aeval_X] at key
  have hsum : (∑ k ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1), ((LeanBridges.Counting.choose n k : ℂ) * (Polynomial.aeval x (Polynomial.bernoulli k.toNat) / (((n : ℤ) : ℂ) - (k : ℂ) + 1)) : ℂ))
      = ∑ k ∈ Finset.range n, (((n + 1).choose k : ℂ) / ((n : ℂ) + 1)) * Polynomial.aeval x (Polynomial.bernoulli k) := by
    refine Finset.sum_nbij' (fun k : ℤ => k.toNat) (fun k : ℕ => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Int.toNat_of_nonneg hk.1]
    · intro k _; simp
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk.1
      have hm : m < n := by omega
      simp only [LeanBridges.Counting.choose_natCast, Int.toNat_natCast, Int.cast_natCast]
      have hc : ((n + 1).choose m : ℂ) * ((n : ℂ) + 1 - m) = (n.choose m : ℂ) * ((n : ℂ) + 1) := by
        have := Nat.choose_mul_succ_eq n m
        have h' : ((n + 1 - m : ℕ) : ℂ) = (n : ℂ) + 1 - m := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [← h']; exact_mod_cast this.symm
      have hz1 : (n : ℂ) + 1 ≠ 0 := by norm_cast
      have hz2 : (n : ℂ) - (m : ℂ) + 1 ≠ 0 := by
        have : ((n - m + 1 : ℕ) : ℂ) ≠ 0 := by norm_cast
        rw [Nat.cast_add, Nat.cast_sub (by omega)] at this; simpa using this
      rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_div_iff hz2 hz1]
      linear_combination (-(Polynomial.aeval x (Polynomial.bernoulli m))) * hc
  rw [Int.toNat_natCast, hsum]
  have hz1 : (n : ℂ) + 1 ≠ 0 := by norm_cast
  apply mul_left_cancel₀ hz1
  rw [mul_sub, Finset.mul_sum]
  push_cast at key
  rw [key]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

open Polynomial in
/-- `thm:stdlib/polynomials/coefficients-of-equal-polynomials`: each sum is
a Mathlib polynomial evaluated at t, the two equal at every t, so equal
(`Polynomial.funext`), and a(k) and b(k) are their coefficients of t^k. -/
theorem coefficients_of_equal_polynomials {K : Type*} [CommRing K] [IsDomain K]
    [CharZero K] (a b : ℤ → K) (d : ℤ) (_h1 : 0 ≤ d)
    (h2 : ∀ t : K, (∑ j ∈ Finset.Icc (0 : ℤ) d, a j * t ^ j.toNat)
      = (∑ j ∈ Finset.Icc (0 : ℤ) d, b j * t ^ j.toNat))
    (k : ℤ) (h3 : k ∈ Finset.Icc (0 : ℤ) d) : a k = b k := by
  rw [Finset.mem_Icc] at h3
  -- The polynomial whose coefficient of t^m is c(m).
  let P : (ℤ → K) → K[X] := fun c =>
    ∑ m ∈ Finset.range (d + 1).toNat, C (c m) * Polynomial.X ^ m
  have hP : ∀ c : ℤ → K, ∀ t : K,
      (P c).eval t = ∑ j ∈ Finset.Icc (0 : ℤ) d, c j * t ^ j.toNat := by
    intro c t
    have e := sum_Icc_zero_toNat (fun j => c j * t ^ j.toNat) (d + 1)
    rw [add_sub_cancel_right] at e
    rw [e]
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Int.toNat_natCast]
  have hc : ∀ c : ℤ → K, (P c).coeff k.toNat = c k := by
    intro c
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k.toNat]
    · simp [Int.toNat_of_nonneg h3.1]
    · intro m _ hm; simp [Ne.symm hm]
    · intro hk; exfalso; apply hk; simp; omega
  have hPQ : P a = P b := Polynomial.funext fun t => by rw [hP, hP, h2]
  rw [← hc a, ← hc b, hPQ]

end LeanBridges.Polynomials
