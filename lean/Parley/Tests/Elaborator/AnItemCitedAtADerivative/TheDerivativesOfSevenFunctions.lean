module

public import Functions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives

/-! Written from tests/elaborator/an-item-cited-at-a-derivative.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnItemCitedAtADerivative.TheDerivativesOfSevenFunctions

theorem the_derivatives_of_seven_functions (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH4 : Set.MapsTo h D (Set.univ : Set ℝ)) (p : ℝ → ℝ) (hH5 : Set.MapsTo p D (Set.univ : Set ℝ)) (q : ℝ → ℝ) (hH6 : Set.MapsTo q D (Set.univ : Set ℝ)) (r : ℝ → ℝ) (hH7 : Set.MapsTo r D (Set.univ : Set ℝ)) (s : ℝ → ℝ) (hH8 : Set.MapsTo s D (Set.univ : Set ℝ)) :
    LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 f (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2 D ∧ LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 : ℤ)).1 g (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 : ℤ)).2 D ∧ LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative h D (0 : ℤ)).1 h (Parley.Items.Stdlib.Derivatives.nthDerivative h D (0 : ℤ)).2 D ∧ LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative p D (0 : ℤ)).1 p (Parley.Items.Stdlib.Derivatives.nthDerivative p D (0 : ℤ)).2 D ∧ LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative q D (0 : ℤ)).1 q (Parley.Items.Stdlib.Derivatives.nthDerivative q D (0 : ℤ)).2 D ∧ LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative r D (0 : ℤ)).1 r (Parley.Items.Stdlib.Derivatives.nthDerivative r D (0 : ℤ)).2 D ∧ LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative s D (0 : ℤ)).1 s (Parley.Items.Stdlib.Derivatives.nthDerivative s D (0 : ℤ)).2 D := by
  -- 1. def:nth-derivative
  have s1 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 f (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2 D := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f D), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f D)) t⟩
  -- 2. def:nth-derivative
  have s2 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 : ℤ)).1 g (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 : ℤ)).2 D := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 g D), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 g D)) t⟩
  -- 3. def:nth-derivative
  have s3 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative h D (0 : ℤ)).1 h (Parley.Items.Stdlib.Derivatives.nthDerivative h D (0 : ℤ)).2 D := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 h D), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 h D)) t⟩
  -- 4. def:nth-derivative
  have s4 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative p D (0 : ℤ)).1 p (Parley.Items.Stdlib.Derivatives.nthDerivative p D (0 : ℤ)).2 D := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 p D), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 p D)) t⟩
  -- 5. def:nth-derivative
  have s5 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative q D (0 : ℤ)).1 q (Parley.Items.Stdlib.Derivatives.nthDerivative q D (0 : ℤ)).2 D := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 q D), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 q D)) t⟩
  -- 6. def:nth-derivative
  have s6 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative r D (0 : ℤ)).1 r (Parley.Items.Stdlib.Derivatives.nthDerivative r D (0 : ℤ)).2 D := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 r D), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 r D)) t⟩
  -- 7. def:nth-derivative
  have s7 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative s D (0 : ℤ)).1 s (Parley.Items.Stdlib.Derivatives.nthDerivative s D (0 : ℤ)).2 D := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 s D), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 s D)) t⟩
  -- 8. join 1, 2, 3, 4, 5, 6, 7
  have s8a : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 f (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2 D := s1
  have s8b : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 : ℤ)).1 g (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 : ℤ)).2 D := s2
  have s8c : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative h D (0 : ℤ)).1 h (Parley.Items.Stdlib.Derivatives.nthDerivative h D (0 : ℤ)).2 D := s3
  have s8d : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative p D (0 : ℤ)).1 p (Parley.Items.Stdlib.Derivatives.nthDerivative p D (0 : ℤ)).2 D := s4
  have s8e : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative q D (0 : ℤ)).1 q (Parley.Items.Stdlib.Derivatives.nthDerivative q D (0 : ℤ)).2 D := s5
  have s8f : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative r D (0 : ℤ)).1 r (Parley.Items.Stdlib.Derivatives.nthDerivative r D (0 : ℤ)).2 D := s6
  have s8g : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative s D (0 : ℤ)).1 s (Parley.Items.Stdlib.Derivatives.nthDerivative s D (0 : ℤ)).2 D := s7
  exact ⟨s8a, s8b, s8c, s8d, s8e, s8f, s8g⟩

end Parley.Tests.Elaborator.AnItemCitedAtADerivative.TheDerivativesOfSevenFunctions
