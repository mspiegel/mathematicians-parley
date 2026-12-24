module

public import Functions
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.FunctionAmongTheFunctions

lemma function_among_the_functions {α : Type*} [Nonempty α] (A : Set α) (w : α → α) (hH2 : Set.MapsTo w A A) :
    Set.MapsTo w A A := by
  -- 1. mun:subset-self
  have s1 : LeanBridges.Functions.functions_from A A ⊆ LeanBridges.Functions.functions_from A A := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := LeanBridges.Functions.functions_from A A))
  -- 2. def:subset, from 1
  have s2 : ∀ f : α → α, Set.MapsTo f A A → Set.MapsTo f A A := by
    have hI : ∀ t : α → α, Set.MapsTo t A A → Set.MapsTo t A A := by reads_functions (((Parley.Items.Stdlib.Sets.def_subset (X := LeanBridges.Functions.functions_from A A) (Y := LeanBridges.Functions.functions_from A A))).mp s1)
    exact hI
  -- 3. instantiate f := w in line 2, from H2
  exact (s2 w hH2)

end Parley.Proofs.Wiedijk.Derangements.FunctionAmongTheFunctions
