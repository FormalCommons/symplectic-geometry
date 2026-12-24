/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.UpperLower.Basic
import TauCeti.Data.Finset.Basic

/-!
# Functions determined by their products over upper sets

On a finite linear order, a function to a cancellative commutative monoid is determined by its
products over the upper sets (`Finset.eq_of_forall_isUpperSet_prod_eq`, with the additive form
`Finset.eq_of_forall_isUpperSet_sum_eq`): its value at `v` is recovered by cancelling the product
over the elements strictly above `v` from the product over the elements above `v`. The splitting
of the second set is Tau Ceti's `Finset.filter_le_eq_insert_filter_lt`, for the ranking
`OrderDual.toDual`.
-/

public section

namespace Finset

variable {ι M : Type*} [LinearOrder ι] [Finite ι] [CommMonoid M] [IsRightCancelMul M]

/-- On a finite linear order, two functions whose products agree over every upper set are
equal. -/
@[to_additive /-- On a finite linear order, two functions whose sums agree over every upper set
are equal. -/]
theorem eq_of_forall_isUpperSet_prod_eq {f g : ι → M}
    (h : ∀ s : Finset ι, IsUpperSet (s : Set ι) → ∏ u ∈ s, f u = ∏ u ∈ s, g u) : f = g := by
  classical
  have := Fintype.ofFinite ι
  funext v
  have hle : IsUpperSet (({u | v ≤ u} : Finset ι) : Set ι) := fun _ _ hab ha => by
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    exact ha.trans hab
  have hlt : IsUpperSet (({u | v < u} : Finset ι) : Set ι) := fun _ _ hab ha => by
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    exact ha.trans_le hab
  -- The elements above `v` are `v` and the elements strictly above it.
  have hs : ({u | v ≤ u} : Finset ι) = insert v ({u | v < u} : Finset ι) :=
    filter_le_eq_insert_filter_lt (o := OrderDual.toDual) OrderDual.toDual.injective v
  have := h _ hle
  rwa [hs, prod_insert (by simp), prod_insert (by simp), h _ hlt, mul_left_inj] at this

end Finset

end
