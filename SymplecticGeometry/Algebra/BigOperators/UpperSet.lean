/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.UpperLower.Basic
import TauCeti.Algebra.BigOperators.Finset.PartialSum

/-!
# Functions determined by their sums over upper sets

On a finite partial order, a function to an additive commutative group is determined by its sums
over the upper sets (`Finset.eq_of_forall_isUpperSet_sum_eq`). This is Tau Ceti's
`TauCeti.eq_zero_of_forall_sum_Iic_eq_zero`, read on the order dual and applied to the difference
of the two functions: the upper sets used are the intervals `Ici v`.
-/

public section

namespace Finset

variable {ι G : Type*} [PartialOrder ι] [Finite ι] [AddCommGroup G]

/-- On a finite partial order, two functions whose sums agree over every upper set are equal. -/
theorem eq_of_forall_isUpperSet_sum_eq {f g : ι → G}
    (h : ∀ s : Finset ι, IsUpperSet (s : Set ι) → ∑ u ∈ s, f u = ∑ u ∈ s, g u) : f = g := by
  classical
  have := Fintype.ofFinite ι
  let _ := LocallyFiniteOrderTop.ofIci' ι (fun a => {b | a ≤ b}) (by simp)
  have := TauCeti.eq_zero_of_forall_sum_Iic_eq_zero (ι := ιᵒᵈ)
    (y := fun u => f u.ofDual - g u.ofDual) fun k => by
      rw [sum_sub_distrib, sub_eq_zero]
      exact h (Ici k.ofDual) (by simpa using IsUpperSet.Ici k.ofDual)
  exact funext fun v => sub_eq_zero.1 (congrFun this (OrderDual.toDual v))

end Finset

end
