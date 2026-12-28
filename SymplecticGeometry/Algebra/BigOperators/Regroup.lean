/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Products regrouped by a level and a point

Let the elements `a` of a finite set `s` carry a level `i a` in a finite type and a point `r a`,
and let `Q j` be finite sets of points, one for each level. When the factor is `1` at every `a`
whose point is not in `Q (i a)`, the product over `s` is the product over the levels `j` and the
points `z ∈ Q j` of the products over the `a ∈ s` with level `j` at the point `z`
(`Finset.prod_eq_prod_prod_prod_filter_of_eq_one`, and its additive form
`Finset.sum_eq_sum_sum_sum_filter_of_eq_zero`). This is how quantities attached to finitely many
objects are gathered at the finitely many points of several levels where they concentrate.
-/

public section

namespace Finset

/-- **A product regrouped by a level and a point.** Let the elements `a ∈ s` have levels
`i a : ι`, in a finite type, and points `r a`, and let `Q j` be finite sets of points. If `G a = 1`
at every `a ∈ s` with `r a ∉ Q (i a)`, then the product of `G` over `s` is the product over the
levels `j` and the points `z ∈ Q j` of the products of `G` over the `a ∈ s` with `i a = j` and
`r a = z`. -/
@[to_additive /-- **A sum regrouped by a level and a point.** Let the elements `a ∈ s` have
levels `i a : ι`, in a finite type, and points `r a`, and let `Q j` be finite sets of points. If
`G a = 0` at every `a ∈ s` with `r a ∉ Q (i a)`, then the sum of `G` over `s` is the sum over the
levels `j` and the points `z ∈ Q j` of the sums of `G` over the `a ∈ s` with `i a = j` and
`r a = z`. -/]
theorem prod_eq_prod_prod_prod_filter_of_eq_one {α β γ ι : Type*} [CommMonoid β] [Fintype ι]
    [DecidableEq ι] [DecidableEq γ] (s : Finset α) (i : α → ι) (r : α → γ) (Q : ι → Finset γ)
    (G : α → β) (hG : ∀ a ∈ s, r a ∉ Q (i a) → G a = 1) :
    ∏ a ∈ s, G a = ∏ j, ∏ z ∈ Q j, ∏ a ∈ s with i a = j ∧ r a = z, G a := by
  rw [← prod_fiberwise s i G]
  refine prod_congr rfl fun j _ ↦ ?_
  simp_rw [← filter_filter, prod_fiberwise_eq_prod_filter]
  refine (prod_subset (filter_subset _ _) fun a ha haQ ↦ ?_).symm
  simp only [mem_filter] at ha haQ
  obtain ⟨ha, rfl⟩ := ha
  exact hG a ha fun h ↦ haQ ⟨⟨ha, rfl⟩, h⟩

end Finset
