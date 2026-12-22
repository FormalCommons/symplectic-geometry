/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators

/-!
# Products over a smaller finite set of indices

For finite sets `A ⊆ B` and a function `f` on the elements of `B`, the product of `f` over the
elements of `A`, seen in `B`, equals its product over all of `B` when `f` is `1` at the elements
of `B` outside `A` (`Finset.prod_coe_sort_of_subset`, with the additive form
`Finset.sum_coe_sort_of_subset`). Unlike `Finset.prod_subset`, the factor is defined only on the
elements of `B`, not on the ambient type, as are families indexed by a finite set of data. The
proof applies Mathlib's `Fintype.prod_of_injective` to the inclusion of `A` in `B`.
-/

public section

namespace Finset

variable {ι M : Type*} [CommMonoid M]

/-- For `A ⊆ B` and `f` on the elements of `B` with `f i = 1` whenever `i ∉ A`, the product of
`f` over the elements of `A`, seen in `B`, is the product of `f` over `B`. -/
@[to_additive /-- For `A ⊆ B` and `f` on the elements of `B` with `f i = 0` whenever `i ∉ A`, the
sum of `f` over the elements of `A`, seen in `B`, is the sum of `f` over `B`. -/]
theorem prod_coe_sort_of_subset {A B : Finset ι} (h : A ⊆ B) {f : B → M}
    (hf : ∀ i : B, i.val ∉ A → f i = 1) : ∏ i : A, f ⟨i, h i.property⟩ = ∏ i : B, f i :=
  Fintype.prod_of_injective (fun i : A ↦ (⟨i, h i.property⟩ : B))
    (fun _ _ hij ↦ Subtype.ext (congrArg Subtype.val hij :)) _ _
    (fun i hi ↦ hf i fun hiA ↦ hi ⟨⟨i, hiA⟩, rfl⟩) fun _ ↦ rfl

end Finset

end
