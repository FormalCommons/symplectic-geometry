/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Order embeddings on the elements below a point

An order embedding `f : J ↪o I` with `f b = b'`, whose range contains every element below `b'`,
restricts to an order isomorphism `OrderEmbedding.iioOrderIso` from `Set.Iio b` to `Set.Iio b'`.
Unlike Mathlib's `PrincipalSeg.orderIsoIio`, this asks only that the range contain the elements
below `b'`, not that it be downward closed.
-/

public section

namespace OrderEmbedding

variable {J I : Type*} [PartialOrder J] [PartialOrder I] (f : J ↪o I) {b : J} {b' : I}
  (hb : f b = b') (hf : ∀ i < b', ∃ j, f j = i)

/-- An order embedding `f : J ↪o I` with `f b = b'`, whose range contains every element below
`b'`, restricts to an order isomorphism from the elements below `b` to the elements below
`b'`. -/
noncomputable def iioOrderIso : Set.Iio b ≃o Set.Iio b' :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun j ↦ ⟨f j, hb ▸ f.lt_iff_lt.2 j.property⟩)
      fun _ _ ↦ f.le_iff_le)
    fun i ↦ by
      obtain ⟨j, hj⟩ := hf i i.property
      exact ⟨⟨j, f.lt_iff_lt.1 (hb ▸ hj ▸ i.property)⟩, Subtype.ext hj⟩

@[simp]
lemma iioOrderIso_apply (j : Set.Iio b) :
    f.iioOrderIso hb hf j = ⟨f j, hb ▸ f.lt_iff_lt.2 j.property⟩ :=
  (rfl)

lemma coe_iioOrderIso_apply (j : Set.Iio b) : (f.iioOrderIso hb hf j : I) = f j :=
  (rfl)

end OrderEmbedding

end
