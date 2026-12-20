/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Restrict
public import Mathlib.Order.Interval.Set.Defs

/-!
# Preimages under a map restricted to a preimage

Supplements to `Mathlib/Data/Set/Restrict.lean`: for `u ⊆ t`, the preimage of `u` under
`Set.restrictPreimage t f` is nonempty exactly when the preimage of `u` under `f` is
(`Set.nonempty_preimage_restrictPreimage_iff`), and in particular the fibre of
`t.restrictPreimage f` over a point `b` of `t` is nonempty exactly when the fibre of `f` over `b`
is (`Set.nonempty_preimage_restrictPreimage_singleton_iff`).

For a map `σ : M → S` to a preorder and a point `s` of `T : Set S`, if the closed stratum
`σ ⁻¹' Iic s` meets a set `B` only in `A`, then the closed stratum of `s` for
`T.restrictPreimage σ` meets `Subtype.val ⁻¹' B` only in `Subtype.val ⁻¹' A`
(`Set.restrictPreimage_Iic_inter_preimage_val_subset`). So a family `K : S → Set M` with
`σ ⁻¹' Iic s ∩ K t ⊆ K s` for `s < t` gives a family on `σ ⁻¹' T` with the same property
(`Set.restrictPreimage_Iic_inter_preimage_val_subset_of_lt`).
-/

public section

namespace Set

variable {α β : Type*} (t : Set β) {f : α → β}

/-- Restricting a map to the preimage of `t` does not change whether the preimage of a subset of
`t` is nonempty. -/
@[simp]
theorem nonempty_preimage_restrictPreimage_iff {u : Set t} :
    (t.restrictPreimage f ⁻¹' u).Nonempty ↔ (f ⁻¹' (Subtype.val '' u)).Nonempty := by
  rw [← image_val_preimage_restrictPreimage, image_nonempty]

/-- Restricting a map to the preimage of `t` does not change whether its fibre over a point of
`t` is nonempty. -/
theorem nonempty_preimage_restrictPreimage_singleton_iff {b : t} :
    (t.restrictPreimage f ⁻¹' {b}).Nonempty ↔ (f ⁻¹' {(b : β)}).Nonempty := by
  rw [nonempty_preimage_restrictPreimage_iff, image_singleton]

section Iic

variable {S : Type*} [Preorder S] {M : Type*} {σ : M → S} {T : Set S}

/-- If the closed stratum `σ ⁻¹' Iic s` of a point `s` of `T` meets `B` only in `A`, then the
closed stratum of `s` for `T.restrictPreimage σ` meets `Subtype.val ⁻¹' B` only in
`Subtype.val ⁻¹' A`. -/
theorem restrictPreimage_Iic_inter_preimage_val_subset {A B : Set M} {s : T}
    (h : σ ⁻¹' Iic (s : S) ∩ B ⊆ A) :
    T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' B ⊆ ((↑) : σ ⁻¹' T → M) ⁻¹' A :=
  fun _ hx ↦ h ⟨hx.1, hx.2⟩

/-- For a family `K` with `σ ⁻¹' Iic s ∩ K t ⊆ K s` whenever `s < t`, the family
`s ↦ Subtype.val ⁻¹' K s` on `σ ⁻¹' T`, for the map `T.restrictPreimage σ`, has the same
property. -/
theorem restrictPreimage_Iic_inter_preimage_val_subset_of_lt {K : S → Set M}
    (hK : ∀ ⦃s t : S⦄, s < t → σ ⁻¹' Iic s ∩ K t ⊆ K s) ⦃s t : T⦄ (hst : s < t) :
    T.restrictPreimage σ ⁻¹' Iic s ∩ ((↑) : σ ⁻¹' T → M) ⁻¹' K t ⊆
      ((↑) : σ ⁻¹' T → M) ⁻¹' K s :=
  restrictPreimage_Iic_inter_preimage_val_subset (hK hst)

end Iic

end Set
