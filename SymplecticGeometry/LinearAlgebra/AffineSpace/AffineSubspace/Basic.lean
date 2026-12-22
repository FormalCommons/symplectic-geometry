/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Complements on affine subspaces

Complements to Mathlib's `Mathlib/LinearAlgebra/AffineSpace/AffineSubspace/Basic.lean`.

For affine subspaces `s` and `t` of an affine space, `t.comap s.subtype` is `t` read as an affine
subspace of `s`. This file shows that pushing it forward again gives `s ⊓ t`, the affine analogue
of Mathlib's `Submodule.map_comap_subtype`, and that it has the dimension of `s ⊓ t`.

It also proves the exchange property of affine spans, the affine analogue of Mathlib's
`Submodule.mem_span_insert_exchange`.

## Main results

* `mem_affineSpan_insert_exchange`: if `x` lies in the affine span of `insert y s` but not in that
  of `s`, then `y` lies in the affine span of `insert x s`.
* `affineSpan_insert_eq_of_mem_affineSpan_insert`: if `y` lies in the affine span of `insert x s`
  but not in that of `s`, then `insert x s` and `insert y s` have the same affine span.
* `AffineSubspace.map_comap_subtype`: `(t.comap s.subtype).map s.subtype = s ⊓ t`.
* `AffineSubspace.finrank_direction_map_of_injective`: an injective affine map preserves the
  dimension of the direction of an affine subspace.
* `AffineSubspace.finrank_direction_comap_subtype`: the direction of `t.comap s.subtype` has the
  same dimension as that of `s ⊓ t`.

The proof of `finrank_direction_map_of_injective` follows that of Mathlib's
`AffineSubspace.finDim_map_of_injective`, without the case of the empty subspace that `finDim`
needs.
-/

public section

section Exchange

variable {k V P : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- The exchange property of affine spans: if `x` lies in the affine span of `insert y s` but not
in the affine span of `s`, then `y` lies in the affine span of `insert x s`. -/
theorem mem_affineSpan_insert_exchange {s : Set P} {x y : P} (hx : x ∈ affineSpan k (insert y s))
    (hxs : x ∉ affineSpan k s) : y ∈ affineSpan k (insert x s) := by
  rw [← affineSpan_insert_affineSpan] at hx ⊢
  rcases (affineSpan k s).eq_bot_or_nonempty with hs | ⟨p, hp⟩
  · rw [hs, AffineSubspace.bot_coe, ← Set.singleton_def,
      AffineSubspace.mem_affineSpan_singleton] at hx
    rw [hx]
    exact mem_affineSpan k (Set.mem_insert y _)
  obtain ⟨r, p₀, hp₀, rfl⟩ := (AffineSubspace.mem_affineSpan_insert_iff hp y x).1 hx
  have hr : r ≠ 0 := by
    rintro rfl
    exact hxs (by simpa using hp₀)
  refine (AffineSubspace.mem_affineSpan_insert_iff hp₀ _ y).2 ⟨r⁻¹, p, hp, ?_⟩
  rw [vadd_vsub, smul_smul, inv_mul_cancel₀ hr, one_smul, vsub_vadd]

/-- If `y` lies in the affine span of `insert x s` but not in the affine span of `s`, then
`insert x s` and `insert y s` have the same affine span. -/
theorem affineSpan_insert_eq_of_mem_affineSpan_insert {s : Set P} {x y : P}
    (hy : y ∈ affineSpan k (insert x s)) (hys : y ∉ affineSpan k s) :
    affineSpan k (insert x s) = affineSpan k (insert y s) := by
  have key : ∀ {x y : P}, y ∈ affineSpan k (insert x s) →
      affineSpan k (insert y s) ≤ affineSpan k (insert x s) := fun h =>
    affineSpan_le.2 (Set.insert_subset h ((Set.subset_insert _ _).trans (subset_affineSpan k _)))
  exact le_antisymm (key (mem_affineSpan_insert_exchange hy hys)) (key hy)

end Exchange

namespace AffineSubspace

variable {k V₁ P₁ V₂ P₂ : Type*} [Ring k] [AddCommGroup V₁] [Module k V₁] [AddTorsor V₁ P₁]
  [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂]

/-- Pulling an affine subspace `t` back to an affine subspace `s` and pushing it forward again
gives `s ⊓ t`. -/
@[simp]
theorem map_comap_subtype (s t : AffineSubspace k P₁) [Nonempty s] :
    (t.comap s.subtype).map s.subtype = s ⊓ t := by
  ext x
  simp only [mem_map, mem_comap, mem_inf_iff, subtype_apply]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.property, hy⟩, fun ⟨hs, ht⟩ ↦ ⟨⟨x, hs⟩, ht, rfl⟩⟩

/-- The image of an affine subspace under an injective affine map has a direction of the same
dimension. -/
theorem finrank_direction_map_of_injective {f : P₁ →ᵃ[k] P₂} (hf : Function.Injective f)
    (s : AffineSubspace k P₁) :
    Module.finrank k (s.map f).direction = Module.finrank k s.direction := by
  rw [map_direction]
  exact (Submodule.equivMapOfInjective _ (f.linear_injective_iff.mpr hf) _).finrank_eq.symm

/-- An affine subspace `t` pulled back to an affine subspace `s` has a direction of the same
dimension as that of `s ⊓ t`. -/
theorem finrank_direction_comap_subtype (s t : AffineSubspace k P₁) [Nonempty s] :
    Module.finrank k (t.comap s.subtype).direction = Module.finrank k (s ⊓ t).direction := by
  rw [← map_comap_subtype, finrank_direction_map_of_injective s.subtype_injective]

end AffineSubspace

end
