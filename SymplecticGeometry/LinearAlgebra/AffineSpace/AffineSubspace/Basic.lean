/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Affine subspaces pulled back to an affine subspace

For affine subspaces `s` and `t` of an affine space, `t.comap s.subtype` is `t` read as an affine
subspace of `s`. This file shows that pushing it forward again gives `s ⊓ t`, the affine analogue
of Mathlib's `Submodule.map_comap_subtype`, and that it has the dimension of `s ⊓ t`.

## Main results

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
