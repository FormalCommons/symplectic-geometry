/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Sections of a homeomorphism onto a subspace

Let `S` be a subset of a space `M`, `e : S ≃ₜ B` a homeomorphism and `ι : B → M` a continuous map
with `ι (e y) = y` for every `y : S`. Then `ι` is the inverse of `e` followed by the inclusion of
`S` into `M`. This file states this factorization in `TopCat`, with Mathlib's isomorphism
`TopCat.isoOfHomeo e`, in the two forms in which it is rewritten with:

* `TopCat.isoOfHomeo_hom_comp_ofHom_eq_ofHom_subtypeVal`: `e` followed by `ι` is the inclusion;
* `TopCat.ofHom_eq_isoOfHomeo_inv_comp_ofHom_subtypeVal`: `ι` is `e⁻¹` followed by the inclusion.

Such a situation arises when a subspace, such as the boundary of a manifold, is met as another
space `B` that comes with a map into `M`.
-/

public section

universe u

open CategoryTheory

namespace TopCat

variable {M B : Type u} [TopologicalSpace M] [TopologicalSpace B] {S : Set M}

/-- A homeomorphism `e : S ≃ₜ B` from a subspace `S` of `M`, followed by a map `ι : B → M` with
`ι (e y) = y`, is the inclusion of `S` into `M`. -/
theorem isoOfHomeo_hom_comp_ofHom_eq_ofHom_subtypeVal (e : S ≃ₜ B) {ι : C(B, M)}
    (hι : ∀ y, ι (e y) = y) :
    (isoOfHomeo (X := of S) (Y := of B) e).hom ≫ ofHom ι = ofHom (ContinuousMap.subtypeVal S) := by
  ext y
  simp [hι]

/-- A map `ι : B → M` with `ι (e y) = y`, for a homeomorphism `e : S ≃ₜ B` from a subspace `S` of
`M`, is the inverse of `e` followed by the inclusion of `S` into `M`. -/
theorem ofHom_eq_isoOfHomeo_inv_comp_ofHom_subtypeVal (e : S ≃ₜ B) {ι : C(B, M)}
    (hι : ∀ y, ι (e y) = y) :
    ofHom ι = (isoOfHomeo (X := of S) (Y := of B) e).inv ≫ ofHom (ContinuousMap.subtypeVal S) :=
  (Iso.eq_inv_comp _).2 (isoOfHomeo_hom_comp_ofHom_eq_ofHom_subtypeVal e hι)

end TopCat

end
