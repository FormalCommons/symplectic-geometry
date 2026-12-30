/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Homeomorphisms as isomorphisms of `TopCat`

Mathlib's `TopCat.isoOfHomeo` turns a homeomorphism into an isomorphism of `TopCat`. For
homeomorphisms `f : X ≃ₜ Y` and `g : Y ≃ₜ Z`, the morphism of the isomorphism of `f.trans g` is
the composite of those of `f` and `g` (`TopCat.isoOfHomeo_hom_comp_isoOfHomeo_hom`); this is the
equation along which pushforwards of sheaves along the three are compared.

## Sections of a homeomorphism onto a subspace

Let `S` be a subset of a space `M`, `e : S ≃ₜ B` a homeomorphism and `ι : B → M` a continuous map
with `ι (e y) = y` for every `y : S`. Then `ι` is the inverse of `e` followed by the inclusion of
`S` into `M`. This file states this factorization in `TopCat`, with Mathlib's isomorphism
`TopCat.isoOfHomeo e`, in the two forms in which it is rewritten with, and with the morphism
`TopCat.ofHom e.toContinuousMap`:

* `TopCat.isoOfHomeo_hom_comp_ofHom_eq_ofHom_subtypeVal`: `e` followed by `ι` is the inclusion;
* `TopCat.ofHom_comp_ofHom_eq_ofHom_subtypeVal`: the same, with `e` as
  `TopCat.ofHom e.toContinuousMap`;
* `TopCat.ofHom_eq_isoOfHomeo_inv_comp_ofHom_subtypeVal`: `ι` is `e⁻¹` followed by the inclusion.

Such a situation arises when a subspace, such as the boundary of a manifold, is met as another
space `B` that comes with a map into `M`.
-/

public section

universe u

open CategoryTheory

namespace TopCat

/-- For homeomorphisms `f : X ≃ₜ Y` and `g : Y ≃ₜ Z`, the morphism of `TopCat.isoOfHomeo f`
followed by that of `TopCat.isoOfHomeo g` is the morphism of `TopCat.isoOfHomeo (f.trans g)`. -/
@[reassoc]
theorem isoOfHomeo_hom_comp_isoOfHomeo_hom {X Y Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : X ≃ₜ Y) (g : Y ≃ₜ Z) :
    (isoOfHomeo (X := of X) (Y := of Y) f).hom ≫ (isoOfHomeo (X := of Y) (Y := of Z) g).hom =
      (isoOfHomeo (X := of X) (Y := of Z) (f.trans g)).hom := by
  ext x
  simp

variable {M B : Type u} [TopologicalSpace M] [TopologicalSpace B] {S : Set M}

/-- A homeomorphism `e : S ≃ₜ B` from a subspace `S` of `M`, followed by a map `ι : B → M` with
`ι (e y) = y`, is the inclusion of `S` into `M`. -/
theorem isoOfHomeo_hom_comp_ofHom_eq_ofHom_subtypeVal (e : S ≃ₜ B) {ι : C(B, M)}
    (hι : ∀ y, ι (e y) = y) :
    (isoOfHomeo (X := of S) (Y := of B) e).hom ≫ ofHom ι = ofHom (ContinuousMap.subtypeVal S) := by
  ext y
  simp [hι]

/-- A homeomorphism `e : S ≃ₜ B` from a subspace `S` of `M`, as the morphism
`TopCat.ofHom e.toContinuousMap`, followed by a map `ι : B → M` with `ι (e y) = y`, is the inclusion
of `S` into `M`. -/
theorem ofHom_comp_ofHom_eq_ofHom_subtypeVal (e : S ≃ₜ B) {ι : C(B, M)} (hι : ∀ y, ι (e y) = y) :
    ofHom e.toContinuousMap ≫ ofHom ι = ofHom (ContinuousMap.subtypeVal S) := by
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
