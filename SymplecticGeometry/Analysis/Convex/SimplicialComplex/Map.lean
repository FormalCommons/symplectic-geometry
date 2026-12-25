/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import TauCeti.Analysis.Convex.SimplicialComplex.Map

/-!
# The image of a geometric simplicial complex under an affine equivalence

Tau Ceti's `Geometry.SimplicialComplex.map` takes the image of a geometric simplicial complex `K`
in `E` under a map `f : E → F` that is injective on the underlying space of `K` and agrees with an
affine map on the convex hull of each face. An affine equivalence `e : E ≃ᵃ[𝕜] F` meets both
conditions everywhere, so its image complex `Geometry.SimplicialComplex.mapAffineEquiv K e` needs
no side conditions. A linear equivalence `Φ` enters as `Φ.toAffineEquiv`.

## Main definitions

* `Geometry.SimplicialComplex.mapAffineEquiv`: the image of `K` under an affine equivalence.

## Main results

* `Geometry.SimplicialComplex.map_eq_mapAffineEquiv`: any image of `K` under the map underlying an
  affine equivalence is `mapAffineEquiv`, whichever proofs of the side conditions it was given.
* `Geometry.SimplicialComplex.mem_mapAffineEquiv_faces`,
  `Geometry.SimplicialComplex.space_mapAffineEquiv`,
  `Geometry.SimplicialComplex.vertices_mapAffineEquiv`: its faces, underlying space and vertices
  are the images of those of `K`.
* `Geometry.SimplicialComplex.finite_faces_mapAffineEquiv_iff`: it has finitely many faces exactly
  when `K` has.
* `Geometry.SimplicialComplex.mapAffineEquiv_refl`,
  `Geometry.SimplicialComplex.mapAffineEquiv_trans`: functoriality.
-/

public section

open Set

namespace Geometry.SimplicialComplex

variable {𝕜 E F G : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F] [AddCommGroup G] [Module 𝕜 G]
  (K : SimplicialComplex 𝕜 E) (e : E ≃ᵃ[𝕜] F)

/-- The image of a geometric simplicial complex `K` under an affine equivalence `e`: Tau Ceti's
`Geometry.SimplicialComplex.map` with its side conditions supplied by `e` itself. Its faces are
the images of the faces of `K` (`Geometry.SimplicialComplex.mem_mapAffineEquiv_faces`). -/
noncomputable def mapAffineEquiv : SimplicialComplex 𝕜 F :=
  K.map e e.injective.injOn fun _ _ => ⟨e.toAffineMap, fun _ _ => rfl⟩

/-- The image of `K` under the map of an affine equivalence `e` is `K.mapAffineEquiv e`, for any
proofs of the side conditions of `Geometry.SimplicialComplex.map`. -/
theorem map_eq_mapAffineEquiv {hf : InjOn e K.space}
    {haff : ∀ s ∈ K.faces, ∃ g : E →ᵃ[𝕜] F, EqOn e g (convexHull 𝕜 (s : Set E))} :
    K.map e hf haff = K.mapAffineEquiv e :=
  (rfl)

variable {K e}

/-- The faces of the image of `K` under an affine equivalence `e` are the images under `e` of
the faces of `K`. -/
@[simp]
theorem mem_mapAffineEquiv_faces {t : Finset F} :
    t ∈ (K.mapAffineEquiv e).faces ↔ ∃ s ∈ K.faces, e '' (s : Set E) = t :=
  mem_map_faces

variable (K e)

/-- The underlying space of the image of `K` under an affine equivalence `e` is the image under
`e` of the underlying space of `K`. -/
@[simp]
theorem space_mapAffineEquiv : (K.mapAffineEquiv e).space = e '' K.space :=
  space_map

/-- The vertices of the image of `K` under an affine equivalence `e` are the images under `e` of
the vertices of `K`. -/
@[simp]
theorem vertices_mapAffineEquiv : (K.mapAffineEquiv e).vertices = e '' K.vertices :=
  vertices_map

/-- The image of `K` under an affine equivalence has finitely many faces exactly when `K` has. -/
@[simp]
theorem finite_faces_mapAffineEquiv_iff : (K.mapAffineEquiv e).faces.Finite ↔ K.faces.Finite :=
  finite_faces_map_iff

/-- The image of `K` under the identity is `K`. -/
@[simp]
theorem mapAffineEquiv_refl : K.mapAffineEquiv (AffineEquiv.refl 𝕜 E) = K := by
  simp only [mapAffineEquiv, AffineEquiv.coe_refl, map_id]

/-- The image under `e'` of the image of `K` under `e` is the image of `K` under `e.trans e'`. -/
theorem mapAffineEquiv_trans (e' : F ≃ᵃ[𝕜] G) :
    (K.mapAffineEquiv e).mapAffineEquiv e' = K.mapAffineEquiv (e.trans e') := by
  simp only [mapAffineEquiv, AffineEquiv.coe_trans]
  exact map_map

end Geometry.SimplicialComplex
