/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps

/-!
# Relabelling the vertices of an abstract simplicial complex along an equivalence

The image `AbstractSimplicialComplex.mapEquiv K e` of an abstract simplicial complex `K` on `ι`
under an equivalence `e : ι ≃ κ` is an abstract simplicial complex on `κ`: its faces are the
images of the faces of `K`, and every singleton of `κ` is the image of a singleton of `ι`. The
relabelling `e` and its inverse are mutually inverse simplicial maps between `K` and its image.

## Main definitions

* `AbstractSimplicialComplex.mapEquiv`: the image of a complex under an equivalence of vertices.
* `AbstractSimplicialComplex.toMapEquiv`: the relabelling `e`, as a simplicial map from `K` to
  `K.mapEquiv e`; it is Tau Ceti's `PreAbstractSimplicialComplex.SimplicialMap.toImage`.
* `AbstractSimplicialComplex.ofMapEquiv`: the inverse relabelling `e.symm`, as a simplicial map
  from `K.mapEquiv e` to `K`.

## Main results

* `AbstractSimplicialComplex.mem_mapEquiv_iff`, `AbstractSimplicialComplex.image_mem_mapEquiv_iff`:
  the faces of `K.mapEquiv e`.
* `AbstractSimplicialComplex.ofMapEquiv_comp_toMapEquiv`,
  `AbstractSimplicialComplex.toMapEquiv_comp_ofMapEquiv`: the two relabellings are mutually
  inverse.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex

variable {ι κ : Type*} [DecidableEq κ] (K : AbstractSimplicialComplex ι) (e : ι ≃ κ)

/-- The image of an abstract simplicial complex `K` on `ι` under an equivalence `e : ι ≃ κ`: its
faces are the images under `e` of the faces of `K`. -/
def mapEquiv : AbstractSimplicialComplex κ :=
  { K.toPreAbstractSimplicialComplex.map e with
    singleton_mem v := PreAbstractSimplicialComplex.mem_map_iff.mpr
      ⟨{e.symm v}, K.singleton_mem _, by simp⟩ }

/-- The underlying precomplex of the image of `K` under `e` is the image of that of `K`. -/
theorem toPreAbstractSimplicialComplex_mapEquiv :
    (K.mapEquiv e).toPreAbstractSimplicialComplex = K.toPreAbstractSimplicialComplex.map e :=
  (rfl)

/-- A finite set is a face of the image of `K` under `e` exactly when it is the image of a face
of `K`. -/
theorem mem_mapEquiv_iff {σ : Finset κ} : σ ∈ K.mapEquiv e ↔ ∃ τ ∈ K, τ.image e = σ :=
  Iff.rfl

/-- The image under `e` of a finite set is a face of the image of `K` under `e` exactly when the
set is a face of `K`. -/
@[simp]
theorem image_mem_mapEquiv_iff {τ : Finset ι} : τ.image e ∈ K.mapEquiv e ↔ τ ∈ K :=
  PreAbstractSimplicialComplex.image_mem_map_iff e.injective

/-- The relabelling `e`, as a simplicial map from `K` to its image `K.mapEquiv e`. -/
def toMapEquiv : SimplicialMap K.toPreAbstractSimplicialComplex
    (K.mapEquiv e).toPreAbstractSimplicialComplex :=
  SimplicialMap.toImage _ e

@[simp]
theorem coe_toMapEquiv : ⇑(K.toMapEquiv e) = e :=
  SimplicialMap.coe_toImage _ e

variable [DecidableEq ι]

/-- A finite set of `κ` is a face of `K.mapEquiv e` exactly when its image under `e.symm` is a
face of `K`. -/
theorem mem_mapEquiv_iff_image_symm_mem {σ : Finset κ} :
    σ ∈ K.mapEquiv e ↔ σ.image e.symm ∈ K := by
  rw [← image_mem_mapEquiv_iff K e, Finset.image_image, Equiv.self_comp_symm, Finset.image_id]

/-- The inverse relabelling `e.symm`, as a simplicial map from the image `K.mapEquiv e` to `K`. -/
def ofMapEquiv : SimplicialMap (K.mapEquiv e).toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex where
  toFun := e.symm
  map_face' _ hσ := (K.mem_mapEquiv_iff_image_symm_mem e).mp hσ

@[simp]
theorem coe_ofMapEquiv : ⇑(K.ofMapEquiv e) = e.symm :=
  (rfl)

/-- Relabelling along `e` and back is the identity of `K`. -/
@[simp]
theorem ofMapEquiv_comp_toMapEquiv : (K.ofMapEquiv e).comp (K.toMapEquiv e) = SimplicialMap.id _ :=
  DFunLike.ext _ _ fun x => by simp

/-- Relabelling along `e.symm` and back is the identity of `K.mapEquiv e`. -/
@[simp]
theorem toMapEquiv_comp_ofMapEquiv : (K.toMapEquiv e).comp (K.ofMapEquiv e) = SimplicialMap.id _ :=
  DFunLike.ext _ _ fun x => by simp

end AbstractSimplicialComplex

end
