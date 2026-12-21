/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.StaircaseProd

/-!
# Transport of product orientations along isomorphisms of products of cells

The orientation module of a stratum `(s, t)` of a product of cells `X.prod Y` is the tensor
product of the orientation modules of `s` and `t`, through the isomorphism
`SymplecticGeometry.PLCell.orientationProd`, which sends `z ⊗ w` to the signed staircase product
of the relative top cycles `z` and `w`. This file compares these isomorphisms with the transport
of orientation modules (`SymplecticGeometry.PLCell.Iso.orientationEquiv`) along the symmetry
`SymplecticGeometry.PLCell.prodComm X Y : (X.prod Y).Iso (Y.prod X)`.

In barycentric coordinates the symmetry is the realization of the exchange of the coordinates of
the vertices, `(a, b) ↦ (b, a)` on `ι ×ₗ ι'` (`OrderedTriangulation.prodComm_e_apply`), which is
strictly increasing on each face of the triangulation of `X.prod Y`
(`AbstractSimplicialComplex.monotoneOn_orderedProdLexComm`): the faces of the ordered product are
chains for the coordinatewise order. So the transport along it moves the coefficient of each face
to the face with exchanged coordinates
(`SymplecticGeometry.PLCell.Iso.toFinsetFinsupp_orientationEquiv_apply`). The graded
commutativity of the signed staircase product (`SymplecticGeometry.staircaseProd_comm`) then
gives the Koszul sign `(-1) ^ (X.dim s * Y.dim t)`.

## Main results

* `SymplecticGeometry.PLCell.orientationEquiv_prodComm_orientationProd_tmul`: the transport
  along `PLCell.prodComm X Y` of the product orientation `z ⊗ w` of `(s, t)` is
  `(-1) ^ (X.dim s * Y.dim t)` times the product orientation `w ⊗ z` of `(t, s)`.
* `SymplecticGeometry.PLCell.orientationEquiv_prodComm_comp_orientationProd`: the same, as an
  equality of linear maps through `TensorProduct.comm`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
-/

public section

universe u

namespace SymplecticGeometry

namespace PLCell

open TensorProduct TauCeti

variable {X Y : PLCell.{u}}

/-- The order isomorphism of the indices of `prodComm X Y` maps the stratum `(s, t)` of
`X.prod Y` to the stratum `(t, s)` of `Y.prod X`. -/
theorem prodComm_idxIso_apply_mk (s : X.Idx) (t : Y.Idx) :
    (prodComm X Y).idxIso ((s, t) : (X.prod Y).Idx) = ((t, s) : (Y.prod X).Idx) :=
  Prod.ext (fst_prodComm_idxIso_apply (X := X) Y _) (snd_prodComm_idxIso_apply (X := X) Y _)

variable (X Y) in
/-- The exchange of the coordinates of the vertices of the triangulation of `X.prod Y`, the map
of vertices of `PLCell.prodComm X Y`. -/
def prodCommVertexEmb : (X.prod Y).triangulation.ι ↪ (Y.prod X).triangulation.ι :=
  (ofLex.trans ((Equiv.prodComm X.triangulation.ι Y.triangulation.ι).trans toLex)).toEmbedding

/-- The definition of `PLCell.prodCommVertexEmb`. -/
theorem prodCommVertexEmb_def :
    prodCommVertexEmb X Y =
      (ofLex.trans ((Equiv.prodComm X.triangulation.ι Y.triangulation.ι).trans
        toLex)).toEmbedding :=
  (rfl)

/-- The exchange of the coordinates of the vertices sends `(a, b)` to `(b, a)`. -/
@[simp]
theorem prodCommVertexEmb_apply (p : (X.prod Y).triangulation.ι) :
    prodCommVertexEmb X Y p = toLex (ofLex p).swap :=
  (rfl)

/-- The symmetry `prodComm X Y` is the realization of the exchange of the coordinates of the
vertices: the barycentric coordinates of the image of a point are those of the point, pushed
forward along `PLCell.prodCommVertexEmb`. -/
theorem prod_e_symm_prodComm_val (x : X.prod Y) :
    ((Y.prod X).triangulation.e.symm (prodComm X Y x)).val =
      Finsupp.mapDomain (prodCommVertexEmb X Y) ((X.prod Y).triangulation.e.symm x).val := by
  have h := OrderedTriangulation.prodComm_e_apply X.triangulation Y.triangulation
    ((X.prod Y).triangulation.e.symm x)
  -- `h` is stated for `X.triangulation.prod Y.triangulation`, which is `(X.prod Y).triangulation`
  -- (`PLCell.prod_triangulation`) but not syntactically, so `apply_symm_apply` is applied here.
  have hx : (X.triangulation.prod Y.triangulation).e ((X.prod Y).triangulation.e.symm x) = x :=
    (X.prod Y).triangulation.e.apply_symm_apply x
  rw [hx] at h
  rw [← Iso.coe_toPLHomeomorph, prodComm_toPLHomeomorph, h]
  refine (congrArg Subtype.val ((Y.prod X).triangulation.e.symm_apply_apply _)).trans ?_
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  exact congrArg (Finsupp.mapDomain · _)
    (funext fun p ↦ AbstractSimplicialComplex.orderedProdLexComm_apply _ _ p)

/-- The exchange of the coordinates of the vertices is strictly increasing on each face of the
triangulation of `X.prod Y`. -/
theorem strictMonoOn_prodCommVertexEmb {σ : Finset (X.prod Y).triangulation.ι}
    (hσ : σ ∈ (X.prod Y).triangulation.K.toPreAbstractSimplicialComplex) :
    StrictMonoOn (prodCommVertexEmb X Y) (↑σ : Set (X.prod Y).triangulation.ι) := by
  have hm : MonotoneOn (prodCommVertexEmb X Y) (↑σ : Set (X.prod Y).triangulation.ι) :=
    fun p hp q hq hpq ↦ by
      have h := AbstractSimplicialComplex.monotoneOn_orderedProdLexComm hσ hp hq hpq
      rw [AbstractSimplicialComplex.orderedProdLexComm_apply,
        AbstractSimplicialComplex.orderedProdLexComm_apply] at h
      exact h
  exact hm.strictMonoOn_of_injOn (prodCommVertexEmb X Y).injective.injOn

/-- **Product orientations and the symmetry of products**, on pure tensors. For orientations `z`
of a stratum `s` of `X` and `w` of a stratum `t` of `Y`, the transport along `PLCell.prodComm X Y`
of the product orientation `z ⊗ w` of `(s, t)` (`PLCell.orientationProd`) is the product
orientation `w ⊗ z` of `(t, s)`, with the Koszul sign `(-1) ^ (X.dim s * Y.dim t)`. -/
theorem orientationEquiv_prodComm_orientationProd_tmul (s : X.Idx) (t : Y.Idx)
    (z : X.orientation s) (w : Y.orientation t) :
    (prodComm X Y).orientationEquiv (prodComm_idxIso_apply_mk s t)
        (X.orientationProd Y s t (z ⊗ₜ w)) =
      (-1 : ℤ) ^ (X.dim s * Y.dim t) • Y.orientationProd X t s (w ⊗ₜ z) := by
  refine Subtype.ext (OrderedSimplicialChain.toFinsetFinsupp_injective ?_)
  rw [Iso.toFinsetFinsupp_orientationEquiv_apply _ prod_e_symm_prodComm_val
      (fun σ hσ ↦ strictMonoOn_prodCommVertexEmb ((X.prod Y).subcomplex_le _ hσ)),
    toFinsetFinsupp_orientationProd_tmul, Submodule.coe_smul, map_zsmul,
    toFinsetFinsupp_orientationProd_tmul, prodCommVertexEmb_def]
  exact staircaseProd_comm
    (fun σ hσ ↦ (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z hσ).2)
    (fun σ hσ ↦ (mem_and_card_of_mem_support_toFinsetFinsupp_orientation w hσ).2)

/-- **Product orientations and the symmetry of products.** For strata `s` of `X` and `t` of `Y`,
the product isomorphism `PLCell.orientationProd` at `(s, t)` followed by the transport along
`PLCell.prodComm X Y` is `(-1) ^ (X.dim s * Y.dim t)` times the exchange of the factors of the
tensor product followed by the product isomorphism at `(t, s)`. -/
theorem orientationEquiv_prodComm_comp_orientationProd (s : X.Idx) (t : Y.Idx) :
    ((prodComm X Y).orientationEquiv (prodComm_idxIso_apply_mk s t)).toLinearMap ∘ₗ
        (X.orientationProd Y s t).toLinearMap =
      (-1 : ℤ) ^ (X.dim s * Y.dim t) •
        ((Y.orientationProd X t s).toLinearMap ∘ₗ
          (TensorProduct.comm ℤ (X.orientation s) (Y.orientation t)).toLinearMap) :=
  TensorProduct.ext' fun z w ↦ orientationEquiv_prodComm_orientationProd_tmul s t z w

end PLCell

end SymplecticGeometry

end
