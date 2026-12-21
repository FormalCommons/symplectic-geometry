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
# Product orientations and the associator of products of cells

The orientation module of a stratum `(s, t)` of a product of cells `X.prod Y` is the tensor
product of the orientation modules of `s` and `t`, through the isomorphism
`SymplecticGeometry.PLCell.orientationProd`, which sends `z ⊗ w` to the signed staircase product
of the relative top cycles `z` and `w`. This file shows that these isomorphisms are associative
with respect to the transport of orientation modules
(`SymplecticGeometry.PLCell.Iso.orientationEquiv`) along the associator
`SymplecticGeometry.PLCell.prodAssoc X Y Z : ((X.prod Y).prod Z).Iso (X.prod (Y.prod Z))`.

In barycentric coordinates the associator is the realization of the order isomorphism of the
vertices `Prod.Lex.prodLexAssoc` (`OrderedTriangulation.prodAssoc_e_apply`), which is strictly
increasing. So the transport along it moves the coefficient of each face to its image under that
order isomorphism (`SymplecticGeometry.PLCell.Iso.toFinsetFinsupp_orientationEquiv_apply`), and
the associativity of the signed staircase product (`SymplecticGeometry.staircaseProd_assoc`)
concludes. No sign appears.

## Main results

* `SymplecticGeometry.PLCell.prod_e_symm_prodAssoc_val`: the associator is the realization of
  `Prod.Lex.prodLexAssoc` on the vertices.
* `SymplecticGeometry.PLCell.orientationEquiv_prodAssoc_orientationProd_tmul`: the transport
  along `PLCell.prodAssoc X Y Z` of the product orientation `(x ⊗ y) ⊗ w` of `((s, t), r)` is the
  product orientation `x ⊗ (y ⊗ w)` of `(s, (t, r))`.
* `SymplecticGeometry.PLCell.orientationEquiv_prodAssoc_comp_orientationProd`: the same, as an
  equality of linear maps through `TensorProduct.assoc`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953] (the associativity of the shuffle product)
-/

public section

universe u

namespace SymplecticGeometry

namespace PLCell

open TensorProduct TauCeti

variable {X Y Z : PLCell.{u}}

/-- The order isomorphism of the indices of `prodAssoc X Y Z` maps the stratum `((s, t), r)` of
`(X.prod Y).prod Z` to the stratum `(s, (t, r))` of `X.prod (Y.prod Z)`. -/
@[simp]
theorem prodAssoc_idxIso_apply_mk (s : X.Idx) (t : Y.Idx) (r : Z.Idx) :
    (prodAssoc X Y Z).idxIso ((((s, t) : (X.prod Y).Idx), r) : ((X.prod Y).prod Z).Idx) =
      ((s, ((t, r) : (Y.prod Z).Idx)) : (X.prod (Y.prod Z)).Idx) :=
  Prod.ext (fst_prodAssoc_idxIso_apply (X := X) Y Z _)
    (snd_prodAssoc_idxIso_apply (X := X) Y Z _)

variable (X Y Z) in
/-- The associator `prodAssoc X Y Z` is the realization of the order isomorphism
`Prod.Lex.prodLexAssoc` of the vertices: the barycentric coordinates of the image of a point are
those of the point, pushed forward along it. -/
theorem prod_e_symm_prodAssoc_val (x : (X.prod Y).prod Z) :
    ((X.prod (Y.prod Z)).triangulation.e.symm (prodAssoc X Y Z x)).val =
      Finsupp.mapDomain
        (Prod.Lex.prodLexAssoc X.triangulation.ι Y.triangulation.ι Z.triangulation.ι)
        (((X.prod Y).prod Z).triangulation.e.symm x).val := by
  have h := OrderedTriangulation.prodAssoc_e_apply X.triangulation Y.triangulation
    Z.triangulation (((X.prod Y).prod Z).triangulation.e.symm x)
  -- `h` is stated for the products of the triangulations, which are the triangulations of the
  -- product cells (`PLCell.prod_triangulation`) but not syntactically, so `apply_symm_apply` is
  -- applied here.
  have hx : ((X.triangulation.prod Y.triangulation).prod Z.triangulation).e
      (((X.prod Y).prod Z).triangulation.e.symm x) = x :=
    ((X.prod Y).prod Z).triangulation.e.apply_symm_apply x
  rw [hx] at h
  rw [← Iso.coe_toPLHomeomorph, prodAssoc_toPLHomeomorph, h]
  refine (congrArg Subtype.val ((X.prod (Y.prod Z)).triangulation.e.symm_apply_apply _)).trans ?_
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  exact congrArg (Finsupp.mapDomain · _)
    (AbstractSimplicialComplex.coe_orderedProdLexAssoc _ _ _)

/-- **Product orientations and the associator of products**, on pure tensors. For orientations
`x`, `y`, `w` of strata `s` of `X`, `t` of `Y` and `r` of `Z`, the transport along
`PLCell.prodAssoc X Y Z` of the product orientation `(x ⊗ y) ⊗ w` of `((s, t), r)`
(`PLCell.orientationProd`, applied twice) is the product orientation `x ⊗ (y ⊗ w)` of
`(s, (t, r))`. -/
theorem orientationEquiv_prodAssoc_orientationProd_tmul (s : X.Idx) (t : Y.Idx) (r : Z.Idx)
    (x : X.orientation s) (y : Y.orientation t) (w : Z.orientation r) :
    (prodAssoc X Y Z).orientationEquiv (prodAssoc_idxIso_apply_mk s t r)
        ((X.prod Y).orientationProd Z (s, t) r (X.orientationProd Y s t (x ⊗ₜ y) ⊗ₜ w)) =
      X.orientationProd (Y.prod Z) s (t, r) (x ⊗ₜ Y.orientationProd Z t r (y ⊗ₜ w)) := by
  refine Subtype.ext (OrderedSimplicialChain.toFinsetFinsupp_injective ?_)
  rw [Iso.toFinsetFinsupp_orientationEquiv_apply _
      (φ := (Prod.Lex.prodLexAssoc _ _ _).toEquiv.toEmbedding) (prod_e_symm_prodAssoc_val X Y Z)
      (fun _ _ ↦ (Prod.Lex.prodLexAssoc X.triangulation.ι Y.triangulation.ι
        Z.triangulation.ι).strictMono.strictMonoOn _),
    toFinsetFinsupp_orientationProd_tmul, toFinsetFinsupp_orientationProd_tmul,
    toFinsetFinsupp_orientationProd_tmul, toFinsetFinsupp_orientationProd_tmul]
  -- The vertices of the product cells are the lexicographic products of those of the factors
  -- only through `PLCell.prod_triangulation`, so `staircaseProd_assoc` is applied as a term.
  exact staircaseProd_assoc _ _ _

/-- **Product orientations and the associator of products.** For strata `s` of `X`, `t` of `Y`
and `r` of `Z`, the product isomorphisms `PLCell.orientationProd` at `(s, t)` and at
`((s, t), r)`, followed by the transport along `PLCell.prodAssoc X Y Z`, are the associator of
the tensor product followed by the product isomorphisms at `(t, r)` and at `(s, (t, r))`. -/
theorem orientationEquiv_prodAssoc_comp_orientationProd (s : X.Idx) (t : Y.Idx) (r : Z.Idx) :
    ((prodAssoc X Y Z).orientationEquiv (prodAssoc_idxIso_apply_mk s t r)).toLinearMap ∘ₗ
        ((X.prod Y).orientationProd Z (s, t) r).toLinearMap ∘ₗ
          LinearMap.rTensor (Z.orientation r) (X.orientationProd Y s t).toLinearMap =
      (X.orientationProd (Y.prod Z) s (t, r)).toLinearMap ∘ₗ
        LinearMap.lTensor (X.orientation s) (Y.orientationProd Z t r).toLinearMap ∘ₗ
          (TensorProduct.assoc ℤ (X.orientation s) (Y.orientation t)
            (Z.orientation r)).toLinearMap :=
  TensorProduct.ext_threefold fun x y w ↦ orientationEquiv_prodAssoc_orientationProd_tmul
    s t r x y w

end PLCell

end SymplecticGeometry

end
