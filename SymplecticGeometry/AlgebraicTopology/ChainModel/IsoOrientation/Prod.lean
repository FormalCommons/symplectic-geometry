/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Prod.Unit
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoProd
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.ProdCross
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.StaircaseProd
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap

/-!
# Transport of product orientations along isomorphisms of products of cells

The orientation module of a stratum `(s, t)` of a product of cells `X.prod Y` is the tensor
product of the orientation modules of `s` and `t`, through the isomorphism
`SymplecticGeometry.PLCell.orientationProd`, which sends `z ⊗ w` to the signed staircase product
of the relative top cycles `z` and `w`. This file compares these isomorphisms with the transport
of orientation modules (`SymplecticGeometry.PLCell.Iso.orientationEquiv`) along the symmetry
`SymplecticGeometry.PLCell.prodComm X Y : X.prod Y ⟶ Y.prod X` and along the associator
`SymplecticGeometry.PLCell.prodAssoc X Y Z : (X.prod Y).prod Z ⟶ X.prod (Y.prod Z)`, and
along products `SymplecticGeometry.PLCell.Iso.prod f g : X.prod Y ⟶ X'.prod Y'` of
isomorphisms of cells, and then along the interchange `SymplecticGeometry.PLCell.prodRightComm`
and the unitors `SymplecticGeometry.PLCell.prodSimplexZero` and
`SymplecticGeometry.PLCell.simplexZeroProd` of the product with the point `simplex 0`.


In barycentric coordinates the symmetry and the associator are realizations of maps of vertices
that are strictly increasing on each face, so their barycentric coordinates are pushed forward
along these maps (`OrderedTriangulation.realizes_of_realizationMap`), and the transport along
them moves the coefficient of each face to its image
(`SymplecticGeometry.PLCell.Iso.toFinsetFinsupp_orientationEquiv_apply`). Each comparison then
follows from a property of the signed staircase product.

### The symmetry

The symmetry is the realization of the exchange of the coordinates of
the vertices, `(a, b) ↦ (b, a)` on `ι ×ₗ ι'` (`OrderedTriangulation.prodComm_e_apply`), which is
strictly increasing on each face of the triangulation of `X.prod Y`
(`AbstractSimplicialComplex.strictMonoOn_orderedProdLexComm`): the faces of the ordered product are
chains for the coordinatewise order. The graded
commutativity of the signed staircase product (`SymplecticGeometry.staircaseProd_comm`) then
gives the Koszul sign `(-1) ^ (X.dim s * Y.dim t)`.

### The associator

The associator is the realization of the order isomorphism of the vertices
`Prod.Lex.prodLexAssoc` (`OrderedTriangulation.prodAssoc_e_apply`), which is strictly increasing,
and the associativity of the signed staircase product (`SymplecticGeometry.staircaseProd_assoc`)
concludes. No sign appears.

### Products of isomorphisms

Isomorphisms of cells `f` and `g` need not be realized by maps of vertices, so the transport along
`f.prod g` is compared with the product isomorphisms in singular homology. There `orientationProd`
is the cross product of pairs of the closed strata
(`SymplecticGeometry.PLCell.orientationEquivSingularHomology_orientationProd_tmul`), the
identification of the product of the pairs of `s` and `t` with the pair of `(s, t)` is natural in
`f` and `g`
(`SymplecticGeometry.PLCell.prodClosedStratumPairIso_hom_comp_closedStratumPairHom_prod`), and the
cross product of pairs is natural in maps of pairs of nested subsets
(`TopCat.singularHomologyCrossRelPair_ofInclusion_naturality`). Since the dimensions of the strata
of `X` and of `X'` agree only propositionally, the changes of degree
`TopPair.singularHomologyCongrDegreeIso` are moved past the maps of pairs, the change of
coefficients and the cross product
(`TopCat.singularHomologyCrossRelPair_comp_singularHomologyCongrDegreeIso_hom`), so that the
comparison takes place in the degrees of the strata of `X` and `Y`. No sign appears.

### The interchange

The interchange `SymplecticGeometry.PLCell.prodRightComm X Y Z : (X.prod Y).prod Z ⟶
(X.prod Z).prod Y` is the associator, followed by the product of the identity of `X` with the
symmetry of `Y` and `Z`, followed by the inverse of the associator. Composing the three
transports above gives the Koszul sign `(-1) ^ (Y.dim t * Z.dim r)` of the two factors that
change places.

### The unitors

The right unitor `X.prod (simplex 0) ⟶ X` is realized by the map of vertices `(a, pt) ↦ a`,
Mathlib's order isomorphism `Prod.Lex.prodUnique`
(`SymplecticGeometry.PLCell.realizes_prodSimplexZero`).
The standard orientation of the point is its only vertex with coefficient `1`, so the signed
staircase product of `z` with it is `z` with each face `σ` moved to `σ × {pt}`
(`SymplecticGeometry.staircaseProd_single_singleton_right`), and the map of vertices moves it
back. The left unitor is the symmetry followed by the right unitor
(`SymplecticGeometry.PLCell.prodComm_comp_prodSimplexZero`), and the Koszul sign of the symmetry
is `1` since the point has dimension `0`.

## Main results

* `SymplecticGeometry.PLCell.orientationEquiv_prodComm_orientationProd_tmul`: the transport
  along `PLCell.prodComm X Y` of the product orientation `z ⊗ w` of `(s, t)` is
  `(-1) ^ (X.dim s * Y.dim t)` times the product orientation `w ⊗ z` of `(t, s)`.
* `SymplecticGeometry.PLCell.orientationEquiv_prodComm_comp_orientationProd`: the same, as an
  equality of linear maps through `TensorProduct.comm`.
* `SymplecticGeometry.PLCell.orientationEquiv_prodAssoc_orientationProd_tmul`: the transport
  along `PLCell.prodAssoc X Y Z` of the product orientation `(x ⊗ y) ⊗ w` of `((s, t), r)` is the
  product orientation `x ⊗ (y ⊗ w)` of `(s, (t, r))`.
* `SymplecticGeometry.PLCell.orientationEquiv_prodAssoc_comp_orientationProd`: the same, as an
  equality of linear maps through `TensorProduct.assoc`.
* `SymplecticGeometry.PLCell.orientationEquiv_inv_prodAssoc_orientationProd_tmul`: the transport
  along `inv (PLCell.prodAssoc X Y Z)` of the product orientation `x ⊗ (y ⊗ w)` of `(s, (t, r))`
  is the product orientation `(x ⊗ y) ⊗ w` of `((s, t), r)`.
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_prod_orientationProd_tmul`: the transport
  along `f.prod g` of the product orientation `x ⊗ y` of `(s, t)` is the product orientation of
  the transports of `x` along `f` and of `y` along `g`.
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_prod_comp_orientationProd`: the same, as an
  equality of linear maps through `TensorProduct.map`.
* `SymplecticGeometry.PLCell.Iso.singularHomologyCrossRelPairLinear_closedStratumPairHom_prod`: the
  cross product of the pairs of closed strata, carried to the pair of a product stratum, is natural
  in isomorphisms of cells.
* `SymplecticGeometry.PLCell.orientationEquiv_prodRightComm_orientationProd_tmul`: the transport
  along `PLCell.prodRightComm X Y Z` of the product orientation `(x ⊗ y) ⊗ w` of `((s, t), r)` is
  `(-1) ^ (Y.dim t * Z.dim r)` times the product orientation `(x ⊗ w) ⊗ y` of `((s, r), t)`.
* `SymplecticGeometry.PLCell.orientationEquiv_prodRightComm_comp_orientationProd`: the same, as
  an equality of linear maps through `TensorProduct.rightComm`.
* `SymplecticGeometry.PLCell.orientationEquiv_prodProdProdComm_orientationProd_tmul`: the
  transport along `PLCell.prodProdProdComm W X Y Z` of `(x ⊗ y) ⊗ (z ⊗ w)` is
  `(-1) ^ (X.dim b * Y.dim c)` times `(x ⊗ z) ⊗ (y ⊗ w)`, from the associator and the interchange
  `PLCell.prodRightComm` of the last two factors.
* `SymplecticGeometry.PLCell.orientationEquiv_prodSimplexZero_orientationProd_tmul`,
  `SymplecticGeometry.PLCell.orientationEquiv_simplexZeroProd_orientationProd_tmul`: the
  transport along the right unitor of `z ⊗ o`, and along the left unitor of `o ⊗ z`, is `z`, for
  the standard orientation `o` of the point.
* `SymplecticGeometry.PLCell.orientationEquiv_prodSimplexZero_comp_orientationProd`,
  `SymplecticGeometry.PLCell.orientationEquiv_simplexZeroProd_comp_orientationProd`: the same, as
  equalities of linear maps through `TensorProduct.rid` and `TensorProduct.lid`, with the
  orientation module of the point identified with `ℤ` by `PLCell.stdSimplexOrientationEquiv`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953] (the associativity of the shuffle product)
-/

public section

universe u

namespace SymplecticGeometry

namespace PLCell

open TensorProduct TauCeti

variable {X Y Z : PLCell.{u}}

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
  rw [Iso.toFinsetFinsupp_orientationEquiv_apply (φ := (Prod.Lex.swapEquiv _ _).toEmbedding) _
      (realizes_prodComm X Y)
      (fun σ hσ ↦ strictMonoOn_swapEquiv ((X.prod Y).subcomplex_le _ hσ)),
    toFinsetFinsupp_orientationProd_tmul, Submodule.coe_smul, map_zsmul,
    toFinsetFinsupp_orientationProd_tmul]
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
      (φ := (Prod.Lex.prodLexAssoc _ _ _).toEquiv.toEmbedding)
      (realizes_prodAssoc X Y Z)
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


/-! ### Products of isomorphisms of cells -/

section IsoProd

open CategoryTheory MonoidalCategory Set

variable {X' Y' : PLCell.{u}}

/-- **The pair of a product stratum is natural in isomorphisms of cells.** For isomorphisms of
cells `f : X ⟶ X'` and `g : Y ⟶ Y'` with `f.idxIso s = s'` and `g.idxIso t = t'`, the
identification `PLCell.prodClosedStratumPairIso` of the product of the pairs of `s` and `t` with
the pair of `(s, t)`, followed by the map of pairs of `f.prod g`, is the product of the maps of
pairs of `f` and `g`, followed by the same identification for `s'` and `t'`. -/
theorem prodClosedStratumPairIso_hom_comp_closedStratumPairHom_prod (f : X ⟶ X')
    (g : Y ⟶ Y') {s : X.Idx} {t : Y.Idx} {s' : X'.Idx} {t' : Y'.Idx}
    (hs : f.idxIso s = s') (ht : g.idxIso t = t') :
    (X.prodClosedStratumPairIso Y s t).hom ≫
        (f.prod g).closedStratumPairHom
          ((Iso.prod_idxIso_apply_mk f g s t).trans (Prod.ext hs ht)) =
      TopPair.ofSubsetMap (TopPair.Hom.fst (f.closedStratumPairHom hs) ⊗ₘ
          TopPair.Hom.fst (g.closedStratumPairHom ht))
        (TopCat.mapsTo_tensorHom_preimage_union _ _
          (TopPair.mapsTo_fst_of_hom_ofInclusion (f.closedStratumPairHom hs))
          (TopPair.mapsTo_fst_of_hom_ofInclusion (g.closedStratumPairHom ht))) ≫
        (X'.prodClosedStratumPairIso Y' s' t').hom := by
  refine TopPair.ofInclusion_hom_ext fun p ↦ ?_
  simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  rw [Iso.closedStratumPairHom_fst_apply, prodClosedStratumPairIso_hom_fst_apply,
    prodClosedStratumPairIso_hom_fst_apply, TopPair.ofSubsetMap_fst_apply, TopCat.tensor_apply,
    Iso.prod_apply_mk, Iso.closedStratumPairHom_fst_apply, Iso.closedStratumPairHom_fst_apply]

/-- **The cross product of the pairs of closed strata is natural in isomorphisms of cells.** For
isomorphisms of cells `f : X ⟶ X'` and `g : Y ⟶ Y'` with `f.idxIso s = s'` and
`g.idxIso t = t'`, the cross product of pairs `TopCat.singularHomologyCrossRelPair` of classes of
the pairs of `s` and `t`, read in the closed strata by `TopPair.ofSubsetPreimageValIso` and carried
to the pair of `(s, t)` by the unitor of the coefficients and `PLCell.prodClosedStratumPairIso`,
and then moved to the pair of `(s', t')` by the map of pairs of `f.prod g`, is the cross product of
the images of the classes under the maps of pairs of `f` and `g`, carried to the pair of
`(s', t')` in the same way. All degrees are those of `s` and `t`. -/
theorem Iso.singularHomologyCrossRelPairLinear_closedStratumPairHom_prod (f : X ⟶ X')
    (g : Y ⟶ Y') {s : X.Idx} {t : Y.Idx} {s' : X'.Idx} {t' : Y'.Idx}
    (hs : f.idxIso s = s') (ht : g.idxIso t = t') :
    (TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of X)
          (preimage_mono (f := X.stratum) Iio_subset_Iic_self)).inv
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s) ⊗ₘ
        TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of Y)
          (preimage_mono (f := Y.stratum) Iio_subset_Iic_self)).inv
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (Y.dim t)) ≫
      TopCat.singularHomologyCrossRelPairLinear (ULift.{u} ℤ) (TopCat.of ↥(X.stratum ⁻¹' Iic s))
        (TopCat.of ↥(Y.stratum ⁻¹' Iic t)) (Subtype.val ⁻¹' (X.stratum ⁻¹' Iio s))
        (Subtype.val ⁻¹' (Y.stratum ⁻¹' Iio t)) (X.dim s) (Y.dim t)
        ((X.prod Y).dim (s, t)) rfl ≫
      TopPair.singularHomologyMap (X.prodClosedStratumPairIso Y s t).hom
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) _ ≫
      TopPair.singularHomologyMap
        ((f.prod g).closedStratumPairHom
          ((Iso.prod_idxIso_apply_mk f g s t).trans (Prod.ext hs ht)))
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) ((X.prod Y).dim (s, t)) =
    ((TopPair.singularHomologyMap (f.closedStratumPairHom hs)
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s) ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of X')
          (preimage_mono (f := X'.stratum) Iio_subset_Iic_self)).inv
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s)) ⊗ₘ
      (TopPair.singularHomologyMap (g.closedStratumPairHom ht)
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (Y.dim t) ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of Y')
          (preimage_mono (f := Y'.stratum) Iio_subset_Iic_self)).inv
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (Y.dim t))) ≫
      TopCat.singularHomologyCrossRelPairLinear (ULift.{u} ℤ) (TopCat.of ↥(X'.stratum ⁻¹' Iic s'))
        (TopCat.of ↥(Y'.stratum ⁻¹' Iic t')) (Subtype.val ⁻¹' (X'.stratum ⁻¹' Iio s'))
        (Subtype.val ⁻¹' (Y'.stratum ⁻¹' Iio t')) (X.dim s) (Y.dim t)
        ((X.prod Y).dim (s, t)) rfl ≫
      TopPair.singularHomologyMap (X'.prodClosedStratumPairIso Y' s' t').hom
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) _ := by
  simp only [TopCat.singularHomologyCrossRelPairLinear_def, Category.assoc]
  rw [TopCat.singularHomologyCrossRelPair_ofInclusion_naturality_assoc,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc]
  simp only [← TopPair.singularHomologyMap_comp]
  rw [prodClosedStratumPairIso_hom_comp_closedStratumPairHom_prod f g hs ht,
    TopPair.singularHomologyMap_comp]
  -- the coefficients `ModuleCat.of (ULift ℤ) (ULift ℤ)` are the monoidal unit by definition
  rfl

/-- **Product orientations and products of isomorphisms of cells**, on pure tensors. For
isomorphisms of cells `f : X ⟶ X'` and `g : Y ⟶ Y'` with `f.idxIso s = s'` and
`g.idxIso t = t'`, and orientations `x` of `s` and `y` of `t`, the transport along `f.prod g` of
the product orientation `x ⊗ y` of `(s, t)` (`PLCell.orientationProd`) is the product orientation
of `(s', t')` of the transports of `x` along `f` and of `y` along `g`. No sign appears. -/
theorem Iso.orientationEquiv_prod_orientationProd_tmul (f : X ⟶ X') (g : Y ⟶ Y')
    {s : X.Idx} {t : Y.Idx} {s' : X'.Idx} {t' : Y'.Idx} (hs : f.idxIso s = s')
    (ht : g.idxIso t = t') (x : X.orientation s) (y : Y.orientation t) :
    (f.prod g).orientationEquiv ((Iso.prod_idxIso_apply_mk f g s t).trans (Prod.ext hs ht))
        (X.orientationProd Y s t (x ⊗ₜ y)) =
      X'.orientationProd Y' s' t' (f.orientationEquiv hs x ⊗ₜ g.orientationEquiv ht y) := by
  have h : (f.prod g).idxIso (s, t) = (s', t') :=
    (Iso.prod_idxIso_apply_mk f g s t).trans (Prod.ext hs ht)
  have hdX : X.dim s = X'.dim s' := by rw [← hs, dim_idxIso]
  have hdY : Y.dim t = Y'.dim t' := by rw [← ht, dim_idxIso]
  have hn : (X.prod Y).dim (s, t) = (X'.prod Y').dim (s', t') := by
    rw [prod_dim, prod_dim, hdX, hdY]
  apply ((X'.prod Y').orientationEquivSingularHomology (s', t')).injective
  rw [orientationEquivSingularHomology_orientationEquiv _ h hn rfl,
    orientationEquivSingularHomology_orientationProd_tmul,
    orientationEquivSingularHomology_orientationProd_tmul,
    orientationEquivSingularHomology_orientationEquiv f hs hdX rfl,
    orientationEquivSingularHomology_orientationEquiv g ht hdY rfl]
  simp only [TopPair.singularHomologyCongrDegreeIso_refl, Iso.refl_inv, ModuleCat.hom_id,
    LinearMap.id_apply]
  -- The degrees of the strata of `X`, `Y` and of `X'`, `Y'` agree only propositionally: move the
  -- changes of degree of both sides past the maps of pairs, the cross product and the change of
  -- coefficients, then compare the two sides in the degrees of `X` and `Y`.
  -- `R'` is given below so that the coefficients of the change of degree are written as those of
  -- the map of pairs after it; they are the monoidal unit `𝟙_ (ModuleCat (ULift ℤ))` only by
  -- definition, so `rw` would not match the two forms.
  conv_lhs => rw [← TopPair.singularHomologyMap_comp_singularHomologyCongrDegreeIso_hom_apply]
  conv_rhs =>
    rw [← TopPair.singularHomologyMap_comp_singularHomologyCongrDegreeIso_hom_apply,
      ← TopPair.singularHomologyMap_comp_singularHomologyCongrDegreeIso_hom_apply,
      ← TopPair.singularHomologyMap_comp_singularHomologyCongrDegreeIso_hom_apply,
      ← TopPair.singularHomologyMap_comp_singularHomologyCongrDegreeIso_hom_apply,
      ← ModuleCat.MonoidalCategory.tensorHom_tmul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      TopCat.singularHomologyCrossRelPairLinear_def, Category.assoc,
      ← TopCat.singularHomologyCrossRelPair_comp_singularHomologyCongrDegreeIso_hom_assoc
        (n := (X.prod Y).dim (s, t)) (h := rfl) (hn := hn),
      ← TopPair.singularHomologyCoefficientMap_comp_singularHomologyCongrDegreeIso_hom_assoc
        (R' := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)),
      ← TopPair.singularHomologyMap_comp_singularHomologyCongrDegreeIso_hom, ← Category.assoc,
      ← Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply, Category.assoc]
  refine congrArg _ ?_
  have hmor := ConcreteCategory.congr_hom
    (Iso.singularHomologyCrossRelPairLinear_closedStratumPairHom_prod f g hs ht)
    (X.orientationEquivSingularHomology s x ⊗ₜ Y.orientationEquivSingularHomology t y)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    TopCat.singularHomologyCrossRelPairLinear_def] at hmor ⊢
  exact hmor

/-- **Product orientations and products of isomorphisms of cells.** For isomorphisms of cells
`f : X ⟶ X'` and `g : Y ⟶ Y'` with `f.idxIso s = s'` and `g.idxIso t = t'`, the product
isomorphism `PLCell.orientationProd` at `(s, t)` followed by the transport along `f.prod g` is the
tensor product of the transports along `f` and `g` followed by the product isomorphism at
`(s', t')`. -/
theorem Iso.orientationEquiv_prod_comp_orientationProd (f : X ⟶ X') (g : Y ⟶ Y')
    {s : X.Idx} {t : Y.Idx} {s' : X'.Idx} {t' : Y'.Idx} (hs : f.idxIso s = s')
    (ht : g.idxIso t = t') :
    ((f.prod g).orientationEquiv
        ((Iso.prod_idxIso_apply_mk f g s t).trans (Prod.ext hs ht))).toLinearMap ∘ₗ
        (X.orientationProd Y s t).toLinearMap =
      (X'.orientationProd Y' s' t').toLinearMap ∘ₗ
        TensorProduct.map (f.orientationEquiv hs).toLinearMap (g.orientationEquiv ht).toLinearMap :=
  TensorProduct.ext' fun x y ↦ Iso.orientationEquiv_prod_orientationProd_tmul f g hs ht x y

end IsoProd

open CategoryTheory in
/-- **Product orientations and the inverse of the associator**, on pure tensors. For orientations
`x`, `y`, `w` of strata `s` of `X`, `t` of `Y` and `r` of `Z`, the transport along
`inv (PLCell.prodAssoc X Y Z)` of the product orientation `x ⊗ (y ⊗ w)` of `(s, (t, r))`
(`PLCell.orientationProd`, applied twice) is the product orientation `(x ⊗ y) ⊗ w` of
`((s, t), r)`, with no sign. -/
theorem orientationEquiv_inv_prodAssoc_orientationProd_tmul (s : X.Idx) (t : Y.Idx) (r : Z.Idx)
    (x : X.orientation s) (y : Y.orientation t) (w : Z.orientation r) :
    Iso.orientationEquiv (inv (prodAssoc X Y Z)) (inv_prodAssoc_idxIso_apply_mk s t r)
        (X.orientationProd (Y.prod Z) s (t, r) (x ⊗ₜ Y.orientationProd Z t r (y ⊗ₜ w))) =
      (X.prod Y).orientationProd Z (s, t) r (X.orientationProd Y s t (x ⊗ₜ y) ⊗ₜ w) := by
  rw [Iso.orientationEquiv_inv _ (prodAssoc_idxIso_apply_mk s t r),
    ← orientationEquiv_prodAssoc_orientationProd_tmul, LinearEquiv.symm_apply_apply]

open CategoryTheory in
/-- **Product orientations and the interchange of the last two factors**, on pure tensors. For
orientations `x`, `y`, `w` of strata `s` of `X`, `t` of `Y` and `r` of `Z`, the transport along
`PLCell.prodRightComm X Y Z` of the product orientation `(x ⊗ y) ⊗ w` of `((s, t), r)`
(`PLCell.orientationProd`, applied twice) is the product orientation `(x ⊗ w) ⊗ y` of
`((s, r), t)`, with the Koszul sign `(-1) ^ (Y.dim t * Z.dim r)` of the two factors that change
places. -/
theorem orientationEquiv_prodRightComm_orientationProd_tmul (s : X.Idx) (t : Y.Idx) (r : Z.Idx)
    (x : X.orientation s) (y : Y.orientation t) (w : Z.orientation r) :
    (prodRightComm X Y Z).orientationEquiv (prodRightComm_idxIso_apply_mk s t r)
        ((X.prod Y).orientationProd Z (s, t) r (X.orientationProd Y s t (x ⊗ₜ y) ⊗ₜ w)) =
      (-1 : ℤ) ^ (Y.dim t * Z.dim r) •
        (X.prod Z).orientationProd Y (s, r) t (X.orientationProd Z s r (x ⊗ₜ w) ⊗ₜ y) := by
  have hX := id_idxIso_apply X s
  have h₂ : (Iso.prod (𝟙 X) (prodComm Y Z)).idxIso ((s, (t, r)) : (X.prod (Y.prod Z)).Idx) =
      ((s, (r, t)) : (X.prod (Z.prod Y)).Idx) :=
    (Iso.prod_idxIso_apply_mk (𝟙 X) (prodComm Y Z) s ((t, r) : (Y.prod Z).Idx)).trans
      (Prod.ext hX (prodComm_idxIso_apply_mk t r))
  have h₃ := inv_prodAssoc_idxIso_apply_mk s r t
  rw [Iso.orientationEquiv_congr (prodRightComm_def X Y Z) _
      (by rw [← prodRightComm_def, prodRightComm_idxIso_apply_mk]),
    Iso.orientationEquiv_comp _ _ (prodAssoc_idxIso_apply_mk s t r)
      (by rw [comp_idxIso, OrderIso.trans_apply, h₂, h₃]),
    Iso.orientationEquiv_comp _ _ h₂ h₃, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    orientationEquiv_prodAssoc_orientationProd_tmul,
    Iso.orientationEquiv_prod_orientationProd_tmul _ _ hX (prodComm_idxIso_apply_mk t r),
    Iso.orientationEquiv_id_apply, orientationEquiv_prodComm_orientationProd_tmul,
    TensorProduct.tmul_smul, map_zsmul, map_zsmul,
    orientationEquiv_inv_prodAssoc_orientationProd_tmul]

/-- **Product orientations and the interchange of the last two factors**, as an equality of
linear maps: the transport along `PLCell.prodRightComm X Y Z` of the product orientation of
`((s, t), r)` is `(-1) ^ (Y.dim t * Z.dim r)` times the product orientation of `((s, r), t)`
after the interchange `TensorProduct.rightComm` of the last two factors. -/
theorem orientationEquiv_prodRightComm_comp_orientationProd (s : X.Idx) (t : Y.Idx) (r : Z.Idx) :
    ((prodRightComm X Y Z).orientationEquiv (prodRightComm_idxIso_apply_mk s t r)).toLinearMap ∘ₗ
        ((X.prod Y).orientationProd Z (s, t) r).toLinearMap ∘ₗ
          LinearMap.rTensor (Z.orientation r) (X.orientationProd Y s t).toLinearMap =
      (-1 : ℤ) ^ (Y.dim t * Z.dim r) •
        (((X.prod Z).orientationProd Y (s, r) t).toLinearMap ∘ₗ
          LinearMap.rTensor (Y.orientation t) (X.orientationProd Z s r).toLinearMap ∘ₗ
            (TensorProduct.rightComm ℤ (X.orientation s) (Y.orientation t)
              (Z.orientation r)).toLinearMap) :=
  TensorProduct.ext_threefold fun x y w ↦
    orientationEquiv_prodRightComm_orientationProd_tmul s t r x y w

open CategoryTheory in
/-- **Product orientations and the interchange of the middle factors**, on pure tensors. For
orientations `x`, `y`, `z`, `w` of strata `a` of `W`, `b` of `X`, `c` of `Y` and `d` of `Z`, the
transport along `PLCell.prodProdProdComm W X Y Z` of the product orientation `(x ⊗ y) ⊗ (z ⊗ w)`
of `((a, b), (c, d))` is the product orientation `(x ⊗ z) ⊗ (y ⊗ w)` of `((a, c), (b, d))`, with
the Koszul sign `(-1) ^ (X.dim b * Y.dim c)`. -/
theorem orientationEquiv_prodProdProdComm_orientationProd_tmul {W : PLCell.{u}} (a : W.Idx)
    (b : X.Idx) (c : Y.Idx) (d : Z.Idx) (x : W.orientation a) (y : X.orientation b)
    (z : Y.orientation c) (w : Z.orientation d) :
    (prodProdProdComm W X Y Z).orientationEquiv (prodProdProdComm_idxIso_apply_mk a b c d)
        ((W.prod X).orientationProd (Y.prod Z) (a, b) (c, d)
          (W.orientationProd X a b (x ⊗ₜ y) ⊗ₜ Y.orientationProd Z c d (z ⊗ₜ w))) =
      (-1 : ℤ) ^ (X.dim b * Y.dim c) •
        (W.prod Y).orientationProd (X.prod Z) (a, c) (b, d)
          (W.orientationProd Y a c (x ⊗ₜ z) ⊗ₜ X.orientationProd Z b d (y ⊗ₜ w)) := by
  have hZ := id_idxIso_apply Z d
  have h₁ := inv_prodAssoc_idxIso_apply_mk (X := W.prod X) (a, b) c d
  have h₂ : (Iso.prod (prodRightComm W X Y) (𝟙 Z)).idxIso
      (((((a, b) : (W.prod X).Idx), c) : ((W.prod X).prod Y).Idx), d) =
      (((((a, c) : (W.prod Y).Idx), b) : ((W.prod Y).prod X).Idx), d) :=
    (Iso.prod_idxIso_apply_mk _ _ _ d).trans (Prod.ext (prodRightComm_idxIso_apply_mk a b c) hZ)
  -- `PLCell.prodProdProdComm` is this composite of associators and `PLCell.prodRightComm`,
  -- compared on points.
  have he : prodProdProdComm W X Y Z = inv (prodAssoc (W.prod X) Y Z) ≫
      Iso.prod (prodRightComm W X Y) (𝟙 Z) ≫ prodAssoc (W.prod Y) X Z :=
    ConcreteCategory.hom_ext _ _ fun p ↦ by simp
  rw [Iso.orientationEquiv_congr he _ (by rw [← he, prodProdProdComm_idxIso_apply_mk]),
    Iso.orientationEquiv_comp _ _ h₁
      (by rw [comp_idxIso, OrderIso.trans_apply, h₂, prodAssoc_idxIso_apply_mk]),
    Iso.orientationEquiv_comp _ _ h₂ (prodAssoc_idxIso_apply_mk _ b d),
    LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    orientationEquiv_inv_prodAssoc_orientationProd_tmul,
    Iso.orientationEquiv_prod_orientationProd_tmul _ _ (prodRightComm_idxIso_apply_mk a b c) hZ,
    orientationEquiv_prodRightComm_orientationProd_tmul, Iso.orientationEquiv_id_apply,
    ← smul_tmul', map_zsmul, map_zsmul,
    orientationEquiv_prodAssoc_orientationProd_tmul]


/-! ### The unitors -/

/-- **Product orientations and the right unitor of products**, on pure tensors. For an
orientation `z` of a stratum `s` of `X`, the transport along the right unitor
`PLCell.prodSimplexZero X` of the product orientation `z ⊗ o` of `(s, ⊤)`, where `o` is the
standard orientation `PLCell.stdSimplexOrientation ⊤` of the point, is `z`. -/
theorem orientationEquiv_prodSimplexZero_orientationProd_tmul (s : X.Idx)
    (z : X.orientation s) :
    (prodSimplexZero X).orientationEquiv
        (prodSimplexZero_idxIso_apply X ((s, ⊤) : (X.prod (simplex.{u} 0)).Idx) : _ = s)
        (X.orientationProd (simplex.{u} 0) s ⊤ (z ⊗ₜ stdSimplexOrientation ⊤)) = z := by
  refine Subtype.ext (OrderedSimplicialChain.toFinsetFinsupp_injective ?_)
  rw [Iso.toFinsetFinsupp_orientationEquiv_apply _
      (φ := (Prod.Lex.prodUnique X.triangulation.ι (ULift.{u} (Fin 1))).toEquiv.toEmbedding)
      (realizes_prodSimplexZero X)
      (fun _ _ ↦ (Prod.Lex.prodUnique X.triangulation.ι
        (ULift.{u} (Fin 1))).strictMono.strictMonoOn _),
    toFinsetFinsupp_orientationProd_tmul, toFinsetFinsupp_stdSimplexOrientation_simplex,
    coe_top_simplex, Finset.univ_unique (α := ULift.{u} (Fin 1)),
    staircaseProd_single_singleton_right (fun σ hσ ↦ Finset.card_pos.mp (by
      rw [(mem_and_card_of_mem_support_toFinsetFinsupp_orientation z hσ).2]; omega)),
    ← Finsupp.mapDomain_comp]
  -- `(v, pt) ↦ v` undoes `v ↦ (v, pt)`, so the two relabellings compose to the identity.
  refine (congrArg (Finsupp.mapDomain · _) (funext fun σ ↦ ?_)).trans Finsupp.mapDomain_id
  ext v
  simp only [Function.comp_apply, Finset.map_map, Finset.mem_map, Function.Embedding.trans_apply,
    Function.Embedding.sectL_apply, Equiv.coe_toEmbedding, OrderIso.coe_toEquiv, id]
  -- `simp` does not match `Prod.Lex.prodUnique_apply` against this form of the vertex map, so
  -- the lemma is applied as a term.
  refine ⟨fun ⟨a, ha, h⟩ ↦ ?_, fun hv ↦ ⟨v, hv, Prod.Lex.prodUnique_apply (toLex (v, default))⟩⟩
  obtain rfl : a = v := (Prod.Lex.prodUnique_apply (toLex (a, default))).symm.trans h
  exact ha

/-- **Product orientations and the right unitor of products.** For a stratum `s` of `X`, the
product isomorphism `PLCell.orientationProd` at `(s, ⊤)` followed by the transport along the
right unitor `PLCell.prodSimplexZero X` is the right unitor `TensorProduct.rid` of the
orientation module of `s`, once the orientation module of the point is identified with `ℤ` by
`PLCell.stdSimplexOrientationEquiv ⊤`. -/
theorem orientationEquiv_prodSimplexZero_comp_orientationProd (s : X.Idx) :
    ((prodSimplexZero X).orientationEquiv
        (prodSimplexZero_idxIso_apply X ((s, ⊤) : (X.prod (simplex.{u} 0)).Idx) :
          _ = s)).toLinearMap ∘ₗ
        (X.orientationProd (simplex.{u} 0) s ⊤).toLinearMap =
      (TensorProduct.rid ℤ (X.orientation s)).toLinearMap ∘ₗ
        LinearMap.lTensor _
          (stdSimplexOrientationEquiv (⊤ : (simplex.{u} 0).Idx)).symm.toLinearMap := by
  refine TensorProduct.ext' fun z o ↦ ?_
  obtain ⟨k, rfl⟩ := exists_zsmul_stdSimplexOrientation_eq o
  simpa [TensorProduct.tmul_smul] using
    congrArg (k • ·) (orientationEquiv_prodSimplexZero_orientationProd_tmul s z)

/-- **Product orientations and the left unitor of products**, on pure tensors. For an
orientation `z` of a stratum `s` of `X`, the transport along the left unitor
`PLCell.simplexZeroProd X` of the product orientation `o ⊗ z` of `(⊤, s)`, where `o` is the
standard orientation `PLCell.stdSimplexOrientation ⊤` of the point, is `z`. -/
theorem orientationEquiv_simplexZeroProd_orientationProd_tmul (s : X.Idx)
    (z : X.orientation s) :
    (simplexZeroProd X).orientationEquiv
        (simplexZeroProd_idxIso_apply X ((⊤, s) : ((simplex.{u} 0).prod X).Idx) : _ = s)
        ((simplex.{u} 0).orientationProd X ⊤ s (stdSimplexOrientation ⊤ ⊗ₜ z)) = z := by
  have hsign : (-1 : ℤ) ^ ((simplex.{u} 0).dim ⊤ * X.dim s) = 1 := by
    rw [simplex_dim_top, zero_mul, pow_zero]
  rw [Iso.orientationEquiv_congr (prodComm_comp_prodSimplexZero X).symm _
      (by rw [prodComm_comp_prodSimplexZero, simplexZeroProd_idxIso_apply]),
    Iso.orientationEquiv_comp _ _ (prodComm_idxIso_apply_mk ⊤ s)
      (prodSimplexZero_idxIso_apply X _), LinearEquiv.trans_apply,
    orientationEquiv_prodComm_orientationProd_tmul, hsign, one_smul,
    orientationEquiv_prodSimplexZero_orientationProd_tmul]

/-- **Product orientations and the left unitor of products.** For a stratum `s` of `X`, the
product isomorphism `PLCell.orientationProd` at `(⊤, s)` followed by the transport along the
left unitor `PLCell.simplexZeroProd X` is the left unitor `TensorProduct.lid` of the
orientation module of `s`, once the orientation module of the point is identified with `ℤ` by
`PLCell.stdSimplexOrientationEquiv ⊤`. -/
theorem orientationEquiv_simplexZeroProd_comp_orientationProd (s : X.Idx) :
    ((simplexZeroProd X).orientationEquiv
        (simplexZeroProd_idxIso_apply X ((⊤, s) : ((simplex.{u} 0).prod X).Idx) :
          _ = s)).toLinearMap ∘ₗ
        ((simplex.{u} 0).orientationProd X ⊤ s).toLinearMap =
      (TensorProduct.lid ℤ (X.orientation s)).toLinearMap ∘ₗ
        LinearMap.rTensor _
          (stdSimplexOrientationEquiv (⊤ : (simplex.{u} 0).Idx)).symm.toLinearMap := by
  refine TensorProduct.ext' fun o z ↦ ?_
  obtain ⟨k, rfl⟩ := exists_zsmul_stdSimplexOrientation_eq o
  simpa [← TensorProduct.smul_tmul'] using
    congrArg (k • ·) (orientationEquiv_simplexZeroProd_orientationProd_tmul s z)

end PLCell

end SymplecticGeometry

end
