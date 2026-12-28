/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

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
isomorphisms of cells, and then along the interchange `SymplecticGeometry.PLCell.prodRightComm`.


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
* `SymplecticGeometry.PLCell.orientationEquiv_prodProdProdComm_orientationProd_tmul`: the
  transport along `PLCell.prodProdProdComm W X Y Z` of `(x ⊗ y) ⊗ (z ⊗ w)` is
  `(-1) ^ (X.dim b * Y.dim c)` times `(x ⊗ z) ⊗ (y ⊗ w)`, from the symmetry, the associator and
  the transport along a product of isomorphisms.
* `SymplecticGeometry.PLCell.orientationEquiv_prodRightComm_orientationProd_tmul`: the transport
  along `PLCell.prodRightComm X Y Z` of the product orientation `(x ⊗ y) ⊗ w` of `((s, t), r)` is
  `(-1) ^ (Y.dim t * Z.dim r)` times the product orientation `(x ⊗ w) ⊗ y` of `((s, r), t)`.
* `SymplecticGeometry.PLCell.orientationEquiv_prodRightComm_comp_orientationProd`: the same, as
  an equality of linear maps through `TensorProduct.rightComm`.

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
  -- The interchange of `X` and `Y` inside the second factor sends `y ⊗ (z ⊗ w)` to
  -- `(-1) ^ (X.dim b * Y.dim c)` times `z ⊗ (y ⊗ w)`.
  have h₁ : (inv (prodAssoc X Y Z)).idxIso (b, (c, d)) = ((b, c), d) := by
    rw [inv_idxIso, OrderIso.symm_apply_eq, prodAssoc_idxIso_apply_mk]
  have h₂ : (Iso.prod (prodComm X Y) (𝟙 Z)).idxIso ((b, c), d) = ((c, b), d) := by
    simp [Iso.prod_idxIso_apply_mk]
  have h₂₃ : (Iso.prod (prodComm X Y) (𝟙 Z) ≫ prodAssoc Y X Z).idxIso ((b, c), d) =
      (c, (b, d)) := by
    rw [comp_idxIso, OrderIso.trans_apply, h₂, prodAssoc_idxIso_apply_mk]
  have hi : (inv (prodAssoc X Y Z) ≫ Iso.prod (prodComm X Y) (𝟙 Z) ≫
      prodAssoc Y X Z).idxIso (b, (c, d)) = (c, (b, d)) := by
    rw [comp_idxIso, OrderIso.trans_apply, h₁, h₂₃]
  have hinner : (inv (prodAssoc X Y Z) ≫ Iso.prod (prodComm X Y) (𝟙 Z) ≫
      prodAssoc Y X Z).orientationEquiv hi
        (X.orientationProd (Y.prod Z) b (c, d) (y ⊗ₜ Y.orientationProd Z c d (z ⊗ₜ w))) =
      (-1 : ℤ) ^ (X.dim b * Y.dim c) •
        Y.orientationProd (X.prod Z) c (b, d) (z ⊗ₜ X.orientationProd Z b d (y ⊗ₜ w)) := by
    rw [Iso.orientationEquiv_comp _ _ h₁ h₂₃,
      Iso.orientationEquiv_comp _ _ h₂ (prodAssoc_idxIso_apply_mk c b d),
      LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      Iso.orientationEquiv_inv _ (prodAssoc_idxIso_apply_mk b c d),
      ← orientationEquiv_prodAssoc_orientationProd_tmul b c d y z w, LinearEquiv.symm_apply_apply,
      Iso.orientationEquiv_prod_orientationProd_tmul (prodComm X Y) (𝟙 Z)
        (prodComm_idxIso_apply_mk b c) (by simp : Iso.idxIso (𝟙 Z) d = d),
      orientationEquiv_prodComm_orientationProd_tmul, Iso.orientationEquiv_id,
      LinearEquiv.refl_apply, ← smul_tmul', map_zsmul, map_zsmul,
      orientationEquiv_prodAssoc_orientationProd_tmul]
  have h₁' := prodAssoc_idxIso_apply_mk (Z := Y.prod Z) a b (c, d)
  have h₂' : (Iso.prod (𝟙 W) (inv (prodAssoc X Y Z) ≫ Iso.prod (prodComm X Y) (𝟙 Z) ≫
      prodAssoc Y X Z)).idxIso (a, (b, (c, d))) = (a, (c, (b, d))) :=
    (Iso.prod_idxIso_apply_mk _ _ a _).trans (Prod.ext (by simp) hi)
  have h₃' : (inv (prodAssoc W Y (X.prod Z))).idxIso (a, (c, (b, d))) = ((a, c), (b, d)) := by
    rw [inv_idxIso, OrderIso.symm_apply_eq, prodAssoc_idxIso_apply_mk]
  have h₂₃' : (Iso.prod (𝟙 W) (inv (prodAssoc X Y Z) ≫ Iso.prod (prodComm X Y) (𝟙 Z) ≫
      prodAssoc Y X Z) ≫ inv (prodAssoc W Y (X.prod Z))).idxIso (a, (b, (c, d))) =
      ((a, c), (b, d)) := by
    rw [comp_idxIso, OrderIso.trans_apply, h₂', h₃']
  rw [Iso.orientationEquiv_congr (prodProdProdComm_def W X Y Z) _
      (by rw [comp_idxIso, OrderIso.trans_apply, h₁', h₂₃']),
    Iso.orientationEquiv_comp _ _ h₁' h₂₃', Iso.orientationEquiv_comp _ _ h₂' h₃',
    LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    orientationEquiv_prodAssoc_orientationProd_tmul,
    Iso.orientationEquiv_prod_orientationProd_tmul (𝟙 W) _ (by simp : Iso.idxIso (𝟙 W) a = a) hi,
    Iso.orientationEquiv_id, LinearEquiv.refl_apply, hinner, tmul_smul, map_zsmul, map_zsmul,
    Iso.orientationEquiv_inv _ (prodAssoc_idxIso_apply_mk (Z := X.prod Z) a c (b, d)),
    ← orientationEquiv_prodAssoc_orientationProd_tmul (Z := X.prod Z) a c (b, d) x z,
    LinearEquiv.symm_apply_apply]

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
  have hX : Iso.idxIso (𝟙 X) s = s := by rw [id_idxIso, OrderIso.refl_apply]
  have h₂ : (Iso.prod (𝟙 X) (prodComm Y Z)).idxIso ((s, (t, r)) : (X.prod (Y.prod Z)).Idx) =
      ((s, (r, t)) : (X.prod (Z.prod Y)).Idx) :=
    (Iso.prod_idxIso_apply_mk (𝟙 X) (prodComm Y Z) s ((t, r) : (Y.prod Z).Idx)).trans
      (Prod.ext hX (prodComm_idxIso_apply_mk t r))
  have h₃ := inv_prodAssoc_idxIso_apply_mk s r t
  -- `PLCell.prodRightComm` is this composite of associators and the symmetry, compared on points.
  have he : prodRightComm X Y Z =
      prodAssoc X Y Z ≫ Iso.prod (𝟙 X) (prodComm Y Z) ≫ inv (prodAssoc X Z Y) :=
    ConcreteCategory.hom_ext _ _ fun p ↦ by simp
  rw [Iso.orientationEquiv_congr he _ (by rw [← he, prodRightComm_idxIso_apply_mk]),
    Iso.orientationEquiv_comp _ _ (prodAssoc_idxIso_apply_mk s t r)
      (by rw [comp_idxIso, OrderIso.trans_apply, h₂, h₃]),
    Iso.orientationEquiv_comp _ _ h₂ h₃, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    orientationEquiv_prodAssoc_orientationProd_tmul,
    Iso.orientationEquiv_prod_orientationProd_tmul _ _ hX (prodComm_idxIso_apply_mk t r),
    Iso.orientationEquiv_id, LinearEquiv.refl_apply, orientationEquiv_prodComm_orientationProd_tmul,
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

end PLCell

end SymplecticGeometry

end
