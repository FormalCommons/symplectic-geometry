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

/-!
# Transport of product orientations along isomorphisms of products of cells

The orientation module of a stratum `(s, t)` of a product of cells `X.prod Y` is the tensor
product of the orientation modules of `s` and `t`, through the isomorphism
`SymplecticGeometry.PLCell.orientationProd`, which sends `z ⊗ w` to the signed staircase product
of the relative top cycles `z` and `w`. This file compares these isomorphisms with the transport
of orientation modules (`SymplecticGeometry.PLCell.Iso.orientationEquiv`) along the symmetry
`SymplecticGeometry.PLCell.prodComm X Y : (X.prod Y).Iso (Y.prod X)` and along the associator
`SymplecticGeometry.PLCell.prodAssoc X Y Z : ((X.prod Y).prod Z).Iso (X.prod (Y.prod Z))`, and
along products `SymplecticGeometry.PLCell.Iso.prod f g : (X.prod Y).Iso (X'.prod Y')` of
isomorphisms of cells.

In barycentric coordinates the symmetry and the associator are realizations of maps of vertices
that are strictly increasing on each face, so their barycentric coordinates are pushed forward
along these maps (`OrderedTriangulation.e_symm_val_of_realizationMap`), and the transport along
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
cross product of pairs is natural in maps of pairs
(`TopCat.singularHomologyCrossRelPair_naturality`). Since the dimensions of the strata of `X` and
of `X'` agree only propositionally, the comparison generalizes the degrees. No sign appears.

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
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_prod_orientationProd_tmul`: the transport
  along `f.prod g` of the product orientation `x ⊗ y` of `(s, t)` is the product orientation of
  the transports of `x` along `f` and of `y` along `g`.
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_prod_comp_orientationProd`: the same, as an
  equality of linear maps through `TensorProduct.map`.
* `SymplecticGeometry.PLCell.Iso.singularHomologyCrossRelPair_closedStratumPairHom_prod`: the
  cross product of the pairs of closed strata, carried to the pair of a product stratum, is natural
  in isomorphisms of cells.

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
      prod_e_symm_prodComm_val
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


/-! ### Products of isomorphisms of cells -/

section IsoProd

open CategoryTheory MonoidalCategory Set

variable {X' Y' : PLCell.{u}}

/-- **The pair of a product stratum is natural in isomorphisms of cells.** For isomorphisms of
cells `f : X.Iso X'` and `g : Y.Iso Y'` with `f.idxIso s = s'` and `g.idxIso t = t'`, the
identification `PLCell.prodClosedStratumPairIso` of the product of the pairs of `s` and `t` with
the pair of `(s, t)`, followed by the map of pairs of `f.prod g`, is the product of the maps of
pairs of `f` and `g`, followed by the same identification for `s'` and `t'`. -/
theorem prodClosedStratumPairIso_hom_comp_closedStratumPairHom_prod (f : X.Iso X')
    (g : Y.Iso Y') {s : X.Idx} {t : Y.Idx} {s' : X'.Idx} {t' : Y'.Idx}
    (hs : f.idxIso s = s') (ht : g.idxIso t = t') (h : (f.prod g).idxIso (s, t) = (s', t'))
    (hf : MapsTo (TopPair.Hom.fst (f.closedStratumPairHom hs))
      (Subtype.val ⁻¹' (X.stratum ⁻¹' Iio s)) (Subtype.val ⁻¹' (X'.stratum ⁻¹' Iio s')))
    (hg : MapsTo (TopPair.Hom.fst (g.closedStratumPairHom ht))
      (Subtype.val ⁻¹' (Y.stratum ⁻¹' Iio t)) (Subtype.val ⁻¹' (Y'.stratum ⁻¹' Iio t'))) :
    (X.prodClosedStratumPairIso Y s t).hom ≫ (f.prod g).closedStratumPairHom h =
      TopPair.ofSubsetMap (TopPair.Hom.fst (f.closedStratumPairHom hs) ⊗ₘ
          TopPair.Hom.fst (g.closedStratumPairHom ht))
        (TopCat.mapsTo_tensorHom_preimage_union _ _ hf hg) ≫
        (X'.prodClosedStratumPairIso Y' s' t').hom := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext p
  refine Subtype.ext ?_
  simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  rw [Iso.closedStratumPairHom_fst_apply, prodClosedStratumPairIso_hom_fst_apply,
    prodClosedStratumPairIso_hom_fst_apply, TopPair.ofSubsetMap_fst_apply, TopCat.tensor_apply,
    Iso.prod_apply_mk, Iso.closedStratumPairHom_fst_apply, Iso.closedStratumPairHom_fst_apply]

/-- **The cross product of the pairs of closed strata is natural in isomorphisms of cells.** For
isomorphisms of cells `f : X.Iso X'` and `g : Y.Iso Y'` with `f.idxIso s = s'` and
`g.idxIso t = t'`, the cross product of pairs `TopCat.singularHomologyCrossRelPair` of classes of
the pairs of `s` and `t`, read in the closed strata by `TopPair.ofSubsetPreimageValIso` and carried
to the pair of `(s, t)` by the unitor of the coefficients and `PLCell.prodClosedStratumPairIso`,
and then moved to the pair of `(s', t')` by the map of pairs of `f.prod g`, is the cross product of
the images of the classes under the maps of pairs of `f` and `g`, carried to the pair of
`(s', t')` in the same way. All degrees are those of `s` and `t`. -/
theorem Iso.singularHomologyCrossRelPair_closedStratumPairHom_prod (f : X.Iso X')
    (g : Y.Iso Y') {s : X.Idx} {t : Y.Idx} {s' : X'.Idx} {t' : Y'.Idx}
    (hs : f.idxIso s = s') (ht : g.idxIso t = t') (h : (f.prod g).idxIso (s, t) = (s', t')) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of X)
          (preimage_mono (f := X.stratum) Iio_subset_Iic_self)).inv
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s) ⊗ₘ
        TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of Y)
          (preimage_mono (f := Y.stratum) Iio_subset_Iic_self)).inv
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (Y.dim t)) ≫
      TopCat.singularHomologyCrossRelPair (TopCat.of ↥(X.stratum ⁻¹' Iic s))
        (TopCat.of ↥(Y.stratum ⁻¹' Iic t)) (Subtype.val ⁻¹' (X.stratum ⁻¹' Iio s))
        (Subtype.val ⁻¹' (Y.stratum ⁻¹' Iio t)) (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s) (Y.dim t)
        ((X.prod Y).dim (s, t)) rfl ≫
      TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{u} (ULift.{u} ℤ)))).hom _ _ ≫
      TopPair.singularHomologyMap (X.prodClosedStratumPairIso Y s t).hom
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) _ ≫
      TopPair.singularHomologyMap ((f.prod g).closedStratumPairHom h)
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
      TopCat.singularHomologyCrossRelPair (TopCat.of ↥(X'.stratum ⁻¹' Iic s'))
        (TopCat.of ↥(Y'.stratum ⁻¹' Iic t')) (Subtype.val ⁻¹' (X'.stratum ⁻¹' Iio s'))
        (Subtype.val ⁻¹' (Y'.stratum ⁻¹' Iio t')) (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s) (Y.dim t)
        ((X.prod Y).dim (s, t)) rfl ≫
      TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{u} (ULift.{u} ℤ)))).hom _ _ ≫
      TopPair.singularHomologyMap (X'.prodClosedStratumPairIso Y' s' t').hom
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) _ := by
  have hf : MapsTo (TopPair.Hom.fst (f.closedStratumPairHom hs))
      (Subtype.val ⁻¹' (X.stratum ⁻¹' Iio s)) (Subtype.val ⁻¹' (X'.stratum ⁻¹' Iio s')) := by
    simpa only [TopPair.range_ofInclusion_map] using
      TopPair.mapsTo_range_map (f.closedStratumPairHom hs)
  have hg : MapsTo (TopPair.Hom.fst (g.closedStratumPairHom ht))
      (Subtype.val ⁻¹' (Y.stratum ⁻¹' Iio t)) (Subtype.val ⁻¹' (Y'.stratum ⁻¹' Iio t')) := by
    simpa only [TopPair.range_ofInclusion_map] using
      TopPair.mapsTo_range_map (g.closedStratumPairHom ht)
  have nat := TopCat.singularHomologyCrossRelPair_naturality
    (X' := TopCat.of ↥(X'.stratum ⁻¹' Iic s')) (Y' := TopCat.of ↥(Y'.stratum ⁻¹' Iic t'))
    (TopCat.of ↥(X.stratum ⁻¹' Iic s)) (TopCat.of ↥(Y.stratum ⁻¹' Iic t))
    (Subtype.val ⁻¹' (X.stratum ⁻¹' Iio s)) (Subtype.val ⁻¹' (Y.stratum ⁻¹' Iio t))
    (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
    (X.dim s) (Y.dim t) ((X.prod Y).dim (s, t)) rfl
    (TopPair.Hom.fst (f.closedStratumPairHom hs)) hf
    (TopPair.Hom.fst (g.closedStratumPairHom ht)) hg
  simp only [← TopPair.singularHomologyMap_comp]
  rw [← TopPair.ofSubsetPreimageValIso_inv_comp_ofSubsetMap _ _ (f.closedStratumPairHom hs),
    ← TopPair.ofSubsetPreimageValIso_inv_comp_ofSubsetMap _ _ (g.closedStratumPairHom ht),
    prodClosedStratumPairIso_hom_comp_closedStratumPairHom_prod f g hs ht h hf hg]
  simp only [TopPair.singularHomologyMap_comp]
  rw [← tensorHom_comp_tensorHom, Category.assoc, reassoc_of% nat,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc]
  -- the coefficients `ModuleCat.of (ULift ℤ) (ULift ℤ)` are the monoidal unit by definition
  rfl

/-- **Product orientations and products of isomorphisms of cells**, on pure tensors. For
isomorphisms of cells `f : X.Iso X'` and `g : Y.Iso Y'` with `f.idxIso s = s'` and
`g.idxIso t = t'`, and orientations `x` of `s` and `y` of `t`, the transport along `f.prod g` of
the product orientation `x ⊗ y` of `(s, t)` (`PLCell.orientationProd`) is the product orientation
of `(s', t')` of the transports of `x` along `f` and of `y` along `g`. No sign appears. -/
theorem Iso.orientationEquiv_prod_orientationProd_tmul (f : X.Iso X') (g : Y.Iso Y')
    {s : X.Idx} {t : Y.Idx} {s' : X'.Idx} {t' : Y'.Idx} (hs : f.idxIso s = s')
    (ht : g.idxIso t = t') (h : (f.prod g).idxIso (s, t) = (s', t'))
    (x : X.orientation s) (y : Y.orientation t) :
    (f.prod g).orientationEquiv h (X.orientationProd Y s t (x ⊗ₜ y)) =
      X'.orientationProd Y' s' t' (f.orientationEquiv hs x ⊗ₜ g.orientationEquiv ht y) := by
  have hdX : X.dim s = X'.dim s' := by rw [← hs, dim_idxIso]
  have hdY : Y.dim t = Y'.dim t' := by rw [← ht, dim_idxIso]
  apply ((X'.prod Y').orientationEquivSingularHomology (s', t')).injective
  rw [orientationEquivSingularHomology_orientationEquiv _ h
      (show (X.prod Y).dim (s, t) = (X'.prod Y').dim (s', t') by rw [prod_dim, prod_dim, hdX, hdY])
      rfl,
    orientationEquivSingularHomology_orientationProd_tmul,
    orientationEquivSingularHomology_orientationProd_tmul,
    orientationEquivSingularHomology_orientationEquiv f hs hdX rfl,
    orientationEquivSingularHomology_orientationEquiv g ht hdY rfl]
  simp only [TopPair.singularHomologyCongrDegreeIso_inv, eqToHom_refl, ModuleCat.hom_id,
    LinearMap.id_apply]
  -- The degrees of the strata of `X`, `Y` and of `X'`, `Y'` agree only propositionally:
  -- generalize those of `X'` and `Y'`, then compare the two sides in a common degree.
  have key : ∀ (p q n : ℕ) (hp : X.dim s = p) (hq : Y.dim t = q)
      (hn : (X.prod Y).dim (s, t) = n) (hpq : p + q = n),
      (TopPair.singularHomologyMap ((f.prod g).closedStratumPairHom h)
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n).hom
        ((((X.prod Y).closedStratumPair (s, t)).singularHomologyCongrDegreeIso
            (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) hn).hom.hom
          ((TopCat.singularHomologyCrossRelPair (TopCat.of ↥(X.stratum ⁻¹' Iic s))
              (TopCat.of ↥(Y.stratum ⁻¹' Iic t)) (Subtype.val ⁻¹' (X.stratum ⁻¹' Iio s))
              (Subtype.val ⁻¹' (Y.stratum ⁻¹' Iio t)) (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
              (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s) (Y.dim t)
              ((X.prod Y).dim (s, t)) rfl ≫
            TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{u} (ULift.{u} ℤ)))).hom _ _ ≫
            TopPair.singularHomologyMap (X.prodClosedStratumPairIso Y s t).hom
              (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) _).hom
            ((TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of X)
                  (preimage_mono (f := X.stratum) Iio_subset_Iic_self)).inv
                  (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s)).hom
                (X.orientationEquivSingularHomology s x) ⊗ₜ
              (TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of Y)
                  (preimage_mono (f := Y.stratum) Iio_subset_Iic_self)).inv
                  (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (Y.dim t)).hom
                (Y.orientationEquivSingularHomology t y)))) =
      (TopCat.singularHomologyCrossRelPair (TopCat.of ↥(X'.stratum ⁻¹' Iic s'))
          (TopCat.of ↥(Y'.stratum ⁻¹' Iic t')) (Subtype.val ⁻¹' (X'.stratum ⁻¹' Iio s'))
          (Subtype.val ⁻¹' (Y'.stratum ⁻¹' Iio t')) (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) p q n hpq ≫
        TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{u} (ULift.{u} ℤ)))).hom _ _ ≫
        TopPair.singularHomologyMap (X'.prodClosedStratumPairIso Y' s' t').hom
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) _).hom
        ((TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of X')
              (preimage_mono (f := X'.stratum) Iio_subset_Iic_self)).inv
              (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) p).hom
            ((TopPair.singularHomologyMap (f.closedStratumPairHom hs)
                (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) p).hom
              (((X.closedStratumPair s).singularHomologyCongrDegreeIso
                  (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) hp).hom.hom
                (X.orientationEquivSingularHomology s x))) ⊗ₜ
          (TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of Y')
              (preimage_mono (f := Y'.stratum) Iio_subset_Iic_self)).inv
              (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) q).hom
            ((TopPair.singularHomologyMap (g.closedStratumPairHom ht)
                (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) q).hom
              (((Y.closedStratumPair t).singularHomologyCongrDegreeIso
                  (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) hq).hom.hom
                (Y.orientationEquivSingularHomology t y)))) := by
    rintro _ _ _ rfl rfl rfl _
    simp only [TopPair.singularHomologyCongrDegreeIso_hom, eqToHom_refl, ModuleCat.hom_id,
      LinearMap.id_apply]
    have hmor := ConcreteCategory.congr_hom
      (Iso.singularHomologyCrossRelPair_closedStratumPairHom_prod f g hs ht h)
      (X.orientationEquivSingularHomology s x ⊗ₜ Y.orientationEquivSingularHomology t y)
    simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at hmor
    exact hmor
  exact key _ _ _ hdX hdY _ rfl

/-- **Product orientations and products of isomorphisms of cells.** For isomorphisms of cells
`f : X.Iso X'` and `g : Y.Iso Y'` with `f.idxIso s = s'` and `g.idxIso t = t'`, the product
isomorphism `PLCell.orientationProd` at `(s, t)` followed by the transport along `f.prod g` is the
tensor product of the transports along `f` and `g` followed by the product isomorphism at
`(s', t')`. -/
theorem Iso.orientationEquiv_prod_comp_orientationProd (f : X.Iso X') (g : Y.Iso Y')
    {s : X.Idx} {t : Y.Idx} {s' : X'.Idx} {t' : Y'.Idx} (hs : f.idxIso s = s')
    (ht : g.idxIso t = t') (h : (f.prod g).idxIso (s, t) = (s', t')) :
    ((f.prod g).orientationEquiv h).toLinearMap ∘ₗ (X.orientationProd Y s t).toLinearMap =
      (X'.orientationProd Y' s' t').toLinearMap ∘ₗ
        TensorProduct.map (f.orientationEquiv hs).toLinearMap (g.orientationEquiv ht).toLinearMap :=
  TensorProduct.ext' fun x y ↦ Iso.orientationEquiv_prod_orientationProd_tmul f g hs ht h x y

end IsoProd

end PLCell

end SymplecticGeometry

end
