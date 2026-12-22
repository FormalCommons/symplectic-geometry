/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.ProdPair
public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.RelativeHomologyCross
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.RelativeTopHomology

/-!
# Product orientations and the singular cross product of pairs

Let `X` and `Y` be cells, `s` a stratum of `X` and `t` a stratum of `Y`. The orientation module
of the stratum `(s, t)` of the product cell `X.prod Y` is the tensor product of those of `s` and
`t` (`SymplecticGeometry.PLCell.orientationProd`), and each orientation module is the relative
singular homology of the pair of its closed stratum and the union of the closed strata below it
(`SymplecticGeometry.PLCell.orientationEquivSingularHomology`). This file shows that the two
agree: under these identifications, `orientationProd` is the cross product of pairs
`TopCat.singularHomologyCrossRelPair`, followed by the unitor `ℤ ⊗ ℤ ≅ ℤ` on coefficients (in the
universe of the cells) and by the identification of the product of the pairs of `s` and `t` with
the pair of `(s, t)` (`SymplecticGeometry.PLCell.prodClosedStratumPairIso`).

So, read in singular homology, the product of orientations is an operation on the pairs of closed
strata that makes no reference to the triangulations; the transport of orientations along
isomorphisms of cells, which goes through singular homology, can then be compared with it.

The proof combines three comparisons:

* in top-degree relative homology, the image of `z ⊗ w` under `orientationProd` is the class of
  the relative staircase product of the cycles of `z` and `w`
  (`IsPseudomanifold.relativeTopCyclesEquivHomology_relativeTopCyclesTensorEquiv_tmul`, in
  `PreAbstractSimplicialComplex`);
* the simplicial–singular comparison carries the relative staircase product to the cross product
  of pairs of the polyhedra
  (`singularHomologyCrossRelPair_relativeOrderedSimplicialHomologyIsoSingularHomology`, in
  `TauCeti.OrderedSimplicialChain`);
* read through the product triangulation, the pair of polyhedra of the staircase product is the
  product of the pairs of `s` and `t`
  (`orderedProdLexPolyhedronPairIso_hom_comp_realizationPolyhedronPairIso_hom`, in
  `SymplecticGeometry.PLCell`);

together with the naturality of the cross product of pairs in maps of pairs and of the
simplicial–singular comparison in inclusions of pairs.

## Main results

* `SymplecticGeometry.PLCell.orientationEquivSingularHomology_orientationProd_tmul`: the class of
  the product orientation of `z` and `w` is the cross product of the classes of `z` and `w`.
* `SymplecticGeometry.PLCell.singularHomologyCrossRelPair_realizationPolyhedronPairIso`: the
  cross product of the pairs of polyhedra, carried to the pair of `(s, t)` through the product
  triangulation, is the cross product of the pairs of closed strata.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953]
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Set TensorProduct

universe u

namespace SymplecticGeometry

namespace PLCell

open TauCeti PreAbstractSimplicialComplex OrderedSimplicialChain

variable {X Y : PLCell.{u}}

/-- **The cross product of pairs read through the triangulations.** For strata `s` of `X` and `t`
of `Y`, the cross product of the pairs of polyhedra of `s` and `t`, each read in the polyhedron of
its subcomplex, followed by the unitor of the coefficients, by
`orderedProdLexPolyhedronPairIso`, by the inclusion of pairs and by the triangulation
identification `(X.prod Y).realizationPolyhedronPairIso (s, t)`, is the cross product of the pairs
of closed strata of `s` and `t`, after the triangulation identifications
`PLCell.realizationPolyhedronPairIso` of `s` and `t` read in the closed strata, followed by the
unitor of the coefficients and by `PLCell.prodClosedStratumPairIso`. -/
theorem singularHomologyCrossRelPair_realizationPolyhedronPairIso (s : X.Idx) (t : Y.Idx) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso
        (X := TopCat.of (AbstractSimplicialComplex.Realization X.triangulation.K))
        (AbstractSimplicialComplex.realizationPolyhedron_mono
          ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s)))).inv
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s) ⊗ₘ
      TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso
        (X := TopCat.of (AbstractSimplicialComplex.Realization Y.triangulation.K))
        (AbstractSimplicialComplex.realizationPolyhedron_mono
          ((Y.subcomplex t).pseudomanifoldBoundary_le (k := Y.dim t)))).inv
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (Y.dim t)) ≫
      TopCat.singularHomologyCrossRelPair
        (TopCat.of (AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K
          (X.subcomplex s)))
        (TopCat.of (AbstractSimplicialComplex.realizationPolyhedron Y.triangulation.K
          (Y.subcomplex t)))
        (Subtype.val ⁻¹' AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K
          ((X.subcomplex s).pseudomanifoldBoundary (X.dim s)))
        (Subtype.val ⁻¹' AbstractSimplicialComplex.realizationPolyhedron Y.triangulation.K
          ((Y.subcomplex t).pseudomanifoldBoundary (Y.dim t)))
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
        (X.dim s) (Y.dim t) ((X.prod Y).dim (s, t)) rfl ≫
      TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{u} (ULift.{u} ℤ)))).hom _ _ ≫
      TopPair.singularHomologyMap (X.triangulation.K.orderedProdLexPolyhedronPairIso
        Y.triangulation.K (PreAbstractSimplicialComplex.finite_faces _)
        ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s))
        ((Y.subcomplex t).pseudomanifoldBoundary_le (k := Y.dim t))).hom
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) _ ≫
      TopPair.singularHomologyMap (TopPair.ofInclusionInclusion _ _
        (X.realizationPolyhedron_orderedProdLex_sup_subset_prod_pseudomanifoldBoundary Y s t)
        subset_rfl) (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) _ ≫
      TopPair.singularHomologyMap ((X.prod Y).realizationPolyhedronPairIso (s, t)).hom
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) ((X.prod Y).dim (s, t)) =
    ((TopPair.singularHomologyMap (X.realizationPolyhedronPairIso s).hom
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s) ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of X)
          (preimage_mono (f := X.stratum) Iio_subset_Iic_self)).inv
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s)) ⊗ₘ
      (TopPair.singularHomologyMap (Y.realizationPolyhedronPairIso t).hom
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (Y.dim t) ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of Y)
          (preimage_mono (f := Y.stratum) Iio_subset_Iic_self)).inv
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (Y.dim t))) ≫
      TopCat.singularHomologyCrossRelPair (TopCat.of ↥(X.stratum ⁻¹' Iic s))
        (TopCat.of ↥(Y.stratum ⁻¹' Iic t)) (Subtype.val ⁻¹' (X.stratum ⁻¹' Iio s))
        (Subtype.val ⁻¹' (Y.stratum ⁻¹' Iio t)) (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s) (Y.dim t)
        ((X.prod Y).dim (s, t)) rfl ≫
      TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{u} (ULift.{u} ℤ)))).hom _ _ ≫
      TopPair.singularHomologyMap (X.prodClosedStratumPairIso Y s t).hom
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) _ := by
  have hfX : MapsTo (TopPair.Hom.fst (X.realizationPolyhedronPairIso s).hom)
      (Subtype.val ⁻¹' AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K
        ((X.subcomplex s).pseudomanifoldBoundary (X.dim s)))
      (Subtype.val ⁻¹' (X.stratum ⁻¹' Iio s)) := by
    simpa only [TopPair.range_ofInclusion_map] using
      TopPair.mapsTo_range_map (X.realizationPolyhedronPairIso s).hom
  have hfY : MapsTo (TopPair.Hom.fst (Y.realizationPolyhedronPairIso t).hom)
      (Subtype.val ⁻¹' AbstractSimplicialComplex.realizationPolyhedron Y.triangulation.K
        ((Y.subcomplex t).pseudomanifoldBoundary (Y.dim t)))
      (Subtype.val ⁻¹' (Y.stratum ⁻¹' Iio t)) := by
    simpa only [TopPair.range_ofInclusion_map] using
      TopPair.mapsTo_range_map (Y.realizationPolyhedronPairIso t).hom
  have nat := TopCat.singularHomologyCrossRelPair_naturality
    (X' := TopCat.of ↥(X.stratum ⁻¹' Iic s)) (Y' := TopCat.of ↥(Y.stratum ⁻¹' Iic t))
    (TopCat.of (AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K
      (X.subcomplex s)))
    (TopCat.of (AbstractSimplicialComplex.realizationPolyhedron Y.triangulation.K
      (Y.subcomplex t)))
    (Subtype.val ⁻¹' AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K
      ((X.subcomplex s).pseudomanifoldBoundary (X.dim s)))
    (Subtype.val ⁻¹' AbstractSimplicialComplex.realizationPolyhedron Y.triangulation.K
      ((Y.subcomplex t).pseudomanifoldBoundary (Y.dim t)))
    (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
    (X.dim s) (Y.dim t) ((X.prod Y).dim (s, t)) rfl
    (TopPair.Hom.fst (X.realizationPolyhedronPairIso s).hom) hfX
    (TopPair.Hom.fst (Y.realizationPolyhedronPairIso t).hom) hfY
  simp only [← TopPair.singularHomologyMap_comp]
  rw [orderedProdLexPolyhedronPairIso_hom_comp_realizationPolyhedronPairIso_hom,
    ← TopPair.ofSubsetPreimageValIso_inv_comp_ofSubsetMap _ _ _ hfX,
    ← TopPair.ofSubsetPreimageValIso_inv_comp_ofSubsetMap _ _ _ hfY]
  simp only [TopPair.singularHomologyMap_comp]
  rw [← tensorHom_comp_tensorHom, Category.assoc, reassoc_of% nat,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc]
  -- the coefficients `ModuleCat.of (ULift ℤ) (ULift ℤ)` are the monoidal unit by definition
  rfl

/-- **Product orientations are cross products of pairs.** For strata `s` of `X` and `t` of `Y`
and orientations `z` of `s` and `w` of `t`, the relative singular class
(`PLCell.orientationEquivSingularHomology`) of the product orientation
`X.orientationProd Y s t (z ⊗ₜ w)` of `(s, t)` is the cross product of pairs
`TopCat.singularHomologyCrossRelPair` of the classes of `z` and `w`, each read in the closed
stratum by `TopPair.ofSubsetPreimageValIso`, followed by the unitor of the coefficients and by the
identification `PLCell.prodClosedStratumPairIso` of the product of the pairs of `s` and `t` with
the pair of `(s, t)`. -/
theorem orientationEquivSingularHomology_orientationProd_tmul (s : X.Idx) (t : Y.Idx)
    (z : X.orientation s) (w : Y.orientation t) :
    (X.prod Y).orientationEquivSingularHomology (s, t) (X.orientationProd Y s t (z ⊗ₜ w)) =
      (TopCat.singularHomologyCrossRelPair (TopCat.of ↥(X.stratum ⁻¹' Iic s))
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
            (X.orientationEquivSingularHomology s z) ⊗ₜ
          (TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of Y)
              (preimage_mono (f := Y.stratum) Iio_subset_Iic_self)).inv
              (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (Y.dim t)).hom
            (Y.orientationEquivSingularHomology t w)) := by
  -- Cycles representing the classes of `z` and `w` in top-degree relative homology.
  set e : ℤ ≃+* ULift.{u} ℤ := ULift.ringEquiv.symm
  set CX := relativeOrderedSimplicialChainComplex X.triangulation.K (ULift.{u} ℤ) (X.subcomplex s)
    ((X.subcomplex s).pseudomanifoldBoundary (X.dim s))
  set CY := relativeOrderedSimplicialChainComplex Y.triangulation.K (ULift.{u} ℤ) (Y.subcomplex t)
    ((Y.subcomplex t).pseudomanifoldBoundary (Y.dim t))
  set yX := relativeTopCyclesToRelativeChain (X.subcomplex_le s) (X.dim s)
    ((X.subcomplex s).relativeTopCyclesAddEquiv e (X.dim s)
      (LinearEquiv.ofEq _ _ (orientation_def s) z))
  set yY := relativeTopCyclesToRelativeChain (Y.subcomplex_le t) (Y.dim t)
    ((Y.subcomplex t).relativeTopCyclesAddEquiv e (Y.dim t)
      (LinearEquiv.ofEq _ _ (orientation_def t) w))
  have hyX := (mem_range_relativeTopCyclesToRelativeChain_iff (X.subcomplex_le s) yX).mp ⟨_, rfl⟩
  have hyY := (mem_range_relativeTopCyclesToRelativeChain_iff (Y.subcomplex_le t) yY).mp ⟨_, rfl⟩
  have ha := CX.iCycles_moduleCatCyclesMk _ yX _ rfl hyX
  have hb := CY.iCycles_moduleCatCyclesMk _ yY _ rfl hyY
  have hπa := homologyπ_eq_relativeTopCyclesEquivHomology (X.subcomplex_le s)
    (fun _ hσ ↦ (X.isPseudomanifold s).isPure.card_le hσ) ha
  have hπb := homologyπ_eq_relativeTopCyclesEquivHomology (Y.subcomplex_le t)
    (fun _ hσ ↦ (Y.isPseudomanifold t).isPure.card_le hσ) hb
  have key := IsPseudomanifold.relativeTopCyclesEquivHomology_relativeTopCyclesTensorEquiv_tmul
    (X.isPseudomanifold s) (Y.isPseudomanifold t) e (X.subcomplex_le s) (Y.subcomplex_le t)
    _ _ ha hb
  rw [orientationEquivSingularHomology_apply, ofEq_orientationProd_tmul]
  -- the subcomplex, the dimension and the triangulating complex of the stratum `(s, t)` of the
  -- product cell are those of `key` only after unfolding `PLCell.prod`
  erw [key]
  have hX := (X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s)
  have hY := (Y.subcomplex t).pseudomanifoldBoundary_le (k := Y.dim t)
  have nat := ConcreteCategory.congr_hom
    (relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality_inclusion
      (K := X.triangulation.K.orderedProdLex Y.triangulation.K) (R := ULift.{u} ℤ)
      (orderedProdLex_sup_orderedProdLex_le hX hY)
      (((X.prod Y).subcomplex (s, t)).pseudomanifoldBoundary_le (k := (X.prod Y).dim (s, t)))
      le_rfl (pseudomanifoldBoundary_orderedProdLex (X.isPseudomanifold s).isPure
        (Y.isPseudomanifold t).isPure).ge (X.dim s + Y.dim t))
    ((relativeOrderedSimplicialChainComplex (X.triangulation.K.orderedProdLex Y.triangulation.K)
      (ULift.{u} ℤ) ((X.subcomplex s).orderedProdLex (Y.subcomplex t))
      (((X.subcomplex s).pseudomanifoldBoundary (X.dim s)).orderedProdLex (Y.subcomplex t) ⊔
        (X.subcomplex s).orderedProdLex
          ((Y.subcomplex t).pseudomanifoldBoundary (Y.dim t)))).homologyπ
      (X.dim s + Y.dim t)
      (OrderedSimplicialChain.relativeStaircaseProdCycles _ _ _ _ _ (X.dim s) (Y.dim t) _ rfl
        (CX.moduleCatCyclesMk yX _ rfl hyX) (CY.moduleCatCyclesMk yY _ rfl hyY)))
  simp only [ConcreteCategory.comp_apply] at nat
  -- as for `key`
  erw [nat]
  rw [← singularHomologyCrossRelPair_relativeOrderedSimplicialHomologyIsoSingularHomology
    (PreAbstractSimplicialComplex.finite_faces _) hX hY]
  rw [hπa, hπb, orientationEquivSingularHomology_apply, orientationEquivSingularHomology_apply]
  have hmor' := fun u v ↦ ConcreteCategory.congr_hom
    (singularHomologyCrossRelPair_realizationPolyhedronPairIso (X := X) (Y := Y) s t) (u ⊗ₜ v)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at hmor'
  exact hmor' _ _

end PLCell

end SymplecticGeometry

end
