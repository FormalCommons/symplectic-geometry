/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Ring.ULift
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.PairHomology
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.ChangeOfCoefficients
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopHomology

/-!
# The orientation module of a stratum as relative singular homology

For a cell `X` (`SymplecticGeometry.PLCell`) and a stratum `s`, this file identifies the
orientation module `X.orientation s` with the singular homology, in degree `X.dim s` and with
integral coefficients, of the pair formed by the closed stratum `X.stratum ⁻¹' Iic s` and the
union of the closed strata below `s`, which is `X.stratum ⁻¹' Iio s`
(`SymplecticGeometry.PLCell.preimage_Iio_eq_iUnion`). Singular homology depends only on the
topology of the pair, not on the triangulation.

The identification is the composite of three steps:

* the relative top cycles of the subcomplex of `s` are the homology in their top degree of the
  relative ordered chain complex of the pair formed by that subcomplex and its boundary subcomplex
  (`PreAbstractSimplicialComplex.relativeTopCyclesEquivHomology`);
* that homology is the relative singular homology of the pair of polyhedra
  (`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology`);
* the triangulation homeomorphism carries the polyhedron of the subcomplex of `s` onto the closed
  stratum (`SymplecticGeometry.PLCell.preimage_Iic`), and the polyhedron of its boundary
  subcomplex onto the union of the lower closed strata, since that boundary subcomplex is the
  union of the subcomplexes of the strata below `s` (`PLCell.mem_pseudomanifoldBoundary_iff`)
  (`SymplecticGeometry.PLCell.realizationPolyhedronPairIso`).

The comparison with singular homology takes its coefficient ring in the universe of the space,
while `X.orientation s` has coefficients in `ℤ : Type`. So the singular homology here has
coefficients in `ULift ℤ`, and the relative top cycles are first moved from `ℤ` to `ULift ℤ`
coefficientwise (`PreAbstractSimplicialComplex.relativeTopCyclesAddEquiv`).

## Main definitions

* `SymplecticGeometry.PLCell.closedStratumPair`: the pair of a closed stratum and the union of the
  closed strata below it.
* `SymplecticGeometry.PLCell.realizationPolyhedronPairIso`: the pair of polyhedra of the
  subcomplex of a stratum and of its boundary subcomplex is that pair.
* `SymplecticGeometry.PLCell.orientationEquivSingularHomology`: the orientation module of a stratum
  is the relative singular homology of that pair in the dimension of the stratum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory Set

universe u

namespace SymplecticGeometry

namespace PLCell

open TauCeti PreAbstractSimplicialComplex

variable (X : PLCell.{u})

/-- A point lies in a closed stratum below `s` exactly when its barycentric coordinates are
supported on a face of the boundary subcomplex of the subcomplex of `s`. -/
theorem stratum_lt_iff (x : X) (s : X.Idx) :
    X.stratum x < s ↔
      (X.triangulation.e.symm x).val.support ∈
        (X.subcomplex s).pseudomanifoldBoundary (X.dim s) := by
  rw [X.mem_pseudomanifoldBoundary_iff]
  exact ⟨fun h ↦ ⟨_, h, (X.stratum_le_iff x _).mp le_rfl⟩,
    fun ⟨t, ht, hx⟩ ↦ ((X.stratum_le_iff x t).mpr hx).trans_lt ht⟩

/-- The points of the strata below `s` form the union of the closed strata below `s`. -/
theorem preimage_Iio_eq_iUnion (s : X.Idx) :
    X.stratum ⁻¹' Iio s = ⋃ t < s, X.stratum ⁻¹' Iic t := by
  ext x
  simp only [mem_preimage, mem_Iio, mem_iUnion, mem_Iic, exists_prop]
  exact ⟨fun h ↦ ⟨_, h, le_rfl⟩, fun ⟨_, ht, hx⟩ ↦ hx.trans_lt ht⟩

/-- The pair formed by the closed stratum `X.stratum ⁻¹' Iic s` and the union
`X.stratum ⁻¹' Iio s` of the closed strata below `s` (`PLCell.preimage_Iio_eq_iUnion`). -/
abbrev closedStratumPair (s : X.Idx) : TopPair.{u} :=
  TopPair.ofInclusion (X := TopCat.of X) (s := X.stratum ⁻¹' Iio s) (t := X.stratum ⁻¹' Iic s)
    (preimage_mono Iio_subset_Iic_self)

/-- The triangulation homeomorphism identifies the pair of polyhedra of the subcomplex of `s` and
of its boundary subcomplex, in the realization of the triangulating complex, with the pair of the
closed stratum of `s` and the union of the closed strata below `s`. -/
def realizationPolyhedronPairIso (s : X.Idx) :
    X.triangulation.K.realizationPolyhedronPair
        ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s)) ≅
      X.closedStratumPair s :=
  (TopPair.ofSubsetPreimageValIso _).symm ≪≫
    TopPair.ofSubsetIso
      (X.triangulation.e.subtype fun y ↦ by
        simp only [mem_ofPred_eq, mem_preimage, mem_Iic, X.stratum_le_iff,
          Homeomorph.symm_apply_apply])
      (fun y ↦ by
        simp only [mem_preimage, mem_ofPred_eq, Homeomorph.subtype_apply_coe, mem_Iio,
          X.stratum_lt_iff, Homeomorph.symm_apply_apply]) ≪≫
    TopPair.ofSubsetPreimageValIso _

/-- **The orientation module of a stratum is relative singular homology.** The orientation module
of the stratum `s` of a cell `X` is the singular homology, in degree `X.dim s`, of the pair formed
by the closed stratum `X.stratum ⁻¹' Iic s` and the union `X.stratum ⁻¹' Iio s` of the closed
strata below `s`, with coefficients in `ULift ℤ`, the integers in the universe of `X`. It is the
composite of the change of coefficients from `ℤ` to `ULift ℤ`, the identification of the relative
top cycles with the top-degree relative ordered simplicial homology, its comparison with the
relative singular homology of the pair of polyhedra, and the map induced by the triangulation
homeomorphism. -/
def orientationEquivSingularHomology (s : X.Idx) :
    X.orientation s ≃ₗ[ℤ]
      ↥((X.closedStratumPair s).singularHomology (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
        (X.dim s) : ModuleCat.{u} (ULift.{u} ℤ)) :=
  AddEquiv.toIntLinearEquiv <|
    (LinearEquiv.ofEq _ _ (orientation_def s)).toAddEquiv.trans <|
      ((X.subcomplex s).relativeTopCyclesAddEquiv ULift.ringEquiv.symm (X.dim s)).trans <|
        (relativeTopCyclesEquivHomology (X.subcomplex_le s)
            fun _ hσ ↦ (X.isPseudomanifold s).isPure.card_le hσ).toAddEquiv.trans <|
          (relativeOrderedSimplicialHomologyIsoSingularHomology X.triangulation.K (ULift.{u} ℤ)
              ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s)) (X.dim s) ≪≫
            eqToIso (TopPair.singularHomologyFunctor_obj _ _ _).symm ≪≫
            (TopPair.singularHomologyFunctor (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
              (X.dim s)).mapIso (X.realizationPolyhedronPairIso s) ≪≫
            eqToIso (TopPair.singularHomologyFunctor_obj _ _ _)).toLinearEquiv.toAddEquiv

/-- `PLCell.orientationEquivSingularHomology` sends `z` to the image, under the map of singular
homology induced by `PLCell.realizationPolyhedronPairIso`, of the relative singular class that
`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology` assigns to the top-degree relative
homology class of `z`, with its coefficients moved from `ℤ` to `ULift ℤ`. -/
theorem orientationEquivSingularHomology_apply (s : X.Idx) (z : X.orientation s) :
    X.orientationEquivSingularHomology s z =
      (TopPair.singularHomologyMap (X.realizationPolyhedronPairIso s).hom
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s)).hom
        ((relativeOrderedSimplicialHomologyIsoSingularHomology X.triangulation.K (ULift.{u} ℤ)
            ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s)) (X.dim s)).hom.hom
          (relativeTopCyclesEquivHomology (X.subcomplex_le s)
            (fun _ hσ ↦ (X.isPseudomanifold s).isPure.card_le hσ)
            ((X.subcomplex s).relativeTopCyclesAddEquiv ULift.ringEquiv.symm (X.dim s)
              (LinearEquiv.ofEq _ _ (orientation_def s) z)))) := by
  simp [orientationEquivSingularHomology]

end PLCell

end SymplecticGeometry

end
