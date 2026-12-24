/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Ring.ULift
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.PairHomology
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.ChangeOfCoefficients
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopHomology
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopCyclesMap
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffinePairHomology
public import Mathlib.Topology.Category.TopCat.Monoidal
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap
import SymplecticGeometry.Topology.Category.TopPair

/-!
# The orientation module of a stratum as relative singular homology

For a cell `X` (`SymplecticGeometry.PLCell`) and a stratum `s`, this file identifies the
orientation module `X.orientation s` with the singular homology, in degree `X.dim s` and with
integral coefficients, of the pair formed by the closed stratum `X.stratum ⁻¹' Iic s` and the
union of the closed strata below `s`, which is `X.stratum ⁻¹' Iio s` (the preimage of
`Set.biUnion_Iic_eq_Iio`). Singular homology depends only on the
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
* `SymplecticGeometry.PLCell.polyhedronPairIso`: the triangulation homeomorphism identifies the
  pair of polyhedra of subcomplexes `L ≤ M` with the pair of their images in the cell.
* `SymplecticGeometry.PLCell.realizationPolyhedronPairIso`: the pair of polyhedra of the
  subcomplex of a stratum `s` and of its boundary subcomplex is `closedStratumPair s`, since the
  union of the closed strata below `s` is the image of the polyhedron of the boundary subcomplex
  (`SymplecticGeometry.PLCell.preimage_Iio`).
* `SymplecticGeometry.PLCell.orientationEquivSingularHomology`: the orientation module of a stratum
  is the relative singular homology of that pair in the dimension of the stratum.
* `SymplecticGeometry.PLCell.realizationPolyhedronPairIsoOfDimEq`: the same identification as
  `SymplecticGeometry.PLCell.realizationPolyhedronPairIso`, with the boundary subcomplex taken in
  a degree equal to the dimension of the stratum.
* `SymplecticGeometry.PLCell.prodClosedStratumPairIso`: for strata `s` of `X` and `t` of `Y`, the
  product of the pairs of `s` and `t`, in the form of the target of
  `TopCat.singularHomologyCrossRelPair`, is the pair of `(s, t)` in the product of cells: the
  closed stratum of `(s, t)` is the product of the closed strata
  (`SymplecticGeometry.PLCell.prod_preimage_Iic`), and the union of the closed strata below it
  is `∂X_s × Y_t ∪ X_s × ∂Y_t` (`SymplecticGeometry.PLCell.prod_preimage_Iio`).

## Main results

* `SymplecticGeometry.PLCell.isZero_singularHomology_closedStratumPair`: the singular homology of
  the pair of a stratum `s` vanishes in degrees above `X.dim s`, since the subcomplex of `s` has
  no face with more than `X.dim s + 1` vertices.
* `SymplecticGeometry.PLCell.nontrivial_singularHomology_closedStratumPair`: it is nonzero in
  degree `X.dim s`, where it is the orientation module, of rank one.
* `SymplecticGeometry.PLCell.orientationEquivSingularHomology_ofEq_relativeTopCyclesMap`: for a
  simplicial map `g` into the triangulating complex of a cell that maps a complex `K` into the
  subcomplex of a stratum and its boundary subcomplex into that of the stratum, the singular class
  of the image of a relative top cycle of `K` is its affine singular class pushed forward by the
  map of pairs of polyhedra of `g`. It follows from the same statement for complexes,
  `relativeOrderedSimplicialHomologyIsoSingularHomology_hom_relativeTopCyclesMap` in the namespace
  `PreAbstractSimplicialComplex`.
* `SymplecticGeometry.PLCell.orientationEquivSingularHomology_relativeTopCyclesMap_of_comp`: if
  a map of pairs of closed strata of two cells is realized by a simplicial map of their
  triangulating complexes, then under the identifications with singular homology, the map of
  relative top cycles of the simplicial map is the map of singular homology of the map of pairs.
* `SymplecticGeometry.PLCell.orientationEquivSingularHomology_ofEq_cast`: the identification with
  singular homology, read in a degree equal to the dimension of the stratum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1, including
  products of cells
-/

public section

noncomputable section

open CategoryTheory Set

universe u

namespace SymplecticGeometry

namespace PLCell

open TauCeti PreAbstractSimplicialComplex

variable (X : PLCell.{u})

/-- A point lies in a closed stratum below `s` exactly when it corresponds, under the
triangulation homeomorphism, to a point of the polyhedron of the boundary subcomplex of the
subcomplex of `s`. -/
theorem stratum_lt_iff (x : X) (s : X.Idx) :
    X.stratum x < s ↔
      X.triangulation.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron
        X.triangulation.K ((X.subcomplex s).pseudomanifoldBoundary (X.dim s)) := by
  rw [AbstractSimplicialComplex.mem_realizationPolyhedron, X.mem_pseudomanifoldBoundary_iff]
  exact ⟨fun h ↦ ⟨_, h, X.support_e_symm_mem_subcomplex_stratum x⟩,
    fun ⟨t, ht, hx⟩ ↦ ((X.stratum_le_iff_support_mem x t).mpr hx).trans_lt ht⟩

/-- The union of the closed strata below `s` is the image, under the triangulation homeomorphism,
of the polyhedron of the boundary subcomplex of the subcomplex of `s`. -/
theorem preimage_Iio (s : X.Idx) :
    X.stratum ⁻¹' Iio s =
      X.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K
        ((X.subcomplex s).pseudomanifoldBoundary (X.dim s)) :=
  Set.ext fun x =>
    ((X.stratum_lt_iff x s).trans AbstractSimplicialComplex.mem_realizationPolyhedron).trans
      X.triangulation.mem_image_e_realizationPolyhedron.symm

/-- The pair formed by the closed stratum `X.stratum ⁻¹' Iic s` and the union
`X.stratum ⁻¹' Iio s` of the closed strata below `s` (the preimage of
`Set.biUnion_Iic_eq_Iio`). -/
abbrev closedStratumPair (s : X.Idx) : TopPair.{u} :=
  TopPair.ofInclusion (X := TopCat.of X) (s := X.stratum ⁻¹' Iio s) (t := X.stratum ⁻¹' Iic s)
    (preimage_mono Iio_subset_Iic_self)

/-- Two maps of pairs into `X.closedStratumPair s` are equal when, at every point, the
barycentric coordinates of their images under the inverse of the triangulation homeomorphism
agree. -/
theorem closedStratumPair_hom_ext {s : X.Idx} {P : TopPair.{u}} {f g : P ⟶ X.closedStratumPair s}
    (h : ∀ x, ⇑(X.triangulation.e.symm (TopPair.Hom.fst f x).val).val =
      ⇑(X.triangulation.e.symm (TopPair.Hom.fst g x).val).val) :
    f = g :=
  TopPair.ofInclusion_hom_ext fun x ↦
    X.triangulation.e.symm.injective <| Subtype.ext <| DFunLike.coe_injective (h x)

variable {X} in
/-- The triangulation homeomorphism identifies the pair of polyhedra of subcomplexes `L ≤ M` of
the triangulating complex, in its realization, with a pair `(B, A)` of subsets of `X`, when `B`
and `A` are the images of these polyhedra under the triangulation homeomorphism. -/
def polyhedronPairIso {L M : PreAbstractSimplicialComplex X.triangulation.ι} (hLM : L ≤ M)
    {A B : Set X} (hAB : A ⊆ B)
    (hB : B = X.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron _ M)
    (hA : A = X.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron _ L) :
    X.triangulation.K.realizationPolyhedronPair hLM ≅ TopPair.ofInclusion (X := TopCat.of X) hAB :=
  (TopPair.ofSubsetPreimageValIso
      (AbstractSimplicialComplex.realizationPolyhedron_mono (K := X.triangulation.K) hLM)).symm ≪≫
    TopPair.ofSubsetIso
      (X.triangulation.e.subtype fun y ↦ by rw [hB, X.triangulation.e.injective.mem_set_image])
      (fun y ↦ by
        simp only [mem_preimage, Homeomorph.subtype_apply_coe, hA,
          X.triangulation.e.injective.mem_set_image]) ≪≫
    TopPair.ofSubsetPreimageValIso _

variable {X} in
/-- On ambient spaces, `PLCell.polyhedronPairIso` is the triangulation homeomorphism. -/
@[simp]
theorem polyhedronPairIso_hom_fst_apply {L M : PreAbstractSimplicialComplex X.triangulation.ι}
    (hLM : L ≤ M) {A B : Set X} (hAB : A ⊆ B)
    (hB : B = X.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron _ M)
    (hA : A = X.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron _ L)
    (x : (X.triangulation.K.realizationPolyhedronPair hLM).fst) :
    (TopPair.Hom.fst (polyhedronPairIso hLM hAB hB hA).hom x).val = X.triangulation.e x.val := by
  rw [polyhedronPairIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetPreimageValIso_inv_fst,
    TopPair.ofSubsetPreimageValIso_hom_fst, TopPair.ofSubsetIso_hom,
    Category.id_comp, Category.comp_id]
  exact (congrArg Subtype.val (TopPair.ofSubsetMap_fst_apply _ _ x)).trans (by simp)

variable {X} in
/-- On ambient spaces, the inverse of `PLCell.polyhedronPairIso` is the inverse of the
triangulation homeomorphism. -/
@[simp]
theorem polyhedronPairIso_inv_fst_apply {L M : PreAbstractSimplicialComplex X.triangulation.ι}
    (hLM : L ≤ M) {A B : Set X} (hAB : A ⊆ B)
    (hB : B = X.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron _ M)
    (hA : A = X.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron _ L)
    (x : (TopPair.ofInclusion (X := TopCat.of X) hAB).fst) :
    (TopPair.Hom.fst (polyhedronPairIso hLM hAB hB hA).inv x).val =
      X.triangulation.e.symm x.val := by
  rw [polyhedronPairIso, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv,
    TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetPreimageValIso_inv_fst,
    TopPair.ofSubsetPreimageValIso_hom_fst, TopPair.ofSubsetIso_inv,
    Category.id_comp, Category.comp_id]
  exact (congrArg Subtype.val (TopPair.ofSubsetMap_fst_apply _ _ x)).trans (by simp)

/-- The triangulation homeomorphism identifies the pair of polyhedra of the subcomplex of `s` and
of its boundary subcomplex, in the realization of the triangulating complex, with the pair of the
closed stratum of `s` and the union of the closed strata below `s`. -/
def realizationPolyhedronPairIso (s : X.Idx) :
    X.triangulation.K.realizationPolyhedronPair
        ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s)) ≅
      X.closedStratumPair s :=
  polyhedronPairIso _ _ (X.preimage_Iic s) (X.preimage_Iio s)

/-- On ambient spaces, `PLCell.realizationPolyhedronPairIso` is the triangulation homeomorphism. -/
@[simp]
theorem realizationPolyhedronPairIso_hom_fst_apply (s : X.Idx)
    (x : (X.triangulation.K.realizationPolyhedronPair
      ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s))).fst) :
    (TopPair.Hom.fst (X.realizationPolyhedronPairIso s).hom x).val = X.triangulation.e x.val :=
  polyhedronPairIso_hom_fst_apply _ _ _ _ x

/-- On ambient spaces, the inverse of `PLCell.realizationPolyhedronPairIso` is the inverse of the
triangulation homeomorphism. -/
@[simp]
theorem realizationPolyhedronPairIso_inv_fst_apply (s : X.Idx) (x : (X.closedStratumPair s).fst) :
    (TopPair.Hom.fst (X.realizationPolyhedronPairIso s).inv x).val =
      X.triangulation.e.symm x.val :=
  polyhedronPairIso_inv_fst_apply _ _ _ _ x

/-- `PLCell.realizationPolyhedronPairIso` with the boundary subcomplex taken in a degree `n`
equal to `X.dim s`: the pair of polyhedra of the subcomplex of `s` and of its boundary subcomplex
in degree `n` is the pair of the closed stratum of `s` and the union of the closed strata below
`s`. -/
def realizationPolyhedronPairIsoOfDimEq (s : X.Idx) {n : ℕ} (hs : X.dim s = n) :
    X.triangulation.K.realizationPolyhedronPair
        ((X.subcomplex s).pseudomanifoldBoundary_le (k := n)) ≅
      X.closedStratumPair s :=
  polyhedronPairIso _ _ (X.preimage_Iic s) (hs ▸ X.preimage_Iio s)

/-- On ambient spaces, `PLCell.realizationPolyhedronPairIsoOfDimEq` is the triangulation
homeomorphism. -/
@[simp]
theorem realizationPolyhedronPairIsoOfDimEq_hom_fst_apply (s : X.Idx) {n : ℕ} (hs : X.dim s = n)
    (x : (X.triangulation.K.realizationPolyhedronPair
      ((X.subcomplex s).pseudomanifoldBoundary_le (k := n))).fst) :
    (TopPair.Hom.fst (X.realizationPolyhedronPairIsoOfDimEq s hs).hom x).val =
      X.triangulation.e x.val :=
  polyhedronPairIso_hom_fst_apply _ _ _ _ x

/-- In the degree `X.dim s` itself, `PLCell.realizationPolyhedronPairIsoOfDimEq` is
`PLCell.realizationPolyhedronPairIso`. -/
@[simp]
theorem realizationPolyhedronPairIsoOfDimEq_rfl (s : X.Idx) :
    X.realizationPolyhedronPairIsoOfDimEq s rfl = X.realizationPolyhedronPairIso s :=
  (rfl)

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
            TopPair.singularHomologyMapIso _
              (X.realizationPolyhedronPairIso s) _).toLinearEquiv.toAddEquiv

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
              (LinearEquiv.ofEq _ _ (orientation_def s) z)))) :=
  (rfl)

/-- `PLCell.orientationEquivSingularHomology_apply` read in a degree `n = X.dim s`: on a relative
top cycle `w` of the subcomplex of `s` in degree `n`, read in the orientation module of `s`, the
identification with singular homology, followed by the change of degree from `X.dim s` to `n`, is
the image under `PLCell.realizationPolyhedronPairIsoOfDimEq` of the relative singular class of
`w`. -/
theorem orientationEquivSingularHomology_ofEq_cast (s : X.Idx) {n : ℕ} (hs : X.dim s = n)
    (w : (X.subcomplex s).relativeTopCycles ℤ n) :
    ((X.closedStratumPair s).singularHomologyCongrDegreeIso
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) hs).hom.hom
      (X.orientationEquivSingularHomology s
        (LinearEquiv.ofEq _ _ (orientation_def s).symm (cast (by rw [hs]) w))) =
      (TopPair.singularHomologyMap (X.realizationPolyhedronPairIsoOfDimEq s hs).hom
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n).hom
        ((relativeOrderedSimplicialHomologyIsoSingularHomology X.triangulation.K (ULift.{u} ℤ)
            ((X.subcomplex s).pseudomanifoldBoundary_le (k := n)) n).hom.hom
          (relativeTopCyclesEquivHomology (X.subcomplex_le s)
            (fun _ hσ ↦ hs ▸ (X.isPseudomanifold s).isPure.card_le hσ)
            ((X.subcomplex s).relativeTopCyclesAddEquiv ULift.ringEquiv.symm n w))) := by
  subst hs
  rw [TopPair.singularHomologyCongrDegreeIso_refl, Iso.refl_hom, ModuleCat.hom_id,
    LinearMap.id_apply, orientationEquivSingularHomology_apply, cast_eq,
    realizationPolyhedronPairIsoOfDimEq_rfl, ← LinearEquiv.ofEq_symm (orientation_def s),
    LinearEquiv.apply_symm_apply]

section RelativeTopCyclesMap

open AbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {Y : PLCell.{u}}
  {t : Y.Idx}

/-- **The singular class of the image of a relative top cycle in an orientation module.** Let
`g` be a simplicial map from an abstract simplicial complex `K` on an ordered vertex type to the
triangulating complex of a cell `Y`, mapping `K` into the subcomplex of a stratum `t` and the
boundary subcomplex of `K`, in degree `Y.dim t`, into that of the subcomplex of `t`. For a
relative top cycle `z` of `K` in degree `Y.dim t`, the singular class of its image in the
orientation module of `t` is the image of the relative singular class of the affine singular
chain of `z` (with coefficients moved from `ℤ` to `ULift ℤ`) under the map of pairs of polyhedra
of `g` followed by the triangulation homeomorphism of `Y`. -/
theorem orientationEquivSingularHomology_ofEq_relativeTopCyclesMap
    (g : SimplicialMap K.toPreAbstractSimplicialComplex
      Y.triangulation.K.toPreAbstractSimplicialComplex)
    (hM : K.toPreAbstractSimplicialComplex.map g ≤ Y.subcomplex t)
    (hB : (K.toPreAbstractSimplicialComplex.pseudomanifoldBoundary (Y.dim t)).map g ≤
      (Y.subcomplex t).pseudomanifoldBoundary (Y.dim t))
    (hk : ∀ σ ∈ K.toPreAbstractSimplicialComplex, σ.card ≤ Y.dim t + 1)
    (z : K.toPreAbstractSimplicialComplex.relativeTopCycles ℤ (Y.dim t)) :
    Y.orientationEquivSingularHomology t
        (LinearEquiv.ofEq _ _ (orientation_def t).symm (relativeTopCyclesMap ℤ hM hB z)) =
      (TopPair.singularHomologyMap
          (realizationPolyhedronPairMap g (pseudomanifoldBoundary_le _ (Y.dim t))
              ((Y.subcomplex t).pseudomanifoldBoundary_le (k := Y.dim t)) hM hB ≫
            (Y.realizationPolyhedronPairIso t).hom)
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (Y.dim t)).hom
        ((HomologicalComplex.homologyMap
            (relativeAffineSingularChainMap (ULift.{u} ℤ)
              (pseudomanifoldBoundary_le _ (Y.dim t))) (Y.dim t)).hom
          (relativeTopCyclesEquivHomology le_rfl hk
            (relativeTopCyclesAddEquiv _ ULift.ringEquiv.symm (Y.dim t) z))) := by
  have hk' : ∀ σ ∈ Y.subcomplex t, σ.card ≤ Y.dim t + 1 :=
    fun _ hσ ↦ (Y.isPseudomanifold t).isPure.card_le hσ
  rw [orientationEquivSingularHomology_apply, ← LinearEquiv.ofEq_symm (orientation_def t),
    LinearEquiv.apply_symm_apply,
    relativeOrderedSimplicialHomologyIsoSingularHomology_hom_relativeTopCyclesMap le_rfl
      (Y.subcomplex_le t) hk hk' hM hB,
    relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap,
    TopPair.singularHomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

variable {X} in
/-- **Maps of pairs of closed strata realized by a simplicial map.** Let `g` be a simplicial map
of the triangulating complexes of cells `X` and `Y` that maps the subcomplex of a stratum `s` of
`X`, and its boundary subcomplex, into those of a stratum `t` of `Y` with `Y.dim t = X.dim s`, and
let `f` be a map of pairs of closed strata that is the map of pairs of polyhedra of `g` under the
identifications of these pairs with pairs of polyhedra. Then, under the identifications of the
orientation modules with singular homology, the map of relative top cycles of `g`, followed by
the change of degree from `Y.dim t` to `X.dim s`, is the map of singular homology induced by
`f`. -/
theorem orientationEquivSingularHomology_relativeTopCyclesMap_of_comp {s : X.Idx}
    (ht : Y.dim t = X.dim s)
    (g : SimplicialMap X.triangulation.K.toPreAbstractSimplicialComplex
      Y.triangulation.K.toPreAbstractSimplicialComplex)
    (hM : (X.subcomplex s).map g ≤ Y.subcomplex t)
    (hB : ((X.subcomplex s).pseudomanifoldBoundary (X.dim s)).map g ≤
      (Y.subcomplex t).pseudomanifoldBoundary (X.dim s))
    (f : X.closedStratumPair s ⟶ Y.closedStratumPair t)
    (hsq : (X.realizationPolyhedronPairIso s).hom ≫ f =
      realizationPolyhedronPairMap _ _ _ hM hB ≫
        (Y.realizationPolyhedronPairIsoOfDimEq t ht).hom)
    (z : X.orientation s) :
    ((Y.closedStratumPair t).singularHomologyCongrDegreeIso
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) ht).hom.hom
      (Y.orientationEquivSingularHomology t
        (LinearEquiv.ofEq _ _ (orientation_def t).symm (cast (by rw [ht])
          (relativeTopCyclesMap ℤ hM hB (LinearEquiv.ofEq _ _ (orientation_def s) z))))) =
      (TopPair.singularHomologyMap f (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s)).hom
        (X.orientationEquivSingularHomology s z) := by
  have hk : ∀ σ ∈ X.subcomplex s, σ.card ≤ X.dim s + 1 :=
    fun _ hσ ↦ (X.isPseudomanifold s).isPure.card_le hσ
  have hk' : ∀ σ ∈ Y.subcomplex t, σ.card ≤ X.dim s + 1 :=
    fun _ hσ ↦ ht ▸ (Y.isPseudomanifold t).isPure.card_le hσ
  symm
  rw [Y.orientationEquivSingularHomology_ofEq_cast t ht, orientationEquivSingularHomology_apply,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← TopPair.singularHomologyMap_comp, hsq,
    TopPair.singularHomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact congrArg (ModuleCat.Hom.hom _)
    (relativeOrderedSimplicialHomologyIsoSingularHomology_hom_relativeTopCyclesMap
      (X.subcomplex_le s) (Y.subcomplex_le t) hk hk' _ _ _ _).symm

end RelativeTopCyclesMap

/-- The singular homology of the pair of a closed stratum `s` and the union of the closed strata
below it vanishes in every degree above `X.dim s`, with coefficients in any ring. -/
theorem isZero_singularHomology_closedStratumPair (R : Type u) [Ring R] (s : X.Idx) {n : ℕ}
    (hn : X.dim s < n) :
    Limits.IsZero ((X.closedStratumPair s).singularHomology (ModuleCat.of R R) n) :=
  (ShortComplex.isZero_homology_of_isZero_X₂ _ <|
    isZero_relativeOrderedSimplicialChainComplex_X R _ _ fun _ hσ ↦ by
      have := (X.isPseudomanifold s).isPure.card_le hσ
      omega).of_iso
    (relativeOrderedSimplicialHomologyIsoSingularHomology X.triangulation.K R
        ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s)) n ≪≫
      TopPair.singularHomologyMapIso _ (X.realizationPolyhedronPairIso s) _).symm

/-- The singular homology, with coefficients in `ULift ℤ`, of the pair of a closed stratum `s`
and the union of the closed strata below it is nonzero in degree `X.dim s`: it is the orientation
module of `s`, which is free of rank one. -/
theorem nontrivial_singularHomology_closedStratumPair (s : X.Idx) :
    Nontrivial ↥((X.closedStratumPair s).singularHomology
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s) : ModuleCat.{u} (ULift.{u} ℤ)) :=
  have := Module.nontrivial_of_finrank_eq_succ (X.finrank_orientation s)
  (X.orientationEquivSingularHomology s).symm.nontrivial

section prod

variable (Y : PLCell.{u})

open MonoidalCategory CartesianMonoidalCategory

/-- **The pair of a product stratum is the product of the pairs.** For strata `s` of `X` and `t`
of `Y`, the product of the closed strata of `s` and `t`, with the subspace `A × Y_t ∪ X_s × B`
for the unions `A` and `B` of the closed strata below `s` and `t`, read in the closed strata, is
isomorphic to the pair of the closed stratum of `(s, t)` in the product of cells and the union of
the closed strata below `(s, t)`. On ambient spaces it is `(x, y) ↦ (x, y)`
(`SymplecticGeometry.PLCell.prodClosedStratumPairIso_hom_fst_apply`). The source is the target of
`TopCat.singularHomologyCrossRelPair` for the pairs `TopPair.ofSubset A` and `TopPair.ofSubset B`,
which are `X.closedStratumPair s` and `Y.closedStratumPair t` up to
`TopPair.ofSubsetPreimageValIso`. It is `TopPair.prodOfInclusionIso` for the identity of the
product. -/
def prodClosedStratumPairIso (s : X.Idx) (t : Y.Idx) :
    TopPair.ofSubset
        (fst (TopCat.of ↥(X.stratum ⁻¹' Iic s)) (TopCat.of ↥(Y.stratum ⁻¹' Iic t)) ⁻¹'
            (Subtype.val ⁻¹' (X.stratum ⁻¹' Iio s)) ∪
          snd (TopCat.of ↥(X.stratum ⁻¹' Iic s)) (TopCat.of ↥(Y.stratum ⁻¹' Iic t)) ⁻¹'
            (Subtype.val ⁻¹' (Y.stratum ⁻¹' Iio t))) ≅
      (X.prod Y).closedStratumPair (s, t) :=
  TopPair.prodOfInclusionIso (Homeomorph.refl (X × Y)) _
    (by rw [Homeomorph.refl_apply, preimage_id]; exact prod_preimage_Iic s t)
    fun x hx y hy ↦ by
      -- A point `(x, y)` of the product of the closed strata lies below `(s, t)` exactly when
      -- `x` lies below `s` or `y` below `t`, since `x ≤ s` and `y ≤ t`.
      rw [Homeomorph.refl_apply, id, prod_preimage_Iio, mem_union, mem_prod, mem_prod]
      exact or_congr (and_iff_left hy) (and_iff_right hx)

variable {X Y}

/-- On ambient spaces, `PLCell.prodClosedStratumPairIso` sends `(x, y)` to `(x, y)`. -/
-- The type of `Subtype.val` is given, and the point is `no_index`, so that `simp` uses this
-- lemma, as for `TopPair.coe_prodOfInclusionIso_hom_fst_apply`.
@[simp]
theorem prodClosedStratumPairIso_hom_fst_apply (s : X.Idx) (t : Y.Idx)
    (p : ↑(TopCat.of ↥(X.stratum ⁻¹' Iic s) ⊗ TopCat.of ↥(Y.stratum ⁻¹' Iic t))) :
    Subtype.val (α := X.prod Y)
        (no_index (TopPair.Hom.fst (X.prodClosedStratumPairIso Y s t).hom p)) =
      ((p.1.val, p.2.val) : X.prod Y) := by
  rw [prodClosedStratumPairIso, TopPair.coe_prodOfInclusionIso_hom_fst_apply,
    Homeomorph.refl_apply, id]

/-- On ambient spaces, the first coordinate of the inverse of `PLCell.prodClosedStratumPairIso`
at a point of the closed stratum of `(s, t)` is the first coordinate of the point. -/
-- The types of `Prod.fst` are given, and the point is `no_index`, so that `simp` uses this
-- lemma, as for `PLCell.prodClosedStratumPairIso_hom_fst_apply`.
@[simp]
theorem fst_prodClosedStratumPairIso_inv_fst_apply (s : X.Idx) (t : Y.Idx)
    (q : ((X.prod Y).closedStratumPair (s, t)).fst) :
    (Prod.fst (α := ↥(X.stratum ⁻¹' Iic s)) (β := ↥(Y.stratum ⁻¹' Iic t))
        (no_index (TopPair.Hom.fst (X.prodClosedStratumPairIso Y s t).inv q))).val =
      q.val.1 := by
  rw [prodClosedStratumPairIso, TopPair.fst_prodOfInclusionIso_inv_fst_apply,
    Homeomorph.refl_symm, Homeomorph.refl_apply, id]

/-- On ambient spaces, the second coordinate of the inverse of `PLCell.prodClosedStratumPairIso`
at a point of the closed stratum of `(s, t)` is the second coordinate of the point. -/
-- The types of `Prod.snd` are given, and the point is `no_index`, so that `simp` uses this
-- lemma, as for `PLCell.prodClosedStratumPairIso_hom_fst_apply`.
@[simp]
theorem snd_prodClosedStratumPairIso_inv_fst_apply (s : X.Idx) (t : Y.Idx)
    (q : ((X.prod Y).closedStratumPair (s, t)).fst) :
    (Prod.snd (α := ↥(X.stratum ⁻¹' Iic s)) (β := ↥(Y.stratum ⁻¹' Iic t))
        (no_index (TopPair.Hom.fst (X.prodClosedStratumPairIso Y s t).inv q))).val =
      q.val.2 := by
  rw [prodClosedStratumPairIso, TopPair.snd_prodOfInclusionIso_inv_fst_apply,
    Homeomorph.refl_symm, Homeomorph.refl_apply, id]

end prod

end PLCell

end SymplecticGeometry

end
