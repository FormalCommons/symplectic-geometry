/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.OrientationHomology
import SymplecticGeometry.AlgebraicTopology.ChainModel.StratumDim

/-!
# The pair of the lower strata of a cell relative to a codimension-one stratum

Let `X` be a cell (`SymplecticGeometry.PLCell`) with strata `t < s`. Write
`A = X.stratum ⁻¹' Iio s` for the union of the closed strata below `s`, and
`B = A \ X.stratum ⁻¹' {t}` for its part outside the open stratum of `t`. This file studies the
pair `(A, B)` and the inclusion of pairs `X.closedStratumPair t ⟶ (A, B)`.

When `X.dim s = X.dim t + 1`, no stratum lies strictly between `t` and `s`, so `B` is the union of
the closed strata `r < s` with `r ≠ t`. The triangulation homeomorphism then identifies `(A, B)`
with the pair of polyhedra of two subcomplexes of the triangulating complex: the boundary
subcomplex of the subcomplex of `s`, which is the union of the subcomplexes of the strata below
`s` (`PLCell.mem_pseudomanifoldBoundary_iff`), and the union of the subcomplexes of the strata
`r < s` with `r ≠ t`. This is `SymplecticGeometry.PLCell.lowerStrataPolyhedronPairIso`, built as
`SymplecticGeometry.PLCell.realizationPolyhedronPairIso` is for `closedStratumPair`.

Under these identifications, the inclusion `X.closedStratumPair t ⟶ (A, B)` is the map of pairs
of polyhedra induced by the identity of the triangulating complex, and so on singular homology it
is, by the naturality of `TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology`, the map of
relative ordered simplicial homology induced by the inclusions of subcomplexes. In degree
`X.dim t` this map is injective
(`TauCeti.mono_homologyMap_relativeOrderedSimplicialChainComplexMap`): the boundary subcomplex of
`s` has no face with `X.dim t + 2` vertices, and a face with `X.dim t + 1` vertices of the
subcomplex of `t` that lies in the subcomplex of a stratum `r` has `t ≤ r`
(`PLCell.le_of_card_eq_of_mem_subcomplex`), so it lies in that of no stratum `r < s` with
`r ≠ t`.

## Main definitions

* `SymplecticGeometry.PLCell.lowerStrataPair t s`: the pair `(A, B)` above.
* `SymplecticGeometry.PLCell.closedStratumPairToLowerStrataPair`: for `t < s`, the inclusion of
  pairs `X.closedStratumPair t ⟶ X.lowerStrataPair t s`.
* `SymplecticGeometry.PLCell.lowerStrataSubcomplex t s`: the union of the subcomplexes of the
  strata `r < s` with `r ≠ t`.
* `SymplecticGeometry.PLCell.lowerStrataPolyhedronPairIso`: for `X.dim s = X.dim t + 1`, the pair
  of polyhedra of the boundary subcomplex of `s` and of `lowerStrataSubcomplex t s` is
  `lowerStrataPair t s`.

## Main results

* `SymplecticGeometry.PLCell.closedStratumPairToLowerStrataPair_eq`: the inclusion of pairs is the
  map of pairs of polyhedra of the identity, under the two identifications with pairs of polyhedra.
* `SymplecticGeometry.PLCell.injective_singularHomologyMap_closedStratumPairToLowerStrataPair`:
  for `X.dim s = X.dim t + 1`, the inclusion of pairs is injective on singular homology in degree
  `X.dim t`, with coefficients in `ULift ℤ`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1–8.7.2
-/

public section

noncomputable section

open CategoryTheory Set

universe u

namespace SymplecticGeometry

namespace PLCell

open TauCeti PreAbstractSimplicialComplex AbstractSimplicialComplex

variable (X : PLCell.{u})

/-- The pair formed by the union `X.stratum ⁻¹' Iio s` of the closed strata below `s` and its
part `X.stratum ⁻¹' Iio s \ X.stratum ⁻¹' {t}` outside the open stratum of `t`. -/
abbrev lowerStrataPair (t s : X.Idx) : TopPair.{u} :=
  TopPair.ofInclusion (X := TopCat.of X) (s := X.stratum ⁻¹' Iio s \ X.stratum ⁻¹' {t})
    (t := X.stratum ⁻¹' Iio s) sdiff_subset

variable {X} in
/-- For `t < s`, the inclusion of the pair `X.closedStratumPair t` of the closed stratum of `t`
and the union of the closed strata below `t` into `X.lowerStrataPair t s`. -/
def closedStratumPairToLowerStrataPair {t s : X.Idx} (hts : t < s) :
    X.closedStratumPair t ⟶ X.lowerStrataPair t s :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion (preimage_mono (Iic_subset_Iio.mpr hts)))
    fun _ hx ↦ ⟨lt_trans hx hts, ne_of_lt hx⟩

variable {X} in
/-- On ambient spaces, `PLCell.closedStratumPairToLowerStrataPair` is the inclusion. -/
@[simp]
theorem coe_closedStratumPairToLowerStrataPair_fst_apply {t s : X.Idx} (hts : t < s)
    (x : (X.closedStratumPair t).fst) :
    (TopPair.Hom.fst (X.closedStratumPairToLowerStrataPair hts) x).val = x.val :=
  (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x)).trans (by simp)

/-- The union of the subcomplexes of the strata `r < s` with `r ≠ t`. -/
def lowerStrataSubcomplex (t s : X.Idx) : PreAbstractSimplicialComplex X.triangulation.ι where
  faces := {σ | ∃ r < s, r ≠ t ∧ σ ∈ X.subcomplex r}
  isRelLowerSet_faces := by
    rintro σ ⟨r, hrs, hrt, hσ⟩
    exact ⟨((X.subcomplex r).isRelLowerSet_faces hσ).1,
      fun τ hτσ hτ ↦ ⟨r, hrs, hrt, ((X.subcomplex r).isRelLowerSet_faces hσ).2 hτσ hτ⟩⟩

variable {X} in
/-- A face lies in `PLCell.lowerStrataSubcomplex t s` exactly when it lies in the subcomplex of a
stratum `r < s` with `r ≠ t`. -/
theorem mem_lowerStrataSubcomplex {t s : X.Idx} {σ : Finset X.triangulation.ι} :
    σ ∈ X.lowerStrataSubcomplex t s ↔ ∃ r < s, r ≠ t ∧ σ ∈ X.subcomplex r :=
  Iff.rfl

/-- The union of the subcomplexes of the strata `r < s` with `r ≠ t` lies in the boundary
subcomplex of the subcomplex of `s`. -/
theorem lowerStrataSubcomplex_le_pseudomanifoldBoundary (t s : X.Idx) :
    X.lowerStrataSubcomplex t s ≤ (X.subcomplex s).pseudomanifoldBoundary (X.dim s) :=
  fun σ ⟨r, hrs, _, hσ⟩ ↦ (X.mem_pseudomanifoldBoundary_iff s σ).mpr ⟨r, hrs, hσ⟩

variable {X} in
/-- If `X.dim s = X.dim t + 1`, a point lies in a closed stratum below `s` but not in the open
stratum of `t` exactly when its barycentric coordinates are supported on a face of
`PLCell.lowerStrataSubcomplex t s`. -/
theorem stratum_lt_and_ne_iff {t s : X.Idx} (hdim : X.dim s = X.dim t + 1) (x : X) :
    X.stratum x < s ∧ X.stratum x ≠ t ↔
      (X.triangulation.e.symm x).val.support ∈ X.lowerStrataSubcomplex t s := by
  refine ⟨fun ⟨hs, ht⟩ ↦ ⟨_, hs, ht, (X.stratum_le_iff x _).mp le_rfl⟩,
    fun ⟨r, hrs, hrt, hr⟩ ↦ ?_⟩
  have hxr := (X.stratum_le_iff x r).mpr hr
  refine ⟨hxr.trans_lt hrs, fun hxt ↦ ?_⟩
  have h₁ := X.dim_strictMono (lt_of_le_of_ne (hxt ▸ hxr) (Ne.symm hrt))
  have h₂ := X.dim_strictMono hrs
  omega

variable {X} in
/-- If `X.dim s = X.dim t + 1`, the triangulation homeomorphism identifies the pair of polyhedra
of the boundary subcomplex of the subcomplex of `s` and of `PLCell.lowerStrataSubcomplex t s`, in
the realization of the triangulating complex, with `X.lowerStrataPair t s`. -/
def lowerStrataPolyhedronPairIso {t s : X.Idx} (hdim : X.dim s = X.dim t + 1) :
    X.triangulation.K.realizationPolyhedronPair
        (X.lowerStrataSubcomplex_le_pseudomanifoldBoundary t s) ≅
      X.lowerStrataPair t s :=
  -- The inclusion of polyhedra is stated with `show` so that its type is the inclusion of sets
  -- itself, as in `realizationPolyhedronPair`: rewriting with
  -- `TopPair.ofSubsetPreimageValIso_inv_fst` in the lemmas below needs that form.
  (TopPair.ofSubsetPreimageValIso
      (show {x : X.triangulation.K.Realization |
          x.val.support ∈ X.lowerStrataSubcomplex t s} ⊆
          {x | x.val.support ∈ (X.subcomplex s).pseudomanifoldBoundary (X.dim s)} from
        fun _ hx ↦ X.lowerStrataSubcomplex_le_pseudomanifoldBoundary t s hx)).symm ≪≫
    TopPair.ofSubsetIso
      (X.triangulation.e.subtype fun y ↦ by
        simp only [mem_ofPred_eq, mem_preimage, mem_Iio, X.stratum_lt_iff,
          Homeomorph.symm_apply_apply])
      (fun y ↦ by
        simp only [mem_preimage, mem_ofPred_eq, Homeomorph.subtype_apply_coe, mem_sdiff,
          mem_Iio, mem_singleton_iff, stratum_lt_and_ne_iff hdim, Homeomorph.symm_apply_apply]) ≪≫
    TopPair.ofSubsetPreimageValIso _

variable {X} in
/-- On ambient spaces, `PLCell.lowerStrataPolyhedronPairIso` is the triangulation
homeomorphism. -/
@[simp]
theorem lowerStrataPolyhedronPairIso_hom_fst_apply {t s : X.Idx} (hdim : X.dim s = X.dim t + 1)
    (x : (X.triangulation.K.realizationPolyhedronPair
      (X.lowerStrataSubcomplex_le_pseudomanifoldBoundary t s)).fst) :
    (TopPair.Hom.fst (lowerStrataPolyhedronPairIso hdim).hom x).val =
      X.triangulation.e x.val := by
  rw [lowerStrataPolyhedronPairIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetPreimageValIso_inv_fst,
    TopPair.ofSubsetPreimageValIso_hom_fst, TopPair.ofSubsetIso_hom,
    Category.id_comp, Category.comp_id]
  exact (congrArg Subtype.val (TopPair.ofSubsetMap_fst_apply _ _ x)).trans (by simp)

variable {X} in
/-- On ambient spaces, the inverse of `PLCell.lowerStrataPolyhedronPairIso` is the inverse of the
triangulation homeomorphism. -/
@[simp]
theorem lowerStrataPolyhedronPairIso_inv_fst_apply {t s : X.Idx} (hdim : X.dim s = X.dim t + 1)
    (x : (X.lowerStrataPair t s).fst) :
    (TopPair.Hom.fst (lowerStrataPolyhedronPairIso hdim).inv x).val =
      X.triangulation.e.symm x.val := by
  rw [lowerStrataPolyhedronPairIso, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv,
    TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetPreimageValIso_inv_fst,
    TopPair.ofSubsetPreimageValIso_hom_fst, TopPair.ofSubsetIso_inv,
    Category.id_comp, Category.comp_id]
  exact (congrArg Subtype.val (TopPair.ofSubsetMap_fst_apply _ _ x)).trans (by simp)

variable {X} in
/-- The subcomplex of `t` lies in the boundary subcomplex of the subcomplex of `s`, for
`t < s`. -/
theorem subcomplex_le_pseudomanifoldBoundary {t s : X.Idx} (hts : t < s) :
    X.subcomplex t ≤ (X.subcomplex s).pseudomanifoldBoundary (X.dim s) :=
  fun σ hσ ↦ (X.mem_pseudomanifoldBoundary_iff s σ).mpr ⟨t, hts, hσ⟩

variable {X} in
/-- The boundary subcomplex of the subcomplex of `t` lies in `PLCell.lowerStrataSubcomplex t s`,
for `t < s`. -/
theorem pseudomanifoldBoundary_le_lowerStrataSubcomplex {t s : X.Idx} (hts : t < s) :
    (X.subcomplex t).pseudomanifoldBoundary (X.dim t) ≤ X.lowerStrataSubcomplex t s :=
  fun σ hσ ↦ by
    obtain ⟨r, hrt, hr⟩ := (X.mem_pseudomanifoldBoundary_iff t σ).mp hσ
    exact ⟨r, hrt.trans hts, hrt.ne, hr⟩

variable {X} in
/-- **The inclusion of pairs is a map of pairs of polyhedra.** If `X.dim s = X.dim t + 1`, then
under `PLCell.realizationPolyhedronPairIso` and `PLCell.lowerStrataPolyhedronPairIso`, the
inclusion `X.closedStratumPair t ⟶ X.lowerStrataPair t s` is the map of pairs of polyhedra induced
by the identity of the triangulating complex. -/
theorem closedStratumPairToLowerStrataPair_eq {t s : X.Idx} (hts : t < s)
    (hdim : X.dim s = X.dim t + 1)
    (hM : (X.subcomplex t).map
        (SimplicialMap.id X.triangulation.K.toPreAbstractSimplicialComplex) ≤
      (X.subcomplex s).pseudomanifoldBoundary (X.dim s))
    (hL : ((X.subcomplex t).pseudomanifoldBoundary (X.dim t)).map
        (SimplicialMap.id X.triangulation.K.toPreAbstractSimplicialComplex) ≤
      X.lowerStrataSubcomplex t s) :
    X.closedStratumPairToLowerStrataPair hts =
      (X.realizationPolyhedronPairIso t).inv ≫
        realizationPolyhedronPairMap _ _ _ hM hL ≫ (lowerStrataPolyhedronPairIso hdim).hom := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  apply Subtype.ext
  simp [TopPair.Hom.fst_comp]

variable {X} in
/-- **The inclusion of a closed stratum pair into the codimension-one pair is injective in
homology.** If `t < s` are strata of a cell `X` with `X.dim s = X.dim t + 1`, the inclusion of
pairs `X.closedStratumPair t ⟶ X.lowerStrataPair t s` induces an injective map of singular
homology in degree `X.dim t`, with coefficients in `ULift ℤ`, the integers in the universe of
`X`. -/
theorem injective_singularHomologyMap_closedStratumPairToLowerStrataPair {t s : X.Idx}
    (hts : t < s) (hdim : X.dim s = X.dim t + 1) :
    Function.Injective (TopPair.singularHomologyMap (X.closedStratumPairToLowerStrataPair hts)
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim t)).hom := by
  have hM : (X.subcomplex t).map
      (SimplicialMap.id X.triangulation.K.toPreAbstractSimplicialComplex) ≤
        (X.subcomplex s).pseudomanifoldBoundary (X.dim s) := by
    rw [SimplicialMap.coe_id, PreAbstractSimplicialComplex.map_id]
    exact subcomplex_le_pseudomanifoldBoundary hts
  have hL : ((X.subcomplex t).pseudomanifoldBoundary (X.dim t)).map
      (SimplicialMap.id X.triangulation.K.toPreAbstractSimplicialComplex) ≤
        X.lowerStrataSubcomplex t s := by
    rw [SimplicialMap.coe_id, PreAbstractSimplicialComplex.map_id]
    exact pseudomanifoldBoundary_le_lowerStrataSubcomplex hts
  -- The map of relative simplicial homology induced by the inclusions of subcomplexes is
  -- injective in degree `X.dim t`.
  have hmono : Mono (HomologicalComplex.homologyMap
      (relativeOrderedSimplicialChainComplexSimplicialMap (ULift.{u} ℤ) _ hM hL) (X.dim t)) := by
    rw [relativeOrderedSimplicialChainComplexSimplicialMap_id_eq_map _ hM hL
      (subcomplex_le_pseudomanifoldBoundary hts)
      (pseudomanifoldBoundary_le_lowerStrataSubcomplex hts)]
    refine mono_homologyMap_relativeOrderedSimplicialChainComplexMap _ _ _
      (fun σ hσ hc ↦ ?_) (fun σ hσ hc ⟨r, hrs, hrt, hr⟩ ↦ ?_)
    · have := card_le_of_mem_pseudomanifoldBoundary hσ
      omega
    · have h₁ := X.dim_strictMono
        (lt_of_le_of_ne (X.le_of_card_eq_of_mem_subcomplex hσ hc hr) (Ne.symm hrt))
      have h₂ := X.dim_strictMono hrs
      omega
  have hnat := relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality (ULift.{u} ℤ)
    _ ((X.subcomplex t).pseudomanifoldBoundary_le (k := X.dim t))
    (X.lowerStrataSubcomplex_le_pseudomanifoldBoundary t s) hM hL (X.dim t)
  replace hnat := (Iso.eq_inv_comp _).mpr hnat.symm
  have : Mono (TopPair.singularHomologyMap (X.closedStratumPairToLowerStrataPair hts)
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim t)) := by
    rw [closedStratumPairToLowerStrataPair_eq hts hdim hM hL, TopPair.singularHomologyMap_comp,
      TopPair.singularHomologyMap_comp, hnat]
    infer_instance
  exact (ModuleCat.mono_iff_injective _).mp this

end PLCell

end SymplecticGeometry

end
