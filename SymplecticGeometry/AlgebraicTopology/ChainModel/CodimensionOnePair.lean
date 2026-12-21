/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Homology
import SymplecticGeometry.AlgebraicTopology.ChainModel.StratumDim
import SymplecticGeometry.Topology.Category.TopPair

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
`r < s` with `r ≠ t`. This is `SymplecticGeometry.PLCell.lowerStrataPolyhedronPairIso`, an
instance of `SymplecticGeometry.PLCell.polyhedronPairIso`, as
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
* `SymplecticGeometry.PLCell.closedStratumPairToLowerStrataPair_singularHomology_naturality`: on
  singular homology, through these identifications, the inclusion of pairs is the map of relative
  ordered simplicial homology induced by the inclusions of subcomplexes.
* `SymplecticGeometry.PLCell.injective_singularHomologyMap_closedStratumPairToLowerStrataPair`:
  for `X.dim s = X.dim t + 1`, the inclusion of pairs is injective on singular homology in degree
  `X.dim t`, with coefficients in any ring.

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
  TopPair.ofInclusionInclusion _ _ (fun _ hx ↦ ⟨lt_trans hx hts, ne_of_lt hx⟩)
    (preimage_mono (Iic_subset_Iio.mpr hts))

variable {X} in
/-- On ambient spaces, `PLCell.closedStratumPairToLowerStrataPair` is the inclusion. -/
@[simp]
theorem coe_closedStratumPairToLowerStrataPair_fst_apply {t s : X.Idx} (hts : t < s)
    (x : (X.closedStratumPair t).fst) :
    (TopPair.Hom.fst (X.closedStratumPairToLowerStrataPair hts) x).val = x.val :=
  TopPair.ofInclusionInclusion_fst_apply ..

/-- The union of the subcomplexes of the strata `r < s` with `r ≠ t`. -/
def lowerStrataSubcomplex (t s : X.Idx) : PreAbstractSimplicialComplex X.triangulation.ι :=
  ⨆ (r) (_ : r < s ∧ r ≠ t), X.subcomplex r

theorem lowerStrataSubcomplex_def (t s : X.Idx) :
    X.lowerStrataSubcomplex t s = ⨆ (r) (_ : r < s ∧ r ≠ t), X.subcomplex r :=
  (rfl)

variable {X} in
/-- A face lies in `PLCell.lowerStrataSubcomplex t s` exactly when it lies in the subcomplex of a
stratum `r < s` with `r ≠ t`. -/
theorem mem_lowerStrataSubcomplex {t s : X.Idx} {σ : Finset X.triangulation.ι} :
    σ ∈ X.lowerStrataSubcomplex t s ↔ ∃ r < s, r ≠ t ∧ σ ∈ X.subcomplex r := by
  simp only [lowerStrataSubcomplex_def, mem_iSup₂, exists_prop, and_assoc]

/-- The union of the subcomplexes of the strata `r < s` with `r ≠ t` lies in the boundary
subcomplex of the subcomplex of `s`. -/
theorem lowerStrataSubcomplex_le_pseudomanifoldBoundary (t s : X.Idx) :
    X.lowerStrataSubcomplex t s ≤ (X.subcomplex s).pseudomanifoldBoundary (X.dim s) :=
  iSup₂_le fun r hr σ hσ ↦ (X.mem_pseudomanifoldBoundary_iff s σ).mpr ⟨r, hr.1, hσ⟩

variable {X} in
/-- If `X.dim s = X.dim t + 1`, a point lies in a closed stratum below `s` but not in the open
stratum of `t` exactly when it corresponds, under the triangulation homeomorphism, to a point of
the polyhedron of `PLCell.lowerStrataSubcomplex t s`. -/
theorem stratum_lt_and_ne_iff {t s : X.Idx} (hdim : X.dim s = X.dim t + 1) (x : X) :
    X.stratum x < s ∧ X.stratum x ≠ t ↔
      X.triangulation.e.symm x ∈ AbstractSimplicialComplex.realizationPolyhedron
        X.triangulation.K (X.lowerStrataSubcomplex t s) := by
  rw [AbstractSimplicialComplex.mem_realizationPolyhedron, mem_lowerStrataSubcomplex]
  refine ⟨fun ⟨hs, ht⟩ ↦
      ⟨_, hs, ht, mem_realizationPolyhedron.mp ((X.stratum_le_iff x _).mp le_rfl)⟩,
    fun ⟨r, hrs, hrt, hr⟩ ↦ ?_⟩
  have hxr := (X.stratum_le_iff x r).mpr (mem_realizationPolyhedron.mpr hr)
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
  polyhedronPairIso _ _ (X.preimage_Iio s) <| Set.ext fun x =>
    ((stratum_lt_and_ne_iff hdim x).trans mem_realizationPolyhedron).trans
      X.triangulation.mem_image_e_realizationPolyhedron.symm

variable {X} in
/-- On ambient spaces, `PLCell.lowerStrataPolyhedronPairIso` is the triangulation
homeomorphism. -/
@[simp]
theorem lowerStrataPolyhedronPairIso_hom_fst_apply {t s : X.Idx} (hdim : X.dim s = X.dim t + 1)
    (x : (X.triangulation.K.realizationPolyhedronPair
      (X.lowerStrataSubcomplex_le_pseudomanifoldBoundary t s)).fst) :
    (TopPair.Hom.fst (lowerStrataPolyhedronPairIso hdim).hom x).val =
      X.triangulation.e x.val :=
  polyhedronPairIso_hom_fst_apply _ _ _ _ x

variable {X} in
/-- On ambient spaces, the inverse of `PLCell.lowerStrataPolyhedronPairIso` is the inverse of the
triangulation homeomorphism. -/
@[simp]
theorem lowerStrataPolyhedronPairIso_inv_fst_apply {t s : X.Idx} (hdim : X.dim s = X.dim t + 1)
    (x : (X.lowerStrataPair t s).fst) :
    (TopPair.Hom.fst (lowerStrataPolyhedronPairIso hdim).inv x).val =
      X.triangulation.e.symm x.val :=
  polyhedronPairIso_inv_fst_apply _ _ _ _ x

variable {X} in
/-- The boundary subcomplex of the subcomplex of `t` lies in `PLCell.lowerStrataSubcomplex t s`,
for `t < s`. -/
theorem pseudomanifoldBoundary_le_lowerStrataSubcomplex {t s : X.Idx} (hts : t < s) :
    (X.subcomplex t).pseudomanifoldBoundary (X.dim t) ≤ X.lowerStrataSubcomplex t s :=
  fun σ hσ ↦ by
    obtain ⟨r, hrt, hr⟩ := (X.mem_pseudomanifoldBoundary_iff t σ).mp hσ
    exact mem_lowerStrataSubcomplex.mpr ⟨r, hrt.trans hts, hrt.ne, hr⟩

variable {X} in
/-- For `t < s`, the image of the subcomplex of `t` under the identity of the triangulating
complex lies in the boundary subcomplex of the subcomplex of `s`. -/
theorem subcomplex_map_id_le_pseudomanifoldBoundary {t s : X.Idx} (hts : t < s) :
    (X.subcomplex t).map (SimplicialMap.id X.triangulation.K.toPreAbstractSimplicialComplex) ≤
      (X.subcomplex s).pseudomanifoldBoundary (X.dim s) := by
  rw [SimplicialMap.coe_id, PreAbstractSimplicialComplex.map_id]
  exact X.subcomplex_le_pseudomanifoldBoundary hts

variable {X} in
/-- For `t < s`, the image of the boundary subcomplex of the subcomplex of `t` under the identity
of the triangulating complex lies in `PLCell.lowerStrataSubcomplex t s`. -/
theorem pseudomanifoldBoundary_map_id_le_lowerStrataSubcomplex {t s : X.Idx} (hts : t < s) :
    ((X.subcomplex t).pseudomanifoldBoundary (X.dim t)).map
        (SimplicialMap.id X.triangulation.K.toPreAbstractSimplicialComplex) ≤
      X.lowerStrataSubcomplex t s := by
  rw [SimplicialMap.coe_id, PreAbstractSimplicialComplex.map_id]
  exact pseudomanifoldBoundary_le_lowerStrataSubcomplex hts

variable {X} in
/-- **The inclusion of pairs is a map of pairs of polyhedra.** If `X.dim s = X.dim t + 1`, then
under `PLCell.realizationPolyhedronPairIso` and `PLCell.lowerStrataPolyhedronPairIso`, the
inclusion `X.closedStratumPair t ⟶ X.lowerStrataPair t s` is the map of pairs of polyhedra induced
by the identity of the triangulating complex. -/
theorem closedStratumPairToLowerStrataPair_eq {t s : X.Idx} (hts : t < s)
    (hdim : X.dim s = X.dim t + 1) :
    X.closedStratumPairToLowerStrataPair hts =
      (X.realizationPolyhedronPairIso t).inv ≫
        realizationPolyhedronPairMap _ _ _ (subcomplex_map_id_le_pseudomanifoldBoundary hts)
          (pseudomanifoldBoundary_map_id_le_lowerStrataSubcomplex hts) ≫
        (lowerStrataPolyhedronPairIso hdim).hom := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  apply Subtype.ext
  simp [TopPair.Hom.fst_comp]

variable {X} in
/-- **The inclusion of pairs on singular homology, through simplicial homology.** If
`X.dim s = X.dim t + 1`, then in every degree `n` the map of singular homology induced by the
inclusion `X.closedStratumPair t ⟶ X.lowerStrataPair t s`, read through the identifications
`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology` followed by
`PLCell.realizationPolyhedronPairIso` and `PLCell.lowerStrataPolyhedronPairIso`, is the map of
relative ordered simplicial homology induced by the inclusions of subcomplexes
`X.subcomplex t ≤ ∂(X.subcomplex s)` and `∂(X.subcomplex t) ≤ X.lowerStrataSubcomplex t s`. -/
theorem closedStratumPairToLowerStrataPair_singularHomology_naturality (R : Type u) [Ring R]
    {t s : X.Idx} (hts : t < s) (hdim : X.dim s = X.dim t + 1) (n : ℕ) :
    (relativeOrderedSimplicialHomologyIsoSingularHomology X.triangulation.K R
        ((X.subcomplex t).pseudomanifoldBoundary_le (k := X.dim t)) n).hom ≫
      TopPair.singularHomologyMap (X.realizationPolyhedronPairIso t).hom (ModuleCat.of R R) n ≫
      TopPair.singularHomologyMap (X.closedStratumPairToLowerStrataPair hts)
        (ModuleCat.of R R) n =
    HomologicalComplex.homologyMap
        (relativeOrderedSimplicialChainComplexMap (K := X.triangulation.K) R
          (X.subcomplex_le_pseudomanifoldBoundary hts)
          (pseudomanifoldBoundary_le_lowerStrataSubcomplex hts)) n ≫
      (relativeOrderedSimplicialHomologyIsoSingularHomology X.triangulation.K R
        (X.lowerStrataSubcomplex_le_pseudomanifoldBoundary t s) n).hom ≫
      TopPair.singularHomologyMap (lowerStrataPolyhedronPairIso hdim).hom (ModuleCat.of R R) n := by
  have hnat := relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality R
    _ ((X.subcomplex t).pseudomanifoldBoundary_le (k := X.dim t))
    (X.lowerStrataSubcomplex_le_pseudomanifoldBoundary t s)
    (subcomplex_map_id_le_pseudomanifoldBoundary hts)
    (pseudomanifoldBoundary_map_id_le_lowerStrataSubcomplex hts) n
  rw [relativeOrderedSimplicialChainComplexSimplicialMap_id_eq_map _ _ _
    (X.subcomplex_le_pseudomanifoldBoundary hts)
    (pseudomanifoldBoundary_le_lowerStrataSubcomplex hts)] at hnat
  rw [reassoc_of% hnat, ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
    closedStratumPairToLowerStrataPair_eq hts hdim, Iso.hom_inv_id_assoc]

variable {X} in
/-- **The inclusion of a closed stratum pair into the codimension-one pair is injective in
homology.** If `t < s` are strata of a cell `X` with `X.dim s = X.dim t + 1`, the inclusion of
pairs `X.closedStratumPair t ⟶ X.lowerStrataPair t s` induces an injective map of singular
homology in degree `X.dim t`, with coefficients in any ring `R` in the universe of `X`. -/
theorem injective_singularHomologyMap_closedStratumPairToLowerStrataPair (R : Type u) [Ring R]
    {t s : X.Idx} (hts : t < s) (hdim : X.dim s = X.dim t + 1) :
    Function.Injective (TopPair.singularHomologyMap (X.closedStratumPairToLowerStrataPair hts)
      (ModuleCat.of R R) (X.dim t)).hom := by
  -- The map of relative simplicial homology induced by the inclusions of subcomplexes is
  -- injective in degree `X.dim t`.
  have hmono : Mono (HomologicalComplex.homologyMap
      (relativeOrderedSimplicialChainComplexMap (K := X.triangulation.K) R
        (X.subcomplex_le_pseudomanifoldBoundary hts)
        (pseudomanifoldBoundary_le_lowerStrataSubcomplex hts)) (X.dim t)) := by
    refine mono_homologyMap_relativeOrderedSimplicialChainComplexMap _ _ _
      (fun σ hσ hc ↦ ?_) (fun σ hσ hc hl ↦ ?_)
    · have := card_le_of_mem_pseudomanifoldBoundary hσ
      omega
    · obtain ⟨r, hrs, hrt, hr⟩ := mem_lowerStrataSubcomplex.mp hl
      have h₁ := X.dim_strictMono
        (lt_of_le_of_ne (X.le_of_card_eq_of_mem_subcomplex hσ hc hr) (Ne.symm hrt))
      have h₂ := X.dim_strictMono hrs
      omega
  have hsq := closedStratumPairToLowerStrataPair_singularHomology_naturality R hts hdim (X.dim t)
  rw [← Iso.eq_inv_comp, ← TopPair.singularHomologyMapIso_hom, ← Iso.eq_inv_comp] at hsq
  have : Mono (TopPair.singularHomologyMap (X.closedStratumPairToLowerStrataPair hts)
      (ModuleCat.of R R) (X.dim t)) := by
    rw [hsq]
    infer_instance
  exact (ModuleCat.mono_iff_injective _).mp this

end PLCell

end SymplecticGeometry

end
