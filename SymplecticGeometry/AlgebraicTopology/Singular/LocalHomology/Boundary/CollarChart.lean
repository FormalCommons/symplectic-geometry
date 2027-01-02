/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.Triple
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChartComparison
public import TauCeti.Topology.Homeomorph.SetCongr
public import SymplecticGeometry.Topology.Category.TopPair
public import SymplecticGeometry.Topology.ContinuousMap.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Coefficients
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# The collar suspension through a chart

Let `M` be a Hausdorff space, `B ⊆ Y ⊆ M`, and `p ∈ B` a point at which the preimage of `B` in
the subspace `Y` has a local collar in `Y` and at which `M` has a chart `φ` into a real normed
space. This file builds an isomorphism `Hₖ(B, B ∖ {p}) ≅ Hₖ₊₁(M, M ∖ {p})`, natural in the
coefficient object, as the composite of four isomorphisms:

1. the homeomorphism of `B` with its preimage in the subspace `Y`, through
   `TauCeti.localHomologyIsoOfIsHomeomorph`;
2. the collar suspension `TauCeti.IsCollar.localHomologyCollarSuspensionIso` of `Y` at `p`, for
   a local collar of `B` in `Y`, which lands in the local homology of `Y` at the point `q` of the
   collar at depth `1 / 2`;
3. the map induced by the inclusion `(Y, Y ∖ {q}) ⟶ (M, M ∖ {q})`, an isomorphism by excision
   since `Y` is a neighbourhood of `q` in `M`
   (`TauCeti.isIso_localHomologyMap_subtypeVal_of_mem_nhds`);
4. the comparison `TauCeti.localHomologyChartIso` of the local homology of `M` at `q` and at `p`
   through a compact set of the chart `φ`, star-convex about both points.

The data of these choices, which do not depend on the coefficients, are bundled in the structure
`SymplecticGeometry.CollarChartData`, and the composite is
`SymplecticGeometry.CollarChartData.localHomologyIso`. No stratification is involved here; the
file `SymplecticGeometry.AlgebraicTopology.Singular.StratumCollarSuspension` produces such data
for the boundary of a closed top stratum (`TauCeti.IsCellLike.exists_collarChartData`).

## Main definitions and results

* `SymplecticGeometry.CollarChartData`: a local collar of `B` in `Y` at `p` and a chart of `M`
  whose compact set contains the image of the collar segment from `p` to the point at depth
  `1 / 2`.
* `SymplecticGeometry.CollarChartData.segment`: the collar segment from `p` to the point at
  depth `1 / 2`, as a subset of `M`, with `mem_segment_iff`, `preimage_val_segment` (its
  preimage in `Y` is `TauCeti.IsCollar.collarSegment`) and `isCompact_segment`;
  `SymplecticGeometry.CollarChartData.inter_segment_subset`: it meets `B` only in `p`;
  `SymplecticGeometry.CollarChartData.segment_subset_symm_image`: it lies in the chart preimage
  of the compact set.
* `SymplecticGeometry.CollarChartData.segmentPath`: a path from the point at depth `1 / 2` to `p`
  that runs in the collar segment (`segmentPath_mem_segment`).
* `SymplecticGeometry.CollarChartData.acyclic_singularChainComplex_compl_preimage_val_segment`:
  the relative chains of `(Y, Y ∖ c.segment)` are acyclic, as the local homology of `Y` along the
  collar segment vanishes. The connecting morphism of the triple
  `(Y, Y ∖ {q}, Y ∖ c.segment)` is an isomorphism
  (`SymplecticGeometry.CollarChartData.isIso_singularHomologyδOfSubset_compl_preimage_val_segment`),
  by `TauCeti.IsCollar.isIso_singularHomologyδ_collarSegmentTriple` and `preimage_val_segment`.
* `SymplecticGeometry.CollarChartData.localHomologyCollarSuspensionIso`: the first two steps, an
  isomorphism `Hₖ(B, B ∖ {p}) ≅ Hₖ₊₁(Y, Y ∖ {q})`, with `localHomologyCollarSuspensionIso_hom`
  stating them, and `localHomologyCollarSuspensionIso_hom_coefficient_naturality` and
  `localHomologyCollarSuspensionIso_inv_coefficient_naturality`: its naturality in the
  coefficients.
* `SymplecticGeometry.CollarChartData.localHomologyIso`: the isomorphism
  `Hₖ(B, B ∖ {p}) ≅ Hₖ₊₁(M, M ∖ {p})`, with `localHomologyIso_hom` writing it as
  `localHomologyCollarSuspensionIso` followed by the last two steps.
* `TopPair.singularHomologyMap_ofSubsetComplSingletonSubtypeValMap`: the inclusion of pairs
  `(Y, Y ∖ {q}) ⟶ (M, M ∖ {q})` of the third step induces `TauCeti.localHomologyMap`.
* `SymplecticGeometry.CollarChartData.localHomologyIso_hom_coefficient_naturality`,
  `SymplecticGeometry.CollarChartData.localHomologyIso_inv_coefficient_naturality`: its
  naturality in the coefficients.
* `CollarChartData.localHomologyRestriction_segment_comp_localHomologyChartIso_hom`:
  the chart comparison from `q` to `p`, the last step of `localHomologyIso`, agrees with the
  restrictions from the local homology of `M` along the collar segment, for any coefficients
  (`TauCeti.localHomologyRestriction_comp_localHomologyChartIso_hom_of_path` along
  `segmentPath`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3: excision and the comparison of
  local homology groups inside a ball of a chart.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology TauCeti

universe w v u

namespace TopPair

/-- For a subset `Y` of `M` and a point `q` of `Y`, the inclusion of pairs
`TopPair.ofSubsetComplSingletonSubtypeValMap q : (Y, Y ∖ {q}) ⟶ (M, M ∖ {q})` induces in homology
the map `TauCeti.localHomologyMap` of local homology along the inclusion of `Y` into `M`. -/
theorem singularHomologyMap_ofSubsetComplSingletonSubtypeValMap
    {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
    {M : Type w} [TopologicalSpace M] {Y : Set M} (q : Y)
    (h : ContinuousMap.subtypeVal Y ⁻¹' {(q : M)} ⊆ {q}) (k : ℕ) :
    TopPair.singularHomologyMap (TopPair.ofSubsetComplSingletonSubtypeValMap q) R k =
      localHomologyMap R _ h k := by
  rw [localHomologyMap_def]
  congr 1
  exact TopPair.hom_ext_of_fst _ (by
    rw [TopPair.ofSubsetComplSingletonSubtypeValMap_fst, TopPair.ofSubsetMap_fst])

end TopPair

namespace SymplecticGeometry

variable {M : Type w} [TopologicalSpace M]

/-- **Data for the collar suspension through a chart.** For sets `B ⊆ Y` of `M` and a point `p`,
a local collar `collar` of a part `domain` of the preimage of `B` in the subspace `Y`, based
at the point `base` over `p` and a neighbourhood of it in that preimage, whose segment from `p`
to the point at depth `1 / 2` meets that preimage only in `p`, with `Y` a neighbourhood in `M`
of the point at depth `1 / 2`; and a chart of `M` into `E` with a compact set `compactSet` in its
target whose preimage under the chart contains that segment, and which is star-convex about the
values of `p` and of the point at depth `1 / 2`. -/
structure CollarChartData (Y B : Set M) (p : M) (E : Type w) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  /-- The boundary `B` lies in `Y`. -/
  subset : B ⊆ Y
  /-- The part of the boundary on which the collar is defined. -/
  domain : Set Y
  /-- The collar, with values in `Y`. -/
  collar : domain × Ico (0 : ℝ) 1 → Y
  isCollar : IsCollar (Subtype.val : domain → Y) collar
  /-- The point of `domain` over `p`. -/
  base : domain
  coe_base : ((base : Y) : M) = p
  subset_preimage : domain ⊆ Subtype.val ⁻¹' B
  /-- The domain of the collar is a neighbourhood of its base point in the preimage of `B`. -/
  domain_mem_nhdsWithin : domain ∈ 𝓝[Subtype.val ⁻¹' B] (base : Y)
  inter_collarSegment_subset :
    (Subtype.val ⁻¹' B : Set Y) ∩ IsCollar.collarSegment collar base ⊆ {(base : Y)}
  mem_nhds : Y ∈ 𝓝 ((collar (base, CollarModel.half) : Y) : M)
  /-- The chart of `M`. -/
  chart : OpenPartialHomeomorph M E
  /-- The compact set of the chart through which the two points are compared. -/
  compactSet : Set E
  isCompact_compactSet : IsCompact compactSet
  compactSet_subset_target : compactSet ⊆ chart.target
  /-- The collar segment from `p` to the point at depth `1 / 2` lies in the preimage of
  `compactSet` under the chart. -/
  image_collarSegment_subset :
    Subtype.val '' IsCollar.collarSegment collar base ⊆ chart.symm '' compactSet
  starConvex : StarConvex ℝ (chart p) compactSet
  starConvex_collar :
    StarConvex ℝ (chart ((collar (base, CollarModel.half) : Y) : M)) compactSet

namespace CollarChartData

variable {Y B : Set M} {p : M} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : CollarChartData Y B p E)

include c in
/-- The point `p` lies in the boundary `B`. -/
lemma mem : p ∈ B :=
  c.coe_base ▸ c.subset_preimage c.base.property

/-- The homeomorphism of the boundary `B` with its preimage in `Y`, as a map from `B`, sends
only `p` to the point of the preimage over it. -/
lemma preimageVal_symm_preimage_subset :
    (Homeomorph.Set.preimageVal c.subset).symm.toContinuousMap ⁻¹'
        {⟨c.base, c.subset_preimage c.base.property⟩} ⊆ {⟨p, c.mem⟩} := by
  intro x hx
  simp only [mem_preimage, Homeomorph.coe_toContinuousMap, Homeomorph.Set.preimageVal_symm_apply,
    mem_singleton_iff, Subtype.ext_iff] at hx ⊢
  exact hx.trans c.coe_base

/-- The homeomorphism of `B` with its preimage in `Y` carries the point `p` to the point over
it. -/
lemma preimageVal_symm_image_subset :
    (Homeomorph.Set.preimageVal c.subset).symm.toContinuousMap '' {⟨p, c.mem⟩} ⊆
      {⟨c.base, c.subset_preimage c.base.property⟩} := by
  rintro _ ⟨x, hx, rfl⟩
  simp only [mem_singleton_iff, Subtype.ext_iff] at hx ⊢
  simp [hx, c.coe_base]

/-! ### The collar segment in `M` -/

/-- The segment of the collar from `p` up to the point at depth `1 / 2`, as a subset of `M`: the
image in `M` of `TauCeti.IsCollar.collarSegment c.collar c.base`. -/
def segment : Set M :=
  Subtype.val '' IsCollar.collarSegment c.collar c.base

lemma segment_def : c.segment = Subtype.val '' IsCollar.collarSegment c.collar c.base :=
  (rfl)

/-- A point of `M` lies on the collar segment exactly when it is the point of the collar over `p`
at some depth `t ≤ 1 / 2`. -/
@[simp]
lemma mem_segment_iff {x : M} :
    x ∈ c.segment ↔
      ∃ t : Ico (0 : ℝ) 1, (t : ℝ) ≤ 1 / 2 ∧ ((c.collar (c.base, t) : Y) : M) = x := by
  rw [segment_def]
  simp only [mem_image, IsCollar.mem_collarSegment_iff, exists_exists_and_eq_and]

/-- The preimage of the collar segment in `Y` is the segment
`TauCeti.IsCollar.collarSegment c.collar c.base` of the collar in `Y`. -/
lemma preimage_val_segment :
    (Subtype.val ⁻¹' c.segment : Set Y) = IsCollar.collarSegment c.collar c.base := by
  rw [segment_def]
  exact Subtype.val_injective.preimage_image _

/-- The collar segment is compact. -/
lemma isCompact_segment : IsCompact c.segment := by
  rw [segment_def]
  exact (IsCollar.isCompact_collarSegment c.isCollar c.base).image continuous_subtypeVal

/-- The collar segment lies in `Y`. -/
lemma segment_subset : c.segment ⊆ Y := by
  rw [segment_def]
  exact Subtype.coe_image_subset _ _

/-- The point `p` lies on the collar segment. -/
lemma mem_segment : p ∈ c.segment := by
  rw [segment_def]
  exact ⟨_, IsCollar.coe_mem_collarSegment c.isCollar c.base, c.coe_base⟩

/-- The point of the collar at depth `1 / 2` lies on the collar segment. -/
lemma collar_half_mem_segment : ((c.collar (c.base, CollarModel.half) : Y) : M) ∈ c.segment := by
  rw [segment_def]
  exact mem_image_of_mem _ (IsCollar.apply_half_mem_collarSegment c.collar c.base)

/-- The collar segment lies in the preimage of the compact set under the chart. -/
lemma segment_subset_symm_image : c.segment ⊆ c.chart.symm '' c.compactSet := by
  rw [segment_def]
  exact c.image_collarSegment_subset

/-- The collar segment lies in the source of the chart, and the chart sends it into the compact
set. -/
lemma segment_subset_source_inter_preimage :
    c.segment ⊆ c.chart.source ∩ c.chart ⁻¹' c.compactSet := by
  rw [← c.chart.symm_image_eq_source_inter_preimage c.compactSet_subset_target]
  exact c.segment_subset_symm_image

/-- The point `p` lies in the source of the chart. -/
lemma mem_source : p ∈ c.chart.source :=
  (c.segment_subset_source_inter_preimage c.mem_segment).1

/-- The chart sends `p` into the compact set. -/
lemma mem_compactSet : c.chart p ∈ c.compactSet :=
  (c.segment_subset_source_inter_preimage c.mem_segment).2

/-- The point of the collar at depth `1 / 2` lies in the source of the chart. -/
lemma mem_source_collar : ((c.collar (c.base, CollarModel.half) : Y) : M) ∈ c.chart.source :=
  (c.segment_subset_source_inter_preimage c.collar_half_mem_segment).1

/-- The chart sends the point of the collar at depth `1 / 2` into the compact set. -/
lemma mem_compactSet_collar :
    c.chart ((c.collar (c.base, CollarModel.half) : Y) : M) ∈ c.compactSet :=
  (c.segment_subset_source_inter_preimage c.collar_half_mem_segment).2

/-- The path along the collar segment from the point at depth `1 / 2` down to `p`: the path
`TauCeti.IsCollar.collarSegmentPath` of the collar in `Y`, mapped into `M`. -/
def segmentPath : Path ((c.collar (c.base, CollarModel.half) : Y) : M) p :=
  ((IsCollar.collarSegmentPath c.isCollar c.base).map continuous_subtypeVal).cast rfl
    c.coe_base.symm

/-- At time `s`, the path `SymplecticGeometry.CollarChartData.segmentPath` is at the image in `M`
of the point `TauCeti.IsCollar.collarSegmentPath c.isCollar c.base s` of `Y`. -/
@[simp]
lemma segmentPath_apply (s : unitInterval) :
    c.segmentPath s = (IsCollar.collarSegmentPath c.isCollar c.base s : M) :=
  congrFun ((Path.cast_coe _ _ _).trans (Path.map_coe _ _)) s

/-- The path along the collar segment runs in the collar segment. -/
lemma segmentPath_mem_segment (s : unitInterval) : c.segmentPath s ∈ c.segment := by
  rw [segmentPath_apply, segment_def]
  exact mem_image_of_mem _ (IsCollar.collarSegmentPath_mem_collarSegment c.isCollar c.base s)

/-- The collar segment meets the boundary `B` only in `p`. -/
lemma inter_segment_subset : B ∩ c.segment ⊆ {p} := by
  rintro _ ⟨hxB, y, hy, rfl⟩
  rw [mem_singleton_iff, ← c.coe_base]
  exact congrArg Subtype.val (c.inter_collarSegment_subset ⟨hxB, hy⟩)

/-- In `Y`, the preimage of the collar segment meets the preimage of the boundary `B` only in
the point over `p`. -/
lemma preimage_val_inter_preimage_val_segment_subset :
    (Subtype.val ⁻¹' B : Set Y) ∩ Subtype.val ⁻¹' c.segment ⊆ {⟨p, c.subset c.mem⟩} :=
  fun _ hx ↦ Subtype.ext (c.inter_segment_subset hx)

/-- The point of the collar at depth `1 / 2` is not in the boundary `B`. -/
lemma collar_half_notMem : ((c.collar (c.base, CollarModel.half) : Y) : M) ∉ B :=
  IsCollar.apply_half_notMem_of_inter_collarSegment_subset c.isCollar c.base
    c.inter_collarSegment_subset

/-- The point of the collar at depth `1 / 2` is not `p`. -/
lemma collar_half_ne : ((c.collar (c.base, CollarModel.half) : Y) : M) ≠ p :=
  fun h ↦ c.collar_half_notMem (h.symm ▸ c.mem)

/-- In `Y`, the complement of the preimage of the collar segment lies in the complement of the
point of the collar at depth `1 / 2`. -/
lemma compl_preimage_val_segment_subset :
    (Subtype.val ⁻¹' c.segment : Set Y)ᶜ ⊆ {c.collar (c.base, CollarModel.half)}ᶜ :=
  compl_subset_compl.2 (singleton_subset_iff.2 c.collar_half_mem_segment)

variable [T2Space M]

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The relative singular chains of `(Y, Y ∖ c.segment)` are acyclic: their homology is the local
homology of `Y` along the collar segment, which vanishes
(`TauCeti.IsCollar.isZero_localHomology_collarSegment`). -/
theorem acyclic_singularChainComplex_compl_preimage_val_segment :
    ((TopPair.ofSubset ((Subtype.val ⁻¹' c.segment)ᶜ : Set (TopCat.of Y))).singularChainComplex
      R).Acyclic := fun j ↦ by
  rw [HomologicalComplex.exactAt_iff_isZero_homology, c.preimage_val_segment]
  exact IsCollar.isZero_localHomology_collarSegment c.isCollar c.base R j

/-- The connecting morphism `Hₖ₊₁(Y, Y ∖ {q}) ⟶ Hₖ(Y ∖ {q}, Y ∖ c.segment)` of the triple
`(Y, Y ∖ {q}, Y ∖ c.segment)`, for the point `q` of the collar at depth `1 / 2`, is an
isomorphism: the preimage of `c.segment` in `Y` is the collar segment
(`SymplecticGeometry.CollarChartData.preimage_val_segment`), so this is
`TauCeti.IsCollar.isIso_singularHomologyδ_collarSegmentTriple`. -/
instance isIso_singularHomologyδOfSubset_compl_preimage_val_segment (k : ℕ) :
    IsIso (TopTriple.singularHomologyδOfSubset R (X := TopCat.of Y)
      c.compl_preimage_val_segment_subset (k + 1) k) := by
  generalize c.compl_preimage_val_segment_subset = h
  revert h
  rw [c.preimage_val_segment]
  intro _
  exact IsCollar.isIso_singularHomologyδ_collarSegmentTriple c.isCollar c.base R k

/-- **The collar suspension of the boundary in `Y`.** The isomorphism
`Hₖ(B, B ∖ {p}) ≅ Hₖ₊₁(Y, Y ∖ {q})` given by data `c`, for the point `q` of the collar at depth
`1 / 2`: the homeomorphism of `B` with its preimage in `Y`, followed by the collar suspension
`TauCeti.IsCollar.localHomologyCollarSuspensionIso` of `Y` at the point over `p`. These are the
first two steps of `SymplecticGeometry.CollarChartData.localHomologyIso`. -/
def localHomologyCollarSuspensionIso (k : ℕ) :
    localHomology R ({⟨p, c.mem⟩} : Set B) k ≅
      localHomology R {c.collar (c.base, CollarModel.half)} (k + 1) :=
  localHomologyIsoOfIsHomeomorph R
    (f := (Homeomorph.Set.preimageVal c.subset).symm.toContinuousMap)
    (by simpa using (Homeomorph.Set.preimageVal c.subset).symm.isHomeomorph)
    c.preimageVal_symm_preimage_subset c.preimageVal_symm_image_subset k ≪≫
    IsCollar.localHomologyCollarSuspensionIso c.isCollar c.base c.subset_preimage
      c.inter_collarSegment_subset R c.domain_mem_nhdsWithin k

/-- The two steps of `SymplecticGeometry.CollarChartData.localHomologyCollarSuspensionIso`. -/
lemma localHomologyCollarSuspensionIso_hom (k : ℕ) :
    (c.localHomologyCollarSuspensionIso R k).hom =
      localHomologyMap R _ c.preimageVal_symm_preimage_subset k ≫
        (IsCollar.localHomologyCollarSuspensionIso c.isCollar c.base c.subset_preimage
          c.inter_collarSegment_subset R c.domain_mem_nhdsWithin k).hom := by
  rw [localHomologyCollarSuspensionIso, Iso.trans_hom, localHomologyIsoOfIsHomeomorph_hom]

/-- The collar suspension of the boundary in `Y` is natural in the coefficients: it commutes
with the maps `TopPair.singularHomologyCoefficientMap ψ` induced by a morphism `ψ : R ⟶ R'` of
coefficients. -/
@[reassoc]
theorem localHomologyCollarSuspensionIso_hom_coefficient_naturality {R R' : A} (ψ : R ⟶ R')
    (k : ℕ) :
    (c.localHomologyCollarSuspensionIso R k).hom ≫
        TopPair.singularHomologyCoefficientMap ψ _ (k + 1) =
      TopPair.singularHomologyCoefficientMap ψ _ k ≫
        (c.localHomologyCollarSuspensionIso R' k).hom := by
  rw [localHomologyCollarSuspensionIso_hom, localHomologyCollarSuspensionIso_hom,
    Category.assoc, IsCollar.localHomologyCollarSuspensionIso_hom_coefficient_naturality,
    localHomologyMap_coefficient_naturality_assoc]

/-- The collar suspension of the boundary in `Y` is natural in the coefficients, for its
inverse. -/
@[reassoc]
theorem localHomologyCollarSuspensionIso_inv_coefficient_naturality {R R' : A} (ψ : R ⟶ R')
    (k : ℕ) :
    (c.localHomologyCollarSuspensionIso R k).inv ≫
        TopPair.singularHomologyCoefficientMap ψ _ k =
      TopPair.singularHomologyCoefficientMap ψ _ (k + 1) ≫
        (c.localHomologyCollarSuspensionIso R' k).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    localHomologyCollarSuspensionIso_hom_coefficient_naturality]

/-- **The collar suspension through a chart.** The isomorphism `Hₖ(B, B ∖ {p}) ≅ Hₖ₊₁(M, M ∖ {p})`
given by data `c`: the collar suspension
`SymplecticGeometry.CollarChartData.localHomologyCollarSuspensionIso` of the boundary in `Y` onto
the local homology of `Y` at the point `q` of the collar at depth `1 / 2`, the inclusion
`(Y, Y ∖ {q}) ⟶ (M, M ∖ {q})`, and the comparison of the local homology of `M` at `q` and at `p`
through the compact set of the chart. -/
def localHomologyIso (k : ℕ) :
    localHomology R ({⟨p, c.mem⟩} : Set B) k ≅ localHomology R {p} (k + 1) :=
  have : IsIso (localHomologyMap R (ContinuousMap.subtypeVal Y)
      (ContinuousMap.preimage_subtypeVal_singleton Y (c.collar (c.base, CollarModel.half))).subset
      (k + 1)) :=
    isIso_localHomologyMap_subtypeVal_of_mem_nhds R c.mem_nhds
      (ContinuousMap.preimage_subtypeVal_singleton Y (c.collar (c.base, CollarModel.half))).subset
      (k + 1)
  c.localHomologyCollarSuspensionIso R k ≪≫
    asIso (localHomologyMap R _
      (ContinuousMap.preimage_subtypeVal_singleton Y (c.collar (c.base, CollarModel.half))).subset
      (k + 1)) ≪≫
    localHomologyChartIso R c.chart c.isCompact_compactSet c.compactSet_subset_target
      c.mem_source_collar c.mem_compactSet_collar c.starConvex_collar c.mem_source
      c.mem_compactSet c.starConvex (k + 1)

/-- The three steps of `SymplecticGeometry.CollarChartData.localHomologyIso`: the collar
suspension of the boundary in `Y`, the inclusion of `Y` in `M`, and the chart comparison. -/
lemma localHomologyIso_hom (k : ℕ) :
    (c.localHomologyIso R k).hom =
      (c.localHomologyCollarSuspensionIso R k).hom ≫
        localHomologyMap R _
          (ContinuousMap.preimage_subtypeVal_singleton Y
            (c.collar (c.base, CollarModel.half))).subset (k + 1) ≫
        (localHomologyChartIso R c.chart c.isCompact_compactSet c.compactSet_subset_target
          c.mem_source_collar c.mem_compactSet_collar c.starConvex_collar c.mem_source
          c.mem_compactSet c.starConvex (k + 1)).hom :=
  (rfl)

/-- **The collar suspension through a chart is natural in the coefficients**: it commutes with
the maps `TopPair.singularHomologyCoefficientMap ψ` induced by a morphism `ψ : R ⟶ R'` of
coefficients. -/
@[reassoc]
theorem localHomologyIso_hom_coefficient_naturality {R R' : A} (ψ : R ⟶ R') (k : ℕ) :
    (c.localHomologyIso R k).hom ≫ TopPair.singularHomologyCoefficientMap ψ _ (k + 1) =
      TopPair.singularHomologyCoefficientMap ψ _ k ≫ (c.localHomologyIso R' k).hom := by
  rw [localHomologyIso_hom, localHomologyIso_hom, Category.assoc, Category.assoc,
    localHomologyChartIso_hom_coefficient_naturality,
    localHomologyMap_coefficient_naturality_assoc,
    localHomologyCollarSuspensionIso_hom_coefficient_naturality_assoc]

/-- **The collar suspension through a chart is natural in the coefficients**, for its
inverse. -/
@[reassoc]
theorem localHomologyIso_inv_coefficient_naturality {R R' : A} (ψ : R ⟶ R') (k : ℕ) :
    (c.localHomologyIso R k).inv ≫ TopPair.singularHomologyCoefficientMap ψ _ k =
      TopPair.singularHomologyCoefficientMap ψ _ (k + 1) ≫ (c.localHomologyIso R' k).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    localHomologyIso_hom_coefficient_naturality]

/-- **The chart comparison agrees with restriction along the collar segment.** The restriction
`Hₖ(M, M ∖ c.segment) ⟶ Hₖ(M, M ∖ {q})` to the point `q` of the collar at depth `1 / 2`, followed
by the chart comparison from `q` to `p`, the last step of
`SymplecticGeometry.CollarChartData.localHomologyIso`, is the restriction
`Hₖ(M, M ∖ c.segment) ⟶ Hₖ(M, M ∖ {p})`, in every degree `k`. -/
@[reassoc]
theorem localHomologyRestriction_segment_comp_localHomologyChartIso_hom (k : ℕ) :
    localHomologyRestriction R (singleton_subset_iff.2 c.collar_half_mem_segment) k ≫
        (localHomologyChartIso R c.chart c.isCompact_compactSet c.compactSet_subset_target
          c.mem_source_collar c.mem_compactSet_collar c.starConvex_collar c.mem_source
          c.mem_compactSet c.starConvex k).hom =
      localHomologyRestriction R (singleton_subset_iff.2 c.mem_segment) k :=
  localHomologyRestriction_comp_localHomologyChartIso_hom_of_path R c.chart c.isCompact_compactSet
    c.compactSet_subset_target c.mem_source_collar c.mem_compactSet_collar c.starConvex_collar
    c.mem_source c.mem_compactSet c.starConvex c.segmentPath c.segmentPath_mem_segment
    (fun s ↦ c.segment_subset_symm_image (c.segmentPath_mem_segment s)) k

end CollarChartData

end SymplecticGeometry

end
