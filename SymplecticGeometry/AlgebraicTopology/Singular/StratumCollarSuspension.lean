/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.Triple
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChartComparison
public import TauCeti.Topology.Homeomorph.SetCongr
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.NeighborhoodExcision
import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair
import TauCeti.Topology.Stratification.Dimension

/-!
# The collar suspension from the boundary of a closed stratum to the whole space

Let `M` be a Hausdorff space, `Y ⊆ M` a manifold with boundary `B ⊆ Y`, and `p ∈ B` a point at
which `M` has a chart `φ` into a real normed space. This file builds an isomorphism
`Hₖ(B, B ∖ {p}) ≅ Hₖ₊₁(M, M ∖ {p})`, natural in the coefficient object, as the composite of
four isomorphisms:

1. the homeomorphism of `B` with its preimage in the subspace `Y`;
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
`SymplecticGeometry.CollarChartData.localHomologyIso`. Its naturality in the coefficients is
`SymplecticGeometry.CollarChartData.localHomologyIso_hom_coefficient_naturality`.

In a cell-like stratification `σ : M → S` of a Hausdorff manifold `M` with boundary of dimension
`d`, let `p` be a point off the boundary of `M` and `t` a stratum with `σ p < t` and `dim t = d`.
The closed stratum `M^{≤t}` is then a manifold with boundary `M^{<t}`, and `p` lies in that
boundary. Such data exist for `Y = M^{≤t}` and `B = M^{<t}`
(`TauCeti.IsCellLike.exists_collarChartData`): the chart is an interior chart of `M` at `p` and
the compact set a closed ball of it, the collar is taken inside the trace of that ball on
`M^{≤t}`, and its point `q` lies in the stratum of `t`, which is open in `M` since `dim t = d`
(`TauCeti.IsCellLikeOn.dim_eq_iff_preimage_singleton_mem_nhdsWithin`), so that `M^{≤t}` is a
neighbourhood of `q`. This gives the isomorphism `H_{d-1}(M^{<t}, M^{<t} ∖ {p}) ≅ H_d(M, M ∖ {p})`
of the boundary step in Pardon's proof of Proposition 6.2.3 [Pardon2016]. The Hausdorff
hypothesis is that of `TauCeti.IsCollar.localHomologyCollarSuspensionIso` and of
`TauCeti.localHomologyChartIso`; a manifold with boundary need not be Hausdorff.

## Main definitions and results

* `SymplecticGeometry.CollarChartData`: a local collar of `B` in `Y` at `p` and a chart of `M`
  whose compact set contains `p` and the point of the collar at depth `1 / 2`.
* `SymplecticGeometry.CollarChartData.localHomologyIso`: the isomorphism
  `Hₖ(B, B ∖ {p}) ≅ Hₖ₊₁(M, M ∖ {p})`, with `localHomologyIso_hom` stating its four steps.
* `SymplecticGeometry.CollarChartData.localHomologyIso_hom_coefficient_naturality`,
  `SymplecticGeometry.CollarChartData.localHomologyIso_inv_coefficient_naturality`: its
  naturality in the coefficients.
* `TauCeti.IsCellLike.exists_collarChartData`: such data for the boundary of a closed top stratum
  at a point off the boundary of `M`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], proof of Proposition 6.2.3:
  the passage from a closed stratum to its boundary.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3: excision and the comparison of
  local homology groups inside a ball of a chart.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology TauCeti

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]

/-- **Maps of local homology are natural in the coefficients.** For a continuous map
`j : M → N` and `j ⁻¹' T ⊆ S`, the map `Hₖ(M, M ∖ S) ⟶ Hₖ(N, N ∖ T)` commutes with the maps
induced by a morphism of coefficients `ψ : R ⟶ R'`. -/
@[reassoc]
theorem localHomologyMap_coefficient_naturality {R R' : A} (ψ : R ⟶ R') (j : C(M, N))
    {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    localHomologyMap R j h k ≫
        (TopPair.ofSubset (Tᶜ : Set (TopCat.of N))).singularHomologyCoefficientMap ψ k =
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k ≫
        localHomologyMap R' j h k := by
  rw [localHomologyMap_def, localHomologyMap_def]
  exact TopPair.singularHomologyMap_singularHomologyCoefficientMap ψ _ k

end TauCeti

namespace SymplecticGeometry

variable {M : Type w} [TopologicalSpace M]

/-- **Data for the collar suspension through a chart.** For sets `B ⊆ Y` of `M` and a point `p`,
a local collar `collar` of an open part `D` of the preimage of `B` in the subspace `Y`, based at
the point `base` over `p`, whose segment from `p` to the point at depth `1 / 2` meets that
preimage only in `p`, with `Y` a neighbourhood in `M` of the point at depth `1 / 2`; and a chart
of `M` into `E` with a compact set `ball` in its target that contains the values of `p` and of
the point at depth `1 / 2` and is star-convex about both. -/
structure CollarChartData (Y B : Set M) (p : M) (E : Type w) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  /-- The boundary `B` lies in `Y`. -/
  subset : B ⊆ Y
  /-- The open part of the boundary on which the collar is defined. -/
  D : Set Y
  /-- The collar, with values in `Y`. -/
  collar : D × Ico (0 : ℝ) 1 → Y
  isCollar : IsCollar (Subtype.val : D → Y) collar
  /-- The point of `D` over `p`. -/
  base : D
  coe_base : ((base : Y) : M) = p
  subset_preimage : D ⊆ Subtype.val ⁻¹' B
  isOpen_preimage : IsOpen (Subtype.val ⁻¹' D : Set (Subtype.val ⁻¹' B : Set Y))
  inter_collarSegment_subset :
    (Subtype.val ⁻¹' B : Set Y) ∩ IsCollar.collarSegment collar base ⊆ {(base : Y)}
  mem_nhds : Y ∈ 𝓝 ((collar (base, CollarModel.half) : Y) : M)
  /-- The chart of `M`. -/
  chart : OpenPartialHomeomorph M E
  /-- The compact set of the chart through which the two points are compared. -/
  ball : Set E
  isCompact_ball : IsCompact ball
  ball_subset_target : ball ⊆ chart.target
  mem_source : p ∈ chart.source
  mem_ball : chart p ∈ ball
  starConvex : StarConvex ℝ (chart p) ball
  mem_source_collar : ((collar (base, CollarModel.half) : Y) : M) ∈ chart.source
  mem_ball_collar : chart ((collar (base, CollarModel.half) : Y) : M) ∈ ball
  starConvex_collar : StarConvex ℝ (chart ((collar (base, CollarModel.half) : Y) : M)) ball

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

/-- The inclusion of `Y` into `M` sends only the point of the collar at depth `1 / 2` to its
image in `M`. -/
lemma subtypeVal_preimage_subset :
    ContinuousMap.subtypeVal Y ⁻¹' {((c.collar (c.base, CollarModel.half) : Y) : M)} ⊆
      {c.collar (c.base, CollarModel.half)} :=
  fun _ hx ↦ Subtype.ext hx

variable [T2Space M]

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- **The collar suspension through a chart.** The isomorphism `Hₖ(B, B ∖ {p}) ≅ Hₖ₊₁(M, M ∖ {p})`
given by data `c`: the homeomorphism of `B` with its preimage in `Y`, the collar suspension of
`Y` at `p` onto the local homology of `Y` at the point `q` of the collar at depth `1 / 2`, the
inclusion `(Y, Y ∖ {q}) ⟶ (M, M ∖ {q})`, and the comparison of the local homology of `M` at `q`
and at `p` through the compact set of the chart. -/
def localHomologyIso (k : ℕ) :
    localHomology R ({⟨p, c.mem⟩} : Set B) k ≅ localHomology R {p} (k + 1) :=
  have := isIso_localHomologyMap_homeomorph R (Homeomorph.Set.preimageVal c.subset).symm
    c.preimageVal_symm_preimage_subset (fun x hx ↦ by
      simp only [mem_preimage, Homeomorph.symm_symm, Homeomorph.Set.preimageVal_apply,
        mem_singleton_iff, Subtype.ext_iff] at hx ⊢
      exact hx.trans c.coe_base.symm) k
  have := isIso_localHomologyMap_subtypeVal_of_mem_nhds R c.mem_nhds c.subtypeVal_preimage_subset
    (k + 1)
  asIso (localHomologyMap R _ c.preimageVal_symm_preimage_subset k) ≪≫
    IsCollar.localHomologyCollarSuspensionIso c.isCollar c.base c.subset_preimage
      c.inter_collarSegment_subset R c.isOpen_preimage k ≪≫
    asIso (localHomologyMap R _ c.subtypeVal_preimage_subset (k + 1)) ≪≫
    localHomologyChartIso R c.chart c.isCompact_ball c.ball_subset_target c.mem_source_collar
      c.mem_ball_collar c.starConvex_collar c.mem_source c.mem_ball c.starConvex (k + 1)

/-- The four steps of `SymplecticGeometry.CollarChartData.localHomologyIso`. -/
lemma localHomologyIso_hom (k : ℕ) :
    (c.localHomologyIso R k).hom =
      localHomologyMap R _ c.preimageVal_symm_preimage_subset k ≫
        (IsCollar.localHomologyCollarSuspensionIso c.isCollar c.base c.subset_preimage
          c.inter_collarSegment_subset R c.isOpen_preimage k).hom ≫
        localHomologyMap R _ c.subtypeVal_preimage_subset (k + 1) ≫
        (localHomologyChartIso R c.chart c.isCompact_ball c.ball_subset_target
          c.mem_source_collar c.mem_ball_collar c.starConvex_collar c.mem_source c.mem_ball
          c.starConvex (k + 1)).hom :=
  (rfl)

/-- **The collar suspension through a chart is natural in the coefficients**: it commutes with
the maps `TopPair.singularHomologyCoefficientMap ψ` induced by a morphism `ψ : R ⟶ R'` of
coefficients. -/
@[reassoc]
theorem localHomologyIso_hom_coefficient_naturality {R R' : A} (ψ : R ⟶ R') (k : ℕ) :
    (c.localHomologyIso R k).hom ≫ TopPair.singularHomologyCoefficientMap ψ _ (k + 1) =
      TopPair.singularHomologyCoefficientMap ψ _ k ≫ (c.localHomologyIso R' k).hom := by
  rw [localHomologyIso_hom, localHomologyIso_hom, Category.assoc, Category.assoc,
    Category.assoc, localHomologyChartIso_hom_coefficient_naturality,
    localHomologyMap_coefficient_naturality_assoc,
    IsCollar.localHomologyCollarSuspensionIso_hom_coefficient_naturality_assoc,
    localHomologyMap_coefficient_naturality_assoc]

/-- **The collar suspension through a chart is natural in the coefficients**, for its
inverse. -/
@[reassoc]
theorem localHomologyIso_inv_coefficient_naturality {R R' : A} (ψ : R ⟶ R') (k : ℕ) :
    (c.localHomologyIso R k).inv ≫ TopPair.singularHomologyCoefficientMap ψ _ k =
      TopPair.singularHomologyCoefficientMap ψ _ (k + 1) ≫ (c.localHomologyIso R' k).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    localHomologyIso_hom_coefficient_naturality]

end CollarChartData

end SymplecticGeometry

namespace TauCeti.IsCellLike

open SymplecticGeometry

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {M : Type w} [TopologicalSpace M]
  {σ : M → S}

/-- **Collar suspension data for the boundary of a closed top stratum.** Let `σ` be a cell-like
stratification of a Hausdorff manifold `M` with boundary `B` of dimension `d`, let `p ∉ B`, and
let `t` be a stratum with `σ p < t` and `dim t = d`. Then there are data
`SymplecticGeometry.CollarChartData` for the closed stratum `M^{≤t}` with boundary `M^{<t}` at
`p`, with an interior chart of `M` read in `ULift (EuclideanSpace ℝ (Fin m))`, `m = d`. Through
`SymplecticGeometry.CollarChartData.localHomologyIso` they give the isomorphism
`Hₖ(M^{<t}, M^{<t} ∖ {p}) ≅ Hₖ₊₁(M, M ∖ {p})`. -/
theorem exists_collarChartData (h : IsCellLike σ dim) {B : Set M} {d : ℤ}
    (hM : IsManifoldBoundaryPair (univ : Set M) B d) {p : M} (hpB : p ∉ B) {t : S}
    (hpt : σ p < t) (ht : dim t = d) :
    ∃ m : ℕ, (m : ℤ) = d ∧
      Nonempty (CollarChartData (σ ⁻¹' Iic t) (σ ⁻¹' Iio t) p
        (ULift.{w} (EuclideanSpace ℝ (Fin m)))) := by
  obtain ⟨m, hm, φ, hpφ, -, r, hr, hrφ, -, hrn, hball⟩ :=
    hM.exists_closedBall_mem_nhds_of_notMem hpB Filter.univ_mem
  -- The closed stratum `Y = M^{≤t}` is a manifold with boundary `M^{<t}` filling the subspace `Y`.
  set Y := σ ⁻¹' Iic t
  have hY : IsManifoldBoundaryPair (univ : Set Y) (Subtype.val ⁻¹' (σ ⁻¹' Iio t)) (dim t) := by
    have := (h.isManifoldBoundaryPair t).preimage_subtypeVal (subset_refl Y)
    rwa [Subtype.coe_preimage_self] at this
  have hpY : p ∈ Y := mem_preimage.2 hpt.le
  have hV : (Subtype.val ⁻¹' (φ.symm '' closedBall (φ p) r) : Set Y) ∈ 𝓝 ⟨p, hpY⟩ :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds hrn
  obtain ⟨D, c, hDB, hpD, hDo, hc, hcV, hcB⟩ :=
    hY.exists_isCollar_of_mem_nhds (x := ⟨p, hpY⟩) (mem_preimage.2 hpt) hV
  set z : D := ⟨⟨p, hpY⟩, hpD⟩
  have hKB := IsCollar.inter_collarSegment_subset hc z hcB
  set q : Y := c (z, CollarModel.half)
  -- The point `q` lies in the stratum of `t`, which is a neighbourhood of `q` in `M`.
  have hqt : σ q = t :=
    (mem_preimage.1 q.property).lt_or_eq.resolve_left
      (IsCollar.apply_half_notMem_of_inter_collarSegment_subset hc z hKB)
  have hqY : Y ∈ 𝓝 (q : M) := by
    have := (h.isCellLikeOn_univ.dim_eq_iff_preimage_singleton_mem_nhdsWithin hM
      (mem_univ (q : M))).1 (by rw [hqt, ht])
    rw [nhdsWithin_univ] at this
    exact Filter.mem_of_superset this fun x hx ↦ by
      rw [mem_preimage, mem_singleton_iff, hqt] at hx
      exact mem_preimage.2 (le_of_eq hx)
  obtain ⟨hqφ, hqb⟩ := hball _ (hcV (mem_range_self _))
  have hconv : Convex ℝ (closedBall (φ p) r) := convex_closedBall _ _
  exact ⟨m, hm, ⟨{
    subset := fun x hx ↦ mem_preimage.2 (le_of_lt hx)
    D := D
    collar := c
    isCollar := hc
    base := z
    coe_base := rfl
    subset_preimage := hDB
    isOpen_preimage := hDo
    inter_collarSegment_subset := hKB
    mem_nhds := hqY
    chart := φ
    ball := closedBall (φ p) r
    isCompact_ball := isCompact_closedBall _ _
    ball_subset_target := hrφ
    mem_source := hpφ
    mem_ball := mem_closedBall_self hr.le
    starConvex := hconv.starConvex (mem_closedBall_self hr.le)
    mem_source_collar := hqφ
    mem_ball_collar := hqb
    starConvex_collar := hconv.starConvex hqb }⟩⟩

end TauCeti.IsCellLike

end
