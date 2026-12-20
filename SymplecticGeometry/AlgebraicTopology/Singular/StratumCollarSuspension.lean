/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.CollarChart
public import TauCeti.Topology.Stratification.CellLike
import SymplecticGeometry.Topology.Stratification.CellLike
import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair

/-!
# The collar suspension from the boundary of a closed stratum to the whole space

In a cell-like stratification `σ : M → S` of a manifold `M` with boundary of dimension
`d`, let `p` be a point off the boundary of `M` and `t` a stratum with `σ p < t` and `dim t = d`.
The closed stratum `M^{≤t}` is then a manifold with boundary `M^{<t}`, and `p` lies in that
boundary. This file shows that the data `SymplecticGeometry.CollarChartData` of the collar
suspension through a chart exist for `Y = M^{≤t}` and `B = M^{<t}`
(`TauCeti.IsCellLike.exists_collarChartData`): the chart is an interior chart of `M` at `p` and
the compact set a closed ball of it, the collar is taken inside the trace of that ball on
`M^{≤t}`, and its point `q` lies in the stratum of `t`, which is open in `M` since `dim t = d`,
so that `M^{≤t}` is a neighbourhood of `q` (`TauCeti.IsCellLike.preimage_Iic_mem_nhds_of_dim_eq`).
These data need no Hausdorff hypothesis. On a Hausdorff `M`, which
`TauCeti.IsCollar.localHomologyCollarSuspensionIso` and `TauCeti.localHomologyChartIso` ask for
and which a manifold with boundary need not be,
`SymplecticGeometry.CollarChartData.localHomologyIso`
then gives the isomorphism `H_{d-1}(M^{<t}, M^{<t} ∖ {p}) ≅ H_d(M, M ∖ {p})`, natural in the
coefficients, of the boundary step in Pardon's proof of Proposition 6.2.3 [Pardon2016].

## Main results

* `TauCeti.IsCellLike.exists_collarChartData`: data `SymplecticGeometry.CollarChartData` for the
  boundary of a closed top stratum at a point off the boundary of `M`.
* `SymplecticGeometry.CollarChartData.apply_eq_of_mem_segment`,
  `SymplecticGeometry.CollarChartData.apply_collar_half_eq`: for such data, the points of the
  collar segment other than `p`, among them `q`, lie in the stratum of `t`.
* `SymplecticGeometry.CollarChartData.preimage_Iic_inter_segment_subset`: a closed stratum
  `M^{≤s}` with `¬ t ≤ s` meets the collar segment only in `p`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], proof of Proposition 6.2.3:
  the passage from a closed stratum to its boundary.
-/

public section

noncomputable section

open Metric Set Topology TauCeti

universe w

namespace TauCeti.IsCellLike

open SymplecticGeometry

variable {S : Type*} [PartialOrder S] {dim : S → ℤ} {M : Type w} [TopologicalSpace M]
  {σ : M → S}

/-- **Collar suspension data for the boundary of a closed top stratum.** Let `σ` be a cell-like
stratification of a manifold `M` with boundary `B` of dimension `d`, let `p ∉ B`, and
let `t` be a stratum with `σ p < t` and `dim t = d`. Then there are data
`SymplecticGeometry.CollarChartData` for the closed stratum `M^{≤t}` with boundary `M^{<t}` at
`p`, with an interior chart of `M` read in `ULift (EuclideanSpace ℝ (Fin m))`, `m = d`. Through
`SymplecticGeometry.CollarChartData.localHomologyIso` they give the isomorphism
`Hₖ(M^{<t}, M^{<t} ∖ {p}) ≅ Hₖ₊₁(M, M ∖ {p})` when `M` is moreover Hausdorff. -/
theorem exists_collarChartData (h : IsCellLike σ dim) {B : Set M} {d : ℤ}
    (hM : IsManifoldBoundaryPair (univ : Set M) B d) {p : M} (hpB : p ∉ B) {t : S}
    (hpt : σ p < t) (ht : dim t = d) :
    ∃ m : ℕ, (m : ℤ) = d ∧
      Nonempty (CollarChartData (σ ⁻¹' Iic t) (σ ⁻¹' Iio t) p
        (ULift.{w} (EuclideanSpace ℝ (Fin m)))) := by
  obtain ⟨m, hm, φ, -, -, r, hr, hrφ, -, hrn, hball⟩ :=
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
    simpa only [hqt] using h.preimage_Iic_mem_nhds_of_dim_eq hM (x := (q : M)) (by rw [hqt, ht])
  obtain ⟨-, hqb⟩ := hball _ (hcV (mem_range_self _))
  have hconv : Convex ℝ (closedBall (φ p) r) := convex_closedBall _ _
  exact ⟨m, hm, ⟨{
    subset := fun x hx ↦ mem_preimage.2 (le_of_lt hx)
    domain := D
    collar := c
    isCollar := hc
    base := z
    coe_base := rfl
    subset_preimage := hDB
    domain_mem_nhdsWithin :=
      (preimage_coe_mem_nhds_subtype (a := ⟨(z : Y), hDB z.property⟩)).1
        (hDo.mem_nhds z.property)
    inter_collarSegment_subset := hKB
    mem_nhds := hqY
    chart := φ
    compactSet := closedBall (φ p) r
    isCompact_compactSet := isCompact_closedBall _ _
    compactSet_subset_target := hrφ
    image_collarSegment_subset := by
      rw [image_subset_iff, IsCollar.collarSegment_def]
      exact (image_subset_range _ _).trans hcV
    starConvex := hconv.starConvex (mem_closedBall_self hr.le)
    starConvex_collar := hconv.starConvex hqb }⟩⟩

end TauCeti.IsCellLike

namespace SymplecticGeometry.CollarChartData

/-! ### The collar segment of a closed stratum -/

variable {S : Type*} [PartialOrder S] {M : Type w} [TopologicalSpace M] {σ : M → S} {t : S}
  {p : M} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : CollarChartData (σ ⁻¹' Iic t) (σ ⁻¹' Iio t) p E)

/-- Every point other than `p` of the collar segment of data for the closed stratum `M^{≤t}`
with boundary `M^{<t}` lies in the stratum of `t`. -/
lemma apply_eq_of_mem_segment {x : M} (hx : x ∈ c.segment) (hxp : x ≠ p) : σ x = t :=
  (c.segment_subset hx).lt_or_eq.resolve_left fun hxt ↦ hxp (c.inter_segment_subset ⟨hxt, hx⟩)

/-- The point of the collar at depth `1 / 2`, for data for the closed stratum `M^{≤t}` with
boundary `M^{<t}`, lies in the stratum of `t`. -/
lemma apply_collar_half_eq : σ (c.collar (c.base, CollarModel.half) : M) = t :=
  c.apply_eq_of_mem_segment c.collar_half_mem_segment c.collar_half_ne

/-- For data for the closed stratum `M^{≤t}` with boundary `M^{<t}`, the closed stratum `M^{≤s}`
of a stratum `s` with `¬ t ≤ s`, such as one with `s < t`, or any `s ≠ t` when `t` is maximal,
meets the collar segment only in `p`. -/
lemma preimage_Iic_inter_segment_subset {s : S} (hts : ¬ t ≤ s) :
    σ ⁻¹' Iic s ∩ c.segment ⊆ {p} := by
  rintro x ⟨hxs, hx⟩
  by_contra hxp
  exact hts (c.apply_eq_of_mem_segment hx hxp ▸ hxs)

end SymplecticGeometry.CollarChartData

end
