/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Topology.OpenPartialHomeomorph.ZeroSlice

/-!
# Neighbourhoods in the product chart of a slice

Let `e : T ⇀ V × F` be an open partial homeomorphism that cuts out the slice `C ⊆ T` by the
vanishing of its first coordinate, and let `Ψ = e.zeroSliceProdChart hC : V × C ⇀ T` be Tau Ceti's
chart `(v, c) ↦ e⁻¹(v, (e c).2)` (`OpenPartialHomeomorph.zeroSliceProdChart`). This file gives the
point-set topology of `T` near a point of the slice that `e` sees, read through `Ψ`.

* On its source, `Ψ` lands in the source of `e` and keeps the first coordinate of `e`
  (`OpenPartialHomeomorph.zeroSliceProdChart_apply_mem_source` and
  `OpenPartialHomeomorph.apply_zeroSliceProdChart_fst`).
* A point `c ∈ K` lies in the source of `e` when `D ×ˢ K` lies in the source of `Ψ` for some
  `D ∋ 0` (`OpenPartialHomeomorph.coe_mem_source_of_prod_subset_zeroSliceProdChart_source`).
* For a point `z` of the slice in the source of `e`, the image under `Ψ` of `D ×ˢ K`, with `D` a
  neighbourhood of `0` in `V` and `K` one of `z` in `C`, is a neighbourhood of `z` in `T`
  (`OpenPartialHomeomorph.image_mem_nhds_zeroSliceProdChart`).
* For `V` a pseudometric space, each compact neighbourhood of such a `z` in `C` contains one,
  `K₁`, with `closedBall 0 r ×ˢ K₁` inside the source of `Ψ` for some `r > 0`, when `C` is an
  `R1Space` (`OpenPartialHomeomorph.exists_closedBall_prod_subset_zeroSliceProdChart_source`);
  and for each open neighbourhood `U` of `z` in `T`, some product `closedBall 0 r ×ˢ v` with
  `v ∈ 𝓝 z` lies in the source of `Ψ` and is sent into `U`
  (`OpenPartialHomeomorph.exists_closedBall_prod_subset_zeroSliceProdChart_source_inter_preimage`).

The image under `Ψ` of a compact subset of its source is compact by
`OpenPartialHomeomorph.isCompact_image_of_subset_source`.

These statements use only the hypothesis `hC` of Tau Ceti's construction, so they apply to the
normal slice charts of `SymplecticGeometry.IsNormalSliceChart` through
`SymplecticGeometry.IsNormalSliceChart.mem_iff_fst_eq_zero`.
-/

public section

open Set Topology

namespace OpenPartialHomeomorph

section Topology

variable {T V F : Type*} [TopologicalSpace T] [TopologicalSpace V] [Zero V] [TopologicalSpace F]
  (e : OpenPartialHomeomorph T (V × F)) {C : Set T} [Nonempty C]
  (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0)

/-- The chart `OpenPartialHomeomorph.zeroSliceProdChart` sends a point of its source into the
source of `e`. -/
theorem zeroSliceProdChart_apply_mem_source {w : V × C}
    (hw : w ∈ (e.zeroSliceProdChart hC).source) : e.zeroSliceProdChart hC w ∈ e.source := by
  rw [zeroSliceProdChart_apply]
  exact e.map_target ((e.mem_zeroSliceProdChart_source hC).1 hw).2

/-- On its source, the chart `OpenPartialHomeomorph.zeroSliceProdChart` keeps the first
coordinate: the first coordinate of `e` at the image of `(v, c)` is `v`. -/
theorem apply_zeroSliceProdChart_fst {w : V × C} (hw : w ∈ (e.zeroSliceProdChart hC).source) :
    (e (e.zeroSliceProdChart hC w)).1 = w.1 := by
  rw [zeroSliceProdChart_apply, e.right_inv ((e.mem_zeroSliceProdChart_source hC).1 hw).2]

/-- A point `c ∈ K` of the slice lies in the source of `e` when `D ×ˢ K` lies in the source of
the chart `OpenPartialHomeomorph.zeroSliceProdChart` for some `D ∋ 0`. -/
theorem coe_mem_source_of_prod_subset_zeroSliceProdChart_source {D : Set V} {K : Set C}
    (hDK : D ×ˢ K ⊆ (e.zeroSliceProdChart hC).source) (h0 : (0 : V) ∈ D) {c : C} (hcK : c ∈ K) :
    (c : T) ∈ e.source :=
  ((e.mem_zeroSliceProdChart_source hC).1 (hDK (mk_mem_prod h0 hcK))).1

/-- For a point `z` of the slice in the source of `e`, a neighbourhood `D` of `0` in `V` and a
neighbourhood `K` of `z` in `C`, the image of `D ×ˢ K` under the chart
`OpenPartialHomeomorph.zeroSliceProdChart` is a neighbourhood of `z` in `T`. -/
theorem image_mem_nhds_zeroSliceProdChart {z : C} (hz : (z : T) ∈ e.source) {D : Set V}
    {K : Set C} (hD : D ∈ 𝓝 0) (hK : K ∈ 𝓝 z) :
    e.zeroSliceProdChart hC '' (D ×ˢ K) ∈ 𝓝 (z : T) := by
  have h := (e.zeroSliceProdChart hC).image_mem_nhds
    (e.mk_zero_mem_zeroSliceProdChart_source hC hz) (prod_mem_nhds hD hK)
  rwa [e.zeroSliceProdChart_mk_zero hC hz] at h

end Topology

section Metric

open Metric

variable {T V F : Type*} [TopologicalSpace T] [PseudoMetricSpace V] [Zero V] [TopologicalSpace F]
  (e : OpenPartialHomeomorph T (V × F)) {C : Set T} [Nonempty C]
  (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0)

/-- **A closed ball times a compact neighbourhood inside the product chart.** Let `z` be a point
of the slice in the source of `e`, and `K` a compact neighbourhood of `z` in `C`, with `C` an
`R1Space`. Then `K` contains a compact neighbourhood `K₁` of `z` in `C` such that, for some
`r > 0`, the product `closedBall 0 r ×ˢ K₁` lies in the source of the chart
`OpenPartialHomeomorph.zeroSliceProdChart`. -/
theorem exists_closedBall_prod_subset_zeroSliceProdChart_source [R1Space C] {z : C}
    (hz : (z : T) ∈ e.source) {K : Set C} (hK : IsCompact K) (hKz : K ∈ 𝓝 z) :
    ∃ K₁ ⊆ K, IsCompact K₁ ∧ K₁ ∈ 𝓝 z ∧ ∃ r : ℝ, 0 < r ∧
      closedBall (0 : V) r ×ˢ K₁ ⊆ (e.zeroSliceProdChart hC).source := by
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1
    ((e.zeroSliceProdChart hC).open_source.mem_nhds (e.mk_zero_mem_zeroSliceProdChart_source hC hz))
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨K₁, hK₁z, hK₁, hK₁KW⟩ := exists_mem_nhds_isCompact_mapsTo_of_isCompact_mem_nhds
    continuous_id (Filter.inter_mem hKz hW) hK hKz
  exact ⟨K₁, fun y hy ↦ (hK₁KW hy).1, hK₁, hK₁z, r, hr,
    fun p hp ↦ hUW ⟨hrU hp.1, (hK₁KW hp.2).2⟩⟩

/-- **A closed ball times a neighbourhood inside the product chart, landing in an open set.** Let
`z` be a point of the slice in the source of `e`, and `U` an open neighbourhood of `z` in `T`.
Then for some `r > 0` and some neighbourhood `v` of `z` in `C`, the product
`closedBall 0 r ×ˢ v` lies in the source of the chart `OpenPartialHomeomorph.zeroSliceProdChart`,
which sends it into `U`. -/
theorem exists_closedBall_prod_subset_zeroSliceProdChart_source_inter_preimage {z : C}
    (hz : (z : T) ∈ e.source) {U : Set T} (hU : IsOpen U) (hzU : (z : T) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ v ∈ 𝓝 z, closedBall (0 : V) r ×ˢ v ⊆
      (e.zeroSliceProdChart hC).source ∩ e.zeroSliceProdChart hC ⁻¹' U := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1
    (((e.zeroSliceProdChart hC).continuousOn.isOpen_inter_preimage
      (e.zeroSliceProdChart hC).open_source hU).mem_nhds
      ⟨e.mk_zero_mem_zeroSliceProdChart_source hC hz, by
        rwa [mem_preimage, e.zeroSliceProdChart_mk_zero hC hz]⟩)
  obtain ⟨r, hr, hru⟩ := nhds_basis_closedBall.mem_iff.1 hu
  exact ⟨r, hr, v, hv, fun p hp ↦ huv ⟨hru hp.1, hp.2⟩⟩

end Metric

end OpenPartialHomeomorph

end
