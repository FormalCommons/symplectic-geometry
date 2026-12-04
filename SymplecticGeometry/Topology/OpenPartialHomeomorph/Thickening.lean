/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Sets.Opens
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import SymplecticGeometry.Topology.OpenPartialHomeomorph.Compact
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Topology.Algebra.Support

/-!
# Smooth cut-offs between images of thickenings

Let `e` be an open partial homeomorphism from a proper pseudometric space `E` into a
finite-dimensional real normed space `W`, let `S` be an open set of `W`, and let `K` be a compact
subset of the source of `e` whose image lies in an open set `T` of `S`. Then there is a radius
`δ > 0` such that the closed `2 δ`-thickening of `K` lies in the source of `e`, with image in `T`,
and a smooth function `κ` on `S` with values in `[0, 1]` that is `1` near the image of the closed
`δ`-thickening of `K` and whose closed support is compact and lies in `T` and in the image of the
open `2 δ`-thickening of `K`
(`OpenPartialHomeomorph.exists_pos_image_cthickening_subset_and_exists_contMDiff_cutoff`).

The radius comes from Mathlib's `IsCompact.exists_cthickening_subset_open`. The image of the
closed `δ`-thickening is compact (`OpenPartialHomeomorph.isCompact_image_of_subset_source`), that
of the open `2 δ`-thickening is open (`OpenPartialHomeomorph.isOpen_image_of_subset_source`), and
`κ` is the restriction to `S` of Tau Ceti's cut-off `IsCompact.exists_contDiff_cutoff` on `W`
between them.

This is the cut-off used in the construction, after [CieliebakEliashberg2012], Proposition 8.12,
of an integrable complex structure near a totally real disc.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 8.
-/

public section

open Set Metric Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace OpenPartialHomeomorph

variable {E W : Type*} [PseudoMetricSpace E] [ProperSpace E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **A radius and a smooth cut-off near the image of a compact set.** Let `e` be an open partial
homeomorphism from a proper pseudometric space `E` into a finite-dimensional real normed space
`W`, let `K` be a compact subset of its source, and let `T` be an open set of an open set `S` of
`W` whose image in `W` contains `e '' K`. Then there is `δ > 0` such that the closed
`2 δ`-thickening of `K` lies in the source of `e` and its image under `e` in `T`, and a smooth
function `κ` on `S` with values in `[0, 1]` that equals `1` on a neighbourhood of the points of `S`
in the image under `e` of the closed `δ`-thickening of `K`, whose closed support is compact and
lies in `T` and in the image under `e` of the open `2 δ`-thickening of `K`. -/
theorem exists_pos_image_cthickening_subset_and_exists_contMDiff_cutoff
    (e : OpenPartialHomeomorph E W) {S : Opens W} {K : Set E} (hK : IsCompact K)
    (hKe : K ⊆ e.source) {T : Set S} (hT : IsOpen T) (hKT : e '' K ⊆ (↑) '' T) :
    ∃ δ > 0, cthickening (2 * δ) K ⊆ e.source ∧ e '' cthickening (2 * δ) K ⊆ (↑) '' T ∧
      ∃ κ : S → ℝ, ContMDiff 𝓘(ℝ, W) 𝓘(ℝ) ∞ κ ∧ (∀ y, κ y ∈ Icc (0 : ℝ) 1) ∧
        (∀ᶠ y in 𝓝ˢ ((↑) ⁻¹' (e '' cthickening δ K)), κ y = 1) ∧
        HasCompactSupport κ ∧ tsupport κ ⊆ T ∧
        tsupport κ ⊆ (↑) ⁻¹' (e '' thickening (2 * δ) K) := by
  have hTW : IsOpen ((↑) '' T : Set W) := S.isOpen.isOpenMap_subtypeVal _ hT
  -- The radius: twice it keeps the closed thickening in the source and its image in `T`.
  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open
    (e.continuousOn.isOpen_inter_preimage e.open_source hTW)
    (fun p hp ↦ ⟨hKe hp, hKT (mem_image_of_mem e hp)⟩)
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ > 0, ε = 2 * δ := ⟨ε / 2, by positivity, by ring⟩
  have hsrc : cthickening (2 * δ) K ⊆ e.source := fun p hp ↦ (hεU hp).1
  have himT : e '' cthickening (2 * δ) K ⊆ (↑) '' T :=
    image_subset_iff.2 fun p hp ↦ (hεU hp).2
  refine ⟨δ, hδ, hsrc, himT, ?_⟩
  -- The cut-off: a smooth one on `W` between the two images, restricted to `S`.
  have hδ2 : δ ≤ 2 * δ := by linarith
  have hC : IsCompact (e '' cthickening δ K) :=
    e.isCompact_image_of_subset_source hK.cthickening ((cthickening_mono hδ2 _).trans hsrc)
  have hO : IsOpen (e '' thickening (2 * δ) K ∩ (↑) '' T) :=
    (e.isOpen_image_of_subset_source isOpen_thickening
      ((thickening_subset_cthickening _ _).trans hsrc)).inter hTW
  have hCO : e '' cthickening δ K ⊆ e '' thickening (2 * δ) K ∩ (↑) '' T :=
    subset_inter (image_mono (cthickening_subset_thickening' (by positivity) (by linarith) _))
      ((image_mono (cthickening_mono hδ2 _)).trans himT)
  obtain ⟨ψ, hψ, hψr, hψ1, hψc, hψs⟩ := hC.exists_contDiff_cutoff hO hCO
  have hts : tsupport (ψ ∘ (↑) : S → ℝ) ⊆ (↑) ⁻¹' tsupport ψ :=
    tsupport_comp_subset_preimage ψ continuous_subtypeVal
  have hTs : (↑) ⁻¹' tsupport ψ ⊆ T := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := (hψs hy).2
    exact Subtype.val_injective hzy ▸ hz
  refine ⟨ψ ∘ (↑), (contMDiff_iff_contDiff.2 hψ).comp contMDiff_subtypeVal,
    fun y ↦ hψr (mem_range_self _), ?_, ?_, hts.trans hTs, fun y hy ↦ (hψs (hts hy)).1⟩
  · exact Filter.eventually_of_mem
      ((isOpen_interior.preimage continuous_subtypeVal).mem_nhdsSet.2 fun y hy ↦ hψ1 hy)
      fun y hy ↦ interior_subset hy
  · exact hψc.comp_subtypeVal fun z hz ↦ by
      obtain ⟨y, -, rfl⟩ := (hψs hz).2
      exact y.property

end OpenPartialHomeomorph

end
