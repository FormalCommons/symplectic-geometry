/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.TangentCone.Basic
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Tangent cones of sets containing a linear slice of a chart

A complement to Tau Ceti's `TauCeti/Geometry/Manifold/TangentCone/Basic.lean`. Let `q` be a chart
of the maximal atlas of a manifold modelled on a vector space `E`, `y` a point of its source and
`L` a closed subspace of `E` through `q y`. If a set `s` contains the points `q.symm w` for all
`w ∈ L` near `q y`, then every vector whose image under the differential of `q` at `y` lies in `L`
is tangent to `s` at `y`. If moreover the span of the tangent cone of `s` at `y` has dimension at
most that of `L`, this span is the preimage of `L` under that differential.

No other property of `s` is assumed: in contrast with Tau Ceti's
`TauCeti.IsSliceChart.span_mtangentConeAt_eq_comap`, `q` need not flatten `s` onto `L`; it is
enough that `s` contains the slice and has no more tangent directions than its dimension. The
proof reads the tangent cone in `q` through Tau Ceti's
`TauCeti.image_mtangentConeAt_eq_tangentConeAt`, as that theorem's proof does.

## Main results

* `TauCeti.exists_mfderiv_eq_and_image_mtangentConeAt`: the differential of `q` at `y` is a
  continuous linear equivalence carrying the tangent cone of any set at `y` onto its tangent cone
  read in `q`.
* `TauCeti.mem_mtangentConeAt_of_mfderiv_mem`: the directions of the slice are tangent to `s`.
* `TauCeti.span_mtangentConeAt_eq_comap_mfderiv_of_finrank_le`: the tangent space of `s` is the
  preimage of `L` when it has dimension at most that of `L`.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 E M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace M] [ChartedSpace E M] {n : ℕ∞ω} [IsManifold 𝓘(𝕜, E) n M]
  {q : OpenPartialHomeomorph M E} {L : Submodule 𝕜 E} {s : Set M} {y : M}

/-- **The differential of a chart carries tangent cones into the chart.** The differential at `y`
of a chart `q` of the maximal `C^n` atlas, `n ≠ 0`, is a continuous linear equivalence `A`, and `A`
maps the tangent cone of any set `s` at `y` onto the tangent cone at `q y` of the image of `s` in
`q`, the preimage of `s` under `q.symm`. -/
theorem exists_mfderiv_eq_and_image_mtangentConeAt (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hy : y ∈ q.source) (s : Set M) :
    ∃ A : E ≃L[𝕜] E, mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q y = (A : E →L[𝕜] E) ∧
      A '' mtangentConeAt 𝓘(𝕜, E) s y = tangentConeAt 𝕜 (q.symm ⁻¹' s) (q y) := by
  have hy' : chartAt E y y ∈ ((chartAt E y).symm.trans q).source := by
    simp [hy, mem_chart_source]
  obtain ⟨A, hA⟩ := exists_hasFDerivAt_symm_trans hn (IsManifold.chart_mem_maximalAtlas y) hq hy'
  have himg := image_mtangentConeAt_eq_tangentConeAt (s := s) hy hA
  rw [OpenPartialHomeomorph.coe_trans] at hA
  exact ⟨A, (hasMFDerivAt_iff_hasFDerivAt_comp_chartAt_symm.2 hA).mfderiv, himg⟩

/-- **The directions of a slice contained in a set are tangent to it.** Let `q` be a chart of the
maximal `C^n` atlas, `n ≠ 0`, `y` a point of its source and `L` a closed subspace containing
`q y`. If `q.symm w` lies in `s` for every `w ∈ L` near `q y`, then every vector whose image under
the differential of `q` at `y` lies in `L` belongs to the tangent cone of `s` at `y`. -/
theorem mem_mtangentConeAt_of_mfderiv_mem (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hL : IsClosed (L : Set E))
    (hy : y ∈ q.source) (hyL : q y ∈ L) (hs : ∀ᶠ w in 𝓝 (q y), w ∈ L → q.symm w ∈ s) :
    ∀ v : E, mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q y v ∈ L → v ∈ mtangentConeAt 𝓘(𝕜, E) s y := by
  obtain ⟨A, hA, himg⟩ := exists_mfderiv_eq_and_image_mtangentConeAt hn hq hy s
  -- Near `q y`, the slice `L` lies in the image of `s` in the chart, so `L` is tangent to it.
  have hLs : (L : Set E) ⊆ tangentConeAt 𝕜 (q.symm ⁻¹' s) (q y) := by
    obtain ⟨N, hN, hNs⟩ := hs.exists_mem
    rw [← L.tangentConeAt_eq hL hyL, ← tangentConeAt_inter_nhds hN]
    exact tangentConeAt_mono fun w hw ↦ hNs w hw.2 hw.1
  intro v hv
  rw [hA] at hv
  obtain ⟨u, hu, huv⟩ := himg ▸ hLs hv
  rwa [← A.injective huv]

/-- **The tangent space of a set containing a slice of the right dimension.** Let `q` be a chart
of the maximal `C^n` atlas, `n ≠ 0`, `y` a point of its source and `L` a finite-dimensional
subspace containing `q y`. If `q.symm w` lies in `s` for every `w ∈ L` near `q y`, and the span of
the tangent cone of `s` at `y` is finite-dimensional, of dimension at most that of `L`, then this
span is the preimage of `L` under the differential of `q` at `y`. -/
theorem span_mtangentConeAt_eq_comap_mfderiv_of_finrank_le [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 L] (hn : n ≠ 0) (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hy : y ∈ q.source) (hyL : q y ∈ L) (hs : ∀ᶠ w in 𝓝 (q y), w ∈ L → q.symm w ∈ s)
    [FiniteDimensional 𝕜 (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y))]
    (hfin : Module.finrank 𝕜 (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y)) ≤
      Module.finrank 𝕜 L) :
    Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y) =
      L.comap (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q y).toLinearMap := by
  obtain ⟨A, hA, -⟩ := exists_mfderiv_eq_and_image_mtangentConeAt hn hq hy s
  refine (Submodule.eq_of_le_of_finrank_le (fun v hv ↦ Submodule.subset_span ?_)
    (hfin.trans_eq ?_)).symm
  · exact mem_mtangentConeAt_of_mfderiv_mem hn hq L.isClosed_of_finiteDimensional hy hyL hs v hv
  · rw [hA]
    exact (Submodule.comap_equiv_eq_map_symm (A : E ≃ₗ[𝕜] E) L ▸
      (A.symm : E ≃ₗ[𝕜] E).finrank_map_eq L).symm

end TauCeti

end
