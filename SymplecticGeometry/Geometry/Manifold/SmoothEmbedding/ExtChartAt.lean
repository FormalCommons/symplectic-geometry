/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Inverse extended charts as smooth embeddings

Let `M` be a `C^n` manifold modelled on `I : ModelWithCorners 𝕜 E H`. On every open subset `P`
of the model space `E` contained in the target of the extended chart `extChartAt I x`, the inverse
chart is a `C^n` smooth embedding `P → M` (`isSmoothEmbedding_extChartAt_symm`).

It is an immersion with trivial complement: in the chart of `P` at a point and the chart of `M`
at `x`, it is the identity. It is injective, and an open map: it maps an open subset `U` of `P`
onto the points of the chart's source that the chart sends into `U`, an open set. So it is an
open embedding.

## Main results

* `isSmoothEmbedding_extChartAt_symm`: the inverse of an extended chart, on an open subset of its
  target, is a smooth embedding.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 1, for immersions and
  embeddings.
-/

public section

open scoped Manifold ContDiff
open Set Topology TopologicalSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H M : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} [IsManifold I n M]

/-- Let `M` be a `C^n` manifold modelled on `E`, and let `x ∈ M`. On every open subset `P` of `E`
contained in the target of the extended chart at `x`, the inverse `(extChartAt I x).symm` of that
chart is a `C^n` smooth embedding `P → M`. -/
theorem isSmoothEmbedding_extChartAt_symm (x : M) {P : Opens E}
    (hP : (P : Set E) ⊆ (extChartAt I x).target) :
    Manifold.IsSmoothEmbedding 𝓘(𝕜, E) I n fun y : P ↦ (extChartAt I x).symm y := by
  have hf : Continuous fun y : P ↦ (extChartAt I x).symm y :=
    (continuousOn_extChartAt_symm x).comp_continuous continuous_subtypeVal
      fun y ↦ hP y.property
  have hleft (y : P) : extChartAt I x ((extChartAt I x).symm y) = y :=
    (extChartAt I x).right_inv (hP y.property)
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun y ↦ ?_, ?_⟩
  · refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hf.continuousAt
      (.prodUnique 𝕜 E PUnit.{1}) (chartAt E y) (chartAt H x) (mem_chart_source E y) ?_
      (IsManifold.chart_mem_maximalAtlas y) (IsManifold.chart_mem_maximalAtlas x) ?_
    · rw [← extChartAt_source (I := I)]
      exact (extChartAt I x).map_target (hP y.property)
    · intro z hz
      replace hz : z ∈ (chartAt E y).target := by simpa using hz
      have hw : ((chartAt E y).symm z : E) = z := by
        rw [TopologicalSpace.Opens.chartAt_eq] at hz ⊢
        simpa using ((chartAt E y.val).subtypeRestr_symm_eqOn ⟨y⟩ hz).symm
      simpa [hw] using hleft ((chartAt E y).symm z)
  · refine (IsOpenEmbedding.of_continuous_injective_isOpenMap hf
      (fun y z h ↦ Subtype.ext ((hleft y).symm.trans ((congrArg _ h).trans (hleft z))))
      fun U hU ↦ ?_).isEmbedding
    -- The image of `U` is the preimage of `U` under the chart, within its source.
    convert isOpen_extChartAt_preimage' (I := I) x (P.isOpen.isOpenMap_subtypeVal U hU) using 1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(extChartAt I x).map_target (hP y.property), y, hy, (hleft y).symm⟩
    · rintro ⟨hz, y, hy, hyz⟩
      exact ⟨y, hy, (congrArg (extChartAt I x).symm hyz).trans ((extChartAt I x).left_inv hz)⟩

end
