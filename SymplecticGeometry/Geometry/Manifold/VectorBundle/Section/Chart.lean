/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Smoothness of sections read in charts

A section `s` of a fibre bundle `V` over a manifold `M`, with fibre a normed space `F`, is
`Cⁿ` at `x₀` as soon as its fibre coordinates in the trivialization at `x₀`, read through the
inverse of the extended chart at `x₀`, form a `Cⁿ` map on the chart's target
(`Bundle.contMDiffAt_section_of_contDiffOn`). The target need not be open: on a manifold
with boundary it is a neighbourhood of the base point only within the range of the model. This
is a converse of Tau Ceti's
`TauCeti.Manifold.contDiffOn_trivializationAt_extChartAt_symm_prod`, for a single section, and
follows from Mathlib's characterization `Bundle.contMDiffAt_section_iff` of `Cⁿ` sections.
-/

public section

open Bundle Set
open scoped Manifold

namespace Bundle

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] {n : WithTop ℕ∞} [IsManifold I n M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- **A section that is smooth in a chart is smooth.** If the fibre coordinates of a section `s`
in the trivialization at `x₀`, read through the inverse of the extended chart at `x₀`, are `Cⁿ` on
the chart's target, then `s` is `Cⁿ` at `x₀`. -/
theorem contMDiffAt_section_of_contDiffOn {s : ∀ x, V x} {x₀ : M}
    (h : ContDiffOn 𝕜 n (fun y ↦ (trivializationAt F V x₀
      ⟨(extChartAt I x₀).symm y, s ((extChartAt I x₀).symm y)⟩).2) (extChartAt I x₀).target) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) x₀ := by
  rw [contMDiffAt_section_iff]
  -- In the chart's source, the fibre coordinates are the chart expression composed with the chart.
  have hc : ContMDiffOn I 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F V x₀
      ⟨(extChartAt I x₀).symm (extChartAt I x₀ x),
        s ((extChartAt I x₀).symm (extChartAt I x₀ x))⟩).2) (extChartAt I x₀).source :=
    (contMDiffOn_iff_contDiffOn.2 h).comp (extChartAt_source (I := I) x₀ ▸ contMDiffOn_extChartAt)
      fun x hx ↦ (extChartAt I x₀).map_source hx
  refine (hc.contMDiffAt (extChartAt_source_mem_nhds x₀)).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hx
  rw [(extChartAt I x₀).left_inv hx]

end Bundle

end
