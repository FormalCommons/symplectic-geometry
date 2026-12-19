/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Smoothness of sections read in charts

A section `s` of a fibre bundle `V` over a manifold `M`, with fibre a normed space `F`, is `Cⁿ`
at `x₀` exactly when its fibre coordinates in the trivialization at `x₀`, read through the
inverse of the extended chart at `x₀`, form a map that is `Cⁿ` at the image of `x₀` within the
range of the model (`Bundle.contMDiffAt_section_iff_contDiffWithinAt`). This combines Mathlib's
characterization `Bundle.contMDiffAt_section_iff` of `Cⁿ` sections with `contMDiffAt_iff_source`.

As a consequence, `s` is `Cⁿ` at `x₀` as soon as that map is `Cⁿ` on the part of the chart's
target that the chart sends into the base set of the trivialization
(`Bundle.contMDiffAt_section_of_contDiffOn`). That set need not be open: on a manifold with
boundary it is a neighbourhood of the base point only within the range of the model. When the
chart sends its whole target into the base set, as Tau Ceti's
`TauCeti.Manifold.contDiffOn_trivializationAt_extChartAt_symm_prod` assumes, that set is the
whole target, and for a single section the lemma is then a converse of Tau Ceti's.
-/

public section

open Bundle Set
open scoped Manifold

namespace Bundle

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] {n : WithTop ℕ∞} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- A section `s` is `Cⁿ` at `x₀` if and only if its fibre coordinates in the trivialization at
`x₀`, read through the inverse of the extended chart at `x₀`, are `Cⁿ` within the range of the
model at the image of `x₀`. -/
theorem contMDiffAt_section_iff_contDiffWithinAt {s : ∀ x, V x} {x₀ : M} :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) x₀ ↔
      ContDiffWithinAt 𝕜 n (fun y ↦ (trivializationAt F V x₀
        ⟨(extChartAt I x₀).symm y, s ((extChartAt I x₀).symm y)⟩).2) (range I)
        (extChartAt I x₀ x₀) := by
  rw [contMDiffAt_section_iff, contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt,
    Function.comp_def]

/-- **A section that is smooth in a chart is smooth.** If the fibre coordinates of a section `s`
in the trivialization at `x₀`, read through the inverse of the extended chart at `x₀`, are `Cⁿ` on
the points of the chart's target that the chart sends into the base set of the trivialization,
then `s` is `Cⁿ` at `x₀`. -/
theorem contMDiffAt_section_of_contDiffOn {s : ∀ x, V x} {x₀ : M}
    (h : ContDiffOn 𝕜 n (fun y ↦ (trivializationAt F V x₀
      ⟨(extChartAt I x₀).symm y, s ((extChartAt I x₀).symm y)⟩).2)
      ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (trivializationAt F V x₀).baseSet)) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) x₀ :=
  contMDiffAt_section_iff_contDiffWithinAt.2 <| (h _ ⟨mem_extChartAt_target x₀, by
      simpa using mem_baseSet_trivializationAt F V x₀⟩).mono_of_mem_nhdsWithin
    (Filter.inter_mem (extChartAt_target_mem_nhdsWithin x₀)
      (nhdsWithin_le_nhds (extChartAt_preimage_mem_nhds
        ((trivializationAt F V x₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀)))))

end Bundle

end
