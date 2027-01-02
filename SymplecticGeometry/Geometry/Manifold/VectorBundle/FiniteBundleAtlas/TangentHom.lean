/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Hom

/-!
# Finite bundle atlases: undoing the chart reading of a one-form

Let `A` be a finite bundle atlas of a vector bundle `V` over a manifold `M` modelled on a real
normed space `E` (`TauCeti.FiniteBundleAtlas`), and `ω` a `V`-valued one-form on `M`. At a point
`x` of the domain of chart `i`, the reading of `ω` in chart `i` of the one-form atlas
`A.tangentHom`, taken at the chart point of `x`, precomposed with the derivative of the chart at
`x` and followed by the inverse `(A.triv i).symmL ℝ x` of the trivialization of `V`, is `ω x`
(`TauCeti.FiniteBundleAtlas.symmL_comp_coord_tangentHom_comp_mfderiv_chart`). So the
trivializations that the chart reading inserts cancel against their inverses.

The proof follows the last steps of Tau Ceti's
`TauCeti.FiniteBundleAtlas.coord_tangentHom_comp_mfderiv`: it writes the derivative of the chart as
the trivialization of the tangent bundle at the centre of the chart, and cancels it, and the
trivialization of `V`, against their inverses with
`Bundle.Trivialization.symmL_continuousLinearMapAt`.
-/

public section

open Bundle
open scoped Manifold

universe u

namespace TauCeti

namespace FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

/-- **A one-form is recovered from its chart reading.** At a point `x` of the domain of chart `i`
of `A`, the reading of a `V`-valued one-form `ω` in chart `i` of `A.tangentHom` at `A.chart i x`,
precomposed with the derivative of the chart at `x` and followed by the inverse of the
trivialization `A.triv i` at `x`, is `ω x`. -/
theorem symmL_comp_coord_tangentHom_comp_mfderiv_chart (A : FiniteBundleAtlas E M F V)
    {i : Fin A.n} {x : M} (hx : x ∈ A.dom i) (ω : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) :
    (A.triv i).symmL ℝ x ∘L (A.tangentHom.coord i ω (A.chart i x) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A.chart i) x) = ω x := by
  have hsrc := A.dom_subset_chart_source i hx
  have hb : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.center i)).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  -- The derivative of the chart is the trivialization of the tangent bundle at its centre.
  have hchart : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A.chart i) x =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.center i)).continuousLinearMapAt ℝ x := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hsrc, extChartAt_coe,
      modelWithCornersSelf_coe, Function.id_comp]
  rw [hchart, coord_tangentHom, (A.chart i).left_inv hsrc]
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [Trivialization.symmL_continuousLinearMapAt _ hb,
    Trivialization.symmL_continuousLinearMapAt _ (A.dom_subset_baseSet i hx)]

end FiniteBundleAtlas

end TauCeti

end
