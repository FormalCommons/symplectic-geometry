/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.UnitaryCoframe
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic

/-!
# The metric against the coefficients in the dual unitary frame

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, with a
smooth Riemannian metric, let `b` be a complex basis of `E` indexed by a finite linear order `ι`,
and let `φ = extChartAt 𝓘(ℝ, E) p`. The vectors `X j z = unitaryCoframeDualAt b p j z` of `E` read
in the chart the frame dual to the unitary frame of `(0,1)`-forms. For `F : ι → ℂ`, carry
`∑ j, F j • X j z` to the tangent space at `φ.symm z` by the differential of `φ.symm`. This file
shows that on a compact subset of the chart target, and so on the image under `φ` of
`U = unitaryCoframeDomain E p`, the squared Riemannian norm of that tangent vector is bounded above
and below by positive multiples of `∑ j, ‖F j‖ ^ 2`, with constants independent of the point.
These are the comparisons between the pointwise norm of the metric and the coefficients in the
frame that the local `L²` estimates of Hörmander, §5.2, use.

On a compact subset of the target, this is the library's general comparison
`IsCompact.exists_mul_sum_norm_sq_le_inner_mfderivWithin_extChartAt_symm_sum_smul`, for the
frame `X`: it is continuous there (`contDiffOn_unitaryCoframeDualAt`), and linearly independent
at each point (`linearIndependent_unitaryCoframeDualAt`). The image under `φ` of
`closure U` is such a compact set.

## Main results

* `exists_mul_sum_norm_sq_le_inner_mfderivWithin_sum_smul_unitaryCoframeDualAt_of_isCompact`:
  the two-sided comparison on a compact subset of the chart target.
* `exists_mul_sum_norm_sq_le_inner_mfderivWithin_sum_smul_unitaryCoframeDualAt`:
  the same on the image under the chart of `unitaryCoframeDomain E p`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Bundle Set
open scoped Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type*}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (b : Module.Basis ι ℂ E) (p : M)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [LinearOrder ι]
  [LocallyFiniteOrderBot ι] [Fintype ι]

namespace SymplecticGeometry

-- Named, as the next instance is: the automatic names are those of the same instances of other
-- files of `Dbar/`, and a file that imports several of them would see them twice.
local instance instIsManifoldDualFrameMetric : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local instance instIsContinuousRiemannianBundleDualFrameMetric :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- **The metric against the dual unitary frame on a compact set.** On a compact subset `K` of the
target of the chart `φ` at `p`, there are constants `0 < c ≤ c'` such that, for every `z ∈ K` and
every `F : ι → ℂ`, the tangent vector `v` at `φ.symm z` that the differential of `φ.symm` gives
from `∑ j, F j • unitaryCoframeDualAt b p j z` satisfies
`c * ∑ j, ‖F j‖ ^ 2 ≤ ⟪v, v⟫ ≤ c' * ∑ j, ‖F j‖ ^ 2` for the Riemannian metric. -/
theorem exists_mul_sum_norm_sq_le_inner_mfderivWithin_sum_smul_unitaryCoframeDualAt_of_isCompact
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ c c' : ℝ, 0 < c ∧ c ≤ c' ∧ ∀ z ∈ K, ∀ F : ι → ℂ,
      c * ∑ j, ‖F j‖ ^ 2 ≤
        ⟪mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E)⟫ ∧
      ⟪mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E)⟫ ≤ c' * ∑ j, ‖F j‖ ^ 2 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  exact hK.exists_mul_sum_norm_sq_le_inner_mfderivWithin_extChartAt_symm_sum_smul hKt
    (fun j ↦ (contDiffOn_unitaryCoframeDualAt b p j).continuousOn.mono hKt)
    fun z hz ↦ linearIndependent_unitaryCoframeDualAt b p (hKt hz)

/-- **The metric against the dual unitary frame.** Let `φ` be the chart at `p`. There are
constants `0 < c ≤ c'` such that, for every `z` in the image under `φ` of
`unitaryCoframeDomain E p` and every `F : ι → ℂ`, the tangent vector `v` at `φ.symm z` that the
differential of `φ.symm` gives from `∑ j, F j • unitaryCoframeDualAt b p j z` satisfies
`c * ∑ j, ‖F j‖ ^ 2 ≤ ⟪v, v⟫ ≤ c' * ∑ j, ‖F j‖ ^ 2` for the Riemannian metric. -/
theorem exists_mul_sum_norm_sq_le_inner_mfderivWithin_sum_smul_unitaryCoframeDualAt [T2Space M] :
    ∃ c c' : ℝ, 0 < c ∧ c ≤ c' ∧
      ∀ z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p, ∀ F : ι → ℂ,
      c * ∑ j, ‖F j‖ ^ 2 ≤
        ⟪mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E)⟫ ∧
      ⟪mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ j, F j • unitaryCoframeDualAt b p j z : E)⟫ ≤ c' * ∑ j, ‖F j‖ ^ 2 := by
  obtain ⟨c, c', hc, hcc', h⟩ :=
    exists_mul_sum_norm_sq_le_inner_mfderivWithin_sum_smul_unitaryCoframeDualAt_of_isCompact b p
      (isCompact_image_closure_unitaryCoframeDomain p)
      (image_closure_unitaryCoframeDomain_subset_target p)
  exact ⟨c, c', hc, hcc', fun z hz ↦ h z (image_mono subset_closure hz)⟩

end SymplecticGeometry

end
