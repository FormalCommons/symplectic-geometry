/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.CutoffTranslation.OnePoint
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.LocalDiffeomorph

/-!
# Smoothness of the inverse cut-off translation on the projective line

For a normed field `𝕜` over `ℝ` that is a proper space, such as `ℂ`, the projective line
`OnePoint 𝕜` has Tau Ceti's smooth structure. The inverse of the extension
`cutoffTranslationOnePoint` of the cut-off translation of `𝕜` is then a smooth map of
`OnePoint 𝕜`, for `OnePoint 𝕜` regarded as a manifold over `ℝ`: on `𝕜` it is the inverse of the
cut-off translation, a smooth map, read through the inclusion `𝕜 → OnePoint 𝕜`
(`OnePoint.contMDiffAt_comp_coe_iff`), and near `∞` it is the identity
(`cutoffTranslationOnePoint_symm_eventuallyEq_id`).

## Main results

* `SymplecticGeometry.contMDiff_cutoffTranslationOnePoint_symm`: the inverse of the extension of
  the cut-off translation to `OnePoint 𝕜` is `C^m` for every `m : ℕ∞`.
-/

public section

open Filter
open scoped Manifold NNReal OnePoint

namespace SymplecticGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [ProperSpace 𝕜]
  [HasContDiffBump 𝕜] {ι : Type*} [Fintype ι] {χ : ContDiffBump (0 : 𝕜)} {a d : ι → 𝕜}
  {L : ℝ≥0}

/-- **The inverse of the cut-off translation of the projective line is smooth.** The inverse of
the extension of the cut-off translation of `𝕜` to `OnePoint 𝕜` is `C^m` for every `m : ℕ∞`, for
`OnePoint 𝕜` regarded as a manifold over `ℝ`. -/
theorem contMDiff_cutoffTranslationOnePoint_symm (hL : LipschitzWith L χ)
    (hd : L * ∑ i, ‖d i‖ < 1 / 2) {m : ℕ∞} :
    ContMDiff 𝓘(ℝ, 𝕜) 𝓘(ℝ, 𝕜) m (cutoffTranslationOnePoint χ a d hL hd).symm := by
  suffices h : ContMDiff 𝓘(ℝ, 𝕜) 𝓘(ℝ, 𝕜) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (cutoffTranslationOnePoint χ a d hL hd).symm from
    h.of_le (WithTop.coe_le_coe.2 le_top)
  intro z
  induction z using OnePoint.rec with
  | infty =>
    exact contMDiffAt_id.congr_of_eventuallyEq
      (cutoffTranslationOnePoint_symm_eventuallyEq_id hL hd)
  | coe z =>
    rw [← OnePoint.contMDiffAt_comp_coe_iff]
    have hc : ContMDiff 𝓘(ℝ, 𝕜) 𝓘(ℝ, 𝕜) ((⊤ : ℕ∞) : WithTop ℕ∞) ((↑) : 𝕜 → OnePoint 𝕜) :=
      (OnePoint.contMDiff_coe.restrictScalars' ℝ).of_le le_top
    exact ((hc.comp (cutoffTranslation χ a d hL hd (n := ⊤) le_top).symm.contMDiff) z)
      |>.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ cutoffTranslationOnePoint_symm_coe hL hd le_top w)

end SymplecticGeometry

end
