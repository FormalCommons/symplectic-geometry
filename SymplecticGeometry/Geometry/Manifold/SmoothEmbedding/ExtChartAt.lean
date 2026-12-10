/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Inverse extended charts as smooth embeddings

Let `M` be a manifold without boundary whose model space `E` is a finite-dimensional real or
complex normed space. On the target of the extended chart `extChartAt I x`, an open subset of `E`,
the inverse chart is a `C^n` smooth embedding into `M`, for `1 ≤ n`, and so is its restriction to
any open subset `P` of that target (`isSmoothEmbedding_extChartAt_symm`).

It is smooth by Mathlib's `contMDiffOn_extChartAt_symm`. Its differential is injective since the
chart, differentiable on its source, is a left inverse of it, so it is an immersion by Tau Ceti's
`ContMDiff.isImmersion_of_injective_mfderiv`. It is injective, and an open map: it maps an open
subset `U` of `P` onto the points of the chart's source that the chart sends into `U`, an open
set. So it is an open embedding.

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

variable {𝕜 : Type*} [RCLike 𝕜] {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} [IsManifold I n M]

/-- Let `M` be a `C^n` manifold, `1 ≤ n`, without boundary and modelled on a finite-dimensional
space `E`, and let `x ∈ M`. On every open subset `P` of `E` contained in the target of the
extended chart at `x`, the inverse `(extChartAt I x).symm` of that chart is a `C^n` smooth
embedding `P → M`. -/
theorem isSmoothEmbedding_extChartAt_symm (hn : 1 ≤ n) (x : M) {P : Opens E}
    (hP : (P : Set E) ⊆ (extChartAt I x).target) :
    Manifold.IsSmoothEmbedding 𝓘(𝕜, E) I n fun y : P ↦ (extChartAt I x).symm y := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hf : ContMDiff 𝓘(𝕜, E) I n fun y : P ↦ (extChartAt I x).symm y :=
    (contMDiffOn_extChartAt_symm x).comp_contMDiff contMDiff_subtypeVal fun y ↦ hP y.property
  have hleft (y : P) : extChartAt I x ((extChartAt I x).symm y) = y :=
    (extChartAt I x).right_inv (hP y.property)
  refine ⟨hf.isImmersion_of_injective_mfderiv hn fun y v w hvw ↦ ?_, ?_⟩
  · -- The chart is a left inverse, so the differential of the inclusion of `P` factors through
    -- the differential of `(extChartAt I x).symm`.
    have : IsManifold I 1 M := IsManifold.of_le hn
    have hsrc : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I x).map_target (hP y.property)
    have hcomp := mfderiv_comp y (mdifferentiableAt_extChartAt hsrc)
      ((hf y).mdifferentiableAt hn0)
    rw [show (extChartAt I x ∘ fun y : P ↦ (extChartAt I x).symm y) = Subtype.val from
      funext hleft] at hcomp
    have h := congrArg (mfderiv I 𝓘(𝕜, E) (extChartAt I x) ((extChartAt I x).symm y)) hvw
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp] at h
    exact (Manifold.IsImmersion.of_opens (I := 𝓘(𝕜, E)) (n := 1) P).mfderiv_injective
      one_ne_zero y h
  · refine (IsOpenEmbedding.of_continuous_injective_isOpenMap hf.continuous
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
