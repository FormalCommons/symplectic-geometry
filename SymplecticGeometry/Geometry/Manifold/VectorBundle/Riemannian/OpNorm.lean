/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

/-!
# Operator norms out of the fibres of a rescaled metric

Multiplying a `C^n` Riemannian metric `g` on a vector bundle by a positive function `f` on the
base multiplies the norm of each vector over `b` by `√(f b)` (Tau Ceti's
`Bundle.ContMDiffRiemannianMetric.norm_rescale`). This file deduces that the operator norm of a
continuous linear map from the fibre over `b` to a normed space is divided by `√(f b)`
(`Bundle.ContMDiffRiemannianMetric.opNorm_rescale`). Tau Ceti's
`TauCeti.WithMetric.norm_covector_rescale` is the case of covectors on a copy of a manifold that
carries the rescaled metric of its tangent bundle; here the target is any normed space and both
metrics are installed on the same fibres, in turn.

## Main results

* `Bundle.ContMDiffRiemannianMetric.opNorm_rescale`: `‖L‖_{f g} = (√(f b))⁻¹ ‖L‖_g` for a
  continuous linear map `L` out of the fibre over `b`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (conformal metrics).
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace Bundle.ContMDiffRiemannianMetric

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, ContinuousConstSMul ℝ (E b)] [∀ b, IsTopologicalAddGroup (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℝ G]

/-- Rescaling a metric by a positive function `f` divides the operator norm of each continuous
linear map out of the fibre over `b` by `√(f b)`. -/
theorem opNorm_rescale (g : ContMDiffRiemannianMetric IB n F E) (f : B → ℝ)
    (hf : ContMDiff IB 𝓘(ℝ) n f) (hf_pos : ∀ b, 0 < f b) (b : B) (L : E b →L[ℝ] G) :
    (letI : RiemannianBundle E := ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩; ‖L‖) =
      (√(f b))⁻¹ * (letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩; ‖L‖) := by
  have ha : 0 < √(f b) := Real.sqrt_pos.2 (hf_pos b)
  have hv := g.norm_rescale f hf hf_pos b
  -- The bound `‖L v‖ ≤ ‖L‖ ‖v‖` and `0 ≤ ‖L‖` for each metric.
  have hle₀ (v : E b) : ‖L v‖ ≤ (letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩; ‖L‖) *
      (letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩; ‖v‖) := by
    let _ : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
    exact L.le_opNorm v
  have hle₁ (v : E b) : ‖L v‖ ≤
      (letI : RiemannianBundle E := ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩; ‖L‖) *
        (letI : RiemannianBundle E := ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩; ‖v‖) := by
    let _ : RiemannianBundle E := ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩
    exact L.le_opNorm v
  have hN₀ : 0 ≤ (letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩; ‖L‖) := by
    let _ : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
    exact norm_nonneg L
  have hN₁ : 0 ≤
      (letI : RiemannianBundle E := ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩; ‖L‖) := by
    let _ : RiemannianBundle E := ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩
    exact norm_nonneg L
  refine le_antisymm ?_ ?_
  · let _ : RiemannianBundle E := ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩
    refine L.opNorm_le_bound (mul_nonneg (inv_nonneg.2 ha.le) hN₀) fun v ↦ ?_
    rw [hv, mul_mul_mul_comm, inv_mul_cancel₀ ha.ne', one_mul]
    exact hle₀ v
  · rw [inv_mul_le_iff₀ ha]
    let _ : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
    refine L.opNorm_le_bound (mul_nonneg ha.le hN₁) fun v ↦ ?_
    rw [mul_comm (√(f b)), mul_assoc, ← hv]
    exact hle₁ v

end Bundle.ContMDiffRiemannianMetric

end
