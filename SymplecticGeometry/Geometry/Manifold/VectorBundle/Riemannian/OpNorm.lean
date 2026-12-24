/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import SymplecticGeometry.Analysis.Normed.Operator.NormApplyEq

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

The proof reads the identity of the fibre as a map from the fibre with `g` to the fibre with the
rescaled metric, which multiplies norms by `√(f b)`, and applies the two comparisons of operator
norms through such a map, `ContinuousLinearMap.sqrt_mul_opNorm_le_of_norm_apply_eq` and
`ContinuousLinearMap.sqrt_mul_opNorm_le_of_norm_apply_eq_of_surjective`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.opNorm_rescale`: `‖L‖_{f g} = (√(f b))⁻¹ ‖L‖_g` for a
  continuous linear map `L` out of the fibre over `b`.

## References

* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (conformal metrics).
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
  -- The identity of `E b` multiplies norms by `√(f b)` from `g` to the rescaled metric.
  have hd (v : E b) :
      1 * (letI : RiemannianBundle E := ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩; ‖v‖) ^ 2 =
        f b * (letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩; ‖v‖) ^ 2 := by
    rw [one_mul, g.norm_rescale f hf hf_pos b v, mul_pow, Real.sq_sqrt (hf_pos b).le]
  -- The two comparisons of operator norms through the identity, with `g` on the source and the
  -- rescaled metric on the target; the instances are passed by hand since both live on `E b`.
  have h₁ := @ContinuousLinearMap.sqrt_mul_opNorm_le_of_norm_apply_eq (E b) (E b) G G
    (letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩; inferInstance)
    (letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩; inferInstance)
    (letI : RiemannianBundle E := ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩; inferInstance)
    (letI : RiemannianBundle E := ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩; inferInstance)
    _ _ _ _ L L id (f b) 1 (fun v ↦ (hd v).le) fun _ ↦ rfl
  have h₂ := @ContinuousLinearMap.sqrt_mul_opNorm_le_of_norm_apply_eq_of_surjective
    (E b) (E b) G G
    (letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩; inferInstance)
    (letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩; inferInstance)
    (letI : RiemannianBundle E := ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩; inferInstance)
    (letI : RiemannianBundle E := ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩; inferInstance)
    _ _ _ _ L L id Function.surjective_id (f b) 1 (fun v ↦ (hd v).ge) fun _ ↦ rfl
  rw [Real.sqrt_one, one_mul] at h₁ h₂
  rw [eq_inv_mul_iff_mul_eq₀ (Real.sqrt_pos.2 (hf_pos b)).ne']
  exact le_antisymm h₂ h₁

end Bundle.ContMDiffRiemannianMetric

end
