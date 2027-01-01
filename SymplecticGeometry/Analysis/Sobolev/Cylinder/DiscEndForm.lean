/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.DiscEnd
public import TauCeti.LinearAlgebra.Complex.LinearPart
import SymplecticGeometry.Analysis.RCLike.OperatorNorm

/-!
# One-forms on a disc and the weighted form norm on an end

Let `η : ℂ → (ℂ →L[ℝ] F)` be a one-form on the closed disc of radius `ρ₀ > 0` about `0`, and
`η' q = η z ∘ D neckExp ρ₀ q`, at `z = neckExp ρ₀ q`, its pull-back along the neck coordinates
to the end `[0, ∞) × [0, 1]`. The weighted end norm `SymplecticGeometry.endFormENorm r δ η'`
measures only `η' (∂s) = η z (-z)`, with the weight `e^{δ s}`. For `0 < r < ∞` and
`δ = 1 - 2 / r`, this file proves that it is bounded by a constant times the `Lʳ` norm of `η` on
the disc, and, conversely, that the `Lʳ` norm of `η` on the disc is bounded by a constant times
it when `η z` is controlled by its value on `-z`: when `‖η z (w i)‖ ≤ K ‖η z w‖` for all `w`.
This holds with `K = ‖T‖` when `η z` is complex antilinear from multiplication by `i` on `ℂ` to
a bounded real-linear map `T` of `F`, such as a complex structure on `F`. Without such a
condition the converse fails: a form that vanishes on the radial direction `-z` has
`η' (∂s) = 0`.

## Main results

* `SymplecticGeometry.endFormENorm_comp_fderiv_neckExp_le`: the weighted end norm of the
  pull-back is at most `ρ₀ (2π ρ₀²)^{-1/r}` times the `Lʳ` norm of `η` on the disc.
* `SymplecticGeometry.eLpNorm_le_endFormENorm_comp_fderiv_neckExp`: if
  `‖η z (w i)‖ ≤ K ‖η z w‖` for almost every `z` of the disc and all `w`, the `Lʳ` norm of `η` on
  the disc is at most `(1 + K) (2π ρ₀²)^{1/r} / ρ₀` times the weighted end norm of the pull-back.
* `SymplecticGeometry.eLpNorm_le_endFormENorm_comp_fderiv_neckExp_of_isComplexAntilinear`: its
  case `K = ‖T‖` for a form that is complex antilinear from multiplication by `i` to `T`.

Pointwise, `‖η z‖ ‖z‖ ≤ ‖η z (-z)‖ + ‖η z (-z i)‖` by
`ContinuousLinearMap.opNorm_mul_norm_le_norm_apply_add_norm_apply_mul_I`, and
`SymplecticGeometry.eLpNorm_closedBall_le_of_norm_mul_norm_neckExp_le` turns such a pointwise
bound into the bound on the `Lʳ` norms, as for the derivatives of maps in
`SymplecticGeometry.eLpNorm_le_smul_fderiv_comp_neckExp_of_hasFDerivAt`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix C, §C.6,
  for the exponential weights on the necks of the glued domain.
-/

public section

noncomputable section

open MeasureTheory Metric Set Real ContinuousLinearMap
open scoped ENNReal

namespace SymplecticGeometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ₀ : ℝ} {p : ℝ≥0∞}

/-- **The weighted end norm of a pulled-back one-form is bounded on the disc.** Let `0 < r < ∞`,
`δ = 1 - 2 / r`, `ρ₀ > 0`, and `η` a one-form, almost everywhere strongly measurable on the closed
disc of radius `ρ₀` about `0`. Then the weighted end norm of its pull-back
`q ↦ η z ∘ D neckExp ρ₀ q`, at `z = neckExp ρ₀ q`, is at most `ρ₀ (2π ρ₀²)^{-1/r}` times the `Lʳ`
norm of `η` on the disc. -/
theorem endFormENorm_comp_fderiv_neckExp_le (hρ₀ : 0 < ρ₀) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {η : ℂ → ℂ →L[ℝ] F} (hη : AEStronglyMeasurable η (volume.restrict (closedBall 0 ρ₀))) :
    endFormENorm p (1 - 2 / p.toReal)
        (fun q ↦ η (Complex.neckExp ρ₀ q) ∘L fderiv ℝ (Complex.neckExp ρ₀) q) ≤
      ENNReal.ofReal (ρ₀ / (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹) *
        eLpNorm η p (volume.restrict (closedBall 0 ρ₀)) := by
  have h := eLpNorm_smul_apply_comp_neckExp_le hρ₀ hp0 hp hη 1
  rw [norm_one, mul_one] at h
  simp_rw [mul_one] at h
  simpa only [endFormENorm_def, weightedFormENorm_def, ContinuousLinearMap.comp_apply,
    Complex.fderiv_neckExp_apply_one_zero] using h

/-- **A one-form on the disc is bounded by the weighted end norm of its pull-back**, when its
value on each `w` controls its value on `w i`. Let `0 < r < ∞`, `δ = 1 - 2 / r`, `ρ₀ > 0`, `K` a
real number, and `η` a one-form, almost everywhere strongly measurable on the closed disc of radius
`ρ₀` about `0`, with `‖η z (w i)‖ ≤ K ‖η z w‖` for almost every `z` of the disc and every `w`.
Then the `Lʳ` norm of `η` on the disc is at most `(1 + K) (2π ρ₀²)^{1/r} / ρ₀` times the weighted
end norm of its pull-back `q ↦ η z ∘ D neckExp ρ₀ q`, at `z = neckExp ρ₀ q`. -/
theorem eLpNorm_le_endFormENorm_comp_fderiv_neckExp (hρ₀ : 0 < ρ₀) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {η : ℂ → ℂ →L[ℝ] F} (hη : AEStronglyMeasurable η (volume.restrict (closedBall 0 ρ₀)))
    {K : ℝ} (hK : ∀ᵐ z ∂volume.restrict (closedBall 0 ρ₀),
      ∀ w : ℂ, ‖η z (w * Complex.I)‖ ≤ K * ‖η z w‖) :
    eLpNorm η p (volume.restrict (closedBall 0 ρ₀)) ≤
      ENNReal.ofReal ((1 + K) * (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀) *
        endFormENorm p (1 - 2 / p.toReal)
          (fun q ↦ η (Complex.neckExp ρ₀ q) ∘L fderiv ℝ (Complex.neckExp ρ₀) q) := by
  -- Pointwise, `‖η z‖ ‖z‖ ≤ (1 + K) ‖η z (-z)‖`.
  have hg : ∀ᵐ q ∂cylinderEndMeasure,
      ‖η (Complex.neckExp ρ₀ q)‖ * ‖Complex.neckExp ρ₀ q‖ ≤
        (1 + K) * ‖η (Complex.neckExp ρ₀ q) (-Complex.neckExp ρ₀ q)‖ := by
    filter_upwards [(quasiMeasurePreserving_neckExp hρ₀).ae hK] with q hq
    have h := (η (Complex.neckExp ρ₀ q)).opNorm_mul_norm_le_norm_apply_add_norm_apply_mul_I
      (-Complex.neckExp ρ₀ q)
    rw [norm_neg, RCLike.I_to_complex] at h
    linarith [hq (-Complex.neckExp ρ₀ q)]
  have hm := aestronglyMeasurable_smul_apply_comp_neckExp hρ₀ hη
    (by fun_prop : Continuous fun s ↦ Real.exp ((1 - 2 / p.toReal) * s)) 1
  simp only [mul_one] at hm
  have hfun : (fun q : ℝ × ℝ ↦ Real.exp ((1 - 2 / p.toReal) * q.1) *
        ((1 + K) * ‖η (Complex.neckExp ρ₀ q) (-Complex.neckExp ρ₀ q)‖)) =
      fun q ↦ (1 + K) * ‖Real.exp ((1 - 2 / p.toReal) * q.1) •
        η (Complex.neckExp ρ₀ q) (-Complex.neckExp ρ₀ q)‖ := by
    ext q
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    ring
  refine (eLpNorm_closedBall_le_of_norm_mul_norm_neckExp_le hρ₀ hp0 hp hη hg).trans ?_
  rw [hfun, endFormENorm_def, weightedFormENorm_def, mul_div_assoc,
    ENNReal.ofReal_mul' (by positivity), mul_comm (ENNReal.ofReal (1 + K)),
    mul_assoc (ENNReal.ofReal _)]
  simp only [ContinuousLinearMap.comp_apply, Complex.fderiv_neckExp_apply_one_zero]
  gcongr
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm.norm.const_mul (1 + K)) ?_ p
  filter_upwards [hg] with q hq
  have h0 : 0 ≤ (1 + K) * ‖Real.exp ((1 - 2 / p.toReal) * q.1) •
      η (Complex.neckExp ρ₀ q) (-Complex.neckExp ρ₀ q)‖ := by
    rw [← congrFun hfun q]
    exact mul_nonneg (Real.exp_pos _).le (hq.trans' (by positivity))
  rw [Real.norm_of_nonneg h0]

/-- **A one-form on the disc that is complex antilinear to `T` is bounded by the weighted end
norm of its pull-back.** Let `0 < r < ∞`, `δ = 1 - 2 / r`, `ρ₀ > 0`, `T` a bounded real-linear map
of `F`, and `η` a one-form, almost everywhere strongly measurable on the closed disc of radius `ρ₀`
about `0`, such that at almost every point `z` of the disc `η z` is complex antilinear from
multiplication by `i` on `ℂ` to `T`: `η z (i w) = -T (η z w)`. Then the `Lʳ` norm of `η` on the
disc is at most `(1 + ‖T‖) (2π ρ₀²)^{1/r} / ρ₀` times the weighted end norm of its pull-back
`q ↦ η z ∘ D neckExp ρ₀ q`, at `z = neckExp ρ₀ q`. No condition on `T`, such as `T² = -1`, is
needed. -/
theorem eLpNorm_le_endFormENorm_comp_fderiv_neckExp_of_isComplexAntilinear (hρ₀ : 0 < ρ₀)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {η : ℂ → ℂ →L[ℝ] F}
    (hη : AEStronglyMeasurable η (volume.restrict (closedBall 0 ρ₀))) {T : F →L[ℝ] F}
    (hanti : ∀ᵐ z ∂volume.restrict (closedBall 0 ρ₀),
      TauCeti.IsComplexAntilinear (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ).toLinearMap T.toLinearMap
        (η z).toLinearMap) :
    eLpNorm η p (volume.restrict (closedBall 0 ρ₀)) ≤
      ENNReal.ofReal ((1 + ‖T‖) * (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀) *
        endFormENorm p (1 - 2 / p.toReal)
          (fun q ↦ η (Complex.neckExp ρ₀ q) ∘L fderiv ℝ (Complex.neckExp ρ₀) q) :=
  eLpNorm_le_endFormENorm_comp_fderiv_neckExp hρ₀ hp0 hp hη (by
    filter_upwards [hanti] with z hz w
    have h := hz.apply w
    simp only [ContinuousLinearMap.coe_coe, lsmul_apply, smul_eq_mul] at h
    rw [mul_comm, h, norm_neg]
    exact T.le_opNorm _)

end SymplecticGeometry

end
