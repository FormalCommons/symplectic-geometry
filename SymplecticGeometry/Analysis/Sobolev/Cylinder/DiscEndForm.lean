/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.DiscEnd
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
This holds with `K = 1` for a form of type `(0, 1)` with values in a complex normed space, that
is, with `η z` conjugate-linear, and with `K = ‖J‖` for a form that is conjugate-linear for a
bounded complex structure `J` on `F`. Without such a condition the converse fails: a form that
vanishes on the radial direction `-z` has `η' (∂s) = 0`.

## Main results

* `Complex.fderiv_neckExp_apply`, `Complex.fderiv_neckExp_apply_one_zero`: the derivative of the
  neck coordinates at `q` on `v` is `-z (v₁ + 2π i v₂)`, at `z = neckExp ρ₀ q`, and `-z` on `∂s`.
* `SymplecticGeometry.endFormENorm_comp_fderiv_neckExp_le`: the weighted end norm of the
  pull-back is at most `ρ₀ (2π ρ₀²)^{-1/r}` times the `Lʳ` norm of `η` on the disc.
* `SymplecticGeometry.eLpNorm_le_endFormENorm_comp_fderiv_neckExp`: if
  `‖η z (w i)‖ ≤ K ‖η z w‖` for almost every `z` of the disc and all `w`, the `Lʳ` norm of `η` on
  the disc is at most `(1 + K) (2π ρ₀²)^{1/r} / ρ₀` times the weighted end norm of the pull-back.
* `SymplecticGeometry.eLpNorm_le_endFormENorm_comp_fderiv_neckExp_of_antilinear`: its case
  `K = 1` for a conjugate-linear form with values in a complex normed space.

Pointwise, `‖η z‖ ‖z‖ ≤ ‖η z (-z)‖ + ‖η z (-z i)‖` by
`ContinuousLinearMap.opNorm_mul_norm_le_norm_apply_add_norm_apply_mul_I`, and the change of
variables `SymplecticGeometry.eLpNorm_closedBall_eq_cylinderEndMeasure` turns the factor `‖z‖`
into the weight, as for the derivatives of maps in
`SymplecticGeometry.eLpNorm_le_smul_fderiv_comp_neckExp_of_hasFDerivAt`, whose proof the lower
bound follows.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix C, §C.6,
  for the exponential weights on the necks of the glued domain.
-/

public section

noncomputable section

open MeasureTheory Metric Set Real
open scoped ENNReal

namespace Complex

/-- The derivative of the neck coordinates `(s, t) ↦ ρ₀ e^{-s - 2π i t}` at `q`, applied to
`v = (v₁, v₂)`, is `-z (v₁ + 2π i v₂)` at `z = neckExp ρ₀ q`. -/
theorem fderiv_neckExp_apply (ρ₀ : ℝ) (q v : ℝ × ℝ) :
    fderiv ℝ (neckExp ρ₀) q v = -neckExp ρ₀ q * (v.1 + 2 * π * v.2 * I) := by
  rw [(hasFDerivAt_neckExp ρ₀ q).fderiv]
  simp
  ring

/-- The neck coordinates send `∂s = (1, 0)` at `q` to `-z`, at `z = neckExp ρ₀ q`. -/
theorem fderiv_neckExp_apply_one_zero (ρ₀ : ℝ) (q : ℝ × ℝ) :
    fderiv ℝ (neckExp ρ₀) q (1, 0) = -neckExp ρ₀ q := by
  simp [fderiv_neckExp_apply]

end Complex

namespace SymplecticGeometry

variable {F : Type*} [NormedAddCommGroup F] {ρ₀ : ℝ} {p : ℝ≥0∞}

section Real

variable [NormedSpace ℝ F]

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
  have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  have hη' := hη.comp_quasiMeasurePreserving (quasiMeasurePreserving_neckExp hρ₀)
  -- Move the norm on the disc to the end, and there bound `‖η z‖ ‖z‖` pointwise by
  -- `(1 + K) ‖η z (-z)‖`, with `‖z‖ = ρ₀ e^{-s}`.
  rw [eLpNorm_closedBall_eq_cylinderEndMeasure hρ₀ hp0 hp hη hη', endFormENorm_def,
    weightedFormENorm_def]
  simp only [ContinuousLinearMap.comp_apply, Complex.fderiv_neckExp_apply_one_zero]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (aestronglyMeasurable_exp_smul_comp_neckExp hη' _ _) ?_ p
  filter_upwards [(quasiMeasurePreserving_neckExp hρ₀).ae hK] with q hq
  set z := Complex.neckExp ρ₀ q
  set L := η z
  have hop : ‖L‖ * (ρ₀ * Real.exp (-q.1)) ≤ (1 + K) * ‖L (-z)‖ := by
    have h := L.opNorm_mul_norm_le_norm_apply_add_norm_apply_mul_I (-z)
    rw [norm_neg, Complex.norm_neckExp, abs_of_pos hρ₀, RCLike.I_to_complex] at h
    linarith [hq (-z)]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (by positivity)]
  calc (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ * Real.exp (-2 * q.1 / p.toReal) * ‖L‖
      = (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀ * (Real.exp (-2 * q.1 / p.toReal) * Real.exp q.1) *
          (‖L‖ * (ρ₀ * Real.exp (-q.1))) := by
        rw [Real.exp_neg]
        field_simp
    _ ≤ (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀ * (Real.exp (-2 * q.1 / p.toReal) * Real.exp q.1) *
          ((1 + K) * ‖L (-z)‖) := by
        gcongr
    _ = (1 + K) * (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀ *
          (Real.exp ((1 - 2 / p.toReal) * q.1) * ‖L (-z)‖) := by
        rw [Real.exp_one_sub_two_div_mul hpr]
        ring

end Real

section Complex

variable [NormedSpace ℂ F]

/-- **A `(0, 1)`-form on the disc is bounded by the weighted end norm of its pull-back.** Let
`0 < r < ∞`, `δ = 1 - 2 / r`, `ρ₀ > 0`, and `η` a one-form with values in a complex normed space,
almost everywhere strongly measurable on the closed disc of radius `ρ₀` about `0`, and
conjugate-linear at almost every point of the disc: `η z (i w) = -i η z w`. Then the `Lʳ` norm of
`η` on the disc is at most `2 (2π ρ₀²)^{1/r} / ρ₀` times the weighted end norm of its pull-back
`q ↦ η z ∘ D neckExp ρ₀ q`, at `z = neckExp ρ₀ q`. -/
theorem eLpNorm_le_endFormENorm_comp_fderiv_neckExp_of_antilinear (hρ₀ : 0 < ρ₀) (hp0 : p ≠ 0)
    (hp : p ≠ ∞) {η : ℂ → ℂ →L[ℝ] F}
    (hη : AEStronglyMeasurable η (volume.restrict (closedBall 0 ρ₀)))
    (hanti : ∀ᵐ z ∂volume.restrict (closedBall 0 ρ₀),
      ∀ w : ℂ, η z (Complex.I * w) = -(Complex.I • η z w)) :
    eLpNorm η p (volume.restrict (closedBall 0 ρ₀)) ≤
      ENNReal.ofReal (2 * (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀) *
        endFormENorm p (1 - 2 / p.toReal)
          (fun q ↦ η (Complex.neckExp ρ₀ q) ∘L fderiv ℝ (Complex.neckExp ρ₀) q) := by
  have h := eLpNorm_le_endFormENorm_comp_fderiv_neckExp hρ₀ hp0 hp hη (K := 1) (by
    filter_upwards [hanti] with z hz w
    rw [mul_comm, hz, norm_neg, norm_smul, Complex.norm_I, one_mul])
  rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h

end Complex

end SymplecticGeometry

end
