/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
public import SymplecticGeometry.Analysis.Sobolev.Cylinder.AnchoredNorm
import SymplecticGeometry.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Anchored
import SymplecticGeometry.Analysis.RCLike.OperatorNorm
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# The neck coordinates on a disc and the weighted norms on an end

The neck coordinates `Complex.neckExp ρ₀ : (s, t) ↦ ρ₀ e^{-s - 2π i t}` send the half-strip
`[0, ∞) × [0, 1)` bijectively onto the punctured closed disc of radius `ρ₀ > 0` about `0`, with
Jacobian `2π ρ₀² e^{-2s}`. This file proves the change of variables along them, and deduces that,
for `0 < r < ∞` and the weight rate `δ = 1 - 2 / r`, the weighted `Lʳ` norms on the end
`[0, ∞) × [0, 1]` of the derivatives of `ξ = u ∘ neckExp ρ₀` and the `Lʳ` norm of the derivative
of `u` on the disc bound each other, with constants depending only on `r` and `ρ₀`. For
`2 < r < ∞` the anchored end norm of `ξ` and the `W^{1,r}` norm of `u` on the disc then bound
each other in the same way.

## Main results

* `Complex.lintegral_image_neckExp`: the change of variables along `neckExp ρ₀` on a set where it
  is injective, with the Jacobian `2π ρ₀² e^{-2s}`.
* `SymplecticGeometry.lintegral_closedBall_eq_cylinderEndMeasure`: the integral over the closed
  disc of radius `ρ₀` is the integral over the end, against `cylinderEndMeasure`, with that
  Jacobian.
* `SymplecticGeometry.eLpNorm_closedBall_eq_cylinderEndMeasure`: its form for `Lʳ` norms.
* `Complex.norm_fderiv_mul_norm_neckExp_le`: pointwise, `‖fderiv ℝ u z‖ ‖z‖` at
  `z = neckExp ρ₀ q` is at most `‖∂s ξ‖ + ‖∂t ξ‖` at `q`, for `ξ = u ∘ neckExp ρ₀`, by
  `ContinuousLinearMap.opNorm_mul_norm_le_norm_apply_add_norm_apply_mul_I`.
* `Real.exp_one_sub_two_div_mul`: the weight `e^{(1 - 2 / r) s}` is `e^{-2s/r} e^s`.
* `SymplecticGeometry.continuousOn_comp_neckExp`,
  `SymplecticGeometry.aestronglyMeasurable_comp_neckExp`,
  `SymplecticGeometry.aestronglyMeasurable_exp_smul_comp_neckExp`,
  `SymplecticGeometry.aestronglyMeasurable_smul_fderiv_comp_neckExp`: the regularity on the end
  of maps continuous on the closed disc, and of the weighted derivatives of `ξ` for `u` that is
  `C¹` on a neighbourhood of the closed disc, that the bounds below use.
* `SymplecticGeometry.eLpNorm_smul_fderiv_comp_neckExp_le`: the weighted `Lʳ` norm of the
  derivative of `ξ` in any direction, in particular of `∂s ξ` and of `∂t ξ`, on the end is
  bounded by the `Lʳ` norm of `fderiv ℝ u` on the disc.
* `SymplecticGeometry.eLpNorm_fderiv_le_smul_fderiv_comp_neckExp`: conversely, for `1 ≤ r`, the
  `Lʳ` norm of `fderiv ℝ u` on the disc is bounded by the sum of the weighted norms of `∂s ξ`
  and `∂t ξ`.
* `SymplecticGeometry.eLpNorm_sub_le_exp_mul_smul_comp_neckExp_sub`: for `u` continuous on the
  closed disc, the `Lʳ` norm of `u - u 0` on the disc is at most `(2π ρ₀²)^{1/r}` times the
  norm on the end of `e^{(1 - 2 / r) s} (ξ - u 0)`.
* `SymplecticGeometry.eLpNorm_exp_mul_smul_comp_neckExp_sub_le`: for `δ > 0` and values in a
  finite-dimensional space, the `Lʳ` norm on the end of `e^{δ s} (ξ - u 0)` is at most `δ⁻¹`
  times that of `e^{δ s} ∂s ξ`.
* `SymplecticGeometry.anchoredEndENorm_comp_neckExp_le`,
  `SymplecticGeometry.anchoredEndENorm_comp_neckExp_le_mul`: for `2 < r < ∞` and values in a
  finite-dimensional space, the anchored end norm of `ξ` with anchor value `u 0` is bounded by
  `‖u 0‖` plus a constant times the `Lʳ` norm of `fderiv ℝ u` on the disc, hence by a constant
  times `‖u 0‖` plus the `W^{1,r}` norm of `u` on the disc, read as the sum of the `Lʳ` norms of
  `u` and of `fderiv ℝ u`.
* `SymplecticGeometry.eLpNorm_add_eLpNorm_fderiv_le_anchoredEndENorm`: conversely, for
  `1 ≤ r < ∞`, that `W^{1,r}` norm is bounded by a constant times the anchored end norm.

Pointwise, `∂s ξ` and `∂t ξ` are the derivative of `u` at `z = neckExp ρ₀ (s, t)` applied to `-z`
and to `-2π i z`, and `|z|^r e^{r δ s} = ρ₀^r e^{-2s}` is a constant times the Jacobian exactly
when `δ = 1 - 2 / r`: the two norms are equivalent, not equal.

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

/-- **Change of variables along the neck coordinates.** On a measurable set `s` where
`neckExp ρ₀` is injective, the integral of `g` over the image of `s` is the integral over `s` of
`g ∘ neckExp ρ₀` against the Jacobian `2π ρ₀² e^{-2s}`. -/
theorem lintegral_image_neckExp (ρ₀ : ℝ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hinj : InjOn (neckExp ρ₀) s) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in neckExp ρ₀ '' s, g z =
      ∫⁻ q in s, ENNReal.ofReal (2 * π * ρ₀ ^ 2 * Real.exp (-2 * q.1)) * g (neckExp ρ₀ q) := by
  set e := measurableEquivRealProd
  have he : ∀ w, e w = equivRealProdCLM w := fun w ↦ by
    rw [measurableEquivRealProd_apply, equivRealProdCLM_apply]
  set F : ℂ → ℂ := fun w ↦ neckExp ρ₀ (equivRealProdCLM w)
  have himg : neckExp ρ₀ '' s = F '' (e ⁻¹' s) := by
    rw [← e.image_preimage s, ← image_comp, e.image_preimage s]
    exact congrArg (· '' _) (funext fun w ↦ by rw [Function.comp_apply, he])
  set D : ℂ → ℂ →L[ℝ] ℂ := fun w ↦
    ((-neckExp ρ₀ (equivRealProdCLM w)) • (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (2 * π * I) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))).comp
      (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)
  have hD : ∀ w, HasFDerivAt F (D w) w := fun w ↦
    (hasFDerivAt_neckExp ρ₀ _).comp w (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt
  have hdet₀ (z : ℂ) : |((((-z) • (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (2 * π * I) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))).comp
      (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) : ℂ →L[ℝ] ℂ).det| = 2 * π * ‖z‖ ^ 2 := by
    rw [ContinuousLinearMap.det, LinearMap.det_complex, ← normSq_eq_norm_sq, normSq_apply,
      ← abs_of_nonneg (by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im, pi_pos] :
        0 ≤ 2 * π * (z.re * z.re + z.im * z.im))]
    congr 1
    simp
    ring
  have hdet (w : ℂ) : |(D w).det| = 2 * π * ρ₀ ^ 2 * Real.exp (-2 * (e w).1) := by
    rw [hdet₀, norm_neckExp, mul_pow, sq_abs, he, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have hinjF : InjOn F (e ⁻¹' s) := by
    intro w hw w' hw' h
    exact e.injective (by rw [he, he]; exact hinj hw hw' h)
  rw [himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hs.preimage e.measurable)
    (fun w _ ↦ (hD w).hasFDerivWithinAt) hinjF,
    ← volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb e.measurableEmbedding]
  refine setLIntegral_congr_fun (hs.preimage e.measurable) fun w _ ↦ ?_
  rw [hdet, he]

end Complex

namespace Real

/-- The weight `e^{(1 - 2 / r) s}` of the end is `e^{-2s/r}` times `e^s`. -/
theorem exp_one_sub_two_div_mul {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    exp ((1 - 2 / r) * s) = exp (-2 * s / r) * exp s := by
  rw [← exp_add]
  congr 1
  field_simp
  ring

end Real

namespace Complex

/-- The norm of the derivative of `u` at `z = neckExp ρ₀ q`, times `‖z‖`, is at most the sum of
the norms of the derivatives of `u ∘ neckExp ρ₀` at `q` in the directions `∂s = (1, 0)` and
`∂t = (0, 1)`. -/
theorem norm_fderiv_mul_norm_neckExp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℂ → F} {ρ₀ : ℝ} {q : ℝ × ℝ} (hu : DifferentiableAt ℝ u (neckExp ρ₀ q)) :
    ‖fderiv ℝ u (neckExp ρ₀ q)‖ * ‖neckExp ρ₀ q‖ ≤
      ‖fderiv ℝ (u ∘ neckExp ρ₀) q (1, 0)‖ + ‖fderiv ℝ (u ∘ neckExp ρ₀) q (0, 1)‖ := by
  rw [fderiv_comp_neckExp_apply hu, fderiv_comp_neckExp_apply hu]
  set L := fderiv ℝ u (neckExp ρ₀ q)
  set z := neckExp ρ₀ q
  -- `∂s` goes to `-z` and `∂t` to `2π (-z i)`, so this is the bound by the values on `-z` and
  -- `-z i`, with `1 ≤ 2π`.
  have e₁ : -z * (((1, 0) : ℝ × ℝ).1 + 2 * π * ((1, 0) : ℝ × ℝ).2 * I) = -z := by simp
  have e₂ : -z * (((0, 1) : ℝ × ℝ).1 + 2 * π * ((0, 1) : ℝ × ℝ).2 * I) =
      (2 * π : ℝ) • (-z * I) := by
    rw [real_smul]
    push_cast
    ring
  rw [e₁, e₂, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h := L.opNorm_mul_norm_le_norm_apply_add_norm_apply_mul_I (-z)
  rw [norm_neg, RCLike.I_to_complex] at h
  have h2π : ‖L (-z * I)‖ ≤ 2 * π * ‖L (-z * I)‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith [two_le_pi])
  linarith

end Complex

namespace SymplecticGeometry

/-- **The disc and the end.** For `ρ₀ > 0`, the integral of `g` over the closed disc of radius
`ρ₀` about `0` is the integral of `g ∘ neckExp ρ₀` over the end `[0, ∞) × [0, 1]`, against the
Jacobian `2π ρ₀² e^{-2s}`. -/
theorem lintegral_closedBall_eq_cylinderEndMeasure {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in closedBall 0 ρ₀, g z =
      ∫⁻ q, ENNReal.ofReal (2 * π * ρ₀ ^ 2 * Real.exp (-2 * q.1)) * g (Complex.neckExp ρ₀ q)
        ∂cylinderEndMeasure := by
  have h₁ : (closedBall 0 ρ₀ \ {0} : Set ℂ) =ᵐ[volume] closedBall 0 ρ₀ :=
    sdiff_null_ae_eq_self (measure_singleton 0)
  have h₂ : (Ici (0 : ℝ) ×ˢ Ico (0 : ℝ) 1) =ᵐ[volume] Ici 0 ×ˢ Icc 0 1 := by
    have h := Measure.set_prod_ae_eq (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (Filter.EventuallyEqSet.rfl (s := Ici (0 : ℝ))) (Ico_ae_eq_Icc (a := (0 : ℝ)) (b := 1))
    rwa [← Measure.volume_eq_prod] at h
  rw [← setLIntegral_congr h₁, ← Complex.neckExp_image_Ici_prod_Ico hρ₀,
    Complex.lintegral_image_neckExp ρ₀ (measurableSet_Ici.prod measurableSet_Ico)
      ((Complex.injOn_neckExp hρ₀.ne').mono (prod_mono (subset_univ _) subset_rfl)),
    cylinderEndMeasure_def, setLIntegral_congr h₂]

variable {F : Type*} [NormedAddCommGroup F] {ρ₀ : ℝ} {p : ℝ≥0∞}

/-- A map that is continuous on the closed disc of radius `ρ₀ ≥ 0`, composed with the neck
coordinates, is continuous on the end `[0, ∞) × [0, 1]`. -/
theorem continuousOn_comp_neckExp (hρ₀ : 0 ≤ ρ₀) {G : ℂ → F}
    (hG : ContinuousOn G (closedBall 0 ρ₀)) :
    ContinuousOn (G ∘ Complex.neckExp ρ₀) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
  hG.comp (Complex.continuous_neckExp ρ₀).continuousOn fun _ hq ↦
    Complex.neckExp_mem_closedBall hρ₀ hq.1

/-- A map that is continuous on the closed disc of radius `ρ₀ ≥ 0`, composed with the neck
coordinates, is almost everywhere strongly measurable on the end. -/
theorem aestronglyMeasurable_comp_neckExp (hρ₀ : 0 ≤ ρ₀) {G : ℂ → F}
    (hG : ContinuousOn G (closedBall 0 ρ₀)) :
    AEStronglyMeasurable (G ∘ Complex.neckExp ρ₀) cylinderEndMeasure := by
  rw [cylinderEndMeasure_def]
  exact (continuousOn_comp_neckExp hρ₀ hG).aestronglyMeasurable
    (measurableSet_Ici.prod measurableSet_Icc)

variable [NormedSpace ℝ F]

/-- If `G ∘ neckExp ρ₀` is almost everywhere strongly measurable on the end, then so is its
product with the weight `A e^{-2s/r}`. -/
theorem aestronglyMeasurable_exp_smul_comp_neckExp {G : ℂ → F}
    (hG : AEStronglyMeasurable (G ∘ Complex.neckExp ρ₀) cylinderEndMeasure) (A r : ℝ) :
    AEStronglyMeasurable (fun q ↦ (A * Real.exp (-2 * q.1 / r)) • G (Complex.neckExp ρ₀ q))
      cylinderEndMeasure :=
  (by fun_prop : Continuous fun q : ℝ × ℝ ↦ A * Real.exp (-2 * q.1 / r)).aestronglyMeasurable.smul
    hG

/-- **The `Lʳ` norm on the disc, on the end.** For `ρ₀ > 0` and `0 < r < ∞`, the `Lʳ` norm of `G`
on the closed disc of radius `ρ₀` about `0` is the `Lʳ` norm of `G ∘ neckExp ρ₀` on the end,
weighted by `(2π ρ₀²)^{1/r} e^{-2s/r}`. -/
theorem eLpNorm_closedBall_eq_cylinderEndMeasure (hρ₀ : 0 < ρ₀) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {G : ℂ → F} (hG : AEStronglyMeasurable G (volume.restrict (closedBall 0 ρ₀)))
    (hG' : AEStronglyMeasurable (G ∘ Complex.neckExp ρ₀) cylinderEndMeasure) :
    eLpNorm G p (volume.restrict (closedBall 0 ρ₀)) =
      eLpNorm (fun q ↦ ((2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ * Real.exp (-2 * q.1 / p.toReal)) •
        G (Complex.neckExp ρ₀ q)) p cylinderEndMeasure := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hG,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      (aestronglyMeasurable_exp_smul_comp_neckExp hG' _ _),
    lintegral_closedBall_eq_cylinderEndMeasure hρ₀]
  congr 1
  refine lintegral_congr fun q ↦ ?_
  have hA : 0 ≤ 2 * π * ρ₀ ^ 2 := by positivity
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hpr.le, Real.eNorm_eq_ofReal (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hpr.le, Real.mul_rpow (by positivity)
    (by positivity), Real.rpow_inv_rpow hA hpr.ne', ← Real.exp_mul]
  congr 3
  field_simp

/-- **The `Lʳ` norm of `u - u 0` on the disc is bounded on the end.** For `ρ₀ > 0`, `0 < r < ∞`
and `u` continuous on the closed disc of radius `ρ₀` about `0`, the `Lʳ` norm of `u - u 0` on the
disc is at most `(2π ρ₀²)^{1/r}` times the `Lʳ` norm on the end of
`e^{(1 - 2 / r) s} (u ∘ neckExp ρ₀ - u 0)`. -/
theorem eLpNorm_sub_le_exp_mul_smul_comp_neckExp_sub (hρ₀ : 0 < ρ₀) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {u : ℂ → F} (hu : ContinuousOn u (closedBall 0 ρ₀)) :
    eLpNorm (fun z ↦ u z - u 0) p (volume.restrict (closedBall 0 ρ₀)) ≤
      ENNReal.ofReal ((2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹) *
        eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
          ((u ∘ Complex.neckExp ρ₀) q - u 0)) p cylinderEndMeasure := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hG : ContinuousOn (fun z ↦ u z - u 0) (closedBall 0 ρ₀) := hu.sub continuousOn_const
  rw [eLpNorm_closedBall_eq_cylinderEndMeasure hρ₀ hp0 hp
    (hG.aestronglyMeasurable measurableSet_closedBall)
    (aestronglyMeasurable_comp_neckExp hρ₀.le hG)]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aestronglyMeasurable_exp_smul_comp_neckExp
    (aestronglyMeasurable_comp_neckExp hρ₀.le hG) _ _) ?_ p
  rw [cylinderEndMeasure_def]
  refine (ae_restrict_iff' (measurableSet_Ici.prod measurableSet_Icc)).2
    (Filter.Eventually.of_forall fun q hq ↦ ?_)
  have hq1 : 0 ≤ q.1 := hq.1
  simp only [Function.comp_apply]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  gcongr
  -- `e^{-2s/r} ≤ e^{(1 - 2 / r) s}` for `s ≥ 0`.
  rw [show (1 - 2 / p.toReal) * q.1 = -2 * q.1 / p.toReal + q.1 by field_simp; ring]
  linarith

section Bounds

variable {u : ℂ → F} {U : Set ℂ}

/-- For `u` that is `C¹` on a neighbourhood of the closed disc of radius `ρ₀`, the derivatives
of `u ∘ neckExp ρ₀` times a continuous weight of `s` are almost everywhere strongly measurable
on the end. -/
theorem aestronglyMeasurable_smul_fderiv_comp_neckExp (hρ₀ : 0 < ρ₀) (hU : IsOpen U)
    (hsub : closedBall 0 ρ₀ ⊆ U) (hu : ContDiffOn ℝ 1 u U) {c : ℝ → ℝ} (hc : Continuous c)
    (v : ℝ × ℝ) :
    AEStronglyMeasurable (fun q ↦ c q.1 • fderiv ℝ (u ∘ Complex.neckExp ρ₀) q v)
      cylinderEndMeasure := by
  rw [cylinderEndMeasure_def]
  refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ici.prod measurableSet_Icc)
  refine ContinuousOn.congr (f := fun q ↦ c q.1 • fderiv ℝ u (Complex.neckExp ρ₀ q)
      (-Complex.neckExp ρ₀ q * (v.1 + 2 * π * v.2 * Complex.I))) ?_ fun q hq ↦ ?_
  · exact (hc.comp continuous_fst).continuousOn.smul
      ((continuousOn_comp_neckExp hρ₀.le ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono
        hsub)).clm_apply (by fun_prop : Continuous fun q : ℝ × ℝ ↦
          -Complex.neckExp ρ₀ q * (v.1 + 2 * π * v.2 * Complex.I)).continuousOn)
  · have hq' := hsub (Complex.neckExp_mem_closedBall hρ₀.le hq.1)
    simp only
    rw [Complex.fderiv_comp_neckExp_apply
      ((hu.contDiffAt (hU.mem_nhds hq')).differentiableAt one_ne_zero)]

/-- **The weighted derivatives on the end are bounded by the derivative on the disc.** Let
`0 < r < ∞`, `δ = 1 - 2 / r`, `ρ₀ > 0`, and `u` be `C¹` on a neighbourhood of the closed disc of
radius `ρ₀` about `0`. Then the `Lʳ` norm on the end of `e^{δ s}` times the derivative of
`ξ = u ∘ neckExp ρ₀` in the direction `v = (v₁, v₂)` is at most
`ρ₀ |v₁ + 2π i v₂| (2π ρ₀²)^{-1/r}` times the `Lʳ` norm of `fderiv ℝ u` on the disc. For
`v = (1, 0)` and `v = (0, 1)` these are the weighted norms of `∂s ξ` and `∂t ξ`. -/
theorem eLpNorm_smul_fderiv_comp_neckExp_le (hρ₀ : 0 < ρ₀) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hU : IsOpen U) (hsub : closedBall 0 ρ₀ ⊆ U) (hu : ContDiffOn ℝ 1 u U) (v : ℝ × ℝ) :
    eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) • fderiv ℝ (u ∘ Complex.neckExp ρ₀) q v)
        p cylinderEndMeasure ≤
      ENNReal.ofReal (ρ₀ * ‖(v.1 + 2 * π * v.2 * Complex.I : ℂ)‖ /
          (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹) *
        eLpNorm (fderiv ℝ u) p (volume.restrict (closedBall 0 ρ₀)) := by
  have hG := (hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub
  have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  -- Move the norm on the disc to the end, then compare pointwise: at `z = neckExp ρ₀ q`, the
  -- derivative of `ξ` on `v` is that of `u` on `-z (v₁ + 2π i v₂)`, with `‖z‖ = ρ₀ e^{-s}`.
  rw [eLpNorm_closedBall_eq_cylinderEndMeasure hρ₀ hp0 hp
    (hG.aestronglyMeasurable measurableSet_closedBall)
    (aestronglyMeasurable_comp_neckExp hρ₀.le hG)]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aestronglyMeasurable_smul_fderiv_comp_neckExp hρ₀
    hU hsub hu (by fun_prop : Continuous fun s ↦ Real.exp ((1 - 2 / p.toReal) * s)) v) ?_ p
  rw [cylinderEndMeasure_def]
  refine (ae_restrict_iff' (measurableSet_Ici.prod measurableSet_Icc)).2
    (Filter.Eventually.of_forall fun q hq ↦ ?_)
  have hq' := hsub (Complex.neckExp_mem_closedBall hρ₀.le hq.1)
  rw [Complex.fderiv_comp_neckExp_apply
      ((hu.contDiffAt (hU.mem_nhds hq')).differentiableAt one_ne_zero), norm_smul, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
  set L := fderiv ℝ u (Complex.neckExp ρ₀ q)
  set c : ℂ := v.1 + 2 * π * v.2 * Complex.I
  calc Real.exp ((1 - 2 / p.toReal) * q.1) * ‖L (-Complex.neckExp ρ₀ q * c)‖
      ≤ Real.exp ((1 - 2 / p.toReal) * q.1) * (‖L‖ * (ρ₀ * Real.exp (-q.1) * ‖c‖)) := by
        gcongr
        refine (L.le_opNorm _).trans_eq ?_
        rw [norm_mul, norm_neg, Complex.norm_neckExp, abs_of_pos hρ₀]
    _ = ρ₀ * ‖c‖ / (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ *
        ((2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ * Real.exp (-2 * q.1 / p.toReal) * ‖L‖) := by
        rw [Real.exp_one_sub_two_div_mul hpr, Real.exp_neg]
        field_simp

/-- **The derivative on the disc is bounded by the weighted derivatives on the end.** Let
`1 ≤ r < ∞`, `δ = 1 - 2 / r`, `ρ₀ > 0`, and `u` be `C¹` on a neighbourhood of the closed disc of
radius `ρ₀` about `0`. Then the `Lʳ` norm of `fderiv ℝ u` on the disc is at most
`(2π ρ₀²)^{1/r} / ρ₀` times the sum of the `Lʳ` norms on the end of `e^{δ s} ∂s ξ` and
`e^{δ s} ∂t ξ`, for `ξ = u ∘ neckExp ρ₀`. -/
theorem eLpNorm_fderiv_le_smul_fderiv_comp_neckExp (hρ₀ : 0 < ρ₀) (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hU : IsOpen U) (hsub : closedBall 0 ρ₀ ⊆ U) (hu : ContDiffOn ℝ 1 u U) :
    eLpNorm (fderiv ℝ u) p (volume.restrict (closedBall 0 ρ₀)) ≤
      ENNReal.ofReal ((2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀) *
        (eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
            fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (1, 0)) p cylinderEndMeasure +
          eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
            fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (0, 1)) p cylinderEndMeasure) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hG := (hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub
  have hG' := aestronglyMeasurable_comp_neckExp hρ₀.le hG
  have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  have hc : Continuous fun s ↦ Real.exp ((1 - 2 / p.toReal) * s) := by fun_prop
  -- Move the norm on the disc to the end, bound the weighted `‖fderiv ℝ u‖` there pointwise by
  -- the sum of the weighted `‖∂s ξ‖` and `‖∂t ξ‖`, and split the norm of that sum.
  rw [eLpNorm_closedBall_eq_cylinderEndMeasure hρ₀ hp0 hp
    (hG.aestronglyMeasurable measurableSet_closedBall) hG']
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aestronglyMeasurable_exp_smul_comp_neckExp hG' _ _)
    (c := (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀)
    (g := (fun q ↦ ‖Real.exp ((1 - 2 / p.toReal) * q.1) •
        fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (1, 0)‖) +
      fun q ↦ ‖Real.exp ((1 - 2 / p.toReal) * q.1) •
        fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (0, 1)‖) ?_ p).trans ?_
  · rw [cylinderEndMeasure_def]
    refine (ae_restrict_iff' (measurableSet_Ici.prod measurableSet_Icc)).2
      (Filter.Eventually.of_forall fun q hq ↦ ?_)
    have hq' := hsub (Complex.neckExp_mem_closedBall hρ₀.le hq.1)
    have hop := Complex.norm_fderiv_mul_norm_neckExp_le
      ((hu.contDiffAt (hU.mem_nhds hq')).differentiableAt one_ne_zero)
    rw [Complex.norm_neckExp, abs_of_pos hρ₀] at hop
    rw [Pi.add_apply, Real.norm_of_nonneg (by positivity), norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
    calc (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ * Real.exp (-2 * q.1 / p.toReal) *
          ‖fderiv ℝ u (Complex.neckExp ρ₀ q)‖
        = (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀ * (Real.exp (-2 * q.1 / p.toReal) * Real.exp q.1) *
            (‖fderiv ℝ u (Complex.neckExp ρ₀ q)‖ * (ρ₀ * Real.exp (-q.1))) := by
          rw [Real.exp_neg]
          field_simp
      _ ≤ (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀ * (Real.exp (-2 * q.1 / p.toReal) * Real.exp q.1) *
            (‖fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (1, 0)‖ +
              ‖fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (0, 1)‖) := by
          gcongr
      _ = _ := by
          rw [← Real.exp_one_sub_two_div_mul hpr]
          ring
  · gcongr
    refine (eLpNorm_add_le hp1).trans_eq ?_
    rw [eLpNorm_norm _ (aestronglyMeasurable_smul_fderiv_comp_neckExp hρ₀ hU hsub hu hc (1, 0)),
      eLpNorm_norm _ (aestronglyMeasurable_smul_fderiv_comp_neckExp hρ₀ hU hsub hu hc (0, 1))]

end Bounds

section Anchored

variable {u : ℂ → F} {U : Set ℂ} [FiniteDimensional ℝ F]

/-- **Hardy bound on the end for maps on a disc.** Let `δ > 0`, `1 ≤ r ≤ ∞`, `ρ₀ > 0` and `u` be
`C¹` on a neighbourhood of the closed disc of radius `ρ₀` about `0`, with values in a
finite-dimensional space. For `ξ = u ∘ neckExp ρ₀`, the `Lʳ` norm on the end of
`e^{δ s} (ξ - u 0)` is at most `δ⁻¹` times that of `e^{δ s} ∂s ξ`. -/
theorem eLpNorm_exp_mul_smul_comp_neckExp_sub_le (hρ₀ : 0 < ρ₀) {δ : ℝ} (hδ : 0 < δ)
    (hp1 : 1 ≤ p) (hU : IsOpen U) (hsub : closedBall 0 ρ₀ ⊆ U) (hu : ContDiffOn ℝ 1 u U) :
    eLpNorm (fun q ↦ Real.exp (δ * q.1) • ((u ∘ Complex.neckExp ρ₀) q - u 0)) p
        cylinderEndMeasure ≤
      ENNReal.ofReal δ⁻¹ * eLpNorm (fun q ↦ Real.exp (δ * q.1) •
        fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (1, 0)) p cylinderEndMeasure := by
  -- The Hardy bound `eLpNorm_exp_mul_smul_sub_cylinderEnd_le_of_ae_tendsto` needs a globally
  -- `C¹` map. Apply it to `v ∘ neckExp ρ₀`, where `v` is `C¹` and agrees with `u` near the
  -- disc (`ContDiffOn.exists_contDiff_eventuallyEq_nhdsSet`), so that `v ∘ neckExp ρ₀` tends to
  -- `u 0` as `s → ∞`, and move the bound back to `ξ`, which agrees with it on the end.
  obtain ⟨v, hv, hvu⟩ := hu.exists_contDiff_eventuallyEq_nhdsSet (n := 1)
    (isCompact_closedBall 0 ρ₀) (hU.mem_nhdsSet.2 hsub)
  obtain ⟨V, hV, hsubV, hvuV⟩ := mem_nhdsSet_iff_exists.1 hvu
  -- On the open set `W` that `neckExp ρ₀` sends into `V`, where `v = u`, `v ∘ neckExp ρ₀` and
  -- `u ∘ neckExp ρ₀` agree with their derivatives; `W` contains the end.
  set W := Complex.neckExp ρ₀ ⁻¹' V
  have hW : IsOpen W := hV.preimage (Complex.continuous_neckExp ρ₀)
  have hend : ∀ᵐ q ∂cylinderEndMeasure, q ∈ W := by
    rw [cylinderEndMeasure_def]
    refine (ae_restrict_iff' (measurableSet_Ici.prod measurableSet_Icc)).2
      (Filter.Eventually.of_forall fun q hq ↦ ?_)
    exact hsubV (Complex.neckExp_mem_closedBall hρ₀.le hq.1)
  have heq : ∀ q ∈ W, (v ∘ Complex.neckExp ρ₀) q = (u ∘ Complex.neckExp ρ₀) q :=
    fun q hq ↦ hvuV hq
  have hfd : ∀ q ∈ W, fderiv ℝ (v ∘ Complex.neckExp ρ₀) q = fderiv ℝ (u ∘ Complex.neckExp ρ₀) q :=
    fun q hq ↦ Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hW.mem_nhds hq) heq)
  have hv0 : v 0 = u 0 := hvuV (hsubV (mem_closedBall_self hρ₀.le))
  have hlim : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Filter.Tendsto (fun s ↦ (v ∘ Complex.neckExp ρ₀) (s, t)) Filter.atTop (nhds (u 0)) := by
    refine Filter.Eventually.of_forall fun t ↦ hv0 ▸ (hv.continuous.tendsto 0).comp ?_
    have hst : Filter.Tendsto (fun s : ℝ ↦ ((s, t) : ℝ × ℝ)) Filter.atTop
        (Filter.atTop ×ˢ ⊤) :=
      Filter.tendsto_id.prodMk Filter.tendsto_top
    exact (Complex.tendsto_neckExp_atTop_prod_top ρ₀).comp hst
  have h := eLpNorm_exp_mul_smul_sub_cylinderEnd_le_of_ae_tendsto hδ
    (hv.comp (Complex.contDiff_neckExp ρ₀)) hlim hp1
  refine (eLpNorm_congr_ae ?_).trans_le (h.trans_eq (congrArg _ (eLpNorm_congr_ae ?_)))
  · filter_upwards [hend] with q hq
    rw [heq q hq]
  · filter_upwards [hend] with q hq
    rw [hfd q hq]

/-- **The anchored end norm is bounded by the norms on the disc.** Let `2 < r < ∞`,
`δ = 1 - 2 / r`, `ρ₀ > 0`, and `u` be `C¹` on a neighbourhood of the closed disc of radius `ρ₀`
about `0`, with values in a finite-dimensional space. Then the anchored end norm of
`ξ = u ∘ neckExp ρ₀` with anchor value `u 0` is at most `‖u 0‖` plus
`(δ⁻¹ + 1 + 2π) ρ₀ (2π ρ₀²)^{-1/r}` times the `Lʳ` norm of `fderiv ℝ u` on the disc. -/
theorem anchoredEndENorm_comp_neckExp_le (hρ₀ : 0 < ρ₀) (hp2 : 2 < p) (hp : p ≠ ∞)
    (hU : IsOpen U) (hsub : closedBall 0 ρ₀ ⊆ U) (hu : ContDiffOn ℝ 1 u U) :
    anchoredEndENorm p (1 - 2 / p.toReal) (u 0) (u ∘ Complex.neckExp ρ₀) ≤
      ‖u 0‖ₑ + ENNReal.ofReal (((1 - 2 / p.toReal)⁻¹ + 1 + 2 * π) * ρ₀ /
          (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹) *
        eLpNorm (fderiv ℝ u) p (volume.restrict (closedBall 0 ρ₀)) := by
  have hp2' : 2 < p.toReal := by
    rw [← ENNReal.toReal_ofNat]
    exact ENNReal.toReal_strict_mono hp hp2
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp2).ne'
  have hp1 : 1 ≤ p := one_le_two.trans hp2.le
  have hδ : 0 < 1 - 2 / p.toReal := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hp2'
  set A := ρ₀ / (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ with hAdef
  have hA : 0 ≤ A := by positivity
  have hs := eLpNorm_smul_fderiv_comp_neckExp_le hρ₀ hp0 hp hU hsub hu (1, 0)
  have ht := eLpNorm_smul_fderiv_comp_neckExp_le hρ₀ hp0 hp hU hsub hu (0, 1)
  have hc₁ : ‖((((1, 0) : ℝ × ℝ).1 : ℂ) + 2 * π * (((1, 0) : ℝ × ℝ).2 : ℂ) * Complex.I)‖ = 1 := by
    simp
  have hc₂ : ‖((((0, 1) : ℝ × ℝ).1 : ℂ) + 2 * π * (((0, 1) : ℝ × ℝ).2 : ℂ) * Complex.I)‖ =
      2 * π := by
    simp [abs_of_pos pi_pos]
  rw [hc₁, mul_one] at hs
  rw [hc₂] at ht
  have hX := eLpNorm_exp_mul_smul_comp_neckExp_sub_le hρ₀ hδ hp1 hU hsub hu
  simp only [anchoredEndENorm_def, weightedJetENorm_def]
  set D := eLpNorm (fderiv ℝ u) p (volume.restrict (closedBall 0 ρ₀))
  set Y := eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
    fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (1, 0)) p cylinderEndMeasure
  calc _ ≤ ‖u 0‖ₑ + (ENNReal.ofReal (1 - 2 / p.toReal)⁻¹ * Y + Y +
        ENNReal.ofReal (ρ₀ * (2 * π) / (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹) * D) :=
        add_le_add le_rfl (add_le_add (add_le_add hX le_rfl) ht)
    _ ≤ ‖u 0‖ₑ + (ENNReal.ofReal (1 - 2 / p.toReal)⁻¹ * (ENNReal.ofReal A * D) +
        ENNReal.ofReal A * D + ENNReal.ofReal (2 * π * A) * D) :=
        add_le_add le_rfl (add_le_add (add_le_add (mul_le_mul' le_rfl hs) hs)
          (le_of_eq (congrArg (· * D) (congrArg ENNReal.ofReal (by rw [hAdef]; ring :
            ρ₀ * (2 * π) / (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ = 2 * π * A)))))
    _ = _ := by
        have h : ((1 - 2 / p.toReal)⁻¹ + 1 + 2 * π) * ρ₀ / (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ =
            (1 - 2 / p.toReal)⁻¹ * A + A + 2 * π * A := by
          rw [hAdef]
          ring
        rw [h, ENNReal.ofReal_add (add_nonneg (mul_nonneg (inv_pos.2 hδ).le hA) hA)
            (by positivity), ENNReal.ofReal_add (mul_nonneg (inv_pos.2 hδ).le hA) hA,
          ENNReal.ofReal_mul (inv_pos.2 hδ).le]
        ring

/-- **The anchored end norm is bounded by the `W^{1,r}` norm on the disc.** Under the hypotheses
of `anchoredEndENorm_comp_neckExp_le`, the anchored end norm of `ξ = u ∘ neckExp ρ₀` with anchor
value `u 0` is at most a constant depending only on `r` and `ρ₀` times the sum of `‖u 0‖` and
the `Lʳ` norms of `u` and of `fderiv ℝ u` on the disc. -/
theorem anchoredEndENorm_comp_neckExp_le_mul (hρ₀ : 0 < ρ₀) (hp2 : 2 < p) (hp : p ≠ ∞)
    (hU : IsOpen U) (hsub : closedBall 0 ρ₀ ⊆ U) (hu : ContDiffOn ℝ 1 u U) :
    anchoredEndENorm p (1 - 2 / p.toReal) (u 0) (u ∘ Complex.neckExp ρ₀) ≤
      ENNReal.ofReal (max 1 (((1 - 2 / p.toReal)⁻¹ + 1 + 2 * π) * ρ₀ /
          (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹)) *
        (‖u 0‖ₑ + (eLpNorm u p (volume.restrict (closedBall 0 ρ₀)) +
          eLpNorm (fderiv ℝ u) p (volume.restrict (closedBall 0 ρ₀)))) := by
  refine (anchoredEndENorm_comp_neckExp_le hρ₀ hp2 hp hU hsub hu).trans ?_
  rw [mul_add]
  refine add_le_add (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (le_max_left _ _))) ?_
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_add_self

omit [FiniteDimensional ℝ F] in
/-- **The `W^{1,r}` norm on the disc is bounded by the anchored end norm.** Let `1 ≤ r < ∞`,
`δ = 1 - 2 / r`, `ρ₀ > 0`, and `u` be `C¹` on a neighbourhood of the closed disc of radius `ρ₀`
about `0`. Then the sum of the `Lʳ` norms of `u` and of `fderiv ℝ u` on the disc is at most
`(2π ρ₀²)^{1/r} (1 + ρ₀⁻¹)` times the anchored end norm of `ξ = u ∘ neckExp ρ₀` with anchor
value `u 0`. -/
theorem eLpNorm_add_eLpNorm_fderiv_le_anchoredEndENorm (hρ₀ : 0 < ρ₀) (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) (hU : IsOpen U) (hsub : closedBall 0 ρ₀ ⊆ U) (hu : ContDiffOn ℝ 1 u U) :
    eLpNorm u p (volume.restrict (closedBall 0 ρ₀)) +
        eLpNorm (fderiv ℝ u) p (volume.restrict (closedBall 0 ρ₀)) ≤
      ENNReal.ofReal ((2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ * (1 + ρ₀⁻¹)) *
        anchoredEndENorm p (1 - 2 / p.toReal) (u 0) (u ∘ Complex.neckExp ρ₀) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set K := (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹
  have hK : 0 ≤ K := by positivity
  -- The `Lʳ` norm of the constant `u 0` on the disc, of area `π ρ₀²`.
  have hconst : eLpNorm (fun _ : ℂ ↦ u 0) p (volume.restrict (closedBall 0 ρ₀)) ≤
      ENNReal.ofReal K * ‖u 0‖ₑ := by
    rw [eLpNorm_const' _ hp0 hp, Measure.restrict_apply_univ, Complex.volume_closedBall,
      mul_comm]
    gcongr
    rw [← ENNReal.ofReal_pow hρ₀.le, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_mul (by positivity), one_div,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by positivity) (by nlinarith [pi_pos, sq_nonneg ρ₀]) (by positivity))
  have hdiff :=
    eLpNorm_sub_le_exp_mul_smul_comp_neckExp_sub hρ₀ hp0 hp (hu.continuousOn.mono hsub)
  have hsplit : eLpNorm u p (volume.restrict (closedBall 0 ρ₀)) ≤
      eLpNorm (fun z ↦ u z - u 0) p (volume.restrict (closedBall 0 ρ₀)) +
        eLpNorm (fun _ : ℂ ↦ u 0) p (volume.restrict (closedBall 0 ρ₀)) :=
    calc eLpNorm u p (volume.restrict (closedBall 0 ρ₀))
        = eLpNorm ((fun z ↦ u z - u 0) + fun _ ↦ u 0) p (volume.restrict (closedBall 0 ρ₀)) := by
          congr 1
          ext z
          simp
      _ ≤ _ := eLpNorm_add_le hp1
  have hD := eLpNorm_fderiv_le_smul_fderiv_comp_neckExp hρ₀ hp1 hp hU hsub hu
  have hρ₀' : 0 < ρ₀⁻¹ := inv_pos.2 hρ₀
  simp only [anchoredEndENorm_def, weightedJetENorm_def]
  set X := eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
    ((u ∘ Complex.neckExp ρ₀) q - u 0)) p cylinderEndMeasure
  set Ys := eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
    fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (1, 0)) p cylinderEndMeasure
  set Yt := eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
    fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (0, 1)) p cylinderEndMeasure
  calc _ ≤ ENNReal.ofReal K * X + ENNReal.ofReal K * ‖u 0‖ₑ +
        ENNReal.ofReal (K / ρ₀) * (Ys + Yt) :=
        add_le_add (hsplit.trans (add_le_add hdiff hconst)) hD
    _ ≤ ENNReal.ofReal (K * (1 + ρ₀⁻¹)) * X + ENNReal.ofReal (K * (1 + ρ₀⁻¹)) * ‖u 0‖ₑ +
        ENNReal.ofReal (K * (1 + ρ₀⁻¹)) * (Ys + Yt) := by
        gcongr
        · exact le_mul_of_one_le_right hK (by linarith)
        · exact le_mul_of_one_le_right hK (by linarith)
        · rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by linarith) hK
    _ = _ := by ring

end Anchored

end SymplecticGeometry
