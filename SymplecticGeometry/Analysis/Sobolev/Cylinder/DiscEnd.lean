/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
public import SymplecticGeometry.Analysis.Sobolev.Cylinder.AnchoredNorm
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# The neck coordinates on a disc and the weighted norms on an end

The neck coordinates `Complex.neckExp ρ₀ : (s, t) ↦ ρ₀ e^{-s - 2π i t}` send the half-strip
`[0, ∞) × [0, 1)` bijectively onto the punctured closed disc of radius `ρ₀ > 0` about `0`, with
Jacobian `2π ρ₀² e^{-2s}`. This file proves the change of variables along them, and deduces that,
for `0 < r < ∞` and the weight rate `δ = 1 - 2 / r`, the weighted `Lʳ` norms on the end
`[0, ∞) × [0, 1]` of the derivatives of `ξ = u ∘ neckExp ρ₀` and the `Lʳ` norm of the derivative
of `u` on the disc bound each other, with constants depending only on `r` and `ρ₀`.

## Main results

* `Complex.injOn_neckExp`, `Complex.neckExp_image_Ici_prod_Ico`: the neck coordinates are
  injective on `ℝ × [0, 1)`, and map `[0, ∞) × [0, 1)` onto the punctured closed disc.
* `Complex.lintegral_image_neckExp`: the change of variables along `neckExp ρ₀` on a set where it
  is injective, with the Jacobian `2π ρ₀² e^{-2s}`.
* `SymplecticGeometry.lintegral_closedBall_eq_cylinderEndMeasure`: the integral over the closed
  disc of radius `ρ₀` is the integral over the end, against `cylinderEndMeasure`, with that
  Jacobian.
* `SymplecticGeometry.eLpNorm_closedBall_eq_cylinderEndMeasure`: its form for `Lʳ` norms.
* `ContinuousLinearMap.opNorm_mul_norm_le_norm_apply_add_norm_apply_mul_I`: a real-linear map on
  `ℂ` is controlled by its values on `w` and on `w I`, for any `w ≠ 0`.
* `SymplecticGeometry.eLpNorm_fderiv_comp_neckExp_one_zero_le`,
  `SymplecticGeometry.eLpNorm_fderiv_comp_neckExp_zero_one_le`: the weighted `Lʳ` norms of
  `∂s ξ` and `∂t ξ` on the end are bounded by the `Lʳ` norm of `fderiv ℝ u` on the disc.
* `SymplecticGeometry.eLpNorm_fderiv_le_comp_neckExp`: conversely, for `1 ≤ r`, the `Lʳ` norm of
  `fderiv ℝ u` on the disc is bounded by the sum of the two weighted norms.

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

/-- The neck coordinates are injective on `ℝ × [0, 1)` when `ρ₀ ≠ 0`. -/
theorem injOn_neckExp {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) : InjOn (neckExp ρ₀) (univ ×ˢ Ico 0 1) := by
  rintro ⟨s, t⟩ ⟨-, ht₀, ht₁⟩ ⟨s', t'⟩ ⟨-, ht₀', ht₁'⟩ h
  simp only [neckExp_mk] at h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (ofReal_ne_zero.2 hρ₀) h)
  have hre := congrArg re hn
  have him := congrArg im hn
  simp only [neg_add_rev, add_re, neg_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im,
    mul_zero, sub_zero, mul_im, zero_mul, add_zero, I_re, I_im, mul_one, sub_self, neg_zero,
    zero_add, intCast_re, intCast_im, neg_inj, add_im, neg_im] at hre him
  have hnt : (n : ℝ) = t' - t := by
    have := pi_pos
    nlinarith
  have h1 : (n : ℝ) < 1 := by linarith
  have h2 : (-1 : ℝ) < n := by linarith
  have hn0 : n = 0 := by
    have : n < 1 := by exact_mod_cast h1
    have : -1 < n := by exact_mod_cast h2
    omega
  rw [hn0, Int.cast_zero] at hnt
  rw [Prod.mk.injEq]
  exact ⟨by linarith, by linarith⟩

/-- For `ρ₀ > 0`, the neck coordinates map the half-strip `[0, ∞) × [0, 1)` onto the punctured
closed disc of radius `ρ₀` about `0`. -/
theorem neckExp_image_Ici_prod_Ico {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    neckExp ρ₀ '' (Ici 0 ×ˢ Ico 0 1) = closedBall 0 ρ₀ \ {0} := by
  ext w
  constructor
  · rintro ⟨q, ⟨hs, -⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_neckExp, abs_of_pos hρ₀]
      exact mul_le_of_le_one_right hρ₀.le (exp_le_one_iff.2 (neg_nonpos.2 hs))
    · rw [mem_singleton_iff, ← norm_eq_zero, norm_neckExp]
      positivity
  · rintro ⟨hw, hw0⟩
    rw [mem_closedBall_zero_iff] at hw
    have hw0 : w ≠ 0 := hw0
    set c := log (w / ρ₀)
    set t₀ := -c.im / (2 * π)
    refine ⟨(-c.re, Int.fract t₀), ⟨?_, Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    · rw [mem_Ici, neg_nonneg, log_re]
      refine Real.log_nonpos (norm_nonneg _) ?_
      rw [norm_div, norm_real, Real.norm_of_nonneg hρ₀.le]
      exact div_le_one_of_le₀ hw hρ₀.le
    · rw [neckExp_mk]
      have hexp : exp c = w / ρ₀ := exp_log (div_ne_zero hw0 (ofReal_ne_zero.2 hρ₀.ne'))
      have : exp (-((-c.re : ℝ) + 2 * π * (Int.fract t₀ : ℝ) * I)) = exp c := by
        rw [exp_eq_exp_iff_exists_int]
        refine ⟨⌊t₀⌋, ?_⟩
        rw [← Int.self_sub_floor t₀]
        apply Complex.ext <;> simp [-Int.self_sub_floor]
        simp only [t₀]
        field_simp
        ring
      rw [this, hexp]
      field_simp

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
    rw [ContinuousLinearMap.det, LinearMap.det_complex, ← normSq_eq_norm_sq, normSq_apply]
    simp only [smul_add, neg_smul, ContinuousLinearMap.add_comp, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_neg, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_comp, ofRealCLM_coe, ContinuousLinearMap.coe_fst,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap, ContinuousLinearMap.coe_snd,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.coe_comp,
      AlgHom.coe_toLinearMap, ofRealAm_coe, LinearMap.coe_fst, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv, Function.comp_apply, equivRealProdCLM_apply, one_re,
      one_im, ofReal_one, smul_eq_mul, mul_one, LinearMap.coe_snd, ofReal_zero, mul_zero, neg_zero,
      add_zero, neg_re, I_re, I_im, zero_add, neg_im, mul_im, mul_re, re_ofNat, ofReal_re, im_ofNat,
      ofReal_im, sub_zero, zero_mul, sub_self, mul_neg, neg_mul, neg_neg, zero_sub, sub_neg_eq_add]
    rw [abs_eq_self.2 (by nlinarith [sq_nonneg z.re, sq_nonneg z.im, pi_pos])]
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

/-- On the half-plane `s ≥ 0`, the neck coordinates stay in the closed disc of radius `ρ₀ ≥ 0`. -/
theorem neckExp_mem_closedBall {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {q : ℝ × ℝ} (hq : 0 ≤ q.1) :
    neckExp ρ₀ q ∈ closedBall 0 ρ₀ := by
  rw [mem_closedBall_zero_iff, norm_neckExp, abs_of_nonneg hρ₀]
  exact mul_le_of_le_one_right hρ₀ (exp_le_one_iff.2 (neg_nonpos.2 hq))

/-- The chain rule along the neck coordinates: the derivative of `u ∘ neckExp ρ₀` at `q` on `v`
is the derivative of `u` at `z = neckExp ρ₀ q` on `-z (v₁ + 2π i v₂)`. -/
theorem fderiv_comp_neckExp_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℂ → F} {ρ₀ : ℝ} {q : ℝ × ℝ} (hu : DifferentiableAt ℝ u (neckExp ρ₀ q)) (v : ℝ × ℝ) :
    fderiv ℝ (u ∘ neckExp ρ₀) q v =
      fderiv ℝ u (neckExp ρ₀ q) (-neckExp ρ₀ q * (v.1 + 2 * π * v.2 * I)) := by
  rw [(hu.hasFDerivAt.comp q (hasFDerivAt_neckExp ρ₀ q)).fderiv]
  rw [ContinuousLinearMap.comp_apply]
  congr 1
  simp
  ring

end Complex

namespace ContinuousLinearMap

/-- A real-linear map on `ℂ` is controlled by its values on any `w ≠ 0` and on `w i`:
`‖L‖ ‖w‖ ≤ ‖L w‖ + ‖L (w i)‖`. -/
theorem opNorm_mul_norm_le_norm_apply_add_norm_apply_mul_I {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : ℂ →L[ℝ] F) {w : ℂ} (hw : w ≠ 0) :
    ‖L‖ * ‖w‖ ≤ ‖L w‖ + ‖L (w * Complex.I)‖ := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [← le_div_iff₀ hw']
  refine L.opNorm_le_bound (by positivity) fun v ↦ ?_
  set c := v / w
  have hv : v = c.re • w + c.im • (w * Complex.I) := by
    have h : v = w * c := by rw [mul_div_cancel₀ _ hw]
    conv_lhs => rw [h]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  calc ‖L v‖ = ‖c.re • L w + c.im • L (w * Complex.I)‖ := by
        rw [hv, map_add, map_smul, map_smul]
    _ ≤ |c.re| * ‖L w‖ + |c.im| * ‖L (w * Complex.I)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖c‖ * ‖L w‖ + ‖c‖ * ‖L (w * Complex.I)‖ := by
        gcongr
        exacts [Complex.abs_re_le_norm c, Complex.abs_im_le_norm c]
    _ = (‖L w‖ + ‖L (w * Complex.I)‖) / ‖w‖ * ‖v‖ := by
        rw [norm_div]
        field_simp

end ContinuousLinearMap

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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ₀ : ℝ} {p : ℝ≥0∞}

/-- **The `Lʳ` norm on the disc, on the end.** For `ρ₀ > 0` and `0 < r < ∞`, the `Lʳ` norm of `G`
on the closed disc of radius `ρ₀` about `0` is the `Lʳ` norm of `G ∘ neckExp ρ₀` on the end,
weighted by `(2π ρ₀²)^{1/r} e^{-2s/r}`. -/
theorem eLpNorm_closedBall_eq_cylinderEndMeasure (hρ₀ : 0 < ρ₀) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {G : ℂ → F} (hG : AEStronglyMeasurable G (volume.restrict (closedBall 0 ρ₀)))
    (hG' : AEStronglyMeasurable (G ∘ Complex.neckExp ρ₀) cylinderEndMeasure) :
    eLpNorm G p (volume.restrict (closedBall 0 ρ₀)) =
      eLpNorm (fun q ↦ ((2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ * Real.exp (-2 * q.1 / p.toReal)) •
        G (Complex.neckExp ρ₀ q)) p cylinderEndMeasure := by
  have hw : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
      (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ * Real.exp (-2 * q.1 / p.toReal)) cylinderEndMeasure :=
    (by fun_prop : Continuous fun q : ℝ × ℝ ↦
      (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ * Real.exp (-2 * q.1 / p.toReal)).aestronglyMeasurable
  have hwG : AEStronglyMeasurable (fun q ↦ ((2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ *
      Real.exp (-2 * q.1 / p.toReal)) • G (Complex.neckExp ρ₀ q)) cylinderEndMeasure :=
    hw.smul hG'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hG,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hwG,
    lintegral_closedBall_eq_cylinderEndMeasure hρ₀]
  congr 1
  refine lintegral_congr fun q ↦ ?_
  have hA : 0 ≤ 2 * π * ρ₀ ^ 2 := by positivity
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hpr.le, Real.eNorm_eq_ofReal (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hpr.le, Real.mul_rpow (by positivity)
    (by positivity), Real.rpow_inv_rpow hA hpr.ne', ← Real.exp_mul]
  congr 3
  field_simp

section Bounds

variable {u : ℂ → F} {U : Set ℂ}

/-- The exponent `1 - 2 / r` of the weight splits as `e^{(1 - 2/r) s} = e^{-2s/r} e^s`. -/
private theorem exp_weight_eq (p : ℝ≥0∞) (hp : p.toReal ≠ 0) (s : ℝ) :
    Real.exp ((1 - 2 / p.toReal) * s) = Real.exp (-2 * s / p.toReal) * Real.exp s := by
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

/-- On the end, a `C¹` map `u` on a neighbourhood of the closed disc is differentiable at the
neck coordinates, and its derivative there is continuous. -/
private theorem differentiableAt_and_continuousOn (hρ₀ : 0 < ρ₀) (hU : IsOpen U)
    (hsub : closedBall 0 ρ₀ ⊆ U) (hu : ContDiffOn ℝ 1 u U) :
    (∀ q ∈ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1, DifferentiableAt ℝ u (Complex.neckExp ρ₀ q)) ∧
      ContinuousOn (fun q ↦ fderiv ℝ u (Complex.neckExp ρ₀ q)) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
  have hmaps : MapsTo (Complex.neckExp ρ₀) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) U :=
    fun q hq ↦ hsub (Complex.neckExp_mem_closedBall hρ₀.le hq.1)
  exact ⟨fun q hq ↦ (hu.differentiableOn one_ne_zero _ (hmaps hq)).differentiableAt
      (hU.mem_nhds (hmaps hq)),
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl).comp (Complex.continuous_neckExp ρ₀).continuousOn
      hmaps⟩

/-- The weighted derivatives of `u ∘ neckExp ρ₀` are measurable on the end. -/
private theorem aestronglyMeasurable_smul_fderiv_comp_neckExp (hρ₀ : 0 < ρ₀) (hU : IsOpen U)
    (hsub : closedBall 0 ρ₀ ⊆ U) (hu : ContDiffOn ℝ 1 u U) {c : ℝ → ℝ} (hc : Continuous c)
    (v : ℝ × ℝ) :
    AEStronglyMeasurable (fun q ↦ c q.1 • fderiv ℝ (u ∘ Complex.neckExp ρ₀) q v)
      cylinderEndMeasure := by
  obtain ⟨hdiff, hcont⟩ := differentiableAt_and_continuousOn hρ₀ hU hsub hu
  rw [cylinderEndMeasure_def]
  refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ici.prod measurableSet_Icc)
  refine ContinuousOn.congr (f := fun q ↦ c q.1 • fderiv ℝ u (Complex.neckExp ρ₀ q)
      (-Complex.neckExp ρ₀ q * (v.1 + 2 * π * v.2 * Complex.I))) ?_ fun q hq ↦ ?_
  · exact (hc.comp continuous_fst).continuousOn.smul
      (hcont.clm_apply (by fun_prop : Continuous fun q : ℝ × ℝ ↦
        -Complex.neckExp ρ₀ q * (v.1 + 2 * π * v.2 * Complex.I)).continuousOn)
  · simp only
    rw [Complex.fderiv_comp_neckExp_apply (hdiff q hq)]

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
  obtain ⟨hdiff, hcont⟩ := differentiableAt_and_continuousOn hρ₀ hU hsub hu
  have hK : MeasurableSet (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := measurableSet_Ici.prod measurableSet_Icc
  have hG : AEStronglyMeasurable (fderiv ℝ u) (volume.restrict (closedBall 0 ρ₀)) :=
    ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub).aestronglyMeasurable
      measurableSet_closedBall
  have hG' : AEStronglyMeasurable (fderiv ℝ u ∘ Complex.neckExp ρ₀) cylinderEndMeasure := by
    rw [cylinderEndMeasure_def]
    exact hcont.aestronglyMeasurable hK
  have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  rw [eLpNorm_closedBall_eq_cylinderEndMeasure hρ₀ hp0 hp hG hG']
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aestronglyMeasurable_smul_fderiv_comp_neckExp hρ₀
    hU hsub hu (by fun_prop : Continuous fun s ↦ Real.exp ((1 - 2 / p.toReal) * s)) v) ?_ p
  rw [cylinderEndMeasure_def]
  refine (ae_restrict_iff' hK).2 (Filter.Eventually.of_forall fun q hq ↦ ?_)
  rw [Complex.fderiv_comp_neckExp_apply (hdiff q hq), norm_smul, norm_smul,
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
        rw [exp_weight_eq p hpr, Real.exp_neg]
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
  obtain ⟨hdiff, hcont⟩ := differentiableAt_and_continuousOn hρ₀ hU hsub hu
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hK : MeasurableSet (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := measurableSet_Ici.prod measurableSet_Icc
  have hG : AEStronglyMeasurable (fderiv ℝ u) (volume.restrict (closedBall 0 ρ₀)) :=
    ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub).aestronglyMeasurable
      measurableSet_closedBall
  have hG' : AEStronglyMeasurable (fderiv ℝ u ∘ Complex.neckExp ρ₀) cylinderEndMeasure := by
    rw [cylinderEndMeasure_def]
    exact hcont.aestronglyMeasurable hK
  have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  have h₁ := aestronglyMeasurable_smul_fderiv_comp_neckExp hρ₀ hU hsub hu
    (by fun_prop : Continuous fun s ↦ Real.exp ((1 - 2 / p.toReal) * s)) (1, 0)
  have h₂ := aestronglyMeasurable_smul_fderiv_comp_neckExp hρ₀ hU hsub hu
    (by fun_prop : Continuous fun s ↦ Real.exp ((1 - 2 / p.toReal) * s)) (0, 1)
  have hw : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
      ((2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ * Real.exp (-2 * q.1 / p.toReal)) •
        fderiv ℝ u (Complex.neckExp ρ₀ q)) cylinderEndMeasure :=
    (by fun_prop : Continuous fun q : ℝ × ℝ ↦
      (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ * Real.exp (-2 * q.1 / p.toReal)).aestronglyMeasurable.smul hG'
  rw [eLpNorm_closedBall_eq_cylinderEndMeasure hρ₀ hp0 hp hG hG']
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hw (c := (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀)
    (g := (fun q ↦ ‖Real.exp ((1 - 2 / p.toReal) * q.1) •
        fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (1, 0)‖) +
      fun q ↦ ‖Real.exp ((1 - 2 / p.toReal) * q.1) •
        fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (0, 1)‖) ?_ p).trans ?_
  · rw [cylinderEndMeasure_def]
    refine (ae_restrict_iff' hK).2 (Filter.Eventually.of_forall fun q hq ↦ ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (by positivity),
      Complex.fderiv_comp_neckExp_apply (hdiff q hq),
      Complex.fderiv_comp_neckExp_apply (hdiff q hq),
      norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (by positivity)]
    set L := fderiv ℝ u (Complex.neckExp ρ₀ q)
    set z := Complex.neckExp ρ₀ q
    have hz : ‖z‖ = ρ₀ * Real.exp (-q.1) := by
      rw [Complex.norm_neckExp, abs_of_pos hρ₀]
    have hz0 : z ≠ 0 := by
      rw [← norm_ne_zero_iff, hz]
      positivity
    have e₁ : -z * (((1, 0) : ℝ × ℝ).1 + 2 * π * ((1, 0) : ℝ × ℝ).2 * Complex.I) = -z := by simp
    have e₂ : -z * (((0, 1) : ℝ × ℝ).1 + 2 * π * ((0, 1) : ℝ × ℝ).2 * Complex.I) =
        (2 * π : ℝ) • (-z * Complex.I) := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [e₁, e₂, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hop := L.opNorm_mul_norm_le_norm_apply_add_norm_apply_mul_I (neg_ne_zero.2 hz0)
    rw [norm_neg, hz] at hop
    have h2π : ‖L (-z * Complex.I)‖ ≤ 2 * π * ‖L (-z * Complex.I)‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by linarith [two_le_pi])
    calc (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ * Real.exp (-2 * q.1 / p.toReal) * ‖L‖
        = (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀ * (Real.exp (-2 * q.1 / p.toReal) * Real.exp q.1) *
            (‖L‖ * (ρ₀ * Real.exp (-q.1))) := by
          rw [Real.exp_neg]
          field_simp
      _ ≤ (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀ * (Real.exp (-2 * q.1 / p.toReal) * Real.exp q.1) *
            (‖L (-z)‖ + 2 * π * ‖L (-z * Complex.I)‖) := by
          gcongr
          linarith
      _ = _ := by
          rw [← exp_weight_eq p hpr]
          ring
  · gcongr
    refine (eLpNorm_add_le hp1).trans_eq ?_
    rw [eLpNorm_norm _ h₁, eLpNorm_norm _ h₂]

end Bounds

end SymplecticGeometry
