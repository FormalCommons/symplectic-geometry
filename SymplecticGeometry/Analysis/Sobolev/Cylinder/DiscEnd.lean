/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
public import SymplecticGeometry.Analysis.Sobolev.Cylinder.AnchoredNorm
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.MemLpLoc
import SymplecticGeometry.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Anchored
import SymplecticGeometry.Analysis.RCLike.OperatorNorm
import TauCeti.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import SymplecticGeometry.Analysis.Sobolev.Local.FirstOrder.DifferentiableAt
import SymplecticGeometry.Analysis.Sobolev.Mollification.ClosedBall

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
* `SymplecticGeometry.eLpNorm_closedBall_le_of_norm_mul_norm_neckExp_le`: a bound `g` on the end
  of `‖G z‖ ‖z‖`, at `z = neckExp ρ₀ q`, bounds the `Lʳ` norm of `G` on the disc by
  `(2π ρ₀²)^{1/r} / ρ₀` times the `Lʳ` norm on the end of `e^{(1 - 2 / r) s} g`.
* `Complex.norm_fderiv_mul_norm_neckExp_le`: pointwise, `‖fderiv ℝ u z‖ ‖z‖` at
  `z = neckExp ρ₀ q` is at most `‖∂s ξ‖ + ‖∂t ξ‖` at `q`, for `ξ = u ∘ neckExp ρ₀`, by
  `ContinuousLinearMap.opNorm_mul_norm_le_norm_apply_add_norm_apply_mul_I`.
* `Real.exp_one_sub_two_div_mul`: the weight `e^{(1 - 2 / r) s}` is `e^{-2s/r} e^s`.
* `SymplecticGeometry.continuousOn_comp_neckExp`,
  `SymplecticGeometry.aestronglyMeasurable_comp_neckExp`,
  `SymplecticGeometry.aestronglyMeasurable_exp_smul_comp_neckExp`,
  `SymplecticGeometry.aestronglyMeasurable_smul_fderiv_comp_neckExp`: the regularity on the end
  of maps continuous on the closed disc, and of the weighted derivatives of `ξ` for `u` with an
  almost everywhere strongly measurable derivative field along the end, that the bounds below use.
* `SymplecticGeometry.eLpNorm_smul_fderiv_comp_neckExp_le`: the weighted `Lʳ` norm of the
  derivative of `ξ` in any direction, in particular of `∂s ξ` and of `∂t ξ`, on the end is
  bounded by the `Lʳ` norm of `fderiv ℝ u` on the disc.
* `SymplecticGeometry.eLpNorm_fderiv_le_smul_fderiv_comp_neckExp`: conversely, for `1 ≤ r`, the
  `Lʳ` norm of `fderiv ℝ u` on the disc is bounded by the sum of the weighted norms of `∂s ξ`
  and `∂t ξ`.
* `SymplecticGeometry.eLpNorm_sub_le_exp_mul_smul_comp_neckExp_sub`: for `u` continuous on the
  closed disc, the `Lʳ` norm of `u - u 0` on the disc is at most `(2π ρ₀²)^{1/r}` times the
  norm on the end of `e^{(1 - 2 / r) s} (ξ - u 0)`.
* `SymplecticGeometry.eLpNorm_exp_mul_smul_comp_neckExp_sub_le`: for `δ > 0`, the `Lʳ` norm on
  the end of `e^{δ s} (ξ - u 0)` is at most `δ⁻¹` times that of `e^{δ s} ∂s ξ`.
* `SymplecticGeometry.anchoredEndENorm_comp_neckExp_le`,
  `SymplecticGeometry.anchoredEndENorm_comp_neckExp_le_mul`: for `2 < r < ∞`, the anchored end
  norm of `ξ` with anchor value `u 0` is bounded by `‖u 0‖` plus a constant times the `Lʳ` norm
  of `fderiv ℝ u` on the disc, hence by a constant times `‖u 0‖` plus the `W^{1,r}` norm of `u` on
  the disc, read as the sum of the `Lʳ` norms of `u` and of `fderiv ℝ u`.
* `SymplecticGeometry.eLpNorm_add_eLpNorm_fderiv_le_anchoredEndENorm`: conversely, for
  `1 ≤ r < ∞`, that `W^{1,r}` norm is bounded by a constant times the anchored end norm.
* `SymplecticGeometry.quasiMeasurePreserving_neckExp`: `neckExp ρ₀` pulls null sets of the disc
  back to null sets of the end, so that almost everywhere statements on the disc hold along the
  end.
* `SymplecticGeometry.eLpNorm_smul_apply_comp_neckExp_le`,
  `SymplecticGeometry.eLpNorm_smul_fderiv_comp_neckExp_le_of_hasFDerivAt`,
  `SymplecticGeometry.eLpNorm_le_smul_fderiv_comp_neckExp_of_hasFDerivAt`,
  `SymplecticGeometry.anchoredEndENorm_comp_neckExp_le_of_hasFDerivAt`,
  `SymplecticGeometry.eLpNorm_add_eLpNorm_le_anchoredEndENorm_of_hasFDerivAt`: the derivative
  comparisons and the two bounds for a field `G` that is the derivative of `u` at almost every
  point of the image of the end, in place of `fderiv ℝ u`, the first bound assuming the Hardy
  bound on the end.
* `SymplecticGeometry.ae_hasFDerivAt_neckExp_of_hasWeakFDerivOn`,
  `SymplecticGeometry.ae_differentiableAt_comp_neckExp_of_hasWeakFDerivOn`,
  `SymplecticGeometry.eLpNorm_exp_mul_smul_comp_neckExp_sub_le_of_hasWeakFDerivOn`,
  `SymplecticGeometry.anchoredEndENorm_comp_neckExp_le_of_hasWeakFDerivOn`,
  `SymplecticGeometry.eLpNorm_add_eLpNorm_le_anchoredEndENorm_of_hasWeakFDerivOn`: for
  `2 < r < ∞` and `u` continuous on the closed disc with weak derivative `D` in `Lʳ` on the open
  disc, `u` is differentiable with derivative `D` almost everywhere along the end, the Hardy bound
  holds, and the two bounds hold with `D` in place of `fderiv ℝ u`.
* `SymplecticGeometry.exists_anchoredEndENorm_comp_neckExp_le_of_hasWeakFDerivOn`: the first of
  these bounds with its constant hidden: if `C N` bounds both `‖u 0‖` and the `Lʳ` norm of `D`,
  then the anchored end norm is at most `C' N`, for a finite `C'` depending only on `r`, `ρ₀`
  and `C`.
* `SymplecticGeometry.mem_anchoredEndSpace_comp_neckExp_max_of_hasWeakFDerivOn`: for such `u`,
  the anchor `u 0` and `u` read in the neck coordinates clamped to `s ≥ 0`, which is continuous on
  all of `ℝ × ℝ` (`SymplecticGeometry.continuous_comp_neckExp_max`) and is `ξ` on the end
  (`SymplecticGeometry.eqOn_comp_neckExp_max`), form an element of the anchored end space.

Pointwise, `∂s ξ` and `∂t ξ` are the derivative of `u` at `z = neckExp ρ₀ (s, t)` applied to `-z`
and to `-2π i z`, and `|z|^r e^{r δ s} = ρ₀^r e^{-2s}` is a constant times the Jacobian exactly
when `δ = 1 - 2 / r`: the two norms are equivalent, not equal.

For Sobolev maps, the derivative comparisons hold pointwise almost everywhere, by
`TauCeti.HasWeakFDerivOn.ae_hasFDerivAt` (differentiability almost everywhere for `r > 2`). The
Hardy bound is passed to them by density: the smooth maps of
`TauCeti.HasWeakFDerivOn.exists_seq_contDiff_tendsto_closedBall` converge to `u` uniformly on the
closed disc, which carries the anchor `u 0` to the limit, and Fatou's lemma
(`MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm`) bounds the limit on the left, while on the right
their weighted derivatives converge by the derivative comparison.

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

/-- **The neck coordinates pull null sets of the disc back to null sets of the end.** For
`ρ₀ > 0`, `neckExp ρ₀` is quasi measure preserving from `cylinderEndMeasure` to Lebesgue measure
on the closed disc of radius `ρ₀` about `0`, since its Jacobian `2π ρ₀² e^{-2s}` is positive. -/
theorem quasiMeasurePreserving_neckExp {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    QuasiMeasurePreserving (Complex.neckExp ρ₀) cylinderEndMeasure
      (volume.restrict (closedBall 0 ρ₀)) := by
  refine ⟨(Complex.continuous_neckExp ρ₀).measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply (Complex.continuous_neckExp ρ₀).measurable hs]
  have h := lintegral_closedBall_eq_cylinderEndMeasure hρ₀ (s.indicator 1)
  rw [lintegral_indicator_one hs, hs0, eq_comm] at h
  have hm : AEMeasurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (2 * π * ρ₀ ^ 2 * Real.exp (-2 * q.1)) *
      s.indicator 1 (Complex.neckExp ρ₀ q)) cylinderEndMeasure :=
    ((by fun_prop : Measurable fun q : ℝ × ℝ ↦
      ENNReal.ofReal (2 * π * ρ₀ ^ 2 * Real.exp (-2 * q.1))).mul
      ((measurable_one.indicator hs).comp (Complex.continuous_neckExp ρ₀).measurable)).aemeasurable
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h] with q hq hqs
  have hw : 0 < 2 * π * ρ₀ ^ 2 * Real.exp (-(2 * q.1)) := by positivity
  simp [Set.indicator_of_mem (show Complex.neckExp ρ₀ q ∈ s from hqs)] at hq
  linarith

variable {F : Type*} [NormedAddCommGroup F] {ρ₀ : ℝ} {p : ℝ≥0∞}

/-- A map that is continuous on the closed disc of radius `ρ₀ ≥ 0`, composed with the neck
coordinates, is continuous on the end `[0, ∞) × [0, 1]`. -/
theorem continuousOn_comp_neckExp (hρ₀ : 0 ≤ ρ₀) {G : ℂ → F}
    (hG : ContinuousOn G (closedBall 0 ρ₀)) :
    ContinuousOn (G ∘ Complex.neckExp ρ₀) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
  hG.comp (Complex.continuous_neckExp ρ₀).continuousOn fun _ hq ↦
    Complex.neckExp_mem_closedBall hρ₀ hq.1

/-- A map that is continuous on the closed disc of radius `ρ₀ ≥ 0`, composed with the neck
coordinates clamped to the half-plane `s ≥ 0`, `(s, t) ↦ neckExp ρ₀ (max s 0, t)`, is continuous
on all of `ℝ × ℝ`. -/
theorem continuous_comp_neckExp_max (hρ₀ : 0 ≤ ρ₀) {G : ℂ → F}
    (hG : ContinuousOn G (closedBall 0 ρ₀)) :
    Continuous (G ∘ fun q : ℝ × ℝ ↦ Complex.neckExp ρ₀ (max q.1 0, q.2)) :=
  hG.comp_continuous ((Complex.continuous_neckExp ρ₀).comp (by fun_prop)) fun _ ↦
    Complex.neckExp_mem_closedBall hρ₀ (le_max_right _ _)

/-- The clamp `(s, t) ↦ (max s 0, t)` changes nothing on the half-plane `s ≥ 0`: there a map
composed with the clamped neck coordinates is the map composed with the neck coordinates. -/
theorem eqOn_comp_neckExp_max {α : Type*} (G : ℂ → α) :
    EqOn (G ∘ fun q : ℝ × ℝ ↦ Complex.neckExp ρ₀ (max q.1 0, q.2)) (G ∘ Complex.neckExp ρ₀)
      {q | 0 ≤ q.1} := fun q hq ↦ by
  simp only [Function.comp_apply, max_eq_left (show 0 ≤ q.1 from hq)]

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

/-- **A map on the disc is bounded by a weighted bound on the end of its norm times `‖z‖`.** Let
`ρ₀ > 0`, `0 < r < ∞`, `G` almost everywhere strongly measurable on the closed disc of radius `ρ₀`
about `0`, and `g` a real function on the end with `‖G z‖ ‖z‖ ≤ g q` at `z = neckExp ρ₀ q` for
almost every `q` of the end. Then the `Lʳ` norm of `G` on the disc is at most
`(2π ρ₀²)^{1/r} / ρ₀` times the `Lʳ` norm on the end of `e^{(1 - 2 / r) s} g`. -/
theorem eLpNorm_closedBall_le_of_norm_mul_norm_neckExp_le (hρ₀ : 0 < ρ₀) (hp0 : p ≠ 0)
    (hp : p ≠ ∞) {G : ℂ → F} (hG : AEStronglyMeasurable G (volume.restrict (closedBall 0 ρ₀)))
    {g : ℝ × ℝ → ℝ}
    (hg : ∀ᵐ q ∂cylinderEndMeasure, ‖G (Complex.neckExp ρ₀ q)‖ * ‖Complex.neckExp ρ₀ q‖ ≤ g q) :
    eLpNorm G p (volume.restrict (closedBall 0 ρ₀)) ≤
      ENNReal.ofReal ((2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀) *
        eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) * g q) p cylinderEndMeasure := by
  have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  have hG' := hG.comp_quasiMeasurePreserving (quasiMeasurePreserving_neckExp hρ₀)
  -- Move the norm on the disc to the end, and compare pointwise there, with `‖z‖ = ρ₀ e^{-s}`.
  rw [eLpNorm_closedBall_eq_cylinderEndMeasure hρ₀ hp0 hp hG hG']
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (aestronglyMeasurable_exp_smul_comp_neckExp hG' _ _) ?_ p
  filter_upwards [hg] with q hq
  rw [Complex.norm_neckExp, abs_of_pos hρ₀] at hq
  rw [norm_smul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (by positivity)]
  calc (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ * Real.exp (-2 * q.1 / p.toReal) *
        ‖G (Complex.neckExp ρ₀ q)‖
      = (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀ * (Real.exp (-2 * q.1 / p.toReal) * Real.exp q.1) *
          (‖G (Complex.neckExp ρ₀ q)‖ * (ρ₀ * Real.exp (-q.1))) := by
        rw [Real.exp_neg]
        field_simp
    _ ≤ (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀ * (Real.exp (-2 * q.1 / p.toReal) * Real.exp q.1) *
          ‖g q‖ := by
        gcongr
        exact hq.trans (Real.le_norm_self _)
    _ = _ := by
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_one_sub_two_div_mul hpr]
        ring

section Bounds

variable {u : ℂ → F} {U : Set ℂ}

/-- For `u` that is `C¹` on a neighbourhood of the closed disc of radius `ρ₀ ≥ 0`, at every point
`z = neckExp ρ₀ q` of the end, in particular almost everywhere there, `u` has derivative
`fderiv ℝ u z`. -/
theorem ae_hasFDerivAt_fderiv_neckExp_of_contDiffOn (hρ₀ : 0 ≤ ρ₀) (hU : IsOpen U)
    (hsub : closedBall 0 ρ₀ ⊆ U) (hu : ContDiffOn ℝ 1 u U) :
    ∀ᵐ q ∂cylinderEndMeasure,
      HasFDerivAt u (fderiv ℝ u (Complex.neckExp ρ₀ q)) (Complex.neckExp ρ₀ q) := by
  rw [cylinderEndMeasure_def]
  refine (ae_restrict_iff' (measurableSet_Ici.prod measurableSet_Icc)).2
    (Filter.Eventually.of_forall fun q hq ↦ ?_)
  have hq' := hsub (Complex.neckExp_mem_closedBall hρ₀ hq.1)
  exact ((hu.contDiffAt (hU.mem_nhds hq')).differentiableAt one_ne_zero).hasFDerivAt

/-- For a field `G` of real-linear maps `ℂ → F` that is almost everywhere strongly measurable on
the closed disc of radius `ρ₀ > 0`, the map `q ↦ c(s) G(z)(-z w)` at `z = neckExp ρ₀ q` is almost
everywhere strongly measurable on the end, for every continuous weight `c` and every `w ∈ ℂ`. -/
theorem aestronglyMeasurable_smul_apply_comp_neckExp (hρ₀ : 0 < ρ₀) {G : ℂ → ℂ →L[ℝ] F}
    (hG : AEStronglyMeasurable G (volume.restrict (closedBall 0 ρ₀))) {c : ℝ → ℝ}
    (hc : Continuous c) (w : ℂ) :
    AEStronglyMeasurable (fun q ↦ c q.1 • G (Complex.neckExp ρ₀ q) (-Complex.neckExp ρ₀ q * w))
      cylinderEndMeasure :=
  (hc.comp continuous_fst).aestronglyMeasurable.smul
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hG.comp_quasiMeasurePreserving (quasiMeasurePreserving_neckExp hρ₀)).prodMk
        (by fun_prop : Continuous fun q : ℝ × ℝ ↦ -Complex.neckExp ρ₀ q * w).aestronglyMeasurable))

/-- If `u` has derivative `G z` at almost every point `z = neckExp ρ₀ q` of the end, then the
derivative of `u ∘ neckExp ρ₀` at almost every `q` of the end, in the direction `v = (v₁, v₂)`,
is `G z` applied to `-z (v₁ + 2π i v₂)`. -/
theorem fderiv_comp_neckExp_apply_ae_eq {G : ℂ → ℂ →L[ℝ] F}
    (huG : ∀ᵐ q ∂cylinderEndMeasure,
      HasFDerivAt u (G (Complex.neckExp ρ₀ q)) (Complex.neckExp ρ₀ q)) (v : ℝ × ℝ) :
    (fun q ↦ fderiv ℝ (u ∘ Complex.neckExp ρ₀) q v) =ᵐ[cylinderEndMeasure]
      fun q ↦ G (Complex.neckExp ρ₀ q)
        (-Complex.neckExp ρ₀ q * (v.1 + 2 * π * v.2 * Complex.I)) := by
  filter_upwards [huG] with q hq
  rw [Complex.fderiv_comp_neckExp_apply hq.differentiableAt, hq.fderiv]

/-- If `u` has derivative `G z` at almost every point `z = neckExp ρ₀ q` of the end, for a field
`G` that is almost everywhere strongly measurable on the closed disc of radius `ρ₀ > 0`, then the
derivatives of `u ∘ neckExp ρ₀` times a continuous weight of `s` are almost everywhere strongly
measurable on the end. -/
theorem aestronglyMeasurable_smul_fderiv_comp_neckExp (hρ₀ : 0 < ρ₀) {G : ℂ → ℂ →L[ℝ] F}
    (hG : AEStronglyMeasurable G (volume.restrict (closedBall 0 ρ₀)))
    (huG : ∀ᵐ q ∂cylinderEndMeasure,
      HasFDerivAt u (G (Complex.neckExp ρ₀ q)) (Complex.neckExp ρ₀ q))
    {c : ℝ → ℝ} (hc : Continuous c) (v : ℝ × ℝ) :
    AEStronglyMeasurable (fun q ↦ c q.1 • fderiv ℝ (u ∘ Complex.neckExp ρ₀) q v)
      cylinderEndMeasure := by
  refine (aestronglyMeasurable_smul_apply_comp_neckExp hρ₀ hG hc
    ((v.1 : ℂ) + 2 * π * v.2 * Complex.I)).congr ?_
  filter_upwards [fderiv_comp_neckExp_apply_ae_eq huG v] with q hq
  rw [hq]

/-- **The weighted pull-back of a derivative field is bounded by its norm on the disc.** Let
`0 < r < ∞`, `δ = 1 - 2 / r`, `ρ₀ > 0`, `w ∈ ℂ`, and `G` a field of real-linear maps `ℂ → F` that
is almost everywhere strongly measurable on the closed disc of radius `ρ₀` about `0`. Then the
`Lʳ` norm on the end of `q ↦ e^{δ s} G(z)(-z w)`, at `z = neckExp ρ₀ q`, is at most
`ρ₀ |w| (2π ρ₀²)^{-1/r}` times the `Lʳ` norm of `G` on the disc. -/
theorem eLpNorm_smul_apply_comp_neckExp_le (hρ₀ : 0 < ρ₀) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {G : ℂ → ℂ →L[ℝ] F} (hG : AEStronglyMeasurable G (volume.restrict (closedBall 0 ρ₀)))
    (w : ℂ) :
    eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
        G (Complex.neckExp ρ₀ q) (-Complex.neckExp ρ₀ q * w)) p cylinderEndMeasure ≤
      ENNReal.ofReal (ρ₀ * ‖w‖ / (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹) *
        eLpNorm G p (volume.restrict (closedBall 0 ρ₀)) := by
  have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  -- Move the norm on the disc to the end, then compare pointwise, with `‖z‖ = ρ₀ e^{-s}`.
  rw [eLpNorm_closedBall_eq_cylinderEndMeasure hρ₀ hp0 hp hG
    (hG.comp_quasiMeasurePreserving (quasiMeasurePreserving_neckExp hρ₀))]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aestronglyMeasurable_smul_apply_comp_neckExp hρ₀ hG
    (by fun_prop : Continuous fun s ↦ Real.exp ((1 - 2 / p.toReal) * s)) w) ?_ p
  refine Filter.Eventually.of_forall fun q ↦ ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (by positivity)]
  set L := G (Complex.neckExp ρ₀ q)
  calc Real.exp ((1 - 2 / p.toReal) * q.1) * ‖L (-Complex.neckExp ρ₀ q * w)‖
      ≤ Real.exp ((1 - 2 / p.toReal) * q.1) * (‖L‖ * (ρ₀ * Real.exp (-q.1) * ‖w‖)) := by
        gcongr
        refine (L.le_opNorm _).trans_eq ?_
        rw [norm_mul, norm_neg, Complex.norm_neckExp, abs_of_pos hρ₀]
    _ = ρ₀ * ‖w‖ / (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ *
        ((2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ * Real.exp (-2 * q.1 / p.toReal) * ‖L‖) := by
        rw [Real.exp_one_sub_two_div_mul hpr, Real.exp_neg]
        field_simp

/-- **The weighted derivatives on the end are bounded by a derivative field on the disc.** Let
`0 < r < ∞`, `δ = 1 - 2 / r`, `ρ₀ > 0`, and `G` a field of real-linear maps `ℂ → F` that is almost
everywhere strongly measurable on the closed disc of radius `ρ₀` about `0`, such that `u` has
derivative `G z` at almost every point `z = neckExp ρ₀ q` of the end. Then the `Lʳ` norm on the
end of `e^{δ s}` times the derivative of `ξ = u ∘ neckExp ρ₀` in the direction `v = (v₁, v₂)` is
at most `ρ₀ |v₁ + 2π i v₂| (2π ρ₀²)^{-1/r}` times the `Lʳ` norm of `G` on the disc. -/
theorem eLpNorm_smul_fderiv_comp_neckExp_le_of_hasFDerivAt (hρ₀ : 0 < ρ₀) (hp0 : p ≠ 0)
    (hp : p ≠ ∞) {G : ℂ → ℂ →L[ℝ] F}
    (hG : AEStronglyMeasurable G (volume.restrict (closedBall 0 ρ₀)))
    (huG : ∀ᵐ q ∂cylinderEndMeasure,
      HasFDerivAt u (G (Complex.neckExp ρ₀ q)) (Complex.neckExp ρ₀ q)) (v : ℝ × ℝ) :
    eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) • fderiv ℝ (u ∘ Complex.neckExp ρ₀) q v)
        p cylinderEndMeasure ≤
      ENNReal.ofReal (ρ₀ * ‖(v.1 + 2 * π * v.2 * Complex.I : ℂ)‖ /
          (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹) *
        eLpNorm G p (volume.restrict (closedBall 0 ρ₀)) := by
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_smul_apply_comp_neckExp_le hρ₀ hp0 hp hG _)
  filter_upwards [fderiv_comp_neckExp_apply_ae_eq huG v] with q hq
  rw [hq]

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
        eLpNorm (fderiv ℝ u) p (volume.restrict (closedBall 0 ρ₀)) :=
  eLpNorm_smul_fderiv_comp_neckExp_le_of_hasFDerivAt hρ₀ hp0 hp
    (((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub).aestronglyMeasurable
      measurableSet_closedBall)
    (ae_hasFDerivAt_fderiv_neckExp_of_contDiffOn hρ₀.le hU hsub hu) v

/-- **A derivative field on the disc is bounded by the weighted derivatives on the end.** Let
`1 ≤ r < ∞`, `δ = 1 - 2 / r`, `ρ₀ > 0`, and `G` a field of real-linear maps `ℂ → F` that is almost
everywhere strongly measurable on the closed disc of radius `ρ₀` about `0`, such that `u` has
derivative `G z` at almost every point `z = neckExp ρ₀ q` of the end. Then the `Lʳ` norm of `G`
on the disc is at most `(2π ρ₀²)^{1/r} / ρ₀` times the sum of the `Lʳ` norms on the end of
`e^{δ s} ∂s ξ` and `e^{δ s} ∂t ξ`, for `ξ = u ∘ neckExp ρ₀`. -/
theorem eLpNorm_le_smul_fderiv_comp_neckExp_of_hasFDerivAt (hρ₀ : 0 < ρ₀) (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {G : ℂ → ℂ →L[ℝ] F}
    (hG : AEStronglyMeasurable G (volume.restrict (closedBall 0 ρ₀)))
    (huG : ∀ᵐ q ∂cylinderEndMeasure,
      HasFDerivAt u (G (Complex.neckExp ρ₀ q)) (Complex.neckExp ρ₀ q)) :
    eLpNorm G p (volume.restrict (closedBall 0 ρ₀)) ≤
      ENNReal.ofReal ((2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ / ρ₀) *
        (eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
            fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (1, 0)) p cylinderEndMeasure +
          eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
            fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (0, 1)) p cylinderEndMeasure) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hc : Continuous fun s ↦ Real.exp ((1 - 2 / p.toReal) * s) := by fun_prop
  -- Bound `‖G z‖ ‖z‖` pointwise on the end by `‖∂s ξ‖ + ‖∂t ξ‖`, and split the norm of the
  -- weighted sum.
  refine (eLpNorm_closedBall_le_of_norm_mul_norm_neckExp_le hρ₀ hp0 hp hG
    (g := fun q ↦ ‖fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (1, 0)‖ +
      ‖fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (0, 1)‖) ?_).trans ?_
  · filter_upwards [huG] with q hq
    simpa only [hq.fderiv] using Complex.norm_fderiv_mul_norm_neckExp_le hq.differentiableAt
  · have hfun : (fun q : ℝ × ℝ ↦ Real.exp ((1 - 2 / p.toReal) * q.1) *
          (‖fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (1, 0)‖ +
            ‖fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (0, 1)‖)) =
        (fun q ↦ ‖Real.exp ((1 - 2 / p.toReal) * q.1) •
          fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (1, 0)‖) +
        fun q ↦ ‖Real.exp ((1 - 2 / p.toReal) * q.1) •
          fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (0, 1)‖ := by
      ext q
      rw [Pi.add_apply, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_add]
    rw [hfun]
    gcongr
    refine (eLpNorm_add_le hp1).trans_eq ?_
    rw [eLpNorm_norm _ (aestronglyMeasurable_smul_fderiv_comp_neckExp hρ₀ hG huG hc (1, 0)),
      eLpNorm_norm _ (aestronglyMeasurable_smul_fderiv_comp_neckExp hρ₀ hG huG hc (0, 1))]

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
            fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (0, 1)) p cylinderEndMeasure) :=
  eLpNorm_le_smul_fderiv_comp_neckExp_of_hasFDerivAt hρ₀ hp1 hp
    (((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub).aestronglyMeasurable
      measurableSet_closedBall)
    (ae_hasFDerivAt_fderiv_neckExp_of_contDiffOn hρ₀.le hU hsub hu)

end Bounds

section Anchored

variable {u : ℂ → F} {U : Set ℂ}

/-- **Hardy bound on the end for maps on a disc.** Let `δ > 0`, `1 ≤ r ≤ ∞`, `ρ₀ > 0` and `u` be
`C¹` on a neighbourhood of the closed disc of radius `ρ₀` about `0`. For `ξ = u ∘ neckExp ρ₀`,
the `Lʳ` norm on the end of `e^{δ s} (ξ - u 0)` is at most `δ⁻¹` times that of `e^{δ s} ∂s ξ`. -/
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

/-- For `2 < r < ∞`, the weight rate `1 - 2 / r` is positive. -/
private theorem one_sub_two_div_toReal_pos (hp2 : 2 < p) (hp : p ≠ ∞) : 0 < 1 - 2 / p.toReal := by
  have hp2' : 2 < p.toReal := by
    rw [← ENNReal.toReal_ofNat]
    exact ENNReal.toReal_strict_mono hp hp2
  rw [sub_pos, div_lt_one (by linarith)]
  exact hp2'

/-- **The anchored end norm is bounded by the norms on the disc, for a derivative field.** Let
`2 < r < ∞`, `δ = 1 - 2 / r`, `ρ₀ > 0`, and `G` a field of real-linear maps `ℂ → F` that is almost
everywhere strongly measurable on the closed disc of radius `ρ₀` about `0`, such that `u` has
derivative `G z` at almost every point `z = neckExp ρ₀ q` of the end. If `ξ = u ∘ neckExp ρ₀`
satisfies the Hardy bound on the end, that is, the `Lʳ` norm there of `e^{δ s} (ξ - u 0)` is at
most `δ⁻¹` times that of `e^{δ s} ∂s ξ`, then the anchored end norm of `ξ` with anchor value
`u 0` is at most `‖u 0‖` plus `(δ⁻¹ + 1 + 2π) ρ₀ (2π ρ₀²)^{-1/r}` times the `Lʳ` norm of `G` on
the disc. -/
theorem anchoredEndENorm_comp_neckExp_le_of_hasFDerivAt (hρ₀ : 0 < ρ₀) (hp2 : 2 < p)
    (hp : p ≠ ∞) {G : ℂ → ℂ →L[ℝ] F}
    (hG : AEStronglyMeasurable G (volume.restrict (closedBall 0 ρ₀)))
    (huG : ∀ᵐ q ∂cylinderEndMeasure,
      HasFDerivAt u (G (Complex.neckExp ρ₀ q)) (Complex.neckExp ρ₀ q))
    (hX : eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
        ((u ∘ Complex.neckExp ρ₀) q - u 0)) p cylinderEndMeasure ≤
      ENNReal.ofReal (1 - 2 / p.toReal)⁻¹ * eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
        fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (1, 0)) p cylinderEndMeasure) :
    anchoredEndENorm p (1 - 2 / p.toReal) (u 0) (u ∘ Complex.neckExp ρ₀) ≤
      ‖u 0‖ₑ + ENNReal.ofReal (((1 - 2 / p.toReal)⁻¹ + 1 + 2 * π) * ρ₀ /
          (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹) *
        eLpNorm G p (volume.restrict (closedBall 0 ρ₀)) := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp2).ne'
  have hδ := one_sub_two_div_toReal_pos hp2 hp
  set A := ρ₀ / (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ with hAdef
  have hA : 0 ≤ A := by positivity
  have hs := eLpNorm_smul_fderiv_comp_neckExp_le_of_hasFDerivAt hρ₀ hp0 hp hG huG (1, 0)
  have ht := eLpNorm_smul_fderiv_comp_neckExp_le_of_hasFDerivAt hρ₀ hp0 hp hG huG (0, 1)
  have hc₁ : ‖((((1, 0) : ℝ × ℝ).1 : ℂ) + 2 * π * (((1, 0) : ℝ × ℝ).2 : ℂ) * Complex.I)‖ = 1 := by
    simp
  have hc₂ : ‖((((0, 1) : ℝ × ℝ).1 : ℂ) + 2 * π * (((0, 1) : ℝ × ℝ).2 : ℂ) * Complex.I)‖ =
      2 * π := by
    simp [abs_of_pos pi_pos]
  rw [hc₁, mul_one] at hs
  rw [hc₂] at ht
  simp only [anchoredEndENorm_def, weightedJetENorm_def]
  set D := eLpNorm G p (volume.restrict (closedBall 0 ρ₀))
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

/-- **The anchored end norm is bounded by the norms on the disc.** Let `2 < r < ∞`,
`δ = 1 - 2 / r`, `ρ₀ > 0`, and `u` be `C¹` on a neighbourhood of the closed disc of radius `ρ₀`
about `0`. Then the anchored end norm of `ξ = u ∘ neckExp ρ₀` with anchor value `u 0` is at most
`‖u 0‖` plus `(δ⁻¹ + 1 + 2π) ρ₀ (2π ρ₀²)^{-1/r}` times the `Lʳ` norm of `fderiv ℝ u` on the
disc. -/
theorem anchoredEndENorm_comp_neckExp_le (hρ₀ : 0 < ρ₀) (hp2 : 2 < p) (hp : p ≠ ∞)
    (hU : IsOpen U) (hsub : closedBall 0 ρ₀ ⊆ U) (hu : ContDiffOn ℝ 1 u U) :
    anchoredEndENorm p (1 - 2 / p.toReal) (u 0) (u ∘ Complex.neckExp ρ₀) ≤
      ‖u 0‖ₑ + ENNReal.ofReal (((1 - 2 / p.toReal)⁻¹ + 1 + 2 * π) * ρ₀ /
          (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹) *
        eLpNorm (fderiv ℝ u) p (volume.restrict (closedBall 0 ρ₀)) :=
  anchoredEndENorm_comp_neckExp_le_of_hasFDerivAt hρ₀ hp2 hp
    (((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub).aestronglyMeasurable
      measurableSet_closedBall)
    (ae_hasFDerivAt_fderiv_neckExp_of_contDiffOn hρ₀.le hU hsub hu)
    (eLpNorm_exp_mul_smul_comp_neckExp_sub_le hρ₀ (one_sub_two_div_toReal_pos hp2 hp)
      (one_le_two.trans hp2.le) hU hsub hu)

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


/-- **The `W^{1,r}` norm on the disc is bounded by the anchored end norm, for a derivative
field.** Let `1 ≤ r < ∞`, `δ = 1 - 2 / r`, `ρ₀ > 0`, `u` continuous on the closed disc of radius
`ρ₀` about `0`, and `G` a field of real-linear maps `ℂ → F` that is almost everywhere strongly
measurable on the disc, such that `u` has derivative `G z` at almost every point
`z = neckExp ρ₀ q` of the end. Then the sum of the `Lʳ` norms of `u` and of `G` on the disc is at
most `(2π ρ₀²)^{1/r} (1 + ρ₀⁻¹)` times the anchored end norm of `ξ = u ∘ neckExp ρ₀` with anchor
value `u 0`. -/
theorem eLpNorm_add_eLpNorm_le_anchoredEndENorm_of_hasFDerivAt (hρ₀ : 0 < ρ₀) (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) (hu : ContinuousOn u (closedBall 0 ρ₀)) {G : ℂ → ℂ →L[ℝ] F}
    (hG : AEStronglyMeasurable G (volume.restrict (closedBall 0 ρ₀)))
    (huG : ∀ᵐ q ∂cylinderEndMeasure,
      HasFDerivAt u (G (Complex.neckExp ρ₀ q)) (Complex.neckExp ρ₀ q)) :
    eLpNorm u p (volume.restrict (closedBall 0 ρ₀)) +
        eLpNorm G p (volume.restrict (closedBall 0 ρ₀)) ≤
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
    eLpNorm_sub_le_exp_mul_smul_comp_neckExp_sub hρ₀ hp0 hp hu
  have hsplit : eLpNorm u p (volume.restrict (closedBall 0 ρ₀)) ≤
      eLpNorm (fun z ↦ u z - u 0) p (volume.restrict (closedBall 0 ρ₀)) +
        eLpNorm (fun _ : ℂ ↦ u 0) p (volume.restrict (closedBall 0 ρ₀)) :=
    calc eLpNorm u p (volume.restrict (closedBall 0 ρ₀))
        = eLpNorm ((fun z ↦ u z - u 0) + fun _ ↦ u 0) p (volume.restrict (closedBall 0 ρ₀)) := by
          congr 1
          ext z
          simp
      _ ≤ _ := eLpNorm_add_le hp1
  have hD := eLpNorm_le_smul_fderiv_comp_neckExp_of_hasFDerivAt hρ₀ hp1 hp hG huG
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
        anchoredEndENorm p (1 - 2 / p.toReal) (u 0) (u ∘ Complex.neckExp ρ₀) :=
  eLpNorm_add_eLpNorm_le_anchoredEndENorm_of_hasFDerivAt hρ₀ hp1 hp (hu.continuousOn.mono hsub)
    (((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub).aestronglyMeasurable
      measurableSet_closedBall)
    (ae_hasFDerivAt_fderiv_neckExp_of_contDiffOn hρ₀.le hU hsub hu)

/-- **Sobolev maps on a disc are differentiable almost everywhere along the end.** Let `2 < r`,
`ρ₀ > 0`, and `u` be continuous on the open disc of radius `ρ₀` about `0`, with a weak derivative
`D` there that lies locally in `Lʳ`. Then `u` has derivative `D z` at almost every point
`z = neckExp ρ₀ q` of the end. -/
theorem ae_hasFDerivAt_neckExp_of_hasWeakFDerivOn (hρ₀ : 0 < ρ₀) (hp2 : 2 < p)
    {D : ℂ → ℂ →L[ℝ] F} (hu : ContinuousOn u (ball 0 ρ₀))
    (hD : TauCeti.HasWeakFDerivOn volume ⟨ball 0 ρ₀, isOpen_ball⟩ u D)
    (hDp : TauCeti.MemLpLoc p (ball 0 ρ₀) D volume) :
    ∀ᵐ q ∂cylinderEndMeasure,
      HasFDerivAt u (D (Complex.neckExp ρ₀ q)) (Complex.neckExp ρ₀ q) := by
  refine (quasiMeasurePreserving_neckExp hρ₀).ae (p := fun z ↦ HasFDerivAt u (D z) z) ?_
  rw [Measure.restrict_closedBall_eq_restrict_ball]
  exact hD.ae_hasFDerivAt (p := p) (by rw [Complex.finrank_real_complex]; exact_mod_cast hp2)
    hDp hu

/-- Under the hypotheses of `SymplecticGeometry.ae_hasFDerivAt_neckExp_of_hasWeakFDerivOn`, the
map `u ∘ neckExp ρ₀` read on the end is differentiable at almost every point of the end. -/
theorem ae_differentiableAt_comp_neckExp_of_hasWeakFDerivOn (hρ₀ : 0 < ρ₀) (hp2 : 2 < p)
    {D : ℂ → ℂ →L[ℝ] F} (hu : ContinuousOn u (ball 0 ρ₀))
    (hD : TauCeti.HasWeakFDerivOn volume ⟨ball 0 ρ₀, isOpen_ball⟩ u D)
    (hDp : TauCeti.MemLpLoc p (ball 0 ρ₀) D volume) :
    ∀ᵐ q ∂cylinderEndMeasure, DifferentiableAt ℝ (u ∘ Complex.neckExp ρ₀) q := by
  filter_upwards [ae_hasFDerivAt_neckExp_of_hasWeakFDerivOn hρ₀ hp2 hu hD hDp] with q hq
  exact (hq.comp q (Complex.hasFDerivAt_neckExp ρ₀ q)).differentiableAt

/-- **Hardy bound on the end for Sobolev maps on a disc.** Let `2 < r < ∞`, `δ = 1 - 2 / r`,
`ρ₀ > 0`, and `u` be continuous on the closed disc of radius `ρ₀` about `0`, with a weak derivative
`D` on the open disc that lies in `Lʳ` there. For `ξ = u ∘ neckExp ρ₀`, the `Lʳ` norm on the end of
`e^{δ s} (ξ - u 0)` is at most `δ⁻¹` times that of `e^{δ s} ∂s ξ`. -/
theorem eLpNorm_exp_mul_smul_comp_neckExp_sub_le_of_hasWeakFDerivOn (hρ₀ : 0 < ρ₀) (hp2 : 2 < p)
    (hp : p ≠ ∞) {D : ℂ → ℂ →L[ℝ] F} (hu : ContinuousOn u (closedBall 0 ρ₀))
    (hD : TauCeti.HasWeakFDerivOn volume ⟨ball 0 ρ₀, isOpen_ball⟩ u D)
    (hDp : MemLp D p (volume.restrict (ball 0 ρ₀))) :
    eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) • ((u ∘ Complex.neckExp ρ₀) q - u 0)) p
        cylinderEndMeasure ≤
      ENNReal.ofReal (1 - 2 / p.toReal)⁻¹ * eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
        fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (1, 0)) p cylinderEndMeasure := by
  have hδ := one_sub_two_div_toReal_pos hp2 hp
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp2).ne'
  have hp1 : 1 ≤ p := one_le_two.trans hp2.le
  -- Approximate `u` by smooth maps `v n`, uniformly on the disc and with derivatives tending to
  -- `D` in `Lʳ` there. Apply the `C¹` bound to each `v n`, and pass to the limit: by Fatou on the
  -- left, and on the right by the bound of the weighted derivatives by the derivative field.
  obtain ⟨v, hv, hvu, hvD⟩ := hD.exists_seq_contDiff_tendsto_closedBall hρ₀ hu hDp hp
  have hDm : AEStronglyMeasurable D (volume.restrict (closedBall 0 ρ₀)) := by
    rw [Measure.restrict_closedBall_eq_restrict_ball]
    exact hDp.aestronglyMeasurable
  have huD := ae_hasFDerivAt_neckExp_of_hasWeakFDerivOn hρ₀ hp2 (hu.mono ball_subset_closedBall) hD
    hDp.memLpLoc
  have hc : Continuous fun s ↦ Real.exp ((1 - 2 / p.toReal) * s) := by fun_prop
  set c : ℂ := (((1, 0) : ℝ × ℝ).1 : ℂ) + 2 * π * (((1, 0) : ℝ × ℝ).2 : ℂ) * Complex.I
  set A := ρ₀ * ‖c‖ / (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹
  set Y := eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
    fderiv ℝ (u ∘ Complex.neckExp ρ₀) q (1, 0)) p cylinderEndMeasure
  set ε := fun n ↦ eLpNorm (fun z ↦ fderiv ℝ (v n) z - D z) p (volume.restrict (closedBall 0 ρ₀))
  have hY (n : ℕ) : eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
      fderiv ℝ (v n ∘ Complex.neckExp ρ₀) q (1, 0)) p cylinderEndMeasure ≤
      Y + ENNReal.ofReal A * ε n := by
    have hGn : AEStronglyMeasurable (fun z ↦ fderiv ℝ (v n) z - D z)
        (volume.restrict (closedBall 0 ρ₀)) :=
      ((hv n).continuous_fderiv (by simp)).aestronglyMeasurable.sub hDm
    calc _ = eLpNorm ((fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
            D (Complex.neckExp ρ₀ q) (-Complex.neckExp ρ₀ q * c)) +
          fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
            (fderiv ℝ (v n) (Complex.neckExp ρ₀ q) - D (Complex.neckExp ρ₀ q))
              (-Complex.neckExp ρ₀ q * c)) p cylinderEndMeasure := by
          congr 1
          ext q
          rw [Pi.add_apply, Complex.fderiv_comp_neckExp_apply
            (((hv n).differentiable (by simp)).differentiableAt)]
          simp [c]
      _ ≤ _ := eLpNorm_add_le hp1
      _ ≤ Y + ENNReal.ofReal A * ε n := by
          gcongr
          · refine (eLpNorm_congr_ae ?_).le
            filter_upwards [fderiv_comp_neckExp_apply_ae_eq huD (1, 0)] with q hq
            rw [hq]
          · exact eLpNorm_smul_apply_comp_neckExp_le hρ₀ hp0 hp hGn c
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
      ((v n ∘ Complex.neckExp ρ₀) q - v n 0)) cylinderEndMeasure :=
    ((hc.comp continuous_fst).smul (((hv n).continuous.comp
      (Complex.continuous_neckExp ρ₀)).sub continuous_const)).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
      ((u ∘ Complex.neckExp ρ₀) q - u 0)) cylinderEndMeasure :=
    (hc.comp continuous_fst).aestronglyMeasurable.smul
      (aestronglyMeasurable_comp_neckExp hρ₀.le (hu.sub continuousOn_const))
  have hlim : ∀ᵐ q ∂cylinderEndMeasure, Filter.Tendsto
      (fun n ↦ Real.exp ((1 - 2 / p.toReal) * q.1) • ((v n ∘ Complex.neckExp ρ₀) q - v n 0))
      Filter.atTop
      (nhds (Real.exp ((1 - 2 / p.toReal) * q.1) • ((u ∘ Complex.neckExp ρ₀) q - u 0))) := by
    rw [cylinderEndMeasure_def]
    refine (ae_restrict_iff' (measurableSet_Ici.prod measurableSet_Icc)).2
      (Filter.Eventually.of_forall fun q hq ↦ ?_)
    exact ((hvu.tendsto_at (Complex.neckExp_mem_closedBall hρ₀.le hq.1)).sub
      (hvu.tendsto_at (mem_closedBall_self hρ₀.le))).const_smul _
  have hlimY : Filter.Tendsto
      (fun n ↦ ENNReal.ofReal (1 - 2 / p.toReal)⁻¹ * (Y + ENNReal.ofReal A * ε n)) Filter.atTop
      (nhds (ENNReal.ofReal (1 - 2 / p.toReal)⁻¹ * Y)) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add
      (ENNReal.Tendsto.const_mul hvD (Or.inr ENNReal.ofReal_ne_top)))
      (Or.inr ENNReal.ofReal_ne_top)
  calc _ ≤ Filter.atTop.liminf fun n ↦ eLpNorm (fun q ↦ Real.exp ((1 - 2 / p.toReal) * q.1) •
        ((v n ∘ Complex.neckExp ρ₀) q - v n 0)) p cylinderEndMeasure :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _ hmeas' hlim
    _ ≤ Filter.atTop.liminf fun n ↦
        ENNReal.ofReal (1 - 2 / p.toReal)⁻¹ * (Y + ENNReal.ofReal A * ε n) :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n ↦
          (eLpNorm_exp_mul_smul_comp_neckExp_sub_le hρ₀ hδ hp1 isOpen_univ (subset_univ _)
            ((hv n).of_le (by simp)).contDiffOn).trans (mul_le_mul' le_rfl (hY n)))
    _ = _ := hlimY.liminf_eq

/-- **The anchored end norm is bounded by the norms on the disc, for Sobolev maps.** Let
`2 < r < ∞`, `δ = 1 - 2 / r`, `ρ₀ > 0`, and `u` be continuous on the closed disc of radius `ρ₀`
about `0`, with a weak derivative `D` on the open disc that lies in `Lʳ` there. Then the anchored
end norm of `ξ = u ∘ neckExp ρ₀` with anchor value `u 0` is at most `‖u 0‖` plus
`(δ⁻¹ + 1 + 2π) ρ₀ (2π ρ₀²)^{-1/r}` times the `Lʳ` norm of `D` on the disc. -/
theorem anchoredEndENorm_comp_neckExp_le_of_hasWeakFDerivOn (hρ₀ : 0 < ρ₀) (hp2 : 2 < p)
    (hp : p ≠ ∞) {D : ℂ → ℂ →L[ℝ] F} (hu : ContinuousOn u (closedBall 0 ρ₀))
    (hD : TauCeti.HasWeakFDerivOn volume ⟨ball 0 ρ₀, isOpen_ball⟩ u D)
    (hDp : MemLp D p (volume.restrict (ball 0 ρ₀))) :
    anchoredEndENorm p (1 - 2 / p.toReal) (u 0) (u ∘ Complex.neckExp ρ₀) ≤
      ‖u 0‖ₑ + ENNReal.ofReal (((1 - 2 / p.toReal)⁻¹ + 1 + 2 * π) * ρ₀ /
          (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹) *
        eLpNorm D p (volume.restrict (closedBall 0 ρ₀)) :=
  anchoredEndENorm_comp_neckExp_le_of_hasFDerivAt hρ₀ hp2 hp
    (by rw [Measure.restrict_closedBall_eq_restrict_ball]; exact hDp.aestronglyMeasurable)
    (ae_hasFDerivAt_neckExp_of_hasWeakFDerivOn hρ₀ hp2 (hu.mono ball_subset_closedBall) hD
      hDp.memLpLoc)
    (eLpNorm_exp_mul_smul_comp_neckExp_sub_le_of_hasWeakFDerivOn hρ₀ hp2 hp hu hD hDp)

/-- **The anchored end norm is bounded by a common bound on the disc, for Sobolev maps.** Let
`2 < r < ∞`, `δ = 1 - 2 / r`, `ρ₀ > 0`, and `C < ∞`. Then there is `C' < ∞` such that, for every
`u` continuous on the closed disc of radius `ρ₀` about `0`, with a weak derivative `D` on the open
disc that lies in `Lʳ` there, and every `N` that bounds both `‖u 0‖` and the `Lʳ` norm of `D` on
the disc up to the factor `C`, the anchored end norm of `ξ = u ∘ neckExp ρ₀` with anchor value
`u 0` is at most `C' N`. This is `anchoredEndENorm_comp_neckExp_le_of_hasWeakFDerivOn` with its
constant hidden; `C'` depends only on `r`, `ρ₀` and `C`. -/
theorem exists_anchoredEndENorm_comp_neckExp_le_of_hasWeakFDerivOn (hρ₀ : 0 < ρ₀)
    (hp2 : 2 < p) (hp : p ≠ ∞) {C : ℝ≥0∞} (hC : C ≠ ∞) :
    ∃ C' : ℝ≥0∞, C' ≠ ∞ ∧ ∀ (u : ℂ → F) (D : ℂ → ℂ →L[ℝ] F) (N : ℝ≥0∞),
      ContinuousOn u (closedBall 0 ρ₀) →
      TauCeti.HasWeakFDerivOn volume ⟨ball 0 ρ₀, isOpen_ball⟩ u D →
      MemLp D p (volume.restrict (ball 0 ρ₀)) → ‖u 0‖ₑ ≤ C * N →
      eLpNorm D p (volume.restrict (ball 0 ρ₀)) ≤ C * N →
      anchoredEndENorm p (1 - 2 / p.toReal) (u 0) (u ∘ Complex.neckExp ρ₀) ≤ C' * N := by
  set K := ENNReal.ofReal (((1 - 2 / p.toReal)⁻¹ + 1 + 2 * π) * ρ₀ /
    (2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹)
  refine ⟨(1 + K) * C, by finiteness, fun u D N hu hD hDp h0 hDN ↦ ?_⟩
  calc _ ≤ ‖u 0‖ₑ + K * eLpNorm D p (volume.restrict (closedBall 0 ρ₀)) :=
        anchoredEndENorm_comp_neckExp_le_of_hasWeakFDerivOn hρ₀ hp2 hp hu hD hDp
    _ ≤ C * N + K * (C * N) := by
        rw [Measure.restrict_closedBall_eq_restrict_ball]
        gcongr
    _ = (1 + K) * C * N := by ring

/-- **The `W^{1,r}` norm on the disc is bounded by the anchored end norm, for Sobolev maps.** Let
`2 < r < ∞`, `δ = 1 - 2 / r`, `ρ₀ > 0`, and `u` be continuous on the closed disc of radius `ρ₀`
about `0`, with a weak derivative `D` on the open disc that lies in `Lʳ` there. Then the sum of the
`Lʳ` norms of `u` and of `D` on the disc is at most `(2π ρ₀²)^{1/r} (1 + ρ₀⁻¹)` times the anchored
end norm of `ξ = u ∘ neckExp ρ₀` with anchor value `u 0`. -/
theorem eLpNorm_add_eLpNorm_le_anchoredEndENorm_of_hasWeakFDerivOn (hρ₀ : 0 < ρ₀) (hp2 : 2 < p)
    (hp : p ≠ ∞) {D : ℂ → ℂ →L[ℝ] F} (hu : ContinuousOn u (closedBall 0 ρ₀))
    (hD : TauCeti.HasWeakFDerivOn volume ⟨ball 0 ρ₀, isOpen_ball⟩ u D)
    (hDp : MemLp D p (volume.restrict (ball 0 ρ₀))) :
    eLpNorm u p (volume.restrict (closedBall 0 ρ₀)) +
        eLpNorm D p (volume.restrict (closedBall 0 ρ₀)) ≤
      ENNReal.ofReal ((2 * π * ρ₀ ^ 2) ^ p.toReal⁻¹ * (1 + ρ₀⁻¹)) *
        anchoredEndENorm p (1 - 2 / p.toReal) (u 0) (u ∘ Complex.neckExp ρ₀) :=
  eLpNorm_add_eLpNorm_le_anchoredEndENorm_of_hasFDerivAt hρ₀ (one_le_two.trans hp2.le) hp hu
    (by rw [Measure.restrict_closedBall_eq_restrict_ball]; exact hDp.aestronglyMeasurable)
    (ae_hasFDerivAt_neckExp_of_hasWeakFDerivOn hρ₀ hp2 (hu.mono ball_subset_closedBall) hD
      hDp.memLpLoc)

/-- **Sobolev maps on a disc give elements of the anchored end space.** Let `2 < r < ∞`,
`ρ₀ > 0`, and `u` be continuous on the closed disc of radius `ρ₀` about `0`, with a weak
derivative `D` on the open disc that lies in `Lʳ` there. Then the pair of the anchor value `u 0`
and the map `u` read in the neck coordinates clamped to `s ≥ 0`, which is `u ∘ neckExp ρ₀` on the
half-plane `s ≥ 0` (`SymplecticGeometry.eqOn_comp_neckExp_max`), lies in
`SymplecticGeometry.anchoredEndSpace F r (1 - 2 / r)`. The clamp makes the map continuous on all of
`ℝ × ℝ` (`SymplecticGeometry.continuous_comp_neckExp_max`), which `u ∘ neckExp ρ₀` need not be,
since `u` is only known on the disc. -/
theorem mem_anchoredEndSpace_comp_neckExp_max_of_hasWeakFDerivOn [Fact (1 ≤ p)] (hρ₀ : 0 < ρ₀)
    (hp2 : 2 < p) (hp : p ≠ ∞) {D : ℂ → ℂ →L[ℝ] F} (hu : ContinuousOn u (closedBall 0 ρ₀))
    (hD : TauCeti.HasWeakFDerivOn volume ⟨ball 0 ρ₀, isOpen_ball⟩ u D)
    (hDp : MemLp D p (volume.restrict (ball 0 ρ₀))) :
    (u 0, u ∘ fun q : ℝ × ℝ ↦ Complex.neckExp ρ₀ (max q.1 0, q.2)) ∈
      anchoredEndSpace F p (1 - 2 / p.toReal) := by
  have h : EqOn (u ∘ fun q : ℝ × ℝ ↦ Complex.neckExp ρ₀ (max q.1 0, q.2))
      (u ∘ Complex.neckExp ρ₀) {q | 0 < q.1} := fun q hq ↦
    eqOn_comp_neckExp_max u (show 0 ≤ q.1 from le_of_lt hq)
  refine mem_anchoredEndSpace_iff.2 ⟨continuous_comp_neckExp_max hρ₀.le hu,
    (ae_cylinderEndMeasure_differentiableAt_congr_of_eqOn h).2
      (ae_differentiableAt_comp_neckExp_of_hasWeakFDerivOn hρ₀ hp2
        (hu.mono ball_subset_closedBall) hD hDp.memLpLoc), ?_⟩
  rw [anchoredEndENorm_congr_of_eqOn _ h]
  refine ((anchoredEndENorm_comp_neckExp_le_of_hasWeakFDerivOn hρ₀ hp2 hp hu hD hDp).trans_lt
    (ENNReal.add_lt_top.2 ⟨eNorm_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩)).ne
  rw [Measure.restrict_closedBall_eq_restrict_ball]
  exact hDp.eLpNorm_lt_top

end Anchored

end SymplecticGeometry
