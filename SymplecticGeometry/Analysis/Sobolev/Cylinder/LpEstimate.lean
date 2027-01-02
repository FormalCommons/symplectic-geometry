/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Analysis.Complex.Wirtinger.Regularity
import TauCeti.Analysis.Complex.Wirtinger.Weak
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Rectangle

/-!
# The local `Lᵖ` estimate on windows of the cylinder

This file is a part of Tau Ceti's file `TauCeti/Analysis/Sobolev/Cylinder/LpEstimate.lean`, as of
the commit `9417c6f053` of Tau Ceti, from which it was copied. It contains four steps of the
proof of Tau Ceti's `W^{1,p}` estimate on the cylinder
`TauCeti.CylinderSobolev.exists_eLpNorm_jet_le_mul_eLpNorm_of_two_lt`, and not that theorem, which
the library takes from Tau Ceti:

* `TauCeti.CylinderSobolev.exists_setLIntegral_rpow_le_conjWirtingerDeriv`: the interior
  estimate for `\bar∂` on a fixed rectangle of `ℂ`, in integral form;
* `TauCeti.CylinderSobolev.norm_jet_le_of_fderiv_apply`: a pointwise bound on the jet by a
  real-linear map that reads the partial derivatives;
* `TauCeti.CylinderSobolev.exists_setLIntegral_jet_le`: the local `Lᵖ` estimate on the windows
  `[c - 1, c + 1] × [0, 1]` of the cylinder, for `C¹` sections of period one in `t`;
* `TauCeti.CylinderSobolev.setLIntegral_window_jet_le`: the same estimate for the operator
  `∂ₛξ + i ∂ₜξ + B ξ` with a bounded term `B` of order zero, on the windows
  `(c - 1, c + 1) × [0, 1]`.

They are stated under their Tau Ceti names and namespace, with Tau Ceti's statements, proofs and
docstrings. The one change is that they are public, where Tau Ceti's are `private`, since
`SymplecticGeometry/Analysis/Sobolev/Cylinder/LocalEstimate.lean` uses the last two.
Tau Ceti's file is cut to these declarations, its imports to those they need, and the names it
opens from `TauCeti.StripSobolev` to `jet`, `jet_apply` and `continuous_jet`. Since Tau Ceti keeps
these declarations `private`, a move of Tau Ceti past this commit keeps this file: it can be
deleted only once Tau Ceti makes them public.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix B (the Calderón–Zygmund inequality, interior
  elliptic estimates and the Sobolev embedding).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm theory of operators `∂s + J ∂t + S` on the
  cylinder in `W^{1,p}`.
-/

public section

open Complex Function Metric MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

open StripSobolev (jet jet_apply continuous_jet)
open SymplecticGeometry.CylinderSobolev (windowRectangle coe_windowRectangle
  Icc_reProdIm_Icc_subset_windowRectangle)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The interior estimate on a rectangle of `ℂ`.** For `1 < p < ∞` there is a constant `A` such
that every `C¹` map `u : ℂ → F` satisfies `∫_K ‖u‖ᵖ + ∫_K ‖Du‖ᵖ ≤ A (∫_Ω ‖\bar∂u‖ᵖ + ∫_Ω ‖u‖ᵖ)` for
the rectangles `K = [-1, 1] × [0, 1]` and `Ω = (-2, 2) × (-1, 2)`: the interior Calderón–Zygmund
estimate `TauCeti.exists_eLpNorm_le_of_hasWeakConjWirtingerDerivOn` in integral form. -/
theorem exists_setLIntegral_rpow_le_conjWirtingerDeriv {p : ℝ≥0} (hp : 1 < p) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ u : ℂ → F, ContDiff ℝ 1 u →
      (∫⁻ w in Icc (-1) 1 ×ℂ Icc 0 1, ‖u w‖ₑ ^ (p : ℝ)) +
          ∫⁻ w in Icc (-1) 1 ×ℂ Icc 0 1, ‖fderiv ℝ u w‖ₑ ^ (p : ℝ) ≤
        A * ((∫⁻ w in Ioo (-2) 2 ×ℂ Ioo (-1) 2, ‖conjWirtingerDeriv u w 1‖ₑ ^ (p : ℝ)) +
          ∫⁻ w in Ioo (-2) 2 ×ℂ Ioo (-1) 2, ‖u w‖ₑ ^ (p : ℝ)) := by
  have hq : (1 : ℝ) ≤ p := by exact_mod_cast hp.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set Ω := windowRectangle
  set K : Set ℂ := Icc (-1) 1 ×ℂ Icc 0 1
  have hKΩ : K ⊆ Ω := Icc_reProdIm_Icc_subset_windowRectangle
  obtain ⟨Ω', -, -, hΩ', C, hC⟩ := exists_eLpNorm_le_of_hasWeakConjWirtingerDerivOn (F := F)
    (p := (p : ℝ≥0∞)) (by exact_mod_cast hp) ENNReal.coe_ne_top
    (isCompact_Icc.reProdIm isCompact_Icc) hKΩ
  have h2 : (2 : ℝ≥0∞) ^ ((p : ℝ) - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  refine ⟨1 + (C : ℝ≥0∞) ^ (p : ℝ) * 2 ^ ((p : ℝ) - 1), ENNReal.add_ne_top.2 ⟨by simp,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) h2⟩,
    fun u hu ↦ ?_⟩
  have hDu : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hfc : Continuous fun w ↦ conjWirtingerDeriv u w 1 := by
    simp only [conjWirtingerDeriv_apply, smul_eq_mul, mul_one]
    fun_prop
  have hest := hC u _ (fderiv ℝ u) hu.continuous.memLpLoc hfc.memLpLoc
    (hasWeakConjWirtingerDerivOn_of_contDiffOn hu.contDiffOn)
    (hasWeakFDerivOn_of_differentiableOn (hDu.continuousOn.locallyIntegrableOn
      Ω.isOpen.measurableSet) fun w _ ↦ (hu.differentiable one_ne_zero) w)
  set X := ∫⁻ w in Ioo (-2) 2 ×ℂ Ioo (-1) 2, ‖conjWirtingerDeriv u w 1‖ₑ ^ (p : ℝ)
  set Y := ∫⁻ w in Ioo (-2) 2 ×ℂ Ioo (-1) 2, ‖u w‖ₑ ^ (p : ℝ)
  -- The derivative of `u` on `K`, by the interior estimate.
  have hX : eLpNorm (fun w ↦ conjWirtingerDeriv u w 1) p (volume.restrict Ω) ^ (p : ℝ) = X := by
    rw [coe_windowRectangle]
    exact eLpNorm_nnreal_pow_eq_lintegral hp0 hfc.aestronglyMeasurable
  have hY : eLpNorm u p (volume.restrict Ω) ^ (p : ℝ) = Y := by
    rw [coe_windowRectangle]
    exact eLpNorm_nnreal_pow_eq_lintegral hp0 hu.continuous.aestronglyMeasurable
  have hmono {g : ℂ → F} : eLpNorm g p (volume.restrict Ω') ≤ eLpNorm g p (volume.restrict Ω) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono (subset_closure.trans hΩ') le_rfl)
  have hDuK : ∫⁻ w in K, ‖fderiv ℝ u w‖ₑ ^ (p : ℝ) ≤
      (C : ℝ≥0∞) ^ (p : ℝ) * 2 ^ ((p : ℝ) - 1) * (X + Y) := by
    rw [← eLpNorm_nnreal_pow_eq_lintegral hp0 hDu.aestronglyMeasurable, ← hX, ← hY]
    calc eLpNorm (fderiv ℝ u) p (volume.restrict K) ^ (p : ℝ)
        ≤ ((C : ℝ≥0∞) * (eLpNorm (fun w ↦ conjWirtingerDeriv u w 1) p (volume.restrict Ω) +
            eLpNorm u p (volume.restrict Ω))) ^ (p : ℝ) :=
          ENNReal.rpow_le_rpow (hest.trans (mul_le_mul_right (add_le_add hmono hmono) _))
            (by linarith)
      _ ≤ _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_assoc]
          gcongr
          exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
  calc (∫⁻ w in K, ‖u w‖ₑ ^ (p : ℝ)) + ∫⁻ w in K, ‖fderiv ℝ u w‖ₑ ^ (p : ℝ)
      ≤ Y + (C : ℝ≥0∞) ^ (p : ℝ) * 2 ^ ((p : ℝ) - 1) * (X + Y) :=
        add_le_add (lintegral_mono_set (hKΩ.trans_eq coe_windowRectangle)) hDuK
    _ ≤ (X + Y) + (C : ℝ≥0∞) ^ (p : ℝ) * 2 ^ ((p : ℝ) - 1) * (X + Y) := by
        gcongr; exact le_add_self
    _ = _ := by ring

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- If a real-linear map `D : ℂ → F` reads the partial derivatives of `ξ` at `z` along `1` and
`I`, then `‖jet ξ z‖ ≤ ‖ξ z‖ + ‖D‖`. -/
theorem norm_jet_le_of_fderiv_apply [NormedSpace ℝ F] {ξ : ℝ × ℝ → F} {z : ℝ × ℝ}
    {D : ℂ →L[ℝ] F} (h₁ : D 1 = fderiv ℝ ξ z (1, 0)) (h₂ : D I = fderiv ℝ ξ z (0, 1)) :
    ‖jet ξ z‖ ≤ ‖ξ z‖ + ‖D‖ :=
  StripSobolev.norm_jet_le_norm_add_of_le (by simpa [h₁] using D.le_opNorm 1)
    (by simpa [h₂] using D.le_opNorm I)

/-- **The local `Lᵖ` estimate on the cylinder.** For `1 < p < ∞` there is a constant `A` such
that every `C¹` section `ξ` of period one in `t` satisfies, on every window `[c - 1, c + 1]` of the
strip,

`∫_{[c - 1, c + 1] × [0, 1]} ‖jet ξ‖ᵖ ≤ A (∫_{(c - 2, c + 2) × [0, 1]} ‖∂s ξ + i ∂t ξ‖ᵖ +
  ∫_{(c - 2, c + 2) × [0, 1]} ‖ξ‖ᵖ)`.

This is the interior Calderón–Zygmund estimate for `\bar∂` on a fixed rectangle of `ℂ`, applied to
the translates of `ξ` and read on the strip through periodicity. -/
theorem exists_setLIntegral_jet_le {p : ℝ≥0} (hp : 1 < p) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ ξ : ℝ × ℝ → F, ContDiff ℝ 1 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ c : ℝ, ∫⁻ z in Icc (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ) ≤
        A * ((∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
            ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ₑ ^ (p : ℝ)) +
          ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ)) := by
  have hq : (1 : ℝ) ≤ p := by exact_mod_cast hp.le
  obtain ⟨A, hA, hAu⟩ := exists_setLIntegral_rpow_le_conjWirtingerDeriv (F := F) hp
  refine ⟨2 ^ ((p : ℝ) - 1) * A * 3, ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) hA) (by simp), fun ξ hξ hper c ↦ ?_⟩
  -- The translate `u` of `ξ`, read on `ℂ`.
  set u : ℂ → F := ξ ∘ translateChart c
  have hu : ContDiff ℝ 1 u := hξ.comp (contDiff_translateChart c)
  have hd₁ (w : ℂ) := fderiv_comp_translateChart_one ξ c w
  have hd₂ (w : ℂ) := fderiv_comp_translateChart_I ξ c w
  simp only [translateChart_apply] at hd₁ hd₂
  -- Pointwise, the jet of `ξ` is controlled by `u` and `Du`, and `\bar∂u` by `∂s ξ + i ∂t ξ`.
  have hjet (w : ℂ) : ‖jet ξ (w.re + c, w.im)‖ ≤ ‖u w‖ + ‖fderiv ℝ u w‖ := by
    rw [show u w = ξ (w.re + c, w.im) by simp [u]]
    exact norm_jet_le_of_fderiv_apply (hd₁ w) (hd₂ w)
  have hcr (w : ℂ) : ‖conjWirtingerDeriv u w 1‖ₑ ^ (p : ℝ) ≤
      ‖fderiv ℝ ξ (w.re + c, w.im) (1, 0) + I • fderiv ℝ ξ (w.re + c, w.im) (0, 1)‖ₑ ^ (p : ℝ) := by
    refine ENNReal.rpow_le_rpow ?_ (by linarith)
    rw [conjWirtingerDeriv_apply, smul_eq_mul, mul_one, hd₁ w, hd₂ w, eNorm_smul]
    exact mul_le_of_le_one_left zero_le (by simp [eNorm_eq_nnNorm])
  calc ∫⁻ z in Icc (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ)
      = ∫⁻ w in Icc (-1) 1 ×ℂ Icc 0 1, ‖jet ξ (w.re + c, w.im)‖ₑ ^ (p : ℝ) :=
        (setLIntegral_reProdIm_Icc_comp_add _ c).symm
    _ ≤ 2 ^ ((p : ℝ) - 1) * ((∫⁻ w in Icc (-1) 1 ×ℂ Icc 0 1, ‖u w‖ₑ ^ (p : ℝ)) +
          ∫⁻ w in Icc (-1) 1 ×ℂ Icc 0 1, ‖fderiv ℝ u w‖ₑ ^ (p : ℝ)) := by
        rw [← lintegral_add_left (hu.continuous.eNorm.measurable.pow_const _),
          ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))]
        exact lintegral_mono fun w ↦
          ENNReal.enorm_rpow_le_two_rpow_mul_add_of_norm_le_add (hjet w) hq
    _ ≤ 2 ^ ((p : ℝ) - 1) * (A * ((∫⁻ w in Ioo (-2) 2 ×ℂ Ioo (-1) 2,
          ‖conjWirtingerDeriv u w 1‖ₑ ^ (p : ℝ)) +
          ∫⁻ w in Ioo (-2) 2 ×ℂ Ioo (-1) 2, ‖u w‖ₑ ^ (p : ℝ))) := by gcongr; exact hAu u hu
    _ ≤ 2 ^ ((p : ℝ) - 1) * (A * (3 * (∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
            ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ₑ ^ (p : ℝ)) +
          3 * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ))) := by
        gcongr
        · refine (lintegral_mono hcr).trans (setLIntegral_reProdIm_Ioo_comp_add_le (g := fun z ↦
            ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ₑ ^ (p : ℝ)) (fun s t ↦ ?_) c)
          have h := jet_add_one_of_periodic hper s t
          simp only [jet_apply, Prod.mk.injEq] at h
          rw [h.2.1, h.2.2]
        · simp only [u, Function.comp_apply, translateChart_apply]
          exact setLIntegral_reProdIm_Ioo_comp_add_le (g := fun z ↦ ‖ξ z‖ₑ ^ (p : ℝ))
            (fun s t ↦ by rw [hper]) c
    _ = _ := by ring

omit [FiniteDimensional ℂ F] in
/-- **The local estimate with a zeroth-order term.** For `D ξ = ∂s ξ + i ∂t ξ + B ξ` with
`‖B‖ ≤ K`, the local estimate `TauCeti.CylinderSobolev.exists_setLIntegral_jet_le` bounds the
`Lᵖ` norm of the jet on the window of radius `1` by the `Lᵖ` norms of `D ξ` and of `ξ` on the window
of radius `2`. -/
theorem setLIntegral_window_jet_le {p : ℝ≥0} (hp : 1 < p)
    {M : ℝ × ℝ → F × F × F →L[ℝ] F} (hMc : Continuous M) {B : ℝ × ℝ → F →L[ℝ] F}
    (hM : ∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1) {K : ℝ≥0}
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K)
    {A : ℝ≥0∞} (hA : ∀ ξ : ℝ × ℝ → F, ContDiff ℝ 1 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ c : ℝ, ∫⁻ z in Icc (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ) ≤
        A * ((∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
            ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ₑ ^ (p : ℝ)) +
          ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ)))
    {ξ : ℝ × ℝ → F} (hξ : ContDiff ℝ 1 ξ) (hper : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (c : ℝ) :
    ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ) ≤
      A * (2 ^ ((p : ℝ) - 1) + (2 ^ ((p : ℝ) - 1) * (K : ℝ≥0∞) ^ (p : ℝ) + 1)) *
        ((∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖M z (jet ξ z)‖ₑ ^ (p : ℝ)) +
          ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ)) := by
  have hq : (1 : ℝ) ≤ p := by exact_mod_cast hp.le
  set a : ℝ≥0∞ := 2 ^ ((p : ℝ) - 1)
  set b : ℝ≥0∞ := a * (K : ℝ≥0∞) ^ (p : ℝ) + 1
  have hD : Continuous fun z ↦ M z (jet ξ z) := hMc.clm_apply (continuous_jet hξ)
  -- Pointwise, `∂s ξ + i ∂t ξ = D ξ - B ξ`.
  have hpt (z : ℝ × ℝ) (hz : z ∈ (univ : Set ℝ) ×ˢ Icc 0 1) :
      ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ₑ ^ (p : ℝ) ≤
      a * ‖M z (jet ξ z)‖ₑ ^ (p : ℝ) + a * (K : ℝ≥0∞) ^ (p : ℝ) * ‖ξ z‖ₑ ^ (p : ℝ) := by
    have hle : ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ ≤
        ‖M z (jet ξ z)‖ + ‖(K : ℝ) • ξ z‖ := by
      rw [hM, jet_apply, norm_smul, Real.norm_of_nonneg K.coe_nonneg]
      calc ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖
          = ‖(fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1) + B z (ξ z)) - B z (ξ z)‖ := by
            rw [add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact ((B z).le_opNorm _).trans (by gcongr; exact hBK z hz)
    refine (ENNReal.enorm_rpow_le_two_rpow_mul_add_of_norm_le_add hle hq).trans_eq ?_
    rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_add, ← mul_assoc]
    simp [a, eNorm_eq_nnNorm]
  have hG : ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1,
      ‖fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1)‖ₑ ^ (p : ℝ) ≤
      a * (∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖M z (jet ξ z)‖ₑ ^ (p : ℝ)) +
        a * (K : ℝ≥0∞) ^ (p : ℝ) * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ) := by
    refine (setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Icc) fun z hz ↦
      hpt z ⟨mem_univ _, hz.2⟩).trans_eq ?_
    rw [lintegral_add_left ((hD.eNorm.measurable.pow_const _).const_mul _),
      lintegral_const_mul _ (hD.eNorm.measurable.pow_const _),
      lintegral_const_mul _ (hξ.continuous.eNorm.measurable.pow_const _)]
  set Dw := ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖M z (jet ξ z)‖ₑ ^ (p : ℝ)
  set U := ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (p : ℝ)
  calc ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ)
      ≤ ∫⁻ z in Icc (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ) :=
        lintegral_mono_set (prod_mono Ioo_subset_Icc_self le_rfl)
    _ ≤ A * (a * Dw + a * (K : ℝ≥0∞) ^ (p : ℝ) * U + U) :=
        (hA ξ hξ hper c).trans (by gcongr)
    _ ≤ A * ((a + b) * Dw + (a + b) * U) := by
        gcongr A * ?_
        calc a * Dw + a * (K : ℝ≥0∞) ^ (p : ℝ) * U + U = a * Dw + b * U := by ring
          _ ≤ (a + b) * Dw + (a + b) * U := by gcongr <;> simp
    _ = A * (a + b) * (Dw + U) := by ring

end TauCeti.CylinderSobolev

end
