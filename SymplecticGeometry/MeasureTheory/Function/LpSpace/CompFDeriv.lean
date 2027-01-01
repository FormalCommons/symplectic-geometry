/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Pulling back `Lᵖ` one-forms along a `C¹` map on a compact set

Let `f : E → E` be `C¹` on an open set `Ω` of a finite-dimensional real normed space, injective
with invertible derivative on a compact set `K ⊆ Ω`, and let `f K ⊆ U`. For an `F`-valued one-form
`D : E → E →L[ℝ] F` in `Lᵖ(U)`, the pulled-back form `x ↦ D (f x) ∘ Df(x)` is in `Lᵖ(K)`, and
`D ↦ D ∘ f ∘ Df` is a continuous linear map `Lᵖ(U) → Lᵖ(K)`, for an additive Haar measure.

This packages Tau Ceti's `MeasureTheory.MemLp.comp_fderiv_restrict_of_isCompact` (membership) and
`MeasureTheory.eLpNorm_comp_fderiv_restrict_le` (the bound), with the constants of
`MeasureTheory.exists_det_bounds_of_isCompact`, as an operator on `Lᵖ`.

## Main declarations

* `MeasureTheory.ae_restrict_comp_of_isCompact`: almost-everywhere properties on `U` pull back
  along `f` to almost-everywhere properties on `K`.
* `MeasureTheory.Lp.compFDerivL`: the pull-back `Lᵖ(U) →L[ℝ] Lᵖ(K)`.
* `MeasureTheory.Lp.coeFn_compFDerivL`: it is `x ↦ D (f x) ∘ Df(x)` almost everywhere on `K`.
-/

public section

noncomputable section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (p : ℝ≥0∞)
  {f : E → E} {Ω K U : Set E}

/-- Almost-everywhere properties on `U` pull back along `f` to almost-everywhere properties on
`K`, when `f` is `C¹` on an open set `Ω ⊇ K`, injective with invertible derivative on the compact
set `K`, and maps `K` into `U`. -/
theorem ae_restrict_comp_of_isCompact {P : E → Prop} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hinj : InjOn f K)
    (hdet : ∀ x ∈ K, (fderiv ℝ f x).det ≠ 0) (hU : f '' K ⊆ U)
    (h : ∀ᵐ y ∂μ.restrict U, P y) : ∀ᵐ x ∂μ.restrict K, P (f x) := by
  obtain ⟨c, L, hc, hcK, -⟩ := exists_det_bounds_of_isCompact hΩ hf hK hKΩ hdet
  have hmap := map_restrict_le_smul_restrict_image_of_differentiableOn μ hΩ
    (hf.differentiableOn one_ne_zero) hinj hKΩ hK.measurableSet hc hcK
  have hac : (μ.restrict K).map f ≪ μ.restrict U :=
    (Measure.absolutelyContinuous_of_le_smul hmap).trans
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hU le_rfl))
  exact ae_of_ae_map ((hf.continuousOn.mono hKΩ).aemeasurable hK.measurableSet) (hac.ae_le h)

namespace Lp

private theorem memLp_comp_fderiv (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hdet : ∀ x ∈ K, (fderiv ℝ f x).det ≠ 0) (hU : f '' K ⊆ U)
    (D : Lp (E →L[ℝ] F) p (μ.restrict U)) :
    MemLp (fun x ↦ (D (f x)).comp (fderiv ℝ f x)) p (μ.restrict K) :=
  ((Lp.memLp D).mono_measure (Measure.restrict_mono hU le_rfl)).comp_fderiv_restrict_of_isCompact
    hΩ hf hdet hK hKΩ

/-- The pulled-back form `x ↦ D (f x) ∘ Df(x)` of an `Lᵖ(U)` class `D`, as an element of
`Lᵖ(K)`. -/
private def compFDerivₗ (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hinj : InjOn f K) (hdet : ∀ x ∈ K, (fderiv ℝ f x).det ≠ 0) (hU : f '' K ⊆ U) :
    Lp (E →L[ℝ] F) p (μ.restrict U) →ₗ[ℝ] Lp (E →L[ℝ] F) p (μ.restrict K) where
  toFun D := MemLp.toLp (fun x ↦ (D (f x)).comp (fderiv ℝ f x))
    (memLp_comp_fderiv μ p hΩ hf hK hKΩ hdet hU D)
  map_add' D D' := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [ae_restrict_comp_of_isCompact μ hΩ hf hK hKΩ hinj hdet hU
      (Lp.coeFn_add D D')] with x hx
    simp only [hx, Pi.add_apply, ContinuousLinearMap.add_comp]
  map_smul' a D := by
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [ae_restrict_comp_of_isCompact μ hΩ hf hK hKΩ hinj hdet hU
      (Lp.coeFn_smul a D)] with x hx
    simp only [hx, Pi.smul_apply, RingHom.id_apply, ContinuousLinearMap.smul_comp]

variable {μ p}

private theorem compFDerivₗ_apply (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hinj : InjOn f K) (hdet : ∀ x ∈ K, (fderiv ℝ f x).det ≠ 0) (hU : f '' K ⊆ U)
    (D : Lp (E →L[ℝ] F) p (μ.restrict U)) :
    compFDerivₗ μ p hΩ hf hK hKΩ hinj hdet hU D =
      (memLp_comp_fderiv μ p hΩ hf hK hKΩ hdet hU D).toLp :=
  (rfl)

/-- The pull-back of one-forms is bounded: `‖D ∘ f ∘ Df‖_{Lᵖ(K)} ≤ C ‖D‖_{Lᵖ(U)}`. -/
private theorem exists_norm_compFDerivₗ_le (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hinj : InjOn f K) (hdet : ∀ x ∈ K, (fderiv ℝ f x).det ≠ 0)
    (hU : f '' K ⊆ U) :
    ∃ C, ∀ D : Lp (E →L[ℝ] F) p (μ.restrict U),
      ‖compFDerivₗ μ p hΩ hf hK hKΩ hinj hdet hU D‖ ≤ C * ‖D‖ := by
  obtain ⟨c, L, hc, hcK, hLK⟩ := exists_det_bounds_of_isCompact hΩ hf hK hKΩ hdet
  set a : ℝ≥0∞ := ENNReal.ofReal L * (ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal
  have ha : a ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne'))
  refine ⟨a.toReal, fun D ↦ ?_⟩
  rw [compFDerivₗ_apply, Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ha (Lp.eLpNorm_ne_top D)) ?_
  calc eLpNorm (fun x ↦ (D (f x)).comp (fderiv ℝ f x)) p (μ.restrict K)
      ≤ ENNReal.ofReal L * ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal *
          eLpNorm D p (μ.restrict (f '' K))) :=
        eLpNorm_comp_fderiv_restrict_le hΩ (hf.differentiableOn one_ne_zero) hinj hKΩ
          hK.measurableSet hc hcK hLK
          ((Lp.aestronglyMeasurable D).mono_measure (Measure.restrict_mono hU le_rfl))
    _ ≤ a * eLpNorm D p (μ.restrict U) := by
        rw [mul_assoc]
        gcongr

variable [Fact (1 ≤ p)]

variable (μ p) in
/-- **Pulling back `Lᵖ` one-forms.** If `f : E → E` is `C¹` on an open set `Ω`, injective with
invertible derivative on a compact set `K ⊆ Ω`, and maps `K` into `U`, then
`D ↦ (x ↦ D (f x) ∘ Df(x))` is a continuous linear map `Lᵖ(U) → Lᵖ(K)`. -/
def compFDerivL (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hinj : InjOn f K) (hdet : ∀ x ∈ K, (fderiv ℝ f x).det ≠ 0) (hU : f '' K ⊆ U) :
    Lp (E →L[ℝ] F) p (μ.restrict U) →L[ℝ] Lp (E →L[ℝ] F) p (μ.restrict K) :=
  (compFDerivₗ μ p hΩ hf hK hKΩ hinj hdet hU).mkContinuousOfExistsBound
    (exists_norm_compFDerivₗ_le hΩ hf hK hKΩ hinj hdet hU)

/-- The pull-back of `D` is `x ↦ D (f x) ∘ Df(x)` almost everywhere on `K`. -/
theorem coeFn_compFDerivL (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hinj : InjOn f K) (hdet : ∀ x ∈ K, (fderiv ℝ f x).det ≠ 0) (hU : f '' K ⊆ U)
    (D : Lp (E →L[ℝ] F) p (μ.restrict U)) :
    compFDerivL μ p hΩ hf hK hKΩ hinj hdet hU D =ᵐ[μ.restrict K]
      fun x ↦ (D (f x)).comp (fderiv ℝ f x) := by
  rw [compFDerivL, LinearMap.mkContinuousOfExistsBound_apply, compFDerivₗ_apply]
  exact MemLp.coeFn_toLp _

end Lp

end MeasureTheory
