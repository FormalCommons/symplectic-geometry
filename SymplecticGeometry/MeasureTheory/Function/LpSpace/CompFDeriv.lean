/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.MeasureTheory.Function.Jacobian
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Pulling back `Lᵖ` one-forms along a `C¹` map on a compact set

Let `f : E → E` be `C¹` on an open set `Ω` of a finite-dimensional real normed space, injective
with invertible derivative on a compact set `K ⊆ Ω`, and let `f K ⊆ U`. For an `F`-valued one-form
`D : E → E →L[ℝ] F` in `Lᵖ(U)`, the pulled-back form `x ↦ D (f x) ∘ Df(x)` is in `Lᵖ(K)`, and
`D ↦ D ∘ f ∘ Df` is a continuous linear map `Lᵖ(U) → Lᵖ(K)`, for an additive Haar measure.

The operator is the precomposition with `f` of Tau Ceti's `MeasureTheory.Lp.compOfMapLeSmul`,
followed by the pointwise multiplication `MeasureTheory.Lp.operatorMultiplication` by the
essentially bounded field of operators `A ↦ A ∘ Df(x)`, as in Tau Ceti's
`MeasureTheory.Lp.exists_weightedComp`. The pushforward bound that the precomposition needs
comes from Tau Ceti's `MeasureTheory.map_restrict_le_smul_restrict_image_of_differentiableOn`,
with the constant of `MeasureTheory.exists_det_bounds_of_isCompact`.

## Main declarations

* `MeasureTheory.exists_map_restrict_le_smul_restrict_of_isCompact`: the pushforward of `μ` on
  `K` by `f` is at most a finite multiple of `μ` on `U`.
* `ContDiffOn.memLp_top_comp_fderiv_restrict`: a continuous function of the derivative of a `C¹`
  map is essentially bounded on a compact set.
* `MeasureTheory.Lp.compFDerivL`: the pull-back `Lᵖ(U) →L[ℝ] Lᵖ(K)`, with `compFDerivL_def`.
* `MeasureTheory.Lp.coeFn_compFDerivL`: it is `x ↦ D (f x) ∘ Df(x)` almost everywhere on `K`.
-/

public section

noncomputable section

open Set
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → E} {Ω K U : Set E}

/-- A continuous function of the derivative of a map that is `C¹` on an open set `Ω` is
essentially bounded on a compact set `K ⊆ Ω`. -/
theorem ContDiffOn.memLp_top_comp_fderiv_restrict {G : Type*} [NormedAddCommGroup G]
    {μ : MeasureTheory.Measure E} {g : (E →L[ℝ] E) → G} (hg : Continuous g)
    (hf : ContDiffOn ℝ 1 f Ω) (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    MeasureTheory.MemLp (fun x ↦ g (fderiv ℝ f x)) ∞ (μ.restrict K) :=
  (hg.comp_continuousOn ((hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hKΩ)
    ).memLp_top_restrict_of_subset_isCompact hK hK.measurableSet subset_rfl

namespace MeasureTheory

variable [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞)

/-- If `f` is `C¹` on an open set `Ω`, injective with invertible derivative on a compact set
`K ⊆ Ω`, and maps `K` into `U`, then the pushforward by `f` of `μ` restricted to `K` is at most a
finite multiple of `μ` restricted to `U`. -/
theorem exists_map_restrict_le_smul_restrict_of_isCompact (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 f Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hinj : InjOn f K)
    (hdet : ∀ x ∈ K, (fderiv ℝ f x).det ≠ 0) (hU : f '' K ⊆ U) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ (μ.restrict K).map f ≤ C • μ.restrict U := by
  obtain ⟨c, -, hc, hcK, -⟩ := exists_det_bounds_of_isCompact hΩ hf hK hKΩ hdet
  refine ⟨(ENNReal.ofReal c)⁻¹, ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne',
    (map_restrict_le_smul_restrict_image_of_differentiableOn μ hΩ
      (hf.differentiableOn one_ne_zero) hinj hKΩ hK.measurableSet hc hcK).trans ?_⟩
  gcongr

namespace Lp

variable [Fact (1 ≤ p)]

/-- **Pulling back `Lᵖ` one-forms.** If `f : E → E` is `C¹` on an open set `Ω`, injective with
invertible derivative on a compact set `K ⊆ Ω`, and maps `K` into `U`, then
`D ↦ (x ↦ D (f x) ∘ Df(x))` is a continuous linear map `Lᵖ(U) → Lᵖ(K)`: the precomposition with
`f`, followed by the multiplication by the essentially bounded field `x ↦ (A ↦ A ∘ Df(x))`. -/
def compFDerivL (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hinj : InjOn f K) (hdet : ∀ x ∈ K, (fderiv ℝ f x).det ≠ 0) (hU : f '' K ⊆ U) :
    Lp (E →L[ℝ] F) p (μ.restrict U) →L[ℝ] Lp (E →L[ℝ] F) p (μ.restrict K) :=
  (operatorMultiplication p
      ((hf.memLp_top_comp_fderiv_restrict (ContinuousLinearMap.compL ℝ E E F).flip.continuous
        hΩ hK hKΩ).toLp _ : Lp ((E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F)) ∞ (μ.restrict K))).comp
    (compOfMapLeSmul ℝ ((hf.continuousOn.mono hKΩ).aemeasurable hK.measurableSet)
      (exists_map_restrict_le_smul_restrict_of_isCompact μ hΩ hf hK hKΩ hinj hdet hU).choose_spec.1
      (exists_map_restrict_le_smul_restrict_of_isCompact μ hΩ hf hK hKΩ hinj hdet hU).choose_spec.2)

theorem compFDerivL_def (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hinj : InjOn f K) (hdet : ∀ x ∈ K, (fderiv ℝ f x).det ≠ 0)
    (hU : f '' K ⊆ U) :
    compFDerivL (F := F) μ p hΩ hf hK hKΩ hinj hdet hU =
      (operatorMultiplication p
        ((hf.memLp_top_comp_fderiv_restrict (ContinuousLinearMap.compL ℝ E E F).flip.continuous
          hΩ hK hKΩ).toLp _ : Lp ((E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F)) ∞ (μ.restrict K))).comp
      (compOfMapLeSmul ℝ ((hf.continuousOn.mono hKΩ).aemeasurable hK.measurableSet)
        (exists_map_restrict_le_smul_restrict_of_isCompact μ hΩ hf hK hKΩ hinj hdet
          hU).choose_spec.1
        (exists_map_restrict_le_smul_restrict_of_isCompact μ hΩ hf hK hKΩ hinj hdet
          hU).choose_spec.2) :=
  (rfl)

variable {μ p}

/-- The pull-back of `D` is `x ↦ D (f x) ∘ Df(x)` almost everywhere on `K`. -/
theorem coeFn_compFDerivL (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hinj : InjOn f K) (hdet : ∀ x ∈ K, (fderiv ℝ f x).det ≠ 0) (hU : f '' K ⊆ U)
    (D : Lp (E →L[ℝ] F) p (μ.restrict U)) :
    compFDerivL μ p hΩ hf hK hKΩ hinj hdet hU D =ᵐ[μ.restrict K]
      fun x ↦ (D (f x)).comp (fderiv ℝ f x) := by
  have hN := hf.memLp_top_comp_fderiv_restrict (G := (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F)) (μ := μ)
    (ContinuousLinearMap.compL ℝ E E F).flip.continuous hΩ hK hKΩ
  rw [compFDerivL_def, ContinuousLinearMap.comp_apply]
  filter_upwards [operatorMultiplication_ae (p := p) (hN.toLp _) (compOfMapLeSmul ℝ _ _ _ D),
    hN.coeFn_toLp, coeFn_compOfMapLeSmul (𝕜 := ℝ) _ _ _ D] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, Function.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]

end Lp

end MeasureTheory
