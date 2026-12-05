/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.IsManifold.RestrictScalars
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoframeExpansion
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoframeFormalAdjoint
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.UnitaryCoframe
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.Support
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Weighted integrals of a `(0,1)`-form read in the unitary coframe of a holomorphic chart

Let `M` be a complex manifold modelled on a finite-dimensional `E`, with a smooth Riemannian
metric and its volume `μ`, `b` a complex basis of `E` indexed by a finite linear order `ι`, `p`
a point, `φ` the extended chart at `p`, `U = SymplecticGeometry.unitaryCoframeDomain E p`,
`ω j = SymplecticGeometry.unitaryCoframeCutoffForm b p j` the cut-off unitary frame of
`(0,1)`-forms of `Dbar/UnitaryCoframe.lean`, and `κ` the Riemannian Jacobian of `φ.symm` for
the real basis `Module.finBasis ℝ E` of `E`. Let `Ω ⊆ M` be open, `ψ` a weight and `f` a
smooth `(0,1)`-form with `tsupport f ⊆ U ∩ Ω`.

This file turns the weighted `L²` norms of `f`, of `∂̄f` and of `ϑ_ψ f` into integrals over all
of `E`, for the Haar measure of `Module.finBasis ℝ E`, of functions defined on all of `E`, as the
flat estimates of `Analysis/Complex/Wirtinger/WeightedEstimate.lean` need them:

* the coefficients `Fⱼ = SymplecticGeometry.unitaryCoframeChartCoeff b p f j`, equal to
  `⟪ω j, f⟫ ∘ φ.symm` on the chart target and to `0` off it. They are smooth on `E`, with support
  in the compact set `φ '' tsupport f`, since they are smooth on the open chart target and vanish
  there off that compact subset of the target (Tau Ceti's
  `ContDiffOn.contDiff_indicator_of_isClosed`);
* `∫_Ω |f|² e^{-ψ} dμ = ∫ (∑ⱼ ‖Fⱼ‖²) e^{-ψ'}` for every `ψ'` that agrees with
  `ψ ∘ φ.symm - log κ` on `φ '' tsupport f`. This is the change of weight
  `TauCeti.setIntegral_riemannianVolume_mul_exp_eq_integral_mul_exp` of
  `Riemannian/VolumeChart.lean`, with `K = tsupport f`, and Parseval's identity in the cut-off
  frame, `SymplecticGeometry.norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeCutoffForm`. Both
  integrands vanish off `φ '' tsupport f`.
* for `f` of type `(0,1)` and the same `ψ'`,
  `∫_Ω |∂̄f|² e^{-ψ} dμ = ∫ (∑_{j<k} ‖∂̄_{X j} Fₖ - ∂̄_{X k} Fⱼ + ∑ₘ e j k m · Fₘ‖²) e^{-ψ'}`,
  where `X j = SymplecticGeometry.unitaryCoframeDualAt b p j` is the dual frame read in the
  chart, `∂̄_v` the conjugate Wirtinger derivative in the direction `v`, and
  `e = SymplecticGeometry.unitaryCoframeDbarCoeff b p`. Near each point of the chart target,
  `Fⱼ` agrees with `⟪ω j, f⟫ ∘ φ.symm`, so the pointwise identity
  `SymplecticGeometry.norm_toWithHermitianGram_delBar_sq_eq_sum_unitaryCoframeDual` of
  `Dbar/CoframeExpansion.lean` holds with `Fⱼ` in place of those readings. The same change of
  weight then compares the two integrals, since `∂̄f` vanishes off the support of `f`
  (`TauCeti.SmoothAlmostComplexStructure.tsupport_delBar_subset`).
* for `ψ` smooth on `Ω` and `ψ'` equal to `ψ ∘ φ.symm - log κ` on a neighbourhood of
  `φ '' tsupport f`, `∫_Ω |ϑ_ψ f|² e^{-ψ} dμ = ∫ |∑ⱼ δⱼ Fⱼ + ∑ⱼ dⱼ Fⱼ|² e^{-ψ'}`, where
  `δⱼ F = ∂_{X j} F - (∂_{X j} ψ') F` for `X j = SymplecticGeometry.unitaryCoframeDualAt b p j`
  and `dⱼ = tr_ℂ (∂X j)`. On `φ '' (U ∩ Ω)`, the pointwise formula
  `SymplecticGeometry.dbarFormalAdjointFun_extChartAt_symm_eq_sum` of
  `Dbar/CoframeFormalAdjoint.lean` writes `ϑ_ψ f ∘ φ.symm` with the weight `ψ ∘ φ.symm`; trading it
  for `ψ'` moves the `∂_{X j} log κ` part of `SymplecticGeometry.unitaryCoframeDualDiv b p j`
  into the twisted derivatives `δⱼ`, and leaves `dⱼ`. The change of variables is
  `TauCeti.setIntegral_riemannianVolume_eq_setIntegral_extChartAt_image_inter`.

A smooth `ψ'` on `E` of this kind, for `ψ` smooth on `Ω`, is given by
`TauCeti.exists_contDiff_eventuallyEq_sub_log_riemannianJacobian_extChartAt_symm` of
`Riemannian/VolumeChart.lean`, applied to the compact set `K = φ '' tsupport f`.

## Main definitions

* `SymplecticGeometry.unitaryCoframeChartCoeff b p f j`: the `j`-th coefficient of `f` in the
  cut-off unitary frame, read in the chart at `p`, extended by `0` off the chart target.

## Main results

* `SymplecticGeometry.contDiff_unitaryCoframeChartCoeff`: the coefficients are smooth on `E`.
* `SymplecticGeometry.tsupport_unitaryCoframeChartCoeff_subset` and
  `SymplecticGeometry.hasCompactSupport_unitaryCoframeChartCoeff`: their supports lie in the
  compact set `φ '' tsupport f`.
* `SymplecticGeometry.setIntegral_norm_sq_mul_exp_eq_integral_sum_unitaryCoframeChartCoeff`: the
  weighted `L²` norm of `f` as an integral over `E`.
* `SymplecticGeometry.norm_toWithHermitianGram_delBar_sq_eq_sum_unitaryCoframeChartCoeff`: the
  pointwise squared norm of `∂̄f` in terms of the coefficients `Fⱼ`.
* `SymplecticGeometry.setIntegral_norm_delBar_sq_mul_exp_eq_integral_sum_unitaryCoframeChartCoeff`:
  the weighted `L²` norm of `∂̄f` as an integral over `E`.
* `SymplecticGeometry.wirtingerDeriv_unitaryCoframeChartCoeff_of_mem`: on the chart target, the
  Wirtinger derivative of `Fⱼ` is that of `⟪ω j, f⟫ ∘ φ.symm`.
* `setIntegral_norm_sq_dbarFormalAdjointFun_mul_exp_eq_integral_unitaryCoframeChartCoeff`:
  the weighted `L²` norm of `ϑ_ψ f` as an integral over `E`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

noncomputable section

open Bundle Set TauCeti MeasureTheory Filter
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type*}

namespace SymplecticGeometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (b : Module.Basis ι ℂ E) (p : M)

attribute [local instance] IsManifold.restrictScalars_real

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- Named: the automatic name would be that of the same instance of `Dbar/CoframeTwoForm.lean`,
-- which this file imports through `Dbar/CoframeExpansion.lean`.
local instance instIsContinuousRiemannianBundleCoframeIntegral :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

variable [T2Space M] [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The `j`-th coefficient of a complex `1`-form `f` in the cut-off unitary frame
`ω j = unitaryCoframeCutoffForm b p j`, read in the extended chart `φ` at `p` and extended by `0`
off the chart target: the function on `E` equal to `z ↦ ⟪ω j, f⟫ (φ.symm z)` on `φ.target` and to
`0` elsewhere. -/
def unitaryCoframeChartCoeff (f : SmoothForm 𝓘(ℝ, E) M ℂ 1) (j : ι) : E → ℂ :=
  (extChartAt 𝓘(ℝ, E) p).target.indicator fun z ↦
    complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
      ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z))
      (f.val ((extChartAt 𝓘(ℝ, E) p).symm z))

/-- The definition of `unitaryCoframeChartCoeff`. -/
theorem unitaryCoframeChartCoeff_def (f : SmoothForm 𝓘(ℝ, E) M ℂ 1) (j : ι) :
    unitaryCoframeChartCoeff b p f j = (extChartAt 𝓘(ℝ, E) p).target.indicator fun z ↦
      complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
        ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z))
        (f.val ((extChartAt 𝓘(ℝ, E) p).symm z)) :=
  (rfl)

/-- On the chart target, `unitaryCoframeChartCoeff b p f j` is the coefficient
`⟪ω j, f⟫ ∘ φ.symm`. -/
theorem unitaryCoframeChartCoeff_of_mem {f : SmoothForm 𝓘(ℝ, E) M ℂ 1} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (j : ι) :
    unitaryCoframeChartCoeff b p f j z =
      complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
        ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z))
        (f.val ((extChartAt 𝓘(ℝ, E) p).symm z)) := by
  rw [unitaryCoframeChartCoeff_def, indicator_of_mem hz]

/-- Off the chart target, `unitaryCoframeChartCoeff b p f j` vanishes. -/
theorem unitaryCoframeChartCoeff_of_notMem {f : SmoothForm 𝓘(ℝ, E) M ℂ 1} {z : E}
    (hz : z ∉ (extChartAt 𝓘(ℝ, E) p).target) (j : ι) :
    unitaryCoframeChartCoeff b p f j z = 0 := by
  rw [unitaryCoframeChartCoeff_def, indicator_of_notMem hz]

/-- `unitaryCoframeChartCoeff b p f j` vanishes off the chart image of the support of `f`. -/
theorem unitaryCoframeChartCoeff_eq_zero_of_notMem_image {f : SmoothForm 𝓘(ℝ, E) M ℂ 1} {z : E}
    (hz : z ∉ extChartAt 𝓘(ℝ, E) p '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) (j : ι) :
    unitaryCoframeChartCoeff b p f j z = 0 := by
  by_cases hzt : z ∈ (extChartAt 𝓘(ℝ, E) p).target
  · have h0 : f.val ((extChartAt 𝓘(ℝ, E) p).symm z) = 0 := image_eq_zero_of_notMem_tsupport
      fun h ↦ hz ⟨_, h, (extChartAt 𝓘(ℝ, E) p).right_inv hzt⟩
    rw [unitaryCoframeChartCoeff_of_mem b p hzt, h0, map_zero]
  · exact unitaryCoframeChartCoeff_of_notMem b p hzt j

/-- The support of `unitaryCoframeChartCoeff b p f j` lies in the chart image of the support of
`f`, when the support of `f` lies in `unitaryCoframeDomain E p`. -/
theorem tsupport_unitaryCoframeChartCoeff_subset {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p) (j : ι) :
    tsupport (unitaryCoframeChartCoeff b p f j) ⊆
      extChartAt 𝓘(ℝ, E) p '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val :=
  closure_minimal (Function.support_subset_iff'.2 fun _ hz ↦
      unitaryCoframeChartCoeff_eq_zero_of_notMem_image b p hz j)
    (isCompact_image_extChartAt_tsupport_of_subset_unitaryCoframeDomain p hfU).isClosed

/-- If the support of `f` lies in `unitaryCoframeDomain E p`, then
`unitaryCoframeChartCoeff b p f j` has compact support. -/
theorem hasCompactSupport_unitaryCoframeChartCoeff {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p) (j : ι) :
    HasCompactSupport (unitaryCoframeChartCoeff b p f j) :=
  (isCompact_image_extChartAt_tsupport_of_subset_unitaryCoframeDomain p hfU).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_unitaryCoframeChartCoeff_subset b p hfU j)

/-- **The coefficients of a form in the unitary coframe are smooth on `E`.** For a smooth
Riemannian metric and a smooth complex `1`-form `f` whose support lies in
`unitaryCoframeDomain E p`, the coefficient `unitaryCoframeChartCoeff b p f j`, extended by `0`
off the chart target, is smooth on all of `E`. -/
theorem contDiff_unitaryCoframeChartCoeff {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p) (j : ι) :
    ContDiff ℝ ∞ (unitaryCoframeChartCoeff b p f j) := by
  have hK := isCompact_image_extChartAt_tsupport_of_subset_unitaryCoframeDomain p hfU
  have hKt : extChartAt 𝓘(ℝ, E) p '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆
      (extChartAt 𝓘(ℝ, E) p).target :=
    (image_mono (subset_inter hfU (subset_univ _))).trans
      (image_extChartAt_unitaryCoframeDomain_inter_subset_target p univ)
  rw [unitaryCoframeChartCoeff_def]
  refine ((contMDiff_inner_unitaryCoframeCutoffForm b p j f).contDiffOn_comp_extChartAt_symm
    p).contDiff_indicator_of_isClosed (isOpen_extChartAt_target p) hK.isClosed hKt
    fun z ⟨hz, hne⟩ ↦ by_contra fun hzK ↦ hne ?_
  rw [Function.comp_apply, ← unitaryCoframeChartCoeff_of_mem b p hz j]
  exact unitaryCoframeChartCoeff_eq_zero_of_notMem_image b p hzK j

/-- On the chart target, the Wirtinger derivative of `unitaryCoframeChartCoeff b p f j` is that of
the uncut coefficient `⟪ω j, f⟫ ∘ φ.symm`, since the target is open. -/
theorem wirtingerDeriv_unitaryCoframeChartCoeff_of_mem {f : SmoothForm 𝓘(ℝ, E) M ℂ 1} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (j : ι) :
    wirtingerDeriv (unitaryCoframeChartCoeff b p f j) z =
      wirtingerDeriv (fun y ↦ complexAlternatingFormInner
        (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
        ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm y))
        (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) z :=
  Filter.EventuallyEq.wirtingerDeriv_eq (Filter.mem_of_superset
    ((isOpen_extChartAt_target p).mem_nhds hz) fun _ hy ↦ unitaryCoframeChartCoeff_of_mem b p hy j)

/-- Off the chart image of the support of `f`, the Wirtinger derivative of
`unitaryCoframeChartCoeff b p f j` vanishes, when the support of `f` lies in
`unitaryCoframeDomain E p`. -/
theorem wirtingerDeriv_unitaryCoframeChartCoeff_eq_zero_of_notMem_image
    {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p) {z : E}
    (hz : z ∉ extChartAt 𝓘(ℝ, E) p '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) (j : ι) :
    wirtingerDeriv (unitaryCoframeChartCoeff b p f j) z = 0 :=
  wirtingerDeriv_of_notMem_tsupport fun h ↦
    hz (tsupport_unitaryCoframeChartCoeff_subset b p hfU j h)

variable [Fintype ι]

/-- **The pointwise norm of `∂̄` of a `(0,1)`-form, in the coefficients on `E`.** Let `f` be a
smooth `1`-form of type `(0,1)`, `φ` the extended chart at `p`, `U = unitaryCoframeDomain E p`,
`Fⱼ = unitaryCoframeChartCoeff b p f j` and `X j z = unitaryCoframeDualAt b p j z`. At every
`z ∈ φ '' U`, the squared norm of `∂̄ f` at `φ.symm z`, for the Hermitian Gram product of
`2`-forms, is
`∑ j < k, ‖∂̄_{X j z} Fₖ - ∂̄_{X k z} Fⱼ + ∑ m, unitaryCoframeDbarCoeff b p j k m z * Fₘ z‖ ^ 2`,
the derivatives being conjugate Wirtinger derivatives at `z`. -/
theorem norm_toWithHermitianGram_delBar_sq_eq_sum_unitaryCoframeChartCoeff
    {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1) {z : E}
    (hz : z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p) :
    ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 ((extChartAt 𝓘(ℝ, E) p).symm z)
        (((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar f).val
          ((extChartAt 𝓘(ℝ, E) p).symm z))‖ ^ 2 =
      ∑ j, ∑ k with j < k,
        ‖conjWirtingerDeriv (unitaryCoframeChartCoeff b p f k) z (unitaryCoframeDualAt b p j z) -
          conjWirtingerDeriv (unitaryCoframeChartCoeff b p f j) z (unitaryCoframeDualAt b p k z) +
          ∑ m, unitaryCoframeDbarCoeff b p j k m z * unitaryCoframeChartCoeff b p f m z‖ ^ 2 := by
  have hzt := ((mem_image_extChartAt_unitaryCoframeDomain_iff p).1 hz).1
  have hev (j : ι) : unitaryCoframeChartCoeff b p f j =ᶠ[𝓝 z] fun y ↦
      complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
        ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm y))
        (f.val ((extChartAt 𝓘(ℝ, E) p).symm y)) := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hzt] with y hy
    exact unitaryCoframeChartCoeff_of_mem b p hy j
  rw [norm_toWithHermitianGram_delBar_sq_eq_sum_unitaryCoframeDual b p hf hz]
  simp only [(hev _).conjWirtingerDeriv_eq, unitaryCoframeChartCoeff_of_mem b p hzt]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **The weighted `L²` norm of a `(0,1)`-form, read in the unitary coframe of a chart.** Let
`Ω ⊆ M` be open, `ψ` any weight, and `f` a smooth `(0,1)`-form whose support lies in `U ∩ Ω`,
where `U = unitaryCoframeDomain E p`. Let `φ` be the extended chart at `p`, `κ` the Riemannian
Jacobian of `φ.symm` for `Module.finBasis ℝ E`, and `Fⱼ = unitaryCoframeChartCoeff b p f j`. Then
for every `ψ' : E → ℝ` equal to `ψ ∘ φ.symm - log κ` on `φ '' tsupport f`,
`∫_Ω |f|² e^{-ψ} dμ = ∫_E (∑ⱼ ‖Fⱼ‖²) e^{-ψ'}`, the norm on the left being that of the Hermitian
Gram product and the integral on the right being for the Haar measure of `Module.finBasis ℝ E`. -/
theorem setIntegral_norm_sq_mul_exp_eq_integral_sum_unitaryCoframeChartCoeff {Ω : Set M}
    (hΩ : IsOpen Ω) (ψ : M → ℝ) {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p ∩ Ω)
    {ψ' : E → ℝ} (hψ' : ∀ z ∈ extChartAt 𝓘(ℝ, E) p '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val,
      ψ' z = ψ ((extChartAt 𝓘(ℝ, E) p).symm z) - Real.log (riemannianJacobian (I := 𝓘(ℝ, E))
        (Module.finBasis ℝ E) (extChartAt 𝓘(ℝ, E) p).symm z)) :
    ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (f.val x)‖ ^ 2 *
        Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ z, (∑ j, ‖unitaryCoframeChartCoeff b p f j z‖ ^ 2) * Real.exp (-ψ' z)
        ∂(Module.finBasis ℝ E).addHaar := by
  have hK : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ (extChartAt 𝓘(ℝ, E) p).source ∩ Ω :=
    hfU.trans <| inter_subset_inter_left _ <| by
      simpa only [extChartAt_source] using unitaryCoframeDomain_subset_source p
  refine setIntegral_riemannianVolume_mul_exp_eq_integral_mul_exp hΩ _ p hK hψ'
    (fun y _ hy ↦ by
      have h0 : f.val y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [h0])
    (fun z hz ↦ by simp [unitaryCoframeChartCoeff_eq_zero_of_notMem_image b p hz])
    fun z hz ↦ ?_
  have hzt : z ∈ (extChartAt 𝓘(ℝ, E) p).target :=
    (extChartAt 𝓘(ℝ, E) p).mapsTo.image_subset (image_mono (fun _ hy ↦ (hK hy).1) hz)
  rw [norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeCutoffForm b p
    ((SmoothForm.isOfType_iff_forall.1 hf).2 _)
    fun h ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ h (hfU h').1]
  simp only [unitaryCoframeChartCoeff_of_mem b p hzt]

/-- **The weighted `L²` norm of `∂̄` of a `(0,1)`-form, read in the unitary coframe of a chart.**
Let `Ω ⊆ M` be open, `ψ` any weight, and `f` a smooth `(0,1)`-form whose support lies in
`U ∩ Ω`, where `U = unitaryCoframeDomain E p`. Let `φ` be the extended chart at `p`, `κ` the
Riemannian Jacobian of `φ.symm` for `Module.finBasis ℝ E`, `Fⱼ = unitaryCoframeChartCoeff b p f j`,
`X j z = unitaryCoframeDualAt b p j z` and `e = unitaryCoframeDbarCoeff b p`. Then for every
`ψ' : E → ℝ` equal to `ψ ∘ φ.symm - log κ` on `φ '' tsupport f`,
`∫_Ω |∂̄f|² e^{-ψ} dμ = ∫_E (∑ j < k, ‖∂̄_{X j} Fₖ - ∂̄_{X k} Fⱼ + ∑ m, e j k m · Fₘ‖²) e^{-ψ'}`,
the derivatives being conjugate Wirtinger derivatives, the norm on the left that of the
Hermitian Gram product of `2`-forms, and the integral on the right for the Haar measure of
`Module.finBasis ℝ E`. -/
theorem setIntegral_norm_delBar_sq_mul_exp_eq_integral_sum_unitaryCoframeChartCoeff
    {Ω : Set M} (hΩ : IsOpen Ω) (ψ : M → ℝ) {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p ∩ Ω)
    {ψ' : E → ℝ} (hψ' : ∀ z ∈ extChartAt 𝓘(ℝ, E) p '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val,
      ψ' z = ψ ((extChartAt 𝓘(ℝ, E) p).symm z) - Real.log (riemannianJacobian (I := 𝓘(ℝ, E))
        (Module.finBasis ℝ E) (extChartAt 𝓘(ℝ, E) p).symm z)) :
    ∫ x in Ω, ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 x
        (((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar f).val x)‖ ^ 2 *
        Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ z, (∑ j, ∑ k with j < k,
          ‖conjWirtingerDeriv (unitaryCoframeChartCoeff b p f k) z (unitaryCoframeDualAt b p j z) -
            conjWirtingerDeriv (unitaryCoframeChartCoeff b p f j) z
              (unitaryCoframeDualAt b p k z) +
            ∑ m, unitaryCoframeDbarCoeff b p j k m z * unitaryCoframeChartCoeff b p f m z‖ ^ 2) *
          Real.exp (-ψ' z) ∂(Module.finBasis ℝ E).addHaar := by
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hK : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ (extChartAt 𝓘(ℝ, E) p).source ∩ Ω :=
    hfU.trans <| inter_subset_inter_left _ <| by
      simpa only [extChartAt_source] using unitaryCoframeDomain_subset_source p
  refine setIntegral_riemannianVolume_mul_exp_eq_integral_mul_exp hΩ _ p hK hψ'
    (fun y _ hy ↦ by
      have h0 : (J.delBar f).val y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (J.tsupport_delBar_subset f h)
      simp [h0])
    (fun z hz ↦ ?_) fun z hz ↦
      (norm_toWithHermitianGram_delBar_sq_eq_sum_unitaryCoframeChartCoeff b p hf
        (image_mono (fun _ hy ↦ (hfU hy).1) hz)).symm
  -- The integrand on `E` vanishes off the chart image of the support of `f`.
  have hF (j : ι) : z ∉ tsupport (unitaryCoframeChartCoeff b p f j) := fun h ↦
    hz (tsupport_unitaryCoframeChartCoeff_subset b p (hfU.trans inter_subset_left) j h)
  simp [conjWirtingerDeriv_of_notMem_tsupport (hF _), image_eq_zero_of_notMem_tsupport (hF _)]

/-- **The weighted norm of `ϑ_ψ f`, read in the unitary coframe of a chart.** Let `Ω ⊆ M` be
open, `ψ` a weight smooth on `Ω`, and `f` a smooth `(0,1)`-form whose support lies in `U ∩ Ω`,
where `U = unitaryCoframeDomain E p`. Let `φ` be the extended chart at `p`, `κ` the Riemannian
Jacobian of `φ.symm` for `Module.finBasis ℝ E`, `X j = unitaryCoframeDualAt b p j` and
`Fⱼ = unitaryCoframeChartCoeff b p f j`. Then for every `ψ' : E → ℝ` equal to
`ψ ∘ φ.symm - log κ` near `φ '' tsupport f`,
`∫_Ω |ϑ_ψ f|² e^{-ψ} dμ = ∫_E |∑ⱼ δⱼ Fⱼ + ∑ⱼ dⱼ Fⱼ|² e^{-ψ'}`, where
`δⱼ F z = ∂F(z) (X j z) - ∂ψ'(z) (X j z) * F z` is the Wirtinger derivative along `X j` twisted
by `ψ'`, `dⱼ z = tr_ℂ (∂X j)(z)` depends neither on `ψ` nor on `f` and is continuous on the chart
target (`SymplecticGeometry.continuousOn_trace_wirtingerDeriv_unitaryCoframeDualAt`), and the
integral on the right is for the Haar measure of `Module.finBasis ℝ E`. -/
theorem setIntegral_norm_sq_dbarFormalAdjointFun_mul_exp_eq_integral_unitaryCoframeChartCoeff
    {Ω : Set M} (hΩ : IsOpen Ω) {ψ : M → ℝ} (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω)
    {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p ∩ Ω)
    {ψ' : E → ℝ} (hψ' : ψ' =ᶠ[𝓝ˢ (extChartAt 𝓘(ℝ, E) p '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ)
      f.val)] fun z ↦ ψ ((extChartAt 𝓘(ℝ, E) p).symm z) - Real.log (riemannianJacobian
        (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) (extChartAt 𝓘(ℝ, E) p).symm z)) :
    ∫ x in Ω, ‖(SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f x‖ ^
        2 * Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ z, ‖∑ j, (wirtingerDeriv (unitaryCoframeChartCoeff b p f j) z
            (unitaryCoframeDualAt b p j z) -
          wirtingerDeriv (fun y ↦ (ψ' y : ℂ)) z (unitaryCoframeDualAt b p j z) *
            unitaryCoframeChartCoeff b p f j z) +
        ∑ j, LinearMap.trace ℂ E (wirtingerDeriv (unitaryCoframeDualAt b p j) z) *
          unitaryCoframeChartCoeff b p f j z‖ ^ 2 * Real.exp (-ψ' z)
        ∂(Module.finBasis ℝ E).addHaar := by
  set φ := extChartAt 𝓘(ℝ, E) p
  set K := φ '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val
  set D := φ '' (unitaryCoframeDomain E p ∩ Ω)
  set κ : E → ℝ := riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) φ.symm
  have hfU' := hfU.trans inter_subset_left
  have hsub : unitaryCoframeDomain E p ⊆ φ.source := by
    simpa only [φ, extChartAt_source] using unitaryCoframeDomain_subset_source p
  have hDo := isOpen_image_extChartAt_unitaryCoframeDomain_inter (E := E) p hΩ
  have hDt := image_extChartAt_unitaryCoframeDomain_inter_subset_target (E := E) p Ω
  rw [setIntegral_riemannianVolume_eq_setIntegral_extChartAt_image_inter hΩ
      (Module.finBasis ℝ E) p hsub fun y _ hy ↦ by
        rw [SmoothAlmostComplexStructure.dbarFormalAdjointFun_eq_zero _ ψ fun h ↦ hy (hfU h).1]
        simp]
  refine (setIntegral_congr_fun hDo.measurableSet fun z hz ↦ ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_)
  swap
  · have hzK : z ∉ K := fun h ↦ hz (image_mono hfU h)
    simp [unitaryCoframeChartCoeff_eq_zero_of_notMem_image b p hzK,
      wirtingerDeriv_unitaryCoframeChartCoeff_eq_zero_of_notMem_image b p hfU' hzK]
  have hzt : z ∈ φ.target := hDt hz
  by_cases hzK : z ∉ K
  · have h0 : (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f
        (φ.symm z) = 0 := SmoothAlmostComplexStructure.dbarFormalAdjointFun_eq_zero _ ψ
      fun h ↦ hzK ⟨_, h, φ.right_inv hzt⟩
    rw [h0]
    simp [unitaryCoframeChartCoeff_eq_zero_of_notMem_image b p hzK,
      wirtingerDeriv_unitaryCoframeChartCoeff_eq_zero_of_notMem_image b p hfU' hzK]
  rw [not_not] at hzK
  have hκ : 0 < κ z :=
    riemannianJacobian_pos _ (isInvertible_mfderiv_extChartAt_symm hzt).injective
  -- Near `z`, `ψ'` is `ψ ∘ φ.symm - log κ`, so its derivative splits.
  have hψ'z : ψ' =ᶠ[𝓝 z] fun y ↦ ψ (φ.symm y) - Real.log (κ y) :=
    hψ'.filter_mono (nhds_le_nhdsSet hzK)
  have hdψ' : wirtingerDeriv (fun y ↦ (ψ' y : ℂ)) z =
      wirtingerDeriv (fun y ↦ (ψ (φ.symm y) : ℂ)) z -
        wirtingerDeriv (fun y ↦ (Real.log (κ y) : ℂ)) z := by
    have hψc : (fun y ↦ (ψ' y : ℂ)) =ᶠ[𝓝 z]
        fun y ↦ ((ψ (φ.symm y) - Real.log (κ y) : ℝ) : ℂ) :=
      hψ'z.mono fun y hy ↦ congrArg ((↑) : ℝ → ℂ) hy
    exact hψc.wirtingerDeriv_eq.trans
      (wirtingerDeriv_comp_extChartAt_symm_sub_log_riemannianJacobian p hΩ hψ hz)
  have hexp : κ z * Real.exp (-ψ (φ.symm z)) = Real.exp (-ψ' z) := by
    rw [hψ'z.eq_of_nhds, show -(ψ (φ.symm z) - Real.log (κ z)) = Real.log (κ z) + -ψ (φ.symm z)
      by ring, Real.exp_add, Real.exp_log hκ]
  rw [dbarFormalAdjointFun_extChartAt_symm_eq_sum b p hΩ hψ hf hfU hz, smul_eq_mul, ← norm_neg,
    ← hexp]
  simp only [unitaryCoframeChartCoeff_of_mem b p hzt,
    wirtingerDeriv_unitaryCoframeChartCoeff_of_mem b p hzt, hdψ', unitaryCoframeDualDiv_def,
    sub_apply]
  rw [neg_sub, sub_neg_eq_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, mul_left_comm]
  congr 3
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end SymplecticGeometry

end
