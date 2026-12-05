/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.FormalAdjoint
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.UnitaryCoframe
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.WeightedIntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ExtChartAt.Image

/-!
# The weighted formal adjoint of `∂̄` in the unitary coframe of a holomorphic chart

Let `M` be a complex manifold modelled on a finite-dimensional `E`, with a Riemannian metric and
its volume `μ`, `J = TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M`, `b` a complex
basis of `E` indexed by a finite linear order `ι`, `p` a point, `φ` the extended chart at `p`,
`U = SymplecticGeometry.unitaryCoframeDomain E p` and
`ω j = SymplecticGeometry.unitaryCoframeCutoffForm b p j` the cut-off unitary frame of
`(0,1)`-forms of `Dbar/UnitaryCoframe.lean`. Write
`X j z = unitaryCoframeDualAt b p j z` for the dual frame read in the chart,
`κ = TauCeti.riemannianJacobian b' φ.symm` for a real basis `b'` of `E`, and, for a `1`-form `f`,
`Fⱼ z = ⟪ω j, f⟫ (φ.symm z)` for its coefficients.

This file reads in `φ` the two sides of the weighted formal adjoint identity
`∫_Ω ⟪∂̄u, f⟫ e^{-ψ} dμ = ∫_Ω conj u · ϑ_ψ f · e^{-ψ} dμ`
(`setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp` in the namespace
`TauCeti.SmoothAlmostComplexStructure`)
for a `1`-form `f` supported in `U`: each becomes an integral over `φ '' (U ∩ Ω)` for the Haar
measure of `b'`, with density `κ`. On the left, `⟪∂̄u, f⟫` is moreover written in the frame as
`∑ j, conj (∂̄_{X j z} (u ∘ φ.symm)) * Fⱼ z` when `f` has type `(0,1)`, the derivatives being
conjugate Wirtinger derivatives at `z` in the constant directions `X j z`.

Both readings are the library's change of variables
`TauCeti.setIntegral_riemannianVolume_eq_setIntegral_extChartAt_image_inter`, since the integrands
vanish off the support of `f`; the second uses that `ϑ_ψ f` does
(`TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFun_eq_zero`). The frame expansion of the
first integrand is
`SymplecticGeometry.complexAlternatingFormInner_dbarFunction_eq_sum_unitaryCoframeCutoffForm`.
Neither reading needs `u` or `ψ` to be smooth.

From the two readings, the file then computes `ϑ_ψ f` pointwise in the chart, for `ψ` smooth
on `Ω` and `f` of type `(0,1)` with compact support in `U ∩ Ω`:
`ϑ_ψ f (φ.symm z) = -∑ j, δⱼ Fⱼ z - ∑ j, div_j z * Fⱼ z` on `φ '' (U ∩ Ω)`, where
`δⱼ F = ∂_{X j} F - (∂_{X j} (ψ ∘ φ.symm)) F` and
`div_j = SymplecticGeometry.unitaryCoframeDualDiv b p j`
is `∂_{X j} log κ` plus the complex trace of `∂X j`, for `b' = Module.finBasis ℝ E`. Test
both sides against a real test function `g₀` on `φ '' (U ∩ Ω)`, written as `u₀ ∘ φ.symm`
(Tau Ceti's `TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq`): the two readings
agree, and the flat weighted integration by parts along each `X j`
(`SymplecticGeometry.integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg_trace_mul_of_contDiffOn`)
for the weight `ψ ∘ φ.symm - log κ`, whose exponential carries the density `κ`, moves the
derivative off `u₀`. Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` and
continuity conclude, as in `Dbar/WeakFormalAdjoint.lean`. The coefficients `div_j` do not
depend on `ψ` or `f`, and are bounded on `φ '' U` since they are continuous on the chart
target, which contains the compact set `φ '' closure U`.

## Main results

* `SymplecticGeometry.setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp_eq_extChartAt`:
  the reading in `φ` of `∫_Ω ⟪∂̄u, f⟫ e^{-ψ} dμ`, in the unitary coframe.
* `SymplecticGeometry.setIntegral_conj_mul_dbarFormalAdjointFun_mul_exp_eq_extChartAt`: the
  reading in `φ` of `∫_Ω conj u · ϑ_ψ f · e^{-ψ} dμ`.
* `SymplecticGeometry.unitaryCoframeDualDiv`: the divergence of the dual frame vector `X j` in
  the chart, for the volume of `M`, with `SymplecticGeometry.continuousOn_unitaryCoframeDualDiv`
  and the bound `SymplecticGeometry.exists_norm_unitaryCoframeDualDiv_le`.
* `SymplecticGeometry.continuousOn_trace_wirtingerDeriv_unitaryCoframeDualAt`: the trace part of
  `SymplecticGeometry.unitaryCoframeDualDiv` is continuous on the chart target.
* `SymplecticGeometry.wirtingerDeriv_comp_extChartAt_symm_sub_log_riemannianJacobian`: the
  Wirtinger derivative of the weight `ψ ∘ φ.symm - log κ` splits on `φ '' (U ∩ Ω)`.
* `SymplecticGeometry.dbarFormalAdjointFun_extChartAt_symm_eq_sum`: the pointwise formula for
  `ϑ_ψ f` in the unitary coframe.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §4.1 and §5.2.
-/

public section

noncomputable section

open Bundle Set TauCeti MeasureTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {ι ι' : Type*} [Fintype ι'] [DecidableEq ι']

namespace SymplecticGeometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (b : Module.Basis ι ℂ E) (p : M)

-- Named, as is the instance below: the automatic names would be those of the same instances of
-- `Dbar/CoframeTwoForm.lean`, and `Dbar/CoframeIntegral.lean` imports both files.
local instance instIsManifoldCoframeFormalAdjoint : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instIsContinuousRiemannianBundleCoframeFormalAdjoint :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- **The weighted adjoint side of `∂̄`, read in a holomorphic chart.** Let `Ω` be open, `ψ` any
weight and `f` a smooth complex `1`-form whose support lies in `U = unitaryCoframeDomain E p`.
Then `∫_Ω conj u · ϑ_ψ f · e^{-ψ} dμ` is the integral over `φ '' (U ∩ Ω)`, for the Haar measure of
a real basis `b'` of `E`, of the same integrand at `φ.symm z` weighted by the Riemannian Jacobian
of `φ.symm`, where `φ` is the extended chart at `p`. -/
theorem setIntegral_conj_mul_dbarFormalAdjointFun_mul_exp_eq_extChartAt {Ω : Set M}
    (hΩ : IsOpen Ω) (b' : Module.Basis ι' ℝ E) (ψ : M → ℝ) {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p) (u : M → ℂ) :
    ∫ x in Ω, conj (u x) *
        (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f x *
        Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ z in extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω),
        riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z •
          (conj (u ((extChartAt 𝓘(ℝ, E) p).symm z)) *
            (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f
              ((extChartAt 𝓘(ℝ, E) p).symm z) *
            Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) p).symm z))) ∂b'.addHaar :=
  setIntegral_riemannianVolume_eq_setIntegral_extChartAt_image_inter hΩ b' p
    (by simpa only [extChartAt_source] using unitaryCoframeDomain_subset_source p)
    fun _ _ hy ↦ by
      rw [SmoothAlmostComplexStructure.dbarFormalAdjointFun_eq_zero _ ψ fun h ↦ hy (hfU h),
        mul_zero, zero_mul]

variable [T2Space M] [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]

/-- **The weighted pairing with `∂̄u`, read in a holomorphic chart in the unitary coframe.** Let
`Ω` be open, `ψ` any weight and `f` a smooth complex `1`-form of type `(0,1)` whose support lies in
`U = unitaryCoframeDomain E p`. Then for every `u : M → ℂ`, `∫_Ω ⟪∂̄u, f⟫ e^{-ψ} dμ` is the integral
over `φ '' (U ∩ Ω)`, for the Haar measure of a real basis `b'` of `E` and with the Riemannian
Jacobian `κ` of `φ.symm` as density, of
`∑ j, conj (∂̄_{X j z} (u ∘ φ.symm)) * Fⱼ z * e^{-ψ (φ.symm z)}`, where `φ` is the extended chart
at `p`, `X j z = unitaryCoframeDualAt b p j z`, `∂̄_v` is the conjugate
Wirtinger derivative in the direction `v`, and `Fⱼ z = ⟪ω j, f⟫ (φ.symm z)` for
`ω j = unitaryCoframeCutoffForm b p j`. -/
theorem setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp_eq_extChartAt {Ω : Set M}
    (hΩ : IsOpen Ω) (b' : Module.Basis ι' ℝ E) (ψ : M → ℝ) {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p) (u : M → ℂ) :
    ∫ x in Ω, complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ (0 : Fin 1)
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction u x)) (f.val x) *
        Real.exp (-ψ x) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ z in extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω),
        riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z •
          ((∑ j, conj (conjWirtingerDeriv (u ∘ (extChartAt 𝓘(ℝ, E) p).symm) z
              (unitaryCoframeDualAt b p j z)) *
            complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
              ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z))
              (f.val ((extChartAt 𝓘(ℝ, E) p).symm z))) *
            Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) p).symm z))) ∂b'.addHaar := by
  have hsub : unitaryCoframeDomain E p ⊆ (extChartAt 𝓘(ℝ, E) p).source := by
    simpa only [extChartAt_source] using unitaryCoframeDomain_subset_source p
  rw [setIntegral_riemannianVolume_eq_setIntegral_extChartAt_image_inter hΩ b' p hsub
    fun y _ hy ↦ by
      have h0 : f.val y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hfU h)
      rw [h0, map_zero, zero_mul]]
  have hmeas : MeasurableSet (extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :=
    ((isOpen_unitaryCoframeDomain p).inter hΩ).measurableSet.image_extChartAt p
      (inter_subset_left.trans hsub)
  refine setIntegral_congr_fun hmeas fun z hz ↦ ?_
  rw [complexAlternatingFormInner_dbarFunction_eq_sum_unitaryCoframeCutoffForm b p
    (image_mono inter_subset_left hz) u ((SmoothForm.isOfType_iff_forall.1 hf).2 _)]

/-- The holomorphic divergence of the `j`-th vector field `X j = unitaryCoframeDualAt b p j` of
the frame dual to the unitary coframe, read in the extended chart `φ` at `p`, for the density
`κ` of the volume of `M` in the chart: at a point `z`, it is the Wirtinger derivative of
`log κ` at `z` in the direction `X j z` plus the complex trace of the Wirtinger derivative
`∂X j (z)`, where `κ` is the Riemannian Jacobian of `φ.symm` in the basis
`Module.finBasis ℝ E`. It is the coefficient of the zeroth-order term of the weighted formal
adjoint of `∂̄` in the unitary coframe
(`SymplecticGeometry.dbarFormalAdjointFun_extChartAt_symm_eq_sum`). -/
def unitaryCoframeDualDiv (j : ι) (z : E) : ℂ :=
  wirtingerDeriv (fun y ↦ (Real.log (riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E)
      (extChartAt 𝓘(ℝ, E) p).symm y) : ℂ)) z (unitaryCoframeDualAt b p j z) +
    LinearMap.trace ℂ E (wirtingerDeriv (unitaryCoframeDualAt b p j) z)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [T2Space M] in
/-- The definition of `unitaryCoframeDualDiv`. -/
theorem unitaryCoframeDualDiv_def (j : ι) (z : E) :
    unitaryCoframeDualDiv b p j z =
      wirtingerDeriv (fun y ↦ (Real.log (riemannianJacobian (I := 𝓘(ℝ, E))
          (Module.finBasis ℝ E) (extChartAt 𝓘(ℝ, E) p).symm y) : ℂ)) z
          (unitaryCoframeDualAt b p j z) +
        LinearMap.trace ℂ E (wirtingerDeriv (unitaryCoframeDualAt b p j) z) :=
  (rfl)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [T2Space M] in
/-- The complex traces `z ↦ tr_ℂ (∂X j)(z)` of the Wirtinger derivatives of the dual frame
`X j = unitaryCoframeDualAt b p j`, the second summand of `unitaryCoframeDualDiv b p j`, are
continuous on the target of the chart at `p`. -/
theorem continuousOn_trace_wirtingerDeriv_unitaryCoframeDualAt (j : ι) :
    ContinuousOn (fun z ↦ LinearMap.trace ℂ E (wirtingerDeriv (unitaryCoframeDualAt b p j) z))
      (extChartAt 𝓘(ℝ, E) p).target :=
  ((contDiffOn_unitaryCoframeDualAt b p j).of_le (m := 1) (by simp))
    |>.continuousOn_trace_wirtingerDeriv_of_isOpen (isOpen_extChartAt_target p)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [T2Space M] in
/-- For a smooth Riemannian metric, the divergences `unitaryCoframeDualDiv b p j` are continuous
on the target of the chart at `p`. -/
theorem continuousOn_unitaryCoframeDualDiv (j : ι) :
    ContinuousOn (unitaryCoframeDualDiv b p j) (extChartAt 𝓘(ℝ, E) p).target := by
  have hL : ContDiffOn ℝ ∞ (fun y ↦ (Real.log (riemannianJacobian (I := 𝓘(ℝ, E))
      (Module.finBasis ℝ E) (extChartAt 𝓘(ℝ, E) p).symm y) : ℂ)) (extChartAt 𝓘(ℝ, E) p).target :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_log_riemannianJacobian_extChartAt_symm (m := ∞) (n := ∞) (Module.finBasis ℝ E)
        p (by simp))
  exact (((hL.of_le (by simp)).continuousOn_wirtingerDeriv_apply_of_isOpen
    (isOpen_extChartAt_target p) (contDiffOn_unitaryCoframeDualAt b p j).continuousOn).add
    (continuousOn_trace_wirtingerDeriv_unitaryCoframeDualAt b p j)).congr
    fun z _ ↦ unitaryCoframeDualDiv_def b p j z

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- **The divergences of the dual frame are bounded.** For a smooth Riemannian metric, one
constant bounds `‖unitaryCoframeDualDiv b p j z‖` for all `j` and all `z` in the chart image of
`U = unitaryCoframeDomain E p`, whose closure is a compact subset of the chart source. -/
theorem exists_norm_unitaryCoframeDualDiv_le :
    ∃ C, ∀ j, ∀ z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p,
      ‖unitaryCoframeDualDiv b p j z‖ ≤ C := by
  choose C hC using fun j ↦ (isCompact_image_closure_unitaryCoframeDomain (E := E) p
    ).exists_bound_of_continuousOn ((continuousOn_unitaryCoframeDualDiv b p j).mono
      (image_closure_unitaryCoframeDomain_subset_target p))
  obtain ⟨C', hC'⟩ := Finite.exists_le C
  exact ⟨C', fun j z hz ↦ (hC j z (image_mono subset_closure hz)).trans (hC' j)⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [T2Space M] in
/-- For a weight `ψ` smooth on an open set `Ω`, the Wirtinger derivative of
`ψ ∘ φ.symm - log κ` at a point of `φ '' (U ∩ Ω)` is that of `ψ ∘ φ.symm` minus that of `log κ`,
where `φ` is the extended chart at `p`, `U = unitaryCoframeDomain E p` and `κ` is the Riemannian
Jacobian of `φ.symm` for `Module.finBasis ℝ E`. -/
theorem wirtingerDeriv_comp_extChartAt_symm_sub_log_riemannianJacobian {Ω : Set M}
    (hΩ : IsOpen Ω) {ψ : M → ℝ} (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) {y : E}
    (hy : y ∈ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :
    wirtingerDeriv (fun z ↦ ((ψ ((extChartAt 𝓘(ℝ, E) p).symm z) - Real.log
        (riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) (extChartAt 𝓘(ℝ, E) p).symm z) :
          ℝ) : ℂ)) y =
      wirtingerDeriv (fun z ↦ (ψ ((extChartAt 𝓘(ℝ, E) p).symm z) : ℂ)) y -
        wirtingerDeriv (fun z ↦ (Real.log (riemannianJacobian (I := 𝓘(ℝ, E))
          (Module.finBasis ℝ E) (extChartAt 𝓘(ℝ, E) p).symm z) : ℂ)) y := by
  have hDt := image_extChartAt_unitaryCoframeDomain_inter_subset_target (E := E) p Ω
  have hψ' : ContDiffOn ℝ ∞ (fun z ↦ ψ ((extChartAt 𝓘(ℝ, E) p).symm z))
      (extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :=
    contMDiffOn_iff_contDiffOn.1 (hψ.comp ((contMDiffOn_extChartAt_symm p).mono hDt) fun _ hz ↦
      (mapsTo_extChartAt_symm_image_unitaryCoframeDomain_inter (E := E) p Ω hz).2)
  simp only [Complex.ofReal_sub]
  exact wirtingerDeriv_sub (((Complex.ofRealCLM.contDiff.comp_contDiffOn hψ').differentiableOn
    (by simp)).differentiableAt
      ((isOpen_image_extChartAt_unitaryCoframeDomain_inter (E := E) p hΩ).mem_nhds hy))
    (((Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_log_riemannianJacobian_extChartAt_symm (m := ∞) (n := ∞)
        (Module.finBasis ℝ E) p (by simp))).differentiableOn (by simp)).differentiableAt
      ((isOpen_extChartAt_target p).mem_nhds (hDt hy)))

/-- A step of `SymplecticGeometry.dbarFormalAdjointFun_extChartAt_symm_eq_sum`: for `u` smooth,
the two readings in the chart of the weighted formal adjoint identity, written as integrals over
`E` of functions cut off outside `D = φ '' (U ∩ Ω)`, are equal, and both integrands are
integrable, since they are continuous on `D` and vanish off the compact set `φ '' tsupport f`. -/
private theorem integral_indicator_conj_mul_dbarFormalAdjointFun_mul_exp_eq {Ω : Set M}
    (hΩ : IsOpen Ω) {ψ : M → ℝ} (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω)
    {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p ∩ Ω)
    {u : M → ℂ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ u) :
    let φ := extChartAt 𝓘(ℝ, E) p
    let D := φ '' (unitaryCoframeDomain E p ∩ Ω)
    let κ : E → ℝ := riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) φ.symm
    let F : ι → E → ℂ := fun j y ↦ complexAlternatingFormInner
      (TangentSpace 𝓘(ℝ, E) (φ.symm y)) 1 ((unitaryCoframeCutoffForm b p j).val (φ.symm y))
      (f.val (φ.symm y))
    let e : E → ℂ := fun y ↦ (Real.exp (-ψ (φ.symm y)) : ℂ)
    let A : E → ℂ := D.indicator fun z ↦ κ z • (conj (u (φ.symm z)) *
      (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f (φ.symm z) *
        e z)
    let B : E → ℂ := D.indicator fun z ↦ κ z • ((∑ j, conj (conjWirtingerDeriv (u ∘ φ.symm) z
      (unitaryCoframeDualAt b p j z)) * F j z) * e z)
    Integrable A (Module.finBasis ℝ E).addHaar ∧ Integrable B (Module.finBasis ℝ E).addHaar ∧
      ∫ y, A y ∂(Module.finBasis ℝ E).addHaar = ∫ y, B y ∂(Module.finBasis ℝ E).addHaar := by
  intro φ D κ F e A B
  have hDt := image_extChartAt_unitaryCoframeDomain_inter_subset_target (E := E) p Ω
  have hDm : MeasurableSet D :=
    (isOpen_image_extChartAt_unitaryCoframeDomain_inter (E := E) p hΩ).measurableSet
  have hDs := mapsTo_extChartAt_symm_image_unitaryCoframeDomain_inter (E := E) p Ω
  have hK := isCompact_image_extChartAt_tsupport_of_subset_unitaryCoframeDomain p
    (hfU.trans inter_subset_left)
  have hKD : φ '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ D := image_mono hfU
  have hK0 {y : E} (hy : y ∈ D \ φ '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) :
      φ.symm y ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val :=
    fun h ↦ hy.2 ⟨_, h, φ.right_inv (hDt hy.1)⟩
  -- The factors `κ`, `e` and `φ.symm` are continuous on `D`.
  have hsymm : ContinuousOn φ.symm D := (continuousOn_extChartAt_symm p).mono hDt
  have hκe : ContinuousOn (fun z ↦ (κ z : ℂ)) D :=
    Complex.continuous_ofReal.comp_continuousOn ((contDiffOn_riemannianJacobian_extChartAt_symm
      (m := ∞) (n := ∞) (Module.finBasis ℝ E) p (by simp)).continuousOn.mono hDt)
  have he : ContinuousOn e D := Complex.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn (hψ.continuousOn.comp hsymm fun _ hy ↦ (hDs hy).2).neg)
  refine ⟨(integrable_indicator_iff hDm).2 (.of_forall_sdiff_eq_zero
    (ContinuousOn.integrableOn_compact hK (ContinuousOn.mono ?_ hKD)) hDm fun y hy ↦ ?_),
    (integrable_indicator_iff hDm).2 (.of_forall_sdiff_eq_zero
    (ContinuousOn.integrableOn_compact hK (ContinuousOn.mono ?_ hKD)) hDm fun y hy ↦ ?_), ?_⟩
  · simp only [Complex.real_smul]
    exact hκe.mul ((((Complex.continuous_conj.comp hu.continuous).comp_continuousOn hsymm).mul
      (((SmoothAlmostComplexStructure.ofComplexManifold E M).contMDiff_dbarFormalAdjointFun hΩ
        hψ (hfU.trans inter_subset_right)).continuous.comp_continuousOn hsymm)).mul he)
  · rw [SmoothAlmostComplexStructure.dbarFormalAdjointFun_eq_zero _ ψ (hK0 hy), mul_zero,
      zero_mul, smul_zero]
  · simp only [Complex.real_smul]
    refine hκe.mul ((continuousOn_finsetSum _ fun j _ ↦ ?_).mul he)
    exact ((Complex.continuous_conj.comp_continuousOn
      (((hu.contDiffOn_comp_extChartAt_symm p).of_le (by simp)
        ).continuousOn_conjWirtingerDeriv_apply_of_isOpen (isOpen_extChartAt_target p)
          (contDiffOn_unitaryCoframeDualAt b p j).continuousOn)).mono hDt).mul
      ((((unitaryCoframeCutoffForm b p j).isSmoothForm.contMDiff_complexAlternatingFormInner
        f.isSmoothForm).contDiffOn_comp_extChartAt_symm p).continuousOn.mono hDt)
  · have h0 : f.val (φ.symm y) = 0 := image_eq_zero_of_notMem_tsupport (hK0 hy)
    simp [F, h0]
  · have h2 := (SmoothAlmostComplexStructure.ofComplexManifold E M
      ).setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp hΩ hψ
      (hasCompactSupport_of_tsupport_subset_unitaryCoframeDomain p (hfU.trans inter_subset_left))
      (hfU.trans inter_subset_right) hu.contMDiffOn
    rw [setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp_eq_extChartAt b p hΩ
        (Module.finBasis ℝ E) ψ hf (hfU.trans inter_subset_left) u,
      setIntegral_conj_mul_dbarFormalAdjointFun_mul_exp_eq_extChartAt p hΩ
        (Module.finBasis ℝ E) ψ (hfU.trans inter_subset_left) u, ← integral_indicator hDm,
      ← integral_indicator hDm] at h2
    exact h2.symm

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [Fintype ι] in
/-- A step of `SymplecticGeometry.dbarFormalAdjointFun_extChartAt_symm_eq_sum`: the coefficient
`Fⱼ` of a `1`-form `f` supported in `U ∩ Ω`, cut off outside `D = φ '' (U ∩ Ω)`, is smooth on
`D` and has compact support inside `D`, namely inside `φ '' tsupport f`. -/
private theorem contDiffOn_indicator_complexAlternatingFormInner {Ω : Set M}
    {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p ∩ Ω) (j : ι) :
    let φ := extChartAt 𝓘(ℝ, E) p
    let D := φ '' (unitaryCoframeDomain E p ∩ Ω)
    let Fh : E → ℂ := D.indicator fun y ↦ complexAlternatingFormInner
      (TangentSpace 𝓘(ℝ, E) (φ.symm y)) 1 ((unitaryCoframeCutoffForm b p j).val (φ.symm y))
      (f.val (φ.symm y))
    ContDiffOn ℝ ∞ Fh D ∧ HasCompactSupport Fh ∧ tsupport Fh ⊆ D := by
  intro φ D Fh
  have hDt := image_extChartAt_unitaryCoframeDomain_inter_subset_target (E := E) p Ω
  have hK := isCompact_image_extChartAt_tsupport_of_subset_unitaryCoframeDomain p
    (hfU.trans inter_subset_left)
  have h0 (y : E) (hy : y ∉ φ '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) : Fh y = 0 := by
    by_cases hyD : y ∈ D
    · have h0 : f.val (φ.symm y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨_, h, φ.right_inv (hDt hyD)⟩
      simp only [Fh, indicator_of_mem hyD, h0, map_zero]
    · exact indicator_of_notMem hyD _
  have hts : tsupport Fh ⊆ φ '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val :=
    closure_minimal (Function.support_subset_iff'.2 h0) hK.isClosed
  exact ⟨((((unitaryCoframeCutoffForm b p j).isSmoothForm.contMDiff_complexAlternatingFormInner
      f.isSmoothForm).contDiffOn_comp_extChartAt_symm p).mono hDt).congr
      fun _ hy ↦ indicator_of_mem hy _,
    hK.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans (image_mono hfU)⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- A step of `SymplecticGeometry.dbarFormalAdjointFun_extChartAt_symm_eq_sum`: pointwise, the
integrand tested against `g₀ = u ∘ φ.symm` is the difference of the two readings of the
weighted formal adjoint identity plus the sum over `j` of the two sides of the flat integration
by parts along `X j` for the weight `Φ = ψ ∘ φ.symm - log κ`, whose exponential is `κ e^{-ψ}`. -/
private theorem smul_dbarFormalAdjointFun_sub_sum_eq {Ω : Set M} (hΩ : IsOpen Ω) {ψ : M → ℝ}
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) (f : SmoothForm 𝓘(ℝ, E) M ℂ 1) {g₀ : E → ℝ}
    (hg₀D : tsupport g₀ ⊆ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) {u : M → ℂ}
    (hu : ∀ z ∈ (extChartAt 𝓘(ℝ, E) p).target, u ((extChartAt 𝓘(ℝ, E) p).symm z) = g₀ z)
    (y : E) :
    let φ := extChartAt 𝓘(ℝ, E) p
    let D := φ '' (unitaryCoframeDomain E p ∩ Ω)
    let κ : E → ℝ := riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) φ.symm
    let X := unitaryCoframeDualAt b p
    let F : ι → E → ℂ := fun j y ↦ complexAlternatingFormInner
      (TangentSpace 𝓘(ℝ, E) (φ.symm y)) 1 ((unitaryCoframeCutoffForm b p j).val (φ.symm y))
      (f.val (φ.symm y))
    let ψ' : E → ℝ := fun y ↦ ψ (φ.symm y)
    let Φ : E → ℝ := fun y ↦ ψ' y - Real.log (κ y)
    let w : E → ℂ := fun y ↦ (g₀ y : ℂ)
    let H : E → ℂ := fun y ↦
      (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f (φ.symm y)
    let e : E → ℂ := fun y ↦ (Real.exp (-ψ' y) : ℂ)
    g₀ y • (κ y • ((H y - (-∑ j, (wirtingerDeriv (F j) y (X j y) -
        wirtingerDeriv (fun y ↦ (ψ' y : ℂ)) y (X j y) * F j y) -
        ∑ j, unitaryCoframeDualDiv b p j y * F j y)) * e y)) =
      D.indicator (fun z ↦ κ z • (conj (u (φ.symm z)) * H z * e z)) y -
        D.indicator (fun z ↦ κ z • ((∑ j, conj (conjWirtingerDeriv (u ∘ φ.symm) z (X j z)) *
          F j z) * e z)) y +
        ∑ j, ((wirtingerDeriv (D.indicator (F j)) y (X j y) -
            wirtingerDeriv (fun z ↦ (Φ z : ℂ)) y (X j y) * D.indicator (F j) y) * conj (w y) *
              (Real.exp (-Φ y) : ℂ) +
          D.indicator (F j) y * (conj (conjWirtingerDeriv w y (X j y)) +
            LinearMap.trace ℂ E (wirtingerDeriv (X j) y) * conj (w y)) *
              (Real.exp (-Φ y) : ℂ)) := by
  intro φ D κ X F ψ' Φ w H e
  by_cases hy : y ∉ D
  · have hg : g₀ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hg₀D h)
    simp [hg, indicator_of_notMem hy, w]
  rw [not_not] at hy
  have hDt := image_extChartAt_unitaryCoframeDomain_inter_subset_target (E := E) p Ω
  have hDo := isOpen_image_extChartAt_unitaryCoframeDomain_inter (E := E) p hΩ
  have hκ : 0 < κ y :=
    riemannianJacobian_pos _ (isInvertible_mfderiv_extChartAt_symm (hDt hy)).injective
  -- Derivatives at `y` only see the data near `y`, where `u ∘ φ.symm = w` and `F j` is not cut.
  have hn : D ∈ nhds y := hDo.mem_nhds hy
  have huw : conjWirtingerDeriv (u ∘ φ.symm) y = conjWirtingerDeriv w y :=
    Filter.EventuallyEq.conjWirtingerDeriv_eq (Filter.mem_of_superset hn fun z hz ↦ hu z (hDt hz))
  have hFw (j : ι) : wirtingerDeriv (D.indicator (F j)) y = wirtingerDeriv (F j) y :=
    Filter.EventuallyEq.wirtingerDeriv_eq (Filter.mem_of_superset hn fun _ hz ↦
      indicator_of_mem hz _)
  have hΦw : wirtingerDeriv (fun z ↦ (Φ z : ℂ)) y = wirtingerDeriv (fun z ↦ (ψ' z : ℂ)) y -
      wirtingerDeriv (fun z ↦ (Real.log (κ z) : ℂ)) y :=
    wirtingerDeriv_comp_extChartAt_symm_sub_log_riemannianJacobian p hΩ hψ hy
  have hexp : (Real.exp (-Φ y) : ℂ) = κ y * e y := by
    rw [show -Φ y = Real.log (κ y) + -ψ' y by simp only [Φ]; ring, Real.exp_add,
      Real.exp_log hκ, Complex.ofReal_mul]
  have hu' : conj (u (φ.symm y)) = g₀ y := by rw [hu y (hDt hy), Complex.conj_ofReal]
  have hterm (j : ι) : (wirtingerDeriv (D.indicator (F j)) y (X j y) -
        wirtingerDeriv (fun z ↦ (Φ z : ℂ)) y (X j y) * D.indicator (F j) y) * conj (w y) *
          (Real.exp (-Φ y) : ℂ) +
      D.indicator (F j) y * (conj (conjWirtingerDeriv w y (X j y)) +
        LinearMap.trace ℂ E (wirtingerDeriv (X j) y) * conj (w y)) * (Real.exp (-Φ y) : ℂ) =
      g₀ y * κ y * e y * (wirtingerDeriv (F j) y (X j y) -
          wirtingerDeriv (fun y ↦ (ψ' y : ℂ)) y (X j y) * F j y) +
        g₀ y * κ y * e y * (unitaryCoframeDualDiv b p j y * F j y) +
        κ y * e y * (conj (conjWirtingerDeriv w y (X j y)) * F j y) := by
    simp only [indicator_of_mem hy, hFw, hΦw, hexp, unitaryCoframeDualDiv_def, w,
      Complex.conj_ofReal, sub_apply]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp only [indicator_of_mem hy, huw, hu', Complex.real_smul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- The pointwise formula for `ϑ_ψ f` in the unitary coframe, tested against a real test
function `g₀` supported in `D = φ '' (U ∩ Ω)` and weighted by `κ e^{-ψ}`: both readings in the
chart of the weighted formal adjoint identity, for a function `u₀` with `u₀ ∘ φ.symm = g₀`, and
the flat integration by parts along each `X j` for the weight `ψ ∘ φ.symm - log κ`. -/
private theorem integral_smul_dbarFormalAdjointFun_sub_sum_eq_zero {Ω : Set M} (hΩ : IsOpen Ω)
    {ψ : M → ℝ} (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p ∩ Ω)
    {g₀ : E → ℝ} (hg₀ : ContDiff ℝ ∞ g₀) (hg₀c : HasCompactSupport g₀)
    (hg₀D : tsupport g₀ ⊆ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :
    ∫ y, g₀ y • (riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E)
        (extChartAt 𝓘(ℝ, E) p).symm y •
      (((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f
          ((extChartAt 𝓘(ℝ, E) p).symm y) -
        (-∑ j, (wirtingerDeriv (fun y ↦ complexAlternatingFormInner
              (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
              ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm y))
              (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) y (unitaryCoframeDualAt b p j y) -
            wirtingerDeriv (fun y ↦ (ψ ((extChartAt 𝓘(ℝ, E) p).symm y) : ℂ)) y
              (unitaryCoframeDualAt b p j y) * complexAlternatingFormInner
              (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
              ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm y))
              (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) -
          ∑ j, unitaryCoframeDualDiv b p j y * complexAlternatingFormInner
              (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
              ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm y))
              (f.val ((extChartAt 𝓘(ℝ, E) p).symm y)))) *
        Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) p).symm y)))) ∂(Module.finBasis ℝ E).addHaar = 0 := by
  set φ := extChartAt 𝓘(ℝ, E) p
  set D := φ '' (unitaryCoframeDomain E p ∩ Ω)
  set κ : E → ℝ := riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) φ.symm
  set X := unitaryCoframeDualAt b p
  set F : ι → E → ℂ := fun j y ↦ complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) (φ.symm y)) 1
    ((unitaryCoframeCutoffForm b p j).val (φ.symm y)) (f.val (φ.symm y))
  set Φ : E → ℝ := fun y ↦ ψ (φ.symm y) - Real.log (κ y)
  set w : E → ℂ := fun y ↦ (g₀ y : ℂ)
  have hDt := image_extChartAt_unitaryCoframeDomain_inter_subset_target (E := E) p Ω
  have hDo := isOpen_image_extChartAt_unitaryCoframeDomain_inter (E := E) p hΩ
  have hΦ : ContDiffOn ℝ 1 Φ D :=
    ((contDiffOn_sub_log_riemannianJacobian_extChartAt_symm (n := ∞) (Module.finBasis ℝ E) p hψ
      (by simp)).mono fun _ hy ↦ ⟨hDt hy,
        mapsTo_extChartAt_symm_image_unitaryCoframeDomain_inter (E := E) p Ω hy |>.2⟩).of_le
      (by simp)
  have hX (j : ι) : ContDiffOn ℝ 1 (X j) D :=
    ((contDiffOn_unitaryCoframeDualAt b p j).mono hDt).of_le (by simp)
  have hw : ContDiff ℝ ∞ w := Complex.ofRealCLM.contDiff.comp hg₀
  -- A function `u₀` on `M` that reads `g₀` in the chart.
  obtain ⟨u₀, hu₀, -, -, hu₀φ⟩ := Manifold.exists_contMDiff_comp_extChartAt_symm_eq
    (I := 𝓘(ℝ, E)) (c := p) hw (hg₀c.comp_left Complex.ofReal_zero)
    ((tsupport_comp_subset Complex.ofReal_zero g₀).trans (hg₀D.trans hDt))
  obtain ⟨hAi, hBi, hAB⟩ :=
    integral_indicator_conj_mul_dbarFormalAdjointFun_mul_exp_eq b p hΩ hψ hf hfU hu₀
  have hFh := contDiffOn_indicator_complexAlternatingFormInner b p hfU
  set A : E → ℂ := D.indicator fun z ↦ κ z • (conj (u₀ (φ.symm z)) *
    (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f (φ.symm z) *
      (Real.exp (-ψ (φ.symm z)) : ℂ))
  set B : E → ℂ := D.indicator fun z ↦ κ z • ((∑ j, conj (conjWirtingerDeriv (u₀ ∘ φ.symm) z
    (X j z)) * F j z) * (Real.exp (-ψ (φ.symm z)) : ℂ))
  -- The two sides of the flat integration by parts along `X j`, for the weight `Φ`.
  set C : ι → E → ℂ := fun j z ↦ (wirtingerDeriv (D.indicator (F j)) z (X j z) -
    wirtingerDeriv (fun y ↦ (Φ y : ℂ)) z (X j z) * D.indicator (F j) z) * conj (w z) *
      (Real.exp (-Φ z) : ℂ)
  set R : ι → E → ℂ := fun j z ↦ D.indicator (F j) z * (conj (conjWirtingerDeriv w z (X j z)) +
    LinearMap.trace ℂ E (wirtingerDeriv (X j) z) * conj (w z)) * (Real.exp (-Φ z) : ℂ)
  have hCi (j : ι) : Integrable (C j) (Module.finBasis ℝ E).addHaar :=
    integrable_wirtingerDeriv_sub_mul_conj_mul_exp_of_contDiffOn hDo hΦ (hX j).continuousOn
      ((hFh j).1.of_le (by simp)) hw.continuous.continuousOn (hFh j).2.1 (hFh j).2.2
  have hRi (j : ι) : Integrable (R j) (Module.finBasis ℝ E).addHaar :=
    integrable_mul_conj_conjWirtingerDeriv_add_trace_mul_exp_of_contDiffOn hDo hΦ.continuousOn
      (hX j) (hFh j).1.continuousOn (hw.of_le (by simp)).contDiffOn (hFh j).2.1 (hFh j).2.2
  have hflat (j : ι) : ∫ z, C j z ∂(Module.finBasis ℝ E).addHaar =
      -∫ z, R j z ∂(Module.finBasis ℝ E).addHaar :=
    integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg_trace_mul_of_contDiffOn hDo hΦ (hX j)
      ((hFh j).1.of_le (by simp)) (hw.of_le (by simp)).contDiffOn (hFh j).2.1 (hFh j).2.2
  have hCR : Integrable (fun y ↦ ∑ j, (C j y + R j y)) (Module.finBasis ℝ E).addHaar :=
    integrable_finsetSum _ fun j _ ↦ (hCi j).add (hRi j)
  calc _ = ∫ y, (A y - B y + ∑ j, (C j y + R j y)) ∂(Module.finBasis ℝ E).addHaar :=
        integral_congr_ae (Filter.Eventually.of_forall
          (smul_dbarFormalAdjointFun_sub_sum_eq b p hΩ hψ f hg₀D hu₀φ))
    _ = 0 := by
      rw [integral_add (f := fun y ↦ A y - B y) (hAi.sub hBi) hCR, integral_sub hAi hBi, hAB,
        sub_self, zero_add,
        integral_finsetSum (f := fun j y ↦ C j y + R j y) _ fun j _ ↦ (hCi j).add (hRi j)]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [integral_add (hCi j) (hRi j), hflat j, neg_add_cancel]

/-- **The weighted formal adjoint of `∂̄` in the unitary coframe of a holomorphic chart.** Let
`Ω ⊆ M` be open, `ψ` a weight smooth on `Ω`, and `f` a smooth complex `1`-form of type `(0,1)`
with support contained in `U ∩ Ω`, where `U = unitaryCoframeDomain E p` (so that the support of
`f` is compact). Write `φ` for
the extended chart at `p`, `X j = unitaryCoframeDualAt b p j` for the frame dual to the unitary
coframe and `Fⱼ = ⟪ω j, f⟫ ∘ φ.symm` for the coefficients of `f` in the cut-off unitary coframe
`ω j = unitaryCoframeCutoffForm b p j`, read in the chart. Then at every point `z` of
`φ '' (U ∩ Ω)`,
`ϑ_ψ f (φ.symm z) = -∑ j, δⱼ Fⱼ z - ∑ j, div_j z * Fⱼ z`,
where `δⱼ F z = ∂F(z) (X j z) - ∂(ψ ∘ φ.symm)(z) (X j z) * F z` is the Wirtinger derivative along
`X j` twisted by the weight, and `div_j = unitaryCoframeDualDiv b p j` is the divergence of
`X j` for the volume of `M`, which depends neither on `ψ` nor on `f`, and is bounded on
`φ '' U` (`SymplecticGeometry.exists_norm_unitaryCoframeDualDiv_le`). The main term carries no
conjugation. -/
theorem dbarFormalAdjointFun_extChartAt_symm_eq_sum {Ω : Set M} (hΩ : IsOpen Ω) {ψ : M → ℝ}
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p ∩ Ω) {z : E}
    (hz : z ∈ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :
    (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f
        ((extChartAt 𝓘(ℝ, E) p).symm z) =
      -∑ j, (wirtingerDeriv (fun y ↦ complexAlternatingFormInner
            (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
            ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm y))
            (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) z (unitaryCoframeDualAt b p j z) -
          wirtingerDeriv (fun y ↦ (ψ ((extChartAt 𝓘(ℝ, E) p).symm y) : ℂ)) z
            (unitaryCoframeDualAt b p j z) * complexAlternatingFormInner
            (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
            ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z))
            (f.val ((extChartAt 𝓘(ℝ, E) p).symm z))) -
        ∑ j, unitaryCoframeDualDiv b p j z * complexAlternatingFormInner
            (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
            ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z))
            (f.val ((extChartAt 𝓘(ℝ, E) p).symm z)) := by
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set φ := extChartAt 𝓘(ℝ, E) p
  set D := φ '' (unitaryCoframeDomain E p ∩ Ω)
  set κ : E → ℝ := riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) φ.symm
  set X := unitaryCoframeDualAt b p
  set F : ι → E → ℂ := fun j y ↦ complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) (φ.symm y)) 1
    ((unitaryCoframeCutoffForm b p j).val (φ.symm y)) (f.val (φ.symm y))
  set ψ' : E → ℝ := fun y ↦ ψ (φ.symm y)
  set H : E → ℂ := fun y ↦ J.dbarFormalAdjointFun ψ f (φ.symm y)
  set G : E → ℂ := fun y ↦ -∑ j, (wirtingerDeriv (F j) y (X j y) -
    wirtingerDeriv (fun y ↦ (ψ' y : ℂ)) y (X j y) * F j y) -
      ∑ j, unitaryCoframeDualDiv b p j y * F j y
  set e : E → ℂ := fun y ↦ (Real.exp (-ψ' y) : ℂ)
  have hDt := image_extChartAt_unitaryCoframeDomain_inter_subset_target (E := E) p Ω
  have hDo := isOpen_image_extChartAt_unitaryCoframeDomain_inter (E := E) p hΩ
  have hDm : MeasurableSet D := hDo.measurableSet
  have hsymmc : ContinuousOn φ.symm D := (continuousOn_extChartAt_symm p).mono hDt
  have hψ' : ContDiffOn ℝ ∞ ψ' D := contMDiffOn_iff_contDiffOn.1
    (hψ.comp ((contMDiffOn_extChartAt_symm p).mono hDt) fun _ hy ↦
      (mapsTo_extChartAt_symm_image_unitaryCoframeDomain_inter (E := E) p Ω hy).2)
  have hXc (j : ι) : ContinuousOn (X j) D :=
    (contDiffOn_unitaryCoframeDualAt b p j).continuousOn.mono hDt
  have hFs (j : ι) : ContDiffOn ℝ ∞ (F j) D :=
    (((unitaryCoframeCutoffForm b p j).isSmoothForm.contMDiff_complexAlternatingFormInner
      f.isSmoothForm).contDiffOn_comp_extChartAt_symm p).mono hDt
  -- `κ (H - G) e` is continuous on `D` and vanishes there against every test function.
  set Ψ : E → ℂ := fun y ↦ κ y • ((H y - G y) * e y)
  have hGc : ContinuousOn G D :=
    (continuousOn_finsetSum _ fun j _ ↦ (((hFs j).of_le
      (by simp)).continuousOn_wirtingerDeriv_apply_of_isOpen hDo (hXc j)).sub
        ((((Complex.ofRealCLM.contDiff.comp_contDiffOn hψ').of_le
          (by simp)).continuousOn_wirtingerDeriv_apply_of_isOpen hDo (hXc j)).mul
            (hFs j).continuousOn)).neg.sub (continuousOn_finsetSum _ fun j _ ↦
      ((continuousOn_unitaryCoframeDualDiv b p j).mono hDt).mul (hFs j).continuousOn)
  have hΨc : ContinuousOn Ψ D := by
    simp only [Ψ, Complex.real_smul]
    exact (Complex.continuous_ofReal.comp_continuousOn
      ((contDiffOn_riemannianJacobian_extChartAt_symm (m := ∞) (n := ∞) (Module.finBasis ℝ E) p
        (by simp)).continuousOn.mono hDt)).mul
      ((((J.contMDiff_dbarFormalAdjointFun hΩ hψ
        (hfU.trans inter_subset_right)).continuous.comp_continuousOn hsymmc).sub hGc).mul
        (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
          hψ'.continuousOn.neg)))
  have h0 := hDo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (Module.finBasis ℝ E).addHaar)
    (hΨc.locallyIntegrableOn hDm) fun g hg hgc hgD ↦
      integral_smul_dbarFormalAdjointFun_sub_sum_eq_zero b p hΩ hψ hf hfU hg hgc hgD
  have hΨz := Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hDm).2 h0) hDo hΨc
    continuousOn_const hz
  have hκz : (κ z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2
      (riemannianJacobian_pos _ (isInvertible_mfderiv_extChartAt_symm (hDt hz)).injective).ne'
  have hez : e z ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  simp only [Ψ, Complex.real_smul, mul_eq_zero, hez, or_false,
    sub_eq_zero] at hΨz
  exact hΨz.resolve_left hκz

end SymplecticGeometry

end
