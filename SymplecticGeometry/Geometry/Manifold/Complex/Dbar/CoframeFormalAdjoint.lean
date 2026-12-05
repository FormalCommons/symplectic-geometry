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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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

## Main results

* `SymplecticGeometry.setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp_eq_extChartAt`:
  the reading in `φ` of `∫_Ω ⟪∂̄u, f⟫ e^{-ψ} dμ`, in the unitary coframe.
* `SymplecticGeometry.setIntegral_conj_mul_dbarFormalAdjointFun_mul_exp_eq_extChartAt`: the
  reading in `φ` of `∫_Ω conj u · ϑ_ψ f · e^{-ψ} dμ`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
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

local instance : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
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
/-- The divergence of the `j`-th vector field `X j = unitaryCoframeDualAt b p j` of the frame dual
to the unitary coframe, read in the extended chart `φ` at `p`, for the volume of `M`: at a point
`z` of the chart target, it is the derivative of `log κ` along `X j z` plus the complex trace of
`∂X j (z)`, where `κ` is the Riemannian Jacobian of `φ.symm` in the basis
`Module.finBasis ℝ E` and both derivatives are Wirtinger derivatives. It is the coefficient
that the volume of `M` adds to the weighted formal adjoint of `∂̄` in the unitary coframe
(`SymplecticGeometry.dbarFormalAdjointFun_extChartAt_symm_eq_sum`). -/
def unitaryCoframeDualDiv (j : ι) (z : E) : ℂ :=
  wirtingerDeriv (fun y ↦ (Real.log (riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E)
      (extChartAt 𝓘(ℝ, E) p).symm y) : ℂ)) z (unitaryCoframeDualAt b p j z) +
    LinearMap.trace ℂ E (wirtingerDeriv (unitaryCoframeDualAt b p j) z)

/-- The definition of `unitaryCoframeDualDiv`. -/
theorem unitaryCoframeDualDiv_def (j : ι) (z : E) :
    unitaryCoframeDualDiv b p j z =
      wirtingerDeriv (fun y ↦ (Real.log (riemannianJacobian (I := 𝓘(ℝ, E))
          (Module.finBasis ℝ E) (extChartAt 𝓘(ℝ, E) p).symm y) : ℂ)) z
          (unitaryCoframeDualAt b p j z) +
        LinearMap.trace ℂ E (wirtingerDeriv (unitaryCoframeDualAt b p j) z) :=
  (rfl)

/-- The Wirtinger derivative of a map of class `C¹` on an open set, along a vector field
continuous there, is continuous there. -/
private theorem continuousOn_wirtingerDeriv_apply {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] {g : E → W} {Y : E → E} {s : Set E} (hs : IsOpen s)
    (hg : ContDiffOn ℝ 1 g s) (hY : ContinuousOn Y s) :
    ContinuousOn (fun y ↦ wirtingerDeriv g y (Y y)) s := fun y hy ↦
  (((hg.contDiffAt (hs.mem_nhds hy)).wirtingerDeriv (m := 0) (by norm_num)).continuousAt.clm_apply
    ((hY y hy).continuousAt (hs.mem_nhds hy))).continuousWithinAt

/-- The conjugate Wirtinger derivative of a complex function of class `C¹` on an open set, along
a vector field continuous there, is continuous there. -/
private theorem continuousOn_conjWirtingerDeriv_apply {g : E → ℂ} {Y : E → E} {s : Set E}
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) (hY : ContinuousOn Y s) :
    ContinuousOn (fun y ↦ conjWirtingerDeriv g y (Y y)) s := by
  have h := continuousOn_wirtingerDeriv_apply hs
    ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn hg) hY
  refine (Complex.continuous_conj.comp_continuousOn h).congr fun y _ ↦ ?_
  have hc : ⇑(Complex.conjCLE : ℂ ≃L[ℝ] ℂ) ∘ g = fun y ↦ conj (g y) :=
    funext fun y ↦ Complex.conjCLE_apply (g y)
  rw [Function.comp_apply, hc, wirtingerDeriv_conj_comp_apply, starRingEnd_self_apply]
/-- The holomorphic divergence of a vector field of class `C¹` on an open set is continuous
there. -/
private theorem continuousOn_trace_wirtingerDeriv {Y : E → E} {s : Set E} (hs : IsOpen s)
    (hY : ContDiffOn ℝ 1 Y s) :
    ContinuousOn (fun y ↦ LinearMap.trace ℂ E (wirtingerDeriv Y y)) s := fun y hy ↦
  (continuous_trace.continuousAt.comp ((hY.contDiffAt (hs.mem_nhds hy)).wirtingerDeriv (m := 0)
    (by norm_num)).continuousAt).continuousWithinAt

/-- The Riemannian Jacobian of the inverse chart is smooth on the chart target. -/
private theorem contDiffOn_riemannianJacobian_finBasis :
    ContDiffOn ℝ ∞ (riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E)
      (extChartAt 𝓘(ℝ, E) p).symm) (extChartAt 𝓘(ℝ, E) p).target :=
  contDiffOn_riemannianJacobian_extChartAt_symm (n := ∞) (Module.finBasis ℝ E) p (by simp)

/-- The logarithm of the Riemannian Jacobian of the inverse chart is smooth on the chart
target. -/
private theorem contDiffOn_log_riemannianJacobian :
    ContDiffOn ℝ ∞ (fun y ↦ (Real.log (riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E)
      (extChartAt 𝓘(ℝ, E) p).symm y) : ℂ)) (extChartAt 𝓘(ℝ, E) p).target :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_riemannianJacobian_finBasis p).log
    fun _ hy ↦ (riemannianJacobian_pos _ (isInvertible_mfderiv_extChartAt_symm hy).injective).ne')

/-- For a smooth Riemannian metric, the divergences `unitaryCoframeDualDiv b p j` are continuous
on the target of the chart at `p`. -/
theorem continuousOn_unitaryCoframeDualDiv (j : ι) :
    ContinuousOn (unitaryCoframeDualDiv b p j) (extChartAt 𝓘(ℝ, E) p).target := by
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p
  have hX := (contDiffOn_unitaryCoframeDualAt b p j).of_le (m := 1) (by simp)
  exact ((continuousOn_wirtingerDeriv_apply ho ((contDiffOn_log_riemannianJacobian p).of_le
    (by simp)) hX.continuousOn).add (continuousOn_trace_wirtingerDeriv ho hX)).congr
    fun z _ ↦ unitaryCoframeDualDiv_def b p j z

/-- **The divergences of the dual frame are bounded.** For a smooth Riemannian metric, one
constant bounds `‖unitaryCoframeDualDiv b p j z‖` for all `j` and all `z` in the chart image of
`U = unitaryCoframeDomain E p`, whose closure is a compact subset of the chart source. -/
theorem exists_norm_unitaryCoframeDualDiv_le :
    ∃ C, ∀ j, ∀ z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p,
      ‖unitaryCoframeDualDiv b p j z‖ ≤ C := by
  have hsub : closure (unitaryCoframeDomain E p) ⊆ (extChartAt 𝓘(ℝ, E) p).source := by
    simpa only [extChartAt_source] using closure_unitaryCoframeDomain_subset_source p
  have hK : IsCompact (extChartAt 𝓘(ℝ, E) p '' closure (unitaryCoframeDomain E p)) :=
    (isCompact_closure_unitaryCoframeDomain p).image_of_continuousOn
      ((continuousOn_extChartAt p).mono hsub)
  have hKt : extChartAt 𝓘(ℝ, E) p '' closure (unitaryCoframeDomain E p) ⊆
      (extChartAt 𝓘(ℝ, E) p).target := (extChartAt 𝓘(ℝ, E) p).mapsTo.mono_left hsub |>.image_subset
  choose C hC using fun j ↦ hK.exists_bound_of_continuousOn
    ((continuousOn_unitaryCoframeDualDiv b p j).mono hKt)
  exact ⟨∑ j, max (C j) 0, fun j z hz ↦ (hC j z (image_mono subset_closure hz)).trans
    ((le_max_left _ _).trans (Finset.single_le_sum (f := fun j ↦ max (C j) 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)))⟩
/-- For a smooth Riemannian metric, the coefficient `⟪ω j, f⟫` of a smooth complex `1`-form `f` on
the `j`-th form `ω j = unitaryCoframeCutoffForm b p j` of the cut-off unitary coframe, read in the
extended chart at `p`, is smooth on the chart target. -/
theorem contDiffOn_complexAlternatingFormInner_unitaryCoframeCutoffForm_extChartAt_symm (j : ι)
    (f : SmoothForm 𝓘(ℝ, E) M ℂ 1) :
    ContDiffOn ℝ ∞ (fun y ↦ complexAlternatingFormInner
      (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
      ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm y))
      (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) (extChartAt 𝓘(ℝ, E) p).target :=
  contMDiffOn_iff_contDiffOn.1
    (((unitaryCoframeCutoffForm b p j).isSmoothForm.contMDiff_complexAlternatingFormInner
      f.isSmoothForm).comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
/-- The pointwise formula for `ϑ_ψ f` in the unitary coframe, tested against a real test
function `g₀` supported in `D = φ '' (U ∩ Ω)` and weighted by `κ e^{-ψ}`: both readings in the
chart of the weighted formal adjoint identity, for a function `u₀` with `u₀ ∘ φ.symm = g₀`, and
the flat integration by parts along each `X j` for the weight `ψ ∘ φ.symm - log κ`. -/
private theorem integral_smul_dbarFormalAdjointFun_sub_sum_eq_zero {Ω : Set M} (hΩ : IsOpen Ω)
    {ψ : M → ℝ} (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
    (hfc : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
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
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set φ := extChartAt 𝓘(ℝ, E) p
  set U := unitaryCoframeDomain E p
  set D := φ '' (U ∩ Ω) with hD
  set κ : E → ℝ := riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) φ.symm
  set X := unitaryCoframeDualAt b p
  set F : ι → E → ℂ := fun j y ↦ complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) (φ.symm y)) 1
    ((unitaryCoframeCutoffForm b p j).val (φ.symm y)) (f.val (φ.symm y)) with hF
  set ψ' : E → ℝ := fun y ↦ ψ (φ.symm y)
  set L : E → ℂ := fun y ↦ (Real.log (κ y) : ℂ)
  set Φ : E → ℝ := fun y ↦ ψ' y - Real.log (κ y)
  set Fh : ι → E → ℂ := fun j ↦ D.indicator (F j)
  set w : E → ℂ := fun y ↦ (g₀ y : ℂ)
  -- The chart image `D` of `U ∩ Ω`, and the smoothness of the data on it.
  have hUs : U ⊆ φ.source := by
    simpa only [U, φ, extChartAt_source] using unitaryCoframeDomain_subset_source p
  have hDt : D ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact φ.map_source (hUs hx.1)
  have hDo : IsOpen D :=
    ((isOpen_unitaryCoframeDomain p).inter hΩ).image_extChartAt p (inter_subset_left.trans hUs)
  have hDm : MeasurableSet D := hDo.measurableSet
  have hDs {y : E} (hy : y ∈ D) : φ.symm y ∈ U ∩ Ω := by
    obtain ⟨x, hx, rfl⟩ := hy
    rwa [φ.left_inv (hUs hx.1)]
  have hκ : ContDiffOn ℝ ∞ κ φ.target := contDiffOn_riemannianJacobian_finBasis p
  have hκpos {y : E} (hy : y ∈ φ.target) : 0 < κ y :=
    riemannianJacobian_pos _ (isInvertible_mfderiv_extChartAt_symm hy).injective
  have hFs (j : ι) : ContDiffOn ℝ ∞ (F j) φ.target :=
    contDiffOn_complexAlternatingFormInner_unitaryCoframeCutoffForm_extChartAt_symm b p j f
  have hψ' : ContDiffOn ℝ ∞ ψ' D := contMDiffOn_iff_contDiffOn.1
    (hψ.comp ((contMDiffOn_extChartAt_symm p).mono hDt) fun _ hy ↦ (hDs hy).2)
  have hΦ : ContDiffOn ℝ ∞ Φ D :=
    hψ'.sub ((hκ.mono hDt).log fun _ hy ↦ (hκpos (hDt hy)).ne')
  have hX (j : ι) : ContDiffOn ℝ ∞ (X j) φ.target := contDiffOn_unitaryCoframeDualAt b p j
  -- `Fh j` is `F j` cut off outside `D`; its support lies in the compact set `φ '' tsupport f`.
  have hK : IsCompact (φ '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) :=
    hfc.isCompact.image_of_continuousOn ((continuousOn_extChartAt p).mono
      (hfU.trans (inter_subset_left.trans hUs)))
  have hKD : φ '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ D := image_mono hfU
  have hFhD (j : ι) : EqOn (Fh j) (F j) D := fun _ hy ↦ indicator_of_mem hy _
  have hFhK (j : ι) (y : E) (hy : y ∉ φ '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val) :
      Fh j y = 0 := by
    by_cases hyD : y ∈ D
    · rw [hFhD j hyD]
      have h0 : f.val (φ.symm y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨_, h, φ.right_inv (hDt hyD)⟩
      simp only [F, h0, map_zero]
    · exact indicator_of_notMem hyD _
  have hFhts (j : ι) : tsupport (Fh j) ⊆ φ '' tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val :=
    closure_minimal (fun y hy ↦ by_contra fun h ↦ hy (hFhK j y h)) hK.isClosed
  have hFh (j : ι) : ContDiffOn ℝ ∞ (Fh j) D := ((hFs j).mono hDt).congr (hFhD j)
  -- A function `u₀` on `M` that reads `g₀` in the chart.
  have hw : ContDiff ℝ ∞ w := Complex.ofRealCLM.contDiff.comp hg₀
  have hwt : tsupport w ⊆ φ.target :=
    (tsupport_comp_subset Complex.ofReal_zero g₀).trans (hg₀D.trans hDt)
  obtain ⟨u₀, hu₀, -, -, hu₀φ⟩ := Manifold.exists_contMDiff_comp_extChartAt_symm_eq
    (I := 𝓘(ℝ, E)) (c := p) hw (hg₀c.comp_left Complex.ofReal_zero) hwt
  -- The weighted formal adjoint identity for `u₀` and `f`, read in the chart.
  have h2 := J.setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp hΩ hψ hfc
    (hfU.trans inter_subset_right) hu₀.contMDiffOn
  rw [setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp_eq_extChartAt b p hΩ
      (Module.finBasis ℝ E) ψ hf (hfU.trans inter_subset_left) u₀,
    setIntegral_conj_mul_dbarFormalAdjointFun_mul_exp_eq_extChartAt p hΩ (Module.finBasis ℝ E) ψ
      (hfU.trans inter_subset_left) u₀, ← integral_indicator hDm,
    ← integral_indicator hDm] at h2
  set H : E → ℂ := fun y ↦ J.dbarFormalAdjointFun ψ f (φ.symm y)
  set e : E → ℂ := fun y ↦ (Real.exp (-ψ' y) : ℂ)
  set A : E → ℂ := D.indicator fun z ↦ κ z • (conj (u₀ (φ.symm z)) * H z * e z)
  set B : E → ℂ := D.indicator fun z ↦
    κ z • ((∑ j, conj (conjWirtingerDeriv (u₀ ∘ φ.symm) z (X j z)) * F j z) * e z)
  set C : ι → E → ℂ := fun j z ↦ (wirtingerDeriv (Fh j) z (X j z) -
    wirtingerDeriv (fun y ↦ (Φ y : ℂ)) z (X j z) * Fh j z) * conj (w z) * (Real.exp (-Φ z) : ℂ)
  set R : ι → E → ℂ := fun j z ↦ Fh j z * (conj (conjWirtingerDeriv w z (X j z)) +
    LinearMap.trace ℂ E (wirtingerDeriv (X j) z) * conj (w z)) * (Real.exp (-Φ z) : ℂ)
  -- The flat integration by parts along `X j`, for the weight `Φ = ψ' - log κ`.
  have hflat (j : ι) : ∫ z, C j z ∂(Module.finBasis ℝ E).addHaar =
      -∫ z, R j z ∂(Module.finBasis ℝ E).addHaar :=
    integral_wirtingerDeriv_sub_mul_conj_mul_exp_eq_neg_trace_mul_of_contDiffOn hDo
      (hΦ.of_le (by simp)) (((hX j).mono hDt).of_le (by simp)) ((hFh j).of_le (by simp))
      (hw.of_le (by simp)).contDiffOn
      (HasCompactSupport.intro hK (hFhK j)) ((hFhts j).trans hKD)
  -- Derivatives at points of `D` only see the data near them.
  have hnD {y : E} (hy : y ∈ D) : D ∈ nhds y := hDo.mem_nhds hy
  have hu₀w {y : E} (hy : y ∈ D) : conjWirtingerDeriv (u₀ ∘ φ.symm) y = conjWirtingerDeriv w y :=
    Filter.EventuallyEq.conjWirtingerDeriv_eq (Filter.mem_of_superset (hnD hy)
      fun z hz ↦ hu₀φ z (hDt hz))
  have hFhw (j : ι) {y : E} (hy : y ∈ D) : wirtingerDeriv (Fh j) y = wirtingerDeriv (F j) y :=
    Filter.EventuallyEq.wirtingerDeriv_eq (Filter.mem_of_superset (hnD hy) (hFhD j))
  have hΦw {y : E} (hy : y ∈ D) : wirtingerDeriv (fun z ↦ (Φ z : ℂ)) y =
      wirtingerDeriv (fun z ↦ (ψ' z : ℂ)) y - wirtingerDeriv L y := by
    have h : (fun z ↦ (Φ z : ℂ)) = (fun z ↦ (ψ' z : ℂ)) - L :=
      funext fun z ↦ by simp only [Φ, L, Pi.sub_apply, Complex.ofReal_sub]
    have d₁ : DifferentiableAt ℝ (fun z ↦ (ψ' z : ℂ)) y :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hψ').differentiableOn (by simp)).differentiableAt
        (hnD hy)
    have d₂ : DifferentiableAt ℝ L y :=
      ((contDiffOn_log_riemannianJacobian p).differentiableOn (by simp)).differentiableAt
        ((isOpen_extChartAt_target p).mem_nhds (hDt hy))
    rw [h]
    exact wirtingerDeriv_sub d₁ d₂
  have hexp {y : E} (hy : y ∈ D) : (Real.exp (-Φ y) : ℂ) = κ y * e y := by
    have h : Real.exp (-Φ y) = κ y * Real.exp (-ψ' y) := by
      rw [show -Φ y = Real.log (κ y) + -ψ' y by simp only [Φ]; ring, Real.exp_add,
        Real.exp_log (hκpos (hDt hy))]
    simp only [e, h, Complex.ofReal_mul]
  have hg₀0 {y : E} (hy : y ∉ D) : g₀ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (hg₀D h)
  -- The integrand is `A - B + ∑ j, (C j + R j)`.
  have hpt (y : E) : g₀ y • (κ y • ((H y - (-∑ j, (wirtingerDeriv (F j) y (X j y) -
        wirtingerDeriv (fun y ↦ (ψ' y : ℂ)) y (X j y) * F j y) -
        ∑ j, unitaryCoframeDualDiv b p j y * F j y)) * e y)) =
      A y - B y + ∑ j, (C j y + R j y) := by
    by_cases hy : y ∈ D
    · have hsum : ∑ j, (C j y + R j y) =
          (g₀ y * κ y * e y) * ∑ j, (wirtingerDeriv (F j) y (X j y) -
            wirtingerDeriv (fun y ↦ (ψ' y : ℂ)) y (X j y) * F j y) +
          (g₀ y * κ y * e y) * ∑ j, unitaryCoframeDualDiv b p j y * F j y +
          κ y * e y * ∑ j, conj (conjWirtingerDeriv w y (X j y)) * F j y := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdiv : unitaryCoframeDualDiv b p j y = wirtingerDeriv L y (X j y) +
            LinearMap.trace ℂ E (wirtingerDeriv (X j) y) := unitaryCoframeDualDiv_def b p j y
        simp only [C, R, hFhD j hy, hFhw j hy, hΦw hy, hexp hy, hdiv, w, Complex.conj_ofReal,
          sub_apply]
        ring
      rw [hsum]
      have hu : conj (u₀ (φ.symm y)) = g₀ y := by
        rw [hu₀φ y (hDt hy), Complex.conj_ofReal]
      simp only [A, B, indicator_of_mem hy, hu₀w hy, hu, Complex.real_smul]
      ring
    · have hFh0 (j : ι) : Fh j y = 0 := indicator_of_notMem hy _
      simp [A, B, C, R, hg₀0 hy, hFh0, indicator_of_notMem hy, w]
  -- Integrability: each piece is continuous on `D` and vanishes off a compact subset of `D`.
  have hI (P : E → ℂ) (hP : ContinuousOn P D) {K' : Set E} (hK' : IsCompact K') (hK'D : K' ⊆ D)
      (h0 : ∀ y ∉ K', P y = 0) : Integrable P (Module.finBasis ℝ E).addHaar :=
    (hP.continuous_of_tsupport_subset hDo ((closure_minimal
      (Function.support_subset_iff'.2 h0) hK'.isClosed).trans hK'D)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK' h0)
  have hsymmc : ContinuousOn φ.symm D := (continuousOn_extChartAt_symm p).mono hDt
  have hκc : ContinuousOn (fun y ↦ (κ y : ℂ)) D :=
    Complex.continuous_ofReal.comp_continuousOn (hκ.continuousOn.mono hDt)
  have hec : ContinuousOn e D :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
      hψ'.continuousOn.neg)
  have hEc : ContinuousOn (fun y ↦ (Real.exp (-Φ y) : ℂ)) D :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
      hΦ.continuousOn.neg)
  have hFc (j : ι) : ContinuousOn (F j) D := (hFs j).continuousOn.mono hDt
  have hFhc (j : ι) : ContinuousOn (Fh j) D := (hFh j).continuousOn
  have hwc : ContinuousOn (fun y ↦ conj (w y)) D :=
    (Complex.continuous_conj.comp hw.continuous).continuousOn
  have hdw (j : ι) : ContinuousOn (fun y ↦ conj (conjWirtingerDeriv w y (X j y))) D :=
    Complex.continuous_conj.comp_continuousOn (continuousOn_conjWirtingerDeriv_apply hDo
      (hw.of_le (by simp)).contDiffOn ((hX j).continuousOn.mono hDt))
  have hAi : Integrable A (Module.finBasis ℝ E).addHaar := by
    refine hI A ?_ hg₀c hg₀D fun y hy ↦ ?_
    · refine ContinuousOn.congr (f := fun z ↦ κ z • (conj (u₀ (φ.symm z)) * H z * e z)) ?_
        fun z hz ↦ indicator_of_mem hz _
      simp only [Complex.real_smul]
      exact hκc.mul (((Complex.continuous_conj.comp hu₀.continuous).comp_continuousOn
        hsymmc).mul (((J.contMDiff_dbarFormalAdjointFun hΩ hψ
          (hfU.trans inter_subset_right)).continuous.comp_continuousOn hsymmc)) |>.mul hec)
    · by_cases hyD : y ∈ D
      · have hu : u₀ (φ.symm y) = 0 := by
          rw [hu₀φ y (hDt hyD)]
          simp [w, image_eq_zero_of_notMem_tsupport hy]
        simp [A, indicator_of_mem hyD, hu]
      · exact indicator_of_notMem hyD _
  have hBi : Integrable B (Module.finBasis ℝ E).addHaar := by
    refine hI B ?_ hK hKD fun y hy ↦ ?_
    · refine ContinuousOn.congr (f := fun z ↦
        κ z • ((∑ j, conj (conjWirtingerDeriv w z (X j z)) * F j z) * e z)) ?_
        fun z hz ↦ by simp only [B, indicator_of_mem hz, hu₀w hz]
      simp only [Complex.real_smul]
      exact hκc.mul ((continuousOn_finsetSum _ fun j _ ↦ (hdw j).mul (hFc j)).mul hec)
    · by_cases hyD : y ∈ D
      · have h0 (j : ι) : F j y = 0 := (hFhD j hyD).symm.trans (hFhK j y hy)
        simp [B, indicator_of_mem hyD, h0]
      · exact indicator_of_notMem hyD _
  have hCi (j : ι) : Integrable (C j) (Module.finBasis ℝ E).addHaar := by
    refine hI (C j) ?_ hK hKD fun y hy ↦ ?_
    · exact (((continuousOn_wirtingerDeriv_apply hDo ((hFh j).of_le (by simp))
        ((hX j).continuousOn.mono hDt)).sub ((continuousOn_wirtingerDeriv_apply hDo
          ((Complex.ofRealCLM.contDiff.comp_contDiffOn hΦ).of_le (by simp))
          ((hX j).continuousOn.mono hDt)).mul (hFhc j))).mul hwc).mul hEc
    · have hy' : y ∉ tsupport (Fh j) := fun h ↦ hy (hFhts j h)
      simp [C, hFhK j y hy, wirtingerDeriv_of_notMem_tsupport hy']
  have hRi (j : ι) : Integrable (R j) (Module.finBasis ℝ E).addHaar := by
    refine hI (R j) ?_ hK hKD fun y hy ↦ ?_
    · exact ((hFhc j).mul ((hdw j).add ((continuousOn_trace_wirtingerDeriv hDo
        (((hX j).mono hDt).of_le (by simp))).mul hwc))).mul hEc
    · simp [R, hFhK j y hy]
  have hAB : ∫ y, A y ∂(Module.finBasis ℝ E).addHaar = ∫ y, B y ∂(Module.finBasis ℝ E).addHaar :=
    h2.symm
  have hCR : Integrable (fun y ↦ ∑ j, (C j y + R j y)) (Module.finBasis ℝ E).addHaar :=
    integrable_finsetSum _ fun j _ ↦ (hCi j).add (hRi j)
  calc _ = ∫ y, (A y - B y + ∑ j, (C j y + R j y)) ∂(Module.finBasis ℝ E).addHaar :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = 0 := by
      rw [integral_add (f := fun y ↦ A y - B y) (hAi.sub hBi) hCR, integral_sub hAi hBi, hAB, sub_self, zero_add,
        integral_finsetSum (f := fun j y ↦ C j y + R j y) _ fun j _ ↦ (hCi j).add (hRi j)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_add (hCi j) (hRi j), hflat j, neg_add_cancel]
/-- **The weighted formal adjoint of `∂̄` in the unitary coframe of a holomorphic chart.** Let
`Ω ⊆ M` be open, `ψ` a weight smooth on `Ω`, and `f` a smooth complex `1`-form of type `(0,1)`
with compact support contained in `U ∩ Ω`, where `U = unitaryCoframeDomain E p`. Write `φ` for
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
    (hfc : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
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
  set U := unitaryCoframeDomain E p
  set D := φ '' (U ∩ Ω) with hD
  set κ : E → ℝ := riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) φ.symm
  set X := unitaryCoframeDualAt b p
  set F : ι → E → ℂ := fun j y ↦ complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) (φ.symm y)) 1
    ((unitaryCoframeCutoffForm b p j).val (φ.symm y)) (f.val (φ.symm y)) with hF
  set ψ' : E → ℝ := fun y ↦ ψ (φ.symm y)
  set H : E → ℂ := fun y ↦ J.dbarFormalAdjointFun ψ f (φ.symm y)
  set G : E → ℂ := fun y ↦ -∑ j, (wirtingerDeriv (F j) y (X j y) -
    wirtingerDeriv (fun y ↦ (ψ' y : ℂ)) y (X j y) * F j y) - ∑ j, unitaryCoframeDualDiv b p j y * F j y
  set e : E → ℂ := fun y ↦ (Real.exp (-ψ' y) : ℂ)
  have hUs : U ⊆ φ.source := by
    simpa only [U, φ, extChartAt_source] using unitaryCoframeDomain_subset_source p
  have hDt : D ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact φ.map_source (hUs hx.1)
  have hDo : IsOpen D :=
    ((isOpen_unitaryCoframeDomain p).inter hΩ).image_extChartAt p (inter_subset_left.trans hUs)
  have hDm : MeasurableSet D := hDo.measurableSet
  have hDs {y : E} (hy : y ∈ D) : φ.symm y ∈ U ∩ Ω := by
    obtain ⟨x, hx, rfl⟩ := hy
    rwa [φ.left_inv (hUs hx.1)]
  have hsymmc : ContinuousOn φ.symm D := (continuousOn_extChartAt_symm p).mono hDt
  have hψ' : ContDiffOn ℝ ∞ ψ' D := contMDiffOn_iff_contDiffOn.1
    (hψ.comp ((contMDiffOn_extChartAt_symm p).mono hDt) fun _ hy ↦ (hDs hy).2)
  have hXc (j : ι) : ContinuousOn (X j) D :=
    (contDiffOn_unitaryCoframeDualAt b p j).continuousOn.mono hDt
  have hFs (j : ι) : ContDiffOn ℝ ∞ (F j) D :=
    (contDiffOn_complexAlternatingFormInner_unitaryCoframeCutoffForm_extChartAt_symm b p j f).mono
      hDt
  -- `κ (H - G) e` is continuous on `D` and vanishes there against every test function.
  set Ψ : E → ℂ := fun y ↦ κ y • ((H y - G y) * e y)
  have hGc : ContinuousOn G D :=
    (continuousOn_finsetSum _ fun j _ ↦ (continuousOn_wirtingerDeriv_apply hDo
      ((hFs j).of_le (by simp)) (hXc j)).sub ((continuousOn_wirtingerDeriv_apply hDo
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn hψ').of_le (by simp)) (hXc j)).mul
          (hFs j).continuousOn)).neg.sub (continuousOn_finsetSum _ fun j _ ↦
      ((continuousOn_unitaryCoframeDualDiv b p j).mono hDt).mul (hFs j).continuousOn)
  have hΨc : ContinuousOn Ψ D := by
    simp only [Ψ, Complex.real_smul]
    exact (Complex.continuous_ofReal.comp_continuousOn
      ((contDiffOn_riemannianJacobian_finBasis p).continuousOn.mono hDt)).mul
      ((((J.contMDiff_dbarFormalAdjointFun hΩ hψ
        (hfU.trans inter_subset_right)).continuous.comp_continuousOn hsymmc).sub hGc).mul
        (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
          hψ'.continuousOn.neg)))
  have h0 := hDo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (Module.finBasis ℝ E).addHaar)
    (hΨc.locallyIntegrableOn hDm) fun g hg hgc hgD ↦
      integral_smul_dbarFormalAdjointFun_sub_sum_eq_zero b p hΩ hψ hf hfc hfU hg hgc hgD
  have hΨz := Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hDm).2 h0) hDo hΨc
    continuousOn_const hz
  have hκz : (κ z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2
      (riemannianJacobian_pos _ (isInvertible_mfderiv_extChartAt_symm (hDt hz)).injective).ne'
  have hez : e z ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  simp only [Ψ, Pi.zero_apply, Complex.real_smul, mul_eq_zero, hez, or_false,
    sub_eq_zero] at hΨz
  exact hΨz.resolve_left hκz

end SymplecticGeometry

end
