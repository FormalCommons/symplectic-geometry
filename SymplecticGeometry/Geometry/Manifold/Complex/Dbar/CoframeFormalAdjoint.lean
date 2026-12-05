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
import TauCeti.Geometry.Manifold.ExtChartAt.Image

/-!
# The weighted formal adjoint of `∂̄` in the unitary coframe of a holomorphic chart

Let `M` be a complex manifold modelled on a finite-dimensional `E`, with a Riemannian metric and
its volume `μ`, `J = TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M`, `b` a complex
basis of `E` indexed by a finite linear order `ι`, `p` a point, `φ` the extended chart at `p`,
`U = SymplecticGeometry.unitaryCoframeDomain E p` and
`ω j = SymplecticGeometry.unitaryCoframeCutoffForm b p j` the cut-off unitary frame of
`(0,1)`-forms of `Dbar/UnitaryCoframe.lean`. Write
`X j z = ∑ k, unitaryCoframeDualCoeffAt b p j k z • b k` for the dual frame read in the chart,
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
at `p`, `X j z = ∑ k, unitaryCoframeDualCoeffAt b p j k z • b k`, `∂̄_v` is the conjugate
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
              (∑ k, unitaryCoframeDualCoeffAt b p j k z • b k)) *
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
  have hmeas : MeasurableSet (extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) := by
    rw [(extChartAt 𝓘(ℝ, E) p).image_eq_target_inter_inv_preimage
      (inter_subset_left.trans hsub)]
    exact (isOpen_extChartAt_target_inter_preimage
      ((isOpen_unitaryCoframeDomain p).inter hΩ) p).measurableSet
  refine setIntegral_congr_fun hmeas fun z hz ↦ ?_
  rw [complexAlternatingFormInner_dbarFunction_eq_sum_unitaryCoframeCutoffForm b p
    (image_mono inter_subset_left hz) u ((SmoothForm.isOfType_iff_forall.1 hf).2 _)]

end SymplecticGeometry

end
