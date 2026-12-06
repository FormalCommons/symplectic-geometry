/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoordFrameSystem
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.FormalAdjoint
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.WeakFormalAdjoint
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Basic
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Geometry.Manifold.ExtChartAt.Image

/-!
# The weighted formal adjoint of `∂̄` from the chart system, in the coordinate frame

Let `M` be a complex manifold with a smooth Riemannian metric, `Ω ⊆ M` open, `ψ` a weight smooth
on `Ω`, `φ = extChartAt 𝓘(ℝ, E) p`, `U = unitaryCoframeDomain E p`, `b` a complex and `b'` a real
basis of `E`, `w = Complex.basisOneI.smulTower b` the real directions, and
`a = weakDbarChartCoeff b p b' ψ`, `b₀ = weakDbarChartZeroCoeff b p b' ψ` the coefficients of the
chart system of `Dbar/CoordFrameSystem.lean`. This file shows that on a smooth `(0,1)`-form `f`
supported in `U ∩ Ω`, with readings `G = RoughForm.coordFrameReading b p f` on the coordinate
vectors, the first component of the system computes the weighted formal adjoint `ϑ_ψ f`
(`TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFun`): at every `z ∈ φ '' (U ∩ Ω)`,

`(∑ j, a j z (∂_{w j} G z) + b₀ z (G z)).1 = κ z ϑ_ψ f (φ.symm z) e^{-ψ (φ.symm z)}`,

with `κ` the Riemannian Jacobian of `φ.symm` for `b'`.

The proof is weak. By `SymplecticGeometry.adjoint_weakDbar_apply`, for the weights `ψ₁ = ψ₂ = ψ`,
the class of `f` lies in the domain of the Hilbert adjoint of `weakDbar E Ω ψ ψ`, which sends it to
the class of `ϑ_ψ f`. The first component of the weak chart system,
`SymplecticGeometry.neg_integral_sum_fderiv_smul_fst_weakDbarChartCoeff_eq`, carried from the
representatives to `f` itself through
`SymplecticGeometry.ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm`, then
tests the right side above against every real test function on `φ '' (U ∩ Ω)`. Integrating by parts
in each direction `w j`
(`SymplecticGeometry.neg_integral_sum_fderiv_smul_weakDbarChartCoeff_eq_integral_smul`, for the
readings `G`, smooth by `TauCeti.SmoothForm.contDiffOn_coordFrameReading`) turns the left side
of the weak identity into the left side above. Both sides are continuous on
`φ '' (U ∩ Ω)`, so Tau Ceti's `IsOpen.eqOn_zero_of_integral_contDiff_smul_eq_zero` concludes.

## Main results

* `SymplecticGeometry.integral_smul_fst_sum_weakDbarChartCoeff_add_eq_dbarFormalAdjointFun`: the
  identity above, tested against a real test function.
* `SymplecticGeometry.fst_sum_weakDbarChartCoeff_add_eq_dbarFormalAdjointFun`: the identity above.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §4.1 and §5.2.
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable {ι ι' : Type*} [Fintype ι] (b : Module.Basis ι ℂ E) (p : M)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- An instance rather than `attribute [local instance]`, as in `Dbar/AdjointDomain.lean`.
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace

variable [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι'] [DecidableEq ι']
  (b' : Module.Basis ι' ℝ E) [MeasurableSpace E] [BorelSpace E] {Ω : Set M} {ψ : M → ℝ}

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- **The first component of the chart system on a smooth `(0,1)`-form, tested.** Let `Ω` be
open, `ψ` a weight smooth on `Ω`, and `f` a smooth `1`-form of type `(0,1)` whose support lies in
`U ∩ Ω`, where `U = unitaryCoframeDomain E p`. Write `φ` for the extended chart at `p`,
`G = RoughForm.coordFrameReading b p f`, `w = Complex.basisOneI.smulTower b`,
`a = weakDbarChartCoeff b p b' ψ`, `b₀ = weakDbarChartZeroCoeff b p b' ψ` and `κ` for the
Riemannian Jacobian of `φ.symm` for `b'`. Then for every smooth real `g` with compact support in
`φ '' (U ∩ Ω)`, for the Haar measure of `b'`,
`∫ g (∑ j, a j (∂_{w j} G) + b₀ G).1 = ∫ g κ (ϑ_ψ f ∘ φ.symm) e^{-ψ ∘ φ.symm}`, where `ϑ_ψ` is
the weighted formal adjoint `dbarFormalAdjointFun` for the complex structure of `M`. -/
theorem integral_smul_fst_sum_weakDbarChartCoeff_add_eq_dbarFormalAdjointFun (hΩ : IsOpen Ω)
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hfJ : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p ∩ Ω) {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgD : tsupport g ⊆ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :
    ∫ y, g y • (∑ j, weakDbarChartCoeff b p b' ψ j y
        (fderiv ℝ (RoughForm.coordFrameReading b p f.val) y (Complex.basisOneI.smulTower b j)) +
      weakDbarChartZeroCoeff b p b' ψ y (RoughForm.coordFrameReading b p f.val y)).1 ∂b'.addHaar =
    ∫ y, g y • (riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm y •
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f
          ((extChartAt 𝓘(ℝ, E) p).symm y) *
        Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) p).symm y)))) ∂b'.addHaar := by
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set φ := extChartAt 𝓘(ℝ, E) p
  set S' := φ.target ∩ φ.symm ⁻¹' Ω
  set w := Complex.basisOneI.smulTower b
  set G := RoughForm.coordFrameReading b p f.val with hGdef
  have hS'm : MeasurableSet S' := (isOpen_extChartAt_target_inter_preimage hΩ p).measurableSet
  have hgS : tsupport g ⊆ S' := fun z hz ↦
    ⟨image_extChartAt_unitaryCoframeDomain_inter_subset_target (E := E) p Ω (hgD hz),
      (mapsTo_extChartAt_symm_image_unitaryCoframeDomain_inter (E := E) p Ω (hgD hz)).2⟩
  -- The class `F` of `f`, and the image of `F` under the adjoint.
  have hfc : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val :=
    (isCompact_closure_unitaryCoframeDomain (E := E) p).of_isClosed_subset (isClosed_tsupport _)
      (hfU.trans (inter_subset_left.trans subset_closure))
  have hfΩ := hfU.trans inter_subset_right
  have hKμ := (weightedRestrict_lt_top_of_isCompact hΩ hψ.continuousOn hfc hfΩ
    (μ := riemannianVolume 𝓘(ℝ, E) M)).ne
  let F : ComplexL2Form.ofType J 0 1 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ) :=
    ⟨ComplexL2Form.ofSmoothForm _ hfc hKμ fun _ ↦ image_eq_zero_of_notMem_tsupport,
      ComplexL2Form.ofSmoothForm_mem_ofType (p := 0) (q := 1) _ _ _ hfJ⟩
  have hF : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ,
      F.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (f.val x) :=
    ComplexL2Form.coeFn_ofSmoothForm hfc hKμ _
  have hFs : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ,
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (F.val x) = f.val x :=
    ComplexL2Form.coeFn_symm_ofSmoothForm hfc hKμ _
  have h1 := neg_integral_sum_fderiv_smul_fst_weakDbarChartCoeff_eq b p b' hΩ hψ.continuousOn
    hψ.continuousOn (mem_domain_adjoint_weakDbar hΩ hψ.continuousOn hψ hfc hfΩ hF) hg hgD
  rw [adjoint_weakDbar_apply hΩ hψ.continuousOn hψ hfc hfΩ hF] at h1
  -- A property of almost every point of `Ω` holds at `φ.symm y` for almost every `y ∈ S'`.
  have hψm : AEMeasurable ψ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    hψ.continuousOn.aemeasurable hΩ.measurableSet
  have hchart {P : M → Prop}
      (h : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ, P x) :
      ∀ᵐ y ∂b'.addHaar, y ∈ S' → P (φ.symm y) :=
    (ae_restrict_iff' hS'm).1
      ((ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm (I := 𝓘(ℝ, E))
        b'.addHaar hΩ).1 ((ae_weightedRestrict_iff hψm).1 h) p)
  -- Integration by parts, and its first component.
  have hGc : ContDiffOn ℝ 1 G S' :=
    ((SmoothForm.contDiffOn_coordFrameReading b p f).mono inter_subset_left).of_le (by simp)
  have hint : Integrable (fun y ↦ ∑ j, fderiv ℝ g y (w j) •
      weakDbarChartCoeff b p b' ψ j y (G y)) b'.addHaar :=
    integrable_finsetSum _ fun j _ ↦
      (((contDiffOn_weakDbarChartCoeff b p b' hψ j).continuousOn.clm_apply
        ((SmoothForm.contDiffOn_coordFrameReading b p f).continuousOn.mono
          inter_subset_left)).locallyIntegrableOn
          hS'm).integrable_smul_left_of_hasCompactSupport
        ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
        (hgc.fderiv_apply (𝕜 := ℝ) _) ((tsupport_fderiv_apply_subset ℝ _).trans hgS)
  have hIBP := congrArg Prod.fst
    (neg_integral_sum_fderiv_smul_weakDbarChartCoeff_eq_integral_smul b p b' hΩ hψ hGc
      (hg.of_le (by simp)) hgc hgS)
  rw [Prod.fst_neg, fst_integral hint, fst_integral
    (((continuousOn_sum_weakDbarChartCoeff_add b p b' hΩ hψ
      hGc).locallyIntegrableOn hS'm).integrable_smul_left_of_hasCompactSupport
        hg.continuous.continuousOn hgc hgS)] at hIBP
  simp only [Prod.fst_sum, Prod.smul_fst] at hIBP
  refine hIBP.symm.trans <|
    ((congrArg Neg.neg (integral_congr_ae ?_)).trans h1).trans (integral_congr_ae ?_)
  · -- The representative of `F` and `f` have the same readings at almost every point of `S'`.
    filter_upwards [hchart hFs] with y hy
    by_cases hyS : y ∈ S'
    · have hG' : RoughForm.coordFrameReading b p (fun x ↦
          (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (F.val x)) y =
          G y := by
        funext k
        rw [hGdef, RoughForm.coordFrameReading_apply_eq_apply_mfderivWithin,
          RoughForm.coordFrameReading_apply_eq_apply_mfderivWithin, hy hyS]
      rw [hG']
    · simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hyS (hgS h)]
  · -- The image of `F` under the adjoint is `ϑ_ψ f` at almost every point of `S'`.
    filter_upwards [hchart (memLp_exp_sub_mul_dbarFormalAdjointFun hΩ hψ.continuousOn hψ hfc
      hfΩ).coeFn_toLp] with y hy
    by_cases hyS : y ∈ S'
    · rw [hy hyS, sub_self, Real.exp_zero, ofReal_one, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hyS (hgS h)]

/-- **The chart system computes the weighted formal adjoint of `∂̄` on smooth `(0,1)`-forms.** Let
`Ω` be open, `ψ` a weight smooth on `Ω`, and `f` a smooth `1`-form of type `(0,1)` whose support
lies in `U ∩ Ω`, where `U = unitaryCoframeDomain E p`. Write `φ` for the extended chart at `p`,
`G = RoughForm.coordFrameReading b p f` for the readings of `f` on the coordinate vectors,
`w = Complex.basisOneI.smulTower b`, `a = weakDbarChartCoeff b p b' ψ`,
`b₀ = weakDbarChartZeroCoeff b p b' ψ` and `κ` for the Riemannian Jacobian of `φ.symm` for `b'`.
Then at every `z ∈ φ '' (U ∩ Ω)`,
`(∑ j, a j z (∂_{w j} G z) + b₀ z (G z)).1 = κ z ϑ_ψ f (φ.symm z) e^{-ψ (φ.symm z)}`, where `ϑ_ψ`
is the weighted formal adjoint `dbarFormalAdjointFun` for the complex structure of `M`. -/
theorem fst_sum_weakDbarChartCoeff_add_eq_dbarFormalAdjointFun
    (hΩ : IsOpen Ω) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hfJ : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1)
    (hfU : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ unitaryCoframeDomain E p ∩ Ω) {z : E}
    (hz : z ∈ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :
    (∑ j, weakDbarChartCoeff b p b' ψ j z
        (fderiv ℝ (RoughForm.coordFrameReading b p f.val) z (Complex.basisOneI.smulTower b j)) +
      weakDbarChartZeroCoeff b p b' ψ z (RoughForm.coordFrameReading b p f.val z)).1 =
    riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z •
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f
          ((extChartAt 𝓘(ℝ, E) p).symm z) *
        Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) p).symm z))) := by
  set φ := extChartAt 𝓘(ℝ, E) p
  set D := φ '' (unitaryCoframeDomain E p ∩ Ω)
  set S' := φ.target ∩ φ.symm ⁻¹' Ω
  have hDo : IsOpen D := isOpen_image_extChartAt_unitaryCoframeDomain_inter p hΩ
  have hDS : D ⊆ S' := fun z hz ↦
    ⟨image_extChartAt_unitaryCoframeDomain_inter_subset_target (E := E) p Ω hz,
      (mapsTo_extChartAt_symm_image_unitaryCoframeDomain_inter (E := E) p Ω hz).2⟩
  have hS'm : MeasurableSet S' := (isOpen_extChartAt_target_inter_preimage hΩ p).measurableSet
  -- Both sides are continuous on `S'`.
  have hLc := (continuousOn_sum_weakDbarChartCoeff_add b p b' hΩ hψ
    (((SmoothForm.contDiffOn_coordFrameReading b p f).mono inter_subset_left).of_le (by simp))).fst
  have hsymm : ContinuousOn φ.symm S' := (continuousOn_extChartAt_symm p).mono inter_subset_left
  have hRc : ContinuousOn (fun y ↦ riemannianJacobian (I := 𝓘(ℝ, E)) b' φ.symm y •
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f (φ.symm y) *
        Real.exp (-ψ (φ.symm y)))) S' :=
    ((contDiffOn_riemannianJacobian_extChartAt_symm (m := ∞) (n := ∞) b' p
      (by simp)).continuousOn.mono inter_subset_left).smul
      ((((SmoothAlmostComplexStructure.ofComplexManifold E M).contMDiff_dbarFormalAdjointFun hΩ hψ
        (hfU.trans inter_subset_right)).continuous.comp_continuousOn hsymm).mul
        (continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
          (hψ.continuousOn.comp hsymm fun _ hy ↦ hy.2).neg)))
  -- Both sides agree against every test function on `D`, so they agree on `D`.
  refine sub_eq_zero.1 (hDo.eqOn_zero_of_integral_contDiff_smul_eq_zero (μ := b'.addHaar)
    ((hLc.sub hRc).mono hDS) (fun g hg hgc hgD ↦ ?_) hz)
  have hgS := hgD.trans hDS
  simp only [Pi.sub_apply, smul_sub]
  rw [integral_sub ((hLc.locallyIntegrableOn hS'm).integrable_smul_left_of_hasCompactSupport
      hg.continuous.continuousOn hgc hgS)
    ((hRc.locallyIntegrableOn hS'm).integrable_smul_left_of_hasCompactSupport
      hg.continuous.continuousOn hgc hgS), sub_eq_zero]
  exact integral_smul_fst_sum_weakDbarChartCoeff_add_eq_dbarFormalAdjointFun b p b' hΩ hψ
    hfJ hfU hg hgc hgD

end SymplecticGeometry

end
