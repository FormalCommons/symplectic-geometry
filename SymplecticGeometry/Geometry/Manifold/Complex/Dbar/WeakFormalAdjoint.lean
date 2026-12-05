/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.FormalAdjoint
import SymplecticGeometry.Geometry.Manifold.Riemannian.OneForm.ChartPairing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The weighted formal adjoint identity for a weak `∂̄`, for a form supported in a chart

Let `M` be a complex manifold with a smooth Riemannian metric and its volume `μ`, `Ω ⊆ M` open,
`ψ` a weight smooth on `Ω`, and `f` a smooth complex `1`-form with compact support inside `Ω` and
the source of a preferred chart `φ = extChartAt 𝓘(ℝ, E) x`. This file shows that the identity

`∫_Ω ⟪w, f⟫ e^{-ψ} dμ = ∫_Ω conj u · ϑ_ψ f · e^{-ψ} dμ`

of
`TauCeti.SmoothAlmostComplexStructure.setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp`,
proved there for `w = ∂̄u` with `u` smooth on `Ω`, holds whenever `∂̄u = w` weakly on `Ω`
(`SymplecticGeometry.HasWeakDbarOn`), and that both integrands are integrable on `Ω`.

The proof works in the chart. Write `D = φ.target ∩ φ.symm ⁻¹' Ω` and `b = Module.finBasis ℝ E`.

* The weighted pairing with `f` is a sum `∑ j, ∫_D (φ.symm^* w)(b j) θ_j` against test functions
  `θ_j` with compact support in `D` that do not depend on `w`
  (`SymplecticGeometry.exists_setIntegral_conj_complexAlternatingFormInner_mul_exp_eq_sum`). The
  weak equation turns it into `∫_D (u ∘ φ.symm) Φ`, with `Φ = -∑ j, ∂̄θ_j (b j)` smooth.
* The right side, read in the chart by the change of variables of Tau Ceti
  (`Module.Basis.setIntegral_riemannianVolume_image_of_injOn`), is `∫_D (u ∘ φ.symm) Ψ`, where `Ψ`
  is `conj (ϑ_ψ f) e^{-ψ}` read in the chart and multiplied by the Riemannian Jacobian of
  `φ.symm`.
* For a smooth `u` with compact support in the chart, both sides agree by the smooth identity and
  `SymplecticGeometry.hasWeakDbarOn_dbarFunction`. Every real test function on `D` is such a `u`
  read in the chart (`TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq`), so
  `Φ = Ψ` almost everywhere on `D` (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), and
  the identity follows for every `u`.

## Main results

* `SymplecticGeometry.HasWeakDbarOn.setIntegral_complexAlternatingFormInner_mul_exp`: the weighted
  formal adjoint identity for a weak `∂̄` and a form supported in a chart.
* `SymplecticGeometry.HasWeakDbarOn.integrableOn_complexAlternatingFormInner_mul_exp` and
  `SymplecticGeometry.HasWeakDbarOn.integrableOn_conj_mul_dbarFormalAdjointFun_mul_exp`: its two
  integrands are integrable on `Ω`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §4.1.
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate MeasureTheory Set
open scoped ContDiff Manifold

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

local instance : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

variable [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

variable {Ω : Set M} {ψ : M → ℝ} {f : SmoothForm 𝓘(ℝ, E) M ℂ 1} {u : M → ℂ}
  {w : RoughForm 𝓘(ℝ, E) M ℂ 1}

/-- The two integrability statements and the identity, proved together. -/
private theorem HasWeakDbarOn.formalAdjoint_aux (huw : HasWeakDbarOn Ω u w)
    (hΩ : IsOpen Ω) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) (x : M)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω ∩ (extChartAt 𝓘(ℝ, E) x).source) :
    IntegrableOn (fun y ↦ complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1 (w y)
        (f.val y) * Real.exp (-ψ y)) Ω (riemannianVolume 𝓘(ℝ, E) M) ∧
    IntegrableOn (fun y ↦ conj (u y) *
        (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f y *
        Real.exp (-ψ y)) Ω (riemannianVolume 𝓘(ℝ, E) M) ∧
    ∫ y in Ω, complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1 (w y) (f.val y) *
        Real.exp (-ψ y) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ y in Ω, conj (u y) *
        (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f y *
        Real.exp (-ψ y) ∂riemannianVolume 𝓘(ℝ, E) M := by
  set μ := riemannianVolume 𝓘(ℝ, E) M
  set φ := extChartAt 𝓘(ℝ, E) x
  set b := Module.finBasis ℝ E
  set D := φ.target ∩ φ.symm ⁻¹' Ω
  have hDo : IsOpen D := isOpen_extChartAt_target_inter_preimage hΩ x
  have hDm : MeasurableSet D := hDo.measurableSet
  have hfΩ' : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω := hfΩ.trans inter_subset_left
  obtain ⟨θ, hθ, hpair⟩ :=
    exists_setIntegral_conj_complexAlternatingFormInner_mul_exp_eq_sum hΩ hψ x hf hfΩ
  -- The `∂̄` of the test functions, evaluated on the basis vectors.
  set dθ : Fin (Module.finrank ℝ E) → E → ℂ := fun j z ↦ conjWirtingerDeriv (θ j) z (b j)
  have hdθ (j) : Continuous (dθ j) ∧ HasCompactSupport (dθ j) ∧ tsupport (dθ j) ⊆ D := by
    have hdθ' : dθ j = (fun L : E →L[ℝ] ℂ ↦ ContinuousLinearMap.complexAntilinearPartL L (b j)) ∘
        fderiv ℝ (θ j) := funext fun z ↦
        conjWirtingerDeriv_apply_eq_complexAntilinearPartL (θ j) z (b j)
    have h0 : (fun L : E →L[ℝ] ℂ ↦ ContinuousLinearMap.complexAntilinearPartL L (b j)) 0 = 0 := by
      simp
    rw [hdθ']
    refine ⟨((ContinuousLinearMap.complexAntilinearPartL).continuous.clm_apply
      continuous_const).comp ((hθ j).1.continuous_fderiv (by simp)),
      ((hθ j).2.1.fderiv (𝕜 := ℝ)).comp_left h0, ?_⟩
    exact (tsupport_comp_subset h0 _).trans ((tsupport_fderiv_subset ℝ).trans (hθ j).2.2)
  set Φ : E → ℂ := fun z ↦ -∑ j, dθ j z
  have hΦc : Continuous Φ := (continuous_finsetSum _ fun j _ ↦ (hdθ j).1).neg
  -- The weak equation turns the chart reading of the pairing into an integral against `Φ`.
  have hkey (u : M → ℂ) (w : RoughForm 𝓘(ℝ, E) M ℂ 1) (h : HasWeakDbarOn Ω u w) :
      IntegrableOn (fun z ↦ u (φ.symm z) * Φ z) D b.addHaar ∧
      IntegrableOn (fun y ↦ conj (complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1 (w y)
        (f.val y)) * Real.exp (-ψ y)) Ω μ ∧
      ∫ y in Ω, conj (complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1 (w y) (f.val y)) *
          Real.exp (-ψ y) ∂μ = ∫ z in D, u (φ.symm z) * Φ z ∂b.addHaar := by
    have hu : LocallyIntegrableOn (fun z ↦ u (φ.symm z)) D b.addHaar :=
      (hasWeakDbarOn_def.1 h x 0).1
    have hi (j) : IntegrableOn (fun z ↦ u (φ.symm z) * dθ j z) D b.addHaar := by
      simpa only [smul_eq_mul] using (hu.integrable_smul_right_of_hasCompactSupport
        (hdθ j).1.continuousOn (hdθ j).2.1 (hdθ j).2.2).integrableOn
    obtain ⟨hI, hE⟩ := hpair w fun j ↦ (hasWeakDbarOn_def.1 h x (b j)).2.1
    simp only [Φ, mul_neg, Finset.mul_sum]
    refine ⟨(integrable_finsetSum _ fun j _ ↦ hi j).neg, hI, ?_⟩
    rw [hE, integral_neg, integral_finsetSum _ fun j _ ↦ hi j, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hasWeakDbarOn_def.1 h x (b j)).2.2 (θ j) (hθ j).1 (hθ j).2.1 (hθ j).2.2, neg_neg]
  -- The other side, read in the chart.
  set g : M → ℂ := fun y ↦
    conj ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f y) *
      Real.exp (-ψ y)
  set ρ := riemannianJacobian (I := 𝓘(ℝ, E)) b φ.symm
  set Ψ : E → ℂ := fun z ↦ ρ z • g (φ.symm z)
  have hgS : ∀ y ∉ φ.symm '' D, g y = 0 := fun y hy ↦ by
    have hy' : y ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val := fun h ↦ hy
      ⟨φ y, ⟨φ.map_source (hfΩ h).2, by simpa [φ.left_inv (hfΩ h).2] using (hfΩ h).1⟩,
        φ.left_inv (hfΩ h).2⟩
    simp [g, SmoothAlmostComplexStructure.dbarFormalAdjointFun_eq_zero _ ψ hy']
  have hSΩ : φ.symm '' D ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  have hinj : InjOn φ.symm D := φ.symm.injOn.mono inter_subset_left
  have hdiff : ∀ z ∈ D, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm z := fun z hz ↦ by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) hz.1
    rwa [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at h
  have hcov (h : M → ℂ) (hh : ∀ y ∉ φ.symm '' D, h y = 0) :
      (IntegrableOn (fun z ↦ ρ z • h (φ.symm z)) D b.addHaar → IntegrableOn h Ω μ) ∧
      ∫ y in Ω, h y ∂μ = ∫ z in D, ρ z • h (φ.symm z) ∂b.addHaar := by
    refine ⟨fun hi ↦ ?_, ?_⟩
    · exact IntegrableOn.of_forall_sdiff_eq_zero
        ((b.integrableOn_riemannianVolume_image_iff_of_injOn rfl hDm hinj hdiff h).2 hi)
        hΩ.measurableSet fun y hy ↦ hh y hy.2
    · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hSΩ
        fun y hy ↦ hh y hy.2]
      exact b.setIntegral_riemannianVolume_image_of_injOn rfl hDm hinj hdiff h
  have hugS (u : M → ℂ) : ∀ y ∉ φ.symm '' D, u y * g y = 0 := fun y hy ↦ by
    rw [hgS y hy, mul_zero]
  have hugΨ (u : M → ℂ) (z : E) : ρ z • (u (φ.symm z) * g (φ.symm z)) = u (φ.symm z) * Ψ z :=
    mul_smul_comm _ _ _ |>.symm
  have hΨc : ContinuousOn Ψ D := by
    have hsymm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ.symm D :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x).of_le (by simp)).mono inter_subset_left
    have hgc : ContinuousOn g Ω :=
      ((SmoothAlmostComplexStructure.contMDiff_dbarFormalAdjointFun _ hΩ hψ hf
        hfΩ').continuous.continuousOn.star).mul
        (continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
          hψ.continuousOn.neg))
    exact ((continuousOn_riemannianJacobian b hsymm hDo).smul
      (hgc.comp (hsymm.continuousOn) fun z hz ↦ hz.2))
  have hΨli : LocallyIntegrableOn Ψ D b.addHaar := hΨc.locallyIntegrableOn hDm
  -- `Φ` and `Ψ` agree almost everywhere on `D`, by testing against smooth `u`.
  have hae : ∀ᵐ z ∂b.addHaar, z ∈ D → Φ z = Ψ z := by
    have h0 := hDo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hΦc.continuousOn.locallyIntegrableOn hDm).sub hΨli) fun g₀ hg₀ hg₀c hg₀D ↦ ?_
    · filter_upwards [h0] with z hz hzD using sub_eq_zero.1 (hz hzD)
    have hg₀t : tsupport (fun z ↦ (g₀ z : ℂ)) ⊆ φ.target :=
      (tsupport_comp_subset ofReal_zero g₀).trans (hg₀D.trans inter_subset_left)
    obtain ⟨u₀, hu₀, -, -, hu₀φ⟩ := Manifold.exists_contMDiff_comp_extChartAt_symm_eq
      (I := 𝓘(ℝ, E)) (c := x) (ofRealCLM.contDiff.comp hg₀) (hg₀c.comp_left ofReal_zero) hg₀t
    obtain ⟨-, -, h1⟩ := hkey u₀ _ (hasWeakDbarOn_dbarFunction hΩ (hu₀.contMDiffOn.of_le
      (by norm_cast)))
    have h2 := (SmoothAlmostComplexStructure.ofComplexManifold E M
      ).setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp hΩ hψ hf hfΩ'
        hu₀.contMDiffOn
    have h3 : ∫ y in Ω, u₀ y * g y ∂μ = ∫ z in D, u₀ (φ.symm z) * Φ z ∂b.addHaar := by
      rw [← h1]
      calc ∫ y in Ω, u₀ y * g y ∂μ = conj (∫ y in Ω, conj (u₀ y) *
            (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f y *
            Real.exp (-ψ y) ∂μ) := by
            rw [← integral_conj]
            simp only [g, map_mul, conj_conj, conj_ofReal, mul_assoc]
        _ = _ := by
            rw [← h2, ← integral_conj]
            simp only [map_mul, conj_ofReal, μ]
    rw [(hcov _ (hugS u₀)).2] at h3
    simp only [hugΨ] at h3
    have hΦi := (hΦc.continuousOn.locallyIntegrableOn (μ := b.addHaar) hDm
      ).integrable_smul_left_of_hasCompactSupport hg₀.continuous.continuousOn hg₀c hg₀D
    have hΨi := hΨli.integrable_smul_left_of_hasCompactSupport hg₀.continuous.continuousOn hg₀c
      hg₀D
    have hoff (F : E → ℂ) : ∀ z ∉ D, g₀ z • F z = 0 := fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hg₀D h), zero_smul]
    have hD (F : E → ℂ) :
        ∫ z in D, u₀ (φ.symm z) * F z ∂b.addHaar = ∫ z, g₀ z • F z ∂b.addHaar := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hoff F)]
      refine setIntegral_congr_fun hDm fun z hz ↦ ?_
      rw [hu₀φ z hz.1, Function.comp_apply, ofRealCLM_apply, real_smul]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hΦi hΨi, ← hD Φ, ← hD Ψ, h3, sub_self]
  -- The identity for `u`.
  obtain ⟨hiΦ, hI, hE⟩ := hkey u w huw
  have hEΨ : ∫ z in D, u (φ.symm z) * Φ z ∂b.addHaar = ∫ z in D, u (φ.symm z) * Ψ z ∂b.addHaar :=
    setIntegral_congr_ae hDm (hae.mono fun z hz hzD ↦ congrArg (u (φ.symm z) * ·) (hz hzD))
  have hiΨ : IntegrableOn (fun z ↦ u (φ.symm z) * Ψ z) D b.addHaar :=
    hiΦ.congr_fun_ae ((ae_restrict_iff' hDm).2
      (hae.mono fun z hz hzD ↦ congrArg (u (φ.symm z) * ·) (hz hzD)))
  obtain ⟨hcovI, hcovE⟩ := hcov _ (hugS u)
  simp only [hugΨ] at hcovI hcovE
  have hug : IntegrableOn (fun y ↦ u y * g y) Ω μ := hcovI hiΨ
  have hconj (F : M → ℂ) (hF : IntegrableOn F Ω μ) : IntegrableOn (fun y ↦ conj (F y)) Ω μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hF
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_mul, conj_conj, conj_ofReal] using hconj _ hI
  · simpa only [g, map_mul, conj_conj, conj_ofReal, mul_assoc] using hconj _ hug
  · rw [← conj_conj (∫ y in Ω, _ ∂μ), ← integral_conj]
    simp only [map_mul, conj_ofReal]
    rw [hE, hEΨ, ← hcovE, ← integral_conj]
    simp only [g, map_mul, conj_conj, conj_ofReal, mul_assoc]

/-- If `∂̄u = w` weakly on an open set `Ω` of a complex manifold with a smooth Riemannian metric,
then for a weight `ψ` smooth on `Ω` and a smooth complex `1`-form `f` with compact support inside
`Ω` and the source of the chart at `x`, the weighted pairing `⟪w, f⟫ e^{-ψ}` is integrable on `Ω`
for the Riemannian volume. -/
theorem HasWeakDbarOn.integrableOn_complexAlternatingFormInner_mul_exp
    (huw : HasWeakDbarOn Ω u w) (hΩ : IsOpen Ω) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) (x : M)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω ∩ (extChartAt 𝓘(ℝ, E) x).source) :
    IntegrableOn (fun y ↦ complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1 (w y)
      (f.val y) * Real.exp (-ψ y)) Ω (riemannianVolume 𝓘(ℝ, E) M) :=
  (huw.formalAdjoint_aux hΩ hψ x hf hfΩ).1

/-- If `∂̄u = w` weakly on an open set `Ω` of a complex manifold with a smooth Riemannian metric,
then for a weight `ψ` smooth on `Ω` and a smooth complex `1`-form `f` with compact support inside
`Ω` and the source of the chart at `x`, the function `conj u · ϑ_ψ f · e^{-ψ}` is integrable on
`Ω` for the Riemannian volume. -/
theorem HasWeakDbarOn.integrableOn_conj_mul_dbarFormalAdjointFun_mul_exp
    (huw : HasWeakDbarOn Ω u w) (hΩ : IsOpen Ω) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) (x : M)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω ∩ (extChartAt 𝓘(ℝ, E) x).source) :
    IntegrableOn (fun y ↦ conj (u y) *
      (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f y *
      Real.exp (-ψ y)) Ω (riemannianVolume 𝓘(ℝ, E) M) :=
  (huw.formalAdjoint_aux hΩ hψ x hf hfΩ).2.1

/-- **The weighted formal adjoint identity for a weak `∂̄`**, for a form supported in a chart. Let
`M` be a complex manifold with a smooth Riemannian metric and its volume `dV`, `Ω` an open set,
`ψ` a weight smooth on `Ω`, and `f` a smooth complex `1`-form with compact support inside `Ω` and
the source of the chart at `x`. If `∂̄u = w` weakly on `Ω`, then
`∫_Ω ⟪w, f⟫ e^{-ψ} dV = ∫_Ω conj u · ϑ_ψ f · e^{-ψ} dV`, where `ϑ_ψ f` is the weighted formal
adjoint `TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFun` for the complex structure of
`M`. -/
theorem HasWeakDbarOn.setIntegral_complexAlternatingFormInner_mul_exp
    (huw : HasWeakDbarOn Ω u w) (hΩ : IsOpen Ω) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) (x : M)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω ∩ (extChartAt 𝓘(ℝ, E) x).source) :
    ∫ y in Ω, complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1 (w y) (f.val y) *
        Real.exp (-ψ y) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ y in Ω, conj (u y) *
        (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f y *
        Real.exp (-ψ y) ∂riemannianVolume 𝓘(ℝ, E) M :=
  (huw.formalAdjoint_aux hΩ hψ x hf hfΩ).2.2

end SymplecticGeometry

end
