/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.FormalAdjoint
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Geometry.Manifold.Riemannian.OneForm.ChartPairing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Support
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic

/-!
# The weighted formal adjoint identity for a weak `∂̄`, and the adjoint of `weakDbar`

Let `M` be a complex manifold with a smooth Riemannian metric and its volume `μ`, `Ω ⊆ M` open,
`ψ` a weight smooth on `Ω`, and `f` a smooth complex `1`-form with compact support inside `Ω`.
This file shows that the identity

`∫_Ω ⟪w, f⟫ e^{-ψ} dμ = ∫_Ω conj u · ϑ_ψ f · e^{-ψ} dμ`

of
`TauCeti.SmoothAlmostComplexStructure.setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp`,
proved there for `w = ∂̄u` with `u` smooth on `Ω`, holds whenever `∂̄u = w` weakly on `Ω`
(`SymplecticGeometry.HasWeakDbarOn`), and that both integrands are integrable on `Ω`.

The proof first treats a form `f` whose support also lies in the source of a preferred chart
`φ = extChartAt 𝓘(ℝ, E) x`, and works in that chart. Write `D = φ.target ∩ φ.symm ⁻¹' Ω` and
`b = Module.finBasis ℝ E`.

* The weighted pairing with `f` is a sum `∑ j, ∫_D (φ.symm^* w)(b j) θ_j` against test functions
  `θ_j` with compact support in `D` that do not depend on `w`
  (`SymplecticGeometry.exists_setIntegral_conj_complexAlternatingFormInner_mul_exp_eq_sum`). The
  weak equation turns it into `∫_D (u ∘ φ.symm) Φ`, with `Φ = -∑ j, ∂̄θ_j (b j)` smooth.
* The right side, read in the chart by the change of variables through the inverse chart
  (`TauCeti.setIntegral_riemannianVolume_eq_setIntegral_extChartAt_symm`, in
  `Geometry/Manifold/Riemannian/VolumeChart.lean`, from Tau Ceti's
  `Module.Basis.setIntegral_riemannianVolume_image_of_injOn`), is `∫_D (u ∘ φ.symm) Ψ`, where `Ψ`
  is `conj (ϑ_ψ f) e^{-ψ}` read in the chart and multiplied by the Riemannian Jacobian of
  `φ.symm`.
* For a smooth `u` with compact support in the chart, both sides agree by the smooth identity and
  `SymplecticGeometry.hasWeakDbarOn_dbarFunction`. Every real test function on `D` is such a `u`
  read in the chart (`TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq`), so
  `Φ = Ψ` almost everywhere on `D` (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), and
  the identity follows for every `u`.

For a general `f`, Tau Ceti's `IsCompact.exists_finite_smooth_sum_eq_one_subordinate` gives
finitely many smooth functions `χ_k`, each supported in `Ω` and the source of one chart, with
`∑ k, χ_k = 1` on the support of `f`, so that `f = ∑ k, χ_k f`
(`TauCeti.RoughForm.eq_sum_fun_smul`). The two integrands are additive in `f`, the right one by
`TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFun_add`, so the chart case applied to
each `χ_k f` gives the claims for `f`.

As a consequence, for weights `ψ₁` continuous and `ψ₂` smooth on `Ω`, a square-integrable
`(0,1)`-form `F` of weight `ψ₂` whose representative is such a form `f` lies in the domain of
the Hilbert adjoint of `SymplecticGeometry.weakDbar E Ω ψ₁ ψ₂`, which sends it to the class of
`e^{ψ₁ - ψ₂} ϑ_{ψ₂} f`. Both weighted inner products are integrals over `Ω` against `μ`
(`SymplecticGeometry.integral_weightedRestrict`), the densities combine as
`e^{-ψ₁} e^{ψ₁ - ψ₂} = e^{-ψ₂}`, and the identity above, conjugated, gives `⟪g, u⟫ = ⟪F, w⟫` for
every `(u, w)` in the graph; Mathlib's `LinearPMap.mem_adjoint_domain_of_exists` and
`LinearPMap.adjoint_apply_eq` conclude.

## Main results

* `SymplecticGeometry.HasWeakDbarOn.setIntegral_complexAlternatingFormInner_mul_exp`: the weighted
  formal adjoint identity for a weak `∂̄` and a form with compact support in `Ω`.
* `SymplecticGeometry.HasWeakDbarOn.integrableOn_complexAlternatingFormInner_mul_exp` and
  `SymplecticGeometry.HasWeakDbarOn.integrableOn_conj_mul_dbarFormalAdjointFun_mul_exp`: its two
  integrands are integrable on `Ω`.
* `SymplecticGeometry.mem_domain_adjoint_weakDbar`, `SymplecticGeometry.adjoint_weakDbar_apply`:
  a smooth compactly supported `(0,1)`-form lies in the domain of the adjoint of the weak `∂̄`,
  which sends it to the class of `e^{ψ₁ - ψ₂} ϑ_{ψ₂} f`.
* `SymplecticGeometry.norm_adjoint_weakDbar_sq`: the squared norm of that image is
  `∫_Ω |ϑ_{ψ₂} f|² e^{ψ₁ - 2 ψ₂} dμ`.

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

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- An instance rather than `attribute [local instance]`: with the attribute, elaborating the proof
-- of `adjoint_weakDbar_apply` runs out of heartbeats.
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace

variable {Ω : Set M} {ψ : M → ℝ} {f : SmoothForm 𝓘(ℝ, E) M ℂ 1} {u : M → ℂ}
  {w : RoughForm 𝓘(ℝ, E) M ℂ 1}

omit [T2Space M] in
/-- The weak equation, read in the chart: for a form `f` supported in the chart at `x`, there is a
continuous `Φ` on the model such that whenever `∂̄u = w` weakly on `Ω`, the weighted pairing
`conj ⟪w, f⟫ e^{-ψ}` is integrable on `Ω` with integral `∫_D (u ∘ φ.symm) Φ` over the chart image
`D` of `Ω`, and `(u ∘ φ.symm) Φ` is integrable on `D`. -/
private theorem exists_setIntegral_conj_complexAlternatingFormInner_mul_exp_eq_chart
    (hΩ : IsOpen Ω) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) (x : M)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω ∩ (extChartAt 𝓘(ℝ, E) x).source) :
    ∃ Φ : E → ℂ, Continuous Φ ∧ ∀ (u : M → ℂ) (w : RoughForm 𝓘(ℝ, E) M ℂ 1),
      HasWeakDbarOn Ω u w →
      IntegrableOn (fun z ↦ u ((extChartAt 𝓘(ℝ, E) x).symm z) * Φ z)
        ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω)
        (Module.finBasis ℝ E).addHaar ∧
      IntegrableOn (fun y ↦ conj (complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1 (w y)
        (f.val y)) * Real.exp (-ψ y)) Ω (riemannianVolume 𝓘(ℝ, E) M) ∧
      ∫ y in Ω, conj (complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1 (w y) (f.val y)) *
          Real.exp (-ψ y) ∂riemannianVolume 𝓘(ℝ, E) M =
        ∫ z in (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω,
          u ((extChartAt 𝓘(ℝ, E) x).symm z) * Φ z ∂(Module.finBasis ℝ E).addHaar := by
  set φ := extChartAt 𝓘(ℝ, E) x
  set b := Module.finBasis ℝ E
  set D := φ.target ∩ φ.symm ⁻¹' Ω
  obtain ⟨θ, hθ, hpair⟩ :=
    exists_setIntegral_conj_complexAlternatingFormInner_mul_exp_eq_sum hΩ hψ x hf hfΩ
  -- The `∂̄` of the test functions, evaluated on the basis vectors.
  set dθ : Fin (Module.finrank ℝ E) → E → ℂ := fun j z ↦ conjWirtingerDeriv (θ j) z (b j)
  have hθ1 (j) : ContDiff ℝ 1 (θ j) := (hθ j).1.of_le (by norm_cast)
  have hdθ (j) : Continuous (dθ j) := (hθ1 j).continuous_conjWirtingerDeriv_apply (b j)
  refine ⟨fun z ↦ -∑ j, dθ j z, (continuous_finsetSum _ fun j _ ↦ hdθ j).neg, fun u w h ↦ ?_⟩
  have hu : LocallyIntegrableOn (fun z ↦ u (φ.symm z)) D b.addHaar :=
    (hasWeakDbarOn_def.1 h x 0).1
  have hi (j) : IntegrableOn (fun z ↦ u (φ.symm z) * dθ j z) D b.addHaar :=
    hu.integrable_mul_conjWirtingerDeriv (hθ1 j) (hθ j).2.1 (hθ j).2.2 (b j)
  obtain ⟨hI, hE⟩ := hpair w fun j ↦ (hasWeakDbarOn_def.1 h x (b j)).2.1
  simp only [mul_neg, Finset.mul_sum]
  refine ⟨(integrable_finsetSum _ fun j _ ↦ hi j).neg, hI, ?_⟩
  rw [hE, integral_neg, integral_finsetSum _ fun j _ ↦ hi j, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hasWeakDbarOn_def.1 h x (b j)).2.2 (θ j) (hθ j).1 (hθ j).2.1 (hθ j).2.2, neg_neg]

omit [T2Space M] in
/-- The right side of the identity, read in the chart: for a form `f` supported in the chart at
`x`, the function `u · conj (ϑ_ψ f) e^{-ψ}` is integrable on `Ω` exactly when its reading through
the inverse chart, weighted by the Riemannian Jacobian, is integrable on the chart image `D` of
`Ω`, and then the two integrals agree. -/
private theorem integrableOn_mul_conj_dbarFormalAdjointFun_mul_exp_iff_and_eq_chart
    (hΩ : IsOpen Ω) (x : M)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω ∩ (extChartAt 𝓘(ℝ, E) x).source)
    (u : M → ℂ) :
    (IntegrableOn (fun y ↦ u y *
        (conj ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f y) *
          Real.exp (-ψ y))) Ω (riemannianVolume 𝓘(ℝ, E) M) ↔
      IntegrableOn (fun z ↦ u ((extChartAt 𝓘(ℝ, E) x).symm z) *
          riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) (extChartAt 𝓘(ℝ, E) x).symm z •
            (conj ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f
              ((extChartAt 𝓘(ℝ, E) x).symm z)) *
              Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) x).symm z))))
        ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω)
        (Module.finBasis ℝ E).addHaar) ∧
    ∫ y in Ω, u y *
        (conj ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f y) *
          Real.exp (-ψ y)) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ z in (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω,
        u ((extChartAt 𝓘(ℝ, E) x).symm z) *
          riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) (extChartAt 𝓘(ℝ, E) x).symm z •
            (conj ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f
              ((extChartAt 𝓘(ℝ, E) x).symm z)) *
              Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) x).symm z))) ∂(Module.finBasis ℝ E).addHaar := by
  set φ := extChartAt 𝓘(ℝ, E) x
  set b := Module.finBasis ℝ E
  set g : M → ℂ := fun y ↦
    conj ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f y) *
      Real.exp (-ψ y)
  have hugS : ∀ y ∈ Ω, y ∉ φ.source → u y * g y = 0 := fun y _ hy ↦ by
    have hy' : y ∉ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val := fun h ↦ hy (hfΩ h).2
    simp [g, SmoothAlmostComplexStructure.dbarFormalAdjointFun_eq_zero _ ψ hy']
  have hi := integrableOn_riemannianVolume_iff_integrableOn_extChartAt_symm hΩ b x hugS
  have he := setIntegral_riemannianVolume_eq_setIntegral_extChartAt_symm hΩ b x hugS
  simp only [← mul_smul_comm] at hi he
  exact ⟨hi, he⟩

/-- The function `Φ` of `exists_setIntegral_conj_complexAlternatingFormInner_mul_exp_eq_chart`
is, almost everywhere on the chart image `D` of `Ω`, the reading through the inverse chart of
`conj (ϑ_ψ f) e^{-ψ}`, weighted by the Riemannian Jacobian: both sides agree when tested against
every smooth `u` with compact support in the chart. -/
private theorem ae_eq_of_setIntegral_conj_complexAlternatingFormInner_mul_exp_eq_chart
    (hΩ : IsOpen Ω) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω) (x : M)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω ∩ (extChartAt 𝓘(ℝ, E) x).source)
    {Φ : E → ℂ} (hΦc : Continuous Φ) (hkey : ∀ (u : M → ℂ) (w : RoughForm 𝓘(ℝ, E) M ℂ 1),
      HasWeakDbarOn Ω u w →
      ∫ y in Ω, conj (complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1 (w y) (f.val y)) *
          Real.exp (-ψ y) ∂riemannianVolume 𝓘(ℝ, E) M =
        ∫ z in (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω,
          u ((extChartAt 𝓘(ℝ, E) x).symm z) * Φ z ∂(Module.finBasis ℝ E).addHaar) :
    ∀ᵐ z ∂(Module.finBasis ℝ E).addHaar,
      z ∈ (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω →
      Φ z = riemannianJacobian (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E) (extChartAt 𝓘(ℝ, E) x).symm z •
        (conj ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f
          ((extChartAt 𝓘(ℝ, E) x).symm z)) * Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) x).symm z))) := by
  set φ := extChartAt 𝓘(ℝ, E) x
  set b := Module.finBasis ℝ E
  set D := φ.target ∩ φ.symm ⁻¹' Ω
  have hDo : IsOpen D := isOpen_extChartAt_target_inter_preimage hΩ x
  have hDm : MeasurableSet D := hDo.measurableSet
  have hfΩ' : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω := hfΩ.trans inter_subset_left
  set g : M → ℂ := fun y ↦
    conj ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f y) *
      Real.exp (-ψ y)
  set Ψ : E → ℂ := fun z ↦ riemannianJacobian (I := 𝓘(ℝ, E)) b φ.symm z • g (φ.symm z)
  have hΨli : LocallyIntegrableOn Ψ D b.addHaar := by
    have hsymm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ.symm D :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x).of_le (by simp)).mono inter_subset_left
    have hgc : ContinuousOn g Ω :=
      ((SmoothAlmostComplexStructure.contMDiff_dbarFormalAdjointFun _ hΩ hψ
        hfΩ').continuous.continuousOn.star).mul
        (continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
          hψ.continuousOn.neg))
    exact ((continuousOn_riemannianJacobian b hsymm hDo).smul
      (hgc.comp (hsymm.continuousOn) fun z hz ↦ hz.2)).locallyIntegrableOn hDm
  have h0 := hDo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hΦc.continuousOn.locallyIntegrableOn hDm).sub hΨli) fun g₀ hg₀ hg₀c hg₀D ↦ ?_
  · filter_upwards [h0] with z hz hzD using sub_eq_zero.1 (hz hzD)
  have hg₀t : tsupport (fun z ↦ (g₀ z : ℂ)) ⊆ φ.target :=
    (tsupport_comp_subset ofReal_zero g₀).trans (hg₀D.trans inter_subset_left)
  obtain ⟨u₀, hu₀, -, -, hu₀φ⟩ := Manifold.exists_contMDiff_comp_extChartAt_symm_eq
    (I := 𝓘(ℝ, E)) (c := x) (ofRealCLM.contDiff.comp hg₀) (hg₀c.comp_left ofReal_zero) hg₀t
  have h1 := hkey u₀ _ (hasWeakDbarOn_dbarFunction hΩ (hu₀.contMDiffOn.of_le (by norm_cast)))
  have h2 := (SmoothAlmostComplexStructure.ofComplexManifold E M
    ).setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp hΩ hψ hf hfΩ'
      hu₀.contMDiffOn
  have h3 : ∫ y in Ω, u₀ y * g y ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ z in D, u₀ (φ.symm z) * Φ z ∂b.addHaar := by
    rw [← h1]
    calc ∫ y in Ω, u₀ y * g y ∂riemannianVolume 𝓘(ℝ, E) M = conj (∫ y in Ω, conj (u₀ y) *
          (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f y *
          Real.exp (-ψ y) ∂riemannianVolume 𝓘(ℝ, E) M) := by
          rw [← integral_conj]
          simp only [g, map_mul, conj_conj, conj_ofReal, mul_assoc]
      _ = _ := by
          rw [← h2, ← integral_conj]
          simp only [map_mul, conj_ofReal, SmoothAlmostComplexStructure.dbarRoughForm_def]
  rw [(integrableOn_mul_conj_dbarFormalAdjointFun_mul_exp_iff_and_eq_chart hΩ x hfΩ u₀).2] at h3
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

/-- The two integrability statements and the identity, proved together, for a form supported in
the source of the chart at `x`. -/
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
  have hDm : MeasurableSet ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω) :=
    (isOpen_extChartAt_target_inter_preimage hΩ x).measurableSet
  obtain ⟨Φ, hΦc, hkey⟩ :=
    exists_setIntegral_conj_complexAlternatingFormInner_mul_exp_eq_chart hΩ hψ x hf hfΩ
  have hae := ae_eq_of_setIntegral_conj_complexAlternatingFormInner_mul_exp_eq_chart hΩ hψ x hf
    hfΩ hΦc fun u w h ↦ (hkey u w h).2.2
  obtain ⟨hiΦ, hI, hE⟩ := hkey u w huw
  obtain ⟨hcovI, hcovE⟩ := integrableOn_mul_conj_dbarFormalAdjointFun_mul_exp_iff_and_eq_chart
    (ψ := ψ) hΩ x hfΩ u
  rw [setIntegral_congr_ae hDm (hae.mono fun z hz hzD ↦ congrArg (_ * ·) (hz hzD))] at hE
  have hug := hcovI.2 (hiΦ.congr_fun_ae ((ae_restrict_iff' hDm).2
    (hae.mono fun z hz hzD ↦ congrArg (_ * ·) (hz hzD))))
  have hconj (F : M → ℂ) (hF : IntegrableOn F Ω (riemannianVolume 𝓘(ℝ, E) M)) :
      IntegrableOn (fun y ↦ conj (F y)) Ω (riemannianVolume 𝓘(ℝ, E) M) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hF
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_mul, conj_conj, conj_ofReal] using hconj _ hI
  · simpa only [map_mul, conj_conj, conj_ofReal, mul_assoc] using hconj _ hug
  · rw [← conj_conj (∫ y in Ω, _ ∂riemannianVolume 𝓘(ℝ, E) M), ← integral_conj]
    simp only [map_mul, conj_ofReal]
    rw [hE, ← hcovE, ← integral_conj]
    simp only [map_mul, conj_conj, conj_ofReal, mul_assoc]

/-- The two integrability statements and the identity, for a form with compact support in `Ω`.
A finite smooth partition of unity on the support of `f` cuts it into pieces supported in charts,
for which they are `HasWeakDbarOn.formalAdjoint_aux`, and all three are additive in the form. -/
private theorem HasWeakDbarOn.formalAdjoint_aux_of_tsupport_subset (huw : HasWeakDbarOn Ω u w)
    (hΩ : IsOpen Ω) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω) :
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
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  obtain ⟨n, χ, c, hχ, hsum⟩ := hf.exists_finite_smooth_sum_eq_one_subordinate 𝓘(ℝ, E)
    (U := fun x : M ↦ Ω ∩ (extChartAt 𝓘(ℝ, E) x).source)
    (fun x ↦ hΩ.inter (isOpen_extChartAt_source x))
    fun y hy ↦ mem_iUnion.2 ⟨y, hfΩ hy, mem_extChartAt_source y⟩
  have hk (k : Fin n) := huw.formalAdjoint_aux hΩ hψ (c k) (f := SmoothForm.funSMulₗ (χ k) f)
    (by rw [SmoothForm.coe_funSMulₗ]; exact hf.smul_left (f := ⇑(χ k)))
    (by
      rw [SmoothForm.coe_funSMulₗ]
      exact (tsupport_smul_subset_left (M := ℝ) (α := E [⋀^Fin 1]→L[ℝ] ℂ) (χ k) f.val).trans
        (hχ k))
  rw [← f.sum_funSMulₗ_eq_self χ hsum, ← J.dbarFormalAdjointFunₗ_apply, map_sum]
  simp only [Submodule.coe_sum, Finset.sum_apply, map_sum, Finset.sum_mul, Finset.mul_sum,
    J.dbarFormalAdjointFunₗ_apply]
  refine ⟨integrable_finsetSum _ fun k _ ↦ (hk k).1, integrable_finsetSum _ fun k _ ↦ (hk k).2.1,
    ?_⟩
  rw [integral_finsetSum _ fun k _ ↦ (hk k).1, integral_finsetSum _ fun k _ ↦ (hk k).2.1]
  exact Finset.sum_congr rfl fun k _ ↦ (hk k).2.2

/-- If `∂̄u = w` weakly on an open set `Ω` of a complex manifold with a smooth Riemannian metric,
then for a weight `ψ` smooth on `Ω` and a smooth complex `1`-form `f` with compact support inside
`Ω`, the weighted pairing `⟪w, f⟫ e^{-ψ}` is integrable on `Ω` for the Riemannian volume. -/
theorem HasWeakDbarOn.integrableOn_complexAlternatingFormInner_mul_exp
    (huw : HasWeakDbarOn Ω u w) (hΩ : IsOpen Ω) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω) :
    IntegrableOn (fun y ↦ complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1 (w y)
      (f.val y) * Real.exp (-ψ y)) Ω (riemannianVolume 𝓘(ℝ, E) M) :=
  (huw.formalAdjoint_aux_of_tsupport_subset hΩ hψ hf hfΩ).1

/-- If `∂̄u = w` weakly on an open set `Ω` of a complex manifold with a smooth Riemannian metric,
then for a weight `ψ` smooth on `Ω` and a smooth complex `1`-form `f` with compact support inside
`Ω`, the function `conj u · ϑ_ψ f · e^{-ψ}` is integrable on `Ω` for the Riemannian volume. -/
theorem HasWeakDbarOn.integrableOn_conj_mul_dbarFormalAdjointFun_mul_exp
    (huw : HasWeakDbarOn Ω u w) (hΩ : IsOpen Ω) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω) :
    IntegrableOn (fun y ↦ conj (u y) *
      (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f y *
      Real.exp (-ψ y)) Ω (riemannianVolume 𝓘(ℝ, E) M) :=
  (huw.formalAdjoint_aux_of_tsupport_subset hΩ hψ hf hfΩ).2.1

/-- **The weighted formal adjoint identity for a weak `∂̄`.** Let `M` be a complex manifold with a
smooth Riemannian metric and its volume `dV`, `Ω` an open set, `ψ` a weight smooth on `Ω`, and
`f` a smooth complex `1`-form with compact support inside `Ω`. If `∂̄u = w` weakly on `Ω`, then
`∫_Ω ⟪w, f⟫ e^{-ψ} dV = ∫_Ω conj u · ϑ_ψ f · e^{-ψ} dV`, where `ϑ_ψ f` is the weighted formal
adjoint `TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFun` for the complex structure of
`M`. -/
theorem HasWeakDbarOn.setIntegral_complexAlternatingFormInner_mul_exp
    (huw : HasWeakDbarOn Ω u w) (hΩ : IsOpen Ω) (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Ω)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω) :
    ∫ y in Ω, complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1 (w y) (f.val y) *
        Real.exp (-ψ y) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ y in Ω, conj (u y) *
        (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ f y *
        Real.exp (-ψ y) ∂riemannianVolume 𝓘(ℝ, E) M :=
  (huw.formalAdjoint_aux_of_tsupport_subset hΩ hψ hf hfΩ).2.2

section Adjoint

variable {ψ₁ ψ₂ : M → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] in
/-- For `Ω` open, a weight `ψ₁` continuous on `Ω`, a weight `ψ₂` smooth on `Ω` and a smooth
complex `1`-form `f` with compact support inside `Ω`, the function `e^{ψ₁ - ψ₂} ϑ_{ψ₂} f` is
square integrable for the weighted measure of weight `ψ₁`. -/
theorem memLp_exp_sub_mul_dbarFormalAdjointFun (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω)
    (hψ₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ₂ Ω)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω) :
    MemLp (fun x ↦ (Real.exp (ψ₁ x - ψ₂ x) : ℂ) *
        (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ₂ f x) 2
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁) := by
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  set g : M → ℂ := fun x ↦ (Real.exp (ψ₁ x - ψ₂ x) : ℂ) * J.dbarFormalAdjointFun ψ₂ f x
  have hts : tsupport g ⊆ tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val :=
    (tsupport_mul_subset_right).trans (J.tsupport_dbarFormalAdjointFun_subset ψ₂ f)
  have hc : Continuous g :=
    ContinuousOn.continuous_of_tsupport_subset ((continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hψ₁.sub hψ₂.continuousOn))).mul
        (J.contMDiff_dbarFormalAdjointFun hΩ hψ₂ hfΩ).continuous.continuousOn) hΩ (hts.trans hfΩ)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (hf.mono' ((subset_tsupport _).trans hts))
  exact memLp_of_norm_le_of_measure_support_ne_top hc.aestronglyMeasurable (ae_of_all _ hC)
    (weightedRestrict_lt_top_of_isCompact hΩ hψ₁ hf hfΩ).ne
    (fun _ hx ↦ image_eq_zero_of_notMem_tsupport (f := g) fun h ↦ hx (hts h)) 2

variable [SecondCountableTopology M]

/-- Let `Ω` be open, `ψ₁` a weight continuous on `Ω`, `ψ₂` a weight smooth on `Ω`, and `F` a
square-integrable `(0,1)`-form for the weight `ψ₂` represented by a smooth `1`-form `f` with
compact support inside `Ω`. For every pair `(u, w)` in the graph of the weak `∂̄`
`weakDbar E Ω ψ₁ ψ₂`, the pairing `⟪F, w⟫` for the weight `ψ₂` equals the pairing `⟪g, u⟫` for
the weight `ψ₁`, where `g` is the class of `e^{ψ₁ - ψ₂} ϑ_{ψ₂} f`. -/
theorem inner_toLp_exp_sub_mul_dbarFormalAdjointFun_eq_inner (hΩ : IsOpen Ω)
    (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ₂ Ω)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      F.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (f.val x))
    {u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)}
    {w : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (huw : (u, w) ∈ (weakDbar E Ω ψ₁ ψ₂).graph) :
    inner ℂ ((memLp_exp_sub_mul_dbarFormalAdjointFun hΩ hψ₁ hψ₂ hf hfΩ).toLp _) u =
      inner ℂ F w := by
  have hψ₁m : AEMeasurable ψ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    hψ₁.aemeasurable hΩ.measurableSet
  have hψ₂m : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    hψ₂.continuousOn.aemeasurable hΩ.measurableSet
  have hid := ((mem_graph_weakDbar_iff hΩ hψ₁m hψ₂m).1
    huw).setIntegral_complexAlternatingFormInner_mul_exp hΩ hψ₂ hf hfΩ
  have hL : inner ℂ ((memLp_exp_sub_mul_dbarFormalAdjointFun hΩ hψ₁ hψ₂ hf hfΩ).toLp _) u =
      ∫ x in Ω, Real.exp (-ψ₁ x) • (conj ((Real.exp (ψ₁ x - ψ₂ x) : ℂ) *
        (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ₂ f x) * u x)
        ∂riemannianVolume 𝓘(ℝ, E) M := by
    rw [L2.inner_def, ← integral_weightedRestrict hψ₁m]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_exp_sub_mul_dbarFormalAdjointFun hΩ hψ₁ hψ₂ hf hfΩ).coeFn_toLp]
      with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  have hR : inner ℂ F w = ∫ x in Ω, Real.exp (-ψ₂ x) •
      complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1 (f.val x)
        ((WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (w.val x))
        ∂riemannianVolume 𝓘(ℝ, E) M := by
    rw [Submodule.coe_inner, LpSection.inner_def, ← integral_weightedRestrict hψ₂m]
    refine integral_congr_ae ?_
    filter_upwards [hF] with x hx
    rw [hx, ← WithHermitianGram.inner_toWithHermitianGram, ContinuousLinearEquiv.apply_symm_apply]
  rw [hL, hR, ← conj_conj (∫ x in Ω, Real.exp (-ψ₂ x) • _ ∂_), ← integral_conj]
  simp only [real_smul, map_mul, conj_ofReal, conj_complexAlternatingFormInner]
  simp only [mul_comm (Real.exp (-ψ₂ _) : ℂ)]
  rw [hid, ← integral_conj]
  refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
  have he : (Real.exp (-ψ₁ x) : ℂ) * Real.exp (ψ₁ x - ψ₂ x) = Real.exp (-ψ₂ x) := by
    rw [← ofReal_mul, ← Real.exp_add]
    ring_nf
  simp only [map_mul, conj_conj, conj_ofReal]
  linear_combination
    (conj ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ₂ f x) *
      u x) * he

/-- **A smooth compactly supported `(0,1)`-form lies in the domain of the Hilbert adjoint of the
weak `∂̄`.** Let `Ω` be open, `ψ₁` a weight continuous on `Ω`, `ψ₂` a weight smooth on `Ω`, and
`F` a square-integrable `(0,1)`-form for the weight `ψ₂` represented by a smooth `1`-form `f`
with compact support inside `Ω`. Then `F` lies in the domain of the adjoint of
`weakDbar E Ω ψ₁ ψ₂`. -/
theorem mem_domain_adjoint_weakDbar (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω)
    (hψ₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ₂ Ω)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      F.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (f.val x)) :
    F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain :=
  LinearPMap.mem_adjoint_domain_of_exists _ ⟨_, fun v ↦
    inner_toLp_exp_sub_mul_dbarFormalAdjointFun_eq_inner hΩ hψ₁ hψ₂ hf hfΩ hF
      ((weakDbar E Ω ψ₁ ψ₂).mem_graph v)⟩

/-- **The Hilbert adjoint of the weak `∂̄` on a smooth compactly supported `(0,1)`-form.** Let `Ω`
be open, `ψ₁` a weight continuous on `Ω`, `ψ₂` a weight smooth on `Ω`, and `F` a
square-integrable `(0,1)`-form for the weight `ψ₂` represented by a smooth `1`-form `f` with
compact support inside `Ω`. Then the adjoint of `weakDbar E Ω ψ₁ ψ₂` sends `F` to the class of
`e^{ψ₁ - ψ₂} ϑ_{ψ₂} f`, where `ϑ_{ψ₂}` is the weighted formal adjoint
`TauCeti.SmoothAlmostComplexStructure.dbarFormalAdjointFun` for the complex structure of `M`. -/
theorem adjoint_weakDbar_apply (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω)
    (hψ₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ₂ Ω)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      F.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (f.val x)) :
    LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)
        ⟨F, mem_domain_adjoint_weakDbar hΩ hψ₁ hψ₂ hf hfΩ hF⟩ =
      (memLp_exp_sub_mul_dbarFormalAdjointFun hΩ hψ₁ hψ₂ hf hfΩ).toLp _ := by
  have hT := dense_domain_weakDbar (E := E) hΩ hψ₁ hψ₂.continuousOn
  have key : ∀ v : (weakDbar E Ω ψ₁ ψ₂).domain, inner ℂ
      ((memLp_exp_sub_mul_dbarFormalAdjointFun hΩ hψ₁ hψ₂ hf hfΩ).toLp _) (v : Lp ℂ 2 _) =
        inner ℂ F (weakDbar E Ω ψ₁ ψ₂ v) := fun v ↦
    inner_toLp_exp_sub_mul_dbarFormalAdjointFun_eq_inner hΩ hψ₁ hψ₂ hf hfΩ hF
      ((weakDbar E Ω ψ₁ ψ₂).mem_graph v)
  exact LinearPMap.adjoint_apply_eq hT _ key

/-- **The norm of the Hilbert adjoint of the weak `∂̄` on a smooth compactly supported
`(0,1)`-form.** Let `Ω` be open, `ψ₁` a weight continuous on `Ω`, `ψ₂` a weight smooth on `Ω`,
and `F` a square-integrable `(0,1)`-form for the weight `ψ₂` represented by a smooth `1`-form `f`
with compact support inside `Ω`. Then the squared norm of the image of `F` under the adjoint of
`weakDbar E Ω ψ₁ ψ₂` is `∫_Ω |ϑ_{ψ₂} f|² e^{ψ₁ - 2 ψ₂} dμ`. -/
theorem norm_adjoint_weakDbar_sq (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω)
    (hψ₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ₂ Ω)
    (hf : HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) f.val)
    (hfΩ : tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) f.val ⊆ Ω)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      F.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x (f.val x))
    (hFT : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain) :
    ‖LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hFT⟩‖ ^ 2 =
      ∫ x in Ω, ‖(SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ₂ f x‖ ^
        2 * Real.exp (ψ₁ x - 2 * ψ₂ x) ∂riemannianVolume 𝓘(ℝ, E) M := by
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hc := MemLp.coeFn_toLp (memLp_exp_sub_mul_dbarFormalAdjointFun hΩ hψ₁ hψ₂ hf hfΩ)
  rw [adjoint_weakDbar_apply hΩ hψ₁ hψ₂ hf hfΩ hF, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    L2.inner_def, integral_congr_ae (g := fun x ↦ ((‖(Real.exp (ψ₁ x - ψ₂ x) : ℂ) *
      J.dbarFormalAdjointFun ψ₂ f x‖ ^ 2 : ℝ) : ℂ)) (hc.mono fun x hx ↦ by
        rw [hx, inner_self_eq_norm_sq_to_K]; push_cast; rfl),
    integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re,
    integral_weightedRestrict (hψ₁.aemeasurable hΩ.measurableSet)]
  refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
  have hexp : Real.exp (-ψ₁ x) * Real.exp (ψ₁ x - ψ₂ x) ^ 2 = Real.exp (ψ₁ x - 2 * ψ₂ x) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  simp only [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow]
  linear_combination ‖J.dbarFormalAdjointFun ψ₂ f x‖ ^ 2 * hexp

end Adjoint

end SymplecticGeometry

end
