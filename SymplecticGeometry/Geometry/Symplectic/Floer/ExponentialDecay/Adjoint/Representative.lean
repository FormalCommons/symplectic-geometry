/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.Basic
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Analysis.Sobolev.Cylinder.Periodization
import SymplecticGeometry.Analysis.Sobolev.JetOperator
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm

/-!
# Smooth periodic representatives of annihilators on the cylinder

Let `F` be a finite-dimensional complex inner product space and `a : ℝ × ℝ → F × F × F →L[ℝ] F`
a coefficient field on jets `(v, b, c)` (value, `∂ₛ`, `∂ₜ`) of maps `ℝ × ℝ → F`, with principal
part `b + i c` and zero-order part `B z = a z ∘ inl`, so that its operator is
`D = ∂ₛ + i ∂ₜ + B`. Pairings are taken with the real inner product `Re ⟪·, ·⟫`. This file shows
that weak annihilators of `D` are as regular as `B`, on the plane and, for `a` of period one in
`t`, on the cylinder.

## Main results

* `SymplecticGeometry.Floer.exists_contDiff_ae_eq_of_forall_integral_inner_jet_eq_zero`: a
  locally `Lᵠ` map on the plane, `q > 1`, that annihilates `D ξ` for every compactly supported
  `C²` map `ξ` agrees almost everywhere with a `Cˡ` map when `B` is `Cˡ`.
* `SymplecticGeometry.Floer.exists_contDiff_periodic_ae_eq_of_forall_integral_inner_eq_zero`: for
  `a` of period one in `t`, a section `η ∈ Lᵠ` of the strip that annihilates `D ξ` for every test
  section `ξ` of the cylinder agrees almost everywhere on the strip with a `t`-periodic map of
  class `Cˡ`.

## Proof

On the plane, the map `g` is read on `ℂ` through `TauCeti.translateChart 0`, as in Tau Ceti's
private `isWeakCRSolution_comp_translateChart` of
`TauCeti/Analysis/Sobolev/Cylinder/Annihilator.lean`.
The covector field `⟪g, ·⟫`, as in Tau Ceti's
`TauCeti.SymplecticForm.eq_zero_of_forall_inner_floerSobolevOperator_eq_zero`, then annihilates the
real Cauchy–Riemann operator `∂ₛ + i ∂ₜ + B` on test functions, and Tau Ceti's
`TauCeti.exists_contDiffOn_ae_eq_of_forall_integral_apply_cauchyRiemann_eq_zero` gives a `Cˡ`
representative.

On the cylinder, the first steps are those of Tau Ceti's
`TauCeti.CylinderSobolev.memLp_two_of_forall_integral_inner_firstOrderJetCoeff_eq_zero`: `η` is
extended with period one in `t`
(`TauCeti.CylinderSobolev.exists_stronglyMeasurable_periodic_ae_eq`),
which makes it locally `Lᵠ` on the plane (`TauCeti.CylinderSobolev.memLpLoc_univ_of_periodic`) and
a weak annihilator of `D` there
(`TauCeti.CylinderSobolev.integral_inner_jet_eq_zero_of_forall_testSection`). The `Cˡ`
representative `g₀` on the plane is periodic, since `g₀` and `g₀ (·, · + 1)` are continuous and
agree almost everywhere.

The interior regularity behind Tau Ceti's theorems is that of Appendix B.4 of McDuff–Salamon,
which Tau Ceti's files cite; this file was not compared with the book.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix B.4][McDuffSalamon2012]
-/

public section

open Complex Filter MeasureTheory Set TauCeti
open ContinuousLinearMap (inl)
open TauCeti.StripSobolev (jet jet_apply stripMeasure)
open TauCeti.CylinderSobolev (testSection)
open scoped NNReal InnerProductSpace Distributions

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

namespace SymplecticGeometry.Floer

/-- **Annihilators of `∂ₛ + i ∂ₜ + B` on the plane are as smooth as `B`.** Let `a` be a
coefficient field on jets `(v, b, c)` of maps `ℝ × ℝ → F`, with principal part
`a z (0, b, c) = b + i c` and zero-order part `z ↦ a z ∘ inl` of class `Cˡ`. If a locally `Lᵠ` map
`g`, `q > 1`, satisfies `∫ Re ⟪g, a (jet ξ)⟫ = 0` over the plane for every compactly supported
`C²` map `ξ`, then `g` agrees almost everywhere with a map of class `Cˡ`. -/
theorem exists_contDiff_ae_eq_of_forall_integral_inner_jet_eq_zero
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (ha : ∀ z b c, a z (0, b, c) = b + I • c) {ℓ : ℕ∞}
    (hB : ContDiff ℝ ℓ fun z ↦ (a z).comp (inl ℝ F (F × F))) {q : ℝ≥0} (hq : 1 < q)
    {g : ℝ × ℝ → F} (hg : MemLpLoc q univ g)
    (h : ∀ ξ : ℝ × ℝ → F, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      ∫ z, (inner ℂ (g z) (a z (jet ξ z))).re = 0) :
    ∃ g₀ : ℝ × ℝ → F, ContDiff ℝ ℓ g₀ ∧ g =ᵐ[volume] g₀ := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  set B : ℝ × ℝ → F →L[ℝ] F := fun z ↦ (a z).comp (inl ℝ F (F × F))
  set J : F →L[ℝ] F := I • ContinuousLinearMap.id ℝ F
  have haB : a = fun z ↦ firstOrderJetCoeff J (B z) :=
    funext fun z ↦ eq_firstOrderJetCoeff_comp_inl fun b c ↦ by simpa [J] using ha z b c
  -- Read on `ℂ`, the covector field `⟪g, ·⟫` annihilates `∂ₛ + i ∂ₜ + B`.
  set e := translateChart 0
  set ηc : ℂ → F →L[ℝ] ℝ := fun w ↦ innerSL ℝ (g (e w))
  have hηc : MemLpLoc q (⊤ : TopologicalSpace.Opens ℂ) ηc := by
    have h' := e.memLpLoc_comp_iff (p := q) (U := univ) (f := g) (μ := (volume : Measure ℂ))
    rw [(measurePreserving_translateChart 0).map_eq, preimage_univ] at h'
    rw [TopologicalSpace.Opens.coe_top]
    exact (h'.2 hg).clm_comp (innerSL ℝ)
  have hJ2 : ∀ z ∈ (⊤ : TopologicalSpace.Opens ℂ), (fun _ ↦ J) z * (fun _ ↦ J) z = -1 :=
    fun _ _ ↦ ContinuousLinearMap.ext fun v ↦ by simp [J, smul_smul]
  have hcr : ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), F),
      ∫ w, ηc w (fderiv ℝ (φ : ℂ → F) w 1 + J (fderiv ℝ (φ : ℂ → F) w I) +
        B (e w) ((φ : ℂ → F) w)) = 0 := by
    intro φ
    set ψ : ℝ × ℝ → F := (φ : ℂ → F) ∘ e.symm
    have hψe : ψ ∘ e = φ := funext fun w ↦ by simp [ψ]
    have hpt (w : ℂ) : ηc w (fderiv ℝ (φ : ℂ → F) w 1 + J (fderiv ℝ (φ : ℂ → F) w I) +
        B (e w) ((φ : ℂ → F) w)) = (inner ℂ (g (e w)) (a (e w) (jet ψ (e w)))).re := by
      have h1 := fderiv_comp_translateChart_one ψ 0 w
      have hI := fderiv_comp_translateChart_I ψ 0 w
      rw [hψe] at h1 hI
      rw [haB, firstOrderJetCoeff_apply, jet_apply, ← h1, ← hI]
      simp only [ηc, ψ, Function.comp_apply, e.symm_apply_apply, innerSL_apply_apply,
        real_inner_eq_re_inner ℂ, RCLike.re_to_complex]
    simp only [hpt]
    rw [(measurePreserving_translateChart 0).integral_comp e.measurableEmbedding
      (fun z ↦ (inner ℂ (g z) (a z (jet ψ z))).re)]
    exact h ψ ((φ.contDiff.of_le (by simp)).comp (contDiff_translateChart_symm 0))
      (φ.hasCompactSupport.comp_homeomorph _)
  obtain ⟨g', hg', hηg'⟩ := exists_contDiffOn_ae_eq_of_forall_integral_apply_cauchyRiemann_eq_zero
    (J := fun _ ↦ J) (S := fun w ↦ B (e w)) contDiffOn_const
    ((hB.comp (contDiff_translateChart 0)).contDiffOn) hJ2 (by exact_mod_cast hq) hηc hcr
  rw [TopologicalSpace.Opens.coe_top, contDiffOn_univ] at hg'
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hηg'
  -- The vector field of `g'`, read back on the plane, is a `Cˡ` representative of `g`.
  refine ⟨fun z ↦ (InnerProductSpace.toDual ℝ F).symm (g' (e.symm z)),
    (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearEquiv.contDiff.comp
      (hg'.comp (contDiff_translateChart_symm 0)), ?_⟩
  rw [EventuallyEq, ← (measurePreserving_translateChart 0).map_eq,
    e.measurableEmbedding.ae_map_iff]
  filter_upwards [hηg'] with w hw
  simp only [e.symm_apply_apply, ← hw, ηc]
  exact ((InnerProductSpace.toDual ℝ F).symm_apply_eq.2
    (ContinuousLinearMap.ext fun _ ↦ by simp)).symm

/-- **Annihilators of `∂ₛ + i ∂ₜ + B` on the cylinder have smooth periodic representatives.**
Let `a` be a coefficient field on jets `(v, b, c)` of maps `ℝ × ℝ → F`, of period one in `t`, with
principal part `a z (0, b, c) = b + i c` and zero-order part `z ↦ a z ∘ inl` of class `Cˡ` on the
plane. If `η ∈ Lᵠ` on the strip, `q > 1`, satisfies `∫ Re ⟪η, a (jet ξ)⟫ = 0` over the strip for
every test section `ξ` of the cylinder, then `η` agrees almost everywhere on the strip with a map
of period one in `t` that is of class `Cˡ` on the plane. -/
theorem exists_contDiff_periodic_ae_eq_of_forall_integral_inner_eq_zero
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + I • c) {ℓ : ℕ∞}
    (hB : ContDiff ℝ ℓ fun z ↦ (a z).comp (inl ℝ F (F × F))) {q : ℝ≥0} (hq : 1 < q)
    {η : ℝ × ℝ → F} (hη : MemLp η q stripMeasure)
    (h : ∀ ξ ∈ testSection F, ∫ z, (inner ℂ (η z) (a z (jet ξ z))).re ∂stripMeasure = 0) :
    ∃ η₀ : ℝ × ℝ → F, ContDiff ℝ ℓ η₀ ∧ (∀ s t, η₀ (s, t + 1) = η₀ (s, t)) ∧
      η₀ =ᵐ[stripMeasure] η := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  replace h : ∀ ξ ∈ testSection F, ∫ z, ⟪η z, a z (jet ξ z)⟫_ℝ ∂stripMeasure = 0 := by
    simpa only [real_inner_eq_re_inner ℂ, RCLike.re_to_complex] using h
  have hac : Continuous a := by
    rw [funext fun z ↦ eq_firstOrderJetCoeff_comp_inl (x := a z)
      (A := I • ContinuousLinearMap.id ℝ F)
      fun b c ↦ by simpa using ha z b c]
    exact continuous_iff_continuousAt.2 fun z ↦
      continuousAt_firstOrderJetCoeff continuousAt_const hB.continuous.continuousAt
  -- A strongly measurable representative `g` of `η` of period one in `t`, locally `Lᵠ`.
  obtain ⟨g, hgm, hgper, hgη⟩ :=
    CylinderSobolev.exists_stronglyMeasurable_periodic_ae_eq (hη.toLp η)
  have hgη' : g =ᵐ[stripMeasure] η := hgη.trans hη.coeFn_toLp
  have hgloc : MemLpLoc q univ g :=
    CylinderSobolev.memLpLoc_univ_of_periodic hgm hgper hq.le (hη.ae_eq hgη'.symm)
  -- It annihilates `D` on the plane, so it has a `Cˡ` representative.
  obtain ⟨η₁, hη₁, hgη₁⟩ := exists_contDiff_ae_eq_of_forall_integral_inner_jet_eq_zero ha hB hq
    hgloc fun ξ hξ hξc ↦ by
      simpa only [real_inner_eq_re_inner ℂ, RCLike.re_to_complex] using
        CylinderSobolev.integral_inner_jet_eq_zero_of_forall_testSection hac hper
          (locallyIntegrableOn_univ.1 (hgloc.locallyIntegrableOn (by exact_mod_cast hq.le)
            isOpen_univ.isLocallyClosed)) hgper
          (fun P hP ↦ (integral_congr_ae (hgη'.mono fun z hz ↦ by rw [hz])).trans (h P hP))
          hξ hξc
  -- Continuous maps that agree almost everywhere are equal, so `η₁` has period one in `t`.
  refine ⟨η₁, hη₁, fun s t ↦ ?_, ?_⟩
  · have hmp : MeasurePreserving (fun z : ℝ × ℝ ↦ (z.1, z.2 + 1)) volume volume := by
      rw [Measure.volume_eq_prod]
      exact (MeasurePreserving.id volume).prod (measurePreserving_add_right volume 1)
    have hshift : (fun z : ℝ × ℝ ↦ η₁ (z.1, z.2 + 1)) =ᵐ[volume] η₁ := by
      filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hgη₁, hgη₁] with z hz hz'
      simp only [Function.comp_apply] at hz
      rw [← hz, hgper, hz']
    have hc : Continuous fun z : ℝ × ℝ ↦ η₁ (z.1, z.2 + 1) :=
      hη₁.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
    exact congrFun ((Continuous.ae_eq_iff_eq volume hc hη₁.continuous).1 hshift) (s, t)
  · have h' : η₁ =ᵐ[stripMeasure] g := by
      rw [StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico]
      exact ae_restrict_of_ae hgη₁.symm
    exact h'.trans hgη'

end SymplecticGeometry.Floer

end
