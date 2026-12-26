/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.Basic
import TauCeti.Analysis.Complex.RealChart
import SymplecticGeometry.Analysis.Sobolev.JetOperator
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm

/-!
# Smooth representatives of annihilators on the plane

Let `F` be a finite-dimensional complex inner product space and `a : ℝ × ℝ → F × F × F →L[ℝ] F`
a coefficient field on jets `(v, b, c)` (value, `∂ₛ`, `∂ₜ`) of maps `ℝ × ℝ → F`, with principal
part `b + i c` and zero-order part `B z = a z ∘ inl`, so that its operator is
`D = ∂ₛ + i ∂ₜ + B`. Pairings are taken with the real inner product `Re ⟪·, ·⟫`. This file shows
that a weak annihilator of `D` on the plane is as regular as `B`.

## Main results

* `SymplecticGeometry.exists_contDiff_ae_eq_of_forall_integral_inner_jet_eq_zero`: a locally
  `Lᵠ` map on the plane, `q > 1`, that annihilates `D ξ` for every compactly supported smooth map
  `ξ` agrees almost everywhere with a `Cˡ` map when `B` is `Cˡ`.

## Proof

The map `g` is read on `ℂ` through `TauCeti.translateChart 0`, as in Tau Ceti's private
`isWeakCRSolution_comp_translateChart` of `TauCeti/Analysis/Sobolev/Cylinder/Annihilator.lean`.
The covector field `⟪g, ·⟫`, as in Tau Ceti's
`TauCeti.SymplecticForm.eq_zero_of_forall_inner_floerSobolevOperator_eq_zero`, then annihilates the
real Cauchy–Riemann operator `∂ₛ + i ∂ₜ + B` on test functions, and Tau Ceti's
`TauCeti.exists_contDiffOn_ae_eq_of_forall_integral_apply_cauchyRiemann_eq_zero` gives a `Cˡ`
representative.

The interior regularity behind Tau Ceti's theorem is that of Appendix B.4 of McDuff–Salamon,
which Tau Ceti's files cite; this file was not compared with the book.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix B.4][McDuffSalamon2012]
-/

public section

open Complex Filter MeasureTheory Set TauCeti
open ContinuousLinearMap (inl)
open TauCeti.StripSobolev (jet jet_apply)
open scoped ENNReal InnerProductSpace Distributions

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

namespace SymplecticGeometry

/-- **Annihilators of `∂ₛ + i ∂ₜ + B` on the plane are as smooth as `B`.** Let `a` be a
coefficient field on jets `(v, b, c)` of maps `ℝ × ℝ → F`, with principal part
`a z (0, b, c) = b + i c` and zero-order part `z ↦ a z ∘ inl` of class `Cˡ`. If a locally `Lᵠ` map
`g`, `q > 1`, satisfies `∫ Re ⟪g, a (jet ξ)⟫ = 0` over the plane for every compactly supported
smooth map `ξ`, then `g` agrees almost everywhere with a map of class `Cˡ`. -/
theorem exists_contDiff_ae_eq_of_forall_integral_inner_jet_eq_zero
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (ha : ∀ z b c, a z (0, b, c) = b + I • c) {ℓ : ℕ∞}
    (hB : ContDiff ℝ ℓ fun z ↦ (a z).comp (inl ℝ F (F × F))) {q : ℝ≥0∞} (hq : 1 < q)
    {g : ℝ × ℝ → F} (hg : MemLpLoc q univ g)
    (h : ∀ ξ : ℝ × ℝ → F, ContDiff ℝ (⊤ : ℕ∞) ξ → HasCompactSupport ξ →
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
    exact h ψ (φ.contDiff.comp (contDiff_translateChart_symm 0))
      (φ.hasCompactSupport.comp_homeomorph _)
  obtain ⟨g', hg', hηg'⟩ := exists_contDiffOn_ae_eq_of_forall_integral_apply_cauchyRiemann_eq_zero
    (J := fun _ ↦ J) (S := fun w ↦ B (e w)) contDiffOn_const
    ((hB.comp (contDiff_translateChart 0)).contDiffOn) hJ2 hq hηc hcr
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

end SymplecticGeometry

end
