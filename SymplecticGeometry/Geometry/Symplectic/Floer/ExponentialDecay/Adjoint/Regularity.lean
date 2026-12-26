/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Adjoint.Basic
public import TauCeti.Analysis.Sobolev.Cylinder
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Bounded
import SymplecticGeometry.Analysis.Sobolev.JetOperator
import SymplecticGeometry.Analysis.Sobolev.Strip.Jet
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Adjoint.Equation
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Adjoint.Representative

/-!
# Regularity of square-integrable annihilators on the cylinder

Let `F` be a finite-dimensional complex inner product space and `a : ℝ × ℝ → F × F × F →L[ℝ] F`
a coefficient field on jets `(v, b, c)` of maps `ℝ × ℝ → F`, of period one in `t`, with principal
part `b + i c` and zero-order part `B z = a z ∘ inl` of class `C¹` and bounded on the strip
`ℝ × [0, 1]`, so that its operator is `D = ∂ₛ + i ∂ₜ + B`. This file shows that a section
`η ∈ L²` of the strip that annihilates `D ξ`, for the pairing `∫ Re ⟪·, ·⟫` over the strip and
every test section `ξ` of the cylinder, has a representative `η₀` that is `C¹`, of period one in
`t`, bounded, and such that `η₀ ∘ ρ`, with `ρ (s, t) = (-s, t)`, solves the equation of the
reflected adjoint field `SymplecticGeometry.Floer.reflectedAdjointCoeff a` at every point.

## Main results

* `SymplecticGeometry.Floer.exists_contDiff_bounded_reflectedAdjointCoeff_eq_zero_ae_eq`: the
  representative `η₀` and its properties.

## Proof

The three steps are separate results of the library:
`SymplecticGeometry.Floer.exists_contDiff_periodic_ae_eq_of_forall_integral_inner_jet_eq_zero`
gives a `C¹` representative of period one in `t`;
`SymplecticGeometry.Floer.reflectedAdjointCoeff_jet_comp_neg_fst_eq_zero_of_forall_testSection`
shows that its reflection solves the reflected adjoint equation; and
`TauCeti.CylinderSobolev.exists_norm_le_of_memLp_of_jetCoeff_eq_zero`, applied to the
reflection, whose zero-order part `Bᵀ ∘ ρ` is bounded on the strip by the bound of `B`, shows that
it is bounded.
The reflection preserves the measure of the strip
(`TauCeti.StripSobolev.measurePreserving_neg_fst_strip`), so it stays square-integrable.

The interior regularity behind these steps is that of Appendix B.4 of McDuff–Salamon, and the
formal adjoint that of Appendix C.1; this file was not compared with the book.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendices B.4 and C.1][McDuffSalamon2012]
-/

public section

open Complex MeasureTheory Set TauCeti
open ContinuousLinearMap (inl realAdjoint)
open TauCeti.StripSobolev (jet stripMeasure)
open TauCeti.CylinderSobolev (testSection)
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

namespace SymplecticGeometry.Floer

/-- **Square-integrable annihilators on the cylinder are `C¹`, bounded, and solve the reflected
adjoint equation.** Let `a` be a coefficient field on jets `(v, b, c)` of maps `ℝ × ℝ → F`, of
period one in `t`, with principal part `a z (0, b, c) = b + i c` and zero-order part
`z ↦ a z ∘ inl` of class `C¹` on the plane and of norm at most `K` on the strip `ℝ × [0, 1]`. If
`η ∈ L²` on the strip satisfies `∫ Re ⟪η, a (jet ξ)⟫ = 0` over the strip for every test section
`ξ` of the cylinder, then there is a map `η₀`, of class `C¹` on the plane and of period one in
`t`, that agrees with `η` almost everywhere on the strip, is bounded on the plane, and such that
`η₀ ∘ ρ`, for `ρ (s, t) = (-s, t)`, solves the equation of the reflected adjoint field `a†` of
`a`: `a† z (jet (η₀ ∘ ρ) z) = 0` for every `z`. -/
theorem exists_contDiff_bounded_reflectedAdjointCoeff_eq_zero_ae_eq
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + I • c)
    (hB : ContDiff ℝ 1 fun z ↦ (a z).comp (inl ℝ F (F × F))) {K : ℝ≥0}
    (hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖(a z).comp (inl ℝ F (F × F))‖ ≤ K)
    {η : ℝ × ℝ → F} (hη : MemLp η 2 stripMeasure)
    (h : ∀ ξ ∈ testSection F, ∫ z, (inner ℂ (η z) (a z (jet ξ z))).re ∂stripMeasure = 0) :
    ∃ η₀ : ℝ × ℝ → F, ContDiff ℝ 1 η₀ ∧ (∀ s t, η₀ (s, t + 1) = η₀ (s, t)) ∧
      η =ᵐ[stripMeasure] η₀ ∧ (∃ C : ℝ, ∀ z, ‖η₀ z‖ ≤ C) ∧
      ∀ z, reflectedAdjointCoeff a z (jet (fun w ↦ η₀ (-w.1, w.2)) z) = 0 := by
  obtain ⟨η₀, hη₀, hper₀, hηη₀⟩ :=
    exists_contDiff_periodic_ae_eq_of_forall_integral_inner_jet_eq_zero hper ha hB
      (q := 2) one_lt_two hη h
  have hac : Continuous a := by
    rw [funext fun z ↦ eq_firstOrderJetCoeff_comp_inl (x := a z)
      (A := I • ContinuousLinearMap.id ℝ F) fun b c ↦ by simpa using ha z b c]
    exact continuous_iff_continuousAt.2 fun z ↦
      continuousAt_firstOrderJetCoeff continuousAt_const hB.continuous.continuousAt
  have heq := reflectedAdjointCoeff_jet_comp_neg_fst_eq_zero_of_forall_testSection ha hac hper
    hη₀ hper₀ fun ξ hξ ↦
      (integral_congr_ae (hηη₀.mono fun z hz ↦ by rw [hz])).symm.trans (h ξ hξ)
  -- The reflection `ζ = η₀ ∘ ρ` is a square-integrable solution of the reflected equation.
  set ζ : ℝ × ℝ → F := fun w ↦ η₀ (-w.1, w.2) with hζ_def
  have hζ : ContDiff ℝ 1 ζ := hη₀.comp (contDiff_fst.neg.prodMk contDiff_snd)
  have hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t) := fun s t ↦ hper₀ (-s) t
  have hζ₂ : MemLp ζ 2 stripMeasure :=
    (hη.ae_eq hηη₀).comp_measurePreserving StripSobolev.measurePreserving_neg_fst_strip
  obtain ⟨C, hC⟩ := CylinderSobolev.exists_norm_le_of_memLp_of_jetCoeff_eq_zero
    (continuous_reflectedAdjointCoeff hac) (reflectedAdjointCoeff_apply a)
    (fun z hz ↦ (LinearIsometryEquiv.norm_map _ _).trans_le
      (hBK _ (by simpa using hz))) hζ hζper hζ₂ fun z _ ↦ heq z
  refine ⟨η₀, hη₀, hper₀, hηη₀, ⟨C, fun z ↦ ?_⟩, heq⟩
  simpa [hζ_def] using hC (-z.1, z.2)

end SymplecticGeometry.Floer

end
