/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Adjoint.Basic
public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.JetOperator
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import SymplecticGeometry.Analysis.Sobolev.Cylinder.InnerWeakDeriv
import SymplecticGeometry.Analysis.Sobolev.Strip.Jet
import TauCeti.MeasureTheory.Function.Holder

/-!
# The reflected weak form of the kernel of `∂ₛ + i ∂ₜ + B` on `W^{1,p}`

Let `F` be a finite-dimensional complex inner product space and `a : ℝ × ℝ → F × F × F →L[ℝ] F`
an essentially bounded coefficient field on jets `(v, b, c)` (value, `∂ₛ`, `∂ₜ`) of maps
`ℝ × ℝ → F`, with principal part `b + i c` and zero-order part `B z = a z ∘ inl`, so that its
operator is `D = ∂ₛ + i ∂ₜ + B`. Let `x = (ξ, ξ_s, ξ_t)` be an element of the Sobolev space
`W^{1,p}` of the cylinder with `D x = 0`, that is, `TauCeti.jetOperator p stripMeasure a x = 0`.

This file shows that the value `ξ`, reflected to `y (s, t) = ξ (-s, t)`, is a weak annihilator of
the reflected adjoint field `SymplecticGeometry.Floer.reflectedAdjointCoeff a`: for every test
section `ζ` of the cylinder, `∫ Re ⟪y, a† (jet ζ)⟫ = 0` over the strip. Together with
`y ∈ Lᵖ`, this is the hypothesis of
`SymplecticGeometry.Floer.exists_contDiff_periodic_ae_eq_of_forall_integral_inner_jet_eq_zero`
(for `p > 1`), which then gives `y`, hence `ξ`, a smooth periodic representative when `B` is
smooth.

## Main results

* `SymplecticGeometry.Floer.memLp_fst_apply_neg_fst`: the reflected value of an `Lᵖ` jet is in
  `Lᵖ`.
* `SymplecticGeometry.Floer.integral_re_inner_reflectedAdjointCoeff_eq_zero_of_jetOperator_eq_zero`:
  the reflected value of a kernel element in `W^{1,p}` annihilates the reflected adjoint field.

## Proof

The reflection `ρ (s, t) = (-s, t)` preserves the measure of the strip
(`TauCeti.StripSobolev.measurePreserving_neg_fst_strip`) and maps the test section `ζ` to the
test section `η = ζ ∘ ρ` (`TauCeti.CylinderSobolev.comp_neg_fst_mem_testSection`), whose jet is
that of `ζ` at `ρ z` with the sign of `∂ₛ` reversed (`TauCeti.StripSobolev.jet_comp_neg_fst`).
After the change of variables the integrand is `Re ⟪ξ, -∂ₛη + i ∂ₜη + Bᵀ η⟫`. Integrating by
parts against `x` in each direction
(`TauCeti.CylinderSobolev.integral_re_inner_add_eq_zero_of_mem_W1p`, applied to `η` and to `i η`),
and using that multiplication by `i` is skew and that `Bᵀ` is the adjoint of `B` for
`Re ⟪·, ·⟫`, turns it into `Re ⟪ξ_s + i ξ_t + B ξ, η⟫ = Re ⟪a (x), η⟫`, which vanishes almost
everywhere since `D x = 0`.

The formal adjoint is computed as in Appendix C.1 of McDuff–Salamon; this file was not compared
with the book.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix C.1][McDuffSalamon2012]
-/

public section

open Complex MeasureTheory TauCeti
open ContinuousLinearMap (inl realAdjoint)
open TauCeti.StripSobolev (jet jet_apply stripMeasure)
open TauCeti.CylinderSobolev (testSection)
open scoped ENNReal

namespace SymplecticGeometry.Floer

/-- The value component of an `Lᵖ` jet on the strip, reflected in `s`, is in `Lᵖ`. -/
theorem memLp_fst_apply_neg_fst {V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞}
    (x : Lp (V × V × V) p stripMeasure) :
    MemLp (fun z : ℝ × ℝ ↦ (x (-z.1, z.2)).1) p stripMeasure :=
  ((Lp.memLp x).comp_measurePreserving StripSobolev.measurePreserving_neg_fst_strip).fst

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The pointwise identity behind the reflected weak form: for vectors `v, b, c, w, w_s, w_t` and
a real linear map `A`, `Re ⟪v, -w_s + i w_t + Aᵀ w⟫` equals
`Re ⟪A v + b + i c, w⟫ - (Re ⟪b, w⟫ + Re ⟪v, w_s⟫) + (Re ⟪c, i w⟫ + Re ⟪v, i w_t⟫)`. -/
private theorem re_inner_neg_add_smul_add_realAdjoint (A : F →L[ℝ] F) (v b c w ws wt : F) :
    (inner ℂ v (-ws + I • wt + realAdjoint A w)).re =
      (inner ℂ (A v + b + I • c) w).re - ((inner ℂ b w).re + (inner ℂ v ws).re) +
        ((inner ℂ c (I • w)).re + (inner ℂ v (I • wt)).re) := by
  have hA : (inner ℂ v (realAdjoint A w)).re = (inner ℂ (A v) w).re := by
    rw [← inner_conj_symm, conj_re, ContinuousLinearMap.re_inner_realAdjoint_apply,
      ← inner_conj_symm, conj_re]
  simp only [inner_add_right, inner_add_left, inner_neg_right, inner_smul_right, inner_smul_left,
    add_re, neg_re, neg_im, mul_re, I_re, I_im, conj_I] at hA ⊢
  linarith

/-- **The reflected value of a kernel element annihilates the reflected adjoint field.** Let `a`
be an essentially bounded coefficient field on jets `(v, b, c)` of maps `ℝ × ℝ → F`, with
principal part `a z (0, b, c) = b + i c`, and let `x ∈ W^{1,p}` of the cylinder satisfy
`TauCeti.jetOperator p stripMeasure a x = 0`. Then the reflected value
`y (s, t) = (x (-s, t)).1` satisfies `∫ Re ⟪y, a† (jet ζ)⟫ = 0` over the strip for every test
section `ζ` of the cylinder, where `a† = SymplecticGeometry.Floer.reflectedAdjointCoeff a`. -/
theorem integral_re_inner_reflectedAdjointCoeff_eq_zero_of_jetOperator_eq_zero
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (ha : ∀ z b c, a z (0, b, c) = b + I • c)
    (haL : MemLp a ⊤ stripMeasure) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : Lp (F × F × F) p stripMeasure} (hx : x ∈ CylinderSobolev.W1p F p)
    (hDx : jetOperator p stripMeasure a x = 0) {ζ : ℝ × ℝ → F} (hζ : ζ ∈ testSection F) :
    ∫ z, (inner ℂ (x (-z.1, z.2)).1 (reflectedAdjointCoeff a z (jet ζ z))).re
      ∂stripMeasure = 0 := by
  set η : ℝ × ℝ → F := fun z ↦ ζ (-z.1, z.2)
  have hη : η ∈ testSection F := CylinderSobolev.comp_neg_fst_mem_testSection hζ
  obtain ⟨hη2, hηp, R, hR⟩ := CylinderSobolev.mem_testSection_iff.1 hη
  have hIη : (fun z ↦ I • η z) ∈ testSection F :=
    CylinderSobolev.mem_testSection_iff.2 ⟨hη2.const_smul I, fun s t ↦ by simp [hηp],
      R, fun s t hs ↦ by simp [hR s t hs]⟩
  have hηd : Differentiable ℝ η := hη2.differentiable (by norm_num)
  -- Integrability of the pairings, by Hölder's inequality in `p` and its conjugate exponent.
  set q := p.conjExponent
  have hint {g h : ℝ × ℝ → F} (hg : MemLp g p stripMeasure) (hh : MemLp h q stripMeasure) :
      Integrable (fun z ↦ (inner ℂ (g z) (h z)).re) stripMeasure :=
    (hg.integrable_inner_of_holderConjugate (𝕜 := ℂ) hh).re
  have hxj := Lp.memLp x
  have hjη := CylinderSobolev.memLp_jet hη q
  have hjIη := CylinderSobolev.memLp_jet hIη q
  have hηq : MemLp η q stripMeasure := by simpa only [jet_apply] using hjη.fst
  have hIηq : MemLp (fun z ↦ I • η z) q stripMeasure := by simpa only [jet_apply] using hjIη.fst
  -- The two integrations by parts.
  have hs := CylinderSobolev.integral_re_inner_add_eq_zero_of_mem_W1p hx hη (Or.inl rfl)
    (P := (ContinuousLinearMap.fst ℝ F F).comp (ContinuousLinearMap.snd ℝ F (F × F)))
    (fun _ _ ↦ by simp [jet_apply])
  have ht := CylinderSobolev.integral_re_inner_add_eq_zero_of_mem_W1p hx hIη (Or.inr rfl)
    (P := (ContinuousLinearMap.snd ℝ F F).comp (ContinuousLinearMap.snd ℝ F (F × F)))
    (fun _ _ ↦ by simp [jet_apply])
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at hs ht
  rw [← integral_add (hint hxj.snd.fst hηq) (hint hxj.fst (hjη.fderiv_apply_of_jet _))] at hs
  rw [← integral_add (hint hxj.snd.snd hIηq) (hint hxj.fst (hjIη.fderiv_apply_of_jet _))] at ht
  -- `a (x) = 0` almost everywhere.
  have hax : ∀ᵐ z ∂stripMeasure, a z (x z) = 0 := by
    filter_upwards [coeFn_jetOperator haL x, Lp.coeFn_zero F p stripMeasure] with z h₁ h₂
    rw [← h₁, hDx, h₂, Pi.zero_apply]
  -- The integrand after the change of variables `z ↦ (-z.1, z.2)`.
  have hpt (z : ℝ × ℝ) : (inner ℂ (x (-(-z.1), z.2)).1
      (reflectedAdjointCoeff a (-z.1, z.2) (jet ζ (-z.1, z.2)))).re =
      (inner ℂ (a z (x z)) (η z)).re -
        ((inner ℂ (x z).2.1 (η z)).re + (inner ℂ (x z).1 (fderiv ℝ η z (1, 0))).re) +
        ((inner ℂ (x z).2.2 (I • η z)).re +
          (inner ℂ (x z).1 (fderiv ℝ (fun w ↦ I • η w) z (0, 1))).re) := by
    have hj := StripSobolev.jet_comp_neg_fst ζ z
    rw [jet_apply, Prod.mk.injEq, Prod.mk.injEq] at hj
    obtain ⟨-, hs', ht'⟩ := hj
    have hax' : a z (x z) = (a z).comp (inl ℝ F (F × F)) (x z).1 + (x z).2.1 + I • (x z).2.2 := by
      conv_lhs => rw [show x z = ((x z).1, 0, 0) + (0, (x z).2.1, (x z).2.2) by
        simp [Prod.ext_iff]]
      rw [map_add, ha, ← add_assoc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        Prod.mk_zero_zero]
    rw [hax', fderiv_fun_const_smul (hηd z), smul_apply,
      ← re_inner_neg_add_smul_add_realAdjoint, hs', ht', neg_neg, neg_neg, Prod.mk.eta,
      reflectedAdjointCoeff_apply, jet_apply, neg_neg, Prod.mk.eta]
  have hemb : MeasurableEmbedding fun z : ℝ × ℝ ↦ (-z.1, z.2) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.refl ℝ)).measurableEmbedding
  rw [← StripSobolev.measurePreserving_neg_fst_strip.integral_comp hemb]
  simp only [hpt]
  have hA : Integrable (fun z ↦ (inner ℂ (a z (x z)) (η z)).re) stripMeasure :=
    (integrable_zero _ _ _).congr (hax.mono fun z hz ↦ by simp [hz])
  have h₁ : Integrable (fun z ↦ (inner ℂ (x z).2.1 (η z)).re +
      (inner ℂ (x z).1 (fderiv ℝ η z (1, 0))).re) stripMeasure :=
    (hint hxj.snd.fst hηq).add (hint hxj.fst (hjη.fderiv_apply_of_jet _))
  have h₂ : Integrable (fun z ↦ (inner ℂ (x z).2.2 (I • η z)).re +
      (inner ℂ (x z).1 (fderiv ℝ (fun w ↦ I • η w) z (0, 1))).re) stripMeasure :=
    (hint hxj.snd.snd hIηq).add (hint hxj.fst (hjIη.fderiv_apply_of_jet _))
  have hsum := integral_add (hA.sub h₁) h₂
  simp only [Pi.sub_apply] at hsum
  rw [hsum, integral_sub hA h₁, hs, ht,
    integral_eq_zero_of_ae (hax.mono fun z hz ↦ by simp [hz])]
  simp

end SymplecticGeometry.Floer

end
