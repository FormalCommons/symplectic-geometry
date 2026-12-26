/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.Holder

/-!
# The weak derivative identity on the cylinder, paired with a test section

Let `F` be a complex inner product space. An element `x = (ξ, ξ_s, ξ_t)` of the Sobolev space
`W^{1,p}(ℝ × S¹, F)` of the cylinder (`TauCeti.CylinderSobolev.W1p`) is an `Lᵖ` jet on the strip
`ℝ × [0, 1]`. This file shows that, for a test section `η` of the cylinder and a coordinate
direction `e`, the derivative component `ξ_e` of `x` and the derivative `∂ₑ η` satisfy

`∫ Re ⟪ξ_e, η⟫ + ∫ Re ⟪ξ, ∂ₑ η⟫ = 0`

over the strip, the form of integration by parts in which the pairing is the real inner product
`Re ⟪·, ·⟫` rather than multiplication by a scalar test function. It also shows that the
reflection `(s, t) ↦ (-s, t)` maps test sections to test sections.

## Main results

* `TauCeti.CylinderSobolev.comp_neg_fst_mem_testSection`: a test section reflected in `s` is a
  test section.
* `TauCeti.CylinderSobolev.integral_re_inner_fderiv_add_eq_zero`: integration by parts for two
  test sections, paired by `Re ⟪·, ·⟫`.
* `TauCeti.CylinderSobolev.integral_re_inner_add_eq_zero_of_mem_W1p`: its extension to the
  elements of `W^{1,p}`.

## Proof

The identity for two test sections is Tau Ceti's
`TauCeti.StripSobolev.integral_smul_fderiv_add_fderiv_smul_eq_zero` applied to the real function
`Re ⟪ξ, η⟫` and the constant `1`. Its extension to `W^{1,p}` follows the proof of Tau Ceti's
`TauCeti.StripSobolev.integral_smul_add_eq_zero_of_mem_jetClosure`, with the real inner product in
place of multiplication by a scalar: the left side is a continuous linear functional of `x` (pair
with `η` and `∂ₑ η` in the conjugate exponent of `p`), which vanishes on the jets of test
sections, hence on their closure.

The argument is standard and follows no particular published source.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti.CylinderSobolev

open StripSobolev (jet jet_apply stripMeasure integral_smul_fderiv_add_fderiv_smul_eq_zero
  jetClosure_subset_of_isClosed coeFn_jetLp)

/-- **The reflection of a test section.** If `ξ` is a test section of the cylinder, so is
`(s, t) ↦ ξ (-s, t)`. -/
theorem comp_neg_fst_mem_testSection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection V) :
    (fun z : ℝ × ℝ ↦ ξ (-z.1, z.2)) ∈ testSection V := by
  obtain ⟨hξ2, hξp, R, hR⟩ := mem_testSection_iff.1 hξ
  exact mem_testSection_iff.2 ⟨hξ2.comp (contDiff_fst.neg.prodMk contDiff_snd),
    fun s t ↦ hξp (-s) t, R, fun s t hs ↦ hR (-s) t (by rwa [abs_neg])⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Integration by parts for two test sections.** For test sections `ξ` and `η` of the cylinder
and a coordinate direction `e`, `∫ Re ⟪∂ₑ ξ, η⟫ + Re ⟪ξ, ∂ₑ η⟫ = 0` over the strip. -/
theorem integral_re_inner_fderiv_add_eq_zero {ξ η : ℝ × ℝ → F} (hξ : ξ ∈ testSection F)
    (hη : η ∈ testSection F) {e : ℝ × ℝ} (he : e = (1, 0) ∨ e = (0, 1)) :
    ∫ z, ((inner ℂ (fderiv ℝ ξ z e) (η z)).re + (inner ℂ (ξ z) (fderiv ℝ η z e)).re)
      ∂stripMeasure = 0 := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  obtain ⟨hξ2, hξp, R, hR⟩ := mem_testSection_iff.1 hξ
  obtain ⟨hη2, hηp, -, -⟩ := mem_testSection_iff.1 hη
  have hf : ContDiff ℝ 1 fun z ↦ ⟪ξ z, η z⟫_ℝ := (hξ2.inner ℝ hη2).of_le (by norm_num)
  have h := integral_smul_fderiv_add_fderiv_smul_eq_zero (φ := fun _ ↦ (1 : ℝ)) contDiff_const
    hf (R := R) (fun s t hs ↦ by simp [hR s t hs])
    (fun s ↦ by simpa using congrArg₂ (⟪·, ·⟫_ℝ) (hξp s 0) (hηp s 0)) he
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [fderiv_inner_apply ℝ ((hξ2.differentiable (by norm_num)) z)
    ((hη2.differentiable (by norm_num)) z)]
  simp [real_inner_eq_re_inner ℂ, add_comm]

/-- **The weak derivative identity, paired with a test section.** For `x = (ξ, ξ_s, ξ_t)` in
`W1p F p`, a test section `η` of the cylinder and a coordinate direction `e`, with `P` the
component of the jet recording the derivative in the direction `e`,
`∫ Re ⟪P(x), η⟫ + ∫ Re ⟪ξ, ∂ₑ η⟫ = 0` over the strip. -/
theorem integral_re_inner_add_eq_zero_of_mem_W1p {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : Lp (F × F × F) p stripMeasure} (hx : x ∈ W1p F p) {η : ℝ × ℝ → F}
    (hη : η ∈ testSection F) {e : ℝ × ℝ} (he : e = (1, 0) ∨ e = (0, 1))
    {P : F × F × F →L[ℝ] F} (hP : ∀ (ξ : ℝ × ℝ → F) z, P (jet ξ z) = fderiv ℝ ξ z e) :
    ∫ z, (inner ℂ (P (x z)) (η z)).re ∂stripMeasure +
      ∫ z, (inner ℂ (x z).1 (fderiv ℝ η z e)).re ∂stripMeasure = 0 := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  -- Pair against `η` and `∂ₑη` in the Hölder conjugate exponent `q` of `p`.
  set q := p.conjExponent
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hηq : MemLp η q stripMeasure := by
    simpa only [jet_apply] using (CylinderSobolev.memLp_jet hη q).fst
  have hηe : MemLp (fun z ↦ fderiv ℝ η z e) q stripMeasure :=
    (CylinderSobolev.memLp_jet hη q).fderiv_apply_of_jet e
  set B : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  set Λ : Lp (F × F × F) p stripMeasure →L[ℝ] ℝ :=
    (B.lpPairing stripMeasure q p (hηq.toLp η)).comp (P.compLpL p stripMeasure) +
      (B.lpPairing stripMeasure q p (hηe.toLp _)).comp
        ((ContinuousLinearMap.fst ℝ F (F × F)).compLpL p stripMeasure)
  have hre (v w : F) : (inner ℂ v w).re = ⟪w, v⟫_ℝ := by
    rw [real_inner_comm, real_inner_eq_re_inner ℂ, RCLike.re_to_complex]
  have hΛ : ∀ f : Lp (F × F × F) p stripMeasure, Λ f =
      ∫ z, (inner ℂ (P (f z)) (η z)).re ∂stripMeasure +
        ∫ z, (inner ℂ (f z).1 (fderiv ℝ η z e)).re ∂stripMeasure := by
    intro f
    simp only [Λ, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lpPairing_eq_integral, hre]
    congr 1 <;> refine integral_congr_ae ?_
    · filter_upwards [hηq.coeFn_toLp, P.coeFn_compLp f] with z h₁ h₂
      simp only [B, ContinuousLinearMap.compLpL_apply, h₁, h₂]
      exact innerSL_apply_apply ℝ _ _
    · filter_upwards [hηe.coeFn_toLp,
        (ContinuousLinearMap.fst ℝ F (F × F)).coeFn_compLp f] with z h₁ h₂
      simp only [B, ContinuousLinearMap.compLpL_apply, h₁, h₂,
        ContinuousLinearMap.coe_fst']
      exact innerSL_apply_apply ℝ _ _
  -- `Λ` vanishes on the jets of test sections, hence on their closure.
  have hrange : Set.range (StripSobolev.jetLp p (testSection F)) ⊆ {f | Λ f = 0} := by
    rintro _ ⟨ξ, rfl⟩
    rw [Set.mem_ofPred_eq, hΛ]
    have hj := coeFn_jetLp p ξ
    have hξj : MemLp (jet (ξ : ℝ × ℝ → F)) p stripMeasure := CylinderSobolev.memLp_jet ξ.property p
    have hξ1 : MemLp (ξ : ℝ × ℝ → F) p stripMeasure := by simpa only [jet_apply] using hξj.fst
    have hξe : MemLp (fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → F) z e) p stripMeasure :=
      hξj.fderiv_apply_of_jet e
    have e₁ : ∫ z, (inner ℂ (P (StripSobolev.jetLp p (testSection F) ξ z)) (η z)).re
        ∂stripMeasure =
        ∫ z, (inner ℂ (fderiv ℝ (ξ : ℝ × ℝ → F) z e) (η z)).re ∂stripMeasure :=
      integral_congr_ae (hj.mono fun z hz ↦ by simp only [hz, hP])
    have e₂ : ∫ z, (inner ℂ (StripSobolev.jetLp p (testSection F) ξ z).1
        (fderiv ℝ η z e)).re ∂stripMeasure =
        ∫ z, (inner ℂ ((ξ : ℝ × ℝ → F) z) (fderiv ℝ η z e)).re ∂stripMeasure :=
      integral_congr_ae (hj.mono fun z hz ↦ by simp only [hz, jet_apply])
    have i₁ : Integrable (fun z ↦ (inner ℂ (fderiv ℝ (ξ : ℝ × ℝ → F) z e) (η z)).re)
        stripMeasure := (hξe.integrable_inner_of_holderConjugate (𝕜 := ℂ) hηq).re
    have i₂ : Integrable (fun z ↦ (inner ℂ ((ξ : ℝ × ℝ → F) z) (fderiv ℝ η z e)).re)
        stripMeasure := (hξ1.integrable_inner_of_holderConjugate (𝕜 := ℂ) hηe).re
    rw [e₁, e₂, ← integral_add i₁ i₂]
    exact integral_re_inner_fderiv_add_eq_zero ξ.property hη he
  have hker : (W1p F p : Set (Lp (F × F × F) p stripMeasure)) ⊆ {f | Λ f = 0} :=
    jetClosure_subset_of_isClosed (isClosed_eq Λ.continuous continuous_const) hrange
  rw [← hΛ]
  exact hker hx

end TauCeti.CylinderSobolev

end
