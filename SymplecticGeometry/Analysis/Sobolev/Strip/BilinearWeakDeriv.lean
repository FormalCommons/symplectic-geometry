/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The weak derivative identity on the strip for a continuous bilinear pairing

Let `B : V →L[ℝ] W →L[ℝ] G` be a continuous bilinear map. This file proves integration by parts
on the strip `ℝ × [0, 1]` with the product of a section `ξ` and a test map `η` taken through `B`:

`∫ B (∂ₑξ) η + ∫ B ξ (∂ₑη) = 0`,

first for `C¹` maps whose pairing takes the same values on the two boundary lines, and then for
the elements `x = (ξ, ξ_s, ξ_t)` of the closure `jetClosure p S` of the `Lᵖ` jets of a space `S`
of sections, with the derivative component of the jet in place of `∂ₑξ`. Multiplication of a
section by a scalar function (`B = (lsmul ℝ ℝ).flip`, Tau Ceti's case) and the real inner product
of a complex inner product space (`B = innerSL ℝ`, used for the cylinder) are special cases.

## Main results

* `TauCeti.StripSobolev.integral_bilin_fderiv_add_eq_zero`: integration by parts for two `C¹` maps
  paired by `B`, the first vanishing for `|s|` large.
* `TauCeti.StripSobolev.integral_bilin_add_eq_zero_of_mem_jetClosure`: if the identity holds for
  every element of `S`, it holds on `jetClosure p S`.

## Proof

The first result is Tau Ceti's `TauCeti.StripSobolev.integral_smul_fderiv_add_fderiv_smul_eq_zero`
applied to the constant `1` and the section `z ↦ B (ξ z) (η z)`, differentiated by the Leibniz
rule. The second follows the proof of Tau Ceti's
`TauCeti.StripSobolev.integral_smul_add_eq_zero_of_mem_jetClosure`, which is its case
`B = (lsmul ℝ ℝ).flip`: pairing with `η` and `∂ₑη` in the Hölder conjugate exponent of `p` is a
continuous linear functional on `Lᵖ`, which vanishes on the jets of `S` and hence on their
closure.

The argument is standard and follows no particular published source.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {V W G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Integration by parts on the strip, through a bilinear pairing.** Let `B` be a continuous
bilinear map, `ξ` a `C¹` map vanishing for `|s|` large and `η` a `C¹` map, such that
`B (ξ z) (η z)` takes the same values on the two boundary lines `t = 0` and `t = 1`. Then
`∫ B (∂ₑξ) η + B ξ (∂ₑη) = 0` over the strip in each of the two coordinate directions `e`. -/
theorem integral_bilin_fderiv_add_eq_zero (B : V →L[ℝ] W →L[ℝ] G) {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ 1 ξ) {η : ℝ × ℝ → W} (hη : ContDiff ℝ 1 η) {R : ℝ}
    (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0)
    (hbd : ∀ s, B (ξ (s, 1)) (η (s, 1)) = B (ξ (s, 0)) (η (s, 0))) {e : ℝ × ℝ}
    (he : e = (1, 0) ∨ e = (0, 1)) :
    ∫ z, (B (fderiv ℝ ξ z e) (η z) + B (ξ z) (fderiv ℝ η z e)) ∂stripMeasure = 0 := by
  have hf : ContDiff ℝ 1 fun z ↦ B (ξ z) (η z) :=
    B.isBoundedBilinearMap.contDiff.comp (hξ.prodMk hη)
  have h := integral_smul_fderiv_add_fderiv_smul_eq_zero (φ := fun _ ↦ (1 : ℝ)) contDiff_const hf
    (R := R) (fun s t hs ↦ by simp [hR s t hs]) (fun s ↦ by simpa using hbd s) he
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [ContinuousLinearMap.fderiv_of_bilinear B ((hξ.differentiable one_ne_zero) z)
    ((hη.differentiable one_ne_zero) z)]
  simp [add_comm]

variable [CompleteSpace G]

/-- **Weak derivative identities through a bilinear pairing pass to the closure of the jets.** Let
`B` be a continuous bilinear map, `S` a space of sections with jets in `Lᵖ` of the strip, `η` a map
such that `η` and its partial derivative `∂ₑη` in a coordinate direction `e` lie in `L^q` for the
Hölder conjugate exponent `q` of `p`, and `P` the component of the jet recording the derivative in
the direction `e`. If `∫ B (∂ₑξ) η + B ξ (∂ₑη) = 0` over the strip for every `ξ ∈ S`, then
`∫ B (P (x)) η + ∫ B x₁ (∂ₑη) = 0` for every `x` in the closure `jetClosure p S` of their `Lᵖ`
jets. -/
theorem integral_bilin_add_eq_zero_of_mem_jetClosure (B : V →L[ℝ] W →L[ℝ] G) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] {η : ℝ × ℝ → W} {e : ℝ × ℝ}
    (hη : MemLp η p.conjExponent stripMeasure)
    (hηe : MemLp (fun z ↦ fderiv ℝ η z e) p.conjExponent stripMeasure) {P : V × V × V →L[ℝ] V}
    (hP : ∀ (ξ : ℝ × ℝ → V) z, P (jet ξ z) = fderiv ℝ ξ z e)
    (h : ∀ ξ ∈ S, ∫ z, (B (fderiv ℝ ξ z e) (η z) + B (ξ z) (fderiv ℝ η z e)) ∂stripMeasure = 0)
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p S) :
    ∫ z, B (P (x z)) (η z) ∂stripMeasure + ∫ z, B (x z).1 (fderiv ℝ η z e) ∂stripMeasure = 0 := by
  -- Pair against `η` and `∂ₑη` in the Hölder conjugate exponent `q` of `p`.
  set q := p.conjExponent
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  set Λ : Lp (V × V × V) p stripMeasure →L[ℝ] G :=
    (B.flip.lpPairing stripMeasure q p (hη.toLp η)).comp (P.compLpL p stripMeasure) +
      (B.flip.lpPairing stripMeasure q p (hηe.toLp _)).comp
        ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure)
  have hΛ : ∀ f : Lp (V × V × V) p stripMeasure, Λ f =
      ∫ z, B (P (f z)) (η z) ∂stripMeasure + ∫ z, B (f z).1 (fderiv ℝ η z e) ∂stripMeasure := by
    intro f
    simp only [Λ, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lpPairing_eq_integral]
    congr 1 <;> refine integral_congr_ae ?_
    · filter_upwards [hη.coeFn_toLp, P.coeFn_compLpL f] with z h₁ h₂
      simp [h₁, h₂]
    · filter_upwards [hηe.coeFn_toLp,
        (ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL f] with z h₁ h₂
      simp [h₁, h₂]
  -- `Λ` vanishes on the jets of the elements of `S`, hence on their closure.
  have hrange : Set.range (jetLp p S) ⊆ {f | Λ f = 0} := by
    rintro _ ⟨ξ, rfl⟩
    rw [Set.mem_ofPred_eq, hΛ]
    have hj := coeFn_jetLp p ξ
    have hξj : MemLp (jet (ξ : ℝ × ℝ → V)) p stripMeasure := HasLpJets.memLp_jet _ ξ.property
    have hξ1 : MemLp (ξ : ℝ × ℝ → V) p stripMeasure := by simpa only [jet_apply] using hξj.fst
    have hξe : MemLp (fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → V) z e) p stripMeasure :=
      hξj.fderiv_apply_of_jet e
    have e₁ : ∫ z, B (P (jetLp p S ξ z)) (η z) ∂stripMeasure =
        ∫ z, B (fderiv ℝ (ξ : ℝ × ℝ → V) z e) (η z) ∂stripMeasure :=
      integral_congr_ae (hj.mono fun z hz ↦ by simp only [hz, hP])
    have e₂ : ∫ z, B (jetLp p S ξ z).1 (fderiv ℝ η z e) ∂stripMeasure =
        ∫ z, B ((ξ : ℝ × ℝ → V) z) (fderiv ℝ η z e) ∂stripMeasure :=
      integral_congr_ae (hj.mono fun z hz ↦ by simp only [hz, jet_apply])
    have hint₁ : Integrable (fun z ↦ B (fderiv ℝ (ξ : ℝ × ℝ → V) z e) (η z)) stripMeasure :=
      memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hξe hη)
    have hint₂ : Integrable (fun z ↦ B ((ξ : ℝ × ℝ → V) z) (fderiv ℝ η z e)) stripMeasure :=
      memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hξ1 hηe)
    rw [e₁, e₂, ← integral_add hint₁ hint₂]
    exact h ξ ξ.property
  have hker : (jetClosure p S : Set (Lp (V × V × V) p stripMeasure)) ⊆ {f | Λ f = 0} :=
    jetClosure_subset_of_isClosed (isClosed_eq Λ.continuous continuous_const) hrange
  rw [← hΛ]
  exact hker hx

end TauCeti.StripSobolev

end
