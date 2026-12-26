/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod
import SymplecticGeometry.Analysis.Sobolev.Strip.BilinearWeakDeriv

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

Both identities are the case `B = innerSL ℝ` of the strip results for a continuous bilinear
pairing, `TauCeti.StripSobolev.integral_bilin_fderiv_add_eq_zero` and
`TauCeti.StripSobolev.integral_bilin_add_eq_zero_of_mem_jetClosure`, with `F` seen as a real inner
product space, whose inner product is `Re ⟪·, ·⟫`. The boundary terms in `t` cancel because test
sections have period one in `t`.

The argument is standard and follows no particular published source.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.CylinderSobolev

open StripSobolev (jet jet_apply stripMeasure integral_bilin_fderiv_add_eq_zero
  integral_bilin_add_eq_zero_of_mem_jetClosure)

/-- **The reflection of a test section.** If `ξ` is a test section of the cylinder, so is
`(s, t) ↦ ξ (-s, t)`. -/
theorem comp_neg_fst_mem_testSection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection V) :
    (fun z : ℝ × ℝ ↦ ξ (-z.1, z.2)) ∈ testSection V := by
  obtain ⟨hξ2, hξp, R, hR⟩ := mem_testSection_iff.1 hξ
  exact mem_testSection_iff.2 ⟨hξ2.comp_neg_fst,
    fun s t ↦ hξp (-s) t, R, fun s t hs ↦ hR (-s) t (by rwa [abs_neg])⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Integration by parts for two test sections.** For test sections `ξ` and `η` of the cylinder
and a coordinate direction `e`, `∫ Re ⟪∂ₑ ξ, η⟫ + Re ⟪ξ, ∂ₑ η⟫ = 0` over the strip. -/
theorem integral_re_inner_fderiv_add_eq_zero {ξ η : ℝ × ℝ → F} (hξ : ξ ∈ testSection F)
    (hη : η ∈ testSection F) {e : ℝ × ℝ} (he : e = (1, 0) ∨ e = (0, 1)) :
    ∫ z, ((inner ℂ (fderiv ℝ ξ z e) (η z)).re + (inner ℂ (ξ z) (fderiv ℝ η z e)).re)
      ∂stripMeasure = 0 := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hB (v w : F) : innerSL ℝ v w = (inner ℂ v w).re := by
    rw [innerSL_apply_apply, real_inner_eq_re_inner ℂ, RCLike.re_to_complex]
  obtain ⟨hξ2, hξp, R, hR⟩ := mem_testSection_iff.1 hξ
  obtain ⟨hη2, hηp, -, -⟩ := mem_testSection_iff.1 hη
  simpa only [hB] using integral_bilin_fderiv_add_eq_zero
    (innerSL ℝ) (hξ2.of_le one_le_two) (hη2.of_le one_le_two) hR
    (fun s ↦ by rw [← hξp s 0, ← hηp s 0, zero_add]) he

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
  have hB (v w : F) : innerSL ℝ v w = (inner ℂ v w).re := by
    rw [innerSL_apply_apply, real_inner_eq_re_inner ℂ, RCLike.re_to_complex]
  simpa only [hB] using integral_bilin_add_eq_zero_of_mem_jetClosure
    (innerSL ℝ) (S := testSection F) (by simpa only [jet_apply] using (memLp_jet hη _).fst)
    ((memLp_jet hη _).fderiv_apply_of_jet e) hP
    (fun ξ hξ ↦ by simpa only [hB] using
      integral_re_inner_fderiv_add_eq_zero hξ hη he) hx

end TauCeti.CylinderSobolev

end
