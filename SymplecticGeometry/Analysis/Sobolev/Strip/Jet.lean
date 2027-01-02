/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Norm bounds for jets on the strip

Bounds on the norm of the jet `TauCeti.StripSobolev.jet` of a map `ℝ × ℝ → V`, the jet of a map
reflected in `s`, the invariance of the strip measure under the reflection `(s, t) ↦ (-s, t)`, and
the membership in `Lᵖ` of the reflected value of an `Lᵖ` jet.

## Main results

* `TauCeti.StripSobolev.jet_smul_fst_eq_cutoffCoeff`: if `β` is differentiable at `z.1` and `ξ`
  is differentiable at `z`, then the jet of `w ↦ β w.1 • ξ w` at `z` is the operator
  `TauCeti.StripSobolev.cutoffCoeff V β z` applied to `jet ξ z`.
* `TauCeti.StripSobolev.norm_jet_smul_fst_le`: if `β` has derivative `β'` at `z.1` and `ξ` is
  differentiable at `z`, then the jet of `w ↦ β w.1 • ξ w` at `z` has norm at most
  `(|β z.1| + |β'|) ‖jet ξ z‖`.
* `TauCeti.StripSobolev.jet_comp_neg_fst`: the jet of `ξ ∘ ρ`, for the reflection
  `ρ (s, t) = (-s, t)`, is the jet of `ξ` at the reflected point with the sign of `∂ₛ` reversed.
* `TauCeti.StripSobolev.measurePreserving_neg_fst_strip`: the reflection `(s, t) ↦ (-s, t)`
  preserves `TauCeti.StripSobolev.stripMeasure`.
* `TauCeti.StripSobolev.ae_comp_neg_fst_iff`: a property holds almost everywhere on the strip at
  the reflected points `(-s, t)` if and only if it holds almost everywhere on the strip.
* `TauCeti.StripSobolev.memLp_fst_apply_neg_fst`: the value component of an `Lᵖ` jet on the
  strip, reflected in `s`, is in `Lᵖ`.
* `TauCeti.StripSobolev.norm_iteratedFDeriv_jet_le`: the `i`-th derivative of the jet of `ξ` is
  bounded by the `i`-th and `(i + 1)`-th derivatives of `ξ`.

## Proof

The identity restates Tau Ceti's `TauCeti.StripSobolev.jet_smul_fst` through the operator
`TauCeti.StripSobolev.cutoffCoeff`, and the bound then comes from Tau Ceti's operator-norm bound
`TauCeti.StripSobolev.norm_cutoffCoeff_le`. Tau Ceti's private lemma `norm_apply_jet_smul_fst_le`
of `TauCeti/Analysis/Sobolev/Cylinder/Regularity.lean` proves a related bound, for an operator
applied to the jet and under the hypothesis `0 ≤ β ≤ 1`, by splitting `jet_smul_fst` with the
triangle inequality. The proof of `TauCeti.StripSobolev.measurePreserving_neg_fst_strip` follows
that of Tau Ceti's `TauCeti.StripSobolev.measurePreserving_add_strip`, with the reflection in
place of the translation. `TauCeti.StripSobolev.jet_comp_neg_fst` reads the jet off Tau Ceti's
`fderiv_comp_neg_fst_apply_mk_zero` and `fderiv_comp_neg_fst_apply_zero_mk`.

The argument is standard and follows no particular published source.
-/

public section

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The jet of a section multiplied by a function of `s`, as an operator.** If `β` is
differentiable at `z.1` and `ξ` is differentiable at `z`, then the jet of `w ↦ β w.1 • ξ w` at `z`
is `cutoffCoeff V β z` applied to `jet ξ z`. -/
theorem jet_smul_fst_eq_cutoffCoeff {β : ℝ → ℝ} {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hβ : DifferentiableAt ℝ β z.1) (hξ : DifferentiableAt ℝ ξ z) :
    jet (fun w ↦ β w.1 • ξ w) z = cutoffCoeff V β z (jet ξ z) := by
  rw [jet_smul_fst hβ.hasDerivAt hξ, cutoffCoeff_def]
  simp [jet_apply]

/-- **The jet of a section multiplied by a function of `s`.** If `β` has derivative `β'` at
`z.1` and `ξ` is differentiable at `z`, then the jet of `w ↦ β w.1 • ξ w` at `z` has norm at most
`(|β z.1| + |β'|) ‖jet ξ z‖`. -/
theorem norm_jet_smul_fst_le {β : ℝ → ℝ} {β' : ℝ} {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hβ : HasDerivAt β β' z.1) (hξ : DifferentiableAt ℝ ξ z) :
    ‖jet (fun w ↦ β w.1 • ξ w) z‖ ≤ (|β z.1| + |β'|) * ‖jet ξ z‖ := by
  rw [jet_smul_fst_eq_cutoffCoeff hβ.differentiableAt hξ, ← hβ.deriv]
  exact (cutoffCoeff V β z).le_of_opNorm_le (norm_cutoffCoeff_le β z) _

/-- **The jet of a map reflected in `s`.** The jet of `ξ ∘ ρ`, for `ρ (s, t) = (-s, t)`, at `z`
is the jet of `ξ` at `ρ z` with the sign of its `∂ₛ` component reversed. -/
theorem jet_comp_neg_fst (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    jet (fun w ↦ ξ (-w.1, w.2)) z =
      (ξ (-z.1, z.2), -fderiv ℝ ξ (-z.1, z.2) (1, 0), fderiv ℝ ξ (-z.1, z.2) (0, 1)) := by
  simp [jet_apply]

open MeasureTheory Set in
/-- The reflection `(s, t) ↦ (-s, t)` preserves the measure of the strip `ℝ × [0, 1]`. -/
theorem measurePreserving_neg_fst_strip :
    MeasurePreserving (fun z : ℝ × ℝ ↦ (-z.1, z.2)) stripMeasure stripMeasure := by
  have h : MeasurePreserving (fun z : ℝ × ℝ ↦ (-z.1, z.2)) volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
  replace h := h.restrict_preimage
    (MeasurableSet.univ.prod (measurableSet_Icc (a := (0 : ℝ)) (b := 1)))
  have hpre : (fun z : ℝ × ℝ ↦ (-z.1, z.2)) ⁻¹' (univ ×ˢ Icc (0 : ℝ) 1) =
      univ ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp
  rwa [hpre] at h

open MeasureTheory in
/-- A property holds almost everywhere on the strip at the reflected points `(-s, t)` if and only
if it holds almost everywhere on the strip. -/
theorem ae_comp_neg_fst_iff {p : ℝ × ℝ → Prop} :
    (∀ᵐ z ∂stripMeasure, p (-z.1, z.2)) ↔ ∀ᵐ z ∂stripMeasure, p z := by
  refine ⟨fun h ↦ ?_, measurePreserving_neg_fst_strip.quasiMeasurePreserving.ae⟩
  simpa using measurePreserving_neg_fst_strip.quasiMeasurePreserving.ae h

open MeasureTheory in
/-- The value component of an `Lᵖ` jet on the strip, reflected in `s`, is in `Lᵖ`. -/
theorem memLp_fst_apply_neg_fst {W : Type*} [NormedAddCommGroup W] {p : ENNReal}
    (x : Lp (W × W × W) p stripMeasure) :
    MemLp (fun z : ℝ × ℝ ↦ (x (-z.1, z.2)).1) p stripMeasure :=
  ((Lp.memLp x).comp_measurePreserving measurePreserving_neg_fst_strip).fst

/-- The `i`-th derivative of the jet `(ξ, ∂ₛ ξ, ∂ₜ ξ)` of a map of class `Cⁱ⁺¹` is bounded by the
larger of the norms of the `i`-th and the `(i + 1)`-th derivatives of the map. -/
theorem norm_iteratedFDeriv_jet_le {ξ : ℝ × ℝ → V} {i : ℕ} (hξ : ContDiff ℝ (i + 1) ξ)
    (z : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (jet ξ) z‖ ≤
      max ‖iteratedFDeriv ℝ i ξ z‖ ‖iteratedFDeriv ℝ (i + 1) ξ z‖ := by
  have hd : ContDiff ℝ i (fderiv ℝ ξ) := hξ.fderiv_right le_rfl
  have hv (e : ℝ × ℝ) : ContDiffAt ℝ i (fun w ↦ fderiv ℝ ξ w e) z :=
    (hd.clm_apply contDiff_const).contDiffAt
  have hb (e : ℝ × ℝ) (he : ‖e‖ = 1) :
      ‖iteratedFDeriv ℝ i (fun w ↦ fderiv ℝ ξ w e) z‖ ≤ ‖iteratedFDeriv ℝ (i + 1) ξ z‖ := by
    simpa [he, norm_iteratedFDeriv_fderiv] using
      norm_iteratedFDeriv_clm_apply_const (c := e) hd.contDiffAt le_rfl
  rw [show jet ξ = fun w ↦ (ξ w, fderiv ℝ ξ w (1, 0), fderiv ℝ ξ w (0, 1)) from
      funext (jet_apply ξ),
    iteratedFDeriv_prodMk (hξ.of_le (by simp)).contDiffAt ((hv _).prodMk (hv _)) le_rfl,
    iteratedFDeriv_prodMk (hv _) (hv _) le_rfl, ContinuousMultilinearMap.opNorm_prod,
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max le_rfl (max_le (hb _ (by simp)) (hb _ (by simp)))

end TauCeti.StripSobolev

end
