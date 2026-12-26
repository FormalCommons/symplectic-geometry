/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.WeakDeriv

/-!
# Elements of `W^{1,p}` of the strip with a `C¹` value

An element `x = (ξ, ξ_s, ξ_t)` of `TauCeti.StripSobolev.W1p F₀ F₁ p`, the closure of the `Lᵖ` jets
of test sections of the strip `ℝ × [0, 1]`, is an `Lᵖ` jet whose last two components are the weak
partial derivatives of the first on the open strip `ℝ × (0, 1)`. This file shows that when the
value `ξ` agrees almost everywhere on the strip with a map `ζ₀ : ℝ × ℝ → V` that is `C¹` on the
open strip, the whole jet of `x` agrees almost everywhere with the classical jet
`TauCeti.StripSobolev.jet ζ₀`, for every `1 ≤ p ≤ ∞`, for any boundary conditions, and without
any Sobolev embedding.

## Main results

* `TauCeti.StripSobolev.ae_eq_jet_of_fst_ae_eq`: if `x ∈ W^{1,p}` of the strip and `ξ = ζ₀`
  almost everywhere on the strip, with `ζ₀` of class `C¹` on the open strip, then `x =ᵐ jet ζ₀`
  on the strip.

## Proof

Tau Ceti's `TauCeti.StripSobolev.hasWeakFDerivOn_of_mem_W1p` says that
`z ↦ ds ⊗ ξ_s z + dt ⊗ ξ_t z` is a weak derivative of `ξ` on the open strip, for Lebesgue
measure, and it stays one of `ζ₀` since `ξ = ζ₀` almost everywhere there
(`TauCeti.HasWeakFDerivOn.congr_ae`). Since `ζ₀` is `C¹` on the open strip, that weak derivative
agrees almost everywhere there with `fderiv ℝ ζ₀` (`TauCeti.HasWeakFDerivOn.ae_eq_fderiv`);
evaluating at `(1, 0)` and `(0, 1)` gives the two derivative components. The boundary lines
`t = 0` and `t = 1` are null for the strip measure (`TauCeti.StripSobolev.ae_mem_openStrip`).
Neither periodicity of `ζ₀` nor any decay in `s` is used: the identification is local.

The argument is standard and follows no particular published source; weak derivatives and
Sobolev spaces on surfaces are treated in Appendix B.1 of [McDuffSalamon2012].

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012]
-/

public section

open MeasureTheory Set Filter

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {F₀ F₁ : Submodule ℝ V} {p : ENNReal} [Fact (1 ≤ p)]

/-- **An element of `W^{1,p}` of the strip with a `C¹` value has the classical jet.** Let
`x = (ξ, ξ_s, ξ_t)` lie in `W^{1,p}` of the strip, for any boundary conditions and any
`1 ≤ p ≤ ∞`, and let `ζ₀` be a map that is `C¹` on the open strip `ℝ × (0, 1)` with `ξ = ζ₀`
almost everywhere on the strip. Then `x` agrees almost everywhere on the strip with the jet
`(ζ₀, ∂ₛζ₀, ∂ₜζ₀)`. -/
theorem ae_eq_jet_of_fst_ae_eq {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ W1p F₀ F₁ p)
    {ζ₀ : ℝ × ℝ → V} (hζ₀ : ContDiffOn ℝ 1 ζ₀ (univ ×ˢ Ioo 0 1))
    (hxζ₀ : ∀ᵐ z ∂stripMeasure, (x z).1 = ζ₀ z) :
    (x : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure] jet ζ₀ := by
  have hΩ : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) := isOpen_univ.prod isOpen_Ioo
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  -- The weak derivative of the value of `x` is `fderiv ℝ ζ₀` almost everywhere on the open strip.
  have h := (ae_restrict_iff' hΩ.measurableSet).1
    (((hasWeakFDerivOn_of_mem_W1p ⟨x, hx⟩).congr_ae
      (ae_restrict_openStrip_of_ae_stripMeasure hxζ₀)).ae_eq_fderiv
      ((hζ₀.continuousOn_fderiv_of_isOpen hΩ le_rfl).locallyIntegrableOn hΩ.measurableSet)
      fun z hz ↦ (hζ₀.differentiableOn one_ne_zero z hz).differentiableAt (hΩ.mem_nhds hz))
  filter_upwards [hxζ₀, ae_restrict_of_ae h, ae_mem_openStrip] with z h₀ h₁ hz
  have h₁ := h₁ hz
  rw [jet_apply]
  exact Prod.ext h₀ (Prod.ext (by simpa using congrArg (· (1, 0)) h₁)
    (by simpa using congrArg (· (0, 1)) h₁))

end TauCeti.StripSobolev

end
