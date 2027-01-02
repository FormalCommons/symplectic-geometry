/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic

/-!
# Weak derivatives of maps periodic on an open set

Let `u` have the weak derivative `Du` on an open set `V` of a finite-dimensional real space with
an additive Haar measure, and let `O ⊆ V` be open with `O + a ⊆ V`. If `u (x + a) = u x` for
almost every `x ∈ O`, then `Du (x + a) = Du x` for almost every `x ∈ O`.

## Main results

* `TauCeti.HasWeakFDerivOn.deriv_comp_add_right_ae_eq`: that periodicity of the weak derivative.

The proof translates the weak derivative by Tau Ceti's `TauCeti.HasWeakFDerivOn.comp_add_right`
and compares the two weak derivatives on `O`. It is the analogue, for weak Fréchet derivatives on
a subset, of Tau Ceti's `TauCeti.HasWeakLineDerivOn.deriv_comp_add_right_ae_eq`, which treats
weak line derivatives of a map periodic on the whole space.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

/-- **The weak derivative of a map periodic on an open set.** Let `u` have the weak derivative
`Du` on `V`, and let `O ⊆ V` be open with `O + a ⊆ V`. If `u (x + a) = u x` for almost every
`x ∈ O`, then `Du (x + a) = Du x` for almost every `x ∈ O`. This is the analogue, for weak
Fréchet derivatives on a subset, of Tau Ceti's
`TauCeti.HasWeakLineDerivOn.deriv_comp_add_right_ae_eq`. -/
theorem HasWeakFDerivOn.deriv_comp_add_right_ae_eq {E G : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure E}
    [μ.IsAddHaarMeasure] {V O : Opens E} {u : E → G} {Du : E → E →L[ℝ] G} {a : E}
    (hu : HasWeakFDerivOn μ V u Du) (hOV : O ≤ V) (hOa : MapsTo (· + a) O V)
    (hper : ∀ᵐ x ∂μ.restrict O, u (x + a) = u x) :
    ∀ᵐ x ∂μ.restrict O, Du (x + a) = Du x :=
  ((hu.comp_add_right hOa).congr_ae hper).ae_eq (hu.mono hOV)

end TauCeti

end
