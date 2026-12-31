/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.WeakDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.LevelSet.FDeriv

/-!
# The derivatives of an element of `W^{1,p}` of the strip vanish where its value does

An element `x = (ξ, ξ_s, ξ_t)` of `TauCeti.StripSobolev.W1p F₀ F₁ p`, the closure of the `Lᵖ` jets
of test sections of the strip `ℝ × [0, 1]`, is an `Lᵖ` jet whose last two components are the weak
partial derivatives of the first on the open strip `ℝ × (0, 1)`. This file proves Stampacchia's
theorem for these elements: almost everywhere on the set where `ξ` vanishes, so do `ξ_s` and
`ξ_t`. Consequently two elements whose values agree almost everywhere on some set have derivative
components that agree almost everywhere on that set. This holds for every `1 ≤ p ≤ ∞` and any
boundary conditions, and so in particular for the space `W^{1,p}` of the cylinder,
`TauCeti.CylinderSobolev.W1p V p`, which lies in that of the strip with free boundary values
(`TauCeti.CylinderSobolev.W1p_le_stripW1p`).

## Main results

* `TauCeti.StripSobolev.ae_snd_eq_of_fst_eq`: for `x, y ∈ W^{1,p}` of the strip, almost everywhere
  on the strip, equal values imply equal derivative components.
* `TauCeti.StripSobolev.ae_snd_eq_zero_of_fst_eq_zero`: for `x ∈ W^{1,p}` of the strip, almost
  everywhere on the strip, `ξ z = 0` implies `(ξ_s z, ξ_t z) = 0`.

## Proof

Tau Ceti's `TauCeti.StripSobolev.hasWeakFDerivOn_of_mem_W1p` says that
`z ↦ ds ⊗ ξ_s z + dt ⊗ ξ_t z` is a weak derivative of `ξ` on the open strip, for Lebesgue measure,
and Tau Ceti's `TauCeti.HasWeakFDerivOn.ae_eq_on_eq`, the general form of Stampacchia's theorem
(Lemma 7.7 of [GilbargTrudinger2001], §4.2.2 of [EvansGariepy2015]), says that two weak
derivatives agree almost everywhere where the functions do. Evaluating at `(1, 0)` and `(0, 1)`
gives the two derivative components. The strip measure is Lebesgue measure on the open strip
(`TauCeti.StripSobolev.stripMeasure_eq_restrict_univ_prod_Ioo`). The case of a zero value is the
comparison with `y = 0`.

## References

* [D. Gilbarg and N. S. Trudinger, *Elliptic partial differential equations of second
  order*][GilbargTrudinger2001], Lemma 7.7.
* [L. C. Evans and R. F. Gariepy, *Measure theory and fine properties of
  functions*][EvansGariepy2015], §4.2.2.
-/

public section

open MeasureTheory Set Filter

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {F₀ F₁ : Submodule ℝ V} {p : ENNReal} [Fact (1 ≤ p)]

/-- **Elements of `W^{1,p}` of the strip with equal values have equal derivatives.** Let
`x = (ξ, ξ_s, ξ_t)` and `y = (η, η_s, η_t)` lie in `W^{1,p}` of the strip, for any boundary
conditions and any `1 ≤ p ≤ ∞`. Then almost everywhere on the strip, where `ξ = η`, also
`(ξ_s, ξ_t) = (η_s, η_t)`. -/
theorem ae_snd_eq_of_fst_eq {x y : Lp (V × V × V) p stripMeasure} (hx : x ∈ W1p F₀ F₁ p)
    (hy : y ∈ W1p F₀ F₁ p) : ∀ᵐ z ∂stripMeasure, (x z).1 = (y z).1 → (x z).2 = (y z).2 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  filter_upwards [ae_mono stripMeasure_eq_restrict_univ_prod_Ioo.le
    ((hasWeakFDerivOn_of_mem_W1p ⟨x, hx⟩).ae_eq_on_eq (hasWeakFDerivOn_of_mem_W1p ⟨y, hy⟩))]
    with z hz h₀
  -- The derivative `ds ⊗ ξ_s + dt ⊗ ξ_t` gives back `ξ_s` and `ξ_t` on `(1, 0)` and `(0, 1)`.
  have h := hz h₀
  exact Prod.ext (by simpa using congrArg (· (1, 0)) h) (by simpa using congrArg (· (0, 1)) h)

/-- **Stampacchia's theorem on the strip.** Let `x = (ξ, ξ_s, ξ_t)` lie in `W^{1,p}` of the strip,
for any boundary conditions and any `1 ≤ p ≤ ∞`. Then almost everywhere on the strip, where
`ξ` vanishes, so do `ξ_s` and `ξ_t`. -/
theorem ae_snd_eq_zero_of_fst_eq_zero {x : Lp (V × V × V) p stripMeasure}
    (hx : x ∈ W1p F₀ F₁ p) : ∀ᵐ z ∂stripMeasure, (x z).1 = 0 → (x z).2 = 0 := by
  filter_upwards [ae_snd_eq_of_fst_eq hx (W1p F₀ F₁ p).zero_mem, Lp.coeFn_zero (V × V × V) p
    stripMeasure] with z hz h0 h₀
  rw [h0] at hz
  exact hz h₀

end TauCeti.StripSobolev

end
