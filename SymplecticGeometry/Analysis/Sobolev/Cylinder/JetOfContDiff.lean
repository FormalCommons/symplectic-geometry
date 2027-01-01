/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.JetOperator
public import SymplecticGeometry.Analysis.Sobolev.Strip.JetOfContDiff
import TauCeti.Analysis.Sobolev.Cylinder.Regularity

/-!
# Elements of `W^{1,p}` of the cylinder with a `C¹` value

An element `x = (ξ, ξ_s, ξ_t)` of `TauCeti.CylinderSobolev.W1p V p`, the space `W^{1,p}` of the
cylinder `ℝ × S¹` represented on the strip `ℝ × [0, 1]`, whose value `ξ` agrees almost everywhere
with a map `ζ₀ : ℝ × ℝ → V` that is `C¹` on the open strip, agrees almost everywhere with the
classical jet `TauCeti.StripSobolev.jet ζ₀`, for every `1 ≤ p ≤ ∞` and without any Sobolev
embedding. It also shows that if the jet of a `C¹` map, periodic in `t`, represents an almost
everywhere solution of a first-order equation on the strip, then the map is a classical solution.

## Main results

* `TauCeti.CylinderSobolev.ae_eq_jet_of_fst_ae_eq`: if `x ∈ W^{1,p}` of the cylinder and
  `ξ = ζ₀` almost everywhere on the strip, then `x =ᵐ jet ζ₀` on the strip.
* `TauCeti.CylinderSobolev.valueL_injective'`: for every `1 ≤ p ≤ ∞`, an element of `W^{1,p}` of
  the cylinder is determined by its value, as Tau Ceti proves for `p = 2`.
* `TauCeti.CylinderSobolev.ae_eq_jet_continuousValue_of_contDiffOn`: for `2 < p < ∞`, if the
  continuous representative of `x ∈ W^{1,p}` of the cylinder is `C¹` on the open strip, then `x`
  is almost everywhere the jet of that representative.
* `TauCeti.CylinderSobolev.apply_jet_eq_of_ae_eq_jet_of_jetOperator_ae_eq`: for a continuous,
  essentially bounded, `t`-periodic coefficient field `a` on a real normed space and a continuous
  `t`-periodic map `g`, a `C¹` periodic map `ζ` whose jet represents an element `x` with
  `jetOperator p stripMeasure a x = g` almost everywhere on the strip satisfies
  `a z (jet ζ z) = g z` at every point `z`.

## Proof

`W^{1,p}` of the cylinder lies in `W^{1,p}` of the strip with free boundary conditions
(`TauCeti.CylinderSobolev.W1p_le_stripW1p`), so the result is a special case of
`TauCeti.StripSobolev.ae_eq_jet_of_fst_ae_eq`. Periodicity of `ζ₀` is not needed. For
`2 < p < ∞`, the continuous representative agrees almost everywhere with the value of `x`
(`TauCeti.CylinderSobolev.fst_ae_eq_continuousValue`), so it can play the part of `ζ₀`. The
value map of `W^{1,p}` is injective because the inclusion into the strip
(`TauCeti.CylinderSobolev.toStripW1p`) is injective and Tau Ceti proves the strip case for every
`p` (`TauCeti.StripSobolev.valueL_injective`). This follows Tau Ceti's proof of
`TauCeti.CylinderSobolev.valueL_injective`, the case `p = 2`, through
`TauCeti.CylinderSobolev.valueL_eq_strip`, which `valueL_eq_strip_toStripW1p` extends to every `p`.

For the pointwise equation, the continuous, periodic map `z ↦ a z (jet ζ z) - g z` vanishes almost
everywhere on the strip, hence everywhere (`TauCeti.CylinderSobolev.eq_zero_of_ae_eq_zero`). This
follows the proof of
`TauCeti.SymplecticForm.floerOperator_add_continuousValue_eq_zero_of_ae_floer`.

Weak derivatives and Sobolev spaces on surfaces are treated in Appendix B.1 of
[McDuffSalamon2012].

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012]
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal

namespace TauCeti.CylinderSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {p : ENNReal} [Fact (1 ≤ p)]

/-- **An element of `W^{1,p}` of the cylinder with a `C¹` value has the classical jet.** Let
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}(ℝ × S¹, V)`, `1 ≤ p ≤ ∞`, and let `ζ₀` be a map that is `C¹` on the
open strip `ℝ × (0, 1)` with `ξ = ζ₀` almost everywhere on the strip `ℝ × [0, 1]`. Then `x`
agrees almost everywhere on the strip with the jet `(ζ₀, ∂ₛζ₀, ∂ₜζ₀)`. No periodicity of `ζ₀` is
needed. -/
theorem ae_eq_jet_of_fst_ae_eq {x : Lp (V × V × V) p StripSobolev.stripMeasure}
    (hx : x ∈ W1p V p) {ζ₀ : ℝ × ℝ → V} (hζ₀ : ContDiffOn ℝ 1 ζ₀ (univ ×ˢ Ioo 0 1))
    (hxζ₀ : ∀ᵐ z ∂StripSobolev.stripMeasure, (x z).1 = ζ₀ z) :
    (x : ℝ × ℝ → V × V × V) =ᵐ[StripSobolev.stripMeasure] StripSobolev.jet ζ₀ :=
  StripSobolev.ae_eq_jet_of_fst_ae_eq (W1p_le_stripW1p V p hx) hζ₀ hxζ₀

/-- **An element of `W^{1,p}` of the cylinder with a `C¹` continuous representative is the jet
of that representative.** For `2 < p < ∞`, if the continuous representative `ξ` of
`x ∈ W^{1,p}(ℝ × S¹, V)` is `C¹` on the open strip `ℝ × (0, 1)`, then `x` agrees almost
everywhere on the strip with the jet `(ξ, ∂ₛξ, ∂ₜξ)`. This is the converse of
`TauCeti.CylinderSobolev.coe_continuousValue_eq_of_ae_eq_jet`. -/
theorem ae_eq_jet_continuousValue_of_contDiffOn (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p V p)
    (hx : ContDiffOn ℝ 1 (continuousValue p x) (univ ×ˢ Ioo 0 1)) :
    (x : ℝ × ℝ → V × V × V) =ᵐ[StripSobolev.stripMeasure]
      StripSobolev.jet (continuousValue p x) :=
  ae_eq_jet_of_fst_ae_eq x.property hx (fst_ae_eq_continuousValue hp hpt x)

omit [CompleteSpace V] in
/-- The value of an element of `W^{1,p}` of the cylinder is its value as an element of
`W^{1,p}` of the strip with free boundary conditions, for every `1 ≤ p ≤ ∞`. Tau Ceti's
`TauCeti.CylinderSobolev.valueL_eq_strip` is the case `p = 2`. -/
theorem valueL_eq_strip_toStripW1p (x : W1p V p) :
    valueL p x = StripSobolev.valueL ⊤ ⊤ p (toStripW1p V p x) := by
  refine Lp.ext ((coeFn_valueL x).trans ?_)
  filter_upwards [StripSobolev.coeFn_valueL (toStripW1p V p x)] with z hz
  rw [hz, coe_toStripW1p]

/-- **An element of `W^{1,p}` of the cylinder is determined by its value**, for every
`1 ≤ p ≤ ∞`: the value map `(ξ, ξ_s, ξ_t) ↦ ξ` is injective on `W1p V p`. Tau Ceti's
`TauCeti.CylinderSobolev.valueL_injective` is the case `p = 2`. -/
theorem valueL_injective' : Function.Injective (valueL (V := V) p) := fun x y h ↦
  (toStripW1p V p).injective <| StripSobolev.valueL_injective (F₀ := ⊤) (F₁ := ⊤) <| by
    rw [← valueL_eq_strip_toStripW1p, ← valueL_eq_strip_toStripW1p, h]

section NormedSpace
open TauCeti.StripSobolev (jet continuous_jet stripMeasure)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ℝ × ℝ → F × F × F →L[ℝ] F} {g : ℝ × ℝ → F}

/-- **A `C¹` periodic representative of a solution of `D x = g` is a classical solution.** Let
`a` be a continuous, essentially bounded coefficient field of period one in `t`, let `g` be a
continuous map of period one in `t`, and let `x` satisfy `jetOperator p stripMeasure a x = g`
almost everywhere on the strip. If `x` agrees almost everywhere on the strip with the jet of a map
`ζ` of class `C¹` and of period one in `t`, then `a z (jet ζ z) = g z` at every point `z` of the
plane. -/
theorem apply_jet_eq_of_ae_eq_jet_of_jetOperator_ae_eq (hac : Continuous a)
    (haper : ∀ s t, a (s, t + 1) = a (s, t)) (haL : MemLp a ∞ stripMeasure) (hgc : Continuous g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t)) {x : Lp (F × F × F) p stripMeasure}
    (hx : jetOperator p stripMeasure a x =ᵐ[stripMeasure] g)
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    (hjet : (x : ℝ × ℝ → F × F × F) =ᵐ[stripMeasure] jet ζ) (z : ℝ × ℝ) :
    a z (jet ζ z) = g z := by
  refine sub_eq_zero.1 (congrFun (eq_zero_of_ae_eq_zero (ξ := fun z ↦ a z (jet ζ z) - g z)
    ((hac.clm_apply (continuous_jet hζ)).sub hgc) (fun s t ↦ ?_) ?_) z)
  · rw [haper, jet_add_one_of_periodic hζper, hgper]
  · filter_upwards [hjet, coeFn_jetOperator haL x, hx] with z hz h h'
    rw [Pi.zero_apply, ← hz, ← h, h', sub_self]

end NormedSpace

end TauCeti.CylinderSobolev

end
