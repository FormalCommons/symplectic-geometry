/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import SymplecticGeometry.Analysis.Sobolev.Strip.JetOfContDiff

/-!
# Elements of `W^{1,p}` of the cylinder with a `C¹` value

An element `x = (ξ, ξ_s, ξ_t)` of `TauCeti.CylinderSobolev.W1p V p`, the space `W^{1,p}` of the
cylinder `ℝ × S¹` represented on the strip `ℝ × [0, 1]`, whose value `ξ` agrees almost everywhere
with a map `ζ₀ : ℝ × ℝ → V` that is `C¹` on the open strip, agrees almost everywhere with the
classical jet `TauCeti.StripSobolev.jet ζ₀`, for every `1 ≤ p ≤ ∞` and without any Sobolev
embedding.

## Main results

* `TauCeti.CylinderSobolev.ae_eq_jet_of_fst_ae_eq`: if `x ∈ W^{1,p}` of the cylinder and
  `ξ = ζ₀` almost everywhere on the strip, then `x =ᵐ jet ζ₀` on the strip.

## Proof

`W^{1,p}` of the cylinder lies in `W^{1,p}` of the strip with free boundary conditions
(`TauCeti.CylinderSobolev.W1p_le_stripW1p`), so the result is a special case of
`TauCeti.StripSobolev.ae_eq_jet_of_fst_ae_eq`. Periodicity of `ζ₀` is not needed.

Weak derivatives and Sobolev spaces on surfaces are treated in Appendix B.1 of
[McDuffSalamon2012].

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012]
-/

public section

open MeasureTheory Set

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

end TauCeti.CylinderSobolev

end
