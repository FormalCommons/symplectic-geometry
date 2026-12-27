/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Analysis.Sobolev.Strip.Jet
import TauCeti.Analysis.Sobolev.Cylinder.Regularity

/-!
# A `C¹` periodic representative of a kernel element of a jet operator is a classical solution

Let `a : ℝ × ℝ → F × F × F →L[ℝ] F` be a continuous, essentially bounded coefficient field of
period one in `t` on jets `(v, ∂ₛ v, ∂ₜ v)` of maps `ℝ × ℝ → F`, and let `x` be an element of
`Lᵖ` of the strip in the kernel of the first-order operator of `a` (`TauCeti.jetOperator`).
This file shows that a map `ζ` of class `C¹` and of period one in `t` whose jet represents `x`
solves `a z (jet ζ z) = 0` at every point `z` of the plane:
`TauCeti.CylinderSobolev.apply_jet_eq_zero_of_ae_eq_jet_of_jetOperator_eq_zero`.

The regularity of kernel elements in `W^{1,p}` of the cylinder, which produces such a `ζ`, is in
`SymplecticGeometry/Geometry/Symplectic/Floer/ExponentialDecay/Adjoint/Kernel.lean`.

## Proof

The equation holds almost everywhere on the strip, and both of its sides are continuous and of
period one in `t`, so it holds everywhere (`TauCeti.CylinderSobolev.eq_zero_of_ae_eq_zero`). This
follows the proof of `TauCeti.SymplecticForm.floerOperator_add_continuousValue_eq_zero_of_ae_floer`.
-/

public section

open MeasureTheory
open TauCeti.StripSobolev (jet continuous_jet stripMeasure)
open scoped ENNReal

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ℝ × ℝ → F × F × F →L[ℝ] F} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A `C¹` periodic representative of a kernel element is a classical solution.** Let `a` be a
continuous, essentially bounded coefficient field of period one in `t`, and let `x` lie in the
kernel of the first-order operator of `a`. If `x` agrees almost everywhere on the strip with the
jet of a map `ζ` of class `C¹` and of period one in `t`, then `a z (jet ζ z) = 0` at every point
`z` of the plane. -/
theorem apply_jet_eq_zero_of_ae_eq_jet_of_jetOperator_eq_zero (hac : Continuous a)
    (haper : ∀ s t, a (s, t + 1) = a (s, t)) (haL : MemLp a ∞ stripMeasure)
    {x : Lp (F × F × F) p stripMeasure} (hx : jetOperator p stripMeasure a x = 0)
    {ζ : ℝ × ℝ → F} (hζ : ContDiff ℝ 1 ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    (hjet : (x : ℝ × ℝ → F × F × F) =ᵐ[stripMeasure] jet ζ) (z : ℝ × ℝ) :
    a z (jet ζ z) = 0 := by
  refine congrFun (eq_zero_of_ae_eq_zero (ξ := fun z ↦ a z (jet ζ z))
    (hac.clm_apply (continuous_jet hζ)) (fun s t ↦ ?_) ?_) z
  · rw [haper, jet_add_one_of_periodic hζper]
  · filter_upwards [hjet, coeFn_jetOperator haL x, Lp.coeFn_zero F p stripMeasure]
      with z hz h h0
    rw [Pi.zero_apply, ← hz, ← h, hx, h0, Pi.zero_apply]

end TauCeti.CylinderSobolev

end
