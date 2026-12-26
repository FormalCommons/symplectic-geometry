/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.JetOperator
import SymplecticGeometry.Analysis.Sobolev.Cylinder.JetOfContDiff
import TauCeti.Analysis.Sobolev.Cylinder.CauchyRiemann
import TauCeti.Analysis.Sobolev.Cylinder.Regularity

/-!
# Kernel elements of `∂ₛ + i ∂ₜ + B` in `W^{1,p}` of the cylinder are regular

Let `F` be a finite-dimensional complex normed space and `a : ℝ × ℝ → F × F × F →L[ℝ] F` an
essentially bounded coefficient field of period one in `t`, of class `C^ℓ` with `1 ≤ ℓ`, whose
principal part is that of the Cauchy–Riemann operator: `a z (0, v₁, v₂) = v₁ + i v₂`, so that
`a z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` with `B z v₀ = a z (v₀, 0, 0)`. Let `2 < p < ∞` and let
`ζ ∈ W^{1,p}(ℝ × S¹, F)` (`TauCeti.CylinderSobolev.W1p`) lie in the kernel of the first-order
operator of `a` (`TauCeti.jetOperator`). This file shows that the continuous representative `ξ`
of `ζ` (`TauCeti.CylinderSobolev.continuousValue`) is a classical solution:

* `TauCeti.CylinderSobolev.contDiff_continuousValue_of_jetOperator_eq_zero`: `ξ` is of class
  `C^ℓ` on the plane;
* `TauCeti.CylinderSobolev.apply_jet_continuousValue_eq_zero_of_jetOperator_eq_zero`: the
  equation `a z (jet ξ z) = 0` holds at every point `z` of the plane.

Its last step holds for any map of class `C¹` and of period one in `t` whose jet represents a
kernel element: `TauCeti.CylinderSobolev.apply_jet_eq_zero_of_ae_eq_jet_of_jetOperator_eq_zero`.

## Proof

The equation reads `ζ_s + i ζ_t + B(z) ξ = 0` almost everywhere on the strip, which is the
equation of `TauCeti.CylinderSobolev.contDiff_add_continuousValue_of_ae_eq_zero` with reference
map `w = 0`, the constant complex structure `A = i` and the term of order zero `G(z, u) = B z u`;
this gives the regularity. Since `ξ` is then `C¹`, the class of `ζ` agrees almost everywhere on
the strip with the jet of `ξ` (`TauCeti.CylinderSobolev.ae_eq_jet_of_fst_ae_eq`). The last
statement then holds almost everywhere on the strip, and both sides are continuous and of period
one in `t` (`TauCeti.CylinderSobolev.eq_zero_of_ae_eq_zero`). The second step follows the proof of
`TauCeti.SymplecticForm.floerOperator_add_continuousValue_eq_zero_of_ae_floer`.

This is interior elliptic regularity for the Cauchy–Riemann operator with a term of order zero;
see [McDuffSalamon2012, Appendix B.4].

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
-/

public section

open Complex MeasureTheory Set
open TauCeti.StripSobolev (jet continuous_jet stripMeasure)
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

section ClassicalSolution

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

end ClassicalSolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {a : ℝ × ℝ → F × F × F →L[ℝ] F} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The class of a kernel element of the first-order operator of `a` satisfies the equation
`ζ_s + i ζ_t + a z (ξ, 0, 0) = 0`, with `ξ` its continuous representative, almost everywhere on
the strip. -/
private theorem ae_add_eq_zero_of_jetOperator_eq_zero (hp : 2 < p) (hpt : p ≠ ∞)
    (ha : ∀ z v₁ v₂, a z (0, v₁, v₂) = v₁ + I • v₂) (haL : MemLp a ∞ stripMeasure) (ζ : W1p F p)
    (hζ : jetOperator p stripMeasure a (ζ : Lp (F × F × F) p stripMeasure) = 0) :
    ∀ᵐ z ∂stripMeasure, ((ζ : Lp (F × F × F) p stripMeasure) z).2.1 +
      I • ((ζ : Lp (F × F × F) p stripMeasure) z).2.2 + a z (continuousValue p ζ z, 0, 0) = 0 := by
  filter_upwards [coeFn_jetOperator haL (ζ : Lp (F × F × F) p stripMeasure),
    Lp.coeFn_zero F p stripMeasure,
    fst_ae_eq_continuousValue hp hpt ζ] with z hz h0 h₀
  -- Split a jet as `(0, v₁, v₂) + (v₀, 0, 0)`; the principal part acts on the first term.
  have hsplit (v : F × F × F) : a z v = v.2.1 + I • v.2.2 + a z (v.1, 0, 0) := by
    obtain ⟨v₀, v₁, v₂⟩ := v
    rw [← ha, ← map_add]
    congr 1
    ext <;> simp
  rw [hζ, h0, hsplit, h₀] at hz
  exact hz.symm

/-- **Kernel elements of `∂ₛ + i ∂ₜ + B` in `W^{1,p}` are regular.** Let `2 < p < ∞`,
`1 ≤ ℓ ≤ ∞`, and let `a` be an essentially bounded coefficient field of class `C^ℓ` and of period
one in `t`, with `a z (0, v₁, v₂) = v₁ + i v₂`. If `ζ ∈ W^{1,p}(ℝ × S¹, F)` lies in the kernel of
the first-order operator of `a`, then its continuous representative is of class `C^ℓ` on the
plane. -/
theorem contDiff_continuousValue_of_jetOperator_eq_zero (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞}
    (hℓ : 1 ≤ ℓ) (hac : ContDiff ℝ ℓ a) (haper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z v₁ v₂, a z (0, v₁, v₂) = v₁ + I • v₂) (haL : MemLp a ∞ stripMeasure) (ζ : W1p F p)
    (hζ : jetOperator p stripMeasure a (ζ : Lp (F × F × F) p stripMeasure) = 0) :
    ContDiff ℝ ℓ (continuousValue p ζ) := by
  have hG : ContDiff ℝ ℓ fun y : (ℝ × ℝ) × F ↦ a y.1 (y.2, 0, 0) :=
    (hac.comp contDiff_fst).clm_apply (contDiff_snd.prodMk contDiff_const)
  have h := contDiff_add_continuousValue_of_ae_eq_zero hp hpt hℓ (w := fun _ ↦ (0 : F))
    contDiff_const (fun _ _ ↦ rfl) (A := fun _ _ ↦ I • ContinuousLinearMap.id ℝ F)
    (G := fun z u ↦ a z (u, 0, 0)) contDiff_const hG (fun _ _ ↦ rfl)
    (fun s t ↦ by rw [haper]) ζ
    (Filter.Eventually.of_forall fun _ ↦ by ext v; simp [smul_smul])
    (by
      filter_upwards [ae_add_eq_zero_of_jetOperator_eq_zero hp hpt ha haL ζ hζ] with z hz
      simpa using hz)
  simpa using h

/-- **Kernel elements of `∂ₛ + i ∂ₜ + B` in `W^{1,p}` are classical solutions.** Under the
hypotheses of `TauCeti.CylinderSobolev.contDiff_continuousValue_of_jetOperator_eq_zero`, the jet
`(ξ, ∂ₛ ξ, ∂ₜ ξ)` of the continuous representative `ξ` of `ζ` satisfies `a z (jet ξ z) = 0` at
every point `z` of the plane. -/
theorem apply_jet_continuousValue_eq_zero_of_jetOperator_eq_zero (hp : 2 < p) (hpt : p ≠ ∞)
    {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hac : ContDiff ℝ ℓ a) (haper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z v₁ v₂, a z (0, v₁, v₂) = v₁ + I • v₂) (haL : MemLp a ∞ stripMeasure) (ζ : W1p F p)
    (hζ : jetOperator p stripMeasure a (ζ : Lp (F × F × F) p stripMeasure) = 0) (z : ℝ × ℝ) :
    a z (jet (continuousValue p ζ) z) = 0 := by
  have hξ : ContDiff ℝ 1 (continuousValue p ζ) :=
    (contDiff_continuousValue_of_jetOperator_eq_zero hp hpt hℓ hac haper ha haL ζ hζ).of_le
      (by exact_mod_cast hℓ)
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  exact apply_jet_eq_zero_of_ae_eq_jet_of_jetOperator_eq_zero hac.continuous haper haL hζ hξ
    (continuousValue_add_one hp hpt ζ)
    (ae_eq_jet_of_fst_ae_eq ζ.property hξ.contDiffOn (fst_ae_eq_continuousValue hp hpt ζ)) z

end TauCeti.CylinderSobolev

end
