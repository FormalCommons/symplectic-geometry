/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
public import Mathlib.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Analysis.Sobolev.Cylinder.LpEstimate

/-!
# The local `Lᵖ` estimate for `∂ₛ + i ∂ₜ + B` with a uniform constant

Let `F` be a finite-dimensional complex inner product space. For a continuous coefficient field
`M : ℝ × ℝ → F × F × F →L[ℝ] F` of the form `M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` with
`‖B z‖ ≤ K` on the strip `ℝ × [0, 1]`, and `1 < p < ∞`, every `C¹` map `ζ` of period one in `t`
satisfies, for every `c`,
`∫_{(c - 1, c + 1) × [0, 1]} ‖jet ζ‖ᵖ ≤ A (∫_{(c - 2, c + 2) × [0, 1]} ‖M (jet ζ)‖ᵖ +
∫_{(c - 2, c + 2) × [0, 1]} ‖ζ‖ᵖ)`, with a finite constant `A` that depends only on `p`, `K`
and `F`.

## Main results

* `TauCeti.CylinderSobolev.exists_setLIntegral_jet_le_of_norm_le`: the estimate above, with one
  constant for all such fields `M`.

## Proof

The constant is that of `TauCeti.CylinderSobolev.setLIntegral_window_jet_le`, built from the
constant of the estimate for `∂ₛ + i ∂ₜ`, `TauCeti.CylinderSobolev.exists_setLIntegral_jet_le`
(both copied from Tau Ceti in `SymplecticGeometry.Analysis.Sobolev.Cylinder.LpEstimate`). These
are the interior elliptic estimates of [McDuffSalamon2012, Appendix B] on the windows of the
cylinder.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
-/

public section

open Complex MeasureTheory Set
open TauCeti.StripSobolev (jet)
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The local estimate for `∂ₛ + i ∂ₜ + B`, uniformly in `‖B‖ ≤ K`.** For `1 < p` and `K ≥ 0`
there is a finite constant `A` such that, for every continuous coefficient field
`M z (v₀, v₁, v₂) = v₁ + i v₂ + B z v₀` with `‖B z‖ ≤ K` on the strip `ℝ × [0, 1]`, every `C¹`
map `ζ` of period one in `t` satisfies, for every `c`,
`∫_{(c - 1, c + 1) × [0, 1]} ‖jet ζ‖ᵖ ≤ A (∫_{(c - 2, c + 2) × [0, 1]} ‖M (jet ζ)‖ᵖ +
∫_{(c - 2, c + 2) × [0, 1]} ‖ζ‖ᵖ)`. -/
theorem exists_setLIntegral_jet_le_of_norm_le {p : ℝ≥0} (hp : 1 < p) (K : ℝ≥0) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ (M : ℝ × ℝ → F × F × F →L[ℝ] F) (B : ℝ × ℝ → F →L[ℝ] F),
      Continuous M → (∀ z v, M z v = v.2.1 + I • v.2.2 + B z v.1) →
      (∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ‖B z‖ ≤ K) →
      ∀ ζ : ℝ × ℝ → F, ContDiff ℝ 1 ζ → (∀ s t, ζ (s, t + 1) = ζ (s, t)) → ∀ c : ℝ,
      ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖jet ζ z‖ₑ ^ (p : ℝ) ≤
        A * ((∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖M z (jet ζ z)‖ₑ ^ (p : ℝ)) +
          ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖ζ z‖ₑ ^ (p : ℝ)) := by
  obtain ⟨A, hA, hAu⟩ := exists_setLIntegral_jet_le (F := F) hp
  have h2 : (2 : ℝ≥0∞) ^ ((p : ℝ) - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith [(by exact_mod_cast hp : (1 : ℝ) < p)])
      ENNReal.ofNat_ne_top
  exact ⟨A * (2 ^ ((p : ℝ) - 1) + (2 ^ ((p : ℝ) - 1) * (K : ℝ≥0∞) ^ (p : ℝ) + 1)),
    ENNReal.mul_ne_top hA (ENNReal.add_ne_top.2 ⟨h2, ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top h2 (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top),
        ENNReal.one_ne_top⟩⟩),
    fun _ _ hMc hM hBK _ hζ hper c ↦ setLIntegral_window_jet_le hp hMc hM hBK hAu hζ hper c⟩

end TauCeti.CylinderSobolev

end
