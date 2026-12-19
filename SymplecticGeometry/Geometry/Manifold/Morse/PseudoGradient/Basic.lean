/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Basic

/-!
# Changing an adapted pseudo-gradient away from the critical points

Being an adapted pseudo-gradient (`TauCeti.IsAdaptedPseudoGradient`) asks for smoothness, for
`f` to decrease strictly along the field at the regular points, and for a Morse chart at each
critical point in which the field is linear. The last condition only sees the field near the
critical points. So a smooth field that agrees with an adapted pseudo-gradient near each critical
point, and along which `f` decreases at the regular points, is again adapted. This is how cut-off
modifications of a pseudo-gradient away from the critical points are shown to stay adapted.

## Main declarations

* `TauCeti.IsAdaptedPseudoGradient.of_forall_eventuallyEq`: a smooth field that agrees with an
  adapted pseudo-gradient near each critical point, and along which `f` strictly decreases at the
  regular points, is an adapted pseudo-gradient. The Morse chart at a critical point is that of
  the given field, restricted to an open set on which the two fields agree, as in Tau Ceti's
  `TauCeti.IsAdaptedPseudoGradient.rateDampedField`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Definition 2.2.1
  (pseudo-gradient fields)
-/

public section

open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {X X' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **Changing an adapted pseudo-gradient away from the critical points.** Let `X` be a
pseudo-gradient adapted to `f`. A smooth field `X'` that agrees with `X` near each critical point
of `f`, and along which `f` strictly decreases at each regular point, is a pseudo-gradient adapted
to `f`. -/
theorem IsAdaptedPseudoGradient.of_forall_eventuallyEq (hX : IsAdaptedPseudoGradient f X)
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X' x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hdf : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) f x (X' x) < 0)
    (heq : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → X' =ᶠ[𝓝 x] X) :
    IsAdaptedPseudoGradient f X' where
  contMDiff := hX'
  mvfderiv_apply_lt_zero := hdf
  exists_morseChart x hx := by
    obtain ⟨φ, hφ⟩ := hX.exists_morseChart x hx
    obtain ⟨s, hs, hso, hxs⟩ := eventually_nhds_iff.1 (heq x hx)
    refine ⟨φ.restr hso hxs, fun y hy ↦ ?_⟩
    rw [MorseChart.restr_source] at hy
    rw [MorseChart.restr_toChart, OpenPartialHomeomorph.restr_apply, MorseChart.restr_coord,
      MorseChart.restr_weight, hs y hy.2]
    exact hφ y hy.1

end TauCeti
