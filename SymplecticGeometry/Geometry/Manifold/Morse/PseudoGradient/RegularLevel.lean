/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Geometry.Manifold.RegularValue
import SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow

/-!
# The orbits of an adapted pseudo-gradient through a regular level

Let `X` be a pseudo-gradient adapted to `f` on a compact manifold `M`, and `a` a regular value of
`f`. An orbit of the flow of `X` that meets the level `{f = a}` meets it at a regular point, so it
consists of regular points, and `f` strictly decreases along it; hence it meets the level only
once. The orbits that meet the level form an open set: the level is crossed downwards, so this is
the library's `TauCeti.isOpen_setOfPred_exists_flow_apply_eq` for the function `-f`.

These are the global counterparts of
`TauCeti.IsAdaptedPseudoGradient.eventually_strictAnti_flow_of_mfderiv_ne_zero` and
`TauCeti.IsAdaptedPseudoGradient.eventually_subsingleton_setOfPred_apply_flow_eq`, which concern
the orbits near a regular point.

## Main results

All in the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `strictAnti_flow_of_isRegularValue`: `f` strictly decreases along an orbit that meets a regular
  level.
* `subsingleton_setOfPred_apply_flow_eq`: an orbit meets a regular level at most once.
* `isOpen_setOfPred_exists_apply_flow_eq`: the orbits that meet a regular level form an open set.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965].
* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3, §1.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {a : ℝ} {x : M}

/-- **`f` strictly decreases along an orbit that meets a regular level.** The orbit meets the
level at a regular point, so it consists of regular points. -/
theorem strictAnti_flow_of_isRegularValue (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hx : ∃ t, f (hX.flow t x) = a) : StrictAnti fun t ↦ f (hX.flow t x) := by
  obtain ⟨t, ht⟩ := hx
  refine hX.strictAnti_flow_of_mfderiv_ne_zero ?_
  have h := hX.mfderiv_flow_ne_zero (ha.mfderiv_ne_zero ht) (-t)
  rwa [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at h

/-- An orbit meets a regular level at most once. -/
theorem subsingleton_setOfPred_apply_flow_eq (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (x : M) :
    {t | f (hX.flow t x) = a}.Subsingleton := fun _ hs _ ht ↦
  (hX.strictAnti_flow_of_isRegularValue ha ⟨_, hs⟩).injective (hs.trans ht.symm)

/-- **The orbits that meet a regular level form an open set.** -/
theorem isOpen_setOfPred_exists_apply_flow_eq (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) :
    IsOpen {x | ∃ t, f (hX.flow t x) = a} := by
  -- The level is crossed downwards, so it is crossed upwards by `-f`.
  have h := isOpen_setOfPred_exists_flow_apply_eq (g := -f) (c := -a) hX.isMIntegralCurve_flow
    hX.mdifferentiable.continuous.neg fun y hy ↦ by
      have hya : f y = a := neg_injective hy
      refine ⟨(hX.mdifferentiable y).neg, ?_⟩
      simpa using hX.mvfderiv_apply_lt_zero y (ha.mfderiv_ne_zero hya)
  simpa only [Pi.neg_apply, neg_inj] using h

end IsAdaptedPseudoGradient

end TauCeti

end
