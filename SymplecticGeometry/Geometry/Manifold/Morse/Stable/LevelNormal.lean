/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
import SymplecticGeometry.Geometry.Manifold.Morse.Stable.Frame
import SymplecticGeometry.Geometry.Manifold.Morse.Stable.LevelSlice

/-!
# The level point rescales the normal coordinates of a stable manifold

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold, linear in a Morse
chart `φ` of `f` at a critical point `q`, and let `y₀` lie on a trajectory from `a` to `q`, with
`f q < d < f a`. Pushing a point down to the level `d` along its orbit, the level point
`TauCeti.IsAdaptedPseudoGradient.levelPoint`, multiplies the normal coordinates of `W^s(q)`
(`TauCeti.IsAdaptedPseudoGradient.stableNormal`) by `e^{τ}`, where `τ` is the time at which the
orbit of `y₀` crosses the level `d`, a positive factor.

The derivative of the level point is that of the time-`τ` map of the flow, plus a multiple of `X`
(`TauCeti.IsAdaptedPseudoGradient.mfderiv_levelPoint_apply`). The normal coordinates of `X` vanish
on `W^s(q)` (`TauCeti.IsAdaptedPseudoGradient.stableNormal_apply_eq_zero_of_mem_stableSet`), and
the time-`τ` map multiplies them by `e^{τ}` (Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.stableNormal_mfderiv_flow`).

## Main results

* `TauCeti.IsAdaptedPseudoGradient.stableNormal_mfderiv_levelPoint`: the normal coordinates at the
  level point of the image of a tangent vector `u` under the derivative of the level point are
  `e^{τ}` times those of `u`.

## References

* [M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*][Hutchings2002], 2002, §2.3.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-- **The level point rescales the normal coordinates of a stable manifold.** Let `X` be linear
in a Morse chart `φ` of `f` at `q`, let `y₀` lie on a trajectory from `a` to `q`, and
`f q < d < f a`, with `f` `C¹` at the point where the orbit of `y₀` crosses the level `d`, at the
time `τ = Flow.levelCrossingTime hX.flow f d y₀`. Then for every tangent vector `u` at `y₀`, the
normal coordinates of `W^s(q)` at the level point of `y₀` of the image of `u` under the
derivative of the level point are `e^{τ}` times the normal coordinates of `u` at `y₀`. -/
theorem stableNormal_mfderiv_levelPoint {a q y₀ : M} {d : ℝ} {φ : MorseChart E f q}
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    (hy₀ : y₀ ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet q) (hqd : f q < d) (hda : d < f a)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 f (hX.levelPoint d y₀)) (u : TangentSpace 𝓘(ℝ, E) y₀) :
    hX.stableNormal φ (hX.levelPoint d y₀) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.levelPoint d) y₀ u) =
      Real.exp (Flow.levelCrossingTime hX.flow f d y₀) • hX.stableNormal φ y₀ u := by
  obtain ⟨T, hT⟩ := (hX.eventually_mem_linearForwardTimes hφ hy₀.2).exists
  have hy : hX.flow (Flow.levelCrossingTime hX.flow f d y₀) y₀ ∈ hX.flow.stableSet q :=
    (Flow.apply_mem_stableSet_iff _ _).2 hy₀.2
  rw [hX.mfderiv_levelPoint_apply hy₀ hqd hda hf u, hX.levelPoint_def, map_add, map_smul,
    hX.stableNormal_apply_eq_zero_of_mem_stableSet hφ hy, smul_zero, zero_add]
  exact stableNormal_mfderiv_flow hφ hT _ u

end IsAdaptedPseudoGradient

end TauCeti

end
