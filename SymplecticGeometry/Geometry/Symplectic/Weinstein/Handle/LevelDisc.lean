/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StableDisc
import SymplecticGeometry.Geometry.Manifold.Flow.Radial

/-!
# The stable disc of a Weinstein structure as the flow-out of a radial core

Let `(ω, X, f)` be a Weinstein structure on a Hausdorff manifold `M`, and let `j : F → M` be a
map from a real normed space, differentiable on the ball `ball 0 r₀`, along which the Liouville
field is the radial field `v ↦ -a • v` pushed forward by `j`: `X (j v) = dj_v (-a • v)` for
`v ∈ ball 0 r₀`. Then the flow moves `j v` along the ray `s ↦ j (e^{-a s} • v)` as long as
`e^{-a s} • v` stays in the ball, and when `0 < a` the image `j '' ball 0 r₀` lies in the stable
set of `j 0`.

These are the general facts of `SymplecticGeometry.Geometry.Manifold.Flow.Radial` about Tau
Ceti's `TauCeti.globalFlow`, for the flow of the Liouville field.

## Main declarations

* `SymplecticGeometry.IsWeinsteinStructure.flow_apply_eq_apply_exp_smul`: the flow moves `j v`
  at time `t` to `j (e^{-a t} • v)`, whenever `e^{-a t} ‖v‖ < r₀`.
* `SymplecticGeometry.IsWeinsteinStructure.image_ball_subset_stableSet`: for `0 < a`, the image
  `j '' ball 0 r₀` lies in the stable set of `j 0`.

## References

* [J. Milnor, *Morse Theory*], §3
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  the proof of Proposition 13.12
-/

public section

open Metric TauCeti
open scoped Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace IsWeinsteinStructure

variable (hW : IsWeinsteinStructure ω X f) {j : F → M} {r₀ a : ℝ}

/-- **The flow along a radial core.** Let `j : F → M` be differentiable on `ball 0 r₀`, and let
the Liouville field at `j v` be the image under `dj_v` of `-a • v`, for `v ∈ ball 0 r₀`. For
`v ∈ ball 0 r₀` and a time `t` with `e^{-a t} ‖v‖ < r₀`, the flow moves `j v` at time `t` to
`j (e^{-a t} • v)`. -/
theorem flow_apply_eq_apply_exp_smul
    (hj : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    {v : F} (hv : v ∈ ball (0 : F) r₀) {t : ℝ} (ht : Real.exp (-a * t) * ‖v‖ < r₀) :
    hW.flow t (j v) = j (Real.exp (-a * t) • v) := by
  rw [hW.flow_def]
  exact globalFlow_apply_eq_apply_exp_smul _ _ hj hjX hv ht

/-- **A radial core lies in the stable set.** Let `j : F → M` be differentiable on `ball 0 r₀`,
with `j 0 = p`, and let the Liouville field at `j v` be the image under `dj_v` of `-a • v`, for
`v ∈ ball 0 r₀`, with `0 < a`. Then `j '' ball 0 r₀` lies in the stable set of `p`. -/
theorem image_ball_subset_stableSet
    (hj : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    {p : M} (hjp : j 0 = p) (ha : 0 < a) :
    j '' ball 0 r₀ ⊆ hW.flow.stableSet p := by
  rw [hW.flow_def]
  exact image_ball_subset_stableSet_globalFlow _ _ hj hjX hjp ha

end IsWeinsteinStructure

end SymplecticGeometry

end
