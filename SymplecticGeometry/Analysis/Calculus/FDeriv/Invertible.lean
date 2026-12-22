/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Differentiability of a family of maps with invertible derivative

Let `ψ τ` be a family of maps from a Banach space to a normed space, indexed by a topological
space, and `w` a point. If the derivative of `ψ τ` at `w` depends continuously on `τ` at `τ₀`
and is invertible at `τ₀`, then `ψ τ` is differentiable at `w` for every `τ` near `τ₀`
(`ContinuousAt.eventually_differentiableAt_family_of_isInvertible_fderiv`). The derivatives stay
invertible near `τ₀`, since the invertible operators form an open set
(`ContinuousLinearMap.IsInvertible.eventually_nhds`), and a map whose `fderiv` at a point is
invertible is differentiable there (`differentiableAt_of_isInvertible_fderiv`).

This is the family version of Tau Ceti's
`ContinuousAt.eventually_differentiableAt_of_isInvertible_fderiv`, where the map is fixed and the
point varies; its proof follows that one. It applies, for instance, to the time-`τ` maps of a
flow read in a chart, whose derivative at time `0` is the identity.
-/

public section

open Filter Topology

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace X]

/-- Let `ψ τ` be a family of maps from a Banach space, indexed by a topological space. If the
derivative of `ψ τ` at `w` depends continuously on `τ` at `τ₀` and is invertible at `τ₀`, then
`ψ τ` is differentiable at `w` for all `τ` near `τ₀`. -/
theorem ContinuousAt.eventually_differentiableAt_family_of_isInvertible_fderiv {ψ : X → E → F}
    {w : E} {τ₀ : X} (hc : ContinuousAt (fun τ ↦ fderiv 𝕜 (ψ τ) w) τ₀)
    (hinv : (fderiv 𝕜 (ψ τ₀) w).IsInvertible) :
    ∀ᶠ τ in 𝓝 τ₀, DifferentiableAt 𝕜 (ψ τ) w :=
  (hc.eventually hinv.eventually_nhds).mono fun _ h ↦ differentiableAt_of_isInvertible_fderiv h
