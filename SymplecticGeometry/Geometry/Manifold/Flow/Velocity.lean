/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Velocities along the orbits of a flow

Let `Φ` be a flow on a manifold `M` whose orbit through `x` is an integral curve of a vector field
`v`. This file reads the derivative along `v` of a map from `M` to a normed space as the velocity
of that map along the orbit, and draws the consequence for maps that vanish on an invariant set.

## Main results

* `Flow.hasDerivAt_comp_of_isMIntegralCurve`: along the orbit of `x`, a map `ψ` that is
  differentiable at `Φ t x` has derivative `dψ(v)` at `Φ t x` at time `t`;
  `Flow.hasDerivAt_comp_zero_of_isMIntegralCurve` is its case `t = 0`.
* `Flow.mvfderiv_apply_eq_deriv_comp_of_isMIntegralCurve`: the derivative of `ψ` at `x` along
  `v x` is the velocity of `ψ` along the orbit of `x` at time `0`.
* `Flow.mfderiv_apply_eq_zero_of_isInvariant`: a map that vanishes at the points of an
  invariant set near a point of it has a derivative there that kills `v`.

## Implementation notes

The first result is Tau Ceti's `TauCeti.hasDerivAt_comp_flowOf`, stated for a global flow
(Mathlib's `Flow`) in place of the maximal local flow `TauCeti.flowOf`, with the same proof from
`TauCeti.Manifold.hasDerivAt_comp_curve`.
-/

public section

open Filter Topology
open scoped Manifold

namespace Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {Φ : Flow ℝ M} {x : M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The derivative along a flow line.** Let the orbit of `x` under `Φ` be an integral curve of
`v`, and let `ψ` be a map to a normed space that is differentiable at `Φ t x`. Then `ψ` has
derivative `dψ(v)` at `Φ t x` along the orbit at time `t`. -/
theorem hasDerivAt_comp_of_isMIntegralCurve (hΦ : IsMIntegralCurve (fun t ↦ Φ t x) v)
    {ψ : M → F} {t : ℝ} (hψ : MDifferentiableAt I 𝓘(ℝ, F) ψ (Φ t x)) :
    HasDerivAt (fun s ↦ ψ (Φ s x)) (mvfderiv I ψ (Φ t x) (v (Φ t x))) t :=
  TauCeti.Manifold.hasDerivAt_comp_curve (γ := fun s ↦ Φ s x) hψ (hΦ t)

/-- **The derivative along a flow line at time `0`.** Let the orbit of `x` under `Φ` be an
integral curve of `v`, and let `ψ` be a map to a normed space that is differentiable at `x`. Then
`t ↦ ψ (Φ t x)` has derivative `dψ(v x)` at `x` at time `0`. -/
theorem hasDerivAt_comp_zero_of_isMIntegralCurve (hΦ : IsMIntegralCurve (fun t ↦ Φ t x) v)
    {ψ : M → F} (hψ : MDifferentiableAt I 𝓘(ℝ, F) ψ x) :
    HasDerivAt (fun t ↦ ψ (Φ t x)) (mvfderiv I ψ x (v x)) 0 := by
  have h := hasDerivAt_comp_of_isMIntegralCurve hΦ (t := 0) (by rwa [Φ.map_zero_apply])
  rwa [Φ.map_zero_apply] at h

/-- **The derivative along the field is the velocity along the orbit.** Let the orbit of `x`
under `Φ` be an integral curve of `v`, and let `ψ` be a map to a normed space that is
differentiable at `x`. Then the derivative of `ψ` at `x` applied to `v x` is the derivative at
time `0` of `t ↦ ψ (Φ t x)`. -/
theorem mvfderiv_apply_eq_deriv_comp_of_isMIntegralCurve
    (hΦ : IsMIntegralCurve (fun t ↦ Φ t x) v) {ψ : M → F} (hψ : MDifferentiableAt I 𝓘(ℝ, F) ψ x) :
    mvfderiv I ψ x (v x) = deriv (fun t ↦ ψ (Φ t x)) 0 :=
  (hasDerivAt_comp_zero_of_isMIntegralCurve hΦ hψ).deriv.symm

/-- **A map that vanishes on an invariant set near a point of it is constant along the field
there.** Let the orbit of `p` under `Φ` be an integral curve of `v`, let `p` lie in a set `s`
that `Φ` leaves invariant, and let `R`, a map to a normed space differentiable at `p`, vanish at
the points of `s` near `p`. Then the derivative of `R` at `p` kills `v p`. -/
theorem mfderiv_apply_eq_zero_of_isInvariant {p : M} (hΦ : IsMIntegralCurve (fun t ↦ Φ t p) v)
    {R : M → F} (hR : MDifferentiableAt I 𝓘(ℝ, F) R p) {s : Set M} (hs : IsInvariant Φ s)
    (hp : p ∈ s) (hRs : ∀ᶠ w in 𝓝 p, w ∈ s → R w = 0) :
    mfderiv I 𝓘(ℝ, F) R p (v p) = 0 := by
  have hcont : Tendsto (fun t ↦ Φ t p) (𝓝 0) (𝓝 p) := by
    simpa using (Φ.continuous continuous_id continuous_const).tendsto (0 : ℝ)
  have hev : (fun t ↦ R (Φ t p)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hcont.eventually hRs] with t ht
    exact ht (hs t hp)
  have h := mvfderiv_apply_eq_deriv_comp_of_isMIntegralCurve hΦ hR
  rw [hev.deriv_eq, deriv_const, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply] at h
  exact h

end Flow

end
