/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap

/-!
# The flow direction lies in the transported tangent space

Let `B` and `B'` be box charts at critical points `c` and `c'` of `f`, `φ` the negative gradient
flow and `T` a time. The transported tangent space
`SymplecticGeometry.NegGradientBoxChart.transportedTangent` is the image of `ker B.P` under the
derivative at a point `z` of the transition `B'.q ∘ φ T ∘ B.q.symm`, read in the splitting
`range B'.P × ker B'.P`. When `B.q.symm z` lies in the unstable set of `c`, and `B` reads that set
near `z` inside `ker B.P`, the unstable set contains the orbit of `B.q.symm z`, so it contains the
flow direction there; this file shows that the transported tangent space contains, accordingly,
the velocity at time `0` of the orbit of `φ T (B.q.symm z)` read in `B'`.

The proof: near time `0`, the orbit `s ↦ B.q (φ s (B.q.symm z))` stays in the ball where `B`
reads the unstable set inside `ker B.P`, and the unstable set is invariant under the flow
(`Flow.apply_mem_unstableSet_iff`), so the orbit read in `B` lies in `ker B.P` near `0` and its
velocity lies in `ker B.P`. Since `φ s ∘ φ T = φ T ∘ φ s`, the orbit of `φ T (B.q.symm z)` read in
`B'` is the transition applied to the orbit read in `B`, and the chain rule, with the derivative
of the transition from `SymplecticGeometry.exists_hasStrictFDerivAt_comp_negGradientFlow_comp_symm`,
gives its velocity as the image of that vector.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.rangeProdKerEquiv_symm_deriv_mem_transportedTangent`:
  the velocity at time `0` of the orbit of `φ T (B.q.symm z)` read in `B'`, split along
  `range B'.P × ker B'.P`, lies in the transported tangent space.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (charts near the critical points).
-/

public section

open Bundle Filter Metric Set Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M}

namespace NegGradientBoxChart

/-- **The flow direction lies in the transported tangent space.** Let `B` and `B'` be box charts
at `c` and `c'`, `φ` the negative gradient flow and `T` a time. Let `z` be a point of the target
of `B.q` with `‖z‖ < ρ`, such that `B.q.symm z` lies in the unstable set of `c` and every point
`w` of the closed ball of radius `ρ` with `B.q.symm w` in that unstable set has `B.P w = 0`, and
let `φ T (B.q.symm z)` lie in the source of `B'.q`. Then the velocity at time `0` of the orbit
`t ↦ B'.q (φ t (φ T (B.q.symm z)))`, split along `range B'.P × ker B'.P`, lies in
`B.transportedTangent B' T z`. -/
theorem rangeProdKerEquiv_symm_deriv_mem_transportedTangent (B : NegGradientBoxChart g hf c)
    {c' : M} (B' : NegGradientBoxChart g hf c') {T ρ : ℝ} {z : E} (hz : z ∈ B.q.target)
    (hzρ : ‖z‖ < ρ) (hzU : B.q.symm z ∈ Flow.unstableSet (negGradientFlow g hf) c)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c → B.P w = 0)
    (hT : negGradientFlow g hf T (B.q.symm z) ∈ B'.q.source) :
    B'.rangeProdKerEquiv.symm
        (deriv (fun t ↦ B'.q (negGradientFlow g hf t (negGradientFlow g hf T (B.q.symm z)))) 0) ∈
      B.transportedTangent B' T z := by
  set φ := negGradientFlow g hf
  set x₀ := B.q.symm z
  have hx₀ : x₀ ∈ B.q.source := B.q.map_target hz
  have hqx₀ : B.q x₀ = z := B.q.right_inv hz
  -- The orbit of `x₀` read in `B` has a velocity `v` at time `0`.
  obtain ⟨v, hγ⟩ : ∃ v, HasDerivAt (fun s ↦ B.q (φ s x₀)) v 0 :=
    ⟨_, hasDerivAt_comp_negGradientFlow g hf B.mem_maximalAtlas_one (s := 0)
      (by rwa [Flow.map_zero_apply])⟩
  have hsrc : ∀ᶠ s in 𝓝 0, φ s x₀ ∈ B.q.source := by
    have hcont : Tendsto (fun s ↦ φ s x₀) (𝓝 0) (𝓝 x₀) := by
      simpa using (φ.continuous continuous_id continuous_const).tendsto 0
    exact hcont (B.q.open_source.mem_nhds hx₀)
  -- Near time `0` the orbit read in `B` stays in `ker B.P`, so `v` lies in `ker B.P`.
  have hball : ∀ᶠ s in 𝓝 0, ‖B.q (φ s x₀)‖ < ρ :=
    hγ.continuousAt.norm.eventually_lt continuousAt_const (by simpa [hqx₀] using hzρ)
  have hker : ∀ᶠ s in 𝓝 0, B.P (B.q (φ s x₀)) = 0 := by
    filter_upwards [hsrc, hball] with s hs hb
    refine hU _ (mem_closedBall_zero_iff.2 hb.le) ?_
    rw [B.q.left_inv hs]
    exact (Flow.apply_mem_unstableSet_iff φ s).2 hzU
  have hPv : B.P v = 0 :=
    (B.P.hasFDerivAt.comp_hasDerivAt 0 hγ).unique
      ((hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq hker)
  -- The orbit of `φ T x₀` read in `B'` is the transition applied to the orbit read in `B`.
  obtain ⟨D, hD, -⟩ := exists_hasStrictFDerivAt_comp_negGradientFlow_comp_symm g hf
    B.mem_maximalAtlas_one B'.mem_maximalAtlas_one T hx₀ hT
  have hF := hD.hasFDerivAt
  rw [hqx₀] at hF
  have hβ : HasDerivAt (fun s ↦ B'.q (φ s (φ T x₀))) (D v) 0 := by
    refine (hF.comp_hasDerivAt_of_eq 0 hγ (by simp [hqx₀])).congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with s hs
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, B.q.left_inv hs,
      ← Flow.map_add, add_comm, Flow.map_add]
  rw [hβ.deriv, mem_transportedTangent_iff, ← rangeProdKerEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply, hF.fderiv]
  exact ⟨v, LinearMap.mem_ker.2 (by rwa [ContinuousLinearMap.coe_coe]),
    congrFun (ContinuousLinearMap.coe_coe _) v⟩

end NegGradientBoxChart

end SymplecticGeometry

end
