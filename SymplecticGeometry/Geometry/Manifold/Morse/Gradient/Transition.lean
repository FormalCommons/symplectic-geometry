/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
public import TauCeti.Geometry.Manifold.Flow.HittingTime

/-!
# Transitions of the negative gradient flow

Let `f` be a `C²` function on a compact manifold with a Riemannian metric `g`, and let
`φ = SymplecticGeometry.negGradientFlow g hf` be its negative gradient flow. For a function
`h : M → ℝ`, a time `t` and a base point `z`, Tau Ceti's transition
`TauCeti.flowTransition (-∇f) h t z` flows each point `y` along `φ` for the time
`TauCeti.flowHittingTime (-∇f) h t z y`: where the level of `h` through `φ t z` is transverse to
the flow, this is, near `z`, the time at which `y` reaches that level, and otherwise it is `t`.
This file collects what follows for these transitions from the fact that they flow each point
along its own orbit of `φ`, with no hypothesis on `h`.

Since `TauCeti.flowOf (-∇f)` is `φ` (`SymplecticGeometry.flowOf_neg_mgradient_eq_negGradientFlow`),
a transition sends each point to a point of its orbit, keeps each point in, and out of, every set
that `φ` leaves invariant, and sends its base point `z` to `φ t z`. Since `-∇f` is a complete
`C¹` vector field, the transition is continuous at `z` (`TauCeti.continuousAt_flowTransition`).

## Main results

* `SymplecticGeometry.flowTransition_neg_mgradient_mem_iff`: a transition of the negative gradient
  flow keeps each point in, and out of, every set that the flow leaves invariant.
* `SymplecticGeometry.flowTransition_neg_mgradient_mem_orbit`: a transition of the negative
  gradient flow sends each point to a point of its orbit.
* `SymplecticGeometry.flowTransition_neg_mgradient_self_of_negGradientFlow_eq`: it sends its base
  point to the point that the flow carries it to.
* `SymplecticGeometry.tendsto_flowTransition_neg_mgradient`: it is continuous at its base point.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3, §1
  (transversal sections and flow boxes).
-/

public section

open Bundle Filter Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

/-- **A transition of the negative gradient flow keeps invariant sets.** The transition
`flowTransition (-∇f) h t z` moves each point `y` along its own orbit, so for every set `s` that
the negative gradient flow leaves invariant, its value at `y` lies in `s` exactly when `y` does. -/
theorem flowTransition_neg_mgradient_mem_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {s : Set M}
    (hs : IsInvariant (negGradientFlow g hf) s) (h : M → ℝ) (t : ℝ) (z : M) {y : M} :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    flowTransition (-mgradient 𝓘(ℝ, E) f) h t z y ∈ s ↔ y ∈ s := by
  rw [flowTransition_apply, flowOf_neg_mgradient_eq_negGradientFlow g hf]
  exact hs.flow_apply_mem_iff _

/-- **A transition of the negative gradient flow moves each point along its orbit.** For every
`h : M → ℝ`, time `t` and base point `z`, the transition `flowTransition (-∇f) h t z` sends each
point `y` to a point of the orbit of `y` under the negative gradient flow. -/
theorem flowTransition_neg_mgradient_mem_orbit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (h : M → ℝ) (t : ℝ) (z y : M) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    flowTransition (-mgradient 𝓘(ℝ, E) f) h t z y ∈ (negGradientFlow g hf).orbit y := by
  rw [flowTransition_apply, flowOf_neg_mgradient_eq_negGradientFlow g hf]
  exact ⟨_, rfl⟩

/-- **A transition of the negative gradient flow sends its base point along the flow.** If the
negative gradient flow carries `z` to `p` at time `τ`, then for every `h : M → ℝ` the transition
`flowTransition (-∇f) h τ z` sends `z` to `p`. -/
theorem flowTransition_neg_mgradient_self_of_negGradientFlow_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (h : M → ℝ) {τ : ℝ} {z p : M}
    (hz : negGradientFlow g hf τ z = p) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    flowTransition (-mgradient 𝓘(ℝ, E) f) h τ z z = p := by
  rw [flowTransition_self, flowOf_neg_mgradient_eq_negGradientFlow g hf, hz]

/-- **A transition of the negative gradient flow is continuous at its base point.** If the
negative gradient flow carries `z` to `p` at time `τ`, then for every `h : M → ℝ` the transition
`flowTransition (-∇f) h τ z` tends to `p` at `z`. -/
theorem tendsto_flowTransition_neg_mgradient {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (h : M → ℝ) {τ : ℝ} {z p : M}
    (hz : negGradientFlow g hf τ z = p) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Tendsto (flowTransition (-mgradient 𝓘(ℝ, E) f) h τ z) (𝓝 z) (𝓝 p) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hv := contMDiff_neg_mgradient_one hf
  rw [← flowTransition_neg_mgradient_self_of_negGradientFlow_eq g hf h hz]
  exact (continuousAt_flowTransition hv
    ((isCompleteVectorField_of_compactSpace hv).mem_flowDomain _ _)).tendsto


end SymplecticGeometry

end
