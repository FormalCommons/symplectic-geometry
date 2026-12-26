/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import TauCeti.Geometry.Manifold.Flow.HittingTime
import TauCeti.Geometry.Manifold.Flow.Complete

/-!
# A box coordinate carried along the negative gradient flow, and its zero set

Let `B` be a box chart at a critical point `c` of a `C²` function `f` on a compact manifold with
a Riemannian metric `g` (`SymplecticGeometry.NegGradientBoxChart`), let `p = B.read (0, y₀)` be a
point of its unstable factor, and let the negative gradient flow `φ` carry `p` to `z = φ t p`.
For a function `h : M → ℝ`, the transition `Ψ = TauCeti.flowTransition (-∇f) h (-t) z` flows each
point near `z` back to the level of `h` through `p`, along its own orbit. The stable coordinate
of the box, carried back in this way and read in the extended chart at `z`, is the map
`B.readStable ∘ Ψ ∘ (extChartAt z).symm`. This file shows that it vanishes at the point of `z`,
and that near that point its zero set is the unstable set of `c` read in the chart.

Near `p`, the points of the unstable set are those that the box reads on its unstable factor
(`SymplecticGeometry.NegGradientBoxChart.eventually_exists_read_zero_eq_of_mem_unstableSet`), so
they are the zeros of `B.readStable`. Since `Ψ` sends `z` to `p`, is continuous at `z`, and moves
each point along its orbit, so that it keeps each point in, and out of, every set that the
flow leaves invariant (`SymplecticGeometry.flowTransition_neg_mgradient_mem_iff`), such as the
unstable set, the statement moves from `p` to `z`. No transversality of the level of `h` is
needed for these two facts.

The inclusion of the zero set in the unstable set needs the points of the unstable factor of the
box to lie in the unstable set of `c`: the hypothesis `UnstableSetOnFactor` gives only the other
inclusion, and says nothing where the box reaches past the radius on which its chart straightens
the unstable set.

## Main results

* `SymplecticGeometry.flowTransition_neg_mgradient_mem_iff`: a transition of the negative gradient
  flow keeps each point in, and out of, every set that the flow leaves invariant.
* `SymplecticGeometry.NegGradientBoxChart.readStable_flowTransition_extChartAt_symm_self`: the
  carried stable coordinate vanishes at the point of `z`.
* `SymplecticGeometry.NegGradientBoxChart.readStable_flowTransition_extChartAt_symm_eventuallyEq`:
  near the point of `z`, its zero set is the unstable set of `c` read in the extended chart at
  `z`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2, §6
  and Chapter 3, §1 (the local unstable manifold, and transversal sections and flow boxes).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti TauCeti.Manifold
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

namespace NegGradientBoxChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- **The carried stable coordinate vanishes at the base point.** Let the negative gradient flow
carry the point `B.read (0, y₀)` of the unstable factor of the box, with `B.addL (0, y₀)` in the
target of the chart, to `z` at time `t`. For every `h : M → ℝ`, the stable coordinate of the
transition `flowTransition (-∇f) h (-t) z`, read in the extended chart at `z`, vanishes at the
point of `z`. -/
theorem readStable_flowTransition_extChartAt_symm_self {y₀ : B.unstable}
    (hy₀ : B.addL (0, y₀) ∈ B.q.target) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    B.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z
      ((extChartAt 𝓘(ℝ, E) z).symm (extChartAt 𝓘(ℝ, E) z z))) = 0 := by
  rw [extChartAt_to_inv, flowTransition_self, flowOf_neg_mgradient_eq_negGradientFlow g hf, ← hz,
    Flow.map_neg_apply_map, B.readStable_read hy₀]

/-- **The zero set of the carried stable coordinate is the unstable set.** Let the box chart `B`
read its box of radius `r₁` inside its chart, let the points of that box whose reading lies in the
unstable set of `c` be those on the unstable factor (`NegGradientBoxChart.UnstableSetOnFactor`),
and let the points of the unstable factor of that box lie in the unstable set. Let the negative
gradient flow carry `B.read (0, y₀)`, with `‖y₀‖ < r₁`, to `z` at time `t`. For every
`h : M → ℝ`, the points near the point of `z` in the extended chart at `z` where the stable
coordinate of the transition `flowTransition (-∇f) h (-t) z` vanishes are those that the chart
reads in the unstable set of `c`.

The balls of the box are those of the norm that the given `RiemannianBundle` instance puts on
the tangent space at `c`, as in `NegGradientBoxChart.UnstableSetOnFactor`; the transition is that
of `-∇f`, with `∇` taken in `g`. -/
theorem readStable_flowTransition_extChartAt_symm_eventuallyEq
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hU : B.UnstableSetOnFactor r₁)
    (hU' : ∀ y ∈ closedBall (0 : B.unstable) r₁,
      B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c)
    {y₀ : B.unstable} (hy₀ : ‖y₀‖ < r₁) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    {x | B.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z
        ((extChartAt 𝓘(ℝ, E) z).symm x)) = 0} =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) z z)]
      (extChartAt 𝓘(ℝ, E) z).symm ⁻¹' (negGradientFlow g hf).unstableSet c := by
  have hr : 0 < r₁ := (norm_nonneg _).trans_lt hy₀
  have h0 : ((0 : B.stable), y₀) ∈
      closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁ :=
    ⟨mem_closedBall_self hr.le, mem_closedBall_zero_iff.2 hy₀.le⟩
  have hball : ball (0 : B.stable) r₁ ×ˢ ball (0 : B.unstable) r₁ ∈ 𝓝 (((0 : B.stable), y₀)) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr, mem_ball_zero_iff.2 hy₀⟩
  -- Near `B.read (0, y₀)`, the zeros of the stable coordinate are the points of the unstable set.
  have hnear : ∀ᶠ w in 𝓝 (B.read (0, y₀)),
      B.readStable w = 0 ↔ w ∈ (negGradientFlow g hf).unstableSet c := by
    filter_upwards [B.eventually_exists_read_zero_eq_of_mem_unstableSet hread hU hy₀,
      B.q.open_source.mem_nhds (B.read_mem_source (hread h0)),
      B.tendsto_addLEquiv_symm_q_read (hread h0) hball] with w hw hsrc hwb
    rw [mem_preimage, addLEquiv_symm_q] at hwb
    refine ⟨fun h1 ↦ ?_, fun hu ↦ ?_⟩
    · rw [← B.read_readStable_readUnstable hsrc, h1]
      exact hU' _ (ball_subset_closedBall hwb.2)
    · obtain ⟨y, hy, rfl⟩ := hw hu
      exact B.readStable_read (hread ⟨mem_closedBall_self hr.le, hy⟩)
  -- The flow below is that of the metric `g`.
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The transition carries the points near `z` to points near `B.read (0, y₀)`, along orbits.
  have hΨz : flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z z = B.read (0, y₀) := by
    rw [flowTransition_self, flowOf_neg_mgradient_eq_negGradientFlow g hf, ← hz,
      Flow.map_neg_apply_map]
  have hv := contMDiff_neg_mgradient_one hf
  have hΨ : ContinuousAt (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z) z :=
    continuousAt_flowTransition hv ((isCompleteVectorField_of_compactSpace hv).mem_flowDomain _ _)
  have hlim : Tendsto
      (fun x ↦ flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z ((extChartAt 𝓘(ℝ, E) z).symm x))
      (𝓝 (extChartAt 𝓘(ℝ, E) z z)) (𝓝 (B.read (0, y₀))) := by
    have := (hΨ.comp_of_eq (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) z)
      (extChartAt_to_inv (I := 𝓘(ℝ, E)) z)).tendsto
    rwa [comp_apply, extChartAt_to_inv, hΨz] at this
  refine Eventually.set_eq ?_
  filter_upwards [hlim.eventually hnear] with x hx
  rw [mem_preimage,
    ← flowTransition_neg_mgradient_mem_iff g hf (Flow.isInvariant_unstableSet _ c) h (-t) z]
  exact hx

end NegGradientBoxChart

end SymplecticGeometry

end
