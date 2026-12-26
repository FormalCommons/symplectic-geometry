/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import TauCeti.Geometry.Manifold.Flow.HittingTime
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Flow.Transition
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# A box coordinate carried along the negative gradient flow: its zero set and its derivative

Let `B` be a box chart at a critical point `c` of a `C²` function `f` on a compact manifold with
a Riemannian metric `g` (`SymplecticGeometry.NegGradientBoxChart`), let `p = B.read (0, y₀)` be a
point of its unstable factor, and let the negative gradient flow `φ` carry `p` to `z = φ t p`.
For a function `h : M → ℝ`, the transition `Ψ = TauCeti.flowTransition (-∇f) h (-t) z` flows each
point near `z` back to the level of `h` through `p`, along its own orbit. The stable coordinate
of the box, carried back in this way and read in the extended chart at `z`, is the map
`B.readStable ∘ Ψ ∘ (extChartAt z).symm`. This file shows that it vanishes at the point of `z`,
that near that point its zero set is the unstable set of `c` read in the chart, and that it has
there a strict derivative, which is onto the stable space.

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

For the derivative, `Ψ` is `C¹` at `z` (`TauCeti.contMDiffAt_one_flowTransition`), and its
derivative there is that of the flow for time `-t`, a linear isomorphism, plus a multiple of the
field at `p` (`TauCeti.mfderiv_flowTransition_apply`), again for every `h`. The stable coordinate
is a submersion, since it reads back the first component of `B.read`, and its derivative at `p`
kills the field: the orbit of `p` stays in the unstable set, where the stable coordinate vanishes
near `p`. So the composite is onto.

## Main results

* `SymplecticGeometry.flowTransition_neg_mgradient_mem_iff`: a transition of the negative gradient
  flow keeps each point in, and out of, every set that the flow leaves invariant.
* `SymplecticGeometry.NegGradientBoxChart.readStable_flowTransition_extChartAt_symm_self`: the
  carried stable coordinate vanishes at the point of `z`.
* `SymplecticGeometry.NegGradientBoxChart.readStable_flowTransition_extChartAt_symm_eventuallyEq`:
  near the point of `z`, its zero set is the unstable set of `c` read in the extended chart at
  `z`.
* `NegGradientBoxChart.hasStrictFDerivAt_readStable_flowTransition_extChartAt_symm`:
  it has a strict derivative at the point of `z`.
* `NegGradientBoxChart.surjective_fderiv_readStable_flowTransition_extChartAt_symm`:
  that derivative is onto the stable space.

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

/-- **Near a point of the unstable factor, the zeros of the stable coordinate form the unstable
set.** Let the box chart `B` read its box of radius `r₁` inside its chart, let the points of that
box whose reading lies in the unstable set of `c` be those on the unstable factor, and let the
points of the unstable factor of that box lie in the unstable set. Then near `B.read (0, y₀)`,
with `‖y₀‖ < r₁`, a point has stable coordinate `0` exactly when it lies in the unstable set of
`c`. -/
theorem eventually_readStable_eq_zero_iff_mem_unstableSet
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hU : B.UnstableSetOnFactor r₁)
    (hU' : ∀ y ∈ closedBall (0 : B.unstable) r₁,
      B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c)
    {y₀ : B.unstable} (hy₀ : ‖y₀‖ < r₁) :
    ∀ᶠ w in 𝓝 (B.read (0, y₀)),
      B.readStable w = 0 ↔ w ∈ (negGradientFlow g hf).unstableSet c := by
  have hr : 0 < r₁ := (norm_nonneg _).trans_lt hy₀
  have h0 : ((0 : B.stable), y₀) ∈
      closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁ :=
    ⟨mem_closedBall_self hr.le, mem_closedBall_zero_iff.2 hy₀.le⟩
  have hball : ball (0 : B.stable) r₁ ×ˢ ball (0 : B.unstable) r₁ ∈ 𝓝 (((0 : B.stable), y₀)) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr, mem_ball_zero_iff.2 hy₀⟩
  filter_upwards [B.eventually_exists_read_zero_eq_of_mem_unstableSet hread hU hy₀,
    B.q.open_source.mem_nhds (B.read_mem_source (hread h0)),
    B.tendsto_addLEquiv_symm_q_read (hread h0) hball] with w hw hsrc hwb
  rw [mem_preimage, addLEquiv_symm_q] at hwb
  refine ⟨fun h1 ↦ ?_, fun hu ↦ ?_⟩
  · rw [← B.read_readStable_readUnstable hsrc, h1]
    exact hU' _ (ball_subset_closedBall hwb.2)
  · obtain ⟨y, hy, rfl⟩ := hw hu
    exact B.readStable_read (hread ⟨mem_closedBall_self hr.le, hy⟩)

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
  have hnear := B.eventually_readStable_eq_zero_iff_mem_unstableSet hread hU hU' hy₀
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

/-- **The stable coordinate is a submersion.** At a point `B.read y` of the source of the chart,
the derivative of the stable coordinate is onto the stable space: the stable coordinate of
`B.read (x, y.2)` is `x` for `x` near `y.1`. The norm on the stable space is any that a
`RiemannianBundle` instance gives. -/
theorem surjective_mfderiv_readStable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {y : B.stable × B.unstable} (hy : B.addL y ∈ B.q.target) :
    Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B.stable) B.readStable (B.read y)) := by
  set ρ : B.stable → M := fun x ↦ B.read (x, y.2)
  have hev : ∀ᶠ x in 𝓝 y.1, B.addL (x, y.2) ∈ B.q.target :=
    ((B.addL.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
      (B.q.open_target.mem_nhds hy))
  have hρ : MDifferentiableAt 𝓘(ℝ, B.stable) 𝓘(ℝ, E) ρ y.1 := by
    have hsymm := (contMDiffOn_symm_of_mem_maximalAtlas B.mem_maximalAtlas_one).contMDiffAt
      (B.q.open_target.mem_nhds hy)
    have hlin : ContMDiffAt 𝓘(ℝ, B.stable) 𝓘(ℝ, E) 1 (fun x : B.stable ↦ B.addL (x, y.2)) y.1 :=
      ((B.addL.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt
    rw [show ρ = B.q.symm ∘ fun x ↦ B.addL (x, y.2) from funext fun x ↦ B.read_def _]
    exact (hsymm.comp y.1 hlin).mdifferentiableAt one_ne_zero
  have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, B.stable) B.readStable (ρ y.1) :=
    ((B.contMDiffOn_readStable.of_le one_le_two).contMDiffAt
      (B.q.open_source.mem_nhds (B.read_mem_source hy))).mdifferentiableAt one_ne_zero
  have hid : B.readStable ∘ ρ =ᶠ[𝓝 y.1] id := by
    filter_upwards [hev] with x hx
    exact B.readStable_read hx
  intro u
  refine ⟨mfderiv 𝓘(ℝ, B.stable) 𝓘(ℝ, E) ρ y.1 u, ?_⟩
  have h := mfderiv_comp_apply_of_eq y.1 hR hρ rfl u
  rw [hid.mfderiv_eq, mfderiv_id] at h
  exact h.symm

/-- **The stable coordinate is constant along the flow at a point of the unstable set.** Let
the box chart `B` read its box of radius `r₁` inside its chart, let the points of that box whose
reading lies in the unstable set of `c` be those on the unstable factor, and let the points of the
unstable factor of that box lie in the unstable set. Then at `B.read (0, y₀)`, with `‖y₀‖ < r₁`,
the derivative of the stable coordinate along `-∇f` vanishes. -/
theorem mfderiv_readStable_neg_mgradient_eq_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hU : B.UnstableSetOnFactor r₁)
    (hU' : ∀ y ∈ closedBall (0 : B.unstable) r₁,
      B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c)
    {y₀ : B.unstable} (hy₀ : ‖y₀‖ < r₁) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B.stable) B.readStable (B.read (0, y₀))
      (-mgradient 𝓘(ℝ, E) f (B.read (0, y₀))) = 0 := by
  have hnear := B.eventually_readStable_eq_zero_iff_mem_unstableSet hread hU hU' hy₀
  have hpU := hU' y₀ (mem_closedBall_zero_iff.2 hy₀.le)
  have hy₀t : B.addL (0, y₀) ∈ B.q.target :=
    hread ⟨mem_closedBall_self ((norm_nonneg _).trans hy₀.le), mem_closedBall_zero_iff.2 hy₀.le⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, B.stable) B.readStable (B.read (0, y₀)) :=
    ((B.contMDiffOn_readStable.of_le one_le_two).contMDiffAt
      (B.q.open_source.mem_nhds (B.read_mem_source hy₀t))).mdifferentiableAt one_ne_zero
  -- The orbit stays in the unstable set, where the stable coordinate vanishes near the point.
  have hcont : Tendsto (fun s ↦ negGradientFlow g hf s (B.read (0, y₀))) (𝓝 0)
      (𝓝 (B.read (0, y₀))) := by
    simpa using ((negGradientFlow g hf).continuous continuous_id continuous_const).tendsto
      (0 : ℝ)
  have hev : (fun s ↦ B.readStable (negGradientFlow g hf s (B.read (0, y₀)))) =ᶠ[𝓝 0]
      fun _ ↦ 0 := by
    filter_upwards [hcont.eventually hnear] with s hs
    exact hs.2 ((Flow.apply_mem_unstableSet_iff _ s).2 hpU)
  have h := mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow g hf hR
  rw [hev.deriv_eq, deriv_const, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply] at h
  exact h

/-- **The carried stable coordinate is `C¹`.** Let the negative gradient flow carry the point
`B.read (0, y₀)` of the unstable factor of the box, with `B.addL (0, y₀)` in the target of the
chart, to `z` at time `t`. For every `h : M → ℝ`, the stable coordinate of the transition
`flowTransition (-∇f) h (-t) z`, read in the extended chart at `z`, is `C¹` at the point of
`z`. -/
theorem contMDiffAt_readStable_flowTransition_extChartAt_symm {y₀ : B.unstable}
    (hy₀ : B.addL (0, y₀) ∈ B.q.target) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B.stable) 1 (fun x ↦ B.readStable
      (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z ((extChartAt 𝓘(ℝ, E) z).symm x)))
      (extChartAt 𝓘(ℝ, E) z z) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hv := contMDiff_neg_mgradient_one hf
  have hΨz : flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z z = B.read (0, y₀) := by
    rw [flowTransition_self, flowOf_neg_mgradient_eq_negGradientFlow g hf, ← hz,
      Flow.map_neg_apply_map]
  have hR : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B.stable) 1 B.readStable
      (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z z) := by
    rw [hΨz]
    exact (B.contMDiffOn_readStable.of_le one_le_two).contMDiffAt
      (B.q.open_source.mem_nhds (B.read_mem_source hy₀))
  have hΨ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z) z :=
    contMDiffAt_one_flowTransition hv
      ((isCompleteVectorField_of_compactSpace hv).mem_flowDomain _ _)
  have hσ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (extChartAt 𝓘(ℝ, E) z).symm (extChartAt 𝓘(ℝ, E) z z) :=
    (contMDiffOn_extChartAt_symm z).contMDiffAt (extChartAt_target_mem_nhds z)
  exact hR.comp_of_eq (hΨ.comp_of_eq hσ (extChartAt_to_inv z)) (by rw [extChartAt_to_inv])

/-- **The carried stable coordinate has a strict derivative.** Let the negative gradient flow
carry the point `B.read (0, y₀)` of the unstable factor of the box, with `B.addL (0, y₀)` in the
target of the chart, to `z` at time `t`. For every `h : M → ℝ`, the stable coordinate of the
transition `flowTransition (-∇f) h (-t) z`, read in the extended chart at `z`, has its derivative
as a strict derivative at the point of `z`. The norm on the stable space is that of `g`. -/
theorem hasStrictFDerivAt_readStable_flowTransition_extChartAt_symm {y₀ : B.unstable}
    (hy₀ : B.addL (0, y₀) ∈ B.q.target) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    HasStrictFDerivAt (fun x ↦ B.readStable
      (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z ((extChartAt 𝓘(ℝ, E) z).symm x)))
      (fderiv ℝ (fun x ↦ B.readStable
        (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z ((extChartAt 𝓘(ℝ, E) z).symm x)))
        (extChartAt 𝓘(ℝ, E) z z))
      (extChartAt 𝓘(ℝ, E) z z) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hU := contMDiffAt_iff_contDiffAt.1
    (B.contMDiffAt_readStable_flowTransition_extChartAt_symm hy₀ hz h)
  exact hU.hasStrictFDerivAt (hU.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero

/-- **The derivative of the carried stable coordinate is onto.** Let the box chart `B` read its
box of radius `r₁` inside its chart, let the points of that box whose reading lies in the unstable
set of `c` be those on the unstable factor (`NegGradientBoxChart.UnstableSetOnFactor`), and let
the points of the unstable factor of that box lie in the unstable set. Let the negative gradient
flow carry `B.read (0, y₀)`, with `‖y₀‖ < r₁`, to `z` at time `t`. For every `h : M → ℝ`, the
derivative at the point of `z` of the stable coordinate of the transition
`flowTransition (-∇f) h (-t) z`, read in the extended chart at `z`, is onto the stable space.

The derivative of the transition at `z` is that of the flow for time `-t`, a linear isomorphism,
plus a multiple of the field at `B.read (0, y₀)`, which the derivative of the stable coordinate
kills; and the stable coordinate is a submersion. -/
theorem surjective_fderiv_readStable_flowTransition_extChartAt_symm
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hU : B.UnstableSetOnFactor r₁)
    (hU' : ∀ y ∈ closedBall (0 : B.unstable) r₁,
      B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c)
    {y₀ : B.unstable} (hy₀ : ‖y₀‖ < r₁) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Surjective (fderiv ℝ (fun x ↦ B.readStable
      (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z ((extChartAt 𝓘(ℝ, E) z).symm x)))
      (extChartAt 𝓘(ℝ, E) z z)) := by
  have hkill := B.mfderiv_readStable_neg_mgradient_eq_zero hread hU hU' hy₀
  have hy₀t : B.addL (0, y₀) ∈ B.q.target :=
    hread ⟨mem_closedBall_self ((norm_nonneg _).trans hy₀.le), mem_closedBall_zero_iff.2 hy₀.le⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set p := B.read (0, y₀)
  set Ψ := flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z
  set σ := (extChartAt 𝓘(ℝ, E) z).symm
  have hv := contMDiff_neg_mgradient_one hf
  have hT : (-t, z) ∈ flowDomain (-mgradient 𝓘(ℝ, E) f) :=
    (isCompleteVectorField_of_compactSpace hv).mem_flowDomain _ _
  have hφz : flowOf (-mgradient 𝓘(ℝ, E) f) (-t) z = p := by
    rw [flowOf_neg_mgradient_eq_negGradientFlow g hf, ← hz, Flow.map_neg_apply_map]
  have hΨz : Ψ z = p := (flowTransition_self _ _ _ _).trans hφz
  have hσz : σ (extChartAt 𝓘(ℝ, E) z z) = z := extChartAt_to_inv z
  have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, B.stable) B.readStable p :=
    ((B.contMDiffOn_readStable.of_le one_le_two).contMDiffAt
      (B.q.open_source.mem_nhds (B.read_mem_source hy₀t))).mdifferentiableAt one_ne_zero
  have hΨ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ z := mdifferentiableAt_flowTransition hv hT
  have hσ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) σ (extChartAt 𝓘(ℝ, E) z z) :=
    ((contMDiffOn_extChartAt_symm z).contMDiffAt
      (extChartAt_target_mem_nhds z)).mdifferentiableAt (n := 1) one_ne_zero
  have hσs : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ (extChartAt 𝓘(ℝ, E) z z)) := by
    have := (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E))
      (mem_extChartAt_target z)).surjective
    rwa [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at this
  -- Between vector spaces, `mfderiv` is `fderiv`, read through the tangent identifications.
  have hfd (w : E) : fderiv ℝ (fun x ↦ B.readStable (Ψ (σ x))) (extChartAt 𝓘(ℝ, E) z z) w =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B.stable) (fun x ↦ B.readStable (Ψ (σ x)))
        (extChartAt 𝓘(ℝ, E) z z) w :=
    (mvfderiv_eq_fderiv_apply _ _ w).symm.trans
      ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ w).trans
        (NormedSpace.fromTangentSpace_apply _ _))
  intro u
  obtain ⟨a, rfl⟩ := B.surjective_mfderiv_readStable hy₀t u
  obtain ⟨b, hb⟩ := (bijective_mfderiv_flowOf hv hT).2 a
  obtain ⟨w, rfl⟩ := hσs b
  refine ⟨w, (hfd w).trans ?_⟩
  have h1 := mfderiv_comp_apply_of_eq (extChartAt 𝓘(ℝ, E) z z)
    (hR.comp_of_eq z hΨ hΨz) hσ hσz w
  have h2 := mfderiv_comp_apply_of_eq z hR hΨ hΨz
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ (extChartAt 𝓘(ℝ, E) z z) w)
  have h3 := mfderiv_flowTransition_apply (g := h) hv hT
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ (extChartAt 𝓘(ℝ, E) z z) w)
  rw [hφz] at h3
  refine (h1.trans h2).trans ?_
  rw [h3, map_add, map_smul, Pi.neg_apply, hkill, smul_zero, zero_add]
  -- The tangent spaces at `flowOf (-∇f) (-t) z` and at `p` are both `E`.
  exact congrArg (fun v : E ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B.stable) B.readStable p v) hb

end NegGradientBoxChart

end SymplecticGeometry

end
