/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import TauCeti.Geometry.Manifold.Flow.HittingTime
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Orbit
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transition
import TauCeti.Geometry.Manifold.Flow.Complete
import SymplecticGeometry.Geometry.Manifold.Flow.Transition
import SymplecticGeometry.Geometry.Manifold.TangentCone.Basic

/-!
# Box coordinates carried along the negative gradient flow: their zero sets, and a derivative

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
unstable set, the statement moves from `p` to `z`
(`SymplecticGeometry.setOf_flowTransition_neg_mgradient_extChartAt_symm_eventuallyEq`). No
transversality of the level of `h` is needed for these two facts.

Dually, let the flow carry a point `z` at time `t` to a point `p = B.read (x₀, 0)` of the stable
factor. The transition `TauCeti.flowTransition (-∇f) h t z` flows each point near `z` forward to
the level of `h` through `p`, and the unstable coordinate of the box, carried forward in this way
and read in the extended chart at `z`, vanishes at the point of `z`; near that point its zero set
is the stable set of `c` read in the chart, and it has there a strict derivative, which is onto
the unstable space. The proofs are the same, with the roles of the two factors swapped
(`SymplecticGeometry.NegGradientBoxChart.eventually_exists_read_zero_eq_of_mem_stableSet`).

The inclusion of the zero set in the unstable set needs the points of the unstable factor of the
box to lie in the unstable set of `c`: the hypothesis `UnstableSetOnFactor` gives only the other
inclusion, and says nothing where the box reaches past the radius on which its chart straightens
the unstable set. Dually, the inclusion of the zero set of the carried unstable coordinate in
the stable set needs the points of the stable factor to lie in the stable set of `c`.

For the derivative, `Ψ` is `C¹` at `z` (`TauCeti.contMDiffAt_one_flowTransition`), so the
carried coordinate read in the chart is `C¹` at the point of `z`
(`TauCeti.ContMDiffAt.comp_flowTransition_extChartAt_symm`), and the derivative of `Ψ` at `z`
is that of the flow for time `-t`, a linear isomorphism, plus a multiple of the field at `p`
(`TauCeti.mfderiv_flowTransition_apply`), again for every `h`. The stable coordinate
is a submersion, since it reads back the first component of `B.read`, and its derivative at `p`
kills the field: the orbit of `p` stays in the unstable set, where the stable coordinate vanishes
near `p`. So the composite is onto (`TauCeti.IsRegularPoint.comp_flowTransition`), and so is its
reading in the extended chart (`TauCeti.IsRegularPoint.surjective_fderiv_comp_extChartAt_symm`).
Dually, the unstable coordinate reads back the second component of `B.read`, and its derivative
at a point of the stable factor kills the field.

The kernel of that derivative is the tangent space of the unstable set of `c` at `z`: near the
point of `z` the carried coordinate is a submersion whose zero set is the unstable set read in the
chart, so Tau Ceti's description of the tangent cone of a regular level set applies
(`TauCeti.span_mtangentConeAt_eq_ker_of_eventuallyEq`). Dually for the carried unstable
coordinate and the stable set. No nondegeneracy of `c` is needed for this.

Both coordinates of the box, carried by the transition `flowTransition (-∇f) h s z` for any
time `s` from `z` to a point of the box and read in the extended chart at `z`, make up the
map `B.carriedBoxCoord h s z`, whose components are the two carried coordinates above
(`NegGradientBoxChart.carriedBoxCoord_fst` and `NegGradientBoxChart.carriedBoxCoord_snd`). It
is `C¹` at the point of `z`, so Lipschitz near that point (`ContDiffAt.exists_lipschitzOnWith`).
The gluing through several boxes uses it for the box on either side of a level
(`ParamChainNear/LevelNormal/Basic.lean`), and for the one box next to an end level
(`ParamChainNear/LevelNormal/End.lean`): the normal coordinates of these levels are built from
its components.

## Main definitions

* `SymplecticGeometry.NegGradientBoxChart.carriedBoxCoord`: both coordinates of the box, carried
  by a transition and read in the extended chart at `z`.

## Main results

* `SymplecticGeometry.setOf_flowTransition_neg_mgradient_extChartAt_symm_eventuallyEq`: near `z`,
  a transition of the negative gradient flow carries back a description of an invariant set near
  the point that the flow takes `z` to.
* `SymplecticGeometry.NegGradientBoxChart.readStable_flowTransition_extChartAt_symm_self`: the
  carried stable coordinate vanishes at the point of `z`.
* `SymplecticGeometry.NegGradientBoxChart.readStable_flowTransition_extChartAt_symm_eventuallyEq`:
  near the point of `z`, its zero set is the unstable set of `c` read in the extended chart at
  `z`.
* `SymplecticGeometry.NegGradientBoxChart.readUnstable_flowTransition_extChartAt_symm_self`: the
  carried unstable coordinate vanishes at the point of `z`.
* `SymplecticGeometry.NegGradientBoxChart.readUnstable_flowTransition_extChartAt_symm_eventuallyEq`:
  near the point of `z`, its zero set is the stable set of `c` read in the extended chart at `z`.
* `NegGradientBoxChart.hasStrictFDerivAt_readStable_flowTransition_extChartAt_symm`:
  it has a strict derivative at the point of `z`.
* `NegGradientBoxChart.surjective_fderiv_readStable_flowTransition_extChartAt_symm`:
  that derivative is onto the stable space.
* `NegGradientBoxChart.hasStrictFDerivAt_readUnstable_flowTransition_extChartAt_symm`:
  the carried unstable coordinate has a strict derivative at the point of `z`.
* `NegGradientBoxChart.surjective_fderiv_readUnstable_flowTransition_extChartAt_symm`:
  that derivative is onto the unstable space.
* `NegGradientBoxChart.contMDiffAt_readStable_readUnstable_flowTransition_extChartAt_symm`:
  both coordinates of the box, carried by a transition to any point of the chart, are `C¹`
  together at the point of `z`.
* `NegGradientBoxChart.contDiffAt_carriedBoxCoord`: the carried box coordinates are `C¹` at the
  point of `z`.
* `NegGradientBoxChart.exists_norm_carriedBoxCoord_sub_le`: they are Lipschitz near that point.
* `NegGradientBoxChart.ker_fderiv_readStable_flowTransition_extChartAt_symm`: the kernel of the
  derivative of the carried stable coordinate is the tangent space of the unstable set at `z`.
* `NegGradientBoxChart.ker_fderiv_readUnstable_flowTransition_extChartAt_symm`: the kernel of the
  derivative of the carried unstable coordinate is the tangent space of the stable set at `z`.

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

/-- **A transition of the negative gradient flow carries a local description of an invariant set
back along the flow.** Let the negative gradient flow carry `z` at time `τ` to `p`, and let a
predicate `P` hold near `p` exactly at the points of a set `s` that the flow leaves invariant.
Then near the point of `z` in the extended chart at `z`, the points whose image under the
transition `flowTransition (-∇f) h τ z` satisfies `P` are those that the chart reads in `s`. -/
theorem setOf_flowTransition_neg_mgradient_extChartAt_symm_eventuallyEq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {s : Set M}
    (hs : IsInvariant (negGradientFlow g hf) s) {τ : ℝ} {z p : M}
    (hz : negGradientFlow g hf τ z = p) {P : M → Prop} (hP : ∀ᶠ w in 𝓝 p, P w ↔ w ∈ s)
    (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    {x | P (flowTransition (-mgradient 𝓘(ℝ, E) f) h τ z ((extChartAt 𝓘(ℝ, E) z).symm x))}
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) z z)] (extChartAt 𝓘(ℝ, E) z).symm ⁻¹' s := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The transition carries the points near `z` to points near `p`, along orbits.
  have hlim : Tendsto
      (fun x ↦ flowTransition (-mgradient 𝓘(ℝ, E) f) h τ z ((extChartAt 𝓘(ℝ, E) z).symm x))
      (𝓝 (extChartAt 𝓘(ℝ, E) z z)) (𝓝 p) := by
    have := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) z).tendsto
    rw [extChartAt_to_inv] at this
    exact (tendsto_flowTransition_neg_mgradient g hf h hz).comp this
  refine Eventually.set_eq ?_
  filter_upwards [hlim.eventually hP] with x hx
  rw [mem_preimage, ← flowTransition_neg_mgradient_mem_iff g hf hs h τ z]
  exact hx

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
  rw [extChartAt_to_inv, flowTransition_neg_mgradient_self_of_negGradientFlow_eq g hf h
    (by rw [← hz, Flow.map_neg_apply_map]), B.readStable_read hy₀]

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
  exact setOf_flowTransition_neg_mgradient_extChartAt_symm_eventuallyEq g hf
    (Flow.isInvariant_unstableSet _ c) (by rw [← hz, Flow.map_neg_apply_map])
    (B.eventually_readStable_eq_zero_iff_mem_unstableSet hread hU hU' hy₀) h

/-- **The carried unstable coordinate vanishes at the base point.** Let the negative gradient flow
carry `z` at time `t` to the point `B.read (x₀, 0)` of the stable factor of the box, with
`B.addL (x₀, 0)` in the target of the chart. For every `h : M → ℝ`, the unstable coordinate of
the transition `flowTransition (-∇f) h t z`, read in the extended chart at `z`, vanishes at the
point of `z`. -/
theorem readUnstable_flowTransition_extChartAt_symm_self {x₀ : B.stable}
    (hx₀ : B.addL (x₀, 0) ∈ B.q.target) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf (-t) (B.read (x₀, 0)) = z) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    B.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h t z
      ((extChartAt 𝓘(ℝ, E) z).symm (extChartAt 𝓘(ℝ, E) z z))) = 0 := by
  rw [extChartAt_to_inv, flowTransition_neg_mgradient_self_of_negGradientFlow_eq g hf h
    (by rw [← hz, Flow.map_apply_map_neg]), B.readUnstable_read hx₀]

/-- **The zero set of the carried unstable coordinate is the stable set.** Let the box chart `B`
read its box of radius `r₁` inside its chart, let the points of that box whose reading lies in the
stable set of `c` be those on the stable factor (`NegGradientBoxChart.StableSetOnFactor`), and let
the points of the stable factor of that box lie in the stable set. Let the negative gradient flow
carry `z` at time `t` to `B.read (x₀, 0)`, with `‖x₀‖ < r₁`. For every `h : M → ℝ`, the points
near the point of `z` in the extended chart at `z` where the unstable coordinate of the transition
`flowTransition (-∇f) h t z` vanishes are those that the chart reads in the stable set of `c`.

The balls of the box are those of the norm that the given `RiemannianBundle` instance puts on
the tangent space at `c`, as in `NegGradientBoxChart.StableSetOnFactor`; the transition is that
of `-∇f`, with `∇` taken in `g`. -/
theorem readUnstable_flowTransition_extChartAt_symm_eventuallyEq
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hS : B.StableSetOnFactor r₁)
    (hS' : ∀ x ∈ closedBall (0 : B.stable) r₁,
      B.read (x, 0) ∈ (negGradientFlow g hf).stableSet c)
    {x₀ : B.stable} (hx₀ : ‖x₀‖ < r₁) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf (-t) (B.read (x₀, 0)) = z) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    {x | B.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h t z
        ((extChartAt 𝓘(ℝ, E) z).symm x)) = 0} =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) z z)]
      (extChartAt 𝓘(ℝ, E) z).symm ⁻¹' (negGradientFlow g hf).stableSet c := by
  exact setOf_flowTransition_neg_mgradient_extChartAt_symm_eventuallyEq g hf
    (Flow.isInvariant_stableSet _ c) (by rw [← hz, Flow.map_apply_map_neg])
    (B.eventually_readUnstable_eq_zero_iff_mem_stableSet hread hS hS' hx₀) h

/-- **Both box coordinates, carried by a transition, are `C¹`.** Let the negative gradient flow
carry `z` at time `s` to the point `B.read y`, with `B.addL y` in the target of the chart. For
every `h : M → ℝ`, the pair of the stable and the unstable coordinates of the transition
`flowTransition (-∇f) h s z`, read in the extended chart at `z`, is `C¹` at the point of `z`.
The norms on the stable and unstable spaces are those of `g`. -/
theorem contMDiffAt_readStable_readUnstable_flowTransition_extChartAt_symm
    {y : B.stable × B.unstable} (hy : B.addL y ∈ B.q.target) {s : ℝ} {z : M}
    (hz : negGradientFlow g hf s z = B.read y) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B.stable × B.unstable) 1 (fun x ↦
      (B.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h s z
          ((extChartAt 𝓘(ℝ, E) z).symm x)),
        B.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h s z
          ((extChartAt 𝓘(ℝ, E) z).symm x))))
      (extChartAt 𝓘(ℝ, E) z z) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hv := contMDiff_neg_mgradient_one hf
  exact ContMDiffAt.comp_flowTransition_extChartAt_symm (R := fun p ↦ (B.readStable p,
      B.readUnstable p)) hv ((isCompleteVectorField_of_compactSpace hv).mem_flowDomain _ _)
    (by rw [flowOf_neg_mgradient_eq_negGradientFlow g hf, hz])
    ((B.contMDiffAt_readStable (B.read_mem_source hy)).prodMk_space
      (B.contMDiffAt_readUnstable (B.read_mem_source hy))) h

/-- **The carried box coordinates of one box.** Read at a point `x` of the extended chart at `z`:
the stable and the unstable coordinates of the box chart `B` at the point that the transition
`flowTransition (-∇f) h s z` takes `x` to. The gradient is taken in `g`. On a broken
trajectory, `s` is the time from `z` to the box when `z` comes before it, and minus the time from
the box to `z` when `z` comes after it. -/
noncomputable def carriedBoxCoord (h : M → ℝ) (s : ℝ) (z : M) (x : E) :
    B.stable × B.unstable :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  (B.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h s z ((extChartAt 𝓘(ℝ, E) z).symm x)),
    B.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h s z
      ((extChartAt 𝓘(ℝ, E) z).symm x)))

theorem carriedBoxCoord_def (h : M → ℝ) (s : ℝ) (z : M) :
    B.carriedBoxCoord h s z = fun x ↦
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (B.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h s z
          ((extChartAt 𝓘(ℝ, E) z).symm x)),
        B.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h s z
          ((extChartAt 𝓘(ℝ, E) z).symm x))) := (rfl)

/-- The first component of the carried box coordinates is the stable coordinate of the box at
the point that the transition takes `x` to. -/
theorem carriedBoxCoord_fst (h : M → ℝ) (s : ℝ) (z : M) (x : E) :
    (B.carriedBoxCoord h s z x).1 =
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      B.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h s z
        ((extChartAt 𝓘(ℝ, E) z).symm x)) := by
  rw [carriedBoxCoord_def]

/-- The second component of the carried box coordinates is the unstable coordinate of the box at
the point that the transition takes `x` to. -/
theorem carriedBoxCoord_snd (h : M → ℝ) (s : ℝ) (z : M) (x : E) :
    (B.carriedBoxCoord h s z x).2 =
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      B.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h s z
        ((extChartAt 𝓘(ℝ, E) z).symm x)) := by
  rw [carriedBoxCoord_def]

/-- **The carried box coordinates of one box are `C¹`.** Let the negative gradient flow carry `z`
at time `s` to the point `B.read y` of the box of `B`, with `B.addL y` in the target of the chart.
Then for every `h`, the carried box coordinates `B.carriedBoxCoord h s z` are `C¹` at the point
of `z`. The norms on the stable and unstable spaces are those of `g`. -/
theorem contDiffAt_carriedBoxCoord {y : B.stable × B.unstable} (hy : B.addL y ∈ B.q.target)
    {s : ℝ} {z : M} (hz : negGradientFlow g hf s z = B.read y) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ContDiffAt ℝ 1 (B.carriedBoxCoord h s z) (extChartAt 𝓘(ℝ, E) z z) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [carriedBoxCoord_def]
  exact contMDiffAt_iff_contDiffAt.1
    (B.contMDiffAt_readStable_readUnstable_flowTransition_extChartAt_symm hy hz h)

/-- **The carried box coordinates of one box are locally Lipschitz.** Under the hypotheses of
`NegGradientBoxChart.contDiffAt_carriedBoxCoord`, there are `L ≥ 0` and a neighbourhood `V` of
the point of `z` in the extended chart at `z` such that for all `p, p' ∈ V`,
`‖Q p - Q p'‖ ≤ L * ‖p - p'‖`, where `Q = B.carriedBoxCoord h s z`. The norms on the stable and
unstable spaces are those of `g`. -/
theorem exists_norm_carriedBoxCoord_sub_le {y : B.stable × B.unstable}
    (hy : B.addL y ∈ B.q.target) {s : ℝ} {z : M} (hz : negGradientFlow g hf s z = B.read y)
    (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ L : ℝ, 0 ≤ L ∧ ∃ V ∈ 𝓝 (extChartAt 𝓘(ℝ, E) z z), ∀ p ∈ V, ∀ p' ∈ V,
      ‖B.carriedBoxCoord h s z p - B.carriedBoxCoord h s z p'‖ ≤ L * ‖p - p'‖ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨K, V, hV, hK⟩ := (B.contDiffAt_carriedBoxCoord hy hz h).exists_lipschitzOnWith
  exact ⟨K, K.coe_nonneg, V, hV, fun p hp p' hp' ↦ hK.norm_sub_le hp hp'⟩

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
  exact contMDiffAt_iff_contDiffAt.2 (contMDiffAt_iff_contDiffAt.1
    (B.contMDiffAt_readStable_readUnstable_flowTransition_extChartAt_symm hy₀ (s := -t) (z := z)
      (by rw [← hz, Flow.map_neg_apply_map]) h)).fst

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
  exact (contMDiffAt_iff_contDiffAt.1
    (B.contMDiffAt_readStable_flowTransition_extChartAt_symm hy₀ hz h)).hasStrictFDerivAt_fderiv
      one_ne_zero

/-- **The derivative of the carried stable coordinate is onto.** Let the box chart `B` read its
box of radius `r₁` inside its chart, let the points of that box whose reading lies in the unstable
set of `c` be those on the unstable factor (`NegGradientBoxChart.UnstableSetOnFactor`), and let
the points of the unstable factor of that box lie in the unstable set. Let the negative gradient
flow carry `B.read (0, y₀)`, with `‖y₀‖ < r₁`, to `z` at time `t`. For every `h : M → ℝ`, the
derivative at the point of `z` of the stable coordinate of the transition
`flowTransition (-∇f) h (-t) z`, read in the extended chart at `z`, is onto the stable space. -/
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
    B.addL_zero_left_mem_target hread hy₀.le
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hv := contMDiff_neg_mgradient_one hf
  have hφz : flowOf (-mgradient 𝓘(ℝ, E) f) (-t) z = B.read (0, y₀) := by
    rw [flowOf_neg_mgradient_eq_negGradientFlow g hf, ← hz, Flow.map_neg_apply_map]
  exact (IsRegularPoint.comp_flowTransition hv
    ((isCompleteVectorField_of_compactSpace hv).mem_flowDomain _ _) hφz
    (B.isRegularPoint_readStable hy₀t) hkill
    h).surjective_fderiv_comp_extChartAt_symm

/-- **The carried unstable coordinate is `C¹`.** Let the negative gradient flow carry `z` at time
`t` to the point `B.read (x₀, 0)` of the stable factor of the box, with `B.addL (x₀, 0)` in the
target of the chart. For every `h : M → ℝ`, the unstable coordinate of the transition
`flowTransition (-∇f) h t z`, read in the extended chart at `z`, is `C¹` at the point of `z`. -/
theorem contMDiffAt_readUnstable_flowTransition_extChartAt_symm {x₀ : B.stable}
    (hx₀ : B.addL (x₀, 0) ∈ B.q.target) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf (-t) (B.read (x₀, 0)) = z) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B.unstable) 1 (fun x ↦ B.readUnstable
      (flowTransition (-mgradient 𝓘(ℝ, E) f) h t z ((extChartAt 𝓘(ℝ, E) z).symm x)))
      (extChartAt 𝓘(ℝ, E) z z) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact contMDiffAt_iff_contDiffAt.2 (contMDiffAt_iff_contDiffAt.1
    (B.contMDiffAt_readStable_readUnstable_flowTransition_extChartAt_symm hx₀ (s := t) (z := z)
      (by rw [← hz, Flow.map_apply_map_neg]) h)).snd

/-- **The carried unstable coordinate has a strict derivative.** Let the negative gradient flow
carry `z` at time `t` to the point `B.read (x₀, 0)` of the stable factor of the box, with
`B.addL (x₀, 0)` in the target of the chart. For every `h : M → ℝ`, the unstable coordinate of
the transition `flowTransition (-∇f) h t z`, read in the extended chart at `z`, has its derivative
as a strict derivative at the point of `z`. The norm on the unstable space is that of `g`. -/
theorem hasStrictFDerivAt_readUnstable_flowTransition_extChartAt_symm {x₀ : B.stable}
    (hx₀ : B.addL (x₀, 0) ∈ B.q.target) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf (-t) (B.read (x₀, 0)) = z) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    HasStrictFDerivAt (fun x ↦ B.readUnstable
      (flowTransition (-mgradient 𝓘(ℝ, E) f) h t z ((extChartAt 𝓘(ℝ, E) z).symm x)))
      (fderiv ℝ (fun x ↦ B.readUnstable
        (flowTransition (-mgradient 𝓘(ℝ, E) f) h t z ((extChartAt 𝓘(ℝ, E) z).symm x)))
        (extChartAt 𝓘(ℝ, E) z z))
      (extChartAt 𝓘(ℝ, E) z z) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact (contMDiffAt_iff_contDiffAt.1
    (B.contMDiffAt_readUnstable_flowTransition_extChartAt_symm hx₀ hz h)).hasStrictFDerivAt_fderiv
      one_ne_zero

/-- **The derivative of the carried unstable coordinate is onto.** Let the box chart `B` read its
box of radius `r₁` inside its chart, let the points of that box whose reading lies in the stable
set of `c` be those on the stable factor (`NegGradientBoxChart.StableSetOnFactor`), and let the
points of the stable factor of that box lie in the stable set. Let the negative gradient flow
carry `z` at time `t` to `B.read (x₀, 0)`, with `‖x₀‖ < r₁`. For every `h : M → ℝ`, the
derivative at the point of `z` of the unstable coordinate of the transition
`flowTransition (-∇f) h t z`, read in the extended chart at `z`, is onto the unstable space. -/
theorem surjective_fderiv_readUnstable_flowTransition_extChartAt_symm
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hS : B.StableSetOnFactor r₁)
    (hS' : ∀ x ∈ closedBall (0 : B.stable) r₁,
      B.read (x, 0) ∈ (negGradientFlow g hf).stableSet c)
    {x₀ : B.stable} (hx₀ : ‖x₀‖ < r₁) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf (-t) (B.read (x₀, 0)) = z) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Surjective (fderiv ℝ (fun x ↦ B.readUnstable
      (flowTransition (-mgradient 𝓘(ℝ, E) f) h t z ((extChartAt 𝓘(ℝ, E) z).symm x)))
      (extChartAt 𝓘(ℝ, E) z z)) := by
  have hkill := B.mfderiv_readUnstable_neg_mgradient_eq_zero hread hS hS' hx₀
  have hx₀t : B.addL (x₀, 0) ∈ B.q.target :=
    B.addL_zero_right_mem_target hread hx₀.le
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hv := contMDiff_neg_mgradient_one hf
  have hφz : flowOf (-mgradient 𝓘(ℝ, E) f) t z = B.read (x₀, 0) := by
    rw [flowOf_neg_mgradient_eq_negGradientFlow g hf, ← hz, Flow.map_apply_map_neg]
  exact (IsRegularPoint.comp_flowTransition hv
    ((isCompleteVectorField_of_compactSpace hv).mem_flowDomain _ _) hφz
    (B.isRegularPoint_readUnstable hx₀t) hkill
    h).surjective_fderiv_comp_extChartAt_symm

/-- **The kernel of the derivative of the carried stable coordinate is the tangent space of the
unstable set.** Let the box chart `B` read its box of radius `r₁` inside its chart, let the points
of that box whose reading lies in the unstable set of `c` be those on the unstable factor
(`NegGradientBoxChart.UnstableSetOnFactor`), and let the points of the unstable factor of that box
lie in the unstable set. Let the negative gradient flow carry `B.read (0, y₀)`, with `‖y₀‖ < r₁`,
to `z` at time `t`. For every `h : M → ℝ`, the kernel of the derivative at the point of `z` of the
stable coordinate of the transition `flowTransition (-∇f) h (-t) z`, read in the extended chart at
`z`, is the span of the tangent cone of the unstable set of `c` at `z`. -/
theorem ker_fderiv_readStable_flowTransition_extChartAt_symm
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hU : B.UnstableSetOnFactor r₁)
    (hU' : ∀ y ∈ closedBall (0 : B.unstable) r₁,
      B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c)
    {y₀ : B.unstable} (hy₀ : ‖y₀‖ < r₁) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (fderiv ℝ (fun x ↦ B.readStable
      (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z ((extChartAt 𝓘(ℝ, E) z).symm x)))
      (extChartAt 𝓘(ℝ, E) z z)).ker =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet c) z) := by
  have hsurj := B.surjective_fderiv_readStable_flowTransition_extChartAt_symm hread hU hU' hy₀ hz h
  have hzero := B.readStable_flowTransition_extChartAt_symm_eventuallyEq hread hU hU' hy₀ hz h
  have hy₀t : B.addL (0, y₀) ∈ B.q.target :=
    B.addL_zero_left_mem_target hread hy₀.le
  refine (span_mtangentConeAt_eq_ker_of_eventuallyEq
    (B.hasStrictFDerivAt_readStable_flowTransition_extChartAt_symm hy₀t hz h) hsurj
    (ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range _) ?_).symm
  rwa [preimage_singleton, B.readStable_flowTransition_extChartAt_symm_self hy₀t hz h]

/-- **The kernel of the derivative of the carried unstable coordinate is the tangent space of the
stable set.** Let the box chart `B` read its box of radius `r₁` inside its chart, let the points
of that box whose reading lies in the stable set of `c` be those on the stable factor
(`NegGradientBoxChart.StableSetOnFactor`), and let the points of the stable factor of that box lie
in the stable set. Let the negative gradient flow carry `z` at time `t` to `B.read (x₀, 0)`, with
`‖x₀‖ < r₁`. For every `h : M → ℝ`, the kernel of the derivative at the point of `z` of the
unstable coordinate of the transition `flowTransition (-∇f) h t z`, read in the extended chart at
`z`, is the span of the tangent cone of the stable set of `c` at `z`. -/
theorem ker_fderiv_readUnstable_flowTransition_extChartAt_symm
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hS : B.StableSetOnFactor r₁)
    (hS' : ∀ x ∈ closedBall (0 : B.stable) r₁,
      B.read (x, 0) ∈ (negGradientFlow g hf).stableSet c)
    {x₀ : B.stable} (hx₀ : ‖x₀‖ < r₁) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf (-t) (B.read (x₀, 0)) = z) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (fderiv ℝ (fun x ↦ B.readUnstable
      (flowTransition (-mgradient 𝓘(ℝ, E) f) h t z ((extChartAt 𝓘(ℝ, E) z).symm x)))
      (extChartAt 𝓘(ℝ, E) z z)).ker =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet c) z) := by
  have hsurj :=
    B.surjective_fderiv_readUnstable_flowTransition_extChartAt_symm hread hS hS' hx₀ hz h
  have hzero := B.readUnstable_flowTransition_extChartAt_symm_eventuallyEq hread hS hS' hx₀ hz h
  have hx₀t : B.addL (x₀, 0) ∈ B.q.target :=
    B.addL_zero_right_mem_target hread hx₀.le
  refine (span_mtangentConeAt_eq_ker_of_eventuallyEq
    (B.hasStrictFDerivAt_readUnstable_flowTransition_extChartAt_symm hx₀t hz h) hsurj
    (ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range _) ?_).symm
  rwa [preimage_singleton, B.readUnstable_flowTransition_extChartAt_symm_self hx₀t hz h]

end NegGradientBoxChart

end SymplecticGeometry

end
