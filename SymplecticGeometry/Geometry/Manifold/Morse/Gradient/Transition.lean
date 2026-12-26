/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
public import TauCeti.Geometry.Manifold.Flow.HittingTime
import SymplecticGeometry.Geometry.Manifold.Flow.Transition
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field

/-!
# Transitions of the negative gradient flow

Let `f` be a `C²` function on a compact manifold with a Riemannian metric `g`, and let
`φ = SymplecticGeometry.negGradientFlow g hf` be its negative gradient flow. For a function
`h : M → ℝ`, a time `t` and a base point `z`, Tau Ceti's transition
`TauCeti.flowTransition (-∇f) h t z` flows each point `y` along `φ` for the time
`TauCeti.flowHittingTime (-∇f) h t z y`: where the level of `h` through `φ t z` is transverse to
the flow, this is, near `z`, the time at which `y` reaches that level, and otherwise it is `t`.
The first section of this file collects what follows from the fact that transitions flow each
point along its own orbit of `φ`, with no hypothesis on `h`; the second, what follows where `h`
defines a section transverse to the flow.

Since `TauCeti.flowOf (-∇f)` is `φ` (`SymplecticGeometry.flowOf_neg_mgradient_eq_negGradientFlow`),
a transition sends each point to a point of its orbit, keeps each point in, and out of, every set
that `φ` leaves invariant, and sends its base point `z` to `φ t z`. Since `-∇f` is a complete
`C¹` vector field, the transition is continuous at `z` (`TauCeti.continuousAt_flowTransition`).

A section through a point `x` is a level of a function `h : M → ℝ`, `C¹` at `x`, along which
the orbit of `x` moves with nonzero speed: `deriv (fun s ↦ h (φ s x)) 0 ≠ 0`. If `φ t z = w`,
`h₁` is a section through `z` and `h₂` one through `w`, the transition
`TauCeti.flowTransition (-∇f) h₂ t z` and the reverse transition
`TauCeti.flowTransition (-∇f) h₁ (-t) w` are `C¹` near their base points, land in the two
sections, and are inverse to each other on them. This is `TauCeti.contMDiffAt_one_flowTransition`,
spread from the base point to its neighbours, with
`TauCeti.eventually_flowTransition_neg_flowTransition` and
`TauCeti.eventually_flowTransition_flowTransition_neg`. A level of `f` is a section at each of
its points that is not critical (`SymplecticGeometry.deriv_self_comp_negGradientFlow_ne_zero`), so
the same holds for the two legs from a section through such a level to a second section. These
maps depend only on `f`, the metric, the base points and the functions `h₁`, `h₂`; they carry
chains of broken trajectories from one box to the next.

## Main results

* `SymplecticGeometry.flowTransition_neg_mgradient_mem_iff`: a transition of the negative gradient
  flow keeps each point in, and out of, every set that the flow leaves invariant.
* `SymplecticGeometry.flowTransition_neg_mgradient_mem_orbit`: a transition of the negative
  gradient flow sends each point to a point of its orbit.
* `SymplecticGeometry.flowTransition_neg_mgradient_self_of_negGradientFlow_eq`: it sends its base
  point to the point that the flow carries it to.
* `SymplecticGeometry.tendsto_flowTransition_neg_mgradient`: it is continuous at its base point.
* `SymplecticGeometry.eventually_flowTransition_neg_mgradient`: the transition between two
  transverse sections on one orbit, and its reverse, are `C¹` near the base points, land in the
  sections, and are inverse to each other on them.
* `SymplecticGeometry.eventually_flowTransition_neg_mgradient_mem_level`: near `x`, the transition
  to a level through `φ t₁ x` that is not critical lands on that level and on the orbit of the
  point it moves.
* `SymplecticGeometry.eventually_eq_flowTransition_neg_mgradient_and_mem_extChartAt_source`: for
  points `p q` on a transverse section through `o` that tend to `o` along a filter, the reverse
  transition carries their transitions to a regular level back to them, and these transitions
  lie in the source of the extended chart at their base point.
* `SymplecticGeometry.eventually_flowTransition_neg_mgradient_level`: the four conclusions of
  `SymplecticGeometry.eventually_flowTransition_neg_mgradient`, for the two legs from a transverse
  section through a level to a second transverse section.
* `SymplecticGeometry.eventually_flowTransition_neg_mgradient_level_of_apply_eq`: for a section
  `h` through `φ T x` and its pullback `h ∘ φ T` through `x`, for the points `y` near `x` that
  `φ T` carries into the level of `h`, the two transitions through the level `{f = f (φ t₁ x)}`
  carry the transition of `y` to that level back to `y` and on to `φ T y`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3, §1
  (transversal sections and flow boxes).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

section Orbits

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
end Orbits

section Sections

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **Transitions of the negative gradient flow between two transverse sections.** Let the
negative gradient flow carry `z` to `w` at time `t`, and let `h₁`, `h₂ : M → ℝ` be `C¹` at `z`
and at `w`, with the orbits through `z` and `w` moving them with nonzero speed there. Then:
* near `z`, the transition `flowTransition (-∇f) h₂ t z` is `C¹` and lands in the level of `h₂`
  through `w`;
* near `w`, the reverse transition `flowTransition (-∇f) h₁ (-t) w` is `C¹` and lands in the
  level of `h₁` through `z`;
* on the level of `h₁` through `z`, near `z`, the reverse transition undoes the transition;
* on the level of `h₂` through `w`, near `w`, the transition undoes the reverse transition. -/
theorem eventually_flowTransition_neg_mgradient (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {h₁ h₂ : M → ℝ} {t : ℝ} {z w : M} (hw : negGradientFlow g hf t z = w)
    (hh₁ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 h₁ z)
    (hh₁v : deriv (fun s ↦ h₁ (negGradientFlow g hf s z)) 0 ≠ 0)
    (hh₂ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 h₂ w)
    (hh₂v : deriv (fun s ↦ h₂ (negGradientFlow g hf s w)) 0 ≠ 0) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1
        (flowTransition (-mgradient 𝓘(ℝ, E) f) h₂ t z) y ∧
      h₂ (flowTransition (-mgradient 𝓘(ℝ, E) f) h₂ t z y) = h₂ w) ∧
    (∀ᶠ y in 𝓝 w, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1
        (flowTransition (-mgradient 𝓘(ℝ, E) f) h₁ (-t) w) y ∧
      h₁ (flowTransition (-mgradient 𝓘(ℝ, E) f) h₁ (-t) w y) = h₁ z) ∧
    (∀ᶠ y in 𝓝 z, h₁ y = h₁ z → flowTransition (-mgradient 𝓘(ℝ, E) f) h₁ (-t) w
        (flowTransition (-mgradient 𝓘(ℝ, E) f) h₂ t z y) = y) ∧
    (∀ᶠ y in 𝓝 w, h₂ y = h₂ w → flowTransition (-mgradient 𝓘(ℝ, E) f) h₂ t z
        (flowTransition (-mgradient 𝓘(ℝ, E) f) h₁ (-t) w y) = y) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The speeds along the orbits are the derivatives of `h₁`, `h₂` along the field.
  have h₁v : mvfderiv 𝓘(ℝ, E) h₁ z (-mgradient 𝓘(ℝ, E) f z) ≠ 0 := by
    rwa [mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow g hf
      (hh₁.mdifferentiableAt one_ne_zero)]
  have h₂v : mvfderiv 𝓘(ℝ, E) h₂ w (-mgradient 𝓘(ℝ, E) f w) ≠ 0 := by
    rwa [mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow g hf
      (hh₂.mdifferentiableAt one_ne_zero)]
  set v := -mgradient 𝓘(ℝ, E) f
  have hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    contMDiff_neg_mgradient_one hf
  have hc := isCompleteVectorField_of_compactSpace hv
  have hΦ : flowOf v = ⇑(negGradientFlow g hf) := flowOf_neg_mgradient_eq_negGradientFlow g hf
  have hT : (t, z) ∈ flowDomain v := hc.mem_flowDomain t z
  have hT' : (-t, w) ∈ flowDomain v := hc.mem_flowDomain (-t) w
  have hq : flowOf v t z = w := by rw [hΦ, hw]
  have hq' : flowOf v (-t) w = z := by
    rw [hΦ, ← hw, Flow.map_neg_apply_map]
  refine ⟨?_, ?_, eventually_flowTransition_neg_flowTransition hv hT hq hh₁ h₁v,
    eventually_flowTransition_flowTransition_neg hv hT hq hh₂ h₂v⟩
  · filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
        (contMDiffAt_one_flowTransition (g := h₂) hv hT),
      eventually_flowHittingTime hv hT (hq ▸ hh₂) (hq ▸ h₂v)] with y hy hy'
    rw [flowTransition_apply, ← hq]
    exact ⟨hy, hy'.2⟩
  · filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
        (contMDiffAt_one_flowTransition (g := h₁) hv hT'),
      eventually_flowHittingTime hv hT' (hq' ▸ hh₁) (hq' ▸ h₁v)] with y hy hy'
    rw [flowTransition_apply, ← hq']
    exact ⟨hy, hy'.2⟩

/-- **The transition to a regular level.** Let `z = φ t₁ x` not be a critical point of `f`. Then
for every `y` near `x`, the transition `flowTransition (-∇f) f t₁ x y` lies on the level
`{f = f z}` and on the orbit of `y`. -/
theorem eventually_flowTransition_neg_mgradient_mem_level (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (t₁ : ℝ) {x : M} (hz : negGradientFlow g hf t₁ x ∉ criticalPoints 𝓘(ℝ, E) f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ y in 𝓝 x, f (flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ x y) =
        f (negGradientFlow g hf t₁ x) ∧
      flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ x y ∈ (negGradientFlow g hf).orbit y := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- `x` is not critical either, since the flow fixes the critical points.
  have hx : x ∉ criticalPoints 𝓘(ℝ, E) f := fun hx ↦ hz (by rwa [negGradientFlow_eq_self g hf hx])
  have hfC : ∀ y, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 f y := fun _ ↦ (hf.of_le one_le_two).contMDiffAt
  filter_upwards [(eventually_flowTransition_neg_mgradient g hf rfl (hfC x)
    (deriv_self_comp_negGradientFlow_ne_zero g hf hx) (hfC _)
    (deriv_self_comp_negGradientFlow_ne_zero g hf hz)).1] with y hy
  exact ⟨hy.2, flowTransition_neg_mgradient_mem_orbit g hf f t₁ x y⟩

/-- **Back from a regular level to a transverse section, along a family of points.** Let
`p : Q → M` tend to `o` along a filter `l`, let `σ : M → ℝ` be `C¹` at `o`, with the orbit of `o`
moving it with nonzero speed, and let `φ t o` not be a critical point of `f`. Let `R q` be the
transition `flowTransition (-∇f) f t o (p q)` of `p q` to the level through `φ t o`, and let `p q`
lie on the level of `σ` through `o`, eventually along `l`. Then eventually along `l`:
* the reverse transition `flowTransition (-∇f) σ (-t) (φ t o)` carries `R q` back to `p q`;
* `R q` lies in the source of the extended chart at `φ t o`. -/
theorem eventually_eq_flowTransition_neg_mgradient_and_mem_extChartAt_source
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {Q : Type*} {l : Filter Q} {p R : Q → M}
    {σ : M → ℝ} {t : ℝ} {o : M} (hp : Tendsto p l (𝓝 o))
    (hσ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σ o)
    (hσv : deriv (fun s ↦ σ (negGradientFlow g hf s o)) 0 ≠ 0)
    (hz : negGradientFlow g hf t o ∉ criticalPoints 𝓘(ℝ, E) f)
    (hR : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ᶠ q in l, R q = flowTransition (-mgradient 𝓘(ℝ, E) f) f t o (p q))
    (hpσ : ∀ᶠ q in l, σ (p q) = σ o) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ q in l, p q = flowTransition (-mgradient 𝓘(ℝ, E) f) σ (-t)
        (negGradientFlow g hf t o) (R q) ∧
      R q ∈ (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t o)).source := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- Near `o`, the reverse transition to the section `σ` undoes the transition to the level on
  -- the level of `σ`, and the transition to the level lands in the source of the chart.
  have hback := (eventually_flowTransition_neg_mgradient g hf (h₁ := σ) (h₂ := f) rfl hσ hσv
    (hf.of_le one_le_two).contMDiffAt (deriv_self_comp_negGradientFlow_ne_zero g hf hz)).2.2.1
  have hsrc := (tendsto_flowTransition_neg_mgradient g hf f (τ := t) (z := o) rfl).eventually
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (negGradientFlow g hf t o))
  filter_upwards [hR, hpσ, hp.eventually hback, hp.eventually hsrc] with q hRq hσq hb hs
  rw [hRq]
  exact ⟨(hb hσq).symm, hs⟩

/-- **From a transverse section through a level to a second transverse section.** Let `z` be a
point on the level of a function `h₁`, `C¹` at `z`, along which the orbit of `z` moves with
nonzero speed, so that `z` is not a critical point of `f`; let `z₁ = φ t₁ z` be its point at
time `t₁`, on the level `{f = f z₁}`, and `z₂ = φ t₂ z₁` a point on the level of a function `h₂`,
`C¹` at `z₂`, along which the orbit of `z₂` moves with nonzero speed. Then the transition
`flowTransition (-∇f) f t₁ z` from the first section to the level and its reverse
`flowTransition (-∇f) h₁ (-t₁) z₁`, and the transition `flowTransition (-∇f) h₂ t₂ z₁` from the
level to the second section and its reverse `flowTransition (-∇f) f (-t₂) z₂`, satisfy the four
conclusions of `SymplecticGeometry.eventually_flowTransition_neg_mgradient`: each is `C¹` near its
base point and lands in its target, and each undoes the other on the sections. -/
theorem eventually_flowTransition_neg_mgradient_level (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {h₁ h₂ : M → ℝ} {t₁ t₂ : ℝ} {z z₁ z₂ : M}
    (hz₁ : negGradientFlow g hf t₁ z = z₁) (hz₂ : negGradientFlow g hf t₂ z₁ = z₂)
    (hh₁ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 h₁ z)
    (hh₁v : deriv (fun s ↦ h₁ (negGradientFlow g hf s z)) 0 ≠ 0)
    (hh₂ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 h₂ z₂)
    (hh₂v : deriv (fun s ↦ h₂ (negGradientFlow g hf s z₂)) 0 ≠ 0) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ((∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1
        (flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ z) y ∧
      f (flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ z y) = f z₁) ∧
    (∀ᶠ y in 𝓝 z₁, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1
        (flowTransition (-mgradient 𝓘(ℝ, E) f) h₁ (-t₁) z₁) y ∧
      h₁ (flowTransition (-mgradient 𝓘(ℝ, E) f) h₁ (-t₁) z₁ y) = h₁ z) ∧
    (∀ᶠ y in 𝓝 z, h₁ y = h₁ z → flowTransition (-mgradient 𝓘(ℝ, E) f) h₁ (-t₁) z₁
        (flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ z y) = y) ∧
    (∀ᶠ y in 𝓝 z₁, f y = f z₁ → flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ z
        (flowTransition (-mgradient 𝓘(ℝ, E) f) h₁ (-t₁) z₁ y) = y)) ∧
    ((∀ᶠ y in 𝓝 z₁, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1
        (flowTransition (-mgradient 𝓘(ℝ, E) f) h₂ t₂ z₁) y ∧
      h₂ (flowTransition (-mgradient 𝓘(ℝ, E) f) h₂ t₂ z₁ y) = h₂ z₂) ∧
    (∀ᶠ y in 𝓝 z₂, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1
        (flowTransition (-mgradient 𝓘(ℝ, E) f) f (-t₂) z₂) y ∧
      f (flowTransition (-mgradient 𝓘(ℝ, E) f) f (-t₂) z₂ y) = f z₁) ∧
    (∀ᶠ y in 𝓝 z₁, f y = f z₁ → flowTransition (-mgradient 𝓘(ℝ, E) f) f (-t₂) z₂
        (flowTransition (-mgradient 𝓘(ℝ, E) f) h₂ t₂ z₁ y) = y) ∧
    (∀ᶠ y in 𝓝 z₂, h₂ y = h₂ z₂ → flowTransition (-mgradient 𝓘(ℝ, E) f) h₂ t₂ z₁
        (flowTransition (-mgradient 𝓘(ℝ, E) f) f (-t₂) z₂ y) = y)) := by
  -- `z` is not critical, since the flow fixes the critical points and `h₁` moves along the orbit.
  have hz : z ∉ criticalPoints 𝓘(ℝ, E) f := fun hz ↦ hh₁v <| by
    simp only [negGradientFlow_eq_self g hf hz, deriv_const]
  -- The level is a section at `z₁`, which is not critical since `z` is not.
  have hz₁c : z₁ ∉ criticalPoints 𝓘(ℝ, E) f :=
    hz₁ ▸ negGradientFlow_notMem_criticalPoints g hf hz t₁
  have hfz₁ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 f z₁ := (hf.of_le one_le_two).contMDiffAt
  have hfv := deriv_self_comp_negGradientFlow_ne_zero g hf hz₁c
  exact ⟨eventually_flowTransition_neg_mgradient g hf hz₁ hh₁ hh₁v hfz₁ hfv,
    eventually_flowTransition_neg_mgradient g hf hz₂ hfz₁ hfv hh₂ hh₂v⟩

/-- **From an exit hypersurface through a level to an entrance section, at a point that the time
map carries into the section.** Let `h` be `C¹` at `φ T x`, with the orbit of `φ T x` moving it
with nonzero speed, and `z = φ t₁ x`. The pullback `h ∘ φ T` is then a section through `x`. For
every `y` near `x` with `h (φ T y) = h (φ T x)`, the transition
`R = flowTransition (-∇f) f t₁ x y` to the level through `z`:
* is carried back to `y` by the reverse transition `flowTransition (-∇f) (h ∘ φ T) (-t₁) z`;
* is carried to `φ T y` by the transition `flowTransition (-∇f) h (T - t₁) z` to the level of `h`.

That `R` lies on the level and on the orbit of `y` is
`SymplecticGeometry.eventually_flowTransition_neg_mgradient_mem_level`.

See `SymplecticGeometry.eventually_flowTransition_neg_mgradient_level`,
`TauCeti.flowTransition_comp_eventuallyEq` and `TauCeti.eventually_flowTransition_eq_flowOf`. -/
theorem eventually_flowTransition_neg_mgradient_level_of_apply_eq
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {h : M → ℝ} (t₁ : ℝ) {T : ℝ} {x : M}
    (hh : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 h (negGradientFlow g hf T x))
    (hhv : deriv (fun s ↦ h (negGradientFlow g hf s (negGradientFlow g hf T x))) 0 ≠ 0) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ y in 𝓝 x, h (negGradientFlow g hf T y) = h (negGradientFlow g hf T x) →
      y = flowTransition (-mgradient 𝓘(ℝ, E) f) (fun y ↦ h (negGradientFlow g hf T y)) (-t₁)
        (negGradientFlow g hf t₁ x) (flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ x y) ∧
      negGradientFlow g hf T y = flowTransition (-mgradient 𝓘(ℝ, E) f) h (T - t₁)
        (negGradientFlow g hf t₁ x) (flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ x y) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The pullback of `h` by the time-`T` map is a section through `x`.
  have hhx : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ h (negGradientFlow g hf T y)) x :=
    hh.comp x (contMDiff_negGradientFlow_apply g hf le_rfl hf T).contMDiffAt
  have hhxv : deriv (fun s ↦ h (negGradientFlow g hf T (negGradientFlow g hf s x))) 0 ≠ 0 := by
    simpa only [(negGradientFlow g hf).apply_comm T] using hhv
  have hz₂ : negGradientFlow g hf (T - t₁) (negGradientFlow g hf t₁ x) =
      negGradientFlow g hf T x := by
    rw [← Flow.map_add, sub_add_cancel]
  obtain ⟨⟨-, -, hC, -⟩, -⟩ :=
    eventually_flowTransition_neg_mgradient_level g hf rfl hz₂ hhx hhxv hh hhv
  -- The two legs compose to the transition to the section `h` at time `T`, which is the time-`T`
  -- map on the points that the time-`T` map carries into that section.
  have hv := contMDiff_neg_mgradient_one hf
  have hc := isCompleteVectorField_of_compactSpace hv
  have hΦ : flowOf (-mgradient 𝓘(ℝ, E) f) = ⇑(negGradientFlow g hf) :=
    flowOf_neg_mgradient_eq_negGradientFlow g hf
  have hgv : mvfderiv 𝓘(ℝ, E) h (negGradientFlow g hf T x)
      (-mgradient 𝓘(ℝ, E) f (negGradientFlow g hf T x)) ≠ 0 := by
    rwa [mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow g hf
      (hh.mdifferentiableAt one_ne_zero)]
  have hcomp := flowTransition_comp_eventuallyEq (g := f) hv (hc.mem_flowDomain t₁ x)
    (by rw [hΦ]) (hc.mem_flowDomain (T - t₁) _) (by rw [hΦ, hz₂]) hh hgv
  rw [add_sub_cancel] at hcomp
  have hT := eventually_flowTransition_eq_flowOf (v := -mgradient 𝓘(ℝ, E) f) (g := h) (T := T)
    (p := x)
  filter_upwards [hC, hcomp, hT] with y hyC hycomp hyT hy
  refine ⟨(hyC hy).symm, ?_⟩
  rw [← Function.comp_apply (f := flowTransition _ h _ _), hycomp,
    hyT (by rw [hΦ]; exact hy), hΦ]

end Sections

end SymplecticGeometry

end
