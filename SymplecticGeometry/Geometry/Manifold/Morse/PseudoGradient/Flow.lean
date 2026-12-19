/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Flow
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow

/-!
# The flow of an adapted pseudo-gradient is its global and its maximal flow

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.flow` is the flow of an adapted pseudo-gradient `X` on
a compact manifold, built from the maximal integral curves of `X`, and
`TauCeti.IsBottAdaptedPseudoGradient.flow` is its Morse–Bott counterpart. This file records that
each is the global flow `globalFlow X` of its field, so that results stated for `globalFlow`, such
as `TauCeti.stableSet_globalFlow_eq_of_eqOn`, apply to it. Tau Ceti defines `flow` as that global
flow, but the definition is not exposed to `module` files, so the equality is proved pointwise
from `flow_apply` and `globalFlow_apply`.

It also records that the flow of an adapted pseudo-gradient is the maximal flow `flowOf X`, so
that results about `flowOf`, such as the smoothness in a parameter of
`SymplecticGeometry.Geometry.Manifold.Flow.Parametric.Basic`, apply to it. The library's
`SymplecticGeometry.IsWeinsteinStructure.flowOf_eq_flow` is the same rewrite for Weinstein
structures.

Finally, it records two facts about the orbits near a regular point `x` of `f`: `f` strictly
decreases along the orbit of every point near `x`, since it drops by time `1` along the orbit of
`x` and so, by continuity, along the nearby orbits, which are therefore not rest points; hence
those orbits cross each level at most once.

## Main declarations

* `TauCeti.IsAdaptedPseudoGradient.flow_eq_globalFlow` and
  `TauCeti.IsBottAdaptedPseudoGradient.flow_eq_globalFlow`: `hX.flow = globalFlow X _ _`.
* `TauCeti.IsAdaptedPseudoGradient.flowOf_eq_flow`: `flowOf X = ⇑hX.flow`.
* `TauCeti.IsAdaptedPseudoGradient.eventually_strictAnti_flow_of_mfderiv_ne_zero`: `f` strictly
  decreases along the orbits of the points near a regular point.
* `TauCeti.IsAdaptedPseudoGradient.eventually_subsingleton_setOfPred_apply_flow_eq`: those orbits
  meet each level at most once.
-/

public section

open Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- The flow of a pseudo-gradient adapted to `f` in the Morse–Bott sense, on a compact manifold, is
the global flow of its field. -/
theorem IsBottAdaptedPseudoGradient.flow_eq_globalFlow {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsBottAdaptedPseudoGradient f X) :
    hX.flow = globalFlow X (hX.contMDiff.of_le (by simp)) hX.isCompleteVectorField :=
  Flow.ext fun t y ↦ by rw [hX.flow_apply, globalFlow_apply]

/-- The flow of an adapted pseudo-gradient on a compact manifold is the global flow of its
field. -/
theorem IsAdaptedPseudoGradient.flow_eq_globalFlow {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X) :
    hX.flow = globalFlow X (hX.contMDiff.of_le (by simp)) hX.isCompleteVectorField :=
  Flow.ext fun t y ↦ by rw [hX.flow_apply, globalFlow_apply]

/-- The maximal flow `flowOf X` of an adapted pseudo-gradient `X` on a compact manifold is its
flow `hX.flow`. -/
theorem IsAdaptedPseudoGradient.flowOf_eq_flow {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X) :
    flowOf X = ⇑hX.flow := by
  funext t x
  rw [hX.flow_apply, flowOf_apply]

/-- **Orbits near a regular point are strictly descending.** If `x` is a regular point of `f`, then
`f` strictly decreases along the orbit of every point near `x`. -/
theorem IsAdaptedPseudoGradient.eventually_strictAnti_flow_of_mfderiv_ne_zero {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X) {x : M}
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, StrictAnti fun t ↦ f (hX.flow t y) := by
  -- `f` drops along the orbit of `x` by time `1`, hence along that of each nearby `y`, which is
  -- therefore not a rest point, so not a critical point.
  have h1 : f (hX.flow 1 x) < f x := by
    simpa using hX.strictAnti_flow_of_mfderiv_ne_zero hx one_pos
  have hcont : Continuous fun y ↦ f (hX.flow 1 y) - f y :=
    (hX.mdifferentiable.continuous.comp (hX.contMDiff_flow_apply 1).continuous).sub
      hX.mdifferentiable.continuous
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds (sub_neg.2 h1))] with y hy
  refine hX.strictAnti_flow_of_mfderiv_ne_zero fun hy0 ↦ ?_
  rw [hX.flow_apply_of_mfderiv_eq_zero hy0, sub_self] at hy
  exact hy.false

/-- **Orbits near a regular point cross each level at most once.** If `x` is a regular point of
`f`, then the orbit of every point near `x` meets the level `{f = c}` at most once. -/
theorem IsAdaptedPseudoGradient.eventually_subsingleton_setOfPred_apply_flow_eq {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X) {x : M}
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) (c : ℝ) :
    ∀ᶠ y in 𝓝 x, {t | f (hX.flow t y) = c}.Subsingleton :=
  (hX.eventually_strictAnti_flow_of_mfderiv_ne_zero hx).mono fun _ hy _ hs _ ht ↦
    hy.injective (hs.trans ht.symm)

end TauCeti

end
