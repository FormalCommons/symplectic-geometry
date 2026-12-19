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

It also records that, as functions, the time-`t` diffeomorphisms of these flows are their
time-`t` maps, and that the flow of an adapted pseudo-gradient is the maximal flow `flowOf X`, so
that results about `flowOf`, such as the smoothness in a parameter of
`SymplecticGeometry.Geometry.Manifold.Flow.Parametric.Basic`, apply to it. The library's
`SymplecticGeometry.IsWeinsteinStructure.flowOf_eq_flow` is the same rewrite for Weinstein
structures.

Finally, it records facts about the orbits of regular points. Near a regular point `x`, `f` strictly
decreases along the orbit of every point near `x`, since it drops by time `1` along the orbit of
`x` and so, by continuity, along the nearby orbits, which are therefore not rest points; hence
those orbits cross each level at most once. Along the orbit of a regular point that starts above a
level `c₁` and ends below a level `c₂ > c₁`, `f` takes a value of `(c₁, c₂)`, by intermediate
values, at a point that the orbit passes only once. The global counterparts, for the orbits
that meet a regular level, are in
`SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.RegularLevel`.

## Main declarations

* `TauCeti.IsAdaptedPseudoGradient.flow_eq_globalFlow` and
  `TauCeti.IsBottAdaptedPseudoGradient.flow_eq_globalFlow`: `hX.flow = globalFlow X _ _`.
* `TauCeti.IsAdaptedPseudoGradient.flowOf_eq_flow`: `flowOf X = ⇑hX.flow`.
* `TauCeti.IsBottAdaptedPseudoGradient.coe_flowDiffeomorph` and
  `TauCeti.IsAdaptedPseudoGradient.coe_flowDiffeomorph`: `⇑(hX.flowDiffeomorph t) = hX.flow t`.
* `TauCeti.IsAdaptedPseudoGradient.eventually_strictAnti_flow_of_mfderiv_ne_zero`: `f` strictly
  decreases along the orbits of the points near a regular point.
* `TauCeti.IsAdaptedPseudoGradient.eventually_subsingleton_setOfPred_apply_flow_eq`: those orbits
  meet each level at most once.
* `TauCeti.IsAdaptedPseudoGradient.exists_mem_Icc_apply_flowOf_mem_Ioo`: such an orbit meets the
  slab `f⁻¹(c₁, c₂)` at a point that it passes only once.
-/

public section

open Filter Set Topology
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

/-- As a function, the time-`t` diffeomorphism of the flow of a pseudo-gradient adapted to `f` in
the Morse–Bott sense is the time-`t` map of the flow. -/
theorem IsBottAdaptedPseudoGradient.coe_flowDiffeomorph {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsBottAdaptedPseudoGradient f X) (t : ℝ) :
    ⇑(hX.flowDiffeomorph t) = hX.flow t :=
  funext (hX.flowDiffeomorph_apply t)

/-- As a function, the time-`t` diffeomorphism of the flow of an adapted pseudo-gradient is the
time-`t` map of the flow. -/
theorem IsAdaptedPseudoGradient.coe_flowDiffeomorph {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X) (t : ℝ) :
    ⇑(hX.flowDiffeomorph t) = hX.flow t :=
  funext (hX.flowDiffeomorph_apply t)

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

/-- **An orbit from above `c₁` to below `c₂` crosses the slab `f⁻¹(c₁, c₂)`.** If `x` is a regular
point of `f`, `c₁ < c₂`, `T > 0`, `c₁ < f x` and `f (flowOf X₀ T x) < c₂`, then the orbit of `x`
meets the slab `f⁻¹(c₁, c₂)` at a time `σ₀ ∈ [0, T]`, and passes through that point only at `σ₀`. -/
theorem IsAdaptedPseudoGradient.exists_mem_Icc_apply_flowOf_mem_Ioo
    {f : M → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX₀ : IsAdaptedPseudoGradient f X₀)
    {c₁ c₂ T : ℝ} (hc : c₁ < c₂)
    (hT : 0 < T) {x : M} (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) (hx₁ : c₁ < f x)
    (hx₂ : f (flowOf X₀ T x) < c₂) :
    ∃ σ₀ ∈ Icc 0 T, f (flowOf X₀ σ₀ x) ∈ Ioo c₁ c₂ ∧
      ∀ u ∈ Icc 0 T, flowOf X₀ u x = flowOf X₀ σ₀ x → u = σ₀ := by
  rw [hX₀.flowOf_eq_flow] at hx₂ ⊢
  set g : ℝ → ℝ := fun t ↦ f (hX₀.flow t x)
  have hanti : StrictAnti g := hX₀.strictAnti_flow_of_mfderiv_ne_zero hx
  have hg0 : g 0 = f x := by simp [g]
  have hg : Continuous g :=
    hX₀.mdifferentiable.continuous.comp
      (hX₀.contMDiff_flow_uncurry.continuous.comp (continuous_id.prodMk continuous_const))
  have hgT : g T < g 0 := hanti hT
  -- A value of `(c₁, c₂)` between `g T` and `g 0`.
  have hlt : max c₁ (g T) < min c₂ (g 0) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hc, hg0 ▸ hx₁⟩, hx₂, hgT⟩
  obtain ⟨v, hv₁, hv₂⟩ := exists_between hlt
  obtain ⟨σ₀, hσ₀, hgσ₀⟩ := intermediate_value_Icc' hT.le hg.continuousOn
    ⟨(le_max_right _ _).trans hv₁.le, hv₂.le.trans (min_le_right _ _)⟩
  refine ⟨σ₀, hσ₀, ?_, fun u _ hu ↦ hanti.injective (congrArg f hu)⟩
  -- The goal is about `f (hX₀.flow σ₀ x)`, which is `g σ₀` by the definition of `g`.
  change g σ₀ ∈ Ioo c₁ c₂
  rw [hgσ₀]
  exact ⟨(le_max_left _ _).trans_lt hv₁, hv₂.trans_le (min_le_left _ _)⟩

end TauCeti

end
