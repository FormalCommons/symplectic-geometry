/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
public import TauCeti.Geometry.Manifold.RegularValue
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Following the orbits of an adapted pseudo-gradient to a regular level

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold `M`, and `a` a
regular value of `f`. The orbits that meet the level `{f = a}` form the set
`O a = {x | ∃ t, f (hX.flow t x) = a}`, which the flow preserves
(`Flow.isInvariant_setOf_exists_apply_eq`). Along such an orbit `f` strictly decreases, so the
orbit meets the level exactly once, at its level point `hX.levelPoint a x`
(`TauCeti.IsAdaptedPseudoGradient.levelPoint`). This file shows that `x ↦ hX.levelPoint a x` is a
retraction of `O a` onto the level that is constant along the orbits, and as regular as `f` on the
open set `O a`. Functions on the level are thus carried along the orbits to `O a`, as in Milnor's
construction of a function constant along the trajectories through a band (Milnor, §4).

Since the level is crossed downwards, the openness of `O a` is the library's
`TauCeti.isOpen_setOf_exists_flow_apply_eq` for the function `-f`, and the smoothness of the level
point is `TauCeti.contMDiffOn_flow_levelCrossingTime`. An adapted pseudo-gradient only makes `f`
differentiable, so the smoothness statements take the smoothness of `f` as a hypothesis.

Points of the band `{a ≤ f ≤ b}` whose orbits do not meet the lower level converge to a critical
point strictly inside the band, when `a` and `b` are regular values.

## Main results

All in the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `strictAnti_flow_of_isRegularValue`: `f` strictly decreases along an orbit that meets a regular
  level.
* `isOpen_setOf_exists_apply_flow_eq`: the orbits that meet a regular level form an open set.
* `levelPoint_flow_of_isRegularValue`, `levelPoint_of_apply_eq`: the level point is constant along
  these orbits, and fixes the points of the level.
* `continuousOn_levelPoint`, `contMDiffOn_levelPoint`: it is continuous on `O a`, and `C^n` there
  when `f` is.
* `mvfderiv_comp_levelPoint_apply_eq_zero`: so a function carried from the level along the orbits
  has derivative zero along `X`.
* `closure_inter_preimage_levelPoint_inter`: the points of `O a` whose level point lies in a
  closed set form a relatively closed subset of `O a`.
* `exists_mem_stableSet_of_notMem_setOf_exists_apply_flow_eq`: a point of the band `{a ≤ f ≤ b}`
  whose orbit misses the level `a` lies on the stable set of a critical point with value in
  `(a, b)`.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §4.
* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3, §1.
-/

public section

open Function Set Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {a : ℝ} {x : M}

/-- **`f` strictly decreases along an orbit that meets a regular level.** The orbit meets the
level at a regular point, so it consists of regular points. -/
theorem strictAnti_flow_of_isRegularValue (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hx : ∃ t, f (hX.flow t x) = a) : StrictAnti fun t ↦ f (hX.flow t x) := by
  obtain ⟨t, ht⟩ := hx
  refine hX.strictAnti_flow_of_mfderiv_ne_zero ?_
  have h := hX.mfderiv_flow_ne_zero (ha.mfderiv_ne_zero ht) (-t)
  rwa [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at h

/-- An orbit meets a regular level at most once. -/
theorem subsingleton_setOf_apply_flow_eq (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (x : M) :
    {t | f (hX.flow t x) = a}.Subsingleton := fun _ hs _ ht ↦
  (hX.strictAnti_flow_of_isRegularValue ha ⟨_, hs⟩).injective (hs.trans ht.symm)

/-- **The orbits that meet a regular level form an open set.** -/
theorem isOpen_setOf_exists_apply_flow_eq (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) :
    IsOpen {x | ∃ t, f (hX.flow t x) = a} := by
  -- The level is crossed downwards, so it is crossed upwards by `-f`.
  have h := isOpen_setOf_exists_flow_apply_eq (g := -f) (c := -a) hX.isMIntegralCurve_flow
    hX.mdifferentiable.continuous.neg fun y hy ↦ by
      have hya : f y = a := neg_injective hy
      refine ⟨(hX.mdifferentiable y).neg, ?_⟩
      simpa using hX.mvfderiv_apply_lt_zero y (ha.mfderiv_ne_zero hya)
  simpa only [Pi.neg_apply, neg_inj] using h

/-- **The level point is constant along an orbit that meets a regular level.** -/
theorem levelPoint_flow_of_isRegularValue (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hx : ∃ t, f (hX.flow t x) = a) (s : ℝ) :
    hX.levelPoint a (hX.flow s x) = hX.levelPoint a x := by
  rw [levelPoint_def, levelPoint_def]
  exact Flow.flow_levelCrossingTime_flow_of_subsingleton
    (hX.subsingleton_setOf_apply_flow_eq ha x) hx s

/-- **A point of a regular level is its own level point.** -/
theorem levelPoint_of_apply_eq (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (hx : f x = a) :
    hX.levelPoint a x = x := by
  rw [levelPoint_def, Flow.levelCrossingTime_eq_zero_of_subsingleton
    (hX.subsingleton_setOf_apply_flow_eq ha x) hx, Flow.map_zero_apply]

/-- **The level point is continuous** on the set of points whose orbits meet a regular level. -/
theorem continuousOn_levelPoint (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) :
    ContinuousOn (hX.levelPoint a) {x | ∃ t, f (hX.flow t x) = a} := by
  have hτ : ContinuousOn (Flow.levelCrossingTime hX.flow f a) {x | ∃ t, f (hX.flow t x) = a} :=
    Flow.continuousOn_levelCrossingTime (Flow.isInvariant_setOf_exists_apply_eq hX.flow f a)
      hX.mdifferentiable.continuous.continuousOn
      (fun _ hx ↦ hX.strictAnti_flow_of_isRegularValue ha hx) fun _ hx ↦ hx
  rw [show hX.levelPoint a = fun y ↦ hX.flow (Flow.levelCrossingTime hX.flow f a y) y from
    funext (hX.levelPoint_def a)]
  exact (hX.flow.continuous continuous_fst continuous_snd).comp_continuousOn
    (hτ.prodMk continuousOn_id)

/-- **The level point is as regular as `f`.** If `f` is `C^n` (`1 ≤ n`), the level point on a
regular level is `C^n` on the open set of points whose orbits meet that level. -/
theorem contMDiffOn_levelPoint {n : ℕ∞} (hn : 1 ≤ n) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n f)
    (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n (hX.levelPoint a) {x | ∃ t, f (hX.flow t x) = a} := by
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hΦ : flowOf X = ⇑hX.flow := by
    funext t y
    rw [flowOf_apply, hX.flow_apply]
  rw [show hX.levelPoint a = fun y ↦ hX.flow (Flow.levelCrossingTime hX.flow f a y) y from
    funext (hX.levelPoint_def a)]
  exact contMDiffOn_flow_levelCrossingTime hn (hX.contMDiff.of_le (by exact_mod_cast le_top))
    hX.isCompleteVectorField hΦ (hX.isOpen_setOf_exists_apply_flow_eq ha)
    (fun y _ ↦ hX.subsingleton_setOf_apply_flow_eq ha y) (fun _ hy ↦ hy) (fun _ _ ↦ hf _)
    fun _ hy ↦ (hX.mvfderiv_apply_lt_zero _
      (ha.mfderiv_ne_zero (Flow.apply_flow_levelCrossingTime hy))).ne

/-- **Functions carried from a regular level are constant along `X`.** Let `f` be `C¹` and `a` a
regular value of `f`. If the orbit of `x` meets the level `{f = a}` and `φ` is differentiable at
the level point of `x`, then `φ ∘ hX.levelPoint a` has derivative zero along `X` at `x`. -/
theorem mvfderiv_comp_levelPoint_apply_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 f) (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hx : ∃ t, f (hX.flow t x) = a) {φ : M → F}
    (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) φ (hX.levelPoint a x)) :
    mvfderiv 𝓘(ℝ, E) (φ ∘ hX.levelPoint a) x (X x) = 0 := by
  have hO := hX.isOpen_setOf_exists_apply_flow_eq ha
  have hπ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.levelPoint a) x :=
    ((hX.contMDiffOn_levelPoint le_rfl hf ha).contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt
      one_ne_zero
  have h := Manifold.hasDerivAt_comp_curve (γ := fun t ↦ hX.flow t x) (t := 0)
    (by rw [Flow.map_zero_apply]; exact hφ.comp x hπ) (hX.isMIntegralCurve_flow x 0)
  have hconst : (φ ∘ hX.levelPoint a) ∘ (fun t ↦ hX.flow t x) = fun _ ↦ φ (hX.levelPoint a x) :=
    funext fun t ↦ congrArg φ (hX.levelPoint_flow_of_isRegularValue ha hx t)
  beta_reduce at h
  rw [hconst, Flow.map_zero_apply] at h
  exact h.unique (hasDerivAt_const _ _)

/-- **Preimages of closed sets under the level point are relatively closed.** For a regular value
`a` and a closed set `D`, the points whose orbits meet the level `{f = a}` at a point of `D` form
a closed subset of the set `O` of points whose orbits meet that level:
`closure (O ∩ π ⁻¹' D) ∩ O = O ∩ π ⁻¹' D`, for the level point `π`. -/
theorem closure_inter_preimage_levelPoint_inter (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    {D : Set M} (hD : IsClosed D) :
    closure ({x | ∃ t, f (hX.flow t x) = a} ∩ hX.levelPoint a ⁻¹' D) ∩
        {x | ∃ t, f (hX.flow t x) = a} =
      {x | ∃ t, f (hX.flow t x) = a} ∩ hX.levelPoint a ⁻¹' D := by
  set O := {x | ∃ t, f (hX.flow t x) = a}
  obtain ⟨u, hu, hDu⟩ := continuousOn_iff_isClosed.1 (hX.continuousOn_levelPoint ha) D hD
  refine Subset.antisymm (fun y ⟨hy, hyO⟩ ↦ ?_) fun y hy ↦ ⟨subset_closure hy, hy.1⟩
  have hsub : O ∩ hX.levelPoint a ⁻¹' D ⊆ u := fun z hz ↦ (hDu ▸ ⟨hz.2, hz.1⟩ : z ∈ u ∩ O).1
  have hyD : y ∈ hX.levelPoint a ⁻¹' D ∩ O := hDu ▸ ⟨hu.closure_subset_iff.2 hsub hy, hyO⟩
  exact ⟨hyD.2, hyD.1⟩

/-- **Points of a band whose orbits miss the lower level.** Let `a` and `b` be regular values of
`f`. A point `x` with `a ≤ f x ≤ b` whose orbit never meets the level `{f = a}` lies on the
stable set of a critical point `r` of `f` with `a < f r < b`. -/
theorem exists_mem_stableSet_of_notMem_setOf_exists_apply_flow_eq {b : ℝ}
    (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b)
    (hx : x ∈ f ⁻¹' Icc a b) (hxO : x ∉ {x | ∃ t, f (hX.flow t x) = a}) :
    ∃ r ∈ criticalPoints 𝓘(ℝ, E) f, f r ∈ Ioo a b ∧ x ∈ hX.flow.stableSet r := by
  obtain ⟨r, hr, hlim⟩ := hX.exists_tendsto_atTop x
  have hcont : Continuous fun t ↦ f (hX.flow t x) :=
    hX.mdifferentiable.continuous.comp (hX.flow.continuous continuous_id continuous_const)
  have hflim : Tendsto (fun t ↦ f (hX.flow t x)) atTop (𝓝 (f r)) :=
    (hX.mdifferentiable.continuous.tendsto r).comp hlim
  -- The orbit stays above the level `a`: otherwise it would cross it, by the intermediate value
  -- theorem, since it starts above it.
  have habove (t : ℝ) : a ≤ f (hX.flow t x) := by
    by_contra! hlt
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hcont.continuousOn
      (show a ∈ uIcc (f (hX.flow 0 x)) (f (hX.flow t x)) by
        rw [Flow.map_zero_apply]; exact Set.mem_uIcc.2 (Or.inr ⟨hlt.le, hx.1⟩))
    exact hxO ⟨s, hs⟩
  have hra : a ≤ f r := ge_of_tendsto' hflim habove
  have hrb : f r ≤ b := le_of_tendsto hflim (eventually_atTop.2 ⟨0, fun t ht ↦ by
    have h := hX.antitone_flow x ht
    beta_reduce at h
    rw [Flow.map_zero_apply] at h
    exact h.trans hx.2⟩)
  have hne (c : ℝ) (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c) : f r ≠ c := fun h ↦
    hc.mfderiv_ne_zero h hr
  exact ⟨r, mem_criticalPoints_iff_mfderiv_eq_zero.2 hr,
    ⟨hra.lt_of_ne (hne a ha).symm, hrb.lt_of_ne (hne b hb)⟩, Flow.mem_stableSet.2 hlim⟩

end IsAdaptedPseudoGradient

end TauCeti

end
