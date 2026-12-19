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
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow
import SymplecticGeometry.Topology.ContinuousOn
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.ExitTime

/-!
# Following the orbits of an adapted pseudo-gradient to a regular level

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold `M`, and `a` a
regular value of `f`. The orbits that meet the level `{f = a}` form the set
`O a = {x | ∃ t, f (hX.flow t x) = a}`, which the flow preserves
(`Flow.isInvariant_setOfPred_exists_apply_eq`). Along such an orbit `f` strictly decreases, so the
orbit meets the level exactly once, at its level point `hX.levelPoint a x`
(`TauCeti.IsAdaptedPseudoGradient.levelPoint`). This file shows that `x ↦ hX.levelPoint a x` is a
retraction of `O a` onto the level that is constant along the orbits, and as regular as `f` on the
open set `O a`. Functions on the level are thus carried along the orbits to `O a`, as in Milnor's
construction of a function constant along the trajectories through a band (Milnor, §4).

Since the level is crossed downwards, the openness of `O a` is the library's
`TauCeti.isOpen_setOfPred_exists_flow_apply_eq` for the function `-f`, and the smoothness of the
level point is `TauCeti.contMDiffOn_flow_levelCrossingTime`. An adapted pseudo-gradient only makes
`f` differentiable, so the smoothness statements take the smoothness of `f` as a hypothesis.

Points of the band `{a ≤ f ≤ b}` whose orbits do not meet the lower level converge to a critical
point strictly inside the band, when `a` and `b` are regular values. This follows from Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.exitTime_preimage_Icc_eq_top_iff`, since such orbits never leave
the band.

## Main results

All in the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `strictAnti_flow_of_isRegularValue`: `f` strictly decreases along an orbit that meets a regular
  level.
* `isOpen_setOfPred_exists_apply_flow_eq`: the orbits that meet a regular level form an open set.
* `levelPoint_flow_of_isRegularValue`, `levelPoint_of_apply_eq`: the level point is constant along
  these orbits, and fixes the points of the level.
* `continuousOn_levelCrossingTime`: the time at which an orbit crosses the regular level is
  continuous on `O a`.
* `continuousOn_levelPoint`, `contMDiffOn_levelPoint`: the level point is continuous on `O a`, and
  `C^n` there when `f` is.
* `mvfderiv_comp_levelPoint_apply_eq_zero`: so a function carried from the level along the orbits
  has derivative zero along `X`.
* `contMDiffOn_comp_levelPoint`: and it is `C^n` on `O a` when `f` is and the function is `C^n` on
  the level.
* `closure_inter_preimage_levelPoint_inter`: the points of `O a` whose level point lies in a
  closed set form a relatively closed subset of `O a`.
* `exists_mem_stableSet_of_notMem_setOfPred_exists_apply_flow_eq`: a point of the band `{a ≤ f ≤ b}`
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
theorem subsingleton_setOfPred_apply_flow_eq (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (x : M) :
    {t | f (hX.flow t x) = a}.Subsingleton := fun _ hs _ ht ↦
  (hX.strictAnti_flow_of_isRegularValue ha ⟨_, hs⟩).injective (hs.trans ht.symm)

/-- **The orbits that meet a regular level form an open set.** -/
theorem isOpen_setOfPred_exists_apply_flow_eq (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) :
    IsOpen {x | ∃ t, f (hX.flow t x) = a} := by
  -- The level is crossed downwards, so it is crossed upwards by `-f`.
  have h := isOpen_setOfPred_exists_flow_apply_eq (g := -f) (c := -a) hX.isMIntegralCurve_flow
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
    (hX.subsingleton_setOfPred_apply_flow_eq ha x) hx s

/-- **A point of a regular level is its own level point.** -/
theorem levelPoint_of_apply_eq (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (hx : f x = a) :
    hX.levelPoint a x = x := by
  rw [levelPoint_def, Flow.levelCrossingTime_eq_zero_of_subsingleton
    (hX.subsingleton_setOfPred_apply_flow_eq ha x) hx, Flow.map_zero_apply]

/-- **The crossing time of a regular level is continuous** on the set of points whose orbits meet
that level. -/
theorem continuousOn_levelCrossingTime (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) :
    ContinuousOn (Flow.levelCrossingTime hX.flow f a) {x | ∃ t, f (hX.flow t x) = a} :=
  Flow.continuousOn_levelCrossingTime (Flow.isInvariant_setOfPred_exists_apply_eq hX.flow f a)
    hX.mdifferentiable.continuous.continuousOn
    (fun _ hx ↦ hX.strictAnti_flow_of_isRegularValue ha hx) fun _ hx ↦ hx

/-- **The level point is continuous** on the set of points whose orbits meet a regular level. -/
theorem continuousOn_levelPoint (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) :
    ContinuousOn (hX.levelPoint a) {x | ∃ t, f (hX.flow t x) = a} := by
  have hτ := hX.continuousOn_levelCrossingTime ha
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
  rw [show hX.levelPoint a = fun y ↦ hX.flow (Flow.levelCrossingTime hX.flow f a y) y from
    funext (hX.levelPoint_def a)]
  exact contMDiffOn_flow_levelCrossingTime hn (hX.contMDiff.of_le (by exact_mod_cast le_top))
    hX.isCompleteVectorField hX.flowOf_eq_flow (hX.isOpen_setOfPred_exists_apply_flow_eq ha)
    (fun y _ ↦ hX.subsingleton_setOfPred_apply_flow_eq ha y) (fun _ hy ↦ hy) (fun _ _ ↦ hf _)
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
  have hO := hX.isOpen_setOfPred_exists_apply_flow_eq ha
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

/-- **Functions carried from a regular level are as regular as `f`.** If `f` is `C^n` (`1 ≤ n`),
`a` is a regular value of `f` and `φ` is `C^n` on the level `{f = a}`, then
`φ ∘ hX.levelPoint a` is `C^n` on the open set of points whose orbits meet that level. -/
theorem contMDiffOn_comp_levelPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] {n : ℕ∞} (hn : 1 ≤ n)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n f) (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) {φ : M → N}
    (hφ : ContMDiffOn 𝓘(ℝ, E) I n φ (f ⁻¹' {a})) :
    ContMDiffOn 𝓘(ℝ, E) I n (φ ∘ hX.levelPoint a) {x | ∃ t, f (hX.flow t x) = a} :=
  hφ.comp (hX.contMDiffOn_levelPoint hn hf ha) fun _ hx ↦ hX.apply_levelPoint hx

/-- **Preimages of closed sets under the level point are relatively closed.** For a regular value
`a` and a closed set `D`, the points whose orbits meet the level `{f = a}` at a point of `D` form
a closed subset of the set `O` of points whose orbits meet that level:
`closure (O ∩ π ⁻¹' D) ∩ O = O ∩ π ⁻¹' D`, for the level point `π`. -/
theorem closure_inter_preimage_levelPoint_inter (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    {D : Set M} (hD : IsClosed D) :
    closure ({x | ∃ t, f (hX.flow t x) = a} ∩ hX.levelPoint a ⁻¹' D) ∩
        {x | ∃ t, f (hX.flow t x) = a} =
      {x | ∃ t, f (hX.flow t x) = a} ∩ hX.levelPoint a ⁻¹' D :=
  (hX.continuousOn_levelPoint ha).closure_inter_preimage_inter hD

/-- **Points of a band whose orbits miss the lower level.** Let `a` and `b` be regular values of
`f`. A point `x` with `a ≤ f x ≤ b` whose orbit never meets the level `{f = a}` lies on the
stable set of a critical point `r` of `f` with `a < f r < b`. -/
theorem exists_mem_stableSet_of_notMem_setOfPred_exists_apply_flow_eq {b : ℝ}
    (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b)
    (hx : x ∈ f ⁻¹' Icc a b) (hxO : x ∉ {x | ∃ t, f (hX.flow t x) = a}) :
    ∃ r ∈ criticalPoints 𝓘(ℝ, E) f, f r ∈ Ioo a b ∧ x ∈ hX.flow.stableSet r := by
  -- The orbit never leaves the band: it would leave it through the level `a`.
  have htop : hX.flow.exitTime (f ⁻¹' Icc a b) x = ⊤ := by
    by_contra h
    exact hxO ⟨_, hX.apply_flow_exitTime_preimage_Icc ha hx h⟩
  obtain ⟨r, hr, hra, hxr⟩ := (hX.exitTime_preimage_Icc_eq_top_iff ha hx).1 htop
  have hrb : f r ≤ b := (Flow.le_of_mem_stableSet_of_antitone hxr
    hX.mdifferentiable.continuous.continuousAt (hX.antitone_flow x)).trans hx.2
  exact ⟨r, mem_criticalPoints_iff_mfderiv_eq_zero.2 hr,
    ⟨hra, hrb.lt_of_ne fun h ↦ hb.mfderiv_ne_zero h hr⟩, hxr⟩

end IsAdaptedPseudoGradient

end TauCeti

end
