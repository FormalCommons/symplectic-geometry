/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Submersion.HorizontalLiftField
public import TauCeti.Geometry.Manifold.Distribution.Horizontal
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.ContMDiff.Curve
public import Mathlib.Algebra.Ring.Periodic
public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
public import SymplecticGeometry.Geometry.Manifold.ContMDiff.Curve
import SymplecticGeometry.Algebra.Order.Monoid.NatCast
import Mathlib.Geometry.Manifold.Instances.Icc
import SymplecticGeometry.Geometry.Manifold.Distribution.Horizontal
import SymplecticGeometry.Geometry.Manifold.Flow.TimeDependent
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Topology.FiberBundle.Basic
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Periodize
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic

/-!
# Horizontal lifts of curves and parallel transport

Let `D` be an Ehresmann connection on a map `f : P → B` (Tau Ceti's
`TauCeti.IsEhresmannConnection`). A curve `c : ℝ → P` is horizontal when its velocities lie in
`D` (`TauCeti.IsHorizontalMap`). The velocity of a differentiable horizontal curve is then the
horizontal lift of the velocity of its projection `f ∘ c`
(`TauCeti.IsEhresmannConnection.curveVelocity_eq_horizontalLift_iff`), so a horizontal curve
over a given curve `γ` of `B` is determined by a first-order equation, and its value at one time
determines it.

This file proves that uniqueness for a `C¹` connection on a `C²` map `f`, and curves over a `C²`
curve `γ` of the base, on a closed interval of times and on all of `ℝ`. Near a time `t`, read the
velocity of `γ` in the trivialization of the tangent bundle of `B` at `γ t`, and spread it to the
field on `B` that has that reading at every point of the trivialization's base set. Its
horizontal lift is a time-dependent field on `P`, jointly `C¹` in time and point
(`TauCeti.IsEhresmannConnection.contMDiffAt_horizontalLift`), and both curves solve it near `t`.
Lifted through their clocks
(`TauCeti.isMIntegralCurveOn_prodMk_timeDependentSuspensionField_iff`), they are integral
curves of its suspension on `ℝ × P`, which is `C¹` at that point
(`TauCeti.contMDiffAt_timeDependentSuspensionField`). Tau Ceti's local uniqueness of integral
curves on a preconnected set of times,
`IsMIntegralCurveOn.eventuallyEq_of_isPreconnected`, which allows `t` to be an end of the
interval, makes them agree near `t`. The set of times where the curves agree is then open and
closed in the interval, which is connected. The last step follows the proof of Tau Ceti's
`IsMIntegralCurveOn.eqOn_of_isPreconnected`, with a field that changes from time to time. The
description of the velocity of a horizontal curve is the analogue for Ehresmann connections of
Tau Ceti's `TauCeti.IsRiemannianSubmersion.curveVelocity_eq_horizontalLift_iff`.

The smoothness asked of `γ` is what makes the field `C¹` in time: the velocity of the projection
of a merely differentiable curve need not even be continuous.

It then proves that lifts exist over a closed interval of times that `γ` maps into the base set
of one trivialization `e` of the tangent bundle of `B`, for a proper map `f`. A time-dependent
field `V` on `B`, jointly `C^n` and zero outside a compact set `K`, has the velocity of `γ` as its
value along `γ` on the interval
(`Bundle.Trivialization.exists_timeDependentField_eq_curveVelocity`). Its horizontal lift vanishes
outside the compact set `f ⁻¹' K`, so its suspension is complete
(`TauCeti.isCompleteVectorField_timeDependentSuspensionField`), and the lift through `x` is the
trajectory of the time-dependent flow through `x`. The projection of that trajectory and `γ` solve
the same equation on `B` on the interval, so they agree there
(`TauCeti.timeDependentFlowOf_eq_of_hasMFDerivWithinAt`).

Finally it glues these local lifts into a lift over all of `ℝ`
(`TauCeti.IsEhresmannConnection.exists_isHorizontalMap_lift`). The times `t` for which some lift
through `x` at `s` lies over `γ` on `Set.uIcc s t` form a set that is open and closed in `ℝ`:
near any time, a lift over one trivialization, started at a nearby time of a lift already found,
agrees with it on their common interval by uniqueness
(`TauCeti.IsEhresmannConnection.eqOn_Icc_inter_Icc_of_isHorizontalMap`), and following the old
lift up to a time inside that interval and the new one after it gives a longer lift (smooth by
Mathlib's `ContMDiff.piecewise_Iic`, horizontal by `TauCeti.IsHorizontalMap.piecewise`). Lifts
over the intervals `Set.Icc (s - k) (s + k)` then agree where both are defined, and near each time
the global lift is one of them, so it is as smooth as they are and horizontal (horizontality is
local: `TauCeti.IsHorizontalMap.of_forall_eventuallyEq`). This last step follows the proof of
Mathlib's `isMIntegralCurve_abs_add_one_of_isMIntegralCurveOn_Ioo`, which glues integral curves
in the same way.

On these two theorems it builds parallel transport,
`TauCeti.IsEhresmannConnection.parallelTransport hD γ s t : P → P`. Its value at `x` is `c t` for
a differentiable horizontal curve `c` through `x` at time `s` that lies over `γ` on
`Set.uIcc s t`, if there is one, and `x` otherwise. Asking `c` to lie over `γ` only between `s`
and `t` makes the transport depend on nothing else of `γ`, with no hypothesis
(`TauCeti.IsEhresmannConnection.parallelTransport_congr`). Uniqueness makes every such curve give
the same value (`TauCeti.IsEhresmannConnection.parallelTransport_eq`), and this characterization,
rather than the definition, proves the rest: for a proper map, existence of lifts gives the
composition law, the inverse from `t` to `s`, the bijection between fibres, and the invariance
under a reparametrization `γ ∘ φ`, for which a lift of `γ` composed with `φ` is a lift of `γ ∘ φ`.

Several consequences of the composition law and of the invariance under reparametrization concern
curves joined end to end. If `γ₁` rests at a point from time `1` on and `γ₂` rests at the same
point up to time `0`, Tau Ceti's concatenation `TauCeti.curveConcat γ₁ γ₂` is `γ₁ (3 t)` before
time `2 / 3` and `γ₂ (3 t - 2)` after time `1 / 3`, so transport along it from `0` to `1`, split
at `1 / 2`, is transport along `γ₁` and then along `γ₂`. Composing a curve with
`Real.smoothTransition` makes it constant outside `[0, 1]` without changing its transport from `0`
to `1`. So any two smooth curves with `γ₁ 1 = γ₂ 0`, flattened in this way and then concatenated,
give a smooth curve from `γ₁ 0` to `γ₂ 1` whose transport from `0` to `1` is the composite of
theirs. Transport from `0` to `1` along a closed curve made periodic with
`TauCeti.collaredSmoothTransition` and `Int.fract` is transport along the curve
(`TauCeti.eqOn_comp_collaredSmoothTransition_fract`). On `[0, 1]` the loop concatenation
`SymplecticGeometry.loopConcat γ₁ γ₂` of two curves that form a loop is a concatenation of
reparametrizations of them (`SymplecticGeometry.eqOn_loopConcat`), so its transport from `0` to
`1` is again the composite of theirs. Applied to a first curve and the reverse of a second with
the same ends, this gives a smooth `1`-periodic loop whose transport from `0` to `1` is transport
along the first curve followed by transport back along the second. These proofs follow, for
transport instead of integrals of `1`-forms, Tau Ceti's `TauCeti.pathIntegral_curveConcat`
(restriction to the two halves and reparametrization by `3 t` and `3 t - 2`) and
`TauCeti.exists_contMDiff_loop_pathIntegral_eq_sub` (the loop built from the first curve and the
second one run backwards).

## Main results

* `TauCeti.IsEhresmannConnection.curveVelocity_eq_horizontalLift_iff`: a differentiable curve has
  as velocity the horizontal lift of the velocity of its projection exactly where its velocity is
  horizontal.
* `TauCeti.IsEhresmannConnection.eqOn_of_isHorizontalMap`: two differentiable horizontal curves
  over the same `C²` curve of `B` on `Set.Icc a b` that agree at one time of it agree on it.
* `TauCeti.IsEhresmannConnection.eq_of_isHorizontalMap`: the same on all of `ℝ`.
* `TauCeti.IsEhresmannConnection.eqOn_Icc_inter_Icc_of_isHorizontalMap`: two `C^n` horizontal
  curves over a `C^(n+1)` curve on two intervals that agree at one time of both agree on their
  intersection.
* `TauCeti.IsEhresmannConnection.isHorizontalMap_timeDependentFlowOf_horizontalLiftField`: for a
  proper map, the trajectories of the flow of the horizontal lift of a compactly supported field
  through the velocities of `γ` are horizontal lifts of `γ`.
* `TauCeti.IsEhresmannConnection.exists_isHorizontalMap_lift_of_mapsTo_baseSet`: for a proper map,
  a curve `γ` of `B` has a horizontal lift through any point over `γ s`, on a closed interval
  containing `s` that `γ` maps into the base set of one trivialization of the tangent bundle.
* `TauCeti.IsEhresmannConnection.exists_isHorizontalMap_lift`: for a proper map, every `C^(n+1)`
  curve of `B` has a `C^n` horizontal lift over all of `ℝ` through any point over one of its
  values.
* `TauCeti.IsEhresmannConnection.parallelTransport`: parallel transport along a curve of `B` from
  one time to another.
* `TauCeti.IsEhresmannConnection.parallelTransport_eq`: it follows every differentiable horizontal
  lift over the curve between the two times.
* `TauCeti.IsEhresmannConnection.isHorizontalMap_parallelTransport`: for a proper map, the
  transports of a point from a fixed time form a horizontal curve.
* `TauCeti.IsEhresmannConnection.parallelTransport_parallelTransport`,
  `TauCeti.IsEhresmannConnection.bijOn_parallelTransport`: for a proper map, transport composes
  along consecutive time intervals, and is a bijection between fibres.
* `TauCeti.IsEhresmannConnection.parallelTransport_comp`: for a proper map, transport does not
  depend on the parametrization of the curve.
* `TauCeti.IsEhresmannConnection.parallelTransport_curveConcat`: for a proper map, transport along
  a concatenation of two curves is the composite of the transports along them; so is transport
  along two curves that meet, flattened at their ends by `Real.smoothTransition` before they are
  concatenated
  (`TauCeti.IsEhresmannConnection.parallelTransport_curveConcat_comp_smoothTransition`).
* `TauCeti.IsEhresmannConnection.exists_parallelTransport_eq_parallelTransport_parallelTransport`:
  for a proper map, two smooth curves that meet are joined by a smooth curve whose transport is
  the composite of the transports along them, and which is homotopic to their concatenation.
* `TauCeti.IsEhresmannConnection.parallelTransport_comp_collaredSmoothTransition_fract`: for a
  proper map, transport from `0` to `1` along the periodization of a closed curve is transport
  along the curve.
* `TauCeti.IsEhresmannConnection.parallelTransport_loopConcat`: for a proper map, transport from
  `0` to `1` around the loop concatenation of two curves is the composite of the transports along
  them.
* `TauCeti.IsEhresmannConnection.exists_periodic_parallelTransport_eq`:
  for a proper map, two curves with the same ends give a smooth periodic loop whose transport
  from `0` to `1` is transport along the first curve followed by transport back along the second;
  up to homotopy, the loop is the first curve followed by the second one run backwards.
* `TauCeti.IsEhresmannConnection.exists_periodic_parallelTransport_parallelTransport_eq`:
  for a proper map, transport along a curve conjugates the holonomy of a loop at its end point to
  that of a smooth periodic loop at its starting point, homotopic to the loop conjugated by the
  curve.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §6.3.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §9.
-/

public section

noncomputable section

open Function Bundle Set Filter TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace IsEhresmannConnection

section Velocity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {n : ℕ∞ω} {f : P → B} {D : Π x : P, Submodule 𝕜 (TangentSpace I x)}
  (hD : IsEhresmannConnection I J n f D)

/-- A curve `c`, differentiable at `u`, has at `u` the horizontal lift at `c u` of the velocity of
its projection `f ∘ c` as its velocity if and only if its velocity at `u` is horizontal. -/
theorem curveVelocity_eq_horizontalLift_iff {c : 𝕜 → P} {u : 𝕜}
    (hc : MDifferentiableAt 𝓘(𝕜, 𝕜) I c u) :
    curveVelocity I c u = hD.horizontalLift (c u) (curveVelocity J (f ∘ c) u) ↔
      curveVelocity I c u ∈ D (c u) := by
  refine ⟨fun h ↦ h ▸ (hD.horizontalLift _ _).property, fun hmem ↦ ?_⟩
  refine congrArg Subtype.val ((hD.eq_horizontalLift_iff (w := ⟨_, hmem⟩)).2 ?_)
  exact (curveVelocity_map (f := f) (hD.mdifferentiable (c u)) hc).symm

end Velocity

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold J 1 B]
  {n : ℕ∞ω} {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I J n f D)

/-- The local step of `TauCeti.IsEhresmannConnection.eqOn_of_isHorizontalMap`: the two curves
agree near a time of `Set.Icc a b` at which they agree. -/
private theorem eventuallyEq_of_isHorizontalMap
    (hD : IsEhresmannConnection I J 1 f D) (hf : ContMDiff I J 2 f) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J 2 γ) {c₁ c₂ : ℝ → P}
    (hc₁ : MDifferentiable 𝓘(ℝ, ℝ) I c₁) (hc₂ : MDifferentiable 𝓘(ℝ, ℝ) I c₂)
    (hh₁ : IsHorizontalMap 𝓘(ℝ, ℝ) D c₁) (hh₂ : IsHorizontalMap 𝓘(ℝ, ℝ) D c₂) {a b : ℝ}
    (hab : a < b) (hγ₁ : EqOn (f ∘ c₁) γ (Icc a b)) (hγ₂ : EqOn (f ∘ c₂) γ (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) (h : c₁ t = c₂ t) : c₁ =ᶠ[𝓝[Icc a b] t] c₂ := by
  let eB := trivializationAt F (TangentSpace J) (γ t)
  have hbt : γ t ∈ eB.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  -- The velocity of `γ` read in `eB`, and the lift of the field with that reading.
  let v : ℝ → F := fun u ↦ (eB ⟨γ u, curveVelocity J γ u⟩).2
  let X : ℝ → Π y : P, TangentSpace I y := fun u y ↦ hD.horizontalLift y (eB.symm (f y) (v u))
  have hv : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 v t := by
    have hlift := hγ.contMDiffAt.contMDiffAt_curveVelocityLift (m := 1) (t := t) (by norm_num)
    rw [show curveVelocityLift J γ = fun u ↦ ⟨γ u, curveVelocity J γ u⟩ from
      funext (curveVelocityLift_apply γ)] at hlift
    exact (contMDiffAt_totalSpace_iff.1 hlift).2
  have hft : f (c₁ t) = γ t := hγ₁ ht
  have hbx : f (c₁ t) ∈ eB.baseSet := hft ▸ hbt
  have hw : ContMDiffAt (𝓘(ℝ, ℝ).prod I) J.tangent 1
      (fun p : ℝ × P ↦ (⟨f p.2, eB.symm (f p.2) (v p.1)⟩ : TangentBundle J B)) (t, c₁ t) := by
    have hfs : ContMDiffAt (𝓘(ℝ, ℝ).prod I) J 1 (fun p : ℝ × P ↦ f p.2) (t, c₁ t) :=
      ((hf (c₁ t)).of_le one_le_two).comp (t, c₁ t) contMDiffAt_snd
    refine contMDiffAt_totalSpace_iff.2 ⟨hfs, ?_⟩
    dsimp only
    rw [hft]
    refine (hv.comp _ contMDiffAt_fst).congr_of_eventuallyEq ?_
    filter_upwards [(hf.continuous.continuousAt.comp continuousAt_snd).preimage_mem_nhds
      (eB.open_baseSet.mem_nhds hbx)] with p hp
    rw [Function.comp_apply]
    rw [eB.apply_mk_symm (b := f p.2) hp]
  have hX : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × P ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I P)) (t, c₁ t) :=
    hD.contMDiffAt_horizontalLift (g := Prod.snd) (fun _ ↦ rfl) ((hf (c₁ t)).of_le (by norm_num))
      contMDiffAt_snd hw
  -- The suspension of `X` is `C¹` at `(t, c₁ t)`.
  have hW := contMDiffAt_timeDependentSuspensionField hX
  -- Near `t`, `γ` stays in the base set of `eB`.
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hγ.continuous.continuousAt.eventually_mem_baseSet_trivializationAt F (TangentSpace J))
  have hS : IsPreconnected (Icc a b ∩ Metric.ball t ε) :=
    ((convex_Icc a b).inter (convex_ball t ε)).isPreconnected
  have htS : t ∈ Icc a b ∩ Metric.ball t ε := ⟨ht, Metric.mem_ball_self hε⟩
  -- Both curves, lifted through their clocks, are integral curves of the suspension there.
  have hcurve {c : ℝ → P} (hc : MDifferentiable 𝓘(ℝ, ℝ) I c)
      (hh : IsHorizontalMap 𝓘(ℝ, ℝ) D c) (hγc : EqOn (f ∘ c) γ (Icc a b)) :
      IsMIntegralCurveOn (fun r ↦ (r, c r)) (timeDependentSuspensionField X)
        (Icc a b ∩ Metric.ball t ε) := by
    refine isMIntegralCurveOn_prodMk_timeDependentSuspensionField_iff.2 fun u hu ↦ ?_
    have hfc : f (c u) = γ u := hγc hu.1
    -- The projection `f ∘ c` has the velocity of `γ`, since they agree on `Set.Icc a b`.
    have hcv : curveVelocity J (f ∘ c) u = curveVelocity J γ u := by
      have hu' := (uniqueDiffOn_Icc hab) u hu.1
      have h₁ := (hasMFDerivAt_curveVelocity
        ((hD.mdifferentiable (c u)).comp u (hc u))).hasMFDerivWithinAt (s := Icc a b)
      have h₂ := (hasMFDerivAt_curveVelocity ((hγ.mdifferentiable (by norm_num)) u)
        ).hasMFDerivWithinAt (s := Icc a b) |>.congr_of_eventuallyEq
          (eventuallyEq_nhdsWithin_of_eqOn hγc) hfc
      rw [← curveVelocityWithin_eq_of_hasMFDerivWithinAt h₁ hu']
      exact curveVelocityWithin_eq_of_hasMFDerivWithinAt h₂ hu'
    have hvel : curveVelocity I c u = X u (c u) := by
      rw [(hD.curveVelocity_eq_horizontalLift_iff (hc u)).2
        (curveVelocity_apply (I := I) (γ := c) (t := u) ▸ hh.mfderiv_mem u 1)]
      refine congrArg (fun w ↦ (hD.horizontalLift (c u) w : TangentSpace I (c u))) ?_
      have hsymm : eB.symm (γ u) (v u) = curveVelocity J γ u :=
        eB.symm_apply_apply_mk (hball hu.2) _
      rw [hcv, ← hsymm, hfc]
    rw [← hvel]
    exact (hasMFDerivAt_curveVelocity (hc u)).hasMFDerivWithinAt
  have heq := (hcurve hc₁ hh₁ hγ₁).eventuallyEq_of_isPreconnected (hcurve hc₂ hh₂ hγ₂) hS htS
    hW (by rw [h])
  rw [← nhdsWithin_inter_of_mem'
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε))]
  exact heq.mono fun r hr ↦ congrArg Prod.snd hr

include hD in
/-- **Uniqueness of horizontal lifts on an interval.** Let `D` be a `C^n` Ehresmann connection,
`1 ≤ n`, on a `C²` map `f : P → B` from a Hausdorff manifold, and `γ` a `C²` curve
in `B`. Two differentiable horizontal curves `c₁ c₂ : ℝ → P` that lie over `γ` on `Set.Icc a b`
and agree at one time of `Set.Icc a b` agree on all of it. -/
theorem eqOn_of_isHorizontalMap [T2Space P] (hn : 1 ≤ n)
    (hf : ContMDiff I J 2 f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J 2 γ) {c₁ c₂ : ℝ → P}
    (hc₁ : MDifferentiable 𝓘(ℝ, ℝ) I c₁) (hc₂ : MDifferentiable 𝓘(ℝ, ℝ) I c₂)
    (hh₁ : IsHorizontalMap 𝓘(ℝ, ℝ) D c₁) (hh₂ : IsHorizontalMap 𝓘(ℝ, ℝ) D c₂) {a b t₀ : ℝ}
    (hγ₁ : EqOn (f ∘ c₁) γ (Icc a b)) (hγ₂ : EqOn (f ∘ c₂) γ (Icc a b)) (ht₀ : t₀ ∈ Icc a b)
    (h : c₁ t₀ = c₂ t₀) : EqOn c₁ c₂ (Icc a b) := by
  have hD₁ : IsEhresmannConnection I J 1 f D := hD.of_le hn
  rcases lt_or_ge a b with hab | hba
  · let : PreconnectedSpace (Icc a b) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have hcont {c : ℝ → P} (hc : MDifferentiable 𝓘(ℝ, ℝ) I c) :
        Continuous fun u : Icc a b ↦ c u :=
      hc.continuous.comp continuous_subtypeVal
    have hopen : IsOpen {u : Icc a b | c₁ u = c₂ u} := by
      rw [isOpen_iff_mem_nhds]
      intro u hu
      rw [nhds_subtype_eq_comap_nhdsWithin]
      exact Filter.preimage_mem_comap (eventuallyEq_of_isHorizontalMap hD₁ hf hγ hc₁ hc₂ hh₁
        hh₂ hab hγ₁ hγ₂ u.property hu)
    have hall := IsClopen.eq_univ (s := {u : Icc a b | c₁ u = c₂ u})
      ⟨isClosed_eq (hcont hc₁) (hcont hc₂), hopen⟩ ⟨⟨t₀, ht₀⟩, h⟩
    exact fun u hu ↦ Set.eq_univ_iff_forall.mp hall ⟨u, hu⟩
  · -- If `b ≤ a`, then `Set.Icc a b` has at most the point `t₀`.
    intro u hu
    obtain rfl : u = t₀ :=
      le_antisymm (hu.2.trans (hba.trans ht₀.1)) (ht₀.2.trans (hba.trans hu.1))
    exact h

include hD in
/-- **Uniqueness of horizontal lifts.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a
`C²` map `f : P → B` from a Hausdorff manifold, and `γ` a `C²` curve in `B`. Two
differentiable horizontal curves `c₁ c₂ : ℝ → P` over `γ` that agree at one time are equal. -/
theorem eq_of_isHorizontalMap [T2Space P] (hn : 1 ≤ n)
    (hf : ContMDiff I J 2 f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J 2 γ) {c₁ c₂ : ℝ → P}
    (hc₁ : MDifferentiable 𝓘(ℝ, ℝ) I c₁) (hc₂ : MDifferentiable 𝓘(ℝ, ℝ) I c₂)
    (hh₁ : IsHorizontalMap 𝓘(ℝ, ℝ) D c₁) (hh₂ : IsHorizontalMap 𝓘(ℝ, ℝ) D c₂)
    (hγ₁ : f ∘ c₁ = γ) (hγ₂ : f ∘ c₂ = γ) {t₀ : ℝ} (h : c₁ t₀ = c₂ t₀) : c₁ = c₂ :=
  funext fun u ↦ hD.eqOn_of_isHorizontalMap hn hf hγ hc₁ hc₂ hh₁ hh₂
    (a := min t₀ u) (b := max t₀ u) (fun r _ ↦ congrFun hγ₁ r) (fun r _ ↦ congrFun hγ₂ r)
    ⟨min_le_left _ _, le_max_left _ _⟩ h ⟨min_le_right _ _, le_max_right _ _⟩

include hD in
/-- **Uniqueness of `C^n` horizontal lifts on two intervals.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a `C^(n+1)` map `f : P → B` from a Hausdorff manifold, and `γ` a
`C^(n+1)` curve in `B`. Two `C^n` horizontal curves, one over `γ` on `Set.Icc a b` and one over
`γ` on `Set.Icc a' b'`, that agree at one time of both intervals agree on their intersection. -/
theorem eqOn_Icc_inter_Icc_of_isHorizontalMap [T2Space P] (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ)
    {c₁ c₂ : ℝ → P} (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I n c₁) (hc₂ : ContMDiff 𝓘(ℝ, ℝ) I n c₂)
    (hh₁ : IsHorizontalMap 𝓘(ℝ, ℝ) D c₁) (hh₂ : IsHorizontalMap 𝓘(ℝ, ℝ) D c₂)
    {a b a' b' t₀ : ℝ} (hγ₁ : EqOn (f ∘ c₁) γ (Icc a b)) (hγ₂ : EqOn (f ∘ c₂) γ (Icc a' b'))
    (ht₀ : t₀ ∈ Icc a b ∩ Icc a' b') (h : c₁ t₀ = c₂ t₀) :
    EqOn c₁ c₂ (Icc a b ∩ Icc a' b') := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have h2 : (2 : ℕ∞ω) ≤ n + 1 := SymplecticGeometry.two_le_add_one_of_one_le hn
  rw [Icc_inter_Icc] at ht₀ ⊢
  exact hD.eqOn_of_isHorizontalMap hn (hf.of_le h2) (hγ.of_le h2) (hc₁.mdifferentiable hn0)
    (hc₂.mdifferentiable hn0) hh₁ hh₂ (hγ₁.mono (Icc_subset_Icc le_sup_left inf_le_left))
    (hγ₂.mono (Icc_subset_Icc le_sup_right inf_le_right)) ht₀ h

include hD in
/-- The step of `TauCeti.IsEhresmannConnection.exists_isHorizontalMap_lift` that glues two lifts:
a `C^n` lift `c₁` over `γ` on `Set.Icc a b` and a `C^n` lift `c₂` over `γ` on `Set.Icc α β`, where
the intervals overlap in more than a point and the lifts agree at one time of both, are restrictions
of one `C^n` horizontal curve. -/
private theorem exists_isHorizontalMap_eqOn_eqOn [T2Space P] (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ)
    {c₁ c₂ : ℝ → P} (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I n c₁) (hc₂ : ContMDiff 𝓘(ℝ, ℝ) I n c₂)
    (hh₁ : IsHorizontalMap 𝓘(ℝ, ℝ) D c₁) (hh₂ : IsHorizontalMap 𝓘(ℝ, ℝ) D c₂)
    {a b α β t₀ : ℝ} (hγ₁ : EqOn (f ∘ c₁) γ (Icc a b)) (hγ₂ : EqOn (f ∘ c₂) γ (Icc α β))
    (hαb : α < b) (haβ : a < β) (ht₀ : t₀ ∈ Icc a b ∩ Icc α β) (h : c₁ t₀ = c₂ t₀) :
    ∃ c : ℝ → P, ContMDiff 𝓘(ℝ, ℝ) I n c ∧ IsHorizontalMap 𝓘(ℝ, ℝ) D c ∧
      EqOn c c₁ (Icc a b) ∧ EqOn c c₂ (Icc α β) := by
  wlog hle : a ≤ α generalizing c₁ c₂ a b α β t₀
  · obtain ⟨c, hc, hh, h₂, h₁⟩ := this hc₂ hc₁ hh₂ hh₁ hγ₂ hγ₁ haβ hαb ⟨ht₀.2, ht₀.1⟩ h.symm
      (not_le.1 hle).le
    exact ⟨c, hc, hh, h₁, h₂⟩
  have hagree := hD.eqOn_Icc_inter_Icc_of_isHorizontalMap hn hf hγ hc₁ hc₂ hh₁ hh₂ hγ₁ hγ₂
    ht₀ h
  rcases lt_or_ge β b with hβb | hbβ
  · -- `Set.Icc α β` lies in `Set.Icc a b`: `c₁` is the curve.
    exact ⟨c₁, hc₁, hh₁, fun _ _ ↦ rfl,
      fun u hu ↦ hagree ⟨⟨hle.trans hu.1, hu.2.trans hβb.le⟩, hu⟩⟩
  -- Follow `c₁` up to the middle `m` of the common interval `Set.Icc α b`, and `c₂` after it.
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = (α + b) / 2 := ⟨_, rfl⟩
  have hm : c₁ =ᶠ[𝓝 m] c₂ := by
    filter_upwards [Ioo_mem_nhds (show α < m by linarith) (show m < b by linarith)] with v hv
    exact hagree ⟨⟨by linarith [hv.1], hv.2.le⟩, ⟨hv.1.le, by linarith [hv.2]⟩⟩
  refine ⟨(Iic m).piecewise c₁ c₂, hc₁.piecewise_Iic hc₂ hm,
    hh₁.piecewise hh₂ (by simpa using hm), fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;>
    by_cases hum : u ≤ m
  · exact piecewise_eq_of_mem _ _ _ (mem_Iic.2 hum)
  · rw [piecewise_eq_of_notMem _ _ _ (mt mem_Iic.1 hum)]
    exact (hagree ⟨hu, ⟨by linarith [not_le.1 hum], hu.2.trans hbβ⟩⟩).symm
  · rw [piecewise_eq_of_mem _ _ _ (mem_Iic.2 hum)]
    exact hagree ⟨⟨hle.trans hu.1, by linarith⟩, hu⟩
  · exact piecewise_eq_of_notMem _ _ _ (mt mem_Iic.1 hum)

end Uniqueness

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [I.Boundaryless]
  [T2Space P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold J ∞ B] [J.Boundaryless]
  [T2Space B]
  {n : ℕ∞} {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I J n f D)

omit [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space B] in
include hD in
/-- Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`. The
horizontal lift of a jointly `C^n` time-dependent vector field on `B` that vanishes outside a
compact set has a complete suspension: the lift vanishes outside the preimage of that set, which
is compact. -/
theorem isCompleteVectorField_timeDependentSuspensionField_horizontalLiftField (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {V : ℝ → Π y : B, TangentSpace J y}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent n
      (fun p : ℝ × B ↦ (⟨p.2, V p.1 p.2⟩ : TangentBundle J B)))
    {K : Set B} (hK : IsCompact K) (hV0 : ∀ u, ∀ y ∉ K, V u y = 0) :
    IsCompleteVectorField
      (timeDependentSuspensionField fun u ↦ hD.horizontalLiftField (V u)) :=
  isCompleteVectorField_timeDependentSuspensionField
    ((hD.contMDiff_horizontalLiftField_family hf hV).of_le (by exact_mod_cast hn))
    (hfp.isCompact_preimage hK) fun u y hy ↦ hD.horizontalLiftField_eq_zero _ (hV0 u (f y) hy)

include hD in
/-- **Horizontal lifts as trajectories of a lifted field.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional boundaryless
Hausdorff manifolds, `V` a jointly `C^n` time-dependent vector field on `B` that vanishes outside
a compact set, and `γ` a differentiable curve in `B` whose velocity at each time `u` of a
preconnected set `S` is `V u (γ u)`. For `s ∈ S` and `f x = γ s`, the trajectory through `x` at
time `s` of the time-dependent flow of the horizontal lift of `V` is a `C^n` horizontal curve that
lies over `γ` on `S`. -/
theorem isHorizontalMap_timeDependentFlowOf_horizontalLiftField (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {γ : ℝ → B}
    (hγ : MDifferentiable 𝓘(ℝ, ℝ) J γ) {V : ℝ → Π y : B, TangentSpace J y}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent n
      (fun p : ℝ × B ↦ (⟨p.2, V p.1 p.2⟩ : TangentBundle J B)))
    {K : Set B} (hK : IsCompact K) (hV0 : ∀ u, ∀ y ∉ K, V u y = 0) {S : Set ℝ}
    (hS : IsPreconnected S) (hVγ : ∀ u ∈ S, V u (γ u) = curveVelocity J γ u) {s : ℝ}
    (hs : s ∈ S) {x : P} (hx : f x = γ s) :
    ContMDiff 𝓘(ℝ, ℝ) I n
        (fun u ↦ timeDependentFlowOf (fun u ↦ hD.horizontalLiftField (V u)) s u x) ∧
      IsHorizontalMap 𝓘(ℝ, ℝ) D
        (fun u ↦ timeDependentFlowOf (fun u ↦ hD.horizontalLiftField (V u)) s u x) ∧
      EqOn (f ∘ fun u ↦ timeDependentFlowOf (fun u ↦ hD.horizontalLiftField (V u)) s u x) γ S := by
  have hn' : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  let X : ℝ → Π y : P, TangentSpace I y := fun u ↦ hD.horizontalLiftField (V u)
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × P ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I P)) :=
    hD.contMDiff_horizontalLiftField_family hf hV
  have hXc : IsCompleteVectorField (timeDependentSuspensionField X) :=
    hD.isCompleteVectorField_timeDependentSuspensionField_horizontalLiftField hn hf hfp hV hK hV0
  have hVc : IsCompleteVectorField (timeDependentSuspensionField V) :=
    isCompleteVectorField_timeDependentSuspensionField (hV.of_le hn') hK hV0
  let c : ℝ → P := fun u ↦ timeDependentFlowOf X s u x
  have hcd (u : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) I c u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (c u))) :=
    hasMFDerivAt_timeDependentFlowOf (hX.of_le hn')
      (mem_timeDependentFlowDomain.2 (hXc.mem_flowDomain _ _))
  -- The projection of `c` is a trajectory of `V`.
  have hfc (u : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) J (f ∘ c) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V u ((f ∘ c) u))) := by
    refine ((hD.mdifferentiable (c u)).hasMFDerivAt.comp u (hcd u)).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun (r : ℝ) ↦ ?_
    exact ((mfderiv I J f (c u)).map_smul r (X u (c u))).trans
      (congrArg (r • ·) (hD.mfderiv_horizontalLiftField (V u) (c u)))
  refine ⟨?_, ?_, fun u hu ↦ ?_⟩
  · exact (contMDiff_timeDependentFlowOf hXc hn hX).comp
      ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)
  · refine isHorizontalMap_iff.2 fun u r ↦ ?_
    rw [(hcd u).mfderiv]
    exact (D (c u)).smul_mem r (hD.horizontalLiftField_mem (V u) (c u))
  · -- On `S`, `γ` is a trajectory of `V` too, through `f x` at time `s`.
    have hγS (t : ℝ) (ht : t ∈ S) : HasMFDerivWithinAt 𝓘(ℝ, ℝ) J γ S t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V t (γ t))) := by
      rw [hVγ t ht]
      exact (hasMFDerivAt_curveVelocity (hγ t)).hasMFDerivWithinAt
    have h₁ := timeDependentFlowOf_eq_of_hasMFDerivWithinAt (hV.of_le hn') hVc hS hγS hs hu
    have h₂ := timeDependentFlowOf_eq_of_hasMFDerivWithinAt (hV.of_le hn') hVc hS
      (fun t _ ↦ (hfc t).hasMFDerivWithinAt) hs hu
    rw [← h₁, ← h₂]
    simp [c, timeDependentFlowOf_self, hx]

include hD in
/-- **Horizontal lifts of a curve over an interval in one trivialization.** Let `D` be a `C^n`
Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional
boundaryless Hausdorff manifolds, and `γ` a `C^(n+1)` curve in `B` that maps `Set.Icc a b` into
the base set of a trivialization `e` of the tangent bundle of `B`. For every `s ∈ Set.Icc a b` and
every `x` with `f x = γ s`, there is a `C^n` horizontal curve `c` with `c s = x` that lies over `γ`
on `Set.Icc a b`. -/
theorem exists_isHorizontalMap_lift_of_mapsTo_baseSet (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) {a b s : ℝ} (hs : s ∈ Icc a b)
    (e : Trivialization F (π F (TangentSpace J))) [MemTrivializationAtlas e]
    (hγe : MapsTo γ (Icc a b) e.baseSet) {x : P} (hx : f x = γ s) :
    ∃ c : ℝ → P, ContMDiff 𝓘(ℝ, ℝ) I n c ∧ IsHorizontalMap 𝓘(ℝ, ℝ) D c ∧
      EqOn (f ∘ c) γ (Icc a b) ∧ c s = x := by
  -- A compactly supported field `V` on `B` through the velocities of `γ`; the lift through `x`
  -- is the trajectory of its horizontal lift.
  obtain ⟨V, K, hK, hV, hV0, hVγ⟩ := e.exists_timeDependentField_eq_curveVelocity hγ hγe
  obtain ⟨hc, hh, hγc⟩ := hD.isHorizontalMap_timeDependentFlowOf_horizontalLiftField hn hf hfp
    (hγ.mdifferentiable (by simp)) hV hK hV0 isPreconnected_Icc hVγ hs hx
  exact ⟨_, hc, hh, hγc, timeDependentFlowOf_self _ s x⟩

include hD in
/-- The first step of `TauCeti.IsEhresmannConnection.exists_isHorizontalMap_lift`: for every time
`t`, a lift through `x` at time `s` over `Set.uIcc s t`. The times `t` with such a lift form an
open and closed set: near each time, a lift over one trivialization continues any lift that
reaches that neighbourhood. -/
private theorem exists_isHorizontalMap_lift_uIcc (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) {s : ℝ} {x : P} (hx : f x = γ s) (t : ℝ) :
    ∃ c : ℝ → P, ContMDiff 𝓘(ℝ, ℝ) I n c ∧ IsHorizontalMap 𝓘(ℝ, ℝ) D c ∧
      EqOn (f ∘ c) γ (uIcc s t) ∧ c s = x := by
  let S : Set ℝ := {t | ∃ c : ℝ → P, ContMDiff 𝓘(ℝ, ℝ) I n c ∧ IsHorizontalMap 𝓘(ℝ, ℝ) D c ∧
      EqOn (f ∘ c) γ (uIcc s t) ∧ c s = x}
  -- Near each time `t`, a lift over one trivialization continues any lift that reaches near `t`.
  have hstep (t : ℝ) : ∃ ε > 0, ∀ t' ∈ S, dist t' t < ε → Metric.ball t ε ⊆ S := by
    let e := trivializationAt F (TangentSpace J) (γ t)
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1
      (hγ.continuous.continuousAt.eventually_mem_baseSet_trivializationAt F (TangentSpace J))
    obtain ⟨ε, hε, hεε⟩ : ∃ ε, 0 < ε ∧ ε < ε₀ := ⟨ε₀ / 2, by positivity, by linarith⟩
    refine ⟨ε, hε, fun t' ⟨c₁, hc₁, hh₁, hγ₁, hs₁⟩ ht' t'' ht'' ↦ ?_⟩
    have hmaps : MapsTo γ (Icc (t - ε) (t + ε)) e.baseSet := fun u hu ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2])
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht''
    rw [Real.dist_eq, abs_lt] at ht'
    have ht'J : t' ∈ Icc (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    obtain ⟨c₂, hc₂, hh₂, hγ₂, hs₂⟩ := hD.exists_isHorizontalMap_lift_of_mapsTo_baseSet hn hf
      hfp hγ ht'J e hmaps (x := c₁ t') (hγ₁ right_mem_uIcc)
    rw [uIcc] at hγ₁
    have h₁ : t - ε < s ⊔ t' := by linarith [le_sup_right (a := s) (b := t')]
    have h₂ : s ⊓ t' < t + ε := by linarith [inf_le_right (a := s) (b := t')]
    have hs : s ∈ Icc (s ⊓ t') (s ⊔ t') := ⟨inf_le_left, le_sup_left⟩
    -- Glue `c₁` and `c₂`; the result lies over `γ` on an interval that contains `s` and `t''`.
    obtain ⟨c, hc, hh, hc₁', hc₂'⟩ := hD.exists_isHorizontalMap_eqOn_eqOn
      (by exact_mod_cast hn) hf hγ hc₁ hc₂ hh₁ hh₂ hγ₁ hγ₂ h₁ h₂
      ⟨⟨inf_le_right, le_sup_right⟩, ht'J⟩ hs₂.symm
    have hsub : uIcc s t'' ⊆ Icc (s ⊓ t') (s ⊔ t') ∪ Icc (t - ε) (t + ε) := by
      rw [Icc_union_Icc' h₁.le h₂.le]
      exact uIcc_subset_Icc (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) hs)
        (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) ⟨by linarith, by linarith⟩)
    refine ⟨c, hc, hh, fun u hu ↦ ?_, (hc₁' hs).trans hs₁⟩
    rcases hsub hu with hu | hu
    · exact (congrArg f (hc₁' hu)).trans (hγ₁ hu)
    · exact (congrArg f (hc₂' hu)).trans (hγ₂ hu)
  have hsS : s ∈ S := by
    obtain ⟨c, hc, hh, hγc, hcs⟩ := hD.exists_isHorizontalMap_lift_of_mapsTo_baseSet hn hf hfp hγ
      (left_mem_Icc.2 le_rfl) (trivializationAt F (TangentSpace J) (γ s))
      (fun u hu ↦ by
        rw [Icc_self, mem_singleton_iff] at hu
        exact hu ▸ FiberBundle.mem_baseSet_trivializationAt' _) hx
    exact ⟨c, hc, hh, by rwa [uIcc_self, ← Icc_self], hcs⟩
  have hopen : IsOpen S := Metric.isOpen_iff.2 fun t ht ↦ by
    obtain ⟨ε, hε, h⟩ := hstep t
    exact ⟨ε, hε, h t ht (by simpa using hε)⟩
  have hclosed : IsClosed S := closure_subset_iff_isClosed.1 fun t ht ↦ by
    obtain ⟨ε, hε, h⟩ := hstep t
    obtain ⟨t', ht', hd⟩ := Metric.mem_closure_iff.1 ht ε hε
    exact h t' ht' (by rwa [dist_comm]) (Metric.mem_ball_self hε)
  have hS : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨s, hsS⟩
  exact (show t ∈ S from hS ▸ mem_univ t)

include hD in
/-- **Horizontal lifts of curves.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper
`C^(n+1)` map `f : P → B` of finite-dimensional boundaryless Hausdorff manifolds, and `γ` a
`C^(n+1)` curve in `B`. For every time `s` and every `x` with `f x = γ s`, there is a `C^n`
horizontal curve `c` over `γ` with `c s = x`. For `n = ∞`, `f`, `γ` and `c` are all smooth. -/
theorem exists_isHorizontalMap_lift (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) {s : ℝ} {x : P} (hx : f x = γ s) :
    ∃ c : ℝ → P, ContMDiff 𝓘(ℝ, ℝ) I n c ∧ IsHorizontalMap 𝓘(ℝ, ℝ) D c ∧ f ∘ c = γ ∧
      c s = x := by
  have hn' : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hs (k : ℕ) : s ∈ Icc (s - k) (s + k) := by
    constructor <;> linarith [k.cast_nonneg (α := ℝ)]
  -- A lift over `Set.Icc (s - k) (s + k)` for each `k`: lift from `s` back to `s - k`, then
  -- from `s - k` on to `s + k`; by uniqueness the second lift passes through `x` at `s`.
  have hlift (k : ℕ) : ∃ c : ℝ → P, ContMDiff 𝓘(ℝ, ℝ) I n c ∧ IsHorizontalMap 𝓘(ℝ, ℝ) D c ∧
      EqOn (f ∘ c) γ (Icc (s - k) (s + k)) ∧ c s = x := by
    obtain ⟨c₁, hc₁, hh₁, hγ₁, hs₁⟩ := hD.exists_isHorizontalMap_lift_uIcc hn hf hfp hγ hx (s - k)
    obtain ⟨c₂, hc₂, hh₂, hγ₂, hs₂⟩ := hD.exists_isHorizontalMap_lift_uIcc hn hf hfp hγ
      (hγ₁ right_mem_uIcc) (s + k)
    rw [uIcc_of_ge (hs k).1] at hγ₁
    rw [uIcc_of_le ((hs k).1.trans (hs k).2)] at hγ₂
    refine ⟨c₂, hc₂, hh₂, hγ₂, ?_⟩
    rw [← hs₁]
    exact hD.eqOn_Icc_inter_Icc_of_isHorizontalMap hn' hf hγ hc₂ hc₁ hh₂ hh₁ hγ₂ hγ₁
      ⟨left_mem_Icc.2 ((hs k).1.trans (hs k).2), left_mem_Icc.2 (hs k).1⟩ hs₂
      ⟨hs k, right_mem_Icc.2 (hs k).1⟩
  choose c hc hh hγc hcs using hlift
  -- The lifts agree where both lie over `γ`.
  have hagree (k l : ℕ) : EqOn (c k) (c l) (Icc (s - k) (s + k) ∩ Icc (s - l) (s + l)) :=
    hD.eqOn_Icc_inter_Icc_of_isHorizontalMap hn' hf hγ (hc k) (hc l) (hh k) (hh l) (hγc k)
      (hγc l) ⟨hs k, hs l⟩ ((hcs k).trans (hcs l).symm)
  -- At `u`, follow the lift over an interval that contains `u` in its interior.
  let N : ℝ → ℕ := fun u ↦ ⌈|u - s|⌉₊ + 1
  have hN (u : ℝ) : u ∈ Ioo (s - N u) (s + N u) := by
    have := Nat.le_ceil |u - s|
    simp only [N, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith [le_abs_self (u - s), neg_abs_le (u - s)]
  have hloc (u : ℝ) : (fun v ↦ c (N v) v) =ᶠ[𝓝 u] c (N u) := by
    filter_upwards [Ioo_mem_nhds (hN u).1 (hN u).2] with v hv
    exact hagree (N v) (N u) ⟨Ioo_subset_Icc_self (hN v), Ioo_subset_Icc_self hv⟩
  exact ⟨fun v ↦ c (N v) v, fun u ↦ (hc (N u) u).congr_of_eventuallyEq (hloc u),
    IsHorizontalMap.of_forall_eventuallyEq fun u ↦ ⟨_, hh (N u), hloc u⟩,
    funext fun u ↦ hγc (N u) (Ioo_subset_Icc_self (hN u)), hcs (N s)⟩

end Existence

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {n : ℕ∞ω} {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}

open Classical in
/-- **Parallel transport** along a curve `γ : ℝ → B` from time `s` to time `t` for an Ehresmann
connection `D` on `f : P → B`. At `x`, it is `c t` for a differentiable horizontal curve `c` with
`c s = x` that lies over `γ` on `Set.uIcc s t`, if there is one, and `x` otherwise.

For a `C¹` connection on a `C²` map from a Hausdorff manifold and a `C²` curve `γ`, all such
curves agree at `t`
(`TauCeti.IsEhresmannConnection.parallelTransport_eq`), and for a proper map they exist whenever
`f x = γ s` (`TauCeti.IsEhresmannConnection.exists_isHorizontalMap_lift`). Only the values of `γ`
on `Set.uIcc s t` matter (`TauCeti.IsEhresmannConnection.parallelTransport_congr`).

The value does not depend on the proof that `D` is a connection; that proof is an argument so
that the transport is written `hD.parallelTransport γ s t` and is only formed for connections. -/
def parallelTransport (_hD : IsEhresmannConnection I J n f D) (γ : ℝ → B) (s t : ℝ) (x : P) :
    P :=
  if h : ∃ c : ℝ → P, MDifferentiable 𝓘(ℝ, ℝ) I c ∧ IsHorizontalMap 𝓘(ℝ, ℝ) D c ∧
      EqOn (f ∘ c) γ (uIcc s t) ∧ c s = x then h.choose t else x

variable (hD : IsEhresmannConnection I J n f D)

open Classical in
theorem parallelTransport_def (γ : ℝ → B) (s t : ℝ) (x : P) :
    hD.parallelTransport γ s t x =
      if h : ∃ c : ℝ → P, MDifferentiable 𝓘(ℝ, ℝ) I c ∧ IsHorizontalMap 𝓘(ℝ, ℝ) D c ∧
        EqOn (f ∘ c) γ (uIcc s t) ∧ c s = x then h.choose t else x :=
  (rfl)

/-- Parallel transport fixes the points that do not lie over the starting point `γ s`. -/
theorem parallelTransport_of_ne {γ : ℝ → B} {s : ℝ} {x : P} (hx : f x ≠ γ s) (t : ℝ) :
    hD.parallelTransport γ s t x = x := by
  rw [parallelTransport_def, dite_eq_right_of_eq_false (eq_false ?_)]
  rintro ⟨c, -, -, hγc, rfl⟩
  exact hx (hγc left_mem_uIcc)

/-- Parallel transport from a time to itself is the identity. -/
@[simp]
theorem parallelTransport_self (γ : ℝ → B) (s : ℝ) (x : P) :
    hD.parallelTransport γ s s x = x := by
  rw [parallelTransport_def]
  split_ifs with h
  · exact h.choose_spec.2.2.2
  · rfl

/-- Parallel transport from `s` to `t` depends only on the curve on `Set.uIcc s t`. -/
theorem parallelTransport_congr {γ₁ γ₂ : ℝ → B} {s t : ℝ} (h : EqOn γ₁ γ₂ (uIcc s t)) :
    hD.parallelTransport γ₁ s t = hD.parallelTransport γ₂ s t := by
  funext x
  have hp : (fun c : ℝ → P ↦ MDifferentiable 𝓘(ℝ, ℝ) I c ∧ IsHorizontalMap 𝓘(ℝ, ℝ) D c ∧
      EqOn (f ∘ c) γ₁ (uIcc s t) ∧ c s = x) = fun c ↦ MDifferentiable 𝓘(ℝ, ℝ) I c ∧
      IsHorizontalMap 𝓘(ℝ, ℝ) D c ∧ EqOn (f ∘ c) γ₂ (uIcc s t) ∧ c s = x :=
    funext fun c ↦ propext <| and_congr_right' <| and_congr_right' <| and_congr_left' <|
      ⟨fun hc _ hu ↦ (hc hu).trans (h hu), fun hc _ hu ↦ (hc hu).trans (h hu).symm⟩
  rw [parallelTransport_def, parallelTransport_def, hp]

end Definition

section Characterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P] [T2Space P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold J 1 B]
  {n : ℕ∞ω} {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I J n f D)

/-- **Characterization of parallel transport.** Let `D` be a `C^n` Ehresmann connection,
`1 ≤ n`, on a `C²` map `f : P → B` from a Hausdorff manifold, and `γ` a `C²` curve in `B`. For
every differentiable horizontal curve `c` that lies over `γ` on `Set.uIcc s t`, the transport of
`c s` from `s` to `t` along `γ` is `c t`. -/
theorem parallelTransport_eq (hn : 1 ≤ n) (hf : ContMDiff I J 2 f) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J 2 γ) {c : ℝ → P} (hc : MDifferentiable 𝓘(ℝ, ℝ) I c)
    (hh : IsHorizontalMap 𝓘(ℝ, ℝ) D c) {s t : ℝ} (hγc : EqOn (f ∘ c) γ (uIcc s t)) {x : P}
    (hcs : c s = x) : hD.parallelTransport γ s t x = c t := by
  have h : ∃ c : ℝ → P, MDifferentiable 𝓘(ℝ, ℝ) I c ∧ IsHorizontalMap 𝓘(ℝ, ℝ) D c ∧
      EqOn (f ∘ c) γ (uIcc s t) ∧ c s = x := ⟨c, hc, hh, hγc, hcs⟩
  rw [parallelTransport_def, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨hc', hh', hγc', hcs'⟩ := h.choose_spec
  exact hD.eqOn_of_isHorizontalMap hn hf hγ hc' hc hh' hh hγc' hγc left_mem_uIcc
    (hcs'.trans hcs.symm) right_mem_uIcc

/-- Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a `C²` map `f : P → B` from a Hausdorff
manifold, and `γ` a `C²` curve in `B`. For every differentiable horizontal curve `c` over `γ`,
parallel transport along `γ` from `s` to `t` maps `c s` to `c t`. -/
theorem parallelTransport_eq_of_comp_eq (hn : 1 ≤ n) (hf : ContMDiff I J 2 f) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J 2 γ) {c : ℝ → P} (hc : MDifferentiable 𝓘(ℝ, ℝ) I c)
    (hh : IsHorizontalMap 𝓘(ℝ, ℝ) D c) (hγc : f ∘ c = γ) (s t : ℝ) :
    hD.parallelTransport γ s t (c s) = c t :=
  hD.parallelTransport_eq hn hf hγ hc hh (fun u _ ↦ congrFun hγc u) rfl

/-- Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a `C²` map `f : P → B` from a Hausdorff
manifold. Parallel transport along a constant curve is the identity. -/
theorem parallelTransport_const (hn : 1 ≤ n) (hf : ContMDiff I J 2 f) (b : B) (s t : ℝ)
    (x : P) : hD.parallelTransport (fun _ ↦ b) s t x = x := by
  by_cases hx : f x = b
  · exact hD.parallelTransport_eq hn hf contMDiff_const mdifferentiable_const
      (isHorizontalMap_const x) (fun _ _ ↦ hx) rfl
  · exact hD.parallelTransport_of_ne hx t

/-- Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a `C²` map `f : P → B` from a Hausdorff
manifold. Parallel transport from `s` to `t` along a curve that is constant on `Set.uIcc s t` is
the identity. -/
theorem parallelTransport_of_eqOn_const (hn : 1 ≤ n) (hf : ContMDiff I J 2 f) {γ : ℝ → B} {b : B}
    {s t : ℝ} (h : EqOn γ (fun _ ↦ b) (uIcc s t)) (x : P) : hD.parallelTransport γ s t x = x := by
  rw [hD.parallelTransport_congr h, hD.parallelTransport_const hn hf]

end Characterization

section Proper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [I.Boundaryless]
  [T2Space P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold J ∞ B] [J.Boundaryless]
  [T2Space B]
  {n : ℕ∞} {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I J n f D)

/-- Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and
`γ` a `C^(n+1)` curve in `B`. If `x` lies over `γ s`, its parallel transport along `γ` from `s`
to `t` lies over `γ t`. -/
theorem apply_parallelTransport (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) {s : ℝ} {x : P}
    (hx : f x = γ s) (t : ℝ) : f (hD.parallelTransport γ s t x) = γ t := by
  obtain ⟨c, hc, hh, hγc, rfl⟩ := hD.exists_isHorizontalMap_lift hn hf hfp hγ hx
  have hn' : (1 : ℕ∞ω) ≤ n := mod_cast hn
  have h2 : (2 : ℕ∞ω) ≤ n + 1 := SymplecticGeometry.two_le_add_one_of_one_le hn'
  rw [hD.parallelTransport_eq_of_comp_eq hn' (hf.of_le h2) (hγ.of_le h2)
    (hc.mdifferentiable (zero_lt_one.trans_le hn').ne') hh hγc, ← hγc, comp_apply]

/-- Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and
`γ` a `C^(n+1)` curve in `B`. If `x` lies over `γ s`, the curve `t ↦` (transport of `x` along `γ`
from `s` to `t`) is horizontal. -/
theorem isHorizontalMap_parallelTransport (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) {s : ℝ} {x : P}
    (hx : f x = γ s) : IsHorizontalMap 𝓘(ℝ, ℝ) D fun t ↦ hD.parallelTransport γ s t x := by
  obtain ⟨c, hc, hh, hγc, rfl⟩ := hD.exists_isHorizontalMap_lift hn hf hfp hγ hx
  have hn' : (1 : ℕ∞ω) ≤ n := mod_cast hn
  have h2 : (2 : ℕ∞ω) ≤ n + 1 := SymplecticGeometry.two_le_add_one_of_one_le hn'
  convert hh using 1
  funext t
  exact hD.parallelTransport_eq_of_comp_eq hn' (hf.of_le h2) (hγ.of_le h2)
    (hc.mdifferentiable (zero_lt_one.trans_le hn').ne') hh hγc s t

/-- Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and
`γ` a `C^(n+1)` curve in `B`. On the fibre over `γ s`, parallel transport along `γ` from `s` to
`t` followed by parallel transport from `t` to `u` is parallel transport from `s` to `u`. -/
theorem parallelTransport_parallelTransport (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) {s : ℝ} {x : P}
    (hx : f x = γ s) (t u : ℝ) :
    hD.parallelTransport γ t u (hD.parallelTransport γ s t x) = hD.parallelTransport γ s u x := by
  obtain ⟨c, hc, hh, hγc, rfl⟩ := hD.exists_isHorizontalMap_lift hn hf hfp hγ hx
  have hn' : (1 : ℕ∞ω) ≤ n := mod_cast hn
  have h2 : (2 : ℕ∞ω) ≤ n + 1 := SymplecticGeometry.two_le_add_one_of_one_le hn'
  simp only [hD.parallelTransport_eq_of_comp_eq hn' (hf.of_le h2) (hγ.of_le h2)
    (hc.mdifferentiable (zero_lt_one.trans_le hn').ne') hh hγc]

/-- Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and
`γ` a `C^(n+1)` curve in `B`. Parallel transport along `γ` from `t` to `s` and from `s` to `t` are
inverse to each other between the fibres over `γ s` and over `γ t`. -/
theorem invOn_parallelTransport (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) (s t : ℝ) :
    InvOn (hD.parallelTransport γ t s) (hD.parallelTransport γ s t) (f ⁻¹' {γ s})
      (f ⁻¹' {γ t}) :=
  ⟨fun _ hx ↦ by
      rw [hD.parallelTransport_parallelTransport hn hf hfp hγ hx, parallelTransport_self],
    fun _ hy ↦ by
      rw [hD.parallelTransport_parallelTransport hn hf hfp hγ hy, parallelTransport_self]⟩

/-- Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and
`γ` a `C^(n+1)` curve in `B`. Parallel transport along `γ` from `s` to `t` is a bijection from the
fibre over `γ s` onto the fibre over `γ t`. -/
theorem bijOn_parallelTransport (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) (s t : ℝ) :
    BijOn (hD.parallelTransport γ s t) (f ⁻¹' {γ s}) (f ⁻¹' {γ t}) :=
  (hD.invOn_parallelTransport hn hf hfp hγ s t).bijOn
    (fun _ hx ↦ hD.apply_parallelTransport hn hf hfp hγ hx t)
    (fun _ hy ↦ hD.apply_parallelTransport hn hf hfp hγ hy s)

/-- **Independence of the parametrization.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on
a proper `C^(n+1)` map `f : P → B`, `γ` a `C^(n+1)` curve in `B` and `φ : ℝ → ℝ` a `C²` map.
Parallel transport along `γ ∘ φ` from `s` to `t` is parallel transport along `γ` from `φ s` to
`φ t`. No monotonicity of `φ` is assumed. -/
theorem parallelTransport_comp (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (s t : ℝ) :
    hD.parallelTransport (γ ∘ φ) s t = hD.parallelTransport γ (φ s) (φ t) := by
  funext x
  by_cases hx : f x = γ (φ s)
  · have hn' : (1 : ℕ∞ω) ≤ n := mod_cast hn
    have h2 : (2 : ℕ∞ω) ≤ n + 1 := SymplecticGeometry.two_le_add_one_of_one_le hn'
    have hφ' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 φ := hφ.contMDiff
    obtain ⟨c, hc, hh, hγc, rfl⟩ := hD.exists_isHorizontalMap_lift hn hf hfp hγ hx
    have hc' : MDifferentiable 𝓘(ℝ, ℝ) I c := hc.mdifferentiable (zero_lt_one.trans_le hn').ne'
    have hφd : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ := hφ'.mdifferentiable two_ne_zero
    rw [hD.parallelTransport_eq_of_comp_eq hn' (hf.of_le h2) (hγ.of_le h2) hc' hh hγc]
    exact hD.parallelTransport_eq_of_comp_eq hn' (hf.of_le h2) ((hγ.of_le h2).comp hφ')
      (hc'.comp hφd) (hh.comp (fun _ ↦ (hφd _)) (fun _ ↦ hc' _))
      (by rw [← comp_assoc, hγc]) s t
  · rw [hD.parallelTransport_of_ne hx, hD.parallelTransport_of_ne (by simpa using hx)]

/-- **Transport along a concatenation.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a
proper `C^(n+1)` map `f : P → B`, and `γ₁ γ₂` two `C^(n+1)` curves in `B`, the first equal to `y`
on `[1, ∞)` and the second equal to `y` on `(-∞, 0]`. On the fibre over `γ₁ 0`, parallel
transport along their concatenation `TauCeti.curveConcat γ₁ γ₂` from `0` to `1` is transport
along `γ₁` from `0` to `1` followed by transport along `γ₂` from `0` to `1`. -/
theorem parallelTransport_curveConcat (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ₁ γ₂ : ℝ → B} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ₂) {y : B} (h₁ : ∀ t, 1 ≤ t → γ₁ t = y)
    (h₂ : ∀ t ≤ 0, γ₂ t = y) {x : P} (hx : f x = γ₁ 0) :
    hD.parallelTransport (curveConcat γ₁ γ₂) 0 1 x =
      hD.parallelTransport γ₂ 0 1 (hD.parallelTransport γ₁ 0 1 x) := by
  have hn' : (1 : ℕ∞ω) ≤ n := mod_cast hn
  have hf2 : ContMDiff I J 2 f := hf.of_le (SymplecticGeometry.two_le_add_one_of_one_le hn')
  have hx' : f x = curveConcat γ₁ γ₂ 0 := by rw [curveConcat_zero, hx]
  rw [← hD.parallelTransport_parallelTransport hn hf hfp (hγ₁.curveConcat hγ₂ h₁ h₂) hx' (1 / 2)]
  -- On `[0, 1 / 2]` the concatenation is `γ₁` at triple speed, constant after time `1 / 3`.
  have hL : hD.parallelTransport (curveConcat γ₁ γ₂) 0 (1 / 2) x =
      hD.parallelTransport γ₁ 0 1 x := by
    rw [hD.parallelTransport_congr (γ₂ := γ₁ ∘ fun t ↦ 3 * t)
        ((eqOn_curveConcat_left h₁ h₂).mono fun t ht ↦ ?_),
      hD.parallelTransport_comp (φ := fun t ↦ 3 * t) hn hf hfp hγ₁ (by fun_prop), mul_zero,
      ← hD.parallelTransport_parallelTransport hn hf hfp hγ₁ hx 1]
    · refine hD.parallelTransport_of_eqOn_const hn' hf2 (b := y) (fun t ht ↦ h₁ t ?_) _
      rw [uIcc_of_le (by norm_num)] at ht
      exact ht.1
    · rw [uIcc_of_le (by norm_num)] at ht
      exact mem_Iio.2 (by linarith [ht.2])
  -- On `[1 / 2, 1]` it is `γ₂` at triple speed, constant before time `2 / 3`.
  have hR : ∀ z, f z = y → hD.parallelTransport (curveConcat γ₁ γ₂) (1 / 2) 1 z =
      hD.parallelTransport γ₂ 0 1 z := by
    intro z hz
    have hI : uIcc (1 / 2 : ℝ) 1 ⊆ Ioi (1 / 3) := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      exact mem_Ioi.2 (by linarith [ht.1])
    have hc : EqOn γ₂ (fun _ ↦ y) (uIcc (3 * (1 / 2) - 2) 0) := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      exact h₂ t ht.2
    rw [hD.parallelTransport_congr (γ₂ := γ₂ ∘ fun t ↦ 3 * t - 2)
        ((eqOn_curveConcat_right h₁ h₂).mono hI),
      hD.parallelTransport_comp (φ := fun t ↦ 3 * t - 2) hn hf hfp hγ₂ (by fun_prop),
      ← hD.parallelTransport_parallelTransport hn hf hfp hγ₂
        (hz.trans (h₂ _ (by norm_num)).symm) 0, show (3 * 1 - 2 : ℝ) = 1 by norm_num,
      hD.parallelTransport_of_eqOn_const hn' hf2 hc]
  rw [hL, hR _ ((hD.apply_parallelTransport hn hf hfp hγ₁ hx 1).trans (h₁ 1 le_rfl))]

/-- **Flattening a curve at its ends.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a
proper `C^(n+1)` map `f : P → B`, and `γ` a `C^(n+1)` curve in `B`. Parallel transport from `0` to
`1` along `γ ∘ Real.smoothTransition`, which is constant on `(-∞, 0]` and on `[1, ∞)`, is
transport along `γ` from `0` to `1`. -/
theorem parallelTransport_comp_smoothTransition (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) :
    hD.parallelTransport (γ ∘ Real.smoothTransition) 0 1 = hD.parallelTransport γ 0 1 := by
  rw [hD.parallelTransport_comp hn hf hfp hγ Real.smoothTransition.contDiff,
    Real.smoothTransition.zero, Real.smoothTransition.one]

/-- **Transport along two joined curves, flattened at their ends.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and `γ₁ γ₂` two `C^(n+1)` curves in
`B` with `γ₁ 1 = γ₂ 0`. On the fibre over `γ₁ 0`, parallel transport from `0` to `1` along the
concatenation of `γ₁ ∘ Real.smoothTransition` and `γ₂ ∘ Real.smoothTransition` is transport along
`γ₁` from `0` to `1` followed by transport along `γ₂` from `0` to `1`. -/
theorem parallelTransport_curveConcat_comp_smoothTransition (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {γ₁ γ₂ : ℝ → B}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ₂)
    (h : γ₁ 1 = γ₂ 0) {x : P} (hx : f x = γ₁ 0) :
    hD.parallelTransport
        (curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition)) 0 1 x =
      hD.parallelTransport γ₂ 0 1 (hD.parallelTransport γ₁ 0 1 x) := by
  rw [hD.parallelTransport_curveConcat hn hf hfp
      (hγ₁.comp Real.smoothTransition.contDiff.contMDiff)
      (hγ₂.comp Real.smoothTransition.contDiff.contMDiff)
      (fun t ht ↦ by rw [comp_apply, Real.smoothTransition.one_of_one_le ht, h])
      (fun t ht ↦ by rw [comp_apply, Real.smoothTransition.zero_of_nonpos ht])
      (by rwa [comp_apply, Real.smoothTransition.zero]),
    hD.parallelTransport_comp_smoothTransition hn hf hfp hγ₁,
    hD.parallelTransport_comp_smoothTransition hn hf hfp hγ₂]

/-- **Joining two curves.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper
`C^(n+1)` map `f : P → B`, and `γ₁ γ₂` two `C^m` curves in `B`, `n + 1 ≤ m`, with `γ₁ 1 = γ₂ 0`.
There is a `C^m` curve `q` in `B` from `q 0 = γ₁ 0` to `q 1 = γ₂ 1` such that on the fibre over
`γ₁ 0`, parallel transport along `q` from `0` to `1` is transport along `γ₁` from `0` to `1`
followed by transport along `γ₂` from `0` to `1`. Up to homotopy, `q` is `γ₁` followed by `γ₂`:
a path that agrees with `q` on `[0, 1]` is homotopic, relative to its endpoints, to the
concatenation `p₁.trans p₂` of paths that agree with `γ₁` and with `γ₂` on `[0, 1]`. -/
theorem exists_parallelTransport_eq_parallelTransport_parallelTransport (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {m : ℕ∞} (hnm : n + 1 ≤ m)
    {γ₁ γ₂ : ℝ → B} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) J m γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) J m γ₂)
    (h : γ₁ 1 = γ₂ 0) :
    ∃ q : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) J m q ∧ q 0 = γ₁ 0 ∧ q 1 = γ₂ 1 ∧
      (∀ x, f x = γ₁ 0 →
        hD.parallelTransport q 0 1 x =
          hD.parallelTransport γ₂ 0 1 (hD.parallelTransport γ₁ 0 1 x)) ∧
      ∀ {b₀ b₁ b₂ : B} {p₁ : Path b₀ b₁} {p₂ : Path b₁ b₂} {r : Path b₀ b₂},
        (∀ t : unitInterval, p₁ t = γ₁ t) → (∀ t : unitInterval, p₂ t = γ₂ t) →
          (∀ t : unitInterval, r t = q t) → r.Homotopic (p₁.trans p₂) := by
  have hnm' : ((n + 1 : ℕ∞) : ℕ∞ω) ≤ m := mod_cast hnm
  refine ⟨curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition),
    hγ₁.curveConcat_comp_smoothTransition hγ₂ h, ?_, ?_, fun x hx ↦ ?_,
    fun hp₁ hp₂ hr ↦ homotopic_trans_of_apply_eq_curveConcat_comp_smoothTransition hp₁ hp₂ hr⟩
  · rw [curveConcat_zero, comp_apply, Real.smoothTransition.zero]
  · rw [curveConcat_one, comp_apply, Real.smoothTransition.one]
  exact hD.parallelTransport_curveConcat_comp_smoothTransition hn hf hfp (hγ₁.of_le hnm')
    (hγ₂.of_le hnm') h hx

/-- **Transport along a periodization.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a
proper `C^(n+1)` map `f : P → B`, and `γ` a `C^(n+1)` curve in `B` with `γ 0 = γ 1`. Parallel
transport from `0` to `1` along its periodization `t ↦ γ (ρ (fract t))`, `ρ` the collared smooth
transition `TauCeti.collaredSmoothTransition`, is transport along `γ` from `0` to `1`. -/
theorem parallelTransport_comp_collaredSmoothTransition_fract (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) (h : γ 0 = γ 1) :
    hD.parallelTransport (fun t ↦ γ (collaredSmoothTransition (Int.fract t))) 0 1 =
      hD.parallelTransport γ 0 1 := by
  rw [hD.parallelTransport_congr ((eqOn_comp_collaredSmoothTransition_fract h).mono
      (uIcc_of_le zero_le_one).subset),
    hD.parallelTransport_comp hn hf hfp hγ (contDiff_collaredSmoothTransition (by norm_cast)),
    collaredSmoothTransition_zero, collaredSmoothTransition_one]

/-- **Transport around a loop concatenation.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`,
on a proper `C^(n+1)` map `f : P → B`, and `γ₁ γ₂` two `C^(n+1)` curves in `B` with
`γ₁ 1 = γ₂ 0` and `γ₂ 1 = γ₁ 0`. On the fibre over `γ₁ 0`, parallel transport from `0` to `1`
along the loop concatenation `SymplecticGeometry.loopConcat γ₁ γ₂` is transport along `γ₁` from
`0` to `1` followed by transport along `γ₂` from `0` to `1`. -/
theorem parallelTransport_loopConcat (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ₁ γ₂ : ℝ → B} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ₂) (h₁ : γ₁ 1 = γ₂ 0) (h₂ : γ₂ 1 = γ₁ 0) {x : P}
    (hx : f x = γ₁ 0) :
    hD.parallelTransport (SymplecticGeometry.loopConcat γ₁ γ₂) 0 1 x =
      hD.parallelTransport γ₂ 0 1 (hD.parallelTransport γ₁ 0 1 x) := by
  have hφ₁ {k : ℕ∞} : ContDiff ℝ k fun r : ℝ ↦ Real.smoothTransition (2 * r - 1) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hφ₂ {k : ℕ∞} : ContDiff ℝ k fun r : ℝ ↦ Real.smoothTransition (2 * r) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  rw [hD.parallelTransport_congr
      ((SymplecticGeometry.eqOn_loopConcat h₂).mono (uIcc_of_le zero_le_one).subset),
    hD.parallelTransport_curveConcat hn hf hfp (hγ₁.comp hφ₁.contMDiff) (hγ₂.comp hφ₂.contMDiff)
      (y := γ₁ 1) (fun t ht ↦ by rw [comp_apply, Real.smoothTransition.one_of_one_le (by linarith)])
      (fun t ht ↦ by rw [comp_apply, Real.smoothTransition.zero_of_nonpos (by linarith), h₁])
      (by rwa [comp_apply, Real.smoothTransition.zero_of_nonpos (by norm_num)]),
    hD.parallelTransport_comp hn hf hfp hγ₁ hφ₁, hD.parallelTransport_comp hn hf hfp hγ₂ hφ₂]
  norm_num [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le]

/-- **The loop of two paths.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper
`C^(n+1)` map `f : P → B`, and `γ₁ γ₂` two `C^m` curves in `B`, `n + 1 ≤ m`, with the same values
at `0` and at `1`. There is a `C^m` curve `δ` in `B`, `1`-periodic, with `δ 0 = γ₁ 0`, such that on
the fibre over `γ₁ 0` parallel transport along `δ` from `0` to `1` is transport along `γ₁` from `0`
to `1` followed by transport along `γ₂` from `1` back to `0`. Up to homotopy, `δ` is `γ₁`
followed by `γ₂` run backwards: a loop that agrees with `δ` on `[0, 1]` is homotopic, relative to
its endpoints, to `p₁.trans p₂.symm` for paths `p₁` and `p₂` that agree with `γ₁` and with `γ₂`
on `[0, 1]`. -/
theorem exists_periodic_parallelTransport_eq (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {m : ℕ∞} (hnm : n + 1 ≤ m)
    {γ₁ γ₂ : ℝ → B} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) J m γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) J m γ₂)
    (h₀ : γ₁ 0 = γ₂ 0) (h₁ : γ₁ 1 = γ₂ 1) :
    ∃ δ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) J m δ ∧ Periodic δ 1 ∧ δ 0 = γ₁ 0 ∧
      (∀ x, f x = γ₁ 0 →
        hD.parallelTransport δ 0 1 x =
          hD.parallelTransport γ₂ 1 0 (hD.parallelTransport γ₁ 0 1 x)) ∧
      ∀ {b₀ b₁ : B} {p₁ p₂ : Path b₀ b₁} {r : Path b₀ b₀},
        (∀ t : unitInterval, p₁ t = γ₁ t) → (∀ t : unitInterval, p₂ t = γ₂ t) →
          (∀ t : unitInterval, r t = δ t) → r.Homotopic (p₁.trans p₂.symm) := by
  have hnm' : ((n + 1 : ℕ∞) : ℕ∞ω) ≤ m := mod_cast hnm
  -- The loop concatenation of `γ₁` and of `γ₂` run backwards.
  have hr : ContDiff ℝ ∞ fun t : ℝ ↦ 1 - t := by fun_prop
  have hγ₂' : ContMDiff 𝓘(ℝ, ℝ) J m (γ₂ ∘ fun t ↦ 1 - t) :=
    hγ₂.comp (hr.of_le (mod_cast le_top)).contMDiff
  have hj₁ : γ₁ 1 = (γ₂ ∘ fun t ↦ 1 - t) 0 := by rw [comp_apply, sub_zero, h₁]
  have hj₂ : (γ₂ ∘ fun t ↦ 1 - t) 1 = γ₁ 0 := by rw [comp_apply, sub_self, h₀]
  refine ⟨SymplecticGeometry.loopConcat γ₁ (γ₂ ∘ fun t ↦ 1 - t), hγ₁.loopConcat hγ₂' hj₁ hj₂,
    SymplecticGeometry.loopConcat_periodic _ _, SymplecticGeometry.loopConcat_zero _ _,
    fun x hx ↦ ?_, fun hp₁ hp₂ hr ↦ SymplecticGeometry.homotopic_trans_of_apply_eq_loopConcat hp₁
      (fun t ↦ by rw [Path.symm_apply, comp_apply, hp₂, unitInterval.coe_symm_eq, comp_apply]) hr⟩
  rw [hD.parallelTransport_loopConcat hn hf hfp (hγ₁.of_le hnm') (hγ₂'.of_le hnm') hj₁ hj₂ hx,
    hD.parallelTransport_comp (φ := fun t ↦ 1 - t) hn hf hfp (hγ₂.of_le hnm')
      (hr.of_le (by norm_cast)),
    sub_zero, sub_self]

/-- **Holonomy conjugated by a path.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a
proper `C^(n+1)` map `f : P → B`, `γ` a `C^m` curve in `B`, `n + 1 ≤ m`, with `γ 1 = γ 0`, and
`c` a `C^m` curve with `c 1 = γ 0`. There is a `C^m` curve `δ`, `1`-periodic with `δ 0 = c 0`,
such that on the fibre over `c 0`, transport along `δ` from `0` to `1` followed by transport along
`c` from `0` to `1` is transport along `c` from `0` to `1` followed by transport along `γ` from
`0` to `1`: `δ` runs along `c`, around `γ` and back along `c`. Up to homotopy it is that loop: a
loop that agrees with `δ` on `[0, 1]` is homotopic, relative to its endpoints, to
`p.trans (g.trans p.symm)` for paths `p` and `g` that agree with `c` and with `γ` on `[0, 1]`. -/
theorem exists_periodic_parallelTransport_parallelTransport_eq (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {m : ℕ∞} (hnm : n + 1 ≤ m)
    {c γ : ℝ → B} (hc : ContMDiff 𝓘(ℝ, ℝ) J m c) (hγ : ContMDiff 𝓘(ℝ, ℝ) J m γ)
    (hγ₁ : γ 1 = γ 0) (hcγ : c 1 = γ 0) :
    ∃ δ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) J m δ ∧ Periodic δ 1 ∧ δ 0 = c 0 ∧
      (∀ x, f x = c 0 →
        hD.parallelTransport c 0 1 (hD.parallelTransport δ 0 1 x) =
          hD.parallelTransport γ 0 1 (hD.parallelTransport c 0 1 x)) ∧
      ∀ {b₀ b₁ : B} {p : Path b₀ b₁} {g : Path b₁ b₁} {r : Path b₀ b₀},
        (∀ t : unitInterval, p t = c t) → (∀ t : unitInterval, g t = γ t) →
          (∀ t : unitInterval, r t = δ t) → r.Homotopic (p.trans (g.trans p.symm)) := by
  have hnm' : ((n + 1 : ℕ∞) : ℕ∞ω) ≤ m := mod_cast hnm
  have hc' := hc.of_le hnm'
  have hγ' := hγ.of_le hnm'
  -- The curve `q`: along `c`, then around `γ`.
  obtain ⟨q, hq, hq0, hq1, hqT, hqH⟩ :=
    hD.exists_parallelTransport_eq_parallelTransport_parallelTransport hn hf hfp hnm hc hγ hcγ
  -- The loop `δ`: along `q`, and back along `c`.
  obtain ⟨δ, hδ, hδp, hδ0, hδT, hδH⟩ := hD.exists_periodic_parallelTransport_eq hn hf hfp hnm hq hc
    hq0 (hq1.trans (hγ₁.trans hcγ.symm))
  refine ⟨δ, hδ, hδp, hδ0.trans hq0, fun x hx ↦ ?_, fun {b₀ b₁} p g r hp hg hr ↦ ?_⟩
  swap
  · -- The restriction of `q` to `[0, 1]`, a path from `b₀` to `b₁`.
    let Q : Path b₀ b₁ :=
      { toFun := fun t ↦ q t
        continuous_toFun := hq.continuous.comp continuous_subtypeVal
        source' := by simpa [hq0] using (hp 0).symm
        target' := by simpa [hq1, hγ₁, ← hcγ] using (hp 1).symm }
    exact (hδH (p₁ := Q) (fun _ ↦ rfl) hp hr).trans
      (((hqH hp hg fun _ ↦ rfl).hcomp (Path.Homotopic.refl _)).trans
        (Path.Homotopic.trans_assoc p g p.symm))
  have hy : f (hD.parallelTransport c 0 1 x) = γ 0 :=
    (hD.apply_parallelTransport hn hf hfp hc' hx 1).trans hcγ
  have hz : f (hD.parallelTransport γ 0 1 (hD.parallelTransport c 0 1 x)) = c 1 :=
    (hD.apply_parallelTransport hn hf hfp hγ' hy 1).trans (hγ₁.trans hcγ.symm)
  rw [hδT x (hx.trans hq0.symm), hqT x hx,
    hD.parallelTransport_parallelTransport hn hf hfp hc' hz, parallelTransport_self]

end Proper

end IsEhresmannConnection

end TauCeti

end
