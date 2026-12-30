/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Geometry.Manifold.Flow.Complete
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Flow.Parametric
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.TimeChange
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Basic
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Smoothness of the level-crossing time of a complete flow

Let `v` be a complete `C^n` vector field (`1 ≤ n`) on a boundaryless manifold modelled on a
Banach space, and `Φ` its flow as a Mathlib `Flow` (such as `TauCeti.globalFlow v`; the results
take `flowOf v = ⇑Φ`, which `TauCeti.flowOf_eq_globalFlow` provides). Let `g : M → ℝ`, and let
the orbits through a neighbourhood of `x` meet the level `{g = c}` at most once; suppose that the
orbit of `x` reaches the level at the time `T = Flow.levelCrossingTime Φ g c x`, at a point `Φ T x`
where `g` is `C^n` with `dg (v) ≠ 0`. Then near `x` the crossing time agrees with the hitting time
`TauCeti.flowHittingTime v g T x` of that level, which is `C^n` by the implicit function theorem.
Hence the crossing time, and the map `y ↦ Φ (Flow.levelCrossingTime Φ g c y) y` into the level,
are `C^n` near `x`.

No new implicit function argument is needed. The hitting time carries the points near `x` into the
level (`TauCeti.eventually_flowHittingTime`), and on an orbit that meets the level at most once the
crossing time is the only time spent on the level (`Flow.levelCrossingTime_eq_of_subsingleton`,
from Tau Ceti's `Flow.apply_flow_levelCrossingTime`). Tau Ceti's
`TauCeti.contMDiffAt_flowHittingTime` and `TauCeti.contMDiffAt_flowOf_comp` then give the
smoothness. The same eventual equality identifies the map to the level near `x` with Tau Ceti's
transition `TauCeti.flowTransition v g T x`, so the kernel of its derivative at `x` is the line
through `v x`: it contains `v x` by `TauCeti.mfderiv_flowTransition_apply_eq_zero`, and nothing
else, by `TauCeti.ker_mfderiv_flowTransition_le_span`.

When the field crosses the level upwards (`0 < dg (v)` on it), each orbit meets the level at most
once (`TauCeti.subsingleton_setOfPred_flow_apply_eq_of_mvfderiv_pos`, from
`IsMIntegralCurve.subsingleton_setOfPred_apply_eq_of_mvfderiv_pos`), and the points whose
orbits meet it form an open set: just before and just after its crossing an orbit lies on either
side of the level, so the nearby orbits do too, and they cross it in between by the intermediate
value theorem. For a `C^n` function `g`, the crossing time and the crossing point of such a level
are then `C^n` on that open set, and the kernel of the derivative of the map to the level at
each of its points is the line through the field. The openness, the uniqueness and the
smoothness hold as well when the level is crossed upwards only inside an open
set `O` that the flow preserves, for the points of `O`: their orbits stay in `O`.

The level may also move. Let `U` be an open set of values with `dg (v) > 0` on `g ⁻¹' U`. Then
the crossing time `(y, s) ↦ Flow.levelCrossingTime Φ g s y`, and the point reached on the level,
are `C^n` on the pairs `(y, s)` with `s ∈ U` whose orbit meets the level `{g = s}`. The proof
makes the level a coordinate. On `ℝ × M`, the vertical field `TauCeti.verticalField` of the
constant family `v` is `(s, y) ↦ (0, v y)`; it is complete when `v` is
(`TauCeti.isCompleteVectorField_verticalField`), and its flow is the product `Flow.prod` of the
identity flow and `Φ` (`TauCeti.flowOf_verticalField_const`). Along the orbit of `(s, y)`, the
function `(r, z) ↦ -r + g z` vanishes at the times at which the orbit of `y` lies on the level
`{g = s}`, so both orbits have the same crossing time (`Flow.levelCrossingTime_congr`). Its
derivative along the vertical field is `dg (v)` (`TauCeti.mvfderiv_comp_fst_add_comp_snd_apply`),
and the orbits from a neighbourhood of `(s, y)` meet its zero level at most once since `U` is
open, so `TauCeti.contMDiffAt_levelCrossingTime` applies on `ℝ × M`. These steps, uniqueness of
the crossing along each orbit and then the implicit function theorem through
`TauCeti.contMDiffAt_levelCrossingTime`, adapt those of the library's
`TauCeti.MorseChart.exists_radial_extension_levelCrossingTime` (`Morse/Core/CrossingTime.lean`)
to a level that moves.

Finally, let `S` be a set invariant under a flow `φ`, along whose orbits `f` strictly decreases,
and each of whose orbits meets the levels `c` and `c'`, so that Tau Ceti's
`Flow.levelSliceHomeomorph` follows the flow from `S ∩ {f = c}` to `S ∩ {f = c'}`. If the two
slices carry manifold structures for which their inclusions are `C^n` smooth embeddings, and the
maps to each level are `C^n` at the points of the other slice, as the results above give near a
transverse crossing, then that homeomorphism is a `C^n` diffeomorphism. A map into a smoothly
embedded slice is `C^n` when its composite with the inclusion is (Tau Ceti's
`Manifold.IsSmoothEmbedding.contMDiff_iff_comp`), and that composite is the map to the level
restricted to the other slice.

## Main results

* `TauCeti.levelCrossingTime_eventuallyEq_flowHittingTime`: near a point whose orbit crosses the
  level transversally, the crossing time is the hitting time of the level.
* `TauCeti.ker_mfderiv_flow_levelCrossingTime`: the derivative of the map to the level has kernel
  the line through the field.
* `TauCeti.contMDiffAt_levelCrossingTime`, `TauCeti.contMDiffOn_levelCrossingTime`: the crossing
  time is `C^n` where the crossing is transverse.
* `TauCeti.contMDiffAt_flow_levelCrossingTime`, `TauCeti.contMDiffOn_flow_levelCrossingTime`: so
  is the map that flows each point to the point where its orbit crosses the level.
* `TauCeti.mfderiv_flow_levelCrossingTime_apply`: the derivative of that map is the derivative of
  the flow at the crossing time plus the derivative of the crossing time times the field.
* `TauCeti.mvfderiv_levelCrossingTime_apply`: the derivative of the crossing time sends `u` to
  `-dg (DΦ_T u) / dg (v)`, both taken at the crossing point.
* `TauCeti.mvfderiv_levelCrossingTime_apply_self`: the derivative of the crossing time along the
  field is `-1`.
* `TauCeti.subsingleton_setOfPred_flow_apply_eq_of_mvfderiv_pos`: each orbit meets a level crossed
  upwards at most once.
* `TauCeti.isOpen_setOfPred_exists_flow_apply_eq`: the points whose orbits meet a level crossed
  upwards form an open set.
* `TauCeti.contMDiffAt_levelCrossingTime_of_mvfderiv_pos`,
  `TauCeti.contMDiffOn_levelCrossingTime_of_mvfderiv_pos`,
  `TauCeti.contMDiffAt_flow_levelCrossingTime_of_mvfderiv_pos` and
  `TauCeti.contMDiffOn_flow_levelCrossingTime_of_mvfderiv_pos`: for a `C^n` function, the crossing
  time and the crossing point of a level crossed upwards are `C^n` at each point of that open
  set, and on it.
* `TauCeti.isOpen_inter_setOfPred_exists_flow_apply_eq`,
  `TauCeti.isOpen_inter_setOfPred_exists_flow_apply_eq_of_isInvariant`,
  `TauCeti.subsingleton_setOfPred_flow_apply_eq_of_isInvariant`,
  `TauCeti.contMDiffOn_levelCrossingTime_of_isInvariant` and
  `TauCeti.contMDiffOn_flow_levelCrossingTime_of_isInvariant`: the same when the level is crossed
  upwards only inside an open set `O` invariant under the flow, for the points of `O` whose orbits
  meet it.
* `TauCeti.ker_mfderiv_flow_levelCrossingTime_of_mvfderiv_pos`: the derivative of the map to a
  level crossed upwards has kernel the line through the field.
* `TauCeti.isCompleteVectorField_verticalField`, `TauCeti.flowOf_verticalField_const`: the
  vertical field of a family of complete fields is complete, and that of a constant family has
  the product flow.
* `TauCeti.contMDiffAt_levelCrossingTime_prod`, `TauCeti.contMDiffOn_levelCrossingTime_prod`,
  `TauCeti.contMDiffAt_flow_levelCrossingTime_prod` and
  `TauCeti.contMDiffOn_flow_levelCrossingTime_prod`: the crossing time and the crossing point of a
  moving level are `C^n` in the point and the level.
* `Flow.contMDiff_levelSliceHomeomorph`, `Flow.levelSliceDiffeomorph`: following the flow
  between two smoothly embedded level slices of an invariant set is a `C^n` diffeomorphism.

## References

* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §1
  (transversal sections and the Poincaré map).
-/

public section

open Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {Φ : Flow ℝ M} {g : M → ℝ} {c : ℝ} {x : M}

omit [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- **Orbits in an invariant open set that cross an upward level form an open set.** Let the
orbits of the flow `Φ` be integral curves of `v`, let `O` be an open set invariant under `Φ`, and
let `g` be continuous, and differentiable with `dg (v) > 0` at each point of `O` on the level
`{g = c}`. Then the set of points of `O` whose orbits meet that level is open. -/
theorem isOpen_inter_setOfPred_exists_flow_apply_eq {O : Set M} (hO : IsOpen O)
    (hOinv : IsInvariant Φ O) (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) v)
    (hg : Continuous g)
    (hgv : ∀ x ∈ O, g x = c → MDifferentiableAt I 𝓘(ℝ) g x ∧ 0 < mvfderiv I g x (v x)) :
    IsOpen (O ∩ {x | ∃ t, g (Φ t x) = c}) := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨hxO, t, ht⟩ ↦ ?_
  have hcont (s : ℝ) : Continuous fun y ↦ g (Φ s y) :=
    hg.comp (Φ.continuous_toFun _)
  have horb (y : M) : Continuous fun s ↦ g (Φ s y) :=
    hg.comp (Φ.continuous_eval_const _)
  -- The orbit of `x` stays in `O`, where the level is crossed upwards, so it is below the level
  -- just before `t` and above it just after; so are the orbits of the nearby points of `O`, which
  -- then cross the level in between.
  have hgv' (s : ℝ) (hs : g (Φ s x) = c) := hgv _ (hOinv s hxO) hs
  have hlo := (hΦ x).apply_lt_of_apply_le (f := g) (horb x) hgv' ht.le (sub_one_lt t)
  have hhi := (hΦ x).lt_apply_of_le_apply (f := g) (horb x) hgv' ht.ge (lt_add_one t)
  filter_upwards [hO.mem_nhds hxO, (hcont (t - 1)).continuousAt.eventually (gt_mem_nhds hlo),
    (hcont (t + 1)).continuousAt.eventually (lt_mem_nhds hhi)] with y hyO hy₁ hy₂
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith : t - 1 ≤ t + 1)
    (horb y).continuousOn ⟨hy₁.le, hy₂.le⟩
  exact ⟨hyO, s, hs⟩

omit [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- **Orbits that cross an upward level form an open set.** Let the orbits of the flow `Φ` be
integral curves of `v`, and let `g` be continuous, and differentiable with `dg (v) > 0` at each
point of the level `{g = c}`. Then the set of points whose orbits meet that level is open. -/
theorem isOpen_setOfPred_exists_flow_apply_eq (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) v)
    (hg : Continuous g)
    (hgv : ∀ x, g x = c → MDifferentiableAt I 𝓘(ℝ) g x ∧ 0 < mvfderiv I g x (v x)) :
    IsOpen {x | ∃ t, g (Φ t x) = c} := by
  simpa using isOpen_inter_setOfPred_exists_flow_apply_eq isOpen_univ (fun _ _ _ ↦ trivial) hΦ hg
    fun x _ ↦ hgv x

/-- **The crossing time is a hitting time.** Let `v` be a complete `C¹` field with flow `Φ`, and
let the orbits through a neighbourhood of `x` meet the level `{g = c}` at most once. If the orbit
of `x` meets the level `{g = c}`, at the time `T`, at a point where `g` is `C¹` and `dg (v) ≠ 0`,
then near `x` the time at which orbits cross the level is the hitting time
`flowHittingTime v g T x`. -/
theorem levelCrossingTime_eventuallyEq_flowHittingTime
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hcomplete : IsCompleteVectorField v)
    (hΦ : flowOf v = ⇑Φ) (huniq : ∀ᶠ y in 𝓝 x, {t | g (Φ t y) = c}.Subsingleton)
    (hx : ∃ t, g (Φ t x) = c)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g (Φ (Flow.levelCrossingTime Φ g c x) x))
    (hgv : mvfderiv I g (Φ (Flow.levelCrossingTime Φ g c x) x)
      (v (Φ (Flow.levelCrossingTime Φ g c x) x)) ≠ 0) :
    Flow.levelCrossingTime Φ g c =ᶠ[𝓝 x]
      flowHittingTime v g (Flow.levelCrossingTime Φ g c x) x := by
  set T := Flow.levelCrossingTime Φ g c x
  have hc : g (Φ T x) = c := Flow.apply_flow_levelCrossingTime hx
  rw [← hΦ] at hg hgv
  filter_upwards [eventually_flowHittingTime hv (hcomplete.mem_flowDomain T x) hg hgv, huniq]
    with y hy huniq_y
  have hyc : g (Φ (flowHittingTime v g T x y) y) = c := by rw [← hc, ← hΦ, hy.2]
  exact Flow.levelCrossingTime_eq_of_subsingleton huniq_y hyc

/-- **The map to the level is a transition.** Under the hypotheses of
`TauCeti.levelCrossingTime_eventuallyEq_flowHittingTime`, near `x` the map
`y ↦ Φ (Flow.levelCrossingTime Φ g c y) y` is the transition `flowTransition v g T x` to the
section through the crossing point, with `T = Flow.levelCrossingTime Φ g c x`. -/
theorem flow_levelCrossingTime_eventuallyEq_flowTransition
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hcomplete : IsCompleteVectorField v)
    (hΦ : flowOf v = ⇑Φ) (huniq : ∀ᶠ y in 𝓝 x, {t | g (Φ t y) = c}.Subsingleton)
    (hx : ∃ t, g (Φ t x) = c)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g (Φ (Flow.levelCrossingTime Φ g c x) x))
    (hgv : mvfderiv I g (Φ (Flow.levelCrossingTime Φ g c x) x)
      (v (Φ (Flow.levelCrossingTime Φ g c x) x)) ≠ 0) :
    (fun y ↦ Φ (Flow.levelCrossingTime Φ g c y) y) =ᶠ[𝓝 x]
      flowTransition v g (Flow.levelCrossingTime Φ g c x) x := by
  filter_upwards [levelCrossingTime_eventuallyEq_flowHittingTime hv hcomplete hΦ huniq hx hg
    hgv] with y hy
  rw [flowTransition_apply, hy, hΦ]

/-- **The kernel of the derivative of the map to the level.** Let `v` be a complete `C¹` field on a
manifold without boundary, with flow `Φ`, and let the orbits through a neighbourhood of `x` meet
the level `{g = c}` at most once. If the orbit of `x` meets the level at a point where `g` is `C¹`
and `dg (v) ≠ 0`, then the derivative at `x` of `y ↦ Φ (Flow.levelCrossingTime Φ g c y) y` has
kernel the line spanned by `v x`. -/
theorem ker_mfderiv_flow_levelCrossingTime
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hcomplete : IsCompleteVectorField v)
    (hΦ : flowOf v = ⇑Φ) (huniq : ∀ᶠ y in 𝓝 x, {t | g (Φ t y) = c}.Subsingleton)
    (hx : ∃ t, g (Φ t x) = c)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g (Φ (Flow.levelCrossingTime Φ g c x) x))
    (hgv : mvfderiv I g (Φ (Flow.levelCrossingTime Φ g c x) x)
      (v (Φ (Flow.levelCrossingTime Φ g c x) x)) ≠ 0) :
    (mfderiv I I (fun y ↦ Φ (Flow.levelCrossingTime Φ g c y) y) x).ker = ℝ ∙ v x := by
  set T := Flow.levelCrossingTime Φ g c x
  have hF := flow_levelCrossingTime_eventuallyEq_flowTransition hv hcomplete hΦ huniq hx hg hgv
  have hT := hcomplete.mem_flowDomain T x
  rw [← hΦ] at hg hgv
  have hD (w : TangentSpace I x) :
      mfderiv I I (fun y ↦ Φ (Flow.levelCrossingTime Φ g c y) y) x w =
        mfderiv I I (flowTransition v g T x) x w :=
    hF.mfderiv_apply_eq w
  refine le_antisymm (fun w hw ↦ ker_mfderiv_flowTransition_le_span (g := g) hv hT ?_) ?_
  · rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hD]
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hD,
      mfderiv_flowTransition_apply_eq_zero hv hT hg hgv]
    rfl

omit [CompleteSpace E] in
/-- **Orbits in an invariant set cross an upward level at most once.** Let `v` be a complete
`C¹` field with flow `Φ`, `O` a set invariant under `Φ`, and let `g` be differentiable with
`dg (v) > 0` at each point of `O` on the level `{g = c}`. Then the orbit of each point `y ∈ O`
meets that level at most once. -/
theorem subsingleton_setOfPred_flow_apply_eq_of_isInvariant
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hcomplete : IsCompleteVectorField v)
    (hΦ : flowOf v = ⇑Φ) (hg : MDifferentiable I 𝓘(ℝ) g) {O : Set M} (hOinv : IsInvariant Φ O)
    (hgv : ∀ y ∈ O, g y = c → 0 < mvfderiv I g y (v y)) {y : M} (hy : y ∈ O) :
    {t | g (Φ t y) = c}.Subsingleton := by
  have hcurve := isMIntegralCurve_flow_of_flowOf_eq hv hcomplete hΦ y
  exact hcurve.subsingleton_setOfPred_apply_eq_of_mvfderiv_pos (f := g)
    (hg.continuous.comp hcurve.continuous) fun t ht ↦ ⟨hg _, hgv _ (hOinv t hy) ht⟩

omit [CompleteSpace E] in
/-- **Orbits in an invariant open set that cross an upward level form an open set.** The form
of `TauCeti.isOpen_inter_setOfPred_exists_flow_apply_eq` for the flow `Φ` of a complete `C¹` field
`v` and a differentiable function `g`. -/
theorem isOpen_inter_setOfPred_exists_flow_apply_eq_of_isInvariant
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hcomplete : IsCompleteVectorField v)
    (hΦ : flowOf v = ⇑Φ) (hg : MDifferentiable I 𝓘(ℝ) g) {O : Set M} (hO : IsOpen O)
    (hOinv : IsInvariant Φ O) (hgv : ∀ y ∈ O, g y = c → 0 < mvfderiv I g y (v y)) :
    IsOpen (O ∩ {x | ∃ t, g (Φ t x) = c}) := by
  exact isOpen_inter_setOfPred_exists_flow_apply_eq hO hOinv
    (isMIntegralCurve_flow_of_flowOf_eq hv hcomplete hΦ) hg.continuous
    fun x hx hxc ↦ ⟨hg x, hgv x hx hxc⟩

omit [CompleteSpace E] in
/-- **Orbits cross an upward level at most once.** Let `v` be a complete `C¹` field with flow
`Φ`, and let `g` be differentiable with `dg (v) > 0` at each point of the level `{g = c}`.
Then the orbit of each point `y` meets that level at most once. -/
theorem subsingleton_setOfPred_flow_apply_eq_of_mvfderiv_pos
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hcomplete : IsCompleteVectorField v)
    (hΦ : flowOf v = ⇑Φ) (hg : MDifferentiable I 𝓘(ℝ) g)
    (hgv : ∀ y, g y = c → 0 < mvfderiv I g y (v y)) (y : M) :
    {t | g (Φ t y) = c}.Subsingleton :=
  subsingleton_setOfPred_flow_apply_eq_of_isInvariant hv hcomplete hΦ hg (O := Set.univ)
    (fun _ _ _ ↦ trivial) (fun y _ ↦ hgv y) (Set.mem_univ y)

/-- **The kernel of the derivative of the map to an upward level.** Let `v` be a complete `C¹`
field on a manifold without boundary, with flow `Φ`, and let `g` be `C¹` with `dg (v) > 0` at
each point of the level `{g = c}`. If the orbit of `x` meets the level, then the derivative at `x`
of `y ↦ Φ (Flow.levelCrossingTime Φ g c y) y` has kernel the line spanned by `v x`. -/
theorem ker_mfderiv_flow_levelCrossingTime_of_mvfderiv_pos
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hcomplete : IsCompleteVectorField v)
    (hΦ : flowOf v = ⇑Φ) (hg : ContMDiff I 𝓘(ℝ) 1 g)
    (hgv : ∀ y, g y = c → 0 < mvfderiv I g y (v y)) (hx : ∃ t, g (Φ t x) = c) :
    (mfderiv I I (fun y ↦ Φ (Flow.levelCrossingTime Φ g c y) y) x).ker = ℝ ∙ v x :=
  ker_mfderiv_flow_levelCrossingTime hv hcomplete hΦ
    (Eventually.of_forall (subsingleton_setOfPred_flow_apply_eq_of_mvfderiv_pos hv hcomplete hΦ
      (hg.mdifferentiable one_ne_zero) hgv))
    hx (hg _) (hgv _ (Flow.apply_flow_levelCrossingTime hx)).ne'

/-! ### The vertical field of a family of complete fields -/

omit [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- **The vertical field of complete fields is complete.** If each field `v a` of a family indexed
by `N` is complete, so is the vertical field `(a, y) ↦ (0, v a y)` on `N × M`. -/
theorem isCompleteVectorField_verticalField {F G N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N]
    [ChartedSpace G N] [IsManifold J 1 N] {v : N → (x : M) → TangentSpace I x}
    (h : ∀ a, IsCompleteVectorField (v a)) : IsCompleteVectorField (verticalField J v) :=
  isCompleteVectorField_iff_maximalIntegralCurveInterval.2 fun z ↦ by
    rw [maximalIntegralCurveInterval_verticalField]
    exact (h z.1).maximalIntegralCurveInterval_eq_univ z.2

omit [CompleteSpace E] [BoundarylessManifold I M] in
/-- **The flow of a constant vertical field.** If `v` is a `C¹` field with flow `Φ`, the flow of
the vertical field `(a, y) ↦ (0, v y)` on `N × M` is the product of the identity flow of `N` and
`Φ`. -/
theorem flowOf_verticalField_const {F G N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N]
    [ChartedSpace G N] [IsManifold J 1 N]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hΦ : flowOf v = ⇑Φ) :
    flowOf (verticalField J fun _ : N ↦ v) = ⇑((Flow.id ℝ N).prod Φ) := by
  funext t z
  rw [flowOf_verticalField hv, hΦ, Flow.prod_apply, Flow.id_apply, id_eq]

variable {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
  (hv : CMDiff n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hcomplete : IsCompleteVectorField v)
  (hΦ : flowOf v = ⇑Φ)
include hn hv hcomplete hΦ

/-- **The crossing time is `C^n` where the crossing is transverse.** Let `v` be a complete `C^n`
field (`1 ≤ n`) with flow `Φ`, and let the orbits through a neighbourhood of `x` meet the
level `{g = c}` at most once. If the orbit of `x` meets the level at a point where `g` is `C^n`
and `dg (v) ≠ 0`, then the time `Flow.levelCrossingTime Φ g c` at which orbits cross the level
is `C^n` at `x`. -/
theorem contMDiffAt_levelCrossingTime
    (huniq : ∀ᶠ y in 𝓝 x, {t | g (Φ t y) = c}.Subsingleton)
    (hx : ∃ t, g (Φ t x) = c)
    (hg : ContMDiffAt I 𝓘(ℝ) n g (Φ (Flow.levelCrossingTime Φ g c x) x))
    (hgv : mvfderiv I g (Φ (Flow.levelCrossingTime Φ g c x) x)
      (v (Φ (Flow.levelCrossingTime Φ g c x) x)) ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) n (Flow.levelCrossingTime Φ g c) x := by
  have hn' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have heq := levelCrossingTime_eventuallyEq_flowHittingTime (hv.of_le hn') hcomplete hΦ huniq hx
    (hg.of_le hn') hgv
  rw [← hΦ] at hg
  exact (contMDiffAt_flowHittingTime hn hv hg).congr_of_eventuallyEq heq

omit hn hv hcomplete hΦ in
/-- **The derivative of the map to the level.** Under the hypotheses of
`TauCeti.ker_mfderiv_flow_levelCrossingTime`, write `τ` for the crossing time
`Flow.levelCrossingTime Φ g c`. Then the derivative at `x` of `y ↦ Φ (τ y) y` sends `u` to
`dτ u • v + DΦ_{τ x} u`, with `v` taken at the crossing point `Φ (τ x) x`. -/
theorem mfderiv_flow_levelCrossingTime_apply
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hcomplete : IsCompleteVectorField v)
    (hΦ : flowOf v = ⇑Φ) (huniq : ∀ᶠ y in 𝓝 x, {t | g (Φ t y) = c}.Subsingleton)
    (hx : ∃ t, g (Φ t x) = c)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g (Φ (Flow.levelCrossingTime Φ g c x) x))
    (hgv : mvfderiv I g (Φ (Flow.levelCrossingTime Φ g c x) x)
      (v (Φ (Flow.levelCrossingTime Φ g c x) x)) ≠ 0) (u : TangentSpace I x) :
    mfderiv I I (fun y ↦ Φ (Flow.levelCrossingTime Φ g c y) y) x u =
      mvfderiv I (Flow.levelCrossingTime Φ g c) x u •
          v (Φ (Flow.levelCrossingTime Φ g c x) x) +
        mfderiv I I (Φ (Flow.levelCrossingTime Φ g c x)) x u := by
  have hτ := contMDiffAt_levelCrossingTime le_rfl hv hcomplete hΦ huniq hx hg hgv
  rw [← hΦ]
  exact mfderiv_flowOf_timeChange_apply hv (hτ.mdifferentiableAt one_ne_zero)
    (hcomplete.mem_flowDomain _ x) u

omit hn hv hcomplete hΦ in
/-- **The crossing time decreases at unit rate along the field.** Under the hypotheses of
`TauCeti.ker_mfderiv_flow_levelCrossingTime`, the derivative at `x` of the crossing time
`Flow.levelCrossingTime Φ g c` in the direction `v x` is `-1`: moving the starting point forward
along its orbit shortens the time to the level by the same amount. -/
theorem mvfderiv_levelCrossingTime_apply_self
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hcomplete : IsCompleteVectorField v)
    (hΦ : flowOf v = ⇑Φ) (huniq : ∀ᶠ y in 𝓝 x, {t | g (Φ t y) = c}.Subsingleton)
    (hx : ∃ t, g (Φ t x) = c)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g (Φ (Flow.levelCrossingTime Φ g c x) x))
    (hgv : mvfderiv I g (Φ (Flow.levelCrossingTime Φ g c x) x)
      (v (Φ (Flow.levelCrossingTime Φ g c x) x)) ≠ 0) :
    mvfderiv I (Flow.levelCrossingTime Φ g c) x (v x) = -1 := by
  set T := Flow.levelCrossingTime Φ g c x
  -- The derivative of the map to the level kills `v x`, and the derivative of the flow carries
  -- `v x` to the field at the crossing point, which does not vanish.
  have hker : v x ∈ (mfderiv I I (fun y ↦ Φ (Flow.levelCrossingTime Φ g c y) y) x).ker := by
    rw [ker_mfderiv_flow_levelCrossingTime hv hcomplete hΦ huniq hx hg hgv]
    exact Submodule.mem_span_singleton_self _
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    mfderiv_flow_levelCrossingTime_apply hv hcomplete hΦ huniq hx hg hgv] at hker
  have hself : mfderiv I I (Φ T) x (v x) = v (Φ T x) := by
    rw [← hΦ]
    exact mfderiv_flowOf_apply_self hv (hcomplete.mem_flowDomain T x)
  rw [hself] at hker
  have hsum : (mvfderiv I (Flow.levelCrossingTime Φ g c) x (v x) + 1) • v (Φ T x) = 0 := by
    rwa [add_smul, one_smul]
  have hv0 : v (Φ T x) ≠ 0 := fun h ↦ hgv (by rw [h, map_zero])
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 hsum).resolve_right hv0)

omit hn hv hcomplete hΦ in
/-- **The derivative of the crossing time in closed form.** Under the hypotheses of
`TauCeti.ker_mfderiv_flow_levelCrossingTime`, write `τ` for the crossing time
`Flow.levelCrossingTime Φ g c`, `T = τ x` and `q = Φ T x` for the crossing point. Then the
derivative of `τ` at `x` sends `u` to `-dg_q (DΦ_T u) / dg_q (v q)`. -/
theorem mvfderiv_levelCrossingTime_apply
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hcomplete : IsCompleteVectorField v)
    (hΦ : flowOf v = ⇑Φ) (huniq : ∀ᶠ y in 𝓝 x, {t | g (Φ t y) = c}.Subsingleton)
    (hx : ∃ t, g (Φ t x) = c)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g (Φ (Flow.levelCrossingTime Φ g c x) x))
    (hgv : mvfderiv I g (Φ (Flow.levelCrossingTime Φ g c x) x)
      (v (Φ (Flow.levelCrossingTime Φ g c x) x)) ≠ 0) (u : TangentSpace I x) :
    mvfderiv I (Flow.levelCrossingTime Φ g c) x u =
      -mvfderiv I g (Φ (Flow.levelCrossingTime Φ g c x) x)
          (mfderiv I I (Φ (Flow.levelCrossingTime Φ g c x)) x u) /
        mvfderiv I g (Φ (Flow.levelCrossingTime Φ g c x) x)
          (v (Φ (Flow.levelCrossingTime Φ g c x) x)) := by
  set T := Flow.levelCrossingTime Φ g c x
  -- The map to the level agrees near `x` with a transition, so `dg` at the crossing point kills
  -- its derivative `dτ u • v + DΦ_T u`.
  have h0 : mvfderiv I g (Φ T x)
      (mfderiv I I (fun y ↦ Φ (Flow.levelCrossingTime Φ g c y) y) x u) = 0 := by
    rw [(flow_levelCrossingTime_eventuallyEq_flowTransition hv hcomplete hΦ huniq hx hg
      hgv).mfderiv_apply_eq u]
    exact mvfderiv_mfderiv_flowTransition_apply_eq_zero hv (hcomplete.mem_flowDomain T x)
      (by rw [hΦ]) hg hgv u
  rw [mfderiv_flow_levelCrossingTime_apply hv hcomplete hΦ huniq hx hg hgv, map_add, map_smul,
    smul_eq_mul] at h0
  rw [eq_div_iff hgv]
  linarith

/-- **The crossing point is `C^n` where the crossing is transverse.** Under the hypotheses of
`TauCeti.contMDiffAt_levelCrossingTime`, the map `y ↦ Φ (Flow.levelCrossingTime Φ g c y) y`, which
flows each point to the point where its orbit crosses the level `{g = c}`, is `C^n` at `x`. -/
theorem contMDiffAt_flow_levelCrossingTime
    (huniq : ∀ᶠ y in 𝓝 x, {t | g (Φ t y) = c}.Subsingleton)
    (hx : ∃ t, g (Φ t x) = c)
    (hg : ContMDiffAt I 𝓘(ℝ) n g (Φ (Flow.levelCrossingTime Φ g c x) x))
    (hgv : mvfderiv I g (Φ (Flow.levelCrossingTime Φ g c x) x)
      (v (Φ (Flow.levelCrossingTime Φ g c x) x)) ≠ 0) :
    ContMDiffAt I I n (fun y ↦ Φ (Flow.levelCrossingTime Φ g c y) y) x := by
  have h := contMDiffAt_flowOf_comp hn hv
    (contMDiffAt_levelCrossingTime hn hv hcomplete hΦ huniq hx hg hgv) contMDiffAt_id
    (hcomplete.mem_flowDomain _ x)
  rwa [hΦ] at h

/-- **The crossing time is `C^n` on an open set of transverse crossings.** Let `v` be a complete
`C^n` field (`1 ≤ n`) with flow `Φ`, `g : M → ℝ` and `U` an open set. If the orbit of every point of
`U` meets the level `{g = c}` exactly once, at a point where `g` is `C^n` and `dg (v) ≠ 0`, then
the crossing time `Flow.levelCrossingTime Φ g c` is `C^n` on `U`. -/
theorem contMDiffOn_levelCrossingTime {U : Set M} (hU : IsOpen U)
    (huniq : ∀ x ∈ U, {t | g (Φ t x) = c}.Subsingleton) (hx : ∀ x ∈ U, ∃ t, g (Φ t x) = c)
    (hg : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) n g (Φ (Flow.levelCrossingTime Φ g c x) x))
    (hgv : ∀ x ∈ U, mvfderiv I g (Φ (Flow.levelCrossingTime Φ g c x) x)
      (v (Φ (Flow.levelCrossingTime Φ g c x) x)) ≠ 0) :
    ContMDiffOn I 𝓘(ℝ) n (Flow.levelCrossingTime Φ g c) U := fun x hxU ↦
  (contMDiffAt_levelCrossingTime hn hv hcomplete hΦ (eventually_of_mem (hU.mem_nhds hxU) huniq)
    (hx x hxU) (hg x hxU) (hgv x hxU)).contMDiffWithinAt

/-- **The crossing point is `C^n` on an open set of transverse crossings.** Under the hypotheses
of `TauCeti.contMDiffOn_levelCrossingTime`, the map `y ↦ Φ (Flow.levelCrossingTime Φ g c y) y`
onto the level `{g = c}` is `C^n` on `U`. -/
theorem contMDiffOn_flow_levelCrossingTime {U : Set M} (hU : IsOpen U)
    (huniq : ∀ x ∈ U, {t | g (Φ t x) = c}.Subsingleton) (hx : ∀ x ∈ U, ∃ t, g (Φ t x) = c)
    (hg : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) n g (Φ (Flow.levelCrossingTime Φ g c x) x))
    (hgv : ∀ x ∈ U, mvfderiv I g (Φ (Flow.levelCrossingTime Φ g c x) x)
      (v (Φ (Flow.levelCrossingTime Φ g c x) x)) ≠ 0) :
    ContMDiffOn I I n (fun y ↦ Φ (Flow.levelCrossingTime Φ g c y) y) U := fun x hxU ↦
  (contMDiffAt_flow_levelCrossingTime hn hv hcomplete hΦ
    (eventually_of_mem (hU.mem_nhds hxU) huniq) (hx x hxU) (hg x hxU)
    (hgv x hxU)).contMDiffWithinAt

/-- **The crossing time of an upward level in an invariant open set is `C^n`.** Let `v` be a
complete `C^n` field (`1 ≤ n`) with flow `Φ`, `O` an open set invariant under `Φ`, and let `g` be
`C^n` with `dg (v) > 0` at each point of `O` on the level `{g = c}`. Then the crossing time
`Flow.levelCrossingTime Φ g c` is `C^n` on the set of points of `O` whose orbits meet the level,
which is open by `TauCeti.isOpen_inter_setOfPred_exists_flow_apply_eq`. -/
theorem contMDiffOn_levelCrossingTime_of_isInvariant (hg : ContMDiff I 𝓘(ℝ) n g) {O : Set M}
    (hO : IsOpen O) (hOinv : IsInvariant Φ O)
    (hgv : ∀ y ∈ O, g y = c → 0 < mvfderiv I g y (v y)) :
    ContMDiffOn I 𝓘(ℝ) n (Flow.levelCrossingTime Φ g c) (O ∩ {x | ∃ t, g (Φ t x) = c}) := by
  have hn' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hg' := (hg.of_le hn').mdifferentiable one_ne_zero
  exact contMDiffOn_levelCrossingTime hn hv hcomplete hΦ
    (isOpen_inter_setOfPred_exists_flow_apply_eq_of_isInvariant (hv.of_le hn') hcomplete hΦ hg' hO
      hOinv hgv)
    (fun x hx ↦ subsingleton_setOfPred_flow_apply_eq_of_isInvariant (hv.of_le hn') hcomplete hΦ hg'
      hOinv hgv hx.1)
    (fun x hx ↦ hx.2) (fun x _ ↦ hg _)
    (fun x hx ↦ (hgv _ (hOinv _ hx.1) (Flow.apply_flow_levelCrossingTime hx.2)).ne')

/-- **The crossing point of an upward level in an invariant open set is `C^n`.** Under the
hypotheses of `TauCeti.contMDiffOn_levelCrossingTime_of_isInvariant`, the map
`y ↦ Φ (Flow.levelCrossingTime Φ g c y) y`, which follows each orbit to the level `{g = c}`, is
`C^n` on the set of points of `O` whose orbits meet the level. -/
theorem contMDiffOn_flow_levelCrossingTime_of_isInvariant (hg : ContMDiff I 𝓘(ℝ) n g)
    {O : Set M} (hO : IsOpen O) (hOinv : IsInvariant Φ O)
    (hgv : ∀ y ∈ O, g y = c → 0 < mvfderiv I g y (v y)) :
    ContMDiffOn I I n (fun y ↦ Φ (Flow.levelCrossingTime Φ g c y) y)
      (O ∩ {x | ∃ t, g (Φ t x) = c}) := fun x hx ↦ by
  have hn' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hW := isOpen_inter_setOfPred_exists_flow_apply_eq_of_isInvariant (hv.of_le hn') hcomplete hΦ
    ((hg.of_le hn').mdifferentiable one_ne_zero) hO hOinv hgv
  have h := contMDiffAt_flowOf_comp hn hv
    ((contMDiffOn_levelCrossingTime_of_isInvariant hn hv hcomplete hΦ hg hO hOinv hgv).contMDiffAt
      (hW.mem_nhds hx)) contMDiffAt_id (hcomplete.mem_flowDomain _ x)
  rw [hΦ] at h
  exact h.contMDiffWithinAt

/-- **The crossing time of an upward level is `C^n`.** Let `v` be a complete `C^n` field
(`1 ≤ n`) with flow `Φ`, and let `g` be `C^n` with `dg (v) > 0` at each point of the level
`{g = c}`. If the orbit of `x` meets the level, then the crossing time
`Flow.levelCrossingTime Φ g c` is `C^n` at `x`. -/
theorem contMDiffAt_levelCrossingTime_of_mvfderiv_pos (hg : ContMDiff I 𝓘(ℝ) n g)
    (hgv : ∀ y, g y = c → 0 < mvfderiv I g y (v y)) (hx : ∃ t, g (Φ t x) = c) :
    ContMDiffAt I 𝓘(ℝ) n (Flow.levelCrossingTime Φ g c) x := by
  have hn' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  exact contMDiffAt_levelCrossingTime hn hv hcomplete hΦ
    (Eventually.of_forall (subsingleton_setOfPred_flow_apply_eq_of_mvfderiv_pos (hv.of_le hn')
      hcomplete hΦ ((hg.of_le hn').mdifferentiable one_ne_zero) hgv))
    hx (hg _) (hgv _ (Flow.apply_flow_levelCrossingTime hx)).ne'

/-- **The crossing time of an upward level is `C^n` where the level is met.** Under the
hypotheses of `TauCeti.contMDiffAt_levelCrossingTime_of_mvfderiv_pos`, the crossing time
`Flow.levelCrossingTime Φ g c` is `C^n` on the set of points whose orbits meet the level
`{g = c}`, which is open by `TauCeti.isOpen_setOfPred_exists_flow_apply_eq`. -/
theorem contMDiffOn_levelCrossingTime_of_mvfderiv_pos (hg : ContMDiff I 𝓘(ℝ) n g)
    (hgv : ∀ y, g y = c → 0 < mvfderiv I g y (v y)) :
    ContMDiffOn I 𝓘(ℝ) n (Flow.levelCrossingTime Φ g c) {x | ∃ t, g (Φ t x) = c} := by
  simpa using contMDiffOn_levelCrossingTime_of_isInvariant hn hv hcomplete hΦ hg isOpen_univ
    (fun _ _ _ ↦ trivial) fun y _ ↦ hgv y

/-- **The crossing point of an upward level is `C^n`.** Under the hypotheses of
`TauCeti.contMDiffAt_levelCrossingTime_of_mvfderiv_pos`, the map
`y ↦ Φ (Flow.levelCrossingTime Φ g c y) y`, which follows each orbit to the level `{g = c}`, is
`C^n` at `x`. -/
theorem contMDiffAt_flow_levelCrossingTime_of_mvfderiv_pos (hg : ContMDiff I 𝓘(ℝ) n g)
    (hgv : ∀ y, g y = c → 0 < mvfderiv I g y (v y)) (hx : ∃ t, g (Φ t x) = c) :
    ContMDiffAt I I n (fun y ↦ Φ (Flow.levelCrossingTime Φ g c y) y) x := by
  have h := contMDiffAt_flowOf_comp hn hv
    (contMDiffAt_levelCrossingTime_of_mvfderiv_pos hn hv hcomplete hΦ hg hgv hx) contMDiffAt_id
    (hcomplete.mem_flowDomain _ x)
  rwa [hΦ] at h

/-- **The crossing point of an upward level is `C^n` where the level is met.** Under the
hypotheses of `TauCeti.contMDiffAt_levelCrossingTime_of_mvfderiv_pos`, the map
`y ↦ Φ (Flow.levelCrossingTime Φ g c y) y`, which follows each orbit to the level `{g = c}`, is
`C^n` on the set of points whose orbits meet the level. -/
theorem contMDiffOn_flow_levelCrossingTime_of_mvfderiv_pos (hg : ContMDiff I 𝓘(ℝ) n g)
    (hgv : ∀ y, g y = c → 0 < mvfderiv I g y (v y)) :
    ContMDiffOn I I n (fun y ↦ Φ (Flow.levelCrossingTime Φ g c y) y)
      {x | ∃ t, g (Φ t x) = c} := by
  simpa using contMDiffOn_flow_levelCrossingTime_of_isInvariant hn hv hcomplete hΦ hg isOpen_univ
    (fun _ _ _ ↦ trivial) fun y _ ↦ hgv y

/-! ### A level that moves -/

/-- **The crossing time of a moving level is `C^n`.** Let `v` be a complete `C^n` field
(`1 ≤ n`) with flow `Φ`, `U` an open set of values, and `g` a `C^n` function with `dg (v) > 0` on
`g ⁻¹' U`. If `p.2 ∈ U` and the orbit of `p.1` meets the level `{g = p.2}`, the map
`(y, s) ↦ Flow.levelCrossingTime Φ g s y` is `C^n` at `p`. -/
theorem contMDiffAt_levelCrossingTime_prod {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiff I 𝓘(ℝ) n g) (hgv : ∀ y, g y ∈ U → 0 < mvfderiv I g y (v y)) {p : M × ℝ}
    (hp : p.2 ∈ U) (hx : ∃ t, g (Φ t p.1) = p.2) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) n (fun q : M × ℝ ↦ Flow.levelCrossingTime Φ g q.2 q.1) p := by
  have hn' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  -- On `ℝ × M`, the level becomes the zero set of `(s, y) ↦ -s + g y`, along the flow that
  -- keeps `s` and follows `Φ` in `M`.
  set G : ℝ × M → ℝ := (fun s : ℝ ↦ -s) ∘ Prod.fst + g ∘ Prod.snd with hG
  set Ψ : Flow ℝ (ℝ × M) := (Flow.id ℝ ℝ).prod Φ
  have hGΨ (t : ℝ) (z : ℝ × M) : G (Ψ t z) = 0 ↔ g (Φ t z.2) = z.1 := by
    rw [Flow.prod_apply, Flow.id_apply, id_eq, hG, Pi.add_apply, Function.comp_apply,
      Function.comp_apply, neg_add_eq_zero, eq_comm]
  have heq : (fun q : M × ℝ ↦ Flow.levelCrossingTime Φ g q.2 q.1) =
      Flow.levelCrossingTime Ψ G 0 ∘ Prod.swap :=
    funext fun q ↦ (Flow.levelCrossingTime_congr fun t ↦ hGΨ t q.swap).symm
  have hsub {z : ℝ × M} (hz : z.1 ∈ U) : {t | G (Ψ t z) = 0}.Subsingleton := fun s hs s' hs' ↦
    subsingleton_setOfPred_flow_apply_eq_of_mvfderiv_pos (hv.of_le hn') hcomplete hΦ
      ((hg.of_le hn').mdifferentiable one_ne_zero) (fun y hy ↦ hgv y (hy ▸ hz)) z.2
      ((hGΨ s z).1 hs) ((hGΨ s' z).1 hs')
  have hGd (w : ℝ × M) : mvfderiv (𝓘(ℝ).prod I) G w (verticalField 𝓘(ℝ) (fun _ : ℝ ↦ v) w) =
      mvfderiv I g w.2 (v w.2) := by
    rw [hG, mvfderiv_comp_fst_add_comp_snd_apply
      ((contDiff_neg (n := 1)).contMDiff.mdifferentiableAt one_ne_zero)
      ((hg.of_le hn').mdifferentiable one_ne_zero w.2), verticalField_snd, add_eq_right]
    convert map_zero (mvfderiv 𝓘(ℝ) (fun s : ℝ ↦ -s) w.1)
    exact congrArg _ (verticalField_fst _ _)
  have hx' : ∃ t, G (Ψ t p.swap) = 0 := hx.imp fun t ht ↦ (hGΨ t p.swap).2 ht
  have hT := (hGΨ _ p.swap).1 (Flow.apply_flow_levelCrossingTime hx')
  rw [heq]
  refine (contMDiffAt_levelCrossingTime hn (contMDiff_verticalField (hv.comp contMDiff_snd))
    (isCompleteVectorField_verticalField fun _ ↦ hcomplete) (flowOf_verticalField_const
      (hv.of_le hn') hΦ) ?_ hx' ?_ ?_).comp p (contMDiff_snd.prodMk contMDiff_fst).contMDiffAt
  · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with z hz
    exact hsub hz
  · exact ((contDiff_neg.contMDiff.comp contMDiff_fst).add (hg.comp contMDiff_snd)) _
  · rw [hGd]
    refine (hgv _ ?_).ne'
    rw [Flow.prod_apply]
    exact hT.symm ▸ hp

/-- **The crossing time of a moving level is `C^n` where the level is met.** Under the
hypotheses of `TauCeti.contMDiffAt_levelCrossingTime_prod`, the map
`(y, s) ↦ Flow.levelCrossingTime Φ g s y` is `C^n` on the set of pairs `(y, s)` with `s ∈ U`
whose orbit meets the level `{g = s}`. -/
theorem contMDiffOn_levelCrossingTime_prod {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiff I 𝓘(ℝ) n g) (hgv : ∀ y, g y ∈ U → 0 < mvfderiv I g y (v y)) :
    ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) n (fun q : M × ℝ ↦ Flow.levelCrossingTime Φ g q.2 q.1)
      {p | p.2 ∈ U ∧ ∃ t, g (Φ t p.1) = p.2} := fun _ hp ↦
  (contMDiffAt_levelCrossingTime_prod hn hv hcomplete hΦ hU hg hgv hp.1 hp.2).contMDiffWithinAt

/-- **The crossing point of a moving level is `C^n`.** Under the hypotheses of
`TauCeti.contMDiffAt_levelCrossingTime_prod`, the map
`(y, s) ↦ Φ (Flow.levelCrossingTime Φ g s y) y`, which follows the orbit of `y` to the level
`{g = s}`, is `C^n` at `p`. -/
theorem contMDiffAt_flow_levelCrossingTime_prod {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiff I 𝓘(ℝ) n g) (hgv : ∀ y, g y ∈ U → 0 < mvfderiv I g y (v y)) {p : M × ℝ}
    (hp : p.2 ∈ U) (hx : ∃ t, g (Φ t p.1) = p.2) :
    ContMDiffAt (I.prod 𝓘(ℝ)) I n
      (fun q : M × ℝ ↦ Φ (Flow.levelCrossingTime Φ g q.2 q.1) q.1) p := by
  have h := contMDiffAt_flowOf_comp hn hv
    (contMDiffAt_levelCrossingTime_prod hn hv hcomplete hΦ hU hg hgv hp hx) contMDiffAt_fst
    (hcomplete.mem_flowDomain _ _)
  rwa [hΦ] at h

/-- **The crossing point of a moving level is `C^n` where the level is met.** Under the
hypotheses of `TauCeti.contMDiffAt_levelCrossingTime_prod`, the map
`(y, s) ↦ Φ (Flow.levelCrossingTime Φ g s y) y` is `C^n` on the set of pairs `(y, s)` with
`s ∈ U` whose orbit meets the level `{g = s}`. -/
theorem contMDiffOn_flow_levelCrossingTime_prod {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiff I 𝓘(ℝ) n g) (hgv : ∀ y, g y ∈ U → 0 < mvfderiv I g y (v y)) :
    ContMDiffOn (I.prod 𝓘(ℝ)) I n
      (fun q : M × ℝ ↦ Φ (Flow.levelCrossingTime Φ g q.2 q.1) q.1)
      {p | p.2 ∈ U ∧ ∃ t, g (Φ t p.1) = p.2} := fun _ hp ↦
  (contMDiffAt_flow_levelCrossingTime_prod hn hv hcomplete hΦ hU hg hgv hp.1
    hp.2).contMDiffWithinAt

end TauCeti

/-! ### Following a flow between two embedded level slices -/

namespace Flow

section LevelSliceDiffeomorph

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F F' G G' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [TopologicalSpace G] [TopologicalSpace G'] {J : ModelWithCorners ℝ F G}
  {J' : ModelWithCorners ℝ F' G'} {n : ℕ∞ω} {φ : _root_.Flow ℝ M} {f : M → ℝ} {c c' : ℝ}
  {S : Set M} (hS : IsInvariant φ S) (hf : ContinuousOn f S)
  (hanti : ∀ x ∈ S, StrictAnti fun t ↦ f (φ t x)) (hex : ∀ x ∈ S, ∃ t, f (φ t x) = c)
  (hex' : ∀ x ∈ S, ∃ t, f (φ t x) = c')
  [ChartedSpace G ↥(S ∩ {x | f x = c})] [ChartedSpace G' ↥(S ∩ {x | f x = c'})]
  (hι : Manifold.IsSmoothEmbedding J I n (Subtype.val : ↥(S ∩ {x | f x = c}) → M))
  (hι' : Manifold.IsSmoothEmbedding J' I n (Subtype.val : ↥(S ∩ {x | f x = c'}) → M))
  (hd : ∀ x ∈ S ∩ {x | f x = c},
    ContMDiffAt I I n (fun y ↦ φ (levelCrossingTime φ f c' y) y) x)
  (hd' : ∀ x ∈ S ∩ {x | f x = c'},
    ContMDiffAt I I n (fun y ↦ φ (levelCrossingTime φ f c y) y) x)

include hι' hd in
/-- **Following the flow between embedded level slices is smooth.** Give the level slices
`S ∩ {f = c}` and `S ∩ {f = c'}` of an invariant set `S` manifold structures for which the
inclusion of the first into `M` is `C^n` and that of the second is a `C^n` smooth embedding. If the
map `y ↦ φ (levelCrossingTime φ f c' y) y` of `M`, which follows each orbit to the level `c'`, is
`C^n` at each point of the first slice, then Tau Ceti's `Flow.levelSliceHomeomorph` from the first
slice to the second is `C^n`. -/
theorem contMDiff_levelSliceHomeomorph
    (hι : ContMDiff J I n (Subtype.val : ↥(S ∩ {x | f x = c}) → M)) :
    ContMDiff J J' n (levelSliceHomeomorph hS hf hanti hex hex') := by
  rw [hι'.contMDiff_iff_comp]
  intro y
  exact ((hd y y.property).comp y (hι y)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ coe_levelSliceHomeomorph hS hf hanti hex hex' x)

/-- **The flow between two embedded level slices is a diffeomorphism.** Let `S` be a set invariant
under the flow `φ`, on which `f` is continuous, along whose orbits `f` strictly decreases, and each
of whose orbits meets the levels `c` and `c'`. Give the level slices `S ∩ {f = c}` and
`S ∩ {f = c'}` manifold structures for which their inclusions into `M` are `C^n` smooth
embeddings, and suppose that following the orbits to the other level,
`y ↦ φ (levelCrossingTime φ f c' y) y` and `y ↦ φ (levelCrossingTime φ f c y) y`, is `C^n` at
each point of the first slice and of the second slice respectively. Then following the flow is a
`C^n` diffeomorphism from the first slice onto the second
(`Flow.coe_levelSliceDiffeomorph_apply`), whose underlying homeomorphism is Tau Ceti's
`Flow.levelSliceHomeomorph` (`Flow.toHomeomorph_levelSliceDiffeomorph`), and whose inverse is the
same construction from `c'` to `c` (`Flow.levelSliceDiffeomorph_symm`). -/
noncomputable def levelSliceDiffeomorph :
    ↥(S ∩ {x | f x = c}) ≃ₘ^n⟮J, J'⟯ ↥(S ∩ {x | f x = c'}) where
  toEquiv := (levelSliceHomeomorph hS hf hanti hex hex').toEquiv
  contMDiff_toFun := contMDiff_levelSliceHomeomorph hS hf hanti hex hex' hι' hd hι.contMDiff
  contMDiff_invFun := by
    rw [Homeomorph.coe_symm_toEquiv, levelSliceHomeomorph_symm]
    exact contMDiff_levelSliceHomeomorph hS hf hanti hex' hex hι hd' hι'.contMDiff

/-- The flow diffeomorphism between level slices sends a point of the slice at `c` to the point of
its orbit on the level `c'`. -/
@[simp]
theorem coe_levelSliceDiffeomorph_apply (x : ↥(S ∩ {x | f x = c})) :
    (levelSliceDiffeomorph hS hf hanti hex hex' hι hι' hd hd' x : M) =
      φ (levelCrossingTime φ f c' x) x :=
  coe_levelSliceHomeomorph hS hf hanti hex hex' x

/-- The homeomorphism underlying the flow diffeomorphism between level slices is Tau Ceti's
`Flow.levelSliceHomeomorph`. -/
@[simp]
theorem toHomeomorph_levelSliceDiffeomorph :
    (levelSliceDiffeomorph hS hf hanti hex hex' hι hι' hd hd').toHomeomorph =
      levelSliceHomeomorph hS hf hanti hex hex' :=
  Homeomorph.ext fun x ↦ Subtype.ext <|
    (coe_levelSliceDiffeomorph_apply hS hf hanti hex hex' hι hι' hd hd' x).trans
      (coe_levelSliceHomeomorph hS hf hanti hex hex' x).symm

/-- The inverse of the flow diffeomorphism from the level slice at `c` to the one at `c'` is the
flow diffeomorphism from the slice at `c'` to the one at `c`. -/
@[simp]
theorem levelSliceDiffeomorph_symm :
    (levelSliceDiffeomorph hS hf hanti hex hex' hι hι' hd hd').symm =
      levelSliceDiffeomorph hS hf hanti hex' hex hι' hι hd' hd :=
  Diffeomorph.ext fun y ↦ by
    rw [← Diffeomorph.coe_toHomeomorph_symm]
    simp [levelSliceHomeomorph_symm, Subtype.ext_iff]

end LevelSliceDiffeomorph

end Flow
