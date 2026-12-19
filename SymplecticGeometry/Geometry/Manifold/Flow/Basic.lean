/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.Flow.Diffeomorph
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Topology.Order.Interval.Basic

/-!
# Maximal flows: integral curves, equivariance, translation

Results about the maximal flow `φ` (`TauCeti.flowOf`) of a vector field, beyond those of Tau
Ceti's `TauCeti.Geometry.Manifold.Flow.Basic`.

## Main results

* `IsMIntegralCurveOn.comp_add_Ioo`, `IsMIntegralCurveOn.sub_mem_flowDomain`,
  `IsMIntegralCurveOn.flowOf_sub_eq`: an integral curve `γ` on `(a, b)` shifted in time stays an
  integral curve, and for `t₀, t ∈ (a, b)` the maximal flow takes `γ t₀` to `γ t` in time
  `t - t₀`, from Tau Ceti's `IsMIntegralCurveOn.subset_maximalIntegralCurveInterval` and
  `IsMIntegralCurveOn.eqOn_maximalIntegralCurve`.
* `IsMIntegralCurveOn.flowOf_eq_of_Ici`: on a complete model space, an integral curve `γ` on
  `[0, ∞)`, with only a one-sided derivative at `0`, is the trajectory of `γ 0` under the
  maximal flow at every time `t ≥ 0`. Near `0` the two agree by Tau Ceti's
  `IsMIntegralCurveOn.eqOn_of_isPreconnected`; from a small positive time on, `γ` is the maximal
  curve by `IsMIntegralCurveOn.eqOn_maximalIntegralCurve_Ici`, and `TauCeti.flowOf_add` joins
  the two.
* `TauCeti.exists_Ioo_forall_mem_flowDomain_and_flowOf_mem`: a trajectory segment over the
  times between `0` and `t` that lies in an open set extends to an open interval of times on
  which the trajectory is defined and stays in that set.
* `TauCeti.eventually_mem_flowDomain_and_flowOf_mem`: if the trajectory of `x` is defined at
  time `t` and then lies in an open set, it does so at all times near `t`.
* `IsMIntegralCurve.flowOf_eq_of_eqOn`: an integral curve of a field `Y` that agrees with a `C¹`
  field `v` on an open set containing the curve between the times `0` and `t` is a trajectory of
  `v` up to time `t`. Only `v` needs to be `C¹`, unlike in Tau Ceti's `TauCeti.flowOf_eq_of_eqOn`.
* `IsMIntegralCurveOn.globalFlow_sub_eq`: for a complete field, an integral curve `γ` on a
  preconnected set `s` of times satisfies `γ t = φ_{t - t₀} (γ t₀)` for `t₀, t ∈ s`, also at
  endpoints of `s` where `γ` has only a one-sided derivative. The shifted flow line and `γ` are
  integral curves on `s` that agree at `t₀`, so they agree by Tau Ceti's
  `IsMIntegralCurveOn.eqOn_of_isPreconnected`. `IsMIntegralCurveOn.globalFlow_sub_eq_Ici` is
  the case of the closed ray `[a, ∞)`.
* `IsMIntegralCurveOn.globalFlow_sub_apply_eq_apply`: if a map `j : N → M` sends a field `V` on
  `N` to `v` along an integral curve `γ` of `V` on a preconnected set `s`, then
  `j (γ t) = φ_{t - t₀} (j (γ t₀))` for `t₀, t ∈ s`, since `j ∘ γ` is an integral curve of `v`
  there by Tau Ceti's `IsMIntegralCurveOn.map_of_mfderiv_eq`.
* `TauCeti.antitone_comp_globalFlow`: if `df(v) ≤ 0` everywhere for a complete field `v`, then
  `f` is antitone along each orbit of its flow, by Tau Ceti's `IsMIntegralCurve.antitone_comp`.
* `TauCeti.globalFlow_neg`: the flow of `-v` is the flow of `v` run backwards, since the orbits
  of `v` run backwards are integral curves of `-v`. The proof is that of Tau Ceti's
  `TauCeti.IsBottAdaptedPseudoGradient.neg_flow`, for any complete `C¹` field.
* `TauCeti.isMIntegralCurve_flowOf`, `TauCeti.isMIntegralCurve_flow_of_flowOf_eq`: the
  trajectories of the maximal flow of a complete `C¹` field `v`, and so the orbits of a flow
  `Φ` equal to it, are integral curves of `v` at all times, by Tau Ceti's
  `TauCeti.isMIntegralCurveOn_flowOf` and `IsCompleteVectorField.mem_flowDomain`. The model
  space need not be complete.
* `TauCeti.eventuallyEq_flowOf_sub_of_isMIntegralCurveOn`,
  `TauCeti.contMDiffAt_of_isMIntegralCurveOn`: if the lines `t ↦ Φ (t, s)` of `Φ : ℝ × S → M`
  are integral curves on `(a, b)`, then near each point of `(a, b) × S` the map `Φ` is the flow
  out of its slice at some `t₀ ∈ (a, b)`, run for time `t - t₀`; so `Φ` is `C^n` there when the
  field and that slice are, by Tau Ceti's `TauCeti.contMDiffAt_flowOf_comp`.
* `TauCeti.smul_flowOf`: the maximal flow of a `C¹` field invariant under a `C¹` group action
  commutes with the action; this is Tau Ceti's `Diffeomorph.apply_flowOf` for
  `Diffeomorph.constSmul`.
* `TauCeti.apply_flowOf_eq_add`: if `df(v) = 1` on a set `W`, then `f (φ_t x) = f x + t` as long
  as the trajectory from time `0` to time `t` stays in `W`, by Tau Ceti's
  `TauCeti.hasDerivAt_comp_flowOf` and the mean value inequality.
* `TauCeti.eventually_apply_flowOf_eq_add`: if `df(v) = 1` near `φ_r x`, then
  `f (φ_s x) = f (φ_r x) + (s - r)` for `s` near `r`.
* `TauCeti.apply_flowOf_eq_add_of_preimage_uIcc_subset`: if time `t` is defined at `x`, `f` is
  continuous and `df(v) = 1` on an open set `W`, then `f (φ_t x) = f x + t` as soon as `W`
  contains every level of `f` between `f x` and `f x + t`. Here the trajectory is not assumed to
  stay in `W`: the times near which `f` grows like time form an open subset of `[0, t]` (or
  `[t, 0]`) that is closed in it, so all of it, by connectedness.
* `TauCeti.mapsTo_flowOf_flowOf_neg`: the orbit of `φ_{-T} x` over the times in `[0, T]` is the
  orbit of `x` over those in `[-T, 0]`, so a set that holds the latter holds the former.
* `TauCeti.mfderiv_flowOf_mfderiv_flowOf_neg_apply_self`: for a field `v'` on an open set `W`
  that agrees with `v` at `y = φ_{-T} x ∈ W`, the derivative of `φ'_T ∘ φ_{-T}` at `x`, written
  as `dφ'_T ∘ dφ_{-T}`, takes `v x` to `v'` at the image point, by Tau Ceti's
  `TauCeti.mfderiv_flowOf_apply_self` for both flows.
* `TauCeti.mfderiv_flowOf_comp_prodMk_apply_eq_mfderiv_flowOf_apply`: for maps `τ` and `g` from
  another manifold, the differential of `y ↦ φ (τ y) (g y)` is
  `w ↦ dφ_{τ z} (dτ(w) • v + dg(w))`, by Tau Ceti's `TauCeti.mfderiv_flowOf_comp_prodMk_apply`
  and `TauCeti.mfderiv_flowOf_apply_self`. The field need not be complete.
* `TauCeti.apply_flowOf_sub_eq`, `TauCeti.flowOf_sub_level_injective`,
  `TauCeti.range_flowOf_sub_level`: if moreover the field is complete and `W` contains the band
  `f⁻¹([a, b])`, the map `(x, s) ↦ φ_{s - a} x` from `{x // f x = a} × [a, b]` to `M` takes
  `(x, s)` to the level `s`, is injective, and has the band as its range. This is the local
  version of Tau Ceti's `Flow.zeroLevelProductDiffeomorph`, where `f` grows like time along the
  whole flow. Tau Ceti's `Flow.bandHomeomorph`, `Flow.apply_eq_sub_of_mem_Icc` and
  `TauCeti.apply_globalFlow_eq_sub` are close relatives under stronger hypotheses.
* `TauCeti.isIntegralCurve_maximalIntegralCurve_of_isCompact`: on a complete real normed space,
  the maximal integral curve of a compactly supported `C¹` field is a global integral curve, by
  Tau Ceti's `TauCeti.isCompleteVectorField_of_isCompact_of_eq_zero_off`.
* `maximalIntegralCurve_zero_of_vectorSpace`: Tau Ceti's `maximalIntegralCurve_zero` for a field
  given as a map `E → E`, as a `simp` lemma.
* `maximalIntegralCurve_eqOn_add_smul`: if a `C¹` field `v : E → E` equals the constant `c`
  along the line `s ↦ x + s • c` for `s` in an open interval around `0`, then the maximal integral
  curve of `v` through `x` is that line on the interval. The proof adapts Tau Ceti's
  `TauCeti.maximalIntegralCurve_bumpChartField_extChartAt_symm`: the line is an integral curve
  of the constant field `c` (`TauCeti.isMIntegralCurve_translation`), hence of `v` on the
  interval, so it agrees with the maximal one by `IsMIntegralCurveOn.eqOn_maximalIntegralCurve`.
-/

public section

open Set Filter
open scoped Manifold Topology

namespace TauCeti

section IntegralCurve

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {γ : ℝ → M} {a b t₀ t : ℝ}

/-- Shifting time by `dt` turns an integral curve on `(a, b)` into one on `(a - dt, b - dt)`. -/
theorem _root_.IsMIntegralCurveOn.comp_add_Ioo (hγ : IsMIntegralCurveOn γ v (Ioo a b)) (dt : ℝ) :
    IsMIntegralCurveOn (γ ∘ (· + dt)) v (Ioo (a - dt) (b - dt)) := by
  rw [← preimage_add_const_Ioo]
  exact hγ.comp_add dt

/-- If `γ` is an integral curve of `v` on `(a, b)` and `t₀, t ∈ (a, b)`, the maximal flow of `v`
from `γ t₀` is defined at time `t - t₀`. -/
theorem _root_.IsMIntegralCurveOn.sub_mem_flowDomain (hγ : IsMIntegralCurveOn γ v (Ioo a b))
    (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) : (t - t₀, γ t₀) ∈ flowDomain v :=
  mem_flowDomain.2 ((hγ.comp_add_Ioo t₀).subset_maximalIntegralCurveInterval
    ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ (by simp) ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- **An integral curve is a trajectory of the flow.** On a Hausdorff boundaryless manifold, if
`γ` is an integral curve of the `C¹` vector field `v` on `(a, b)` and `t₀, t ∈ (a, b)`, the
maximal flow of `v` takes `γ t₀` to `γ t` in time `t - t₀`. -/
theorem _root_.IsMIntegralCurveOn.flowOf_sub_eq [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hγ : IsMIntegralCurveOn γ v (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    flowOf v (t - t₀) (γ t₀) = γ t := by
  rw [flowOf_apply, (hγ.comp_add_Ioo t₀).eqOn_maximalIntegralCurve hv
    ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ (by simp) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  simp

/-- **An integral curve on the closed ray `[0, ∞)` is a trajectory of the maximal flow.** If `γ`
is an integral curve of a `C¹` field `v` on `[0, ∞)`, with only a one-sided derivative at `0`,
then for every `t ≥ 0` the maximal flow of `v` is defined at `(t, γ 0)` and takes `γ 0` to
`γ t`. -/
theorem _root_.IsMIntegralCurveOn.flowOf_eq_of_Ici [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M] [CompleteSpace E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hγ : IsMIntegralCurveOn γ v (Ici 0)) (ht : 0 ≤ t) :
    (t, γ 0) ∈ flowDomain v ∧ flowOf v t (γ 0) = γ t := by
  -- For a small `b > 0`, the flow from `γ 0` follows `γ` up to time `b`.
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1
    (isOpen_setOf_mem_flowDomain hv continuous_id continuous_const) 0
    (mem_flowDomain_zero (hv (γ 0)))
  have hb : 0 < ε / 2 := half_pos hε
  have hsub : Icc 0 (ε / 2) ⊆ {s : ℝ | (s, γ 0) ∈ flowDomain v} := fun s hs ↦ hεsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])
  have heq : EqOn γ (fun s ↦ flowOf v s (γ 0)) (Icc 0 (ε / 2)) :=
    (hγ.mono Icc_subset_Ici_self).eqOn_of_isPreconnected
      ((isMIntegralCurveOn_flowOf hv (γ 0)).mono hsub) isPreconnected_Icc ⟨le_rfl, hb.le⟩
      (fun _ _ ↦ hv _) (flowOf_zero v (γ 0)).symm
  rcases le_or_gt t (ε / 2) with htb | htb
  · exact ⟨hsub ⟨ht, htb⟩, (heq ⟨ht, htb⟩).symm⟩
  have hγb : flowOf v (ε / 2) (γ 0) = γ (ε / 2) := (heq ⟨hb.le, le_rfl⟩).symm
  -- From `γ b`, the maximal trajectory is `γ` shifted by `b`.
  have htb' : (t - ε / 2, flowOf v (ε / 2) (γ 0)) ∈ flowDomain v := by
    rw [hγb, mem_flowDomain]
    exact hγ.Ioi_subset_maximalIntegralCurveInterval_of_Ici hb (by rw [mem_Ioi]; linarith)
  obtain ⟨hmem, hadd⟩ := flowOf_add hv (hsub ⟨hb.le, le_rfl⟩) htb'
  rw [add_sub_cancel] at hmem hadd
  refine ⟨hmem, ?_⟩
  rw [← hadd, hγb, flowOf_apply,
    hγ.eqOn_maximalIntegralCurve_Ici hv hb (by rw [mem_Ioi]; linarith)]
  simp

/-- **A trajectory segment in an open set lies in a longer one.** If the trajectory of `x` under
a `C¹` field `v` is defined up to time `t` and lies in an open set `O` for the times between `0`
and `t`, then it is defined and lies in `O` for all times of an open interval containing those
times. -/
theorem exists_Ioo_forall_mem_flowDomain_and_flowOf_mem [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M] (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {O : Set M} (hO : IsOpen O) {x : M} (ht : (t, x) ∈ flowDomain v)
    (htO : MapsTo (fun s ↦ flowOf v s x) (uIcc 0 t) O) :
    ∃ a b, uIcc 0 t ⊆ Ioo a b ∧ ∀ s ∈ Ioo a b, (s, x) ∈ flowDomain v ∧ flowOf v s x ∈ O := by
  have hdom : IsOpen {s | (s, x) ∈ flowDomain v} := by
    simpa only [mem_flowDomain, ofPred_mem_eq] using isOpen_maximalIntegralCurveInterval
  have hS : IsOpen ({s | (s, x) ∈ flowDomain v} ∩ (fun s ↦ flowOf v s x) ⁻¹' O) :=
    (isMIntegralCurveOn_flowOf hv x).continuousOn.isOpen_inter_preimage hdom hO
  obtain ⟨a, b, hsub, hab⟩ := hS.exists_Ioo_subset_of_uIcc_subset
    fun s hs ↦ ⟨uIcc_subset_setOf_mem_flowDomain ht hs, htO hs⟩
  exact ⟨a, b, hsub, fun s hs ↦ hab hs⟩

/-- **Near a defined time the trajectory stays defined and in an open set.** If the trajectory of
`x` under a `C¹` field `v` is defined at time `t` and then lies in an open set `U`, then at all
times near `t` it is defined and lies in `U`. Unlike Tau Ceti's
`TauCeti.isOpen_setOf_mem_flowDomain_and_flowOf_mem`, which varies the point too, this needs no
completeness of the model space. -/
theorem eventually_mem_flowDomain_and_flowOf_mem [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M] (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {U : Set M} (hU : IsOpen U) {x : M} (ht : (t, x) ∈ flowDomain v) (hx : flowOf v t x ∈ U) :
    ∀ᶠ u in 𝓝 t, (u, x) ∈ flowDomain v ∧ flowOf v u x ∈ U := by
  have hdom : IsOpen {s | (s, x) ∈ flowDomain v} := by
    simpa only [mem_flowDomain, ofPred_mem_eq] using isOpen_maximalIntegralCurveInterval
  exact ((isMIntegralCurveOn_flowOf hv x).continuousOn.isOpen_inter_preimage hdom hU).mem_nhds
    ⟨ht, hx⟩

/-- **An integral curve of a field agreeing with `v` along a segment is a trajectory of `v`.**
On a Hausdorff boundaryless manifold, let `γ` be an integral curve of a field `Y`, and `v` a `C¹`
field equal to `Y` on an open set `U` that contains `γ s` for the times `s` between `0` and `t`.
Then the maximal flow of `v` from `γ 0` is defined at time `t` and takes `γ 0` to `γ t`. Nothing
is assumed of `Y` off `U`. -/
theorem _root_.IsMIntegralCurve.flowOf_eq_of_eqOn [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M] (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {Y : (x : M) → TangentSpace I x} (hγ : IsMIntegralCurve γ Y) {U : Set M} (hU : IsOpen U)
    (hYv : EqOn Y v U) (htU : MapsTo γ (uIcc 0 t) U) :
    (t, γ 0) ∈ flowDomain v ∧ flowOf v t (γ 0) = γ t := by
  obtain ⟨a, b, hsub, hab⟩ := (hU.preimage hγ.continuous).exists_Ioo_subset_of_uIcc_subset htU
  have hγv : IsMIntegralCurveOn γ v (Ioo a b) := fun s hs ↦ by
    rw [← hYv (hab hs)]
    exact (hγ s).hasMFDerivWithinAt
  have h0 : (0 : ℝ) ∈ Ioo a b := hsub left_mem_uIcc
  have ht : t ∈ Ioo a b := hsub right_mem_uIcc
  have h₁ := hγv.sub_mem_flowDomain h0 ht
  have h₂ := hγv.flowOf_sub_eq hv h0 ht
  rw [sub_zero] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **An integral curve on a preconnected set is a trajectory of the flow.** On a Hausdorff
boundaryless manifold, if `γ` is an integral curve of a complete `C¹` vector field `v` on a
preconnected set `s` of times, such as an interval, then for `t₀, t ∈ s` the flow of `v` takes
`γ t₀` to `γ t` in time `t - t₀`. At an endpoint of `s` that lies in `s`, the curve has only a
one-sided derivative. -/
theorem _root_.IsMIntegralCurveOn.globalFlow_sub_eq [CompleteSpace E] [T2Space M]
    [IsManifold I 1 M] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) {s : Set ℝ} (hγ : IsMIntegralCurveOn γ v s)
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    globalFlow v hv hcomplete (t - t₀) (γ t₀) = γ t := by
  have hφ : IsMIntegralCurveOn (fun r ↦ globalFlow v hv hcomplete (r - t₀) (γ t₀)) v s :=
    (((isMIntegralCurve_globalFlow hv hcomplete (γ t₀)).comp_add (-t₀)).isMIntegralCurveOn _).congr
      (fun r _ ↦ by simp [sub_eq_add_neg])
  exact hφ.eqOn_of_isPreconnected hγ hs ht₀ (fun r _ ↦ hv.contMDiffAt) (by simp) ht

/-- **An integral curve on a closed forward ray is a trajectory of the flow.** On a Hausdorff
boundaryless manifold, if `γ` is an integral curve of a complete `C¹` vector field `v` on
`[a, ∞)`, then for every `t ≥ a` the flow of `v` takes `γ a` to `γ t` in time `t - a`. At the
endpoint `a` the curve has only a one-sided derivative. -/
theorem _root_.IsMIntegralCurveOn.globalFlow_sub_eq_Ici [CompleteSpace E] [T2Space M]
    [IsManifold I 1 M] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) (hγ : IsMIntegralCurveOn γ v (Ici a)) (ht : a ≤ t) :
    globalFlow v hv hcomplete (t - a) (γ a) = γ t :=
  hγ.globalFlow_sub_eq hv hcomplete isPreconnected_Ici self_mem_Ici ht

/-- **The flow along the push-forward of an integral curve.** Let `v` be a complete `C¹` vector
field on a Hausdorff boundaryless manifold `M`, and let `γ` be an integral curve, on a
preconnected set `s` of times, of a vector field `V` on a manifold `N`. If `j : N → M` is
differentiable along `γ` on `s` and sends `V` to `v` along it, `dj (V (γ r)) = v (j (γ r))`,
then for `t₀, t ∈ s` the flow of `v` takes `j (γ t₀)` to `j (γ t)` in time `t - t₀`. -/
theorem _root_.IsMIntegralCurveOn.globalFlow_sub_apply_eq_apply [CompleteSpace E] [T2Space M]
    [IsManifold I 1 M] [BoundarylessManifold I M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {V : (x : N) → TangentSpace I' x} {γ : ℝ → N} {j : N → M} {s : Set ℝ}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) (hγ : IsMIntegralCurveOn γ V s)
    (hj : ∀ r ∈ s, MDifferentiableAt I' I j (γ r))
    (hjv : ∀ r ∈ s, mfderiv I' I j (γ r) (V (γ r)) = v (j (γ r))) (hs : IsPreconnected s)
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    globalFlow v hv hcomplete (t - t₀) (j (γ t₀)) = j (γ t) :=
  (hγ.map_of_mfderiv_eq hj hjv).globalFlow_sub_eq hv hcomplete hs ht₀ ht

/-- **A function is antitone along the orbits of a descending flow.** Let `v` be a complete `C¹`
vector field on a Hausdorff boundaryless manifold, and `f` a differentiable function with
`df(v) ≤ 0` everywhere. Then `f` is antitone along each orbit `t ↦ Φ t x` of the flow `Φ` of `v`.
This is Tau Ceti's `IsMIntegralCurve.antitone_comp` for the orbits of `TauCeti.globalFlow`. -/
theorem antitone_comp_globalFlow [CompleteSpace E] [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f)
    (hvf : ∀ x, mvfderiv I f x (v x) ≤ 0) (x : M) :
    Antitone fun t ↦ f (globalFlow v hv hcomplete t x) :=
  (isMIntegralCurve_globalFlow hv hcomplete x).antitone_comp (fun _ ↦ hf _) fun _ ↦ hvf _

/-- **Reversing a vector field reverses its flow.** For a complete `C¹` vector field `v` on a
Hausdorff boundaryless manifold, the flow of `-v` at time `t` is the flow of `v` at time `-t`. -/
theorem globalFlow_neg [CompleteSpace E] [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v)
    (hv' : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, (-v) y⟩ : TangentBundle I M)))
    (hcomplete' : IsCompleteVectorField (-v)) :
    globalFlow (-v) hv' hcomplete' = (globalFlow v hv hcomplete).reverse := by
  ext t x
  have h := globalFlow_eq_of_isMIntegralCurve hv' hcomplete'
    (isMIntegralCurve_globalFlow hv hcomplete x).comp_neg t
  simp only [neg_zero, Flow.map_zero_apply] at h
  rw [Flow.reverse_apply, h]

/-- For a complete `C¹` vector field `v`, each trajectory `t ↦ φ_t x` of its maximal flow is an
integral curve of `v` at all times. This is Tau Ceti's `TauCeti.isMIntegralCurveOn_flowOf`,
whose set of times is all of `ℝ` by `IsCompleteVectorField.mem_flowDomain`. -/
theorem isMIntegralCurve_flowOf [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) (x : M) :
    IsMIntegralCurve (fun t ↦ flowOf v t x) v := by
  have h := isMIntegralCurveOn_flowOf hv x
  simp only [hcomplete.mem_flowDomain, Set.ofPred_true] at h
  exact isMIntegralCurve_iff_isMIntegralCurveOn.2 h

/-- If a flow `Φ` is the maximal flow of a complete `C¹` vector field `v`, then each orbit
`t ↦ Φ t x` is an integral curve of `v`, by `TauCeti.isMIntegralCurve_flowOf`. -/
theorem isMIntegralCurve_flow_of_flowOf_eq [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) {Φ : Flow ℝ M} (hΦ : flowOf v = ⇑Φ) (x : M) :
    IsMIntegralCurve (fun t ↦ Φ t x) v := by
  rw [← hΦ]
  exact isMIntegralCurve_flowOf hv hcomplete x

/-- If the lines `t ↦ Φ (t, s)` of `Φ : ℝ × S → M` are integral curves of the `C¹` field `v` on
`(a, b)` and `t₀, t ∈ (a, b)`, then near `(t, s)` the map `Φ` is the maximal flow of `v` out of the
slice at `t₀`, run for time `q.1 - t₀`. -/
theorem eventuallyEq_flowOf_sub_of_isMIntegralCurveOn [CompleteSpace E] [T2Space M]
    [IsManifold I 1 M] [BoundarylessManifold I M] {S : Type*} [TopologicalSpace S]
    {Φ : ℝ × S → M} (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hΦ : ∀ s, IsMIntegralCurveOn (fun t ↦ Φ (t, s)) v (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b)
    (ht : t ∈ Ioo a b) (s : S) :
    Φ =ᶠ[𝓝 (t, s)] fun q ↦ flowOf v (q.1 - t₀) (Φ (t₀, q.2)) := by
  filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (mk_mem_prod ht (mem_univ s))] with p hp
  exact ((hΦ p.2).flowOf_sub_eq hv ht₀ hp.1).symm

/-- If the lines `t ↦ Φ (t, s)` of `Φ : ℝ × S → M` are integral curves of the `C^n` field `v`,
`1 ≤ n`, on `(a, b)` and the slice `Φ (t₀, ·)` at some `t₀ ∈ (a, b)` is `C^n`, then `Φ` is `C^n`
at every point of `(a, b) × S`. -/
theorem contMDiffAt_of_isMIntegralCurveOn [CompleteSpace E] [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M] {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] {Φ : ℝ × S → M}
    (hv : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hΦ : ∀ s, IsMIntegralCurveOn (fun t ↦ Φ (t, s)) v (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b)
    (hΦ₀ : ContMDiff J I n fun s ↦ Φ (t₀, s)) (ht : t ∈ Ioo a b) (s : S) :
    ContMDiffAt (𝓘(ℝ).prod J) I n Φ (t, s) :=
  (contMDiffAt_flowOf_comp hn hv (contMDiffAt_fst.sub contMDiffAt_const)
    (hΦ₀.comp contMDiff_snd).contMDiffAt ((hΦ s).sub_mem_flowDomain ht₀ ht)).congr_of_eventuallyEq
    (eventuallyEq_flowOf_sub_of_isMIntegralCurveOn (hv.of_le (mod_cast hn)) hΦ ht₀ ht s)

end IntegralCurve

section Translation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 1 M] [BoundarylessManifold I M] {v : (x : M) → TangentSpace I x}

/-- **Equivariance of flows.** The maximal flow of a `C¹` vector field `v` that is invariant under
a `C¹` group action (the differential of each `g • ·` carries `v x` to `v (g • x)`) commutes
with the action. -/
theorem smul_flowOf {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I 1 G M]
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hinv : ∀ (g : G) (x : M), mfderiv I I (g • ·) x (v x) = v (g • x)) (g : G) (t : ℝ)
    (x : M) :
    g • flowOf v t x = flowOf v t (g • x) := by
  simpa [Diffeomorph.coe_constSmul] using (Diffeomorph.constSmul I 1 g).apply_flowOf one_ne_zero
    hv (by rw [Diffeomorph.coe_constSmul]; exact hinv g) t x

/-- If a `C¹` vector field `v` satisfies `df(v) = 1` on a set `W`, then
`f (φ_t x) = f x + t` for the maximal flow `φ` of `v`, whenever `(t, x)` is in the flow domain
and the trajectory from time `0` to time `t` stays in `W`. -/
theorem apply_flowOf_eq_add
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {f : M → ℝ} {W : Set M} (hfv : ∀ y ∈ W, mfderiv I 𝓘(ℝ) f y (v y) = 1) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) (htW : ∀ s ∈ uIcc 0 t, flowOf v s x ∈ W) :
    f (flowOf v t x) = f x + t := by
  -- `df(v) = 1 ≠ 0` on `W`, so `f` is differentiable there.
  have hf (y : M) (hy : y ∈ W) : MDifferentiableAt I 𝓘(ℝ) f y :=
    mdifferentiableAt_of_mvfderiv_apply_ne_zero (v := v y) (by
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      hfv y hy]
      exact one_ne_zero)
  have hderiv : ∀ s ∈ uIcc 0 t,
      HasDerivWithinAt (fun s ↦ f (flowOf v s x) - s) 0 (uIcc 0 t) s := by
    intro s hs
    have hd := hasDerivAt_comp_flowOf hv (uIcc_subset_setOf_mem_flowDomain ht hs)
      (hf _ (htW s hs))
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    hfv _ (htW s hs)] at hd
    have hd' : HasDerivAt (fun s ↦ f (flowOf v s x) - s) (1 - 1) s := hd.sub (hasDerivAt_id' s)
    rw [sub_self] at hd'
    exact hd'.hasDerivWithinAt
  have h := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun _ _ ↦ by simp : ∀ s ∈ uIcc 0 t, ‖(0 : ℝ)‖ ≤ 0) left_mem_uIcc right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, flowOf_zero] at h
  linarith

/-- **Local translation along the flow.** If a `C¹` vector field `v` satisfies `df(v) = 1` on a
neighbourhood `W` of `φ_r x`, where `φ` is the maximal flow of `v` and `(r, x)` is in its domain,
then `f (φ_s x) = f (φ_r x) + (s - r)` for all `s` near `r`. -/
theorem eventually_apply_flowOf_eq_add
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {f : M → ℝ} {W : Set M} (hfv : ∀ y ∈ W, mfderiv I 𝓘(ℝ) f y (v y) = 1) {r : ℝ} {x : M}
    (hr : (r, x) ∈ flowDomain v) (hW : W ∈ 𝓝 (flowOf v r x)) :
    ∀ᶠ s in 𝓝 r, f (flowOf v s x) = f (flowOf v r x) + (s - r) := by
  have hdom : {s | (s, x) ∈ flowDomain v} ∈ 𝓝 r := by
    simpa only [mem_flowDomain, ofPred_mem_eq] using
      isOpen_maximalIntegralCurveInterval.mem_nhds (mem_flowDomain.mp hr)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem hdom ((mdifferentiableAt_flowOf hv hr).continuousAt.preimage_mem_nhds hW))
  filter_upwards [Metric.ball_mem_nhds r hε] with s hs
  -- The times from `r` to `s` stay in the ball, so in the domain and, flowed, in `W`.
  have hmem (q : ℝ) (hq : q ∈ uIcc 0 (s - r)) : r + q ∈ Metric.ball r ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs ⊢
    rcases mem_uIcc.1 hq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hsr : (s - r, flowOf v r x) ∈ flowDomain v := by
    rw [mem_flowDomain_flowOf_iff hv hr, add_sub_cancel]
    exact (hball hs).1
  have key := apply_flowOf_eq_add hv hfv hsr fun q hq ↦ by
    have hq' : (q, flowOf v r x) ∈ flowDomain v :=
      (mem_flowDomain_flowOf_iff hv hr).2 (hball (hmem q hq)).1
    rw [(flowOf_add hv hr hq').2]
    exact (hball (hmem q hq)).2
  rwa [(flowOf_add hv hr hsr).2, add_sub_cancel] at key

/-- **Translation along the flow between two levels.** Let `v` be a `C¹` vector field with
maximal flow `φ`, with time `t` defined at `x`, and `f` a continuous function with `df(v) = 1` on
an open set `W`. If `W` contains every point where `f` takes a value between `f x` and `f x + t`,
then `f (φ_t x) = f x + t`, for `t` of either sign. -/
theorem apply_flowOf_eq_add_of_preimage_uIcc_subset
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {f : M → ℝ} (hf : Continuous f) {W : Set M}
    (hW : IsOpen W) (hfv : ∀ y ∈ W, mfderiv I 𝓘(ℝ) f y (v y) = 1) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain v) (hband : f ⁻¹' uIcc (f x) (f x + t) ⊆ W) :
    f (flowOf v t x) = f x + t := by
  have hdom := uIcc_subset_setOf_mem_flowDomain ht
  have hloc (r : ℝ) (hr : f (flowOf v r x) = f x + r) (hrt : r ∈ uIcc 0 t) :
      ∀ᶠ s in 𝓝 r, f (flowOf v s x) = f x + s := by
    have hrW : flowOf v r x ∈ W := hband <| by
      rw [mem_preimage, hr, mem_uIcc]
      rcases mem_uIcc.1 hrt with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    filter_upwards [eventually_apply_flowOf_eq_add hv hfv (hdom hrt) (hW.mem_nhds hrW)]
      with s hs
    rw [hs, hr]
    ring
  -- The times near which `f` grows like time along the trajectory form an open set that
  -- contains `0` and is closed in `uIcc 0 t`, so contains all of it. For the closedness,
  -- `s ↦ f (φ_s x) - s` is continuous at each time of `uIcc 0 t` and equals `f x` on that set.
  have hsub : uIcc 0 t ⊆ {r | ∀ᶠ s in 𝓝 r, f (flowOf v s x) = f x + s} := by
    refine isPreconnected_uIcc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨0, left_mem_uIcc, hloc 0 (by rw [flowOf_zero, add_zero]) left_mem_uIcc⟩ ?_
    rintro r ⟨hr, hrt⟩
    have hg : ContinuousAt (fun s ↦ f (flowOf v s x) - s) r :=
      (hf.continuousAt.comp (mdifferentiableAt_flowOf hv (hdom hrt)).continuousAt).sub
        continuousAt_id
    have himage : (fun s ↦ f (flowOf v s x) - s) ''
        {r | ∀ᶠ s in 𝓝 r, f (flowOf v s x) = f x + s} ⊆ {f x} := by
      rintro _ ⟨s, hs, rfl⟩
      simp only [mem_singleton_iff]
      rw [hs.self_of_nhds, add_sub_cancel_right]
    have hr' := closure_mono himage (mem_closure_image hg hr)
    rw [closure_singleton, mem_singleton_iff] at hr'
    exact hloc r (by linarith) hrt
  exact (hsub right_mem_uIcc).self_of_nhds

/-- If the orbit of `x` under a `C¹` field lies in `A` for the times between `-T` and `0`, then
the orbit of `φ_{-T} x` lies in `A` for the times between `0` and `T`. -/
theorem mapsTo_flowOf_flowOf_neg
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {T : ℝ} {x : M} (hxT : (-T, x) ∈ flowDomain v) {A : Set M}
    (hxA : MapsTo (fun s ↦ flowOf v s x) (uIcc (-T) 0) A) :
    MapsTo (fun s ↦ flowOf v s (flowOf v (-T) x)) (uIcc 0 T) A := fun s hs ↦ by
  have hyT : (T, flowOf v (-T) x) ∈ flowDomain v := by
    simpa only [neg_neg] using neg_mem_flowDomain_flowOf hv hxT
  dsimp only
  rw [(flowOf_add hv hxT (uIcc_subset_setOf_mem_flowDomain hyT hs)).2]
  refine hxA ?_
  rwa [← mem_preimage, preimage_const_add_uIcc, sub_self, zero_sub, neg_neg]

/-- **Flowing back along one field and forward along another carries one field to the other.**
Let `v` be a `C¹` field on `M` and `v'` a `C¹` field on an open set `W`. If the flow of `v` takes
`x` at time `-T` to a point `y` of `W`, the flow of `v'` is defined at `(T, y)`, and
`v' y = v y`, then the derivative of `φ'_T ∘ φ_{-T}` at `x` takes `v x` to `v'` at the image
point. -/
theorem mfderiv_flowOf_mfderiv_flowOf_neg_apply_self [CompleteSpace E]
    {W : TopologicalSpace.Opens M} {v' : (y : W) → TangentSpace I y}
    (hv : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, v z⟩ : TangentBundle I M)))
    (hv' : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, v' z⟩ : TangentBundle I W)))
    {T : ℝ} {x : M} (hxT : (-T, x) ∈ flowDomain v) (hxW : flowOf v (-T) x ∈ W)
    (hyT : (T, (⟨_, hxW⟩ : W)) ∈ flowDomain v')
    (hvv' : v' ⟨_, hxW⟩ = v (flowOf v (-T) x)) :
    mfderiv I I (flowOf v' T) ⟨_, hxW⟩ (mfderiv I I (flowOf v (-T)) x (v x)) =
      v' (flowOf v' T ⟨_, hxW⟩) := by
  rw [mfderiv_flowOf_apply_self hv hxT, ← hvv', mfderiv_flowOf_apply_self hv' hyT]

/-- **The differential of a flow-out along a time function.** At a point `z` where `φ_{τ z}(g z)`
is defined, the differential of `y ↦ φ_{τ y}(g y)` sends `w` to `dφ_{τ z}(dτ(w) • v + dg(w))`,
since `dφ_{τ z}` carries `v (g z)` to `v (φ_{τ z}(g z))`. -/
theorem mfderiv_flowOf_comp_prodMk_apply_eq_mfderiv_flowOf_apply [CompleteSpace E]
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {τ : N → ℝ}
    {g : N → M} {z : N} (hτ : MDifferentiableAt J 𝓘(ℝ) τ z) (hg : MDifferentiableAt J I g z)
    (hz : (τ z, g z) ∈ flowDomain v) (w : TangentSpace J z) :
    mfderiv J I (fun y ↦ flowOf v (τ y) (g y)) z w =
      mfderiv I I (flowOf v (τ z)) (g z) (mvfderiv J τ z w • v (g z) + mfderiv J I g z w) := by
  rw [map_add, map_smul, mfderiv_flowOf_apply_self hv hz]
  exact mfderiv_flowOf_comp_prodMk_apply hv hτ hg hz w

section Band

variable (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
  (hcomplete : IsCompleteVectorField v) {f : M → ℝ} (hf : Continuous f) {W : Set M}
  (hW : IsOpen W) (hfv : ∀ y ∈ W, mfderiv I 𝓘(ℝ) f y (v y) = 1) {a b : ℝ}
  (hband : f ⁻¹' Icc a b ⊆ W)
include hv hcomplete hf hW hfv hband

/-- **The flow from the bottom level of a band.** Let `v` be a complete `C¹` vector field with
maximal flow `φ`, and `f` a continuous function with `df(v) = 1` on an open set containing the
band `f⁻¹([a, b])`. Flowing a point of the level `f = a` for time `s - a`, with `s ∈ [a, b]`,
lands on the level `f = s`. -/
theorem apply_flowOf_sub_eq {x : M} (hx : f x = a) {s : ℝ} (hs : s ∈ Icc a b) :
    f (flowOf v (s - a) x) = s := by
  have hsub : uIcc (f x) (f x + (s - a)) ⊆ Icc a b := by
    rw [hx, add_sub_cancel]
    exact uIcc_subset_Icc (left_mem_Icc.2 (hs.1.trans hs.2)) hs
  rw [apply_flowOf_eq_add_of_preimage_uIcc_subset hv hf hW hfv
    (hcomplete.mem_flowDomain _ _) ((preimage_mono hsub).trans hband), hx, add_sub_cancel]

/-- **The flow from the bottom level of a band is injective.** Under the hypotheses of
`TauCeti.apply_flowOf_sub_eq`, the map `(x, s) ↦ φ_{s - a} x` from the product of the level
`f = a` with `[a, b]` to `M` is injective. -/
theorem flowOf_sub_level_injective :
    Function.Injective fun p : {x : M // f x = a} × Icc a b ↦ flowOf v (p.2 - a) p.1 := by
  rintro ⟨⟨x, hx⟩, s, hs⟩ ⟨⟨y, hy⟩, s', hs'⟩ h
  dsimp only at h
  obtain rfl : s = s' := by
    rw [← apply_flowOf_sub_eq hv hcomplete hf hW hfv hband hx hs, h,
      apply_flowOf_sub_eq hv hcomplete hf hW hfv hband hy hs']
  obtain rfl : x = y := by
    rw [← flowOf_neg_flowOf hv (hcomplete.mem_flowDomain (s - a) x), h,
      flowOf_neg_flowOf hv (hcomplete.mem_flowDomain (s - a) y)]
  rfl

/-- **The flow from the bottom level sweeps out the band.** Under the hypotheses of
`TauCeti.apply_flowOf_sub_eq`, the range of the map `(x, s) ↦ φ_{s - a} x` from the product of
the level `f = a` with `[a, b]` to `M` is the band `f⁻¹([a, b])`. -/
theorem range_flowOf_sub_level :
    range (fun p : {x : M // f x = a} × Icc a b ↦ flowOf v (p.2 - a) p.1) = f ⁻¹' Icc a b := by
  ext y
  constructor
  · rintro ⟨⟨⟨x, hx⟩, s, hs⟩, rfl⟩
    rw [mem_preimage, apply_flowOf_sub_eq hv hcomplete hf hW hfv hband hx hs]
    exact hs
  · intro hy
    have hsub : uIcc (f y) (f y + (a - f y)) ⊆ Icc a b := by
      rw [add_sub_cancel]
      exact uIcc_subset_Icc hy (left_mem_Icc.2 (hy.1.trans hy.2))
    have hlev : f (flowOf v (a - f y) y) = a := by
      rw [apply_flowOf_eq_add_of_preimage_uIcc_subset hv hf hW hfv
        (hcomplete.mem_flowDomain _ _) ((preimage_mono hsub).trans hband), add_sub_cancel]
    refine ⟨(⟨_, hlev⟩, ⟨f y, hy⟩), ?_⟩
    dsimp only
    rw [← neg_sub (f y) a, flowOf_flowOf_neg hv hcomplete]

end Band

end Translation

section CompactSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The maximal integral curve of a compactly supported `C¹` vector field on a complete real
normed space is a global integral curve. -/
theorem isIntegralCurve_maximalIntegralCurve_of_isCompact {v : E → E} {K : Set E}
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hK : IsCompact K) (hzero : ∀ y ∉ K, v y = 0) (x : E) :
    IsIntegralCurve (maximalIntegralCurve (I := 𝓘(ℝ, E)) v x) (fun _ ↦ v) :=
  isMIntegralCurve_iff_isIntegralCurve.1 <|
    isMIntegralCurve_maximalIntegralCurve_of_eq_univ hv
      ((isCompleteVectorField_of_isCompact_of_eq_zero_off hv hK hzero)
        |>.maximalIntegralCurveInterval_eq_univ x)

end CompactSupport

end TauCeti

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The maximal integral curve of a vector field `v : E → E` on a real normed space starts at its
initial point. This is `maximalIntegralCurve_zero`, stated for a field valued in the tangent
spaces of `E`; `simp` does not find that one for an `E`-valued field, nor does `rw` unless
`v` is named. -/
@[simp]
theorem maximalIntegralCurve_zero_of_vectorSpace (v : E → E) (x : E) :
    maximalIntegralCurve (I := 𝓘(ℝ, E)) v x 0 = x :=
  maximalIntegralCurve_zero

/-- If a `C¹` vector field `v` on a real normed space equals the constant `c` at the points
`x + s • c` for `s ∈ (a, b)`, an interval containing `0`, then the maximal integral curve of `v`
through `x` is `s ↦ x + s • c` on `(a, b)`. -/
theorem maximalIntegralCurve_eqOn_add_smul {v : E → E}
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)))
    {x c : E} {a b : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b) (hvc : ∀ s ∈ Ioo a b, v (x + s • c) = c) :
    EqOn (maximalIntegralCurve (I := 𝓘(ℝ, E)) v x) (fun s ↦ x + s • c) (Ioo a b) := by
  have hline : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) (fun s : ℝ ↦ x + s • c) v (Ioo a b) :=
    fun s hs ↦ (hvc s hs).symm ▸ (TauCeti.isMIntegralCurve_translation c x s).hasMFDerivWithinAt
  exact hline.eqOn_maximalIntegralCurve hv h0 (by simp)

end VectorSpace

end
