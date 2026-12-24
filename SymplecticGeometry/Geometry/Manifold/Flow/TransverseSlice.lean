/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Geometry.Manifold.Flow.HittingTime

/-!
# The unique small flow time to a slice transverse to the field

Let `Φ` be the flow of a `C¹` vector field `v` on a boundaryless manifold `M`, let `π : M → W`
be `C¹` at a point `z`, with values in a finite-dimensional space, and let
`w = dπ_z (v z)` be the derivative of `π` along the field at `z`. If `w ≠ 0`, `π z` lies in a
subspace `K` complementary to the line `ℝ ∙ w`, so that `π ⁻¹' K` is near `z` a hypersurface
transverse to the field, then there are `ε > 0` and an open neighbourhood `U` of `z` such that
the orbit of each `x ∈ U` meets `π ⁻¹' K` at exactly one time `τ x` with `|τ x| < ε`, and `τ`
is continuous on `U` with `τ z = 0` (`Flow.exists_continuousOn_apply_flow_mem_of_isCompl`).

The slice is near `z` the zero level of `ℓ ∘ π`, where `ℓ` is the linear form with kernel `K`
and `ℓ w = 1`. Its derivative along the field at `z` is `1`, so Tau Ceti's hitting time
`TauCeti.flowHittingTime v (ℓ ∘ π) 0 z` of that level is, near `(0, z)`, exactly the time at
which the orbits meet it (`TauCeti.eventually_eq_flowHittingTime_iff`). That time is `C¹` at `z`
(`TauCeti.contMDiffAt_one_flowHittingTime`), hence `C¹`, and so continuous, at every point of a
neighbourhood of `z`.

## Main results

* `Flow.exists_continuousOn_apply_flow_mem_of_isCompl`: the unique small flow time to a slice
  `π ⁻¹' K` transverse to the field, continuous in the point.
* `Flow.exists_forall_eq_zero_of_apply_flow_mem_of_isCompl`: a small orbit segment through a point
  of the slice meets the slice only at that point.
* `Flow.eventually_exists_abs_lt_apply_flow_mem_of_isCompl`: every point near `z` reaches the
  slice in an arbitrarily small time.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3, §1
  (transversal sections and flow boxes).
-/

public section

open Filter Set
open scoped Manifold Topology

namespace Flow

open TauCeti

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The unique small flow time to a slice transverse to the field.** Let `Φ` be the flow of a
`C¹` vector field `v` on a boundaryless manifold, and let `π : M → W`, into a finite-dimensional
space, be `C¹` at `z`, with nonzero derivative `w = dπ_z (v z)` along the field. If `π z` lies in
a subspace `K` complementary to the line `ℝ ∙ w`, then there are `ε > 0`, an open neighbourhood
`U` of `z` and a function `τ`, continuous on `U` and vanishing at `z`, such that for each `x ∈ U`
the time `τ x` is the only `t` with `|t| < ε` and `π (Φ t x) ∈ K`. -/
theorem exists_continuousOn_apply_flow_mem_of_isCompl {v : (x : M) → TangentSpace I x}
    {Φ : Flow ℝ M} (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hΦ : flowOf v = ⇑Φ) {π : M → W} {z : M}
    (hπ : ContMDiffAt I 𝓘(ℝ, W) 1 π z) {K : Submodule ℝ W} (hzK : π z ∈ K)
    (hw : mvfderiv I π z (v z) ≠ 0) (hK : IsCompl (ℝ ∙ mvfderiv I π z (v z)) K) :
    ∃ ε > 0, ∃ U : Set M, IsOpen U ∧ z ∈ U ∧ ∃ τ : M → ℝ, τ z = 0 ∧ ContinuousOn τ U ∧
      ∀ x ∈ U, |τ x| < ε ∧ π (Φ (τ x) x) ∈ K ∧ ∀ t, |t| < ε → π (Φ t x) ∈ K → t = τ x := by
  set w := mvfderiv I π z (v z)
  -- The linear form `ℓ` with kernel `K` and `ℓ w = 1`.
  have hinj := smul_left_injective ℝ hw
  have hK' : IsCompl (LinearMap.range (LinearMap.toSpanSingleton ℝ W w)) K := by
    rwa [LinearMap.range_toSpanSingleton]
  set ℓ : W →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (LinearMap.linearProjOfIsCompl K (LinearMap.toSpanSingleton ℝ W w) hinj hK')
  have hℓK (y : W) : ℓ y = 0 ↔ y ∈ K := by
    rw [← LinearMap.ker_linearProjOfIsCompl K _ hinj hK', LinearMap.mem_ker,
      LinearMap.coe_toContinuousLinearMap']
  have hℓw : ℓ w = 1 := by
    simpa [ℓ, LinearMap.coe_toContinuousLinearMap'] using
      LinearMap.linearProjOfIsCompl_apply_left K _ hinj hK' 1
  -- The slice is near `z` the level `0` of `ℓ ∘ π`, along which the field has derivative `1`.
  have hg : ContMDiffAt I 𝓘(ℝ) 1 (ℓ ∘ π) (flowOf v 0 z) := by
    rw [flowOf_zero]
    exact ℓ.contMDiff.contMDiffAt.comp z hπ
  have hgv : mvfderiv I (ℓ ∘ π) (flowOf v 0 z) (v (flowOf v 0 z)) ≠ 0 := by
    rw [flowOf_zero, ℓ.mvfderiv_comp_apply (hπ.mdifferentiableAt one_ne_zero), hℓw]
    exact one_ne_zero
  have hT := mem_flowDomain_zero (hv z)
  have hℓz : (ℓ ∘ π) (flowOf v 0 z) = 0 := by
    rw [flowOf_zero, Function.comp_apply, hℓK]
    exact hzK
  set τ := flowHittingTime v (ℓ ∘ π) 0 z
  -- Near `(0, z)`, the solutions of `ℓ (π (Φ t x)) = 0` are the hitting times of the level,
  -- so on a box `(-ε, ε) × U₀`.
  have hFh : ∀ᶠ p in 𝓝 ((0 : ℝ), z), ℓ (π (Φ p.1 p.2)) = 0 ↔ p.1 = τ p.2 := by
    filter_upwards [eventually_eq_flowHittingTime_iff hv hT hg hgv] with p hp
    rwa [hℓz, Function.comp_apply, hΦ] at hp
  obtain ⟨A, hA, U₀, hU₀, hAU⟩ := mem_nhds_prod_iff.1 hFh
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
  -- Near `z`, the hitting time takes values in `(-ε, ε)`, and it is `C¹`.
  have hsmall : ∀ᶠ x in 𝓝 z, |τ x| < ε := by
    filter_upwards [(continuousAt_flowHittingTime (I := I)).eventually
      (Metric.ball_mem_nhds _ hε)] with x hx
    rwa [Real.dist_eq, flowHittingTime_self, sub_zero] at hx
  have hC1 := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
    (contMDiffAt_one_flowHittingTime (I := I) (v := v) (g := ℓ ∘ π) (T := 0) (p := z))
  obtain ⟨U, hUsub, hU, hzU⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hU₀ hsmall) hC1)
  have hbox {t : ℝ} {x : M} (ht : |t| < ε) (hx : x ∈ U) : ℓ (π (Φ t x)) = 0 ↔ t = τ x :=
    hAU (mk_mem_prod (hεA (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero]))
      (hUsub hx).1.1)
  refine ⟨ε, hε, U, hU, hzU, τ, flowHittingTime_self v _ 0 z,
    fun x hx ↦ (hUsub hx).2.continuousAt.continuousWithinAt, fun x hx ↦ ?_⟩
  have hτx : |τ x| < ε := (hUsub hx).1.2
  exact ⟨hτx, (hℓK _).1 ((hbox hτx hx).2 rfl), fun t ht htK ↦ (hbox ht hx).1 ((hℓK _).2 htK)⟩

/-- **A small orbit segment meets a transverse slice at most once.** Under the hypotheses of
`Flow.exists_continuousOn_apply_flow_mem_of_isCompl`, there are `ε > 0` and an open
neighbourhood `U` of `z` such that, for each `x ∈ U` on the slice `π ⁻¹' K`, the only `t` with
`|t| < ε` and `π (Φ t x) ∈ K` is `t = 0`. -/
theorem exists_forall_eq_zero_of_apply_flow_mem_of_isCompl {v : (x : M) → TangentSpace I x}
    {Φ : Flow ℝ M} (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hΦ : flowOf v = ⇑Φ) {π : M → W} {z : M}
    (hπ : ContMDiffAt I 𝓘(ℝ, W) 1 π z) {K : Submodule ℝ W} (hzK : π z ∈ K)
    (hw : mvfderiv I π z (v z) ≠ 0) (hK : IsCompl (ℝ ∙ mvfderiv I π z (v z)) K) :
    ∃ ε > 0, ∃ U : Set M, IsOpen U ∧ z ∈ U ∧
      ∀ x ∈ U, π x ∈ K → ∀ t, |t| < ε → π (Φ t x) ∈ K → t = 0 := by
  obtain ⟨ε, hε, U, hU, hzU, τ, -, -, hτ⟩ :=
    exists_continuousOn_apply_flow_mem_of_isCompl hv hΦ hπ hzK hw hK
  refine ⟨ε, hε, U, hU, hzU, fun x hx hxK t ht htK ↦ ?_⟩
  -- Both `0` and `t` are small times at which the orbit of `x` is on the slice.
  have h0 := (hτ x hx).2.2 0 (by simpa using hε) (by rwa [Flow.map_zero_apply])
  exact ((hτ x hx).2.2 t ht htK).trans h0.symm

/-- **Small flow times to a slice transverse to the field, near a point.** Under the hypotheses
of `Flow.exists_continuousOn_apply_flow_mem_of_isCompl`, except that the derivative of `π` along
the field at `z` may vanish, for every `η > 0` the orbit of every point near `z` meets the slice
`π ⁻¹' K` at some time `t` with `|t| < η`. If that derivative vanishes, then `K` is the whole
space and `t = 0` works. -/
theorem eventually_exists_abs_lt_apply_flow_mem_of_isCompl {v : (x : M) → TangentSpace I x}
    {Φ : Flow ℝ M} (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hΦ : flowOf v = ⇑Φ) {π : M → W} {z : M}
    (hπ : ContMDiffAt I 𝓘(ℝ, W) 1 π z) {K : Submodule ℝ W} (hzK : π z ∈ K)
    (hK : IsCompl (ℝ ∙ mvfderiv I π z (v z)) K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 z, ∃ t, |t| < η ∧ π (Φ t x) ∈ K := by
  by_cases hw : mvfderiv I π z (v z) = 0
  · rw [hw, Submodule.span_singleton_eq_bot.2 rfl] at hK
    refine Eventually.of_forall fun x ↦ ⟨0, by simpa using hη, ?_⟩
    rw [eq_top_of_bot_isCompl hK]
    exact Submodule.mem_top
  obtain ⟨_, -, U, hU, hzU, τ, hτ0, hτc, hτU⟩ :=
    exists_continuousOn_apply_flow_mem_of_isCompl hv hΦ hπ hzK hw hK
  -- The hitting time is continuous at `z`, where it vanishes, so it is small near `z`.
  have hsmall : ∀ᶠ x in 𝓝 z, |τ x| < η := by
    filter_upwards [(hτc.continuousAt (hU.mem_nhds hzU)).eventually
      (Metric.ball_mem_nhds (τ z) hη)] with x hx
    rwa [hτ0, Real.dist_eq, sub_zero] at hx
  filter_upwards [hsmall, hU.mem_nhds hzU] with x hx hxU
  exact ⟨τ x, hx, (hτU x hxU).2.1⟩

end Flow

end
