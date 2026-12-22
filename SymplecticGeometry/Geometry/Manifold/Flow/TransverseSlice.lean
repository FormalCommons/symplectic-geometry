/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Flow.HittingTime

/-!
# The unique small flow time to a slice transverse to the field

Let `Φ` be the flow of a complete `C¹` vector field `v` on a boundaryless manifold `M`, let
`π : M → W` be `C¹` at a point `z`, with values in a finite-dimensional space, and let
`w = dπ_z (v z)` be the derivative of `π` along the field at `z`. If `w ≠ 0`, `π z` lies in a
subspace `K` complementary to the line `ℝ ∙ w`, so that `π ⁻¹' K` is near `z` a hypersurface
transverse to the field, then there are `ε > 0` and an open neighbourhood `U` of `z` such that
the orbit of each `x ∈ U` meets `π ⁻¹' K` at exactly one time `τ x` with `|τ x| < ε`, and `τ`
is continuous on `U` with `τ z = 0` (`Flow.exists_continuousOn_apply_flow_mem_of_isCompl`).

The slice is near `z` the zero level of `ℓ ∘ π`, where `ℓ` is the linear form with kernel `K`
and `ℓ w = 1`. Its derivative along the field at `z` is `1`, so Tau Ceti's hitting time
`TauCeti.flowHittingTime v (ℓ ∘ π) 0 z` of that level is, near `(0, z)`, exactly the time at
which the orbits meet it (`TauCeti.eventually_eq_flowHittingTime_iff`). Tau Ceti gives the
continuity of the hitting time at `z` only (`TauCeti.continuousAt_flowHittingTime`); the
continuity on a neighbourhood follows from the uniqueness alone: a time that is locally the only
solution of an equation that is continuous in the time and the point, and that is continuous at
one point, is continuous near it (`ContinuousAt.exists_isOpen_continuousOn_of_eventually_iff`),
since its cluster values are again solutions.

## Main results

* `ContinuousAt.exists_isOpen_continuousOn_of_eventually_iff`: a time that is near `(0, z)` the
  unique solution of `F (t, x) = c`, with `F` continuous there, and that is continuous at `z` and
  vanishes there, is the unique small solution on an open neighbourhood of `z`, and continuous on
  it.
* `Flow.exists_continuousOn_apply_flow_mem_of_isCompl`: the unique small flow time to a slice
  `π ⁻¹' K` transverse to the field, continuous in the point.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3, §1
  (transversal sections and flow boxes).
-/

public section

open Filter Set
open scoped Manifold Topology

/-- **A locally unique solution is continuous near a point of continuity.** Let `F (t, x) = c` be
an equation with `F` continuous near `(0, z)`, whose solutions near `(0, z)` are exactly the points
`(h x, x)`, and let `h` be continuous at `z` with `h z = 0`. Then there are `ε > 0` and an open
neighbourhood `U` of `z` such that for each `x ∈ U` the time `h x` is the only `t` with `|t| < ε`
and `F (t, x) = c`, and `h` is continuous on `U`. -/
theorem ContinuousAt.exists_isOpen_continuousOn_of_eventually_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] {F : ℝ × X → Y} {c : Y} {h : X → ℝ}
    {z : X} (hh : ContinuousAt h z) (hz : h z = 0)
    (hF : ∀ᶠ p in 𝓝 ((0 : ℝ), z), ContinuousAt F p)
    (hFh : ∀ᶠ p in 𝓝 ((0 : ℝ), z), F p = c ↔ p.1 = h p.2) :
    ∃ ε > 0, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ ContinuousOn h U ∧
      ∀ x ∈ U, |h x| < ε ∧ F (h x, x) = c ∧ ∀ t, |t| < ε → F (t, x) = c → t = h x := by
  -- A box `(-ε, ε) × U₀` on which `F` is continuous and its solutions are the graph of `h`.
  obtain ⟨A, hA, U₀, hU₀, hAU⟩ := mem_nhds_prod_iff.1 (hF.and hFh)
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
  obtain ⟨U₁, hU₁U₀, hU₁, hzU₁⟩ := mem_nhds_iff.1 hU₀
  have hbox {t : ℝ} {x : X} (ht : |t| < ε) (hx : x ∈ U₁) :
      ContinuousAt F (t, x) ∧ (F (t, x) = c ↔ t = h x) :=
    hAU (mk_mem_prod (hεA (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])) (hU₁U₀ hx))
  -- Near `z`, the values of `h` lie well inside `(-ε, ε)`.
  have hsmall : ∀ᶠ x in 𝓝 z, |h x| < ε / 2 := by
    filter_upwards [hh.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with x hx
    rwa [Real.dist_eq, hz, sub_zero] at hx
  obtain ⟨V, hVsmall, hV, hzV⟩ := mem_nhds_iff.1 hsmall
  have hε2 : ε / 2 < ε := half_lt_self hε
  have hmem {x : X} (hx : x ∈ U₁ ∩ V) : |h x| < ε ∧ F (h x, x) = c :=
    ⟨(hVsmall hx.2).trans hε2, (hbox ((hVsmall hx.2).trans hε2) hx.1).2.2 rfl⟩
  refine ⟨ε, hε, U₁ ∩ V, hU₁.inter hV, ⟨hzU₁, hzV⟩, fun x₀ hx₀ ↦ ?_, fun x hx ↦
    ⟨(hmem hx).1, (hmem hx).2, fun t ht htc ↦ (hbox ht hx.1).2.1 htc⟩⟩
  -- Every cluster value `s` of `h` at `x₀` solves the equation at `x₀`, so it is `h x₀`.
  refine ContinuousAt.continuousWithinAt ?_
  refine (isCompact_closedBall (0 : ℝ) (ε / 2)).tendsto_nhds_of_unique_mapClusterPt
    ?_ fun s hs hcl ↦ ?_
  · filter_upwards [hV.mem_nhds hx₀.2] with x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (hVsmall hx).le
  have hsε : |s| < ε := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
    exact hs.trans_lt hε2
  refine (hbox hsε hx₀.1).2.1 (by_contra fun hne ↦ ?_)
  obtain ⟨A', hA', B', hB', hAB'⟩ :=
    mem_nhds_prod_iff.1 ((hbox hsε hx₀.1).1.eventually_ne hne)
  obtain ⟨x, hxA, hxB, hxU⟩ := ((hcl.frequently hA').and_eventually
    (inter_mem hB' ((hU₁.inter hV).mem_nhds hx₀))).exists
  exact hAB' (mk_mem_prod hxA hxB) (hmem hxU).2

namespace Flow

open TauCeti

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The unique small flow time to a slice transverse to the field.** Let `Φ` be the flow of a
complete `C¹` vector field `v` on a boundaryless manifold, and let `π : M → W`, into a
finite-dimensional space, be `C¹` at `z`, with nonzero derivative `w = dπ_z (v z)` along the field.
If `π z` lies in a subspace `K` complementary to the line `ℝ ∙ w`, then there are `ε > 0`, an open
neighbourhood `U` of `z` and a function `τ`, continuous on `U` and vanishing at `z`, such that for
each `x ∈ U` the time `τ x` is the only `t` with `|t| < ε` and `π (Φ t x) ∈ K`. -/
theorem exists_continuousOn_apply_flow_mem_of_isCompl {v : (x : M) → TangentSpace I x}
    {Φ : Flow ℝ M} (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) (hΦ : flowOf v = ⇑Φ) {π : M → W} {z : M}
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
    rw [flowOf_zero, mvfderiv_comp_apply z ℓ.mdifferentiableAt
      (hπ.mdifferentiableAt one_ne_zero)]
    rw [mvfderiv_eq_fderiv, ℓ.fderiv]
    -- `mvfderiv` is `mfderiv` followed by the identification of the tangent space of `W` with `W`.
    simp only [w, mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hℓw
    simp [hℓw]
  have hT := hcomplete.mem_flowDomain 0 z
  have hℓz : (ℓ ∘ π) (flowOf v 0 z) = 0 := by
    rw [flowOf_zero, Function.comp_apply, hℓK]
    exact hzK
  -- Near `(0, z)`, the solutions of `ℓ (π (Φ t x)) = 0` are the hitting times of the level.
  have hFh : ∀ᶠ p in 𝓝 ((0 : ℝ), z),
      ℓ (π (Φ p.1 p.2)) = 0 ↔ p.1 = flowHittingTime v (ℓ ∘ π) 0 z p.2 := by
    filter_upwards [eventually_eq_flowHittingTime_iff hv hT hg hgv] with p hp
    rwa [hℓz, Function.comp_apply, hΦ] at hp
  -- `π` is continuous near `z`, so `(t, x) ↦ ℓ (π (Φ t x))` is continuous near `(0, z)`.
  have hcΦ : Continuous fun p : ℝ × M ↦ Φ p.1 p.2 := Φ.continuous continuous_fst continuous_snd
  have hF : ∀ᶠ p in 𝓝 ((0 : ℝ), z), ContinuousAt (fun p : ℝ × M ↦ ℓ (π (Φ p.1 p.2))) p := by
    have hπz := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hπ
    rw [← Φ.map_zero_apply z] at hπz
    filter_upwards [hcΦ.continuousAt.eventually hπz] with p hp
    exact ℓ.continuous.continuousAt.comp
      (hp.continuousAt.comp (f := fun p : ℝ × M ↦ Φ p.1 p.2) hcΦ.continuousAt)
  obtain ⟨ε, hε, U, hU, hzU, hcont, hunique⟩ :=
    continuousAt_flowHittingTime.exists_isOpen_continuousOn_of_eventually_iff
      (flowHittingTime_self v (ℓ ∘ π) 0 z) hF hFh
  refine ⟨ε, hε, U, hU, hzU, flowHittingTime v (ℓ ∘ π) 0 z, flowHittingTime_self v _ 0 z, hcont,
    fun x hx ↦ ?_⟩
  obtain ⟨hlt, hmem, huniq⟩ := hunique x hx
  exact ⟨hlt, (hℓK _).1 hmem, fun t ht htK ↦ huniq t ht ((hℓK _).2 htK)⟩

end Flow

end
