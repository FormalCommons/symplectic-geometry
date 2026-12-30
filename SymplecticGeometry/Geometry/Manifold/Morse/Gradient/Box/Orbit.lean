/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Reading
import SymplecticGeometry.Dynamics.Flow.Orbit.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.NearFactor
import SymplecticGeometry.Geometry.Manifold.Flow.TransverseSlice
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Velocity
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

/-!
# The exit and entrance vectors of an orbit in a box chart

Let `B` be a box chart (`SymplecticGeometry.NegGradientBoxChart`) at a critical point `c` of `f`,
for the negative gradient flow `φ` of a metric `g`. This file reads an orbit of `φ` that leaves
or reaches `c` as a vector of the unstable or the stable subspace of `B`, as small as wanted.

* An orbit in the unstable set of `c` passes, in backward time, as close to `c` as wanted, where
  the chart reads it in the kernel of `P`: it passes through the point `B.q.symm v` for an
  arbitrarily small unstable vector `z`, `v` being the image of `z` in the kernel of `P`. If the
  orbit tends to `c'` in forward time, so does the orbit through `B.q.symm v`.
* An orbit that tends to `c` in forward time is eventually read in the range of `P`, and its
  chart value there, as a stable vector, is eventually as small as wanted, and not `0` unless
  the orbit is the rest point `c`, since the chart is injective and sends `c` to `0`.
* An orbit that the chart reads, near time `0`, in the kernel of a linear map is read with
  velocity in that kernel. So where the chart reads the stable set of `c` in the range of `P`, an
  orbit in that set is read with velocity in the range of `P`, and its stable coordinate moves
  with nonzero velocity unless the orbit is the rest point `c`.
* Where the chart reads the unstable set of `c` in the kernel of `P`, the unstable coordinate
  moves with nonzero velocity along every orbit in that set other than the rest point, so near a
  point of the unstable axis other than `c` its level sets are sections transverse to the flow.
* Near a point `B.read (y₀, 0)` at which the stable coordinate moves with nonzero velocity `d`,
  the orbit of every nearby point crosses the affine slice `y₀ + H₀` of stable vectors, for a
  complement `H₀` of `ℝ ∙ d`, at a small time that depends continuously on the point and is the
  only small time at which it lies on that slice; the flow for that time keeps the point in the
  source of the chart. So the orbit of every point near `B.read (y₀, 0)` reaches, in a small
  time, a point near it whose stable coordinate lies on the slice and is as close to `y₀` as
  wanted.

In the gluing through several boxes, the first vector is where the chains leave a box and the
second where they enter the next one.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.exists_unstableEquivKer_eq_negGradientFlow`: an orbit
  in the unstable set of `c` passes through the inverse chart image of an arbitrarily small
  unstable vector.
* `SymplecticGeometry.NegGradientBoxChart.exists_unstableEquivKer_tendsto_negGradientFlow`: the
  same, with the orbit through that point tending in forward time to the end of the orbit.
* `SymplecticGeometry.NegGradientBoxChart.eventually_stableEquivRange_symm_mem_ball_diff`: an
  orbit tending to `c` other than the rest point is eventually read as a nonzero stable vector of
  arbitrarily small norm.
* `SymplecticGeometry.NegGradientBoxChart.map_deriv_comp_negGradientFlow_eq_zero`: an orbit read
  in the kernel of a continuous linear map `L` near time `0` has velocity killed by `L`.
* `SymplecticGeometry.NegGradientBoxChart.P_deriv_comp_negGradientFlow`: an orbit in the stable
  set is read with velocity in the range of `P`.
* `NegGradientBoxChart.deriv_comp_readStable_negGradientFlow_ne_zero_of_mem_stableSet`: the stable
  coordinate has nonzero velocity along an orbit in the stable set other than the rest point.
* `SymplecticGeometry.NegGradientBoxChart.exists_ne_zero_read_mem_unstableSet`: an orbit from
  `x ≠ c` to `c` passes through `B.read (y₀, 0)` for an arbitrarily small nonzero stable vector
  `y₀`, at which the stable coordinate moves with nonzero velocity.
* `NegGradientBoxChart.deriv_comp_unstableEquivKer_readUnstable_negGradientFlow_ne_zero`:
  the unstable coordinate, read in the kernel of `P`, has nonzero velocity along an orbit in the
  unstable set other than the rest point.
* `SymplecticGeometry.NegGradientBoxChart.contMDiffAt_readUnstable_and_isCompl_span_mvfderiv`:
  the four hypotheses of `Flow.exists_continuousOn_apply_flow_mem_of_isCompl` for the unstable
  coordinate minus `z₀`, read in the kernel of `P`, at the point `B.read (0, z₀)` of the unstable
  axis, as `NegGradientBoxChart.contMDiffAt_readStable_and_isCompl_span_mvfderiv` gives them for
  the stable coordinate at an entrance point.
* `SymplecticGeometry.NegGradientBoxChart.contMDiffAt_readStable_sub_and_isCompl_span_mvfderiv`:
  the same four hypotheses for the stable coordinate minus `y₀` at the point `B.read (y₀, 0)`,
  where that coordinate moves with nonzero velocity.
* `SymplecticGeometry.NegGradientBoxChart.mfderiv_readStable_neg_mgradient_eq_zero`: at a point
  `B.read (0, y₀)` of the unstable factor, the derivative of the stable coordinate kills `-∇f`.
* `SymplecticGeometry.NegGradientBoxChart.mfderiv_readUnstable_neg_mgradient_eq_zero`: at a point
  `B.read (x₀, 0)` of the stable factor, the derivative of the unstable coordinate kills `-∇f`.
* `SymplecticGeometry.NegGradientBoxChart.exists_continuousOn_readStable_flow_mem_iff`: the time
  at which the orbit of a point near `B.read (y₀, 0)` crosses the slice `y₀ + H₀` of stable
  vectors, from `Flow.exists_continuousOn_apply_flow_mem_of_isCompl` applied to the stable
  coordinate minus `y₀`.
* `SymplecticGeometry.NegGradientBoxChart.eventually_exists_negGradientFlow_readStable_mem`: the
  orbit of every point near `B.read (y₀, 0)` reaches, in a small time, a point near it in the
  source of the chart whose stable coordinate lies in a given neighbourhood of `y₀` in the slice.
* `SymplecticGeometry.NegGradientBoxChart.exists_mem_nhds_forall_eq_zero_of_readStable_mem` and
  `SymplecticGeometry.NegGradientBoxChart.exists_mem_nhds_forall_eq_zero_of_unstableEquivKer_mem`:
  near `B.read (y₀, 0)`, or near `B.read (0, z₀)`, two points of one orbit on the slice are
  equal, with no bound on the time between them, by
  `SymplecticGeometry.exists_mem_nhds_forall_eq_zero_of_apply_negGradientFlow_mem_of_isCompl`.
* `SymplecticGeometry.NegGradientBoxChart.exists_continuousLinearMap_readStable_sub_section` and
  `SymplecticGeometry.NegGradientBoxChart.exists_continuousLinearMap_readUnstable_sub_section`:
  the slice through `B.read (y₀, 0)`, or through `B.read (0, z₀)`, is the zero level of a real
  function that is `C¹` there and has derivative `1` along the orbit, by
  `SymplecticGeometry.exists_continuousLinearMap_contMDiffAt_deriv_comp_negGradientFlow_eq_one`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3, §1
  (transversal sections and flow boxes).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (the gluing of broken trajectories through boxes at the
  critical points).
-/

public section

open Bundle Filter Metric Set Topology TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace NegGradientBoxChart

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **The exit vector of an orbit.** Let `ρ > 0` be a radius such that every point `w` of the
closed ball of radius `ρ` with `B.q.symm w` in the unstable set of `c` has `B.P w = 0`, and let
`x` lie in the unstable set of `c`. Then for every `ε > 0` there are an unstable vector `z` with
`‖z‖ < ε`, whose image `v` in the kernel of `P` has `‖v‖ < ρ`, and a time `t` with
`B.q.symm v = φ t x`. -/
theorem exists_unstableEquivKer_eq_negGradientFlow {ρ : ℝ} (hρ : 0 < ρ)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c → B.P w = 0)
    {x : M} (hx : x ∈ Flow.unstableSet (negGradientFlow g hf) c) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : B.unstable, ∃ t : ℝ, ‖z‖ < ε ∧ ‖(B.unstableEquivKer z : E)‖ < ρ ∧
      B.q.symm (B.unstableEquivKer z) = negGradientFlow g hf t x := by
  set φ := negGradientFlow g hf
  set C := ‖(B.unstableEquivKer.symm : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] B.unstable)‖
  have hC : 0 < C + 1 := by positivity
  -- In backward time the orbit enters the source of the chart, with a small chart value.
  have hq : Tendsto (fun t ↦ B.q (φ t x)) atBot (𝓝 0) := by
    rw [← B.apply_self]
    exact ((B.q.continuousAt B.mem_source).tendsto).comp (Flow.mem_unstableSet.1 hx)
  have hsmall : ∀ᶠ t in atBot, ‖B.q (φ t x)‖ < min ρ (ε / (C + 1)) :=
    (by simpa using hq.norm : Tendsto (fun t ↦ ‖B.q (φ t x)‖) atBot (𝓝 0)).eventually_lt_const
      (lt_min hρ (div_pos hε hC))
  obtain ⟨t, hts, htw⟩ :=
    (((Flow.mem_unstableSet.1 hx).eventually_mem (B.q.open_source.mem_nhds B.mem_source)).and
      hsmall).exists
  have hsymm : B.q.symm (B.q (φ t x)) = φ t x := B.q.left_inv hts
  -- The chart value lies in the kernel of `P`, since the orbit lies in the unstable set.
  have hker : B.q (φ t x) ∈ LinearMap.ker (B.P : E →ₗ[ℝ] E) := by
    refine hU _ (mem_closedBall_zero_iff.2 (htw.le.trans (min_le_left _ _))) ?_
    rw [hsymm]
    exact (Flow.apply_mem_unstableSet_iff φ t).2 hx
  set v : LinearMap.ker (B.P : E →ₗ[ℝ] E) := ⟨_, hker⟩
  have hv : ‖v‖ = ‖B.q (φ t x)‖ := (Submodule.norm_coe v).symm
  have hle : ‖B.unstableEquivKer.symm v‖ ≤ C * ‖v‖ :=
    (B.unstableEquivKer.symm : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] B.unstable).le_opNorm v
  refine ⟨B.unstableEquivKer.symm v, t, ?_, ?_, ?_⟩
  · calc ‖B.unstableEquivKer.symm v‖
        ≤ (C + 1) * ‖B.q (φ t x)‖ := by
          rw [← hv]
          exact hle.trans (by gcongr; linarith)
      _ < (C + 1) * (ε / (C + 1)) := by
          gcongr
          exact htw.trans_le (min_le_right _ _)
      _ = ε := mul_div_cancel₀ _ hC.ne'
  · rw [ContinuousLinearEquiv.apply_symm_apply]
    exact htw.trans_le (min_le_left _ _)
  · rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hsymm

/-- **The exit vector of an orbit, with its end.** Let `ρ > 0` be a radius such that every point
`w` of the closed ball of radius `ρ` with `B.q.symm w` in the unstable set of `c` has
`B.P w = 0`, and let `x` lie in the unstable set of `c` with forward orbit tending to `c'`. Then
for every `ε > 0` there are an unstable vector `z` with `‖z‖ < ε`, whose image `v` in the kernel
of `P` has `‖v‖ < ρ`, and a time `t` with `B.q.symm v = φ t x`, and the forward orbit of
`B.q.symm v` tends to `c'`. -/
theorem exists_unstableEquivKer_tendsto_negGradientFlow {ρ : ℝ} (hρ : 0 < ρ)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c → B.P w = 0)
    {x : M} (hx : x ∈ Flow.unstableSet (negGradientFlow g hf) c) {c' : M}
    (hx' : Tendsto (fun t ↦ negGradientFlow g hf t x) atTop (𝓝 c')) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : B.unstable, ∃ t : ℝ, ‖z‖ < ε ∧ ‖(B.unstableEquivKer z : E)‖ < ρ ∧
      B.q.symm (B.unstableEquivKer z) = negGradientFlow g hf t x ∧
      Tendsto (fun t ↦ negGradientFlow g hf t (B.q.symm (B.unstableEquivKer z))) atTop
        (𝓝 c') := by
  obtain ⟨z, t, hz, hzρ, hzx⟩ := B.exists_unstableEquivKer_eq_negGradientFlow hρ hU hx hε
  refine ⟨z, t, hz, hzρ, hzx, ?_⟩
  rw [hzx, ← Flow.mem_stableSet, Flow.apply_mem_stableSet_iff]
  exact Flow.mem_stableSet.2 hx'

/-- **The entrance vector of an orbit.** Let `ρ > 0` be a radius such that every point `w` of the
closed ball of radius `ρ` with `B.q.symm w` in the stable set of `c` lies in the range of `P`, and
let the forward orbit of `x ≠ c` tend to `c`. Then for every `r > 0`, from some time `T` on, the
chart value `B.q (φ T x)` lies in the range of `P`, and read as a stable vector it is nonzero, of
norm less than `r`. -/
theorem eventually_stableEquivRange_symm_mem_ball_diff {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c → w ∈ range B.P)
    {x : M} (hx : Tendsto (fun t ↦ negGradientFlow g hf t x) atTop (𝓝 c)) (hxc : x ≠ c)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ T in atTop, ∃ hP : B.q (negGradientFlow g hf T x) ∈ range B.P,
      B.stableEquivRange.symm ⟨B.q (negGradientFlow g hf T x), hP⟩ ∈ ball 0 r \ {0} := by
  filter_upwards [B.eventually_negGradientFlow_mem_box_of_tendsto hρ hS hx hr]
    with T hT
  obtain ⟨-, -, hTP, hTr, hTread⟩ := hT
  refine ⟨hTP, ?_, ?_⟩
  · rw [B.stableEquivRange_symm_mk_eq_readStable hTP, mem_ball_zero_iff]
    exact hTr
  · -- A zero stable coordinate would put `φ T x` at `c`, and then `x` would be the rest point,
    -- since `c`, the limit of an orbit, is fixed by the flow.
    rw [B.stableEquivRange_symm_mk_eq_readStable hTP, mem_singleton_iff]
    intro h0
    rw [h0, Prod.mk_zero_zero, read_zero] at hTread
    exact hxc (Flow.eq_of_fixed_of_mem_orbit
      (Flow.fixed_of_mem_stableSet (Flow.mem_stableSet.2 hx)) ⟨T, hTread.symm⟩)

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **An orbit read in a subspace has its velocity there.** Let `L` be a continuous linear map,
`S` a set of points, and `ρ` a radius such that `L w = 0` for every point `w` of the closed ball
of radius `ρ` with `B.q.symm w ∈ S`. Let `x` be a point of the source of `B.q` with `‖B.q x‖ < ρ`
whose orbit stays in `S` near time `0`. Then `L` vanishes on the velocity at time `0` of the orbit
`t ↦ B.q (φ t x)` read in `B`. -/
theorem map_deriv_comp_negGradientFlow_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {S : Set M} {ρ : ℝ}
    (hL : ∀ w ∈ closedBall (0 : E) ρ, B.q.symm w ∈ S → L w = 0)
    {x : M} (hx : x ∈ B.q.source) (hxρ : ‖B.q x‖ < ρ)
    (hxS : ∀ᶠ t in 𝓝 0, negGradientFlow g hf t x ∈ S) :
    L (deriv (fun t ↦ B.q (negGradientFlow g hf t x)) 0) = 0 := by
  set φ := negGradientFlow g hf
  have hγ : HasDerivAt (fun t ↦ B.q (φ t x)) (deriv (fun t ↦ B.q (φ t x)) 0) 0 :=
    (hasDerivAt_comp_negGradientFlow g hf B.mem_maximalAtlas_one
      (by rwa [Flow.map_zero_apply])).differentiableAt.hasDerivAt
  have hsrc : ∀ᶠ t in 𝓝 0, φ t x ∈ B.q.source := by
    have hcont : Tendsto (fun t ↦ φ t x) (𝓝 0) (𝓝 x) := by
      simpa using (φ.continuous continuous_id continuous_const).tendsto 0
    exact hcont (B.q.open_source.mem_nhds hx)
  have hball : ∀ᶠ t in 𝓝 0, ‖B.q (φ t x)‖ < ρ :=
    hγ.continuousAt.norm.eventually_lt continuousAt_const (by simpa using hxρ)
  -- Near time `0` the orbit read in `B` stays in the ball and in `S`, so in the kernel of `L`.
  have hker : ∀ᶠ t in 𝓝 0, L (B.q (φ t x)) = 0 := by
    filter_upwards [hsrc, hball, hxS] with t hs hb hS
    exact hL _ (mem_closedBall_zero_iff.2 hb.le) (by rwa [B.q.left_inv hs])
  exact (L.hasFDerivAt.comp_hasDerivAt 0 hγ).unique
    ((hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq hker)

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **An orbit in the stable set is read with velocity in the range of `P`.** Let every point `w`
of the closed ball of radius `ρ` with `B.q.symm w` in the stable set of `c` lie in the range of
`P`, and let `x` be a point of the stable set of `c` in the source of `B.q` with `‖B.q x‖ < ρ`.
Then the velocity at time `0` of the orbit `t ↦ B.q (φ t x)` read in `B` lies in the range of
`P`: `P` fixes it. -/
theorem P_deriv_comp_negGradientFlow {ρ : ℝ}
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c → w ∈ range B.P)
    {x : M} (hx : x ∈ B.q.source) (hxρ : ‖B.q x‖ < ρ)
    (hxS : x ∈ Flow.stableSet (negGradientFlow g hf) c) :
    B.P (deriv (fun t ↦ B.q (negGradientFlow g hf t x)) 0) =
      deriv (fun t ↦ B.q (negGradientFlow g hf t x)) 0 := by
  -- `1 - P` vanishes on the range of `P`, and the stable set is invariant under the flow.
  have h := B.map_deriv_comp_negGradientFlow_eq_zero (1 - B.P) (fun w hw hwS ↦ by
      rw [sub_apply, one_apply_eq_self, sub_eq_zero,
        ContinuousLinearMap.IsIdempotentElem.apply_coe_range B.isIdempotentElem_P
          ⟨_, LinearMap.mem_range.2 (hS w hw hwS)⟩]) hx hxρ
    (.of_forall fun t ↦ (Flow.apply_mem_stableSet_iff _ t).2 hxS)
  rw [sub_apply, one_apply_eq_self, sub_eq_zero] at h
  exact h.symm

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **The stable coordinate moves along an orbit in the stable set.** Let every point `w` of the
closed ball of radius `ρ` with `B.q.symm w` in the stable set of `c` lie in the range of `P`, and
let `x ≠ c` be a point of the stable set of `c` in the source of `B.q` with `‖B.q x‖ < ρ`. Then
the stable coordinate of the orbit of `x` has nonzero velocity at time `0`. -/
theorem deriv_comp_readStable_negGradientFlow_ne_zero_of_mem_stableSet {ρ : ℝ}
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c → w ∈ range B.P)
    {x : M} (hx : x ∈ B.q.source) (hxρ : ‖B.q x‖ < ρ)
    (hxS : x ∈ Flow.stableSet (negGradientFlow g hf) c) (hxc : x ≠ c) :
    deriv (fun t ↦ B.readStable (negGradientFlow g hf t x)) 0 ≠ 0 := by
  set φ := negGradientFlow g hf
  set u := deriv (fun t ↦ B.q (φ t x)) 0
  have hγ : HasDerivAt (fun t ↦ B.q (φ t x)) u 0 :=
    (hasDerivAt_comp_negGradientFlow g hf B.mem_maximalAtlas_one
      (by rwa [Flow.map_zero_apply])).differentiableAt.hasDerivAt
  -- A critical point is fixed by the flow, so in the stable set of `c` it is `c`; hence `x` is
  -- not critical, and the chart reads its orbit with nonzero velocity `u`, which `P` fixes.
  have hu : u ≠ 0 := deriv_comp_negGradientFlow_ne_zero g hf B.mem_maximalAtlas_one hx
    fun hcrit ↦ hxc (eq_of_mem_criticalPoints_of_mem_stableSet_negGradientFlow g hf hcrit hxS)
  have hPu : B.P u = u := B.P_deriv_comp_negGradientFlow hS hx hxρ hxS
  -- The stable coordinate is a continuous linear map `Λ` of the chart value.
  set Λ : E →L[ℝ] B.stable :=
    ContinuousLinearMap.fst ℝ _ _ ∘L B.addLEquiv.symm.toContinuousLinearMap
  have hΛq (p : M) : B.readStable p = Λ (B.q p) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearEquiv.coe_coe, addLEquiv_symm_q]
  have hΛ : HasDerivAt (fun t ↦ B.readStable (φ t x)) (Λ u) 0 := by
    -- `HasFDerivAt.comp_hasDerivAt` needs a normed codomain, and without a `RiemannianBundle`
    -- instance `B.stable` has none; `HasFDerivAt.comp` needs only a topological vector space.
    simpa only [hΛq, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((Λ.hasFDerivAt (x := B.q (φ 0 x))).comp (0 : ℝ) hγ.hasFDerivAt).hasDerivAt
  rw [hΛ.deriv]
  intro h0; apply hu
  simpa [Λ, hPu] using congrArg
    (fun v : B.stable ↦ tangentSpaceCastModel 𝓘(ℝ, E) c (v : TangentSpace 𝓘(ℝ, E) c)) h0

/-- **A trajectory into `c` enters the box on its stable factor.** Let the chart of the box chart
`B` at `c` read the points of the stable set of `c` in the closed ball of radius `R₀ > 0` in the
range of `P`, and let `z` lie on a trajectory from `x ≠ c` to `c`. Then for every `δ > 0` there is
a nonzero stable vector `y₀` with `‖y₀‖ < δ` whose point `B.read (y₀, 0)` lies on that trajectory
(it is the image of `z` under the flow for some time), hence in the unstable set of `x`, and the
stable coordinate along its orbit has nonzero velocity at time `0`. -/
theorem exists_ne_zero_read_mem_unstableSet {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : ∀ w ∈ closedBall (0 : E) R₀,
      B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c → w ∈ range B.P)
    {x z : M} (hz : z ∈ (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet c)
    (hxc : x ≠ c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y₀ : B.stable, y₀ ≠ 0 ∧ ‖y₀‖ < δ ∧
      (∃ t, negGradientFlow g hf t z = B.read (y₀, 0)) ∧
      B.read (y₀, 0) ∈ (negGradientFlow g hf).unstableSet x ∧
      deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0 ≠ 0 := by
  obtain ⟨t, hsrc, hq, -, hst, hread⟩ :=
    (B.eventually_negGradientFlow_mem_box_of_tendsto hR₀ hS (Flow.mem_stableSet.1 hz.2) hδ).exists
  have hxU : negGradientFlow g hf t z ∈ (negGradientFlow g hf).unstableSet x :=
    (Flow.apply_mem_unstableSet_iff _ t).2 hz.1
  -- The point is not `c`, which is fixed and so on no unstable set but its own.
  have hne : negGradientFlow g hf t z ≠ c := fun h ↦
    hxc (Flow.eq_of_mem_unstableSet (Flow.fixed_of_mem_stableSet hz.2) (h ▸ hxU)).symm
  have hd := B.deriv_comp_readStable_negGradientFlow_ne_zero_of_mem_stableSet hS hsrc
    (hq.trans_le (min_le_right _ _)) ((Flow.apply_mem_stableSet_iff _ t).2 hz.2) hne
  rw [← hread] at hd hxU
  refine ⟨_, fun h ↦ hne ?_, hst, ⟨t, hread.symm⟩, hxU, hd⟩
  rw [← hread, h, Prod.mk_zero_zero, B.read_zero]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **The unstable coordinate moves along an orbit in the unstable set.** Let every point `w` of
the closed ball of radius `ρ` with `B.q.symm w` in the unstable set of `c` have `B.P w = 0`, and
let `x ≠ c` be a point of the unstable set of `c` in the source of `B.q` with `‖B.q x‖ < ρ`. Then
the unstable coordinate of the orbit of `x`, read in the kernel of `P`, has nonzero velocity at
time `0`. -/
theorem deriv_comp_unstableEquivKer_readUnstable_negGradientFlow_ne_zero {ρ : ℝ}
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c → B.P w = 0)
    {x : M} (hx : x ∈ B.q.source) (hxρ : ‖B.q x‖ < ρ)
    (hxU : x ∈ Flow.unstableSet (negGradientFlow g hf) c) (hxc : x ≠ c) :
    deriv (fun t ↦ B.unstableEquivKer (B.readUnstable (negGradientFlow g hf t x))) 0 ≠ 0 := by
  set φ := negGradientFlow g hf
  set u := deriv (fun t ↦ B.q (φ t x)) 0
  have hγ : HasDerivAt (fun t ↦ B.q (φ t x)) u 0 :=
    (hasDerivAt_comp_negGradientFlow g hf B.mem_maximalAtlas_one
      (by rwa [Flow.map_zero_apply])).differentiableAt.hasDerivAt
  -- The orbit stays in the unstable set, which `B` reads in `ker P`, so `u ∈ ker P`.
  have hPu : u ∈ LinearMap.ker (B.P : E →ₗ[ℝ] E) :=
    B.map_deriv_comp_negGradientFlow_eq_zero B.P hU hx hxρ
      (.of_forall fun t ↦ (Flow.apply_mem_unstableSet_iff φ t).2 hxU)
  -- A critical point is fixed by the flow, so in the unstable set of `c` it is `c`; hence `x` is
  -- not critical, and the chart reads its orbit with nonzero velocity.
  have hu : u ≠ 0 := deriv_comp_negGradientFlow_ne_zero g hf B.mem_maximalAtlas_one hx
    fun hcrit ↦ hxc (eq_of_mem_criticalPoints_of_mem_unstableSet_negGradientFlow g hf hcrit hxU)
  -- Read in `ker P`, the unstable coordinate is the kernel component of the chart value in the
  -- splitting `B.rangeProdKerEquiv`, a continuous linear map of it, which fixes `u ∈ ker P`.
  have hd : HasDerivAt (fun t ↦ (B.rangeProdKerEquiv.symm (B.q (φ t x))).2)
      (B.rangeProdKerEquiv.symm u).2 0 :=
    (ContinuousLinearMap.snd ℝ _ _ ∘L B.rangeProdKerEquiv.symm.toContinuousLinearMap
      ).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hΛu : (B.rangeProdKerEquiv.symm u).2 = ⟨u, hPu⟩ :=
    congrArg Prod.snd (B.rangeProdKerEquiv_symm_apply_ker ⟨u, hPu⟩)
  simp only [unstableEquivKer_readUnstable_eq_snd]
  rw [hd.deriv, hΛu]
  simpa [Subtype.ext_iff] using hu

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **The unstable coordinate on the unstable axis is a transverse section of the flow.** Let
every point `w` of the closed ball of radius `ρ` with `B.q.symm w` in the unstable set of `c` have
`B.P w = 0`, and let `z₀ ≠ 0` be an unstable vector with `B.addL (0, z₀)` in the target of `B.q`,
whose image in the kernel of `P` has norm less than `ρ`, such that the point `x₀ = B.read (0, z₀)`
lies in the unstable set of `c`. Let `π` be the unstable coordinate minus `z₀`, read in the kernel
of `P`, and `H` a complement of the line spanned by the velocity at time `0` of `π` along the
orbit of `x₀`.

Then `π` is `C¹` at `x₀`, `π x₀ ∈ H`, the derivative of `π` at `x₀` along `-∇f` is nonzero, and
the line it spans is complementary to `H`: these are the hypotheses of
`Flow.exists_continuousOn_apply_flow_mem_of_isCompl` for `π`, `x₀`, `H` and the field `-∇f`. -/
theorem contMDiffAt_readUnstable_and_isCompl_span_mvfderiv {ρ : ℝ}
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c → B.P w = 0)
    {z₀ : B.unstable} (hz : B.addL (0, z₀) ∈ B.q.target)
    (hzρ : ‖(B.unstableEquivKer z₀ : E)‖ < ρ) (hz₀ : z₀ ≠ 0)
    (hzU : B.read (0, z₀) ∈ Flow.unstableSet (negGradientFlow g hf) c)
    {H : Submodule ℝ (LinearMap.ker (B.P : E →ₗ[ℝ] E))}
    (hH : IsCompl (ℝ ∙ deriv (fun t ↦ B.unstableEquivKer
      (B.readUnstable (negGradientFlow g hf t (B.read (0, z₀))) - z₀)) 0) H) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, LinearMap.ker (B.P : E →ₗ[ℝ] E)) 1
        (fun x ↦ B.unstableEquivKer (B.readUnstable x - z₀)) (B.read (0, z₀)) ∧
      B.unstableEquivKer (B.readUnstable (B.read (0, z₀)) - z₀) ∈ H ∧
      mvfderiv 𝓘(ℝ, E) (fun x ↦ B.unstableEquivKer (B.readUnstable x - z₀)) (B.read (0, z₀))
        (-Manifold.mgradient 𝓘(ℝ, E) f (B.read (0, z₀))) ≠ 0 ∧
      IsCompl (ℝ ∙ mvfderiv 𝓘(ℝ, E) (fun x ↦ B.unstableEquivKer (B.readUnstable x - z₀))
        (B.read (0, z₀)) (-Manifold.mgradient 𝓘(ℝ, E) f (B.read (0, z₀)))) H := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set x₀ := B.read (0, z₀)
  have hx₀ : x₀ ∈ B.q.source := B.read_mem_source hz
  have hread : B.readUnstable x₀ = z₀ := B.readUnstable_read hz
  -- `π` is the `C²` unstable coordinate read in `ker P`, minus a constant.
  have hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, LinearMap.ker (B.P : E →ₗ[ℝ] E)) 1
      (fun x ↦ B.unstableEquivKer (B.readUnstable x - z₀)) x₀ := by
    simp only [map_sub]
    exact ((B.contMDiffOn_unstableEquivKer_readUnstable.of_le one_le_two).contMDiffAt
      (B.q.open_source.mem_nhds hx₀)).sub contMDiffAt_const
  -- The derivative along `-∇f` is the velocity along the orbit.
  have hderiv := mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow g hf
    (hψ.mdifferentiableAt one_ne_zero)
  refine ⟨hψ, ?_, ?_, by rwa [hderiv]⟩
  · rw [hread, sub_self, map_zero]
    exact H.zero_mem
  · rw [hderiv]
    simp only [map_sub]
    rw [deriv_sub_const]
    refine B.deriv_comp_unstableEquivKer_readUnstable_negGradientFlow_ne_zero hU hx₀ ?_ hzU
      fun h ↦ hz₀ ?_
    · rwa [B.apply_read hz, addL_zero_left]
    · rw [← hread, h, readUnstable_self]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **The stable coordinate near an entrance point is a slice transverse to the field.** Let `y₀`
be a stable vector with `B.addL (y₀, 0)` in the target of `B.q`, `e = B.read (y₀, 0)`, and `d` the
velocity at time `0` of the stable coordinate along the orbit of `e` under the negative gradient
flow. Let `d ≠ 0`, and let `H₀` be a complement of the line `ℝ ∙ d` in the stable space. Then the
stable coordinate minus `y₀` is `C¹` at `e`, sends `e` into `H₀`, and has at `e` a nonzero
derivative along `-∇f`, whose line is complementary to `H₀`: these are the hypotheses of
`Flow.exists_continuousOn_apply_flow_mem_of_isCompl` for this map, `e`, `H₀` and the field
`-∇f`. -/
theorem contMDiffAt_readStable_sub_and_isCompl_span_mvfderiv {y₀ : B.stable}
    (hy₀t : B.addL (y₀, 0) ∈ B.q.target)
    (hd : deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0 ≠ 0)
    {H₀ : Submodule ℝ B.stable}
    (hH₀ : IsCompl (ℝ ∙ deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0)
      H₀) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B.stable) 1 (fun p ↦ B.readStable p - y₀) (B.read (y₀, 0)) ∧
      B.readStable (B.read (y₀, 0)) - y₀ ∈ H₀ ∧
      mvfderiv 𝓘(ℝ, E) (fun p ↦ B.readStable p - y₀) (B.read (y₀, 0))
        (-Manifold.mgradient 𝓘(ℝ, E) f (B.read (y₀, 0))) ≠ 0 ∧
      IsCompl (ℝ ∙ mvfderiv 𝓘(ℝ, E) (fun p ↦ B.readStable p - y₀) (B.read (y₀, 0))
        (-Manifold.mgradient 𝓘(ℝ, E) f (B.read (y₀, 0)))) H₀ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The shifted stable coordinate is `C¹` near `e` and vanishes at `e`.
  have hπ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B.stable) 1 (fun p ↦ B.readStable p - y₀)
      (B.read (y₀, 0)) :=
    (B.contMDiffAt_readStable (B.read_mem_source hy₀t)).sub contMDiffAt_const
  -- Its derivative along `-∇f` is the velocity `d` of the stable coordinate along the orbit.
  have hderiv : mvfderiv 𝓘(ℝ, E) (fun p ↦ B.readStable p - y₀) (B.read (y₀, 0))
      (-Manifold.mgradient 𝓘(ℝ, E) f (B.read (y₀, 0))) =
      deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0 := by
    rw [mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow g hf
      (hπ.mdifferentiableAt one_ne_zero), deriv_sub_const]
  refine ⟨hπ, ?_, hderiv ▸ hd, hderiv ▸ hH₀⟩
  rw [B.readStable_read hy₀t, sub_self]
  exact H₀.zero_mem

/-- **The stable coordinate is constant along the flow at a point of the unstable set.** Let
the box chart `B` read its box of radius `r₁` inside its chart, let the points of that box whose
reading lies in the unstable set of `c` be those on the unstable factor, and let the points of the
unstable factor of that box lie in the unstable set. Then at `B.read (0, y₀)`, with `‖y₀‖ < r₁`,
the derivative of the stable coordinate along `-∇f` vanishes. -/
theorem mfderiv_readStable_neg_mgradient_eq_zero {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hU : B.UnstableSetOnFactor r₁)
    (hU' : B.UnstableFactorInUnstableSet r₁)
    {y₀ : B.unstable} (hy₀ : ‖y₀‖ < r₁) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B.stable) B.readStable (B.read (0, y₀))
      (-Manifold.mgradient 𝓘(ℝ, E) f (B.read (0, y₀))) = 0 := by
  have hnear := B.eventually_readStable_eq_zero_iff_mem_unstableSet hread hU hU' hy₀
  have hpU := hU'.read_mem (mem_closedBall_zero_iff.2 hy₀.le)
  have hy₀t : B.addL (0, y₀) ∈ B.q.target :=
    B.addL_zero_left_mem_target hread hy₀.le
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The orbit stays in the unstable set, where the stable coordinate vanishes near the point.
  exact mfderiv_neg_mgradient_eq_zero_of_isInvariant g hf
    ((B.contMDiffAt_readStable (B.read_mem_source hy₀t)).mdifferentiableAt one_ne_zero)
    (Flow.isInvariant_unstableSet _ c) hpU
    (hnear.mono fun _ hw hs ↦ hw.2 hs)

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **The orbits near an entrance point cross a slice of stable vectors.** Let `y₀` be a stable
vector with `B.addL (y₀, 0)` in the target of `B.q`, `e = B.read (y₀, 0)`, and `d` the velocity at
time `0` of the stable coordinate along the orbit of `e` under the negative gradient flow `φ`.
Let `d ≠ 0`, and let `H₀` be a complement of the line `ℝ ∙ d` in the stable space. Then there are
`ε > 0`, an open neighbourhood `U` of `e` and a time `t₀ : M → ℝ`, continuous on `U`, with
`t₀ e = 0`, such that for every `p ∈ U`, `|t₀ p| < ε`, the point `φ (t₀ p) p` lies in the source
of `B.q`, and for every time `s` with `|s| < ε`, the stable coordinate of `φ s p` lies in
`y₀ + H₀` if and only if `s = t₀ p`. -/
theorem exists_continuousOn_readStable_flow_mem_iff {y₀ : B.stable}
    (hy₀t : B.addL (y₀, 0) ∈ B.q.target)
    (hd : deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0 ≠ 0)
    {H₀ : Submodule ℝ B.stable}
    (hH₀ : IsCompl (ℝ ∙ deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0)
      H₀) :
    ∃ ε > (0 : ℝ), ∃ U : Set M, IsOpen U ∧ B.read (y₀, 0) ∈ U ∧ ∃ t₀ : M → ℝ,
      t₀ (B.read (y₀, 0)) = 0 ∧ ContinuousOn t₀ U ∧
      ∀ p ∈ U, |t₀ p| < ε ∧ negGradientFlow g hf (t₀ p) p ∈ B.q.source ∧ ∀ s, |s| < ε →
        (B.readStable (negGradientFlow g hf s p) - y₀ ∈ H₀ ↔ s = t₀ p) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hπ, hπe, hw, hK⟩ := B.contMDiffAt_readStable_sub_and_isCompl_span_mvfderiv hy₀t hd hH₀
  obtain ⟨ε, hε, U, hU, heU, t₀, ht₀e, ht₀U, ht₀⟩ :=
    Flow.exists_continuousOn_apply_flow_mem_of_isCompl
      (Manifold.contMDiff_neg_mgradient_one hf) (flowOf_neg_mgradient_eq_negGradientFlow g hf) hπ
      hπe hw hK
  -- Shrink `U` to the points that the flow for the time `t₀` moves into the source of `B.q`.
  have hcont : ContinuousOn (fun p ↦ negGradientFlow g hf (t₀ p) p) U :=
    (negGradientFlow g hf).cont'.comp_continuousOn (ht₀U.prodMk continuousOn_id)
  refine ⟨ε, hε, U ∩ (fun p ↦ negGradientFlow g hf (t₀ p) p) ⁻¹' B.q.source,
    hcont.isOpen_inter_preimage hU B.q.open_source, ⟨heU, ?_⟩, t₀, ht₀e,
    ht₀U.mono inter_subset_left, fun p hp ↦ ⟨(ht₀ p hp.1).1, hp.2, fun s hs ↦
      ⟨(ht₀ p hp.1).2.2 s hs, fun h ↦ h ▸ (ht₀ p hp.1).2.1⟩⟩⟩
  rw [mem_preimage, ht₀e, Flow.map_zero_apply]
  exact B.read_mem_source hy₀t

/-- **The unstable coordinate is constant along the flow at a point of the stable set.** Let the
box chart `B` read its box of radius `r₁` inside its chart, let the points of that box whose
reading lies in the stable set of `c` be those on the stable factor, and let the points of the
stable factor of that box lie in the stable set. Then at `B.read (x₀, 0)`, with `‖x₀‖ < r₁`, the
derivative of the unstable coordinate along `-∇f` vanishes. -/
theorem mfderiv_readUnstable_neg_mgradient_eq_zero {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hS : B.StableSetOnFactor r₁)
    (hS' : B.StableFactorInStableSet r₁)
    {x₀ : B.stable} (hx₀ : ‖x₀‖ < r₁) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B.unstable) B.readUnstable (B.read (x₀, 0))
      (-Manifold.mgradient 𝓘(ℝ, E) f (B.read (x₀, 0))) = 0 := by
  -- Near the point, the box reads the stable set on its stable factor, where the unstable
  -- coordinate vanishes.
  have hnear : ∀ᶠ w in 𝓝 (B.read (x₀, 0)),
      w ∈ (negGradientFlow g hf).stableSet c → B.readUnstable w = 0 := by
    filter_upwards [B.eventually_exists_read_zero_eq_of_mem_stableSet hread hS hx₀] with w hw hs
    obtain ⟨x, hx, rfl⟩ := hw hs
    exact B.readUnstable_read
      (B.addL_zero_right_mem_target hread (mem_closedBall_zero_iff.1 hx))
  have hpS := hS'.read_mem (mem_closedBall_zero_iff.2 hx₀.le)
  have hx₀t : B.addL (x₀, 0) ∈ B.q.target :=
    B.addL_zero_right_mem_target hread hx₀.le
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The orbit stays in the stable set, where the unstable coordinate vanishes near the point.
  exact mfderiv_neg_mgradient_eq_zero_of_isInvariant g hf
    ((B.contMDiffAt_readUnstable (B.read_mem_source hx₀t)).mdifferentiableAt one_ne_zero)
    (Flow.isInvariant_stableSet _ c) hpS hnear

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **Orbits near an entrance point reach the slice near it.** Let `y₀` be a stable vector with
`B.addL (y₀, 0)` in the target of `B.q`, `e = B.read (y₀, 0)`, and `d ≠ 0` the velocity at time
`0` of the stable coordinate along the orbit of `e` under the negative gradient flow `φ`, and let
`H₀` be a complement of the line `ℝ ∙ d`. Then for every `ε > 0`, every neighbourhood `U` of `e`
and every neighbourhood `V` of `y₀` in the slice `y₀ + H₀`, every point `x` near `e` has a time
`σ` with `|σ| < ε` such that `φ σ x` lies in `U` and in the source of `B.q`, and its stable
coordinate lies in `V`. -/
theorem eventually_exists_negGradientFlow_readStable_mem {y₀ : B.stable}
    (hy₀t : B.addL (y₀, 0) ∈ B.q.target)
    (hd : deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0 ≠ 0)
    {H₀ : Submodule ℝ B.stable}
    (hH₀ : IsCompl (ℝ ∙ deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0)
      H₀)
    {ε : ℝ} (hε : 0 < ε) {U : Set M} (hU : U ∈ 𝓝 (B.read (y₀, 0))) {V : Set B.stable}
    (hV : V ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀) :
    ∀ᶠ x in 𝓝 (B.read (y₀, 0)), ∃ σ : ℝ, |σ| < ε ∧ negGradientFlow g hf σ x ∈ U ∧
      negGradientFlow g hf σ x ∈ B.q.source ∧ B.readStable (negGradientFlow g hf σ x) ∈ V := by
  obtain ⟨ε₁, -, U₁, hU₁, heU₁, t₀, ht₀e, ht₀U, ht₀⟩ :=
    B.exists_continuousOn_readStable_flow_mem_iff hy₀t hd hH₀
  set e := B.read (y₀, 0)
  have hU₁e : U₁ ∈ 𝓝 e := hU₁.mem_nhds heU₁
  have ht₀c : ContinuousAt t₀ e := ht₀U.continuousAt hU₁e
  -- The flow for the time `t₀` moves the points near `e` continuously, and fixes `e`.
  have hF : Tendsto (fun x ↦ negGradientFlow g hf (t₀ x) x) (𝓝 e) (𝓝 e) := by
    have h := ((negGradientFlow g hf).cont'.continuousAt (x := (t₀ e, e))).tendsto.comp
      (ht₀c.tendsto.prodMk_nhds tendsto_id)
    rwa [Function.uncurry_apply_pair, ht₀e, Flow.map_zero_apply] at h
  -- The stable coordinate of the moved point tends to `y₀` within the slice.
  have hR : Tendsto (fun x ↦ B.readStable (negGradientFlow g hf (t₀ x) x)) (𝓝 e)
      (𝓝[{y | y - y₀ ∈ H₀}] y₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_fst.tendsto _).comp (B.tendsto_readStable_readUnstable_read hy₀t)).comp
        hF
    · filter_upwards [hU₁e] with x hx
      exact ((ht₀ x hx).2.2 _ (ht₀ x hx).1).2 rfl
  -- The time `t₀` is small near `e`.
  have hσ : ∀ᶠ x in 𝓝 e, |t₀ x| < ε := by
    have h : Tendsto (fun x ↦ |t₀ x|) (𝓝 e) (𝓝 0) := by
      simpa [ht₀e] using ht₀c.tendsto.abs
    exact h.eventually_lt_const hε
  filter_upwards [hU₁e, hσ, hF hU, hR hV] with x hx hxσ hxU hxV
  exact ⟨t₀ x, hxσ, hxU, (ht₀ x hx).2.1, hxV⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **Two points of one orbit on the slice `y₀ + H₀` near `B.read (y₀, 0)` are equal.** Under
the hypotheses of `NegGradientBoxChart.exists_continuousOn_readStable_flow_mem_iff`, the point
`B.read (y₀, 0)` has a neighbourhood `W` such that, if `p` and `φ s p` both lie in `W` and both
have their stable coordinate in the slice `y₀ + H₀`, then `s = 0`, for the negative gradient
flow `φ`. The time `s` is not assumed small: this is
`SymplecticGeometry.exists_mem_nhds_forall_eq_zero_of_apply_negGradientFlow_mem_of_isCompl` for
the stable coordinate minus `y₀`. -/
theorem exists_mem_nhds_forall_eq_zero_of_readStable_mem {y₀ : B.stable}
    (hy₀t : B.addL (y₀, 0) ∈ B.q.target)
    (hd : deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0 ≠ 0)
    {H₀ : Submodule ℝ B.stable}
    (hH₀ : IsCompl (ℝ ∙ deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0)
      H₀) :
    ∃ W ∈ 𝓝 (B.read (y₀, 0)), ∀ p ∈ W, ∀ s, negGradientFlow g hf s p ∈ W →
      B.readStable p - y₀ ∈ H₀ → B.readStable (negGradientFlow g hf s p) - y₀ ∈ H₀ → s = 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hπ, hπe, hw, hK⟩ := B.contMDiffAt_readStable_sub_and_isCompl_span_mvfderiv hy₀t hd hH₀
  exact exists_mem_nhds_forall_eq_zero_of_apply_negGradientFlow_mem_of_isCompl g hf hπ hπe hw hK

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **Two points of one orbit on the slice `ι (v - z₀) ∈ H` near `B.read (0, z₀)` are equal.**
Under the hypotheses of `NegGradientBoxChart.contMDiffAt_readUnstable_and_isCompl_span_mvfderiv`,
with `ι` the identification `unstableEquivKer`, the point `B.read (0, z₀)` has a neighbourhood
`W` such that, if `p` and `φ s p` both lie in `W` and both have their unstable coordinate `v` in
the slice `ι (v - z₀) ∈ H`, then `s = 0`, for the negative gradient flow `φ`. The time `s` is not
assumed small. -/
theorem exists_mem_nhds_forall_eq_zero_of_unstableEquivKer_mem {ρ : ℝ}
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c → B.P w = 0)
    {z₀ : B.unstable} (hz : B.addL (0, z₀) ∈ B.q.target)
    (hzρ : ‖(B.unstableEquivKer z₀ : E)‖ < ρ) (hz₀ : z₀ ≠ 0)
    (hzU : B.read (0, z₀) ∈ Flow.unstableSet (negGradientFlow g hf) c)
    {H : Submodule ℝ (LinearMap.ker (B.P : E →ₗ[ℝ] E))}
    (hH : IsCompl (ℝ ∙ deriv (fun t ↦ B.unstableEquivKer
      (B.readUnstable (negGradientFlow g hf t (B.read (0, z₀))) - z₀)) 0) H) :
    ∃ W ∈ 𝓝 (B.read (0, z₀)), ∀ p ∈ W, ∀ s, negGradientFlow g hf s p ∈ W →
      B.unstableEquivKer (B.readUnstable p - z₀) ∈ H →
      B.unstableEquivKer (B.readUnstable (negGradientFlow g hf s p) - z₀) ∈ H → s = 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hπ, hπ0, hw, hK⟩ :=
    B.contMDiffAt_readUnstable_and_isCompl_span_mvfderiv hU hz hzρ hz₀ hzU hH
  exact exists_mem_nhds_forall_eq_zero_of_apply_negGradientFlow_mem_of_isCompl g hf hπ hπ0 hw hK

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **The slice of stable vectors through an entrance point is the zero level of a section.**
Let `y₀` be a stable vector with `B.addL (y₀, 0)` in the target of `B.q`, `e = B.read (y₀, 0)`,
and `d ≠ 0` the velocity at time `0` of the stable coordinate along the orbit of `e` under the
negative gradient flow `φ`, and let `H₀` be a complement of the line `ℝ ∙ d`. Then there is a
continuous linear form `ℓ` on the stable space such that `h = ℓ (B.readStable · - y₀)` vanishes
exactly on the slice `B.readStable · - y₀ ∈ H₀`, vanishes at `e`, is `C¹` at `e`, and has
derivative `1` at time `0` along the orbit of `e`. -/
theorem exists_continuousLinearMap_readStable_sub_section {y₀ : B.stable}
    (hy₀t : B.addL (y₀, 0) ∈ B.q.target)
    (hd : deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0 ≠ 0)
    {H₀ : Submodule ℝ B.stable}
    (hH₀ : IsCompl (ℝ ∙ deriv (fun t ↦ B.readStable (negGradientFlow g hf t (B.read (y₀, 0)))) 0)
      H₀) :
    ∃ ℓ : B.stable →L[ℝ] ℝ, (∀ y, ℓ (B.readStable y - y₀) = 0 ↔ B.readStable y - y₀ ∈ H₀) ∧
      ℓ (B.readStable (B.read (y₀, 0)) - y₀) = 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ (B.readStable y - y₀)) (B.read (y₀, 0)) ∧
      deriv (fun s ↦ ℓ (B.readStable (negGradientFlow g hf s (B.read (y₀, 0))) - y₀)) 0 = 1 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hπ, hπe, hw, hK⟩ := B.contMDiffAt_readStable_sub_and_isCompl_span_mvfderiv hy₀t hd hH₀
  obtain ⟨ℓ, hℓH, hℓ, hℓv⟩ :=
    exists_continuousLinearMap_contMDiffAt_deriv_comp_negGradientFlow_eq_one g hf hπ hw hK
  exact ⟨ℓ, hℓH, (hℓH _).2 hπe, hℓ, hℓv⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **The slice of unstable vectors through an exit point is the zero level of a section.** Let
every point `w` of the closed ball of radius `ρ` with `B.q.symm w` in the unstable set of `c` have
`B.P w = 0`, and let `z₀ ≠ 0` be an unstable vector with `B.addL (0, z₀)` in the target of `B.q`,
whose image under `ι = B.unstableEquivKer` has norm less than `ρ`, such that `x₀ = B.read (0, z₀)`
lies in the unstable set of `c`. Let `H` be a complement of the line spanned by the velocity at
time `0` of `ι (B.readUnstable · - z₀)` along the orbit of `x₀` under the negative gradient flow
`φ`. Then there is a continuous linear form `ℓ` on the kernel of `B.P` such that
`h = ℓ (ι (B.readUnstable · - z₀))` vanishes exactly on the slice `ι (B.readUnstable · - z₀) ∈ H`,
vanishes at `x₀`, is `C¹` at `x₀`, and has derivative `1` at time `0` along the orbit of `x₀`. -/
theorem exists_continuousLinearMap_readUnstable_sub_section {ρ : ℝ}
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c → B.P w = 0)
    {z₀ : B.unstable} (hz : B.addL (0, z₀) ∈ B.q.target)
    (hzρ : ‖(B.unstableEquivKer z₀ : E)‖ < ρ) (hz₀ : z₀ ≠ 0)
    (hzU : B.read (0, z₀) ∈ Flow.unstableSet (negGradientFlow g hf) c)
    {H : Submodule ℝ (LinearMap.ker (B.P : E →ₗ[ℝ] E))}
    (hH : IsCompl (ℝ ∙ deriv (fun t ↦ B.unstableEquivKer
      (B.readUnstable (negGradientFlow g hf t (B.read (0, z₀))) - z₀)) 0) H) :
    ∃ ℓ : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] ℝ,
      (∀ y, ℓ (B.unstableEquivKer (B.readUnstable y - z₀)) = 0 ↔
        B.unstableEquivKer (B.readUnstable y - z₀) ∈ H) ∧
      ℓ (B.unstableEquivKer (B.readUnstable (B.read (0, z₀)) - z₀)) = 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ (B.unstableEquivKer (B.readUnstable y - z₀)))
        (B.read (0, z₀)) ∧
      deriv (fun s ↦ ℓ (B.unstableEquivKer
        (B.readUnstable (negGradientFlow g hf s (B.read (0, z₀))) - z₀))) 0 = 1 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hπ, hπ0, hw, hK⟩ :=
    B.contMDiffAt_readUnstable_and_isCompl_span_mvfderiv hU hz hzρ hz₀ hzU hH
  obtain ⟨ℓ, hℓH, hℓ, hℓv⟩ :=
    exists_continuousLinearMap_contMDiffAt_deriv_comp_negGradientFlow_eq_one g hf hπ hw hK
  exact ⟨ℓ, hℓH, (hℓH _).2 hπ0, hℓ, hℓv⟩

end NegGradientBoxChart

end SymplecticGeometry

end
