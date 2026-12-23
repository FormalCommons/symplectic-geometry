/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field
import TauCeti.Geometry.Manifold.MFDeriv.Curve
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
* Where the chart reads the stable set of `c` in the range of `P`, an orbit in that set is read
  with velocity in the range of `P`; and any chart reads an orbit through a point that is not
  critical with nonzero velocity, since `-∇f` does not vanish there and the derivative of the
  chart is injective.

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
* `SymplecticGeometry.NegGradientBoxChart.P_deriv_comp_negGradientFlow`: an orbit in the stable
  set is read with velocity in the range of `P`.
* `SymplecticGeometry.deriv_comp_negGradientFlow_ne_zero`: a chart reads an orbit through a
  point that is not critical with nonzero velocity.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (the gluing of broken trajectories through boxes at the
  critical points).
-/

public section

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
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
    refine hxc ?_
    rw [← Flow.fixed_of_mem_stableSet (Flow.mem_stableSet.2 hx) (-T), hTread, ← Flow.map_add,
      neg_add_cancel, Flow.map_zero_apply]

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
  -- Near time `0` the orbit stays in the stable set and in the ball, so in the range of `P`.
  have hrange : ∀ᶠ t in 𝓝 0, B.P (B.q (φ t x)) = B.q (φ t x) := by
    filter_upwards [hsrc, hball] with t hs hb
    have hw := hS _ (mem_closedBall_zero_iff.2 hb.le) (by
      rw [B.q.left_inv hs, Flow.apply_mem_stableSet_iff]
      exact hxS)
    exact ContinuousLinearMap.IsIdempotentElem.apply_coe_range B.isIdempotentElem_P
      ⟨_, LinearMap.mem_range.2 hw⟩
  exact ((B.P.hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
    (hrange.mono fun t ht ↦ ht.symm)).unique hγ

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **The chart reads an orbit away from the critical points with nonzero velocity.** Let `q` be
a chart of the maximal `C¹` atlas of `M` and `x` a point of its source that is not a critical
point of `f`. Then the velocity at time `0` of the orbit `t ↦ q (φ t x)` read in `q` is not
`0`. -/
theorem _root_.SymplecticGeometry.deriv_comp_negGradientFlow_ne_zero
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M}
    (hx : x ∈ q.source) (hxc : x ∉ criticalPoints 𝓘(ℝ, E) f) :
    deriv (fun t ↦ q (negGradientFlow g hf t x)) 0 ≠ 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The velocity is the derivative of `q` at `x` applied to `-∇f x`.
  have hγ := isMIntegralCurve_negGradientFlow g hf x 0
  beta_reduce at hγ
  rw [Flow.map_zero_apply] at hγ
  have h := Manifold.hasDerivAt_comp_curve (g := q) (γ := fun t ↦ negGradientFlow g hf t x)
    (t := 0) (by rw [Flow.map_zero_apply]; exact mdifferentiableAt_of_mem_maximalAtlas hq hx) hγ
  rw [Flow.map_zero_apply] at h
  rw [show (fun t ↦ q (negGradientFlow g hf t x)) = q ∘ fun t ↦ negGradientFlow g hf t x from rfl,
    h.deriv]
  intro h0
  have hinv := isInvertible_mfderiv_extend hq hx
  rw [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp] at hinv
  -- `-∇f x ≠ 0`, since `x` is not a critical point, and the derivative of `q` is injective.
  refine hxc (mem_criticalPoints.2 (mvfderiv_eq_zero_iff.1 (mgradient_eq_zero_iff.1
    (neg_eq_zero.1 (hinv.injective ?_)))))
  rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply, map_zero]
  exact congrArg _ h0

end NegGradientBoxChart

end SymplecticGeometry

end
