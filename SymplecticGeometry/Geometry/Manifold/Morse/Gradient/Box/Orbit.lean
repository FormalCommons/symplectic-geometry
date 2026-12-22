/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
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

## References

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
for every `ε > 0` there is an unstable vector `z` with `‖z‖ < ε`, whose image `v` in the kernel
of `P` has `‖v‖ < ρ`, such that the forward orbit of `B.q.symm v` tends to `c'`. -/
theorem exists_unstableEquivKer_tendsto_negGradientFlow {ρ : ℝ} (hρ : 0 < ρ)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c → B.P w = 0)
    {x : M} (hx : x ∈ Flow.unstableSet (negGradientFlow g hf) c) {c' : M}
    (hx' : Tendsto (fun t ↦ negGradientFlow g hf t x) atTop (𝓝 c')) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : B.unstable, ‖z‖ < ε ∧ ‖(B.unstableEquivKer z : E)‖ < ρ ∧
      Tendsto (fun t ↦ negGradientFlow g hf t (B.q.symm (B.unstableEquivKer z))) atTop
        (𝓝 c') := by
  obtain ⟨z, t, hz, hzρ, hzx⟩ := B.exists_unstableEquivKer_eq_negGradientFlow hρ hU hx hε
  refine ⟨z, hz, hzρ, ?_⟩
  rw [hzx, ← Flow.mem_stableSet, Flow.apply_mem_stableSet_iff]
  exact Flow.mem_stableSet.2 hx'

/-- **The entrance vector of an orbit.** Let `c` be a critical point of `f`, `ρ > 0` a radius
such that every point `w` of the closed ball of radius `ρ` with `B.q.symm w` in the stable set of
`c` lies in the range of `P`, and let the forward orbit of `x ≠ c` tend to `c`. Then for every
`r > 0`, from some time `T` on, the chart value `B.q (φ T x)` lies in the range of `P`, and
read as a stable vector it is nonzero, of norm less than `r`. -/
theorem eventually_stableEquivRange_symm_mem_ball_diff
    (hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c → w ∈ range B.P)
    {x : M} (hx : Tendsto (fun t ↦ negGradientFlow g hf t x) atTop (𝓝 c)) (hxc : x ≠ c)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ T in atTop, ∃ hP : B.q (negGradientFlow g hf T x) ∈ range B.P,
      B.stableEquivRange.symm ⟨B.q (negGradientFlow g hf T x), hP⟩ ∈ ball 0 r \ {0} := by
  set φ := negGradientFlow g hf
  filter_upwards [B.eventually_negGradientFlow_mem_box_of_tendsto hρ hS hx hr]
    with T hT
  obtain ⟨hTs, -, hTP, hTr, -⟩ := hT
  -- On the range of `P`, the stable vector read from the chart value is the stable coordinate.
  have hread : B.stableEquivRange.symm ⟨B.q (φ T x), hTP⟩ = B.readStable (φ T x) := by
    rw [readStable_def]
    congr 2
    exact (ContinuousLinearMap.IsIdempotentElem.apply_coe_range B.isIdempotentElem_P
      ⟨_, hTP⟩).symm
  refine ⟨hTP, ?_, ?_⟩
  · rw [hread, mem_ball_zero_iff]
    exact hTr
  · -- A zero stable coordinate would put `φ T x` at `c`, and then `x` would be the rest point.
    rw [hread, mem_singleton_iff]
    intro h0
    have hq : B.q (φ T x) = B.q c := by
      rw [← B.addL_readStable_zero hTP, h0, B.apply_self, Prod.mk_zero_zero, map_zero]
    have hTc : φ T x = c := B.q.injOn hTs B.mem_source hq
    have hcrit : c ∈ criticalPoints 𝓘(ℝ, E) f := mem_criticalPoints_iff_mfderiv_eq_zero.2 hc
    refine hxc ?_
    rw [← negGradientFlow_eq_self g hf hcrit (-T), ← hTc, ← Flow.map_add, neg_add_cancel,
      Flow.map_zero_apply]

end NegGradientBoxChart

end SymplecticGeometry

end
