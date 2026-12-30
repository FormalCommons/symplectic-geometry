/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.BoxEntrance
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Unstable
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The two readings of the unstable orientation in a box chart agree

Let `B` be a box chart at a nondegenerate critical point `r` of a `C²` function `f`, and `or` an
orientation of `unstableTangent g hf r`. A box chart carries `or` to an orientation of its
unstable factor `B.unstable` in two ways.

* When `B.q` reads the stable set `W^s(r)` as `range B.P` on a closed ball, its restriction to
  the open ball is a slice chart of `W^s(r)` (`TauCeti.isSliceChart_restr_ball_range`). The
  unstable tangent space is a complement of the tangent space of `W^s(r)`
  (`SymplecticGeometry.unstableTangentEquivQuotientStable`), the restricted chart reads that
  quotient as `E ⧸ range B.P` (`TauCeti.IsSliceChart.mfderivQuotientEquiv`), and
  `SymplecticGeometry.NegGradientBoxChart.quotientRangeEquivUnstable` identifies the latter with
  `B.unstable`. This is the reading at the entrance of the box,
  `SymplecticGeometry.NegGradientBoxChart.unstableTangentEquivUnstable`
  (`Orientation/BoxEntrance.lean`).
* When `B.q` reads the unstable set `W^u(r)` as `ker B.P` on a closed ball, the differential of
  `B.q` at `r` maps `unstableTangent g hf r` onto `ker B.P`
  (`SymplecticGeometry.unstableTangentChartKerEquiv`), and
  `SymplecticGeometry.NegGradientBoxChart.unstableEquivKer` identifies `B.unstable` with
  `ker B.P`. This is the reading in the crossing of the box (`Orientation/BoxCrossing.lean`).

Both composites send a vector `v` to the `B.unstable` component of `B.addLEquiv.symm (dq_r v)`,
so they are the same linear equivalence, and they carry `or` to the same orientation.

## Main results

* `NegGradientBoxChart.unstableTangentEquivUnstable_eq_unstableTangentChartKerEquiv_trans`:
  the two linear equivalences from `unstableTangent g hf r` onto `B.unstable` are equal.
* `NegGradientBoxChart.map_unstableTangentEquivUnstable_eq_map_unstableEquivKer`:
  the two orientations of `B.unstable` that they give are equal.
-/

public section

open Bundle Metric Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

namespace NegGradientBoxChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {r : M} (B : NegGradientBoxChart g hf r)

/-- **The entrance and crossing readings of the unstable tangent space in a box chart agree.**
Let `B` be a box chart at a nondegenerate critical point `r`, `ρ > 0` a radius on whose closed
ball `B.q` reads the stable set of `r` as `range B.P`, and `ρ' > 0` a radius whose closed ball
lies in the target of `B.q` and on which `B.q` reads the unstable set of `r` as `ker B.P`. Then
the entrance reading `B.unstableTangentEquivUnstable` of `unstableTangent g hf r`, through the
normal space of the stable set read in `B.q` restricted to the open ball of radius `ρ`, equals the
linear equivalence through the differential of `B.q` onto `ker B.P`
(`unstableTangentChartKerEquiv`) and `B.unstableEquivKer.symm`. -/
theorem unstableTangentEquivUnstable_eq_unstableTangentChartKerEquiv_trans
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    {ρ : ℝ} (hρ : 0 < ρ) (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) r ↔ w ∈ range B.P))
    {ρ' : ℝ} (hρ' : 0 < ρ') (hρq : closedBall (0 : E) ρ' ⊆ B.q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ',
      (B.q.symm w ∈ (negGradientFlow g hf).unstableSet r ↔ B.P w = 0)) :
    B.unstableTangentEquivUnstable hr hρ hS =
      (unstableTangentChartKerEquiv g hf one_le_two B.mem_maximalAtlas hρq hU hρ' B.mem_source
        B.apply_self).trans B.unstableEquivKer.symm.toLinearEquiv := by
  refine LinearEquiv.ext fun v ↦ ?_
  rw [unstableTangentEquivUnstable_apply, LinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, ← addLEquiv_symm_apply_snd_of_mem_ker,
    coe_unstableTangentChartKerEquiv_apply]

/-- **The entrance and crossing readings of the unstable orientation in a box chart agree.**
Under the hypotheses of
`NegGradientBoxChart.unstableTangentEquivUnstable_eq_unstableTangentChartKerEquiv_trans`, an
orientation `or` of `unstableTangent g hf r` gives the same orientation of `B.unstable` when
carried through the entrance reading `B.unstableTangentEquivUnstable`, as in
`NegGradientBoxChart.exists_continuousLinearEquiv_eq_and_orientation_map_eq`, and when carried
through the differential of `B.q` onto `ker B.P` and `B.unstableEquivKer.symm`, as in
`NegGradientBoxChart.exists_tendsto_zero_eventually_map_range_graph_eq_and_orientationMap_eq`. -/
theorem map_unstableTangentEquivUnstable_eq_map_unstableEquivKer
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    {ρ : ℝ} (hρ : 0 < ρ) (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) r ↔ w ∈ range B.P))
    {ρ' : ℝ} (hρ' : 0 < ρ') (hρq : closedBall (0 : E) ρ' ⊆ B.q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ',
      (B.q.symm w ∈ (negGradientFlow g hf).unstableSet r ↔ B.P w = 0)) :
    or.map _ (B.unstableTangentEquivUnstable hr hρ hS) =
      (or.map _ (unstableTangentChartKerEquiv g hf one_le_two B.mem_maximalAtlas hρq hU hρ'
        B.mem_source B.apply_self)).map _ B.unstableEquivKer.symm.toLinearEquiv := by
  rw [B.unstableTangentEquivUnstable_eq_unstableTangentChartKerEquiv_trans hr hρ hS hρ' hρq hU,
    Orientation.map_trans]

end NegGradientBoxChart

end SymplecticGeometry

end
