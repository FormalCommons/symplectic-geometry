/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import SymplecticGeometry.Topology.OpenPartialHomeomorph.Compact
import TauCeti.Topology.ConnectedComponents

/-!
# Balls in the target of an open partial homeomorphism

For an open partial homeomorphism `e : X → Y` into a pseudometric space and a point `x` of its
source, every small enough ball about `e x` lies in the target of `e`, and the inverse of `e`
carries it into any given neighbourhood of `x`
(`OpenPartialHomeomorph.exists_ball_subset_target_mapsTo_symm`). The proof combines Mathlib's
`OpenPartialHomeomorph.symm_map_nhds_eq` with `Metric.mem_nhds_iff`.

For an open partial homeomorphism `e : M → E` from a Hausdorff space into a proper real normed
space whose target contains the closed ball of nonzero radius `ρ` about `c`, the closure and the
frontier of `e.symm '' ball c ρ` are the images of the closed ball and of the sphere. These are
the cases `s = ball c ρ` of `OpenPartialHomeomorph.closure_symm_image_of_isCompact` and
`OpenPartialHomeomorph.frontier_symm_image_of_isCompact`. If moreover `E` has dimension at least
two and `M` is preconnected, the complement of the image is preconnected.

## Main results

* `OpenPartialHomeomorph.exists_ball_subset_target_mapsTo_symm`: a small ball about `e x` in the
  target of `e` that `e.symm` carries into a given neighbourhood of `x`.
* `OpenPartialHomeomorph.closure_symm_image_ball`: the closure of `e.symm '' ball c ρ` is the
  image of the closed ball.
* `OpenPartialHomeomorph.frontier_symm_image_ball`: the frontier of `e.symm '' ball c ρ` is the
  image of the sphere.
* `OpenPartialHomeomorph.isPreconnected_compl_symm_image_ball`: if `dim E ≥ 2` and `M` is
  preconnected, the complement of `e.symm '' ball c ρ` is preconnected, since its frontier is
  the image of a sphere (`TauCeti.isPreconnected_compl_of_isPreconnected_frontier`).
-/

public section

open Metric Set Filter TauCeti
open scoped Topology

namespace OpenPartialHomeomorph

section PseudoMetricSpace

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] (e : OpenPartialHomeomorph X Y)

/-- For `x` in the source of an open partial homeomorphism `e` into a pseudometric space and a
neighbourhood `T` of `x`, some ball of positive radius about `e x` lies in the target of `e` and
is carried into `T` by the inverse of `e`. -/
theorem exists_ball_subset_target_mapsTo_symm {x : X} (hx : x ∈ e.source) {T : Set X}
    (hT : T ∈ 𝓝 x) :
    ∃ ε > 0, ball (e x) ε ⊆ e.target ∧ MapsTo e.symm (ball (e x) ε) T := by
  have h : e.target ∩ e.symm ⁻¹' T ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx))
      (by rwa [← mem_map, e.symm_map_nhds_eq hx])
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h
  exact ⟨ε, hε, fun _ hy ↦ (hball hy).1, fun _ hy ↦ (hball hy).2⟩

end PseudoMetricSpace

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {c : E} {ρ : ℝ}
  {M : Type*} [TopologicalSpace M] [T2Space M] (e : OpenPartialHomeomorph M E)

/-- The closure of the image under `e.symm` of a ball of nonzero radius whose closure lies in the
target of `e` is the image of the closed ball. -/
theorem closure_symm_image_ball (hρ : ρ ≠ 0) (hc : closedBall c ρ ⊆ e.target) :
    closure (e.symm '' ball c ρ) = e.symm '' closedBall c ρ := by
  rw [← closure_ball c hρ] at hc ⊢
  exact e.closure_symm_image_of_isCompact isCompact_closure_ball hc

/-- The frontier of the image under `e.symm` of a ball of nonzero radius whose closure lies in the
target of `e` is the image of its bounding sphere. -/
theorem frontier_symm_image_ball (hρ : ρ ≠ 0) (hc : closedBall c ρ ⊆ e.target) :
    frontier (e.symm '' ball c ρ) = e.symm '' sphere c ρ := by
  rw [← closure_ball c hρ] at hc
  rw [e.frontier_symm_image_of_isCompact isOpen_ball isCompact_closure_ball hc,
    frontier_ball c hρ]

/-- In a preconnected space, the complement of the image under `e.symm` of a ball of nonzero
radius whose closure lies in the target of `e` is preconnected when `dim E ≥ 2`: the image is
open and its frontier is the image of a sphere, which is connected. -/
theorem isPreconnected_compl_symm_image_ball [PreconnectedSpace M] (hE : 1 < Module.rank ℝ E)
    (hρ : ρ ≠ 0) (hc : closedBall c ρ ⊆ e.target) : IsPreconnected (e.symm '' ball c ρ)ᶜ := by
  refine isPreconnected_compl_of_isPreconnected_frontier
    (e.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hc)) ?_
  rw [e.frontier_symm_image_ball hρ hc]
  exact (isPreconnected_sphere hE c ρ).image _
    (e.continuousOn_symm.mono (sphere_subset_closedBall.trans hc))

end NormedSpace

end OpenPartialHomeomorph
