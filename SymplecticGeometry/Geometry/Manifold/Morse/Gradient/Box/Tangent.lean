/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Geometry.Manifold.TangentCone.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The tangent spaces of the stable and unstable sets in a box chart

The box chart of `SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`
(`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic`), at a nondegenerate critical
point `c` of `f` with projection `P`, is a chart `q` of the maximal `C^n` atlas, `n ≥ 1`, with a
radius `ρ` such that the closed ball of radius `ρ` lies in the target of `q` and, for `w` in that
ball, `q.symm w` lies in the unstable set of `c` exactly when `P w = 0`, and in its stable set
exactly when `w` lies in the range of `P`. This file shows that for any such chart, at each
`q.symm z` with `‖z‖ < ρ`, the tangent space (the span of the tangent cone) of the unstable set is
the preimage of `ker P` under the differential of `q` when `P z = 0`, and that of the stable set
is the preimage of `range P` when `z` lies in the range of `P`. So in that chart both sets have
the two factors of `E = range P ⊕ ker P` as tangent spaces at each of their points in the ball.
The chart's properties are taken as hypotheses, so that any chart with them can be used.

The first two results apply `TauCeti.span_mtangentConeAt_eq_comap_of_eventually_iff`
(`SymplecticGeometry.Geometry.Manifold.TangentCone.Basic`), which rests on Tau Ceti's
`TauCeti.IsSliceChart.span_mtangentConeAt_eq_comap`. The existence of a chart for the unstable set
is the case `n = 1` of `SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`, for
the projection that
`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_projection_exponential_bounds_neg_mgradient`
gives.

## Main results

* `SymplecticGeometry.span_mtangentConeAt_unstableSet_negGradientFlow_eq_comap_ker`: the tangent
  space of the unstable set at `q.symm z`, for `P z = 0`, is the preimage of `ker P`.
* `SymplecticGeometry.span_mtangentConeAt_stableSet_negGradientFlow_eq_comap_range`: the tangent
  space of the stable set at `q.symm z`, for `z` in the range of `P`, is the preimage of
  `range P`.
* `SymplecticGeometry.map_span_mtangentConeAt_unstableSet_negGradientFlow_eq_ker`,
  `SymplecticGeometry.map_span_mtangentConeAt_stableSet_negGradientFlow_eq_range`: the same, read
  in the chart: the differential of `q` carries these tangent spaces onto `ker P` and onto the
  range of `P`.
* `SymplecticGeometry.exists_mem_maximalAtlas_closedBall_unstableSet_negGradientFlow_iff`: a
  chart of the maximal `C¹` atlas with these properties for the unstable set exists at every
  nondegenerate critical point.
* `SymplecticGeometry.apply_chart_eq_zero_of_mem_unstableSet`: in such a chart, `P` vanishes at
  the reading of each point of the unstable set in the closed ball.

## References

* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004], Chapter 4
  (the stable manifold theorem for the gradient flow of a Morse function).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (charts near the critical points).
-/

public section

open Bundle Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The tangent spaces of the unstable set in a box chart.** Let `c` be a point of `M`, `P` a
linear map of `E`, `q` a chart of the maximal `C^n` atlas, `n ≥ 1`, and `ρ` a radius such that
the closed ball of radius `ρ` lies in the target of `q` and, for `w` in that ball, `q.symm w`
lies in the unstable set of `c` if and only if `P w = 0`. Then for `‖z‖ < ρ` with `P z = 0`, the
span of the tangent cone of the unstable set at `q.symm z` is the preimage of `ker P` under the
differential of `q` at `q.symm z`. -/
theorem span_mtangentConeAt_unstableSet_negGradientFlow_eq_comap_ker
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M} {P : E →L[ℝ] E}
    {n : ℕ} (hn : 1 ≤ n) {q : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {ρ : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c ↔ P w = 0))
    {z : E} (hz : ‖z‖ < ρ) (hPz : P z = 0) :
    Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (Flow.unstableSet (negGradientFlow g hf) c) (q.symm z)) =
      (LinearMap.ker (P : E →ₗ[ℝ] E)).comap
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (q.symm z)).toLinearMap := by
  exact span_mtangentConeAt_eq_comap_of_eventually_iff
    (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hn) hq (Submodule.isClosed_of_finiteDimensional _)
    (hρq (mem_closedBall_zero_iff.2 hz.le))
    (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)) fun w hw ↦
      (hU w (ball_subset_closedBall hw)).trans LinearMap.mem_ker.symm)
    (LinearMap.mem_ker.2 hPz)

/-- **The tangent spaces of the stable set in a box chart.** Let `c` be a point of `M`, `P` a
linear map of `E`, `q` a chart of the maximal `C^n` atlas, `n ≥ 1`, and `ρ` a radius such that
the closed ball of radius `ρ` lies in the target of `q` and, for `w` in that ball, `q.symm w`
lies in the stable set of `c` if and only if `w` lies in the range of `P`. Then for `‖z‖ < ρ` in
the range of `P`, the span of the tangent cone of the stable set at `q.symm z` is the preimage of
the range of `P` under the differential of `q` at `q.symm z`. -/
theorem span_mtangentConeAt_stableSet_negGradientFlow_eq_comap_range
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M} {P : E →L[ℝ] E}
    {n : ℕ} (hn : 1 ≤ n) {q : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {ρ : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ q.target)
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c ↔ w ∈ range P))
    {z : E} (hz : ‖z‖ < ρ) (hPz : z ∈ range P) :
    Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) c) (q.symm z)) =
      (LinearMap.range (P : E →ₗ[ℝ] E)).comap
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (q.symm z)).toLinearMap := by
  exact span_mtangentConeAt_eq_comap_of_eventually_iff
    (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hn) hq (Submodule.isClosed_of_finiteDimensional _)
    (hρq (mem_closedBall_zero_iff.2 hz.le))
    (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)) fun w hw ↦
      (hS w (ball_subset_closedBall hw)).trans LinearMap.mem_range.symm)
    (LinearMap.mem_range.2 hPz)

/-- **The tangent spaces of the unstable set in a box chart, read in the chart.** Under the
hypotheses of `span_mtangentConeAt_unstableSet_negGradientFlow_eq_comap_ker`, for `‖z‖ < ρ` with
`P z = 0`, the differential of `q` at `q.symm z` carries the span of the tangent cone of the
unstable set at `q.symm z` onto `ker P`. -/
theorem map_span_mtangentConeAt_unstableSet_negGradientFlow_eq_ker
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M} {P : E →L[ℝ] E}
    {n : ℕ} (hn : 1 ≤ n) {q : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {ρ : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c ↔ P w = 0))
    {z : E} (hz : ‖z‖ < ρ) (hPz : P z = 0) :
    (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (Flow.unstableSet (negGradientFlow g hf) c) (q.symm z))).map
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (q.symm z)).toLinearMap : E →ₗ[ℝ] E) =
      LinearMap.ker (P : E →ₗ[ℝ] E) := by
  rw [span_mtangentConeAt_unstableSet_negGradientFlow_eq_comap_ker g hf hn hq hρq hU hz hPz]
  exact Submodule.map_comap_eq_of_surjective (isInvertible_mfderiv_chart
    (IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn) hq)
    (q.map_target (hρq (mem_closedBall_zero_iff.2 hz.le)))).surjective _

/-- **The tangent spaces of the stable set in a box chart, read in the chart.** Under the
hypotheses of `span_mtangentConeAt_stableSet_negGradientFlow_eq_comap_range`, for `‖z‖ < ρ` in
the range of `P`, the differential of `q` at `q.symm z` carries the span of the tangent cone of
the stable set at `q.symm z` onto the range of `P`. -/
theorem map_span_mtangentConeAt_stableSet_negGradientFlow_eq_range
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M} {P : E →L[ℝ] E}
    {n : ℕ} (hn : 1 ≤ n) {q : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {ρ : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ q.target)
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c ↔ w ∈ range P))
    {z : E} (hz : ‖z‖ < ρ) (hPz : z ∈ range P) :
    (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) c) (q.symm z))).map
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (q.symm z)).toLinearMap : E →ₗ[ℝ] E) =
      LinearMap.range (P : E →ₗ[ℝ] E) := by
  rw [span_mtangentConeAt_stableSet_negGradientFlow_eq_comap_range g hf hn hq hρq hS hz hPz]
  exact Submodule.map_comap_eq_of_surjective (isInvertible_mfderiv_chart
    (IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn) hq)
    (q.map_target (hρq (mem_closedBall_zero_iff.2 hz.le)))).surjective _

variable {g} in
/-- **Box charts for the unstable set exist.** At a nondegenerate critical point `p` of `f` there
are a chart `q` of the maximal `C¹` atlas with `p` in its source and `q p = 0`, a linear map `P`
and a radius `ρ > 0` such that the closed ball of radius `ρ` lies in the target of `q` and, for
`w` in it, `q.symm w` lies in the unstable set of `p` exactly when `P w = 0`. -/
theorem exists_mem_maximalAtlas_closedBall_unstableSet_negGradientFlow_iff
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) :
    ∃ (q : OpenPartialHomeomorph M E) (P : E →L[ℝ] E) (ρ : ℝ),
      q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ p ∈ q.source ∧ q p = 0 ∧ 0 < ρ ∧
      closedBall (0 : E) ρ ⊆ q.target ∧
      ∀ w ∈ closedBall (0 : E) ρ,
        (q.symm w ∈ (negGradientFlow g hf).unstableSet p ↔ P w = 0) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let A : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
  have hA : (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p :=
    LinearMap.coe_toContinuousLinearMap _
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    hp.exists_projection_exponential_bounds_neg_mgradient g hA
  obtain ⟨q, hq, hpq, hqp, -, ρ, hρ, r, hρr, hrq, hq'⟩ :=
    exists_mem_maximalAtlas_negGradientFlow_mem_iff g hf le_rfl hf hp hA hP hAP hα hs hu
  exact ⟨q, P, ρ, hq, hpq, hqp, hρ, (closedBall_subset_closedBall hρr).trans hrq,
    fun w hw ↦ (hq' w hw).2.2.2⟩

variable {g} in
/-- In a box chart, `P` vanishes at the reading of every point of the unstable set that the chart
sends into the closed ball of radius `ρ`. -/
theorem apply_chart_eq_zero_of_mem_unstableSet {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {p : M}
    {P : E →L[ℝ] E} {q : OpenPartialHomeomorph M E} {ρ : ℝ}
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (q.symm w ∈ (negGradientFlow g hf).unstableSet p ↔ P w = 0))
    {y : M} (hy : y ∈ (negGradientFlow g hf).unstableSet p) (hyq : y ∈ q.source)
    (hyρ : ‖q y‖ ≤ ρ) : P (q y) = 0 :=
  (hU (q y) (by simpa using hyρ)).1 (by rwa [q.left_inv hyq])

end SymplecticGeometry

end
