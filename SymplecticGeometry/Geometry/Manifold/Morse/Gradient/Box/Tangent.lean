/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Geometry.Manifold.TangentCone.Chart

/-!
# The tangent spaces of the stable and unstable sets in a box chart

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, `f` a `C²` function, `c` a nondegenerate critical point of `f`,
`A` the chart derivative at `c` of `-∇f` and `P` a projection giving an exponential dichotomy of
`A`. Let `q` be a chart of the maximal `C^n` atlas, `n ≥ 1`, and `ρ > 0` such that the closed ball
of radius `ρ` lies in the target of `q` and, for `z` in that ball, `q.symm z` lies in the stable
set of `c` when `z` lies in the range of `P`, and in the unstable set of `c` when `P z = 0`. The
box chart of `SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`
(`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic`) is such a chart; its properties
are taken as hypotheses here, so that any chart with them can be used.

This file shows that, at a point `q.symm z` with `‖z‖ < ρ`, the tangent space of the unstable set
of `c` (the span of its tangent cone) is the preimage of `ker P` under the differential of `q`
when `P z = 0`, and the tangent space of the stable set is the preimage of `range P` when `z`
lies in the range of `P`. In the chart, both sets thus have the two factors of
`E = range P ⊕ ker P` as tangent spaces at each of their points in the ball.

The proof compares dimensions. The set contains the image under `q.symm` of the factor near `z`,
so the preimage of the factor lies in its tangent cone
(`TauCeti.span_mtangentConeAt_eq_comap_mfderiv_of_finrank_le`,
`SymplecticGeometry.Geometry.Manifold.TangentCone.Chart`). The tangent space has dimension the
Morse index for the unstable set and the coindex for the stable set
(`SymplecticGeometry.finrank_span_mtangentConeAt_unstableSet_negGradientFlow`,
`SymplecticGeometry.finrank_span_mtangentConeAt_stableSet_negGradientFlow`), which are the
dimensions of `ker P` and of `range P`
(`finrank_ker_eq_manifoldMorseIndex_of_neg_mgradient` and
`finrank_range_eq_finrank_sub_manifoldMorseIndex_of_neg_mgradient`, in the namespace
`TauCeti.IsManifoldNondegenerateCriticalPoint`, in
`SymplecticGeometry.Geometry.Manifold.Morse.Linearization`).

## Main results

* `SymplecticGeometry.span_mtangentConeAt_unstableSet_negGradientFlow_eq_comap_ker`: the tangent
  space of the unstable set at `q.symm z`, for `P z = 0`, is the preimage of `ker P`.
* `SymplecticGeometry.span_mtangentConeAt_stableSet_negGradientFlow_eq_comap_range`: the tangent
  space of the stable set at `q.symm z`, for `z` in the range of `P`, is the preimage of
  `range P`.

## References

* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004], Chapter 4
  (the stable manifold theorem for the gradient flow of a Morse function).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (charts near the critical points).
-/

public section

open Bundle Filter Function Metric Module Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The tangent spaces of the unstable set in a box chart.** Let `c` be a nondegenerate critical
point of a `C²` function `f`, `A` the chart derivative at `c` of `-∇f` and `P` a projection
commuting with `A` such that `exp (t • A)` contracts the range of `P` exponentially forward in
time and the kernel of `P` exponentially backward in time. Let `q` be a chart of the maximal `C^n`
atlas, `n ≥ 1`, and `ρ` a radius such that the closed ball of radius `ρ` lies in the target of
`q` and `q.symm` maps the points `w` of that ball with `P w = 0` into the unstable set of `c`.
Then for `‖z‖ < ρ` with `P z = 0`, the span of the tangent cone of the unstable set at `q.symm z`
is the preimage of `ker P` under the differential of `q` at `q.symm z`. -/
theorem span_mtangentConeAt_unstableSet_negGradientFlow_eq_comap_ker
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {n : ℕ} (hn : 1 ≤ n) {q : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {ρ : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ, P w = 0 →
      q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c)
    {z : E} (hz : ‖z‖ < ρ) (hPz : P z = 0) :
    Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (Flow.unstableSet (negGradientFlow g hf) c) (q.symm z)) =
      (LinearMap.ker (P : E →ₗ[ℝ] E)).comap
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (q.symm z)).toLinearMap := by
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hzt : z ∈ q.target := hρq (mem_closedBall_zero_iff.2 hz.le)
  have hqz : q (q.symm z) = z := q.right_inv hzt
  have hfin := finrank_span_mtangentConeAt_unstableSet_negGradientFlow g hf hc
    (hU z (mem_closedBall_zero_iff.2 hz.le) hPz)
  rw [← hc.finrank_ker_eq_manifoldMorseIndex_of_neg_mgradient g hA hP hAP
    (NNReal.coe_pos.2 hα) hs hu] at hfin
  refine span_mtangentConeAt_eq_comap_mfderiv_of_finrank_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hn) hq (q.map_target hzt)
    (by rwa [hqz, LinearMap.mem_ker]) ?_ hfin.le
  rw [hqz]
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw hwP
  exact hU w (ball_subset_closedBall hw) hwP

/-- **The tangent spaces of the stable set in a box chart.** Under the hypotheses of
`SymplecticGeometry.span_mtangentConeAt_unstableSet_negGradientFlow_eq_comap_ker`, with `q.symm`
mapping the points of the closed ball of radius `ρ` in the range of `P` into the stable set of `c`
in place of the condition on the unstable set: for `‖z‖ < ρ` in the range of `P`, the span of the
tangent cone of the stable set at `q.symm z` is the preimage of the range of `P` under the
differential of `q` at `q.symm z`. -/
theorem span_mtangentConeAt_stableSet_negGradientFlow_eq_comap_range
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {n : ℕ} (hn : 1 ≤ n) {q : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {ρ : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ q.target)
    (hS : ∀ w ∈ closedBall (0 : E) ρ, w ∈ range P →
      q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c)
    {z : E} (hz : ‖z‖ < ρ) (hPz : z ∈ range P) :
    Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) c) (q.symm z)) =
      (LinearMap.range (P : E →ₗ[ℝ] E)).comap
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (q.symm z)).toLinearMap := by
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hzt : z ∈ q.target := hρq (mem_closedBall_zero_iff.2 hz.le)
  have hqz : q (q.symm z) = z := q.right_inv hzt
  have hfin := finrank_span_mtangentConeAt_stableSet_negGradientFlow g hf hc
    (hS z (mem_closedBall_zero_iff.2 hz.le) hPz)
  rw [← hc.finrank_range_eq_finrank_sub_manifoldMorseIndex_of_neg_mgradient g hA hP hAP
    (NNReal.coe_pos.2 hα) hs hu] at hfin
  refine span_mtangentConeAt_eq_comap_mfderiv_of_finrank_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hn) hq (q.map_target hzt)
    (by rwa [hqz, LinearMap.mem_range]) ?_ hfin.le
  rw [hqz]
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw hwP
  exact hS w (ball_subset_closedBall hw) (LinearMap.mem_range.1 hwP)

end SymplecticGeometry

end
