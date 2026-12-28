/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
public import TauCeti.Analysis.ODE.Linear
public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.TangentCone.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.OrientationLine.Basic
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
public import TauCeti.LinearAlgebra.Orientation.Line
import SymplecticGeometry.Analysis.ODE.ExponentialDichotomy
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Tangent
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Geometry.Manifold.Morse.ChartHessian
import SymplecticGeometry.Geometry.Manifold.Morse.Stable.ChartChange
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Analysis.Normed.Module.Orientation
import TauCeti.Analysis.ODE.ExponentialDichotomy
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.Morse.Stable.Manifold

/-!
# The orientation line of a critical point of a negative gradient flow

Let `g` be a smooth Riemannian metric on a compact boundaryless manifold `M` and `f` a `C²`
function. At a point `p` of `M`, the *unstable tangent space* `unstableTangent g hf p` is the span
of the tangent cone at `p` of the unstable set of `p` under the flow of `-∇f`; at a nondegenerate
critical point it is the tangent space of the unstable manifold, and its dimension is the Morse
index of `p` (`finrank_unstableTangent`). The orientation line of `p` with coefficients in a ring
`R`, `unstableOrientationLine g hf p R`, is Tau Ceti's orientation line of that space, the
functions on its orientations that change sign with the orientation. The Morse cochains are
families of elements of these lines, one at each critical point, which is how Weber and Mescher
orient the Morse complex: by the orientations of the unstable manifolds at the critical points.

## Main definitions

* `SymplecticGeometry.unstableTangent`: the span of the tangent cone of the unstable set of `p`
  at `p`.
* `SymplecticGeometry.unstableOrientationLine`: the orientation line of `unstableTangent g hf p`,
  for orientations indexed by `Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)`. It is an abbreviation, so
  that the API of `TauCeti.orientationLine` (`TauCeti.mem_orientationLine_iff`,
  `TauCeti.orientationLine_ext`, `Orientation.orientationLineEquiv`) applies to it.
* `SymplecticGeometry.unstableTangentEquivQuotientStable`: at a nondegenerate critical point `p`,
  the isomorphism of the unstable tangent space onto the quotient of the tangent space by the span
  of the tangent cone of the stable set of `p`, given by the quotient map.
* `SymplecticGeometry.unstableTangentChartEquiv`: at a nondegenerate critical point `p`, the
  isomorphism of the unstable tangent space with the coordinates of negative weight of a Morse
  chart at `p`, given by the derivative of the chart.
* `SymplecticGeometry.unstableOrientationLineChartEquiv`: the isomorphism it induces from the
  orientation line of `p` onto the orientation line `TauCeti.MorseChart.unstableOrientationLine`
  of the Morse chart.

## Main results

* `SymplecticGeometry.finrank_unstableTangent`: at a nondegenerate critical point `p`, the
  unstable tangent space has dimension the Morse index of `p`.
* `SymplecticGeometry.span_mtangentConeAt_stableSet_eq_range` and
  `SymplecticGeometry.unstableTangent_eq_ker`: at a nondegenerate critical point `p`, for a
  projection `P` splitting the chart derivative of `-∇f` into its contracting and expanding parts,
  the tangent space of the stable set at `p` is the range of `P` and the unstable tangent space is
  its kernel. Both are read off the box chart of
  `SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff` through
  `SymplecticGeometry.span_mtangentConeAt_stableSet_negGradientFlow_eq_comap_range` and
  `SymplecticGeometry.span_mtangentConeAt_unstableSet_negGradientFlow_eq_comap_ker`.
* `SymplecticGeometry.span_mtangentConeAt_stableSet_eq_stableSubspace` and
  `SymplecticGeometry.unstableTangent_eq_unstableSubspace`: at a nondegenerate critical point
  `p`, the tangent space of the stable set at `p` and the unstable tangent space are the stable
  and the unstable subspace of the chart derivative of `-∇f`.
* `SymplecticGeometry.isCompl_span_mtangentConeAt_stableSet_unstableTangent`: at a nondegenerate
  critical point `p`, the unstable tangent space is a complement of the span of the tangent cone of
  the stable set of `p`.
* `SymplecticGeometry.criticalHessian_apply_self_neg_of_mem_unstableTangent`: at a nondegenerate
  critical point `p`, the critical Hessian of `f` is negative definite on the unstable tangent
  space.
* `SymplecticGeometry.unstableOrientationLineChartEquiv_trans_negativeChange`: for two Morse
  charts `φ`, `φ'` at `p`, the isomorphism of the orientation line of `p` with that of `φ`, followed
  by the transport along `TauCeti.MorseChart.negativeChange`, is the isomorphism with that of `φ'`.

## Implementation notes

That `SymplecticGeometry.unstableTangentChartEquiv` is injective is
`TauCeti.MorseChart.injective_negativeCoord_mfderiv_of_criticalHessian_neg`, applied to the
unstable tangent space, on which the Hessian is negative definite; both spaces have dimension the
Morse index.

The two isomorphisms of the unstable tangent space with the coordinates of negative weight of `φ'`
that `SymplecticGeometry.unstableOrientationLineChartEquiv_trans_negativeChange` compares differ
in general. They are the ends `s = 0` and `s = 1` of the family
`v ↦ φ'.negativeCoord (D (P (dφ v) + s (dφ v - P (dφ v))))`, where `D` is the derivative at `0` of
the transition map `φ' ∘ φ⁻¹` and `P` the projection onto the coordinates of negative weight of
`φ`. Each member with `0 ≤ s ≤ 1` is injective
(`TauCeti.MorseChart.injective_negativeCoord_fderiv_transition_mfderiv_of_criticalHessian_neg`), so
the two ends carry each orientation to the same orientation
(`Orientation.map_eq_map_of_continuous`). That `s = 1` gives the map of `φ'` is
the chain rule `TauCeti.MorseChart.mfderiv_eq_fderiv_comp`, a step of Tau Ceti's
`TauCeti.Geometry.Manifold.Morse.Stable.ChartChange` that the library copies.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3 (orientations of the unstable manifolds).
* [M. Mescher, *Perturbed gradient flow trees and A∞-algebra structures on Morse cochain
  complexes*, arXiv:1611.07916][Mescher2016], Appendix A.1.
-/

public section

open Module TauCeti TauCeti.Manifold
open Bundle
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)

/-- The **unstable tangent space** at `p` of the negative gradient flow of `f` for the metric `g`:
the span of the tangent cone at `p` of the unstable set of `p`. At a nondegenerate critical point
it has dimension the Morse index (`finrank_unstableTangent`). -/
noncomputable def unstableTangent (p : M) : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p) :=
  Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) p : Set E)

/-- The defining formula of `SymplecticGeometry.unstableTangent`. -/
theorem unstableTangent_def (p : M) :
    unstableTangent g hf p =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) p : Set E) :=
  (rfl)

variable {g hf} in
/-- **The dimension of the unstable tangent space.** At a nondegenerate critical point `p` of `f`,
the unstable tangent space of the negative gradient flow has dimension the Morse index of `p`. -/
theorem finrank_unstableTangent {p : M} (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) :
    finrank ℝ (unstableTangent g hf p) = manifoldMorseIndex 𝓘(ℝ, E) f p := by
  rw [unstableTangent_def]
  exact finrank_span_mtangentConeAt_unstableSet_negGradientFlow g hf hp
    (Flow.self_mem_unstableSet_iff.2 (negGradientFlow_eq_self g hf hp.mem_criticalPoints))

variable {g hf} in
/-- At a nondegenerate critical point `p`, the orientations of the unstable tangent space indexed by
`Fin` of the Morse index are orientations of the whole space: the Morse index is its dimension. -/
theorem card_fin_manifoldMorseIndex_eq_finrank_unstableTangent {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) :
    Fintype.card (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) = finrank ℝ (unstableTangent g hf p) := by
  rw [Fintype.card_fin, finrank_unstableTangent hp]

variable {g hf} in
/-- Both `span_mtangentConeAt_stableSet_eq_range` and `unstableTangent_eq_ker` at once: they are
read off the same box chart at `p`. -/
private theorem span_mtangentConeAt_stableSet_eq_range_and_unstableTangent_eq_ker {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : NNReal} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet p) p) =
        LinearMap.range (P : E →ₗ[ℝ] E) ∧
      unstableTangent g hf p = LinearMap.ker (P : E →ₗ[ℝ] E) := by
  -- In the box chart `q` at `p`, the stable set is the range of `P` and the unstable set the
  -- kernel of `P` near `0 = q p`, and the differential of `q` at `p` is the identity.
  obtain ⟨q, hq, hpq, hqp, hqd, ρ, hρ, r, hρr, hrq, hq'⟩ :=
    exists_mem_maximalAtlas_negGradientFlow_mem_iff g hf le_rfl hf hp hA hP hAP hα hs hu
  have hqs : q.symm 0 = p := by rw [← hqp, q.left_inv hpq]
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q p = ContinuousLinearMap.id ℝ E :=
    (hasMFDerivAt_iff_hasFDerivAt_comp_chartAt_symm.2 (by simpa using hqd)).mfderiv
  have hρq := (Metric.closedBall_subset_closedBall hρr).trans hrq
  have hS := span_mtangentConeAt_stableSet_negGradientFlow_eq_comap_range g hf le_rfl hq hρq
    (fun w hw ↦ (hq' w hw).2.2.1) (by simpa using hρ) ⟨0, map_zero P⟩
  have hU := span_mtangentConeAt_unstableSet_negGradientFlow_eq_comap_ker g hf le_rfl hq hρq
    (fun w hw ↦ (hq' w hw).2.2.2) (by simpa using hρ) (map_zero P)
  rw [hqs, hmf, ContinuousLinearMap.coe_id] at hS hU
  -- The tangent spaces of `M` at `p` and of `E` at `q p` are `E`, so `comap_id` applies.
  exact ⟨hS.trans (Submodule.comap_id _), hU.trans (Submodule.comap_id _)⟩

variable {g hf} in
/-- **The tangent space of the stable set at a critical point.** Let `p` be a nondegenerate
critical point of `f`, `A` the chart derivative at `p` of `-∇f` and `P` a projection commuting with
`A` such that `exp (t • A)` contracts the range of `P` exponentially forward in time and the kernel
of `P` exponentially backward in time. Then the span of the tangent cone at `p` of the stable set
of `p` is the range of `P`. -/
theorem span_mtangentConeAt_stableSet_eq_range {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : NNReal} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet p) p) =
      LinearMap.range (P : E →ₗ[ℝ] E) :=
  (span_mtangentConeAt_stableSet_eq_range_and_unstableTangent_eq_ker hp hA hP hAP hα hs hu).1

variable {g hf} in
/-- **The unstable tangent space at a critical point.** Let `p` be a nondegenerate critical point
of `f`, `A` the chart derivative at `p` of `-∇f` and `P` a projection commuting with `A` such that
`exp (t • A)` contracts the range of `P` exponentially forward in time and the kernel of `P`
exponentially backward in time. Then the unstable tangent space at `p` is the kernel of `P`. -/
theorem unstableTangent_eq_ker {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : NNReal} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    unstableTangent g hf p = LinearMap.ker (P : E →ₗ[ℝ] E) :=
  (span_mtangentConeAt_stableSet_eq_range_and_unstableTangent_eq_ker hp hA hP hAP hα hs hu).2

variable {g hf} in
/-- **The tangent space of the stable set at a critical point is the stable subspace.** At a
nondegenerate critical point `p` of `f`, the span of the tangent cone at `p` of the stable set of
`p` under the negative gradient flow is the stable subspace of the chart derivative `A` at `p` of
`-∇f`. -/
theorem span_mtangentConeAt_stableSet_eq_stableSubspace {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet p) p) =
      A.stableSubspace := by
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    hp.exists_projection_exponential_bounds_neg_mgradient g hA
  rw [span_mtangentConeAt_stableSet_eq_range hp hA hP hAP hα hs hu]
  exact ContinuousLinearMap.range_eq_stableSubspace_of_exponential_bounds
    (NNReal.coe_pos.2 hα) hP hAP hs hu

variable {g hf} in
/-- **The unstable tangent space at a critical point is the unstable subspace.** At a
nondegenerate critical point `p` of `f`, the unstable tangent space of the negative gradient flow
is the unstable subspace of the chart derivative `A` at `p` of `-∇f`. -/
theorem unstableTangent_eq_unstableSubspace {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p) :
    unstableTangent g hf p = A.unstableSubspace := by
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    hp.exists_projection_exponential_bounds_neg_mgradient g hA
  rw [unstableTangent_eq_ker hp hA hP hAP hα hs hu]
  exact ContinuousLinearMap.ker_eq_unstableSubspace_of_exponential_bounds hα hP hAP hs hu

variable {g hf} in
/-- **The Hessian is negative definite on the unstable tangent space.** At a nondegenerate critical
point `p` of `f`, the critical Hessian of `f` is negative at `(v, v)` for every nonzero vector `v`
of the unstable tangent space of the negative gradient flow, for any smooth metric `g`. -/
theorem criticalHessian_apply_self_neg_of_mem_unstableTangent {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {v : TangentSpace 𝓘(ℝ, E) p}
    (hv : v ∈ unstableTangent g hf p) (hv0 : v ≠ 0) :
    criticalHessian 𝓘(ℝ, E) f p v v < 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let A : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
  rw [unstableTangent_eq_unstableSubspace hp (A := A) rfl] at hv
  rw [criticalHessian_apply_eq_fderiv_fderiv]
  rw [← tangentSpaceCastModel_apply (I := 𝓘(ℝ, E)) p v] at hv hv0
  exact hp.fderiv_fderiv_apply_self_neg_of_mem_unstableSubspace_of_neg_mgradient g rfl hv hv0

variable {g hf} in
/-- **The unstable tangent space is a complement of the tangent space of the stable set.** At a
nondegenerate critical point `p` of `f`, for any smooth metric `g`, the span of the tangent cone at
`p` of the stable set of `p` under the negative gradient flow and the unstable tangent space are
complementary subspaces of the tangent space at `p`. -/
theorem isCompl_span_mtangentConeAt_stableSet_unstableTangent {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) :
    IsCompl (Submodule.span ℝ (M := TangentSpace 𝓘(ℝ, E) p)
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet p) p : Set E))
      (unstableTangent g hf p) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    hp.exists_projection_exponential_bounds_neg_mgradient g (A := LinearMap.toContinuousLinearMap
      (vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)) rfl
  have h := ContinuousLinearMap.IsIdempotentElem.isCompl hP
  rw [← span_mtangentConeAt_stableSet_eq_range hp rfl hP hAP hα hs hu,
    ← unstableTangent_eq_ker hp rfl hP hAP hα hs hu] at h
  exact h

/-- **The unstable tangent space as the normal space of the stable set.** At a nondegenerate
critical point `p`, the restriction to the unstable tangent space of the quotient map of the
tangent space at `p` by the span of the tangent cone of the stable set of `p` is an isomorphism
onto the quotient (`isCompl_span_mtangentConeAt_stableSet_unstableTangent`). -/
noncomputable def unstableTangentEquivQuotientStable {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) :
    unstableTangent g hf p ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p ⧸
      Submodule.span ℝ (M := TangentSpace 𝓘(ℝ, E) p)
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet p) p : Set E) :=
  (Submodule.quotientEquivOfIsCompl _ _
    (isCompl_span_mtangentConeAt_stableSet_unstableTangent hp)).symm

/-- The isomorphism `unstableTangentEquivQuotientStable g hf hp` sends a vector of the unstable
tangent space to its class modulo the span of the tangent cone of the stable set. -/
@[simp]
theorem unstableTangentEquivQuotientStable_apply {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) (v : unstableTangent g hf p) :
    unstableTangentEquivQuotientStable g hf hp v =
      Submodule.Quotient.mk (v : TangentSpace 𝓘(ℝ, E) p) :=
  Submodule.quotientEquivOfIsCompl_symm_apply _ _ _ v

/-- **The unstable tangent space in a Morse chart.** At a nondegenerate critical point `p`, the
derivative at `p` of a Morse chart `φ` at `p`, followed by the coordinates of negative weight,
is an isomorphism from the unstable tangent space onto the space of coordinates of negative
weight. -/
noncomputable def unstableTangentChartEquiv {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) (φ : MorseChart E f p) :
    unstableTangent g hf p ≃ₗ[ℝ] ({i // φ.weight i < 0} → ℝ) :=
  LinearMap.linearEquivOfInjective _ (φ.injective_negativeCoord_mfderiv_of_criticalHessian_neg
    fun _ hv hv0 ↦ criticalHessian_apply_self_neg_of_mem_unstableTangent hp hv hv0)
    (by rw [finrank_unstableTangent hp, φ.finrank_negativeWeight_fun])

/-- The isomorphism `unstableTangentChartEquiv g hf hp φ` sends `v` to the coordinates of negative
weight of its image under the derivative of the chart. -/
@[simp]
theorem unstableTangentChartEquiv_apply {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) (φ : MorseChart E f p)
    (v : unstableTangent g hf p) :
    unstableTangentChartEquiv g hf hp φ v =
      φ.negativeCoord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart p v) := by
  rw [unstableTangentChartEquiv, LinearMap.linearEquivOfInjective_apply, LinearMap.comp_apply]
  exact congrArg φ.negativeCoord (LinearMap.comp_apply _ _ _)

/-- The **orientation line** of `p` with coefficients in `R`: the orientation line of the unstable
tangent space at `p`, for orientations indexed by `Fin` of the Morse index. Its elements are the
functions on these orientations that change sign with the orientation; at a nondegenerate critical
point, evaluation at an orientation identifies it with `R` (`Orientation.orientationLineEquiv`,
with `finrank_unstableTangent`). -/
noncomputable abbrev unstableOrientationLine (p : M) (R : Type*) [Ring R] : Submodule R
    (Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) → R) :=
  orientationLine R ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))

/-- **The orientation line of a critical point in a Morse chart.** At a nondegenerate critical
point `p`, the isomorphism of orientation lines induced by `unstableTangentChartEquiv g hf hp φ`,
from the orientation line of the unstable tangent space onto that of the coordinates of negative
weight of the Morse chart `φ`. -/
noncomputable def unstableOrientationLineChartEquiv {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) (φ : MorseChart E f p)
    (R : Type*) [Ring R] :
    unstableOrientationLine g hf p R ≃ₗ[R] φ.unstableOrientationLine R :=
  (unstableTangentChartEquiv g hf hp φ).orientationLineCongr R

/-- The value of `unstableOrientationLineChartEquiv g hf hp φ R c` at an orientation `o` of the
coordinates of negative weight is the value of `c` at the orientation of the unstable tangent space
that `unstableTangentChartEquiv g hf hp φ` carries to `o`. -/
@[simp]
theorem unstableOrientationLineChartEquiv_apply {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) (φ : MorseChart E f p)
    (R : Type*) [Ring R] (c : unstableOrientationLine g hf p R)
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))) :
    (unstableOrientationLineChartEquiv g hf hp φ R c : _ → R) o =
      (c : _ → R) (Orientation.map _ (unstableTangentChartEquiv g hf hp φ).symm o) := by
  rw [unstableOrientationLineChartEquiv, LinearEquiv.orientationLineCongr_apply]

variable {g hf} in
/-- **The chart isomorphisms of the orientation line agree.** For two Morse charts `φ`, `φ'` at a
nondegenerate critical point `p`, the isomorphism of the orientation line of `p` with that of `φ`,
followed by the transport along the change of negative coordinates `φ.negativeChange φ'`, is the
isomorphism of the orientation line of `p` with that of `φ'`. The two underlying isomorphisms of
the unstable tangent space with the coordinates of negative weight of `φ'` differ in general, but
they carry each orientation to the same orientation. -/
theorem unstableOrientationLineChartEquiv_trans_negativeChange {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) (φ φ' : MorseChart E f p)
    (R : Type*) [Ring R] :
    (unstableOrientationLineChartEquiv g hf hp φ R).trans
        ((φ.negativeChange φ').orientationLineCongr R) =
      unstableOrientationLineChartEquiv g hf hp φ' R := by
  set S := (unstableTangentChartEquiv g hf hp φ).trans (φ.negativeChange φ')
  set T := unstableTangentChartEquiv g hf hp φ'
  -- The maps `K s` join `S = K 0` to `T = K 1` through injective maps (by
  -- `TauCeti.MorseChart.injective_negativeCoord_fderiv_transition_mfderiv_of_criticalHessian_neg`).
  set P : E →ₗ[ℝ] E := φ.negativeExtend ∘ₗ φ.negativeCoord
  let Q (s : ℝ) : E →ₗ[ℝ] E := P + s • (LinearMap.id - P)
  have hQ (s : ℝ) (u : E) : Q s u = P u + s • (u - P u) := by simp [Q]
  let J : unstableTangent g hf p →ₗ[ℝ] E :=
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart p).toLinearMap ∘ₗ (unstableTangent g hf p).subtype
  have hJ (v : unstableTangent g hf p) : J v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart p v :=
    LinearMap.comp_apply _ _ _
  let K (s : ℝ) : unstableTangent g hf p →ₗ[ℝ] ({i // φ'.weight i < 0} → ℝ) :=
    φ'.negativeCoord ∘ₗ (fderiv ℝ (φ.toChart.symm.trans φ'.toChart) 0).toLinearMap ∘ₗ
      Q s ∘ₗ J
  have hK (s : ℝ) (v : unstableTangent g hf p) : K s v = φ'.negativeCoord
      (fderiv ℝ (φ.toChart.symm.trans φ'.toChart) 0 (P (J v) + s • (J v - P (J v)))) := by
    simp only [K, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [hQ]
  have hK0 : K 0 = S := by
    ext v : 1
    rw [hK, zero_smul, add_zero, hJ, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      unstableTangentChartEquiv_apply, MorseChart.negativeChange_apply]
    -- `P` is `φ.negativeExtend ∘ₗ φ.negativeCoord`.
    exact congrArg (fun u ↦ φ'.negativeCoord (fderiv ℝ (φ.toChart.symm.trans φ'.toChart) 0 u))
      (LinearMap.comp_apply _ _ _)
  have hK1 : K 1 = T := by
    ext v : 1
    rw [hK, one_smul, add_sub_cancel, hJ, LinearEquiv.coe_toLinearMap,
      unstableTangentChartEquiv_apply, φ.mfderiv_eq_fderiv_comp φ' φ.mem_source, φ.apply_self]
  have hKs (s : ℝ) : K s = K 0 + s • (K 1 - K 0) := by
    ext v : 1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, hK, map_add,
      map_smul, map_sub, zero_smul, one_smul, add_zero]
    module
  -- Composed with `S⁻¹`, the family `K s`, `0 ≤ s ≤ 1`, joins the identity to `T ∘ S⁻¹` through
  -- injective maps.
  let A (t : unitInterval) : ({i // φ'.weight i < 0} → ℝ) →L[ℝ] ({i // φ'.weight i < 0} → ℝ) :=
    LinearMap.toContinuousLinearMap (K t ∘ₗ S.symm.toLinearMap)
  have hA : Continuous A := by
    have h (t : unitInterval) : A t = LinearMap.toContinuousLinearMap (K 0 ∘ₗ S.symm.toLinearMap) +
        (t : ℝ) • LinearMap.toContinuousLinearMap ((K 1 - K 0) ∘ₗ S.symm.toLinearMap) := by
      rw [← map_smul, ← map_add, ← LinearMap.smul_comp, ← LinearMap.add_comp, ← hKs]
    exact (continuous_congr h).2 (by fun_prop)
  have hinj (t : unitInterval) : Function.Injective (A t) := by
    rw [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
    refine (φ.injective_negativeCoord_fderiv_transition_mfderiv_of_criticalHessian_neg φ'
      (fun _ hv hv0 ↦ criticalHessian_apply_self_neg_of_mem_unstableTangent hp hv hv0) ?_).comp
      S.symm.injective
    nlinarith [unitInterval.nonneg t, unitInterval.le_one t]
  have hmap (o : Orientation ℝ ({i // φ'.weight i < 0} → ℝ)
      (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))) :
      Orientation.map _ S.symm o = Orientation.map _ T.symm o := by
    have h := Orientation.map_eq_map_of_continuous (x₀ := 0) (x₁ := 1) hA hinj
      (S := LinearEquiv.refl ℝ _) (T := S.symm.trans T)
      (by rw [LinearMap.coe_toContinuousLinearMap, Set.Icc.coe_zero, hK0, ← LinearEquiv.coe_trans,
        LinearEquiv.symm_trans_self])
      (by rw [LinearMap.coe_toContinuousLinearMap, Set.Icc.coe_one, hK1, ← LinearEquiv.coe_trans])
      (by rw [Fintype.card_fin, φ'.finrank_negativeWeight_fun]) o
    rw [Orientation.map_refl, Orientation.map_trans, eq_comm, ← Equiv.eq_symm_apply,
      Orientation.map_symm, Equiv.refl_apply] at h
    exact h
  rw [unstableOrientationLineChartEquiv, unstableOrientationLineChartEquiv,
    ← LinearEquiv.orientationLineCongr_trans]
  ext c o
  rw [LinearEquiv.orientationLineCongr_apply, LinearEquiv.orientationLineCongr_apply, hmap]

end SymplecticGeometry

end
