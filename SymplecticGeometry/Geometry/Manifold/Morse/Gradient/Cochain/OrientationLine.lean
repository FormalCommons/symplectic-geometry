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
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence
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
* `SymplecticGeometry.unstableTangentChartEquiv`: at a nondegenerate critical point `p`, the
  isomorphism of the unstable tangent space with the coordinates of negative weight of a Morse
  chart at `p`, given by the derivative of the chart.
* `SymplecticGeometry.unstableOrientationLineChartEquiv`: the isomorphism it induces from the
  orientation line of `p` onto the orientation line `TauCeti.MorseChart.unstableOrientationLine`
  of the Morse chart.

## Main results

* `SymplecticGeometry.finrank_unstableTangent`: at a nondegenerate critical point `p`, the
  unstable tangent space has dimension the Morse index of `p`.
* `SymplecticGeometry.unstableTangent_eq_unstableSubspace`: at a nondegenerate critical point
  `p`, the unstable tangent space is the unstable subspace of the chart derivative of `-∇f`. It
  is read off the box chart of `SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`
  through `SymplecticGeometry.span_mtangentConeAt_unstableSet_negGradientFlow_eq_comap_ker`.
* `SymplecticGeometry.criticalHessian_apply_self_neg_of_mem_unstableTangent`: at a nondegenerate
  critical point `p`, the critical Hessian of `f` is negative definite on the unstable tangent
  space.

## Implementation notes

That `SymplecticGeometry.unstableTangentChartEquiv` is injective is proved as Tau Ceti proves that
its change of negative coordinates `TauCeti.MorseChart.negativeChange` is bijective (the private
`TauCeti.MorseChart.bijective_negativeChangeAt`, in
`TauCeti.Geometry.Manifold.Morse.Stable.ChartChange`):
the Hessian is negative on the nonzero vectors in question, and nonnegative on the vectors whose
coordinates of negative weight vanish, since it is `Σᵢ wᵢ zᵢ²` in the chart; both spaces have
dimension the Morse index.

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
  -- In the box chart `q` at `p`, the unstable set is the kernel of `P` near `0 = q p`, and the
  -- differential of `q` at `p` is the identity.
  obtain ⟨q, hq, hpq, hqp, hqd, ρ, hρ, r, hρr, hrq, hq'⟩ :=
    exists_mem_maximalAtlas_negGradientFlow_mem_iff g hf le_rfl hf hp hA hP hAP hα hs hu
  have hqs : q.symm 0 = p := by rw [← hqp, q.left_inv hpq]
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q p = ContinuousLinearMap.id ℝ E :=
    (hasMFDerivAt_iff_hasFDerivAt_comp_chartAt_symm.2 (by simpa using hqd)).mfderiv
  have h := span_mtangentConeAt_unstableSet_negGradientFlow_eq_comap_ker g hf le_rfl hq
    ((Metric.closedBall_subset_closedBall hρr).trans hrq) (fun w hw ↦ (hq' w hw).2.2.2)
    (by simpa using hρ) (map_zero P)
  rw [hqs, hmf, ContinuousLinearMap.coe_id] at h
  rw [unstableTangent_def, ← ContinuousLinearMap.ker_eq_unstableSubspace_of_exponential_bounds
    (by exact_mod_cast hα) hP hAP hs hu]
  -- The tangent spaces of `M` at `p` and of `E` at `q p` are `E`, so `comap_id` applies.
  exact h.trans (Submodule.comap_id _)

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
  -- `tangentSpaceCastModel 𝓘(ℝ, E) p` is the identity of `E`, which Tau Ceti states only by `rfl`.
  exact hp.fderiv_fderiv_apply_self_neg_of_mem_unstableSubspace_of_neg_mgradient g rfl hv hv0

variable {g hf} in
/-- At a nondegenerate critical point `p`, the derivative at `p` of a Morse chart `φ` at `p`,
followed by the coordinates of negative weight, is injective on the unstable tangent space. -/
private theorem injective_negativeCoord_mfderiv_unstableTangent {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) (φ : MorseChart E f p) :
    Function.Injective (φ.negativeCoord ∘ₗ
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart p).toLinearMap ∘ₗ (unstableTangent g hf p).subtype) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  by_contra hv0
  -- The Hessian is negative at `v`, but it is `Σᵢ wᵢ zᵢ²` in the coordinates `z` of `v` in the
  -- chart, and the coordinates of negative weight of `v` vanish.
  have hneg := criticalHessian_apply_self_neg_of_mem_unstableTangent hp v.property
    (by simpa using hv0)
  rw [(criticalHessian_apply_self (v : TangentSpace 𝓘(ℝ, E) p)).trans
    (φ.hessianQuadraticForm_extChartAt _)] at hneg
  refine hneg.not_ge (Finset.sum_nonneg fun i _ ↦ ?_)
  by_cases hi : φ.weight i < 0
  · have hc : φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart p v) i = 0 :=
      (MorseBottChart.negativeCoord_apply _ _ ⟨i, hi⟩).symm.trans (congrFun hv ⟨i, hi⟩)
    rw [hc]
    simp
  · exact mul_nonneg (not_lt.1 hi) (sq_nonneg _)

/-- **The unstable tangent space in a Morse chart.** At a nondegenerate critical point `p`, the
derivative at `p` of a Morse chart `φ` at `p`, followed by the coordinates of negative weight,
is an isomorphism from the unstable tangent space onto the space of coordinates of negative
weight. -/
noncomputable def unstableTangentChartEquiv {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) (φ : MorseChart E f p) :
    unstableTangent g hf p ≃ₗ[ℝ] ({i // φ.weight i < 0} → ℝ) :=
  LinearMap.linearEquivOfInjective _ (injective_negativeCoord_mfderiv_unstableTangent hp φ)
    (by rw [finrank_unstableTangent hp, φ.finrank_negativeWeight_fun])

/-- The isomorphism `unstableTangentChartEquiv g hf hp φ` sends `v` to the coordinates of negative
weight of its image under the derivative of the chart. -/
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
theorem unstableOrientationLineChartEquiv_apply {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) (φ : MorseChart E f p)
    (R : Type*) [Ring R] (c : unstableOrientationLine g hf p R)
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))) :
    (unstableOrientationLineChartEquiv g hf hp φ R c : _ → R) o =
      (c : _ → R) (Orientation.map _ (unstableTangentChartEquiv g hf hp φ).symm o) := by
  rw [unstableOrientationLineChartEquiv, LinearEquiv.orientationLineCongr_apply]

end SymplecticGeometry

end
