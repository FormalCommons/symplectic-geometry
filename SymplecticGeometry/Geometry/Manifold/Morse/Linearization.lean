/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Local
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Analysis.ODE.Linear
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
public import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Manifold.VectorField.Chart.Linearization
import TauCeti.Geometry.Manifold.Morse.Index
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import SymplecticGeometry.Geometry.Manifold.Morse.LocalCoordinates
import SymplecticGeometry.Geometry.Manifold.Morse.Hessian
import SymplecticGeometry.Geometry.Manifold.Riemannian.Gradient.Basic
import SymplecticGeometry.Analysis.Calculus.FDeriv.SecondOrder
import SymplecticGeometry.Analysis.Normed.Operator.NormedSpace
import SymplecticGeometry.Topology.Algebra.Module.BilinearForm
import TauCeti.Analysis.ODE.ExponentialDichotomy
import TauCeti.Analysis.ODE.ExponentialDichotomy.StableSubspace
import SymplecticGeometry.Analysis.ODE.ExponentialDichotomy
import SymplecticGeometry.Analysis.ODE.LyapunovBilinForm
import SymplecticGeometry.Analysis.InnerProductSpace.Ellipsoid
import SymplecticGeometry.Analysis.Calculus.FDeriv.Bilinear
import SymplecticGeometry.Analysis.InnerProductSpace.Symmetric.Contraction
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChartDerivative
import TauCeti.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The linearization of a gradient-like field at a critical point

Let `X` satisfy the gradient-like inequality for `f` near a critical point `p` of `f`, on a
manifold modelled on a finite-dimensional real space `E`, and let `X` be differentiable at `p`.
In the chart at `p`, write `B` for the second derivative of `f` and `A` for the linearization of
`X` at its zero `p` (Tau Ceti's `TauCeti.sectionLinearization`). Taken at second order at `p`,
the inequality bounds `‖A v‖ ^ 2 + ‖B v‖ ^ 2` by a multiple of `B v (A v)`. At a nondegenerate
critical point, where `B` is invertible, this makes `v ↦ B v (A v)` positive definite: the
Hessian is then a Lyapunov form for `A`. It follows that `A` is hyperbolic, and that its stable
subspace has dimension the Morse index of `f` at `p`.

Conversely, a field `X` that vanishes at a critical point `p` is gradient-like near `p` as soon as
`c * ‖v‖ ^ 2 ≤ B v (A v)` for some `c > 0`, with `B` and `A` as above. In particular a field that
reads as a linear field `z ↦ A (z - e p)` in a chart `e` of the maximal atlas, such as a Darboux
chart, is gradient-like near `p`, both for `f` and for its quadratic model
`a + B (z - e p) (z - e p) / 2`, with `B` the second derivative in `e`.

For the negative gradient `-grad f` of a smooth Riemannian metric, which is the gradient of `-f`
and so gradient-like for `-f`, this says that its chart derivative at a nondegenerate critical
point `p` is hyperbolic, in the form that Tau Ceti's stable manifold theorems at a zero of a vector
field take as hypotheses, with stable subspace of dimension the coindex of `f` at `p` and unstable
subspace of dimension its index.

Nothing here uses a symplectic or Weinstein structure; the index bound for a Weinstein structure
and the analysis of its stable discs build on these results.

## Main results

* `exists_pos_mul_norm_sq_add_norm_sq_le_fderiv_fderiv`: at any critical point `p` of a
  function `f` that is `C²` in the chart, if `X` is differentiable at `p` and satisfies the
  gradient-like inequality near `p`, there is `c > 0` with
  `c * (‖A v‖ ^ 2 + ‖B v‖ ^ 2) ≤ B v (A v)` for every `v`.
* `exists_pos_mul_norm_sq_add_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas`: the same bound in
  any chart `e` of the maximal atlas whose source contains `p`, with `B` the second derivative
  of `f ∘ e.symm` at `e p` and `A` the derivative there of the field read in `e`.
* `exists_pos_mul_norm_sq_add_sq_le_of_fderiv_fderiv_apply_eq_zero`: at such a point, if
  `f` is `C³` and `X` is `C²`, and `B e = 0`, the inequality read along the parabolas
  `t ↦ t • e + t ^ 2 • w` at order `t ^ 4`, in the same form
  `c * (‖β‖ ^ 2 + ‖α‖ ^ 2) ≤ α β`.
* `IsGradientLike.exists_pos_mul_norm_sq_le_hessian`: for `X` gradient-like and `p`
  nondegenerate, there is `c > 0` with `c * ‖v‖ ^ 2 ≤ H v (A v)` for every `v`, where `H` is the
  bilinear form of the Hessian in the chart.
* `IsGradientLike.exists_pos_mul_norm_sq_le_criticalHessian`: the same bound for the critical
  Hessian `TauCeti.criticalHessian`, the second derivative `B` in the chart at `p`; in any chart of
  the maximal atlas, this is
  `IsGradientLikeAt.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas`.
* `IsGradientLike.exists_projection_exponential_bounds`: the flow of `A` has an
  exponential dichotomy.
* `IsGradientLike.finrank_stableSubspace_eq_manifoldMorseIndex` and
  `IsGradientLike.finrank_range_eq_manifoldMorseIndex`: the stable subspace of `A`, which
  is the range of the projection of any such dichotomy, has dimension the Morse index of `f` at
  `p`; `IsGradientLikeAt.finrank_stableSubspace_eq_manifoldMorseIndex_of_mem_maximalAtlas` gives
  the same for the linearization read in any chart of the maximal atlas.
* `IsManifoldNondegenerateCriticalPoint.exists_projection_exponential_bounds_neg_mgradient`: for
  any smooth Riemannian metric, the chart derivative of `-mgradient 𝓘(ℝ, E) f` at a nondegenerate
  critical point of `f` (`TauCeti.vectorFieldChartDerivative`) has an exponential dichotomy.
* `finrank_range_eq_finrank_sub_manifoldMorseIndex_of_neg_mgradient` and
  `finrank_ker_eq_manifoldMorseIndex_of_neg_mgradient`, in the same namespace: for every such
  dichotomy `P`, the range of `P` has dimension `finrank ℝ E` minus the Morse index of `f` at `p`,
  and the kernel of `P` has dimension the Morse index.
* `SymplecticGeometry.vectorFieldChartDerivative_mgradient_neg_apply`: the chart derivative of the
  gradient of `-f` at `p`, applied to `ι u` for `ι := (tangentSpaceCastModel 𝓘(ℝ, E) p).symm`,
  is `ι (A u)`, where `A` is the chart derivative of `-mgradient 𝓘(ℝ, E) f`.
* `SymplecticGeometry.inner_apply_comm_neg_mgradient`: at a critical point of a `C²` function,
  the chart derivative `A` of the negative gradient is symmetric for the inner product of the
  metric at `p`, with vectors of `E` read in the tangent space at `p` through `ι`:
  `g_p (ι (A u), ι v) = g_p (ι u, ι (A v))`.
* `SymplecticGeometry.inner_apply_neg_mgradient_eq_neg_criticalHessian`: there,
  `g_p (ι v, ι (A u))` is minus the critical Hessian of `f` at `p`, at `(u, v)`.
* `SymplecticGeometry.vectorFieldChartDerivative_neg_mgradient_neg_and_one_sub`: if `A` is the
  chart derivative of `-mgradient 𝓘(ℝ, E) f` and `P` an exponential dichotomy of `A`, then `-A`
  is that of `-mgradient 𝓘(ℝ, E) (-f)`, and `1 - P` an exponential dichotomy of `-A`.
* `criticalHessian_apply_self_neg_of_mem_unstableSubspace_of_neg_mgradient`, in the namespace
  `IsManifoldNondegenerateCriticalPoint`: the critical Hessian of `f` at `p` is negative definite
  on the unstable subspace of `A`.
* `IsManifoldNondegenerateCriticalPoint.exists_pos_inner_apply_le_of_neg_mgradient`: at a
  nondegenerate critical point, `A` is negative definite on the range of such a `P` and positive
  definite on its kernel, for the inner product of the metric at `p`.
* `norm_exp_apply_projection_le_neg_mgradient` and
  `norm_exp_neg_apply_sub_projection_le_neg_mgradient`, in the same namespace: for the norm of the
  metric at `p`, `exp A` contracts the range of every such dichotomy `P`, and `exp (-A)` its
  kernel, by the factor `Real.exp (-α)` of its rate, with no constant.
* `norm_exp_smul_apply_projection_le_neg_mgradient` and
  `norm_exp_neg_smul_apply_sub_projection_le_neg_mgradient`: the same at every time `s ≥ 0`,
  for `exp (s • A)` and `exp (-(s • A))`, with the factor `Real.exp (-(α * s))`.
* `IsManifoldNondegenerateCriticalPoint.isSymmSndFDerivAt_comp_extChartAt_symm` and
  `IsManifoldNondegenerateCriticalPoint.isSymmSndFDerivAt_comp_symm_of_mem_maximalAtlas`: at a
  nondegenerate critical point, the second derivative in the extended chart at the point, or in a
  chart of the maximal atlas, is symmetric.
* `IsGradientLike.exists_continuousLinearEquiv_stableSubspace`: at a critical point of
  index `m`, a continuous linear equivalence `L` from `EuclideanSpace ℝ (Fin m)` onto the stable
  subspace of `A` with `-criticalHessian 𝓘(ℝ, E) f p (L u) (L u) = ‖u‖ ^ 2`.
* `isGradientLikeAt_of_hasFDerivAt_of_le_apply`, on a normed space, and
  `isGradientLikeAt_of_hasFDerivAt_mpullback_of_le_apply`, in a chart of the maximal atlas of a
  manifold: if the field vanishes at the critical point `p` and `c * ‖v‖ ^ 2 ≤ B v (A v)` for some
  `c > 0`, the field is gradient-like near `p`.
* `isGradientLikeAt_apply_sub_of_le_apply` and
  `isGradientLikeAt_of_mpullback_eventuallyEq_apply_sub`: the case of a linear field
  `z ↦ A (z - p)`, on a normed space and read in a chart.
* `isGradientLikeAt_add_apply_sub_apply_sub_div_two` and
  `isGradientLikeAt_add_apply_sub_apply_sub_div_two_of_mpullback_eventuallyEq`: the same
  linear field is gradient-like for the quadratic model `a + B (z - p) (z - p) / 2` of a symmetric
  `B`.

In the statements in the chart at `p`, `A : E →L[ℝ] E` comes with a hypothesis
`A = sectionLinearization …`, since the linearization itself is a map between tangent spaces,
which carry no norm. The statements in a chart `e` of the maximal atlas, such as a Darboux chart,
take instead the derivative `A` at `e p` of the field read in `e`; the statements in the chart
at `p` are their case `e = chartAt E p`.

## Implementation notes

The gradient-like inequality in a chart of the maximal atlas, such as the chart at `p`,
`IsGradientLikeAt.exists_mul_le_fderiv_comp_symm`, gives near `p` an inequality
`κ * (‖X u‖ ^ 2 + ‖df_u‖ ^ 2) ≤ df_u (X u)` in the chart, with `κ > 0`. It passes to second order,
with the norm of `B v`, by `HasFDerivAt.mul_norm_sq_add_opNorm_sq_le_apply_apply_of_eventually`.
Nondegeneracy is not needed for this; at a nondegenerate critical point, the invertibility of the
Hessian then bounds `‖v‖` by `‖B v‖`. In a chart `e` other than the chart at `p`, the
nondegeneracy of `p` and its Morse index are read off `f ∘ e.symm` by
`TauCeti.isManifoldNondegenerateCriticalPoint_modelWithCornersSelf_iff_of_mem_maximalAtlas`, the
case `𝓘(ℝ, E)` of Tau Ceti's `isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas`,
and by `TauCeti.manifoldMorseIndex_modelWithCornersSelf_eq_morseIndex_of_mem_maximalAtlas`, the
same case of Tau Ceti's `manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas`, so that the
argument runs in `e` itself, with no change of chart for `A` or `B`. There `B` is symmetric, as
`f ∘ e.symm` is `C²` at `e p`
(`IsManifoldNondegenerateCriticalPoint.isSymmSndFDerivAt_comp_symm_of_mem_maximalAtlas`).

With `B` a symmetric bilinear Lyapunov form for `A`, the dichotomy and the index come from
`ContinuousLinearMap.exists_projection_exponential_bounds_of_le_apply` and Tau Ceti's inertia
theorem `ContinuousLinearMap.sigNeg_toQuadraticMap_eq_finrank_stableSubspace`, whose hypothesis
`ContinuousLinearMap.apply_apply_pos_of_mul_norm_sq_le` gives. The Euclidean coordinate on
the stable subspace is `QuadraticMap.PosDef.exists_continuousLinearEquiv_euclideanSpace` applied
to `-B`, which is positive definite there by Tau Ceti's
`ContinuousLinearMap.apply_self_neg_of_mem_stableSubspace`.

For the negative gradient, `-grad f = grad (-f)` (Tau Ceti's `mgradient_neg`) is gradient-like
for `-f` by `isGradientLike_mgradient`, and differentiable at `p` by Tau Ceti's
`mdifferentiableAt_mgradient`; its linearization is its chart derivative by
`TauCeti.sectionLinearization_eq_vectorFieldChartDerivative`
(`ContMDiffAt.exists_isGradientLike_neg_of_neg_mgradient`). The results
above for `-f` then give the dichotomy, the positivity of the Hessian of `f` on the stable
subspace, and the dimension of the range, and Tau Ceti's
`IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank`
turns the index of `-f` into the coindex of `f`; the kernel has the complementary dimension.

The converse is a first-order Taylor estimate of the derivative of `f` and of the field at `p`,
`HasFDerivAt.exists_pos_eventually_mul_norm_sq_add_norm_sq_le_apply`, after which
`isGradientLikeAt_of_eventually_mul_le` and
`isGradientLikeAt_of_mul_le_fderiv_comp_symm` turn the inequality of the normed space or
of the chart into the gradient-like condition; in a chart `e` of the maximal atlas, the field read
in `e` is the image of `X` under `de` by
`VectorField.mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas`. The derivative of the
quadratic model is `ContinuousLinearMap.fderiv_apply_sub_apply_sub_div_two`.

The negative gradient of `f` is the gradient of `-f` (`SymplecticGeometry.mgradient_neg'`), whose
chart derivative Tau Ceti's `TauCeti.inner_vectorFieldChartDerivative_mgradient_comm` shows to be
symmetric for the metric at the critical point. The tangent space at `p` is `E` with the inner
product of the metric at `p`, so the contraction for its norm is
`ContinuousLinearMap.norm_continuousLinearEquiv_exp_apply_projection_le`, applied to the identity
of `E` seen as a continuous linear equivalence with the tangent space.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 9.23 (a), whose proof uses the second-order inequality at a critical point that
  need not be nondegenerate; Lemma 9.9, for the splitting of the linearization and the sign of
  the Hessian on its parts; Proposition 12.12, whose proof replaces a field near a
  nondegenerate critical point by its linearization, for the converse
* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004], Chapter 4,
  for the hyperbolicity of the negative gradient at a nondegenerate critical point
-/

public section

open Bundle Filter Module NormedSpace Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti.IsManifoldNondegenerateCriticalPoint

/-- At a nondegenerate critical point `p` of `f`, the second derivative of `f` read in the
extended chart at `p` is symmetric at the image of `p`. -/
theorem isSymmSndFDerivAt_comp_extChartAt_symm {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {f : M → ℝ} {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint I f p) :
    IsSymmSndFDerivAt ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p p) :=
  ((isManifoldNondegenerateCriticalPoint_iff I).1 hp).contDiffAt.isSymmSndFDerivAt (by simp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {f : M → ℝ}

/-- At a nondegenerate critical point `p` of `f`, the second derivative of `f` read in a chart
`e` of the maximal atlas at `p` is symmetric at `e p`. -/
theorem isSymmSndFDerivAt_comp_symm_of_mem_maximalAtlas {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hpe : p ∈ e.source) :
    IsSymmSndFDerivAt ℝ (f ∘ e.symm) (e p) := by
  have hp' := (isManifoldNondegenerateCriticalPoint_modelWithCornersSelf_iff_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (m := 2) (by simp) he) hpe).1 hp
  exact hp'.contDiffAt.isSymmSndFDerivAt (by simp)

end TauCeti.IsManifoldNondegenerateCriticalPoint

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- The gradient-like inequality near `p` in a chart `e` of the maximal atlas: with `Y` the field
read in `e` and `f` read in `e`, there is `κ > 0` with
`κ * (‖Y u‖ ^ 2 + ‖df_u‖ ^ 2) ≤ df_u (Y u)` near `e p`. -/
private theorem IsGradientLikeAt.exists_pos_eventually_mul_norm_sq_add_norm_sq_le {p : M}
    (hX : IsGradientLikeAt f X p) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ e.source) {Y : E → E}
    (hY : Y = VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X) :
    ∃ κ > 0, ∀ᶠ u in 𝓝 (e p),
      κ * (‖Y u‖ ^ 2 + ‖fderiv ℝ (f ∘ e.symm) u‖ ^ 2) ≤ fderiv ℝ (f ∘ e.symm) u (Y u) := by
  obtain ⟨r₀, hr₀, c, hc, hball, h⟩ := hX.exists_mul_le_fderiv_comp_symm he hp
  refine ⟨c, hc, ?_⟩
  filter_upwards [Metric.ball_mem_nhds _ hr₀] with u hu
  -- The field in the chart is the image of `X (e.symm u)` by the differential of the chart.
  have hXY : Y u = mvfderiv 𝓘(ℝ, E) e (e.symm u) (X (e.symm u)) := by
    rw [hY]
    exact VectorField.mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas X
      (IsManifold.maximalAtlas_subset_of_le (by simp) he) (hball hu)
  rw [hXY]
  exact h u hu

/-- **The gradient-like inequality at second order, in a chart.** Let `X` be gradient-like for
`f` near a critical point `p` of `f` (`IsGradientLikeAt`), and let `e` be a chart of the maximal
atlas whose source contains `p`. Let `f ∘ e.symm` be `C²` at `e p`, with second derivative `B`
there, and let the field `Y` that `X` pulls back to in `e` have derivative `A` at `e p`. Then
there is `c > 0` with `c * (‖A v‖ ^ 2 + ‖B v‖ ^ 2) ≤ B v (A v)` for every `v`. -/
theorem exists_pos_mul_norm_sq_add_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas {p : M}
    (hX : IsGradientLikeAt f X p) (hp : p ∈ criticalPoints 𝓘(ℝ, E) f)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hpe : p ∈ e.source) (hf : ContDiffAt ℝ 2 (f ∘ e.symm) (e p)) {A : E →L[ℝ] E}
    (hA : HasFDerivAt (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X) A (e p)) :
    ∃ c > 0, ∀ v : E, c * (‖A v‖ ^ 2 + ‖fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e p) v‖ ^ 2) ≤
      fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e p) v (A v) := by
  have he₁ := IsManifold.maximalAtlas_subset_of_le (m := 1) (by simp) he
  -- At the critical point `p`, the inequality forces `X p = 0`, so the field read in `e`
  -- vanishes at `e p`.
  have hY₀ : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X (e p) = 0 := by
    rw [VectorField.mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas X he₁ (e.map_source hpe),
      e.left_inv hpe, hX.eq_zero_iff.2 hp, map_zero]
    -- The two zeros lie in `E` and in the tangent space at `e p`, which is `E`.
    rfl
  set Y : E → E := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X
  set B := fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e p)
  obtain ⟨κ, hκ, hev⟩ := hX.exists_pos_eventually_mul_norm_sq_add_norm_sq_le he hpe (Y := Y) rfl
  have hB : HasFDerivAt (fderiv ℝ (f ∘ e.symm)) B (e p) := hf.hasFDerivAt_fderiv le_rfl
  have hD₀ : fderiv ℝ (f ∘ e.symm) (e p) = 0 :=
    (mvfderiv_modelWithCornersSelf_eq_zero_iff_fderiv_comp_symm_eq_zero he₁ hpe).1
      (mem_criticalPoints.1 hp)
  exact ⟨κ, hκ, hB.mul_norm_sq_add_opNorm_sq_le_apply_apply_of_eventually hD₀ hA hY₀ hev⟩

/-- **The gradient-like inequality at second order.** Let `X` be gradient-like for `f` near a
critical point `p` of `f` (`IsGradientLikeAt`). Let `f` be `C²` in the chart
at `p`, with second derivative `B` there, and let `X` be differentiable at `p`, with linearization
`A`. Then there is `c' > 0` with `c' * (‖A v‖ ^ 2 + ‖B v‖ ^ 2) ≤ B v (A v)` for every `v`. This is
`exists_pos_mul_norm_sq_add_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas` for the chart at
`p`. -/
theorem exists_pos_mul_norm_sq_add_norm_sq_le_fderiv_fderiv {p : M}
    (hX : IsGradientLikeAt f X p) (hp : p ∈ criticalPoints 𝓘(ℝ, E) f)
    (hf : ContDiffAt ℝ 2 (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) (extChartAt 𝓘(ℝ, E) p p))
    (hXp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p)
    {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p) :
    ∃ c > 0, ∀ v : E, c * (‖A v‖ ^ 2 +
      ‖fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p) v‖ ^ 2) ≤
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p) v (A v) := by
  rw [extChartAt_model_symm_eq_chartAt_symm (𝕜 := ℝ),
    extChartAt_model_apply_eq_chartAt_apply (𝕜 := ℝ)] at hf ⊢
  exact exists_pos_mul_norm_sq_add_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas hX hp
    (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source E p) hf
    (hA ▸ hXp.hasFDerivAt_mpullback_chartAt_symm)

/-- **The gradient-like inequality at fourth order, along the kernel of the Hessian.** Let `X` be
gradient-like for `f` near a critical point `p` of `f` (`IsGradientLikeAt`), let `f` be
`C³` in the chart at `p`, with derivatives `B = D²F` and `D³F` there, and let `X` be `C²` at `p`,
with `Y` its expression in the chart. Let `B e = 0`. Then there is `c > 0` such that, for every
`w`, with `α = B w + D³F e e / 2` and `β = DY w + D²Y e e / 2`,
`c * (‖β‖ ^ 2 + ‖α‖ ^ 2) ≤ α β`. This is the inequality read along the parabolas
`t ↦ t • e + t ^ 2 • w` of the chart, at order `t ^ 4`. -/
theorem exists_pos_mul_norm_sq_add_sq_le_of_fderiv_fderiv_apply_eq_zero {p : M}
    (hX : IsGradientLikeAt f X p) (hp : p ∈ criticalPoints 𝓘(ℝ, E) f)
    (hf : ContDiffAt ℝ 3 (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) (extChartAt 𝓘(ℝ, E) p p))
    (hXp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p) {e : E}
    (he : fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p) e = 0) :
    ∃ c > 0, ∀ w : E,
      c * (‖fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm X)
            (extChartAt 𝓘(ℝ, E) p p) w + (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ
            (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm X))
            (extChartAt 𝓘(ℝ, E) p p) e e‖ ^ 2 +
        ‖fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p) w +
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)))
            (extChartAt 𝓘(ℝ, E) p p) e e‖ ^ 2) ≤
      (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p) w +
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)))
            (extChartAt 𝓘(ℝ, E) p p) e e)
        (fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm X)
            (extChartAt 𝓘(ℝ, E) p p) w + (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ
            (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm X))
            (extChartAt 𝓘(ℝ, E) p p) e e) := by
  have hX₀ : X p = 0 := hX.eq_zero_iff.2 hp
  set φ := extChartAt 𝓘(ℝ, E) p
  set Y : E → E := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm X
  obtain ⟨κ, hκ, hev⟩ := hX.exists_pos_eventually_mul_norm_sq_add_norm_sq_le
    (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source E p) (Y := Y)
    (by
      simp only [Y, φ, extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]
      -- The two sides differ only in the instances on the tangent spaces, which are those of `E`.
      rfl)
  rw [← extChartAt_model_symm_eq_chartAt_symm (𝕜 := ℝ),
    ← extChartAt_model_apply_eq_chartAt_apply (𝕜 := ℝ)] at hev
  have hXd := hXp.mdifferentiableAt (by norm_num)
  have hY : ContDiffAt ℝ 2 Y (φ p) := hXp.contDiffAt_mpullback_extChartAt_symm
  have hY₀ : Y (φ p) = 0 := (VectorField.mpullback_extChartAt_symm_self X p).trans hX₀
  have hD₀ : fderiv ℝ (f ∘ φ.symm) (φ p) = 0 :=
    fderiv_comp_extChartAt_symm_eq_zero_of_mem_criticalPoints hp
  -- The linearization of `X` vanishes on `e`: at second order, it has the kernel of `B`.
  have hYe : fderiv ℝ Y (φ p) e = 0 := by
    set A : E →L[ℝ] E := sectionLinearization (F := E) 𝓘(ℝ, E) id X p
    obtain ⟨c₂, hc₂, h₂⟩ := exists_pos_mul_norm_sq_add_norm_sq_le_fderiv_fderiv hX hp
      (hf.of_le (by norm_num)) hXd (A := A) rfl
    have hA : HasFDerivAt Y A (φ p) := hXd.hasFDerivAt_mpullback_extChartAt_symm
    rw [hA.fderiv]
    exact (ContinuousLinearMap.ker_eq_ker_of_mul_norm_sq_add_norm_sq_le hc₂ h₂).le he
  exact ⟨κ, hκ, (hf.fderiv_right (m := 2) (by norm_num))
    |>.mul_norm_sq_add_opNorm_sq_le_of_eventually_of_fderiv_apply_eq_zero hD₀ he
      hY hY₀ hYe hev⟩

/-- **The gradient-like inequality at second order, in a chart.** Let `X` be gradient-like for
`f` near a nondegenerate critical point `p` of `f` (`IsGradientLikeAt`), and let `e` be a chart
of the maximal atlas whose source contains `p`. Let the field that `X` pulls back to in `e` have
derivative `A` at `e p`. Then there is `c > 0` with
`c * ‖v‖ ^ 2 ≤ D²(f ∘ e.symm)(e p) v (A v)` for every `v`. -/
theorem IsGradientLikeAt.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas {p : M}
    (hX : IsGradientLikeAt f X p) (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hpe : p ∈ e.source) {A : E →L[ℝ] E}
    (hA : HasFDerivAt (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X) A (e p)) :
    ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e p) v (A v) := by
  -- In `e`, `p` is a nondegenerate critical point of `f ∘ e.symm`.
  have hp' := (isManifoldNondegenerateCriticalPoint_modelWithCornersSelf_iff_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (m := 2) (by simp) he) hpe).1 hp
  set B := fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e p)
  obtain ⟨κ, hκ, hκB⟩ := exists_pos_mul_norm_sq_add_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas
    hX hp.mem_criticalPoints he hpe hp'.contDiffAt hA
  obtain ⟨L, hL⟩ := hp'.isInvertible
  replace hL : (L : E →L[ℝ] E →L[ℝ] ℝ) = B := hL
  refine ⟨κ / (‖(L.symm : (E →L[ℝ] ℝ) →L[ℝ] E)‖ + 1) ^ 2, by positivity, fun v ↦ ?_⟩
  -- Move the coercivity of `w ↦ w (A (L.symm w))` back along `L`.
  refine le_of_le_of_eq (L.mul_norm_sq_le_comp (q := fun w ↦ w (A (L.symm w))) hκ.le
    (fun w ↦ ?_) v) ?_
  · have h : κ * (‖A (L.symm w)‖ ^ 2 + ‖B (L.symm w)‖ ^ 2) ≤ B (L.symm w) (A (L.symm w)) :=
      hκB (L.symm w)
    rw [← hL, ContinuousLinearEquiv.coe_coe, L.apply_symm_apply] at h
    nlinarith [sq_nonneg ‖A (L.symm w)‖]
  · rw [L.symm_apply_apply, ← hL, ContinuousLinearEquiv.coe_coe]

/-- **The gradient-like inequality at second order, for the second derivative.** Let `X` be
gradient-like for `f`, let `p` be a nondegenerate critical point of `f`, and let `X` be
differentiable at `p`, with linearization `A`. Then there is `c > 0` with `c * ‖v‖ ^ 2 ≤ H v (A v)`
for every `v`, where `H` is the critical Hessian of `f` at `p`, that is
`D²(f ∘ φ⁻¹)(φ p)` for the extended chart `φ` at `p`. This is
`IsGradientLikeAt.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas`, applied to
`hX.isGradientLikeAt p` and the chart at `p`. -/
theorem IsGradientLike.exists_pos_mul_norm_sq_le_criticalHessian (hX : IsGradientLike f X)
    {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hXp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p)
    {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p) :
    ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤
      criticalHessian 𝓘(ℝ, E) f p v (A v) := by
  rw [criticalHessian_def, extChartAt_model_symm_eq_chartAt_symm (𝕜 := ℝ),
    extChartAt_model_apply_eq_chartAt_apply (𝕜 := ℝ)]
  exact (hX.isGradientLikeAt p).exists_pos_mul_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas hp
    (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source E p)
    (hA ▸ hXp.hasFDerivAt_mpullback_chartAt_symm)

/-- **The gradient-like inequality at second order.** Let `X` be gradient-like for `f`, let `p` be
a nondegenerate critical point of `f`, and let `X` be differentiable at `p`. Write `H` for the
bilinear form of the Hessian of `f` read in the chart at `p`, and `A` for the linearization of `X`
at `p`. Then there is `c > 0` with `c * ‖v‖ ^ 2 ≤ H v (A v)` for every `v`. -/
theorem IsGradientLike.exists_pos_mul_norm_sq_le_hessian (hX : IsGradientLike f X) {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hXp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p) :
    ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤
      QuadraticMap.associated (hessianQuadraticForm (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
        (extChartAt 𝓘(ℝ, E) p p)) v (sectionLinearization (F := E) 𝓘(ℝ, E) id X p v) := by
  obtain ⟨c, hc, h⟩ := hX.exists_pos_mul_norm_sq_le_criticalHessian hp hXp rfl
  rw [criticalHessian_def] at h
  rw [associated_hessianQuadraticForm
    ((isManifoldNondegenerateCriticalPoint_iff _).1 hp).contDiffAt]
  exact ⟨c, hc, fun v ↦ (h v).trans_eq (ContinuousLinearMap.toBilinForm_apply _ _ _).symm⟩


/-! ### The exponential dichotomy and the Morse index -/

/-- **Exponential dichotomy at a nondegenerate critical point.** Let `X` be gradient-like for `f`,
let `p` be a nondegenerate critical point of `f`, let `X` be differentiable at `p`, and let `A` be
the linearization of `X` at `p`. Then the flow of `A` has an exponential dichotomy: a projection
`P` commuting with `A`, and `K, α > 0`, such that `exp (t • A)` contracts the range of `P` at rate
`α` forward in time, and the kernel of `P` at rate `α` backward in time. -/
theorem IsGradientLike.exists_projection_exponential_bounds (hX : IsGradientLike f X) {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hXp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p)
    {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p) :
    ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧ Commute A P ∧ ∃ K α : ℝ≥0, 0 < K ∧ 0 < α ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) := by
  obtain ⟨c, hc, hcB⟩ := hX.exists_pos_mul_norm_sq_le_criticalHessian hp hXp hA
  rw [criticalHessian_def] at hcB
  have hB := hp.isSymmSndFDerivAt_comp_extChartAt_symm
  exact ContinuousLinearMap.exists_projection_exponential_bounds_of_le_apply hB hc hcB

/-- **The stable dimension of the linearization is the Morse index, in a chart.** Let `X` be
gradient-like for `f` near a nondegenerate critical point `p` of `f` (`IsGradientLikeAt`), and
let `e` be a chart of the maximal atlas whose source contains `p`. Let the field that `X` pulls
back to in `e` have derivative `A` at `e p`. Then the stable subspace of `A` has dimension the
Morse index of `f` at `p`. -/
theorem IsGradientLikeAt.finrank_stableSubspace_eq_manifoldMorseIndex_of_mem_maximalAtlas {p : M}
    (hX : IsGradientLikeAt f X p) (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hpe : p ∈ e.source) {A : E →L[ℝ] E}
    (hA : HasFDerivAt (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X) A (e p)) :
    finrank ℝ A.stableSubspace = manifoldMorseIndex 𝓘(ℝ, E) f p := by
  have he₂ := IsManifold.maximalAtlas_subset_of_le (m := 2) (by simp) he
  obtain ⟨c, hc, hcB⟩ := hX.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas hp he hpe hA
  have hB := hp.isSymmSndFDerivAt_comp_symm_of_mem_maximalAtlas he hpe
  rw [manifoldMorseIndex_modelWithCornersSelf_eq_morseIndex_of_mem_maximalAtlas he₂ hpe
      hp.contMDiffAt (mem_criticalPoints.1 hp.mem_criticalPoints), morseIndex_def,
    hessianQuadraticForm_def,
    ContinuousLinearMap.sigNeg_toQuadraticMap_eq_finrank_stableSubspace hB
      (fun _ ↦ ContinuousLinearMap.apply_apply_pos_of_mul_norm_sq_le hB hc hcB)]

/-- **The stable dimension of the linearization is the Morse index.** Let `X` be gradient-like
for `f`, let `p` be a nondegenerate critical point of `f`, let `X` be differentiable at `p`, and
let `A` be the linearization of `X` at `p`. Then the stable subspace of `A` has dimension the Morse
index of `f` at `p`. This is
`IsGradientLikeAt.finrank_stableSubspace_eq_manifoldMorseIndex_of_mem_maximalAtlas`, applied to
`hX.isGradientLikeAt p` and the chart at `p`. -/
theorem IsGradientLike.finrank_stableSubspace_eq_manifoldMorseIndex (hX : IsGradientLike f X)
    {p : M} (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hXp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p)
    {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p) :
    finrank ℝ A.stableSubspace = manifoldMorseIndex 𝓘(ℝ, E) f p := by
  exact (hX.isGradientLikeAt p).finrank_stableSubspace_eq_manifoldMorseIndex_of_mem_maximalAtlas
    hp (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source E p)
    (hA ▸ hXp.hasFDerivAt_mpullback_chartAt_symm)

/-- **The Morse index from an exponential dichotomy.** Let `X` be gradient-like for `f`, let `p` be
a nondegenerate critical point of `f`, let `X` be differentiable at `p`, and let `A` be the
linearization of `X` at `p`. For every exponential dichotomy `P` of `A`, as in
`IsGradientLike.exists_projection_exponential_bounds`, the range of `P` has dimension the
Morse index of `f` at `p`. -/
theorem IsGradientLike.finrank_range_eq_manifoldMorseIndex (hX : IsGradientLike f X) {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hXp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p)
    {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    finrank ℝ P.range = manifoldMorseIndex 𝓘(ℝ, E) f p := by
  rw [ContinuousLinearMap.range_eq_stableSubspace_of_exponential_bounds
    (NNReal.coe_pos.2 hα) hP hAP hs hu,
    hX.finrank_stableSubspace_eq_manifoldMorseIndex hp hXp hA]

/-- **Euclidean coordinates on the stable subspace.** Let `X` be gradient-like for `f`, let `p`
be a nondegenerate critical point of `f` of Morse index `m`, let `X` be differentiable at `p`,
and let `A` be the linearization of `X` at `p`. Write `H` for the critical Hessian of `f` at `p`,
the second derivative of `f` read in the chart at `p`, which is negative definite on the stable
subspace of `A`. Then some
continuous linear equivalence `L` from `EuclideanSpace ℝ (Fin m)` onto the stable subspace
satisfies `-H (L u) (L u) = ‖u‖ ^ 2` for every `u`. -/
theorem IsGradientLike.exists_continuousLinearEquiv_stableSubspace
    (hX : IsGradientLike f X) {p : M} (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hXp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p)
    {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p) {m : ℕ}
    (hm : manifoldMorseIndex 𝓘(ℝ, E) f p = m) :
    ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] A.stableSubspace, ∀ u,
      -criticalHessian 𝓘(ℝ, E) f p (L u : E) (L u : E) = ‖u‖ ^ 2 := by
  rw [criticalHessian_def]
  obtain ⟨c, hc, hcB⟩ := hX.exists_pos_mul_norm_sq_le_criticalHessian hp hXp hA
  rw [criticalHessian_def] at hcB
  have hB := hp.isSymmSndFDerivAt_comp_extChartAt_symm
  set H := fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p)
  set Q : QuadraticForm ℝ A.stableSubspace :=
    -(H.toBilinForm.toQuadraticMap.comp A.stableSubspace.subtype)
  have hQ (v : A.stableSubspace) : Q v = -H v v := by
    simp [Q, LinearMap.BilinMap.toQuadraticMap_apply]
  have hQpos : Q.PosDef := fun v hv ↦ by
    rw [hQ, neg_pos]
    exact ContinuousLinearMap.apply_self_neg_of_mem_stableSubspace hB
      (fun _ ↦ ContinuousLinearMap.apply_apply_pos_of_mul_norm_sq_le hB hc hcB) v.property
      (by simpa using hv)
  obtain ⟨L, hL⟩ := hQpos.exists_continuousLinearEquiv_euclideanSpace
    ((hX.finrank_stableSubspace_eq_manifoldMorseIndex hp hXp hA).trans hm)
  exact ⟨L, fun u ↦ (hQ _).symm.trans (hL u)⟩

/-! ### A field is gradient-like when the Hessian is a Lyapunov form of its linearization -/

/-- **A Lyapunov form at second order makes a field gradient-like, on a normed space.** On a
finite-dimensional real normed space, let `p` be a critical point of `f`, where the derivative of
`f` has derivative `B`, and let `Y` vanish at `p` with derivative `A` there. If
`c * ‖v‖ ^ 2 ≤ B v (A v)` for some `c > 0` and every `v`, then `Y` is gradient-like for `f` near
`p`. -/
theorem isGradientLikeAt_of_hasFDerivAt_of_le_apply {f : E → ℝ} {Y : E → E} {p : E}
    {A : E →L[ℝ] E} {B : E →L[ℝ] E →L[ℝ] ℝ} (hf : HasFDerivAt (fderiv ℝ f) B p)
    (hfp : fderiv ℝ f p = 0) (hY : HasFDerivAt Y A p) (hYp : Y p = 0) {c : ℝ} (hc : 0 < c)
    (hcB : ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v)) :
    IsGradientLikeAt f (fun x ↦ Y x : (x : E) → TangentSpace 𝓘(ℝ, E) x) p := by
  obtain ⟨K, hK, h⟩ := hf.exists_pos_eventually_mul_norm_sq_add_norm_sq_le_apply hfp hY hYp hc hcB
  exact isGradientLikeAt_of_eventually_mul_le hK h

/-- **A linear field is gradient-like near a critical point whose Hessian is a Lyapunov form of
it, on a normed space.** On a finite-dimensional real normed space, let `p` be a critical point of
`f`, where the derivative of `f` has derivative `B`. If `c * ‖v‖ ^ 2 ≤ B v (A v)` for some
`c > 0` and every `v`, then the linear field `x ↦ A (x - p)` is gradient-like for `f` near
`p`. -/
theorem isGradientLikeAt_apply_sub_of_le_apply {f : E → ℝ} {p : E} {A : E →L[ℝ] E}
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hf : HasFDerivAt (fderiv ℝ f) B p) (hfp : fderiv ℝ f p = 0) {c : ℝ}
    (hc : 0 < c) (hcB : ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v)) :
    IsGradientLikeAt f (fun x ↦ A (x - p) : (x : E) → TangentSpace 𝓘(ℝ, E) x) p :=
  isGradientLikeAt_of_hasFDerivAt_of_le_apply hf hfp
    (by simpa only [map_sub] using A.hasFDerivAt.sub_const (A p)) (by simp) hc hcB

/-- **A linear field is gradient-like for the quadratic model of a Lyapunov form, on a normed
space.** On a finite-dimensional real normed space, let `B` be a symmetric continuous bilinear
form with `c * ‖v‖ ^ 2 ≤ B v (A v)` for some `c > 0` and every `v`. Then for every `a` and `p`,
the linear field `x ↦ A (x - p)` is gradient-like near `p` for `x ↦ a + B (x - p) (x - p) / 2`,
the function with critical point `p`, value `a` there, and second derivative `B`. -/
theorem isGradientLikeAt_add_apply_sub_apply_sub_div_two {A : E →L[ℝ] E}
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u) {c : ℝ} (hc : 0 < c)
    (hcB : ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v)) (a : ℝ) (p : E) :
    IsGradientLikeAt (fun x ↦ a + B (x - p) (x - p) / 2)
      (fun x ↦ A (x - p) : (x : E) → TangentSpace 𝓘(ℝ, E) x) p := by
  have hD : fderiv ℝ (fun x ↦ a + B (x - p) (x - p) / 2) = fun y ↦ B (y - p) :=
    funext fun y ↦ by rw [fderiv_const_add, B.fderiv_apply_sub_apply_sub_div_two hB]
  refine isGradientLikeAt_apply_sub_of_le_apply ?_ (by rw [hD]; simp) hc hcB
  rw [hD]
  simpa only [map_sub] using B.hasFDerivAt.sub_const (B p)

variable [T2Space M] [SigmaCompactSpace M]

/-- **A Lyapunov form at second order makes a field gradient-like.** On a σ-compact Hausdorff
manifold, let `e` be a chart of the maximal atlas whose source contains `p`, and read `f` and `X`
in `e`, as `f ∘ e.symm` and the field `Y` that `X` pulls back to. Let the derivative of
`f ∘ e.symm` vanish at `e p` and have derivative `B` there, let `X p = 0`, and let `Y` have
derivative `A` at `e p`. If `c * ‖v‖ ^ 2 ≤ B v (A v)` for some `c > 0` and every `v`, then `X` is
gradient-like for `f` near `p`. -/
theorem isGradientLikeAt_of_hasFDerivAt_mpullback_of_le_apply {p : M}
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hp : p ∈ e.source) {A : E →L[ℝ] E} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hf : HasFDerivAt (fderiv ℝ (f ∘ e.symm)) B (e p)) (hfp : fderiv ℝ (f ∘ e.symm) (e p) = 0)
    (hX : HasFDerivAt (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X) A (e p))
    (hXp : X p = 0) {c : ℝ} (hc : 0 < c) (hcB : ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v)) :
    IsGradientLikeAt f X p := by
  set Y := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X
  -- The field in the chart is the image of `X (e.symm z)` by the differential of the chart.
  have hY (z : E) (hz : z ∈ e.target) : Y z = mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z)) :=
    VectorField.mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas X
      (IsManifold.maximalAtlas_subset_of_le (by simp) he) hz
  have hY₀ : Y (e p) = 0 := by
    rw [hY _ (e.map_source hp), e.left_inv hp, hXp, map_zero]
    -- The two zeros lie in `E` and in the tangent space at `e p`, which is `E`.
    rfl
  obtain ⟨K, hK, h⟩ := hf.exists_pos_eventually_mul_norm_sq_add_norm_sq_le_apply hfp hX hY₀ hc hcB
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (h.and (e.open_target.mem_nhds (e.map_source hp)))
  refine isGradientLikeAt_of_mul_le_fderiv_comp_symm he hp hr hK fun u hu ↦ ?_
  obtain ⟨hu, hu'⟩ := hball u hu
  rw [← hY u hu']
  exact hu

/-- **A linear field read in a chart is gradient-like near a critical point whose Hessian is a
Lyapunov form of it.** On a σ-compact Hausdorff manifold, let `e` be a chart of the maximal atlas
whose source contains `p`. Let the derivative of `f ∘ e.symm` vanish at `e p` and have derivative
`B` there, and let `X` read in `e` as the linear field `z ↦ A (z - e p)` near `e p`. If
`c * ‖v‖ ^ 2 ≤ B v (A v)` for some `c > 0` and every `v`, then `X` is gradient-like for `f` near
`p`. -/
theorem isGradientLikeAt_of_mpullback_eventuallyEq_apply_sub {p : M}
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hp : p ∈ e.source) {A : E →L[ℝ] E} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hf : HasFDerivAt (fderiv ℝ (f ∘ e.symm)) B (e p)) (hfp : fderiv ℝ (f ∘ e.symm) (e p) = 0)
    (hX : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X =ᶠ[𝓝 (e p)] fun z ↦ A (z - e p))
    {c : ℝ} (hc : 0 < c) (hcB : ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v)) :
    IsGradientLikeAt f X p := by
  have hA : HasFDerivAt (fun z ↦ A (z - e p)) A (e p) := by
    simpa only [map_sub] using A.hasFDerivAt.sub_const (A (e p))
  refine isGradientLikeAt_of_hasFDerivAt_mpullback_of_le_apply he hp hf hfp
    (hA.congr_of_eventuallyEq hX) ?_ hc hcB
  -- `X p` is sent to `A (e p - e p) = 0` by the differential of `e` at `p`, which is injective.
  have he₁ := IsManifold.maximalAtlas_subset_of_le (m := 1) (by simp) he
  have h := VectorField.mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas X he₁ (e.map_source hp)
  rw [hX.eq_of_nhds, sub_self, map_zero, e.left_inv hp] at h
  refine (TauCeti.mdifferentiable_of_mem_maximalAtlas he₁).mfderiv_injective hp ?_
  rw [map_zero, ← mvfderiv_eq_mfderiv_apply]
  -- `h` has its zero in `E`, the goal in the tangent space at `p`, which is `E`.
  exact h.symm

/-- **A linear field read in a chart is gradient-like for the quadratic model of a Lyapunov
form.** On a σ-compact Hausdorff manifold, let `e` be a chart of the maximal atlas whose source
contains `p`, let `B` be a symmetric continuous bilinear form with `c * ‖v‖ ^ 2 ≤ B v (A v)` for
some `c > 0` and every `v`, and let `X` read in `e` as the linear field `z ↦ A (z - e p)` near
`e p`. Then `X` is gradient-like near `p` for `x ↦ a + B (e x - e p) (e x - e p) / 2`, for every
`a`. -/
theorem isGradientLikeAt_add_apply_sub_apply_sub_div_two_of_mpullback_eventuallyEq {p : M}
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hp : p ∈ e.source) {A : E →L[ℝ] E} {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    (hX : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X =ᶠ[𝓝 (e p)] fun z ↦ A (z - e p))
    {c : ℝ} (hc : 0 < c) (hcB : ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v)) (a : ℝ) :
    IsGradientLikeAt (fun x ↦ a + B (e x - e p) (e x - e p) / 2) X p := by
  set q : E → ℝ := fun z ↦ a + B (z - e p) (z - e p) / 2
  -- In the chart, the function is the quadratic model `q` near `e p`.
  have hq : (fun x ↦ a + B (e x - e p) (e x - e p) / 2) ∘ e.symm =ᶠ[𝓝 (e p)] q := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with z hz
    simp only [Function.comp_apply, q, e.right_inv hz]
  have hD : fderiv ℝ q = fun y ↦ B (y - e p) :=
    funext fun y ↦ by rw [fderiv_const_add, B.fderiv_apply_sub_apply_sub_div_two hB]
  have hB' : HasFDerivAt (fun y ↦ B (y - e p)) B (e p) := by
    simpa only [map_sub] using B.hasFDerivAt.sub_const (B (e p))
  refine isGradientLikeAt_of_mpullback_eventuallyEq_apply_sub he hp
    ((hD ▸ hB').congr_of_eventuallyEq hq.fderiv) ?_ hX hc hcB
  rw [hq.fderiv_eq, hD]
  simp

end SymplecticGeometry

/-! ### The negative gradient of a function at a nondegenerate critical point -/

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {p : M}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))

/-- **The chart derivative of the negative gradient read on tangent vectors.** For a smooth
Riemannian metric `g`, let `A` be the chart derivative at `p` of the negative gradient of `f`.
Then the chart derivative of the gradient of `-f` at `p`, applied to a vector `u` of `E` read as a
tangent vector at `p`, is `A u` read as a tangent vector at `p`. -/
theorem vectorFieldChartDerivative_mgradient_neg_apply {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    (u : E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (vectorFieldChartDerivative 𝓘(ℝ, E) (mgradient 𝓘(ℝ, E) (-f)) p
      ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm u) : TangentSpace 𝓘(ℝ, E) p) =
      (tangentSpaceCastModel 𝓘(ℝ, E) p).symm (A u) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [mgradient_neg', ← hA, ContinuousLinearMap.coe_coe]
  -- Tau Ceti applies the chart derivative, a map of `E`, to a tangent vector and reads its value
  -- as a tangent vector: `tangentSpaceCastModel_symm_apply` says that both readings are `ι`.
  rw [tangentSpaceCastModel_symm_apply, tangentSpaceCastModel_symm_apply]

/-- **The chart derivative of the negative gradient is symmetric for the metric.** For a smooth
Riemannian metric `g`, let `p` be a critical point of a function `f` that is `C²` at `p`, and let
`A` be the chart derivative at `p` of the negative gradient of `f`. Then `A` is symmetric for the
inner product of `g` at `p`, on `E` read as the tangent space at `p` through
`ι := (tangentSpaceCastModel 𝓘(ℝ, E) p).symm`: `g_p (ι (A u), ι v) = g_p (ι u, ι (A v))`. -/
theorem inner_apply_comm_neg_mgradient (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f p)
    (hcrit : mvfderiv 𝓘(ℝ, E) f p = 0) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    (u v : E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    inner ℝ ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm (A u))
        ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm v) =
      inner ℝ ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm u)
        ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm (A v)) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := 1)
    (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  -- `A` is the chart derivative of the gradient of `-f`, which is symmetric for `g_p` (Tau Ceti).
  have hcrit' : mvfderiv 𝓘(ℝ, E) (-f) p = 0 := by
    rw [mvfderiv_neg, hcrit, neg_zero]
  have h := inner_vectorFieldChartDerivative_mgradient_comm (f := -f)
    (mdifferentiableAt_mgradient hf.neg) hf.neg hcrit' ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm u)
    ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm v)
  rw [vectorFieldChartDerivative_mgradient_neg_apply g hA,
    vectorFieldChartDerivative_mgradient_neg_apply g hA] at h
  rw [real_inner_comm]
  exact h

/-- **The chart derivative of the negative gradient is minus the Hessian for the metric.** For a
smooth Riemannian metric `g`, let `p` be a critical point of a function `f` that is `C²` at `p`,
and `A` the chart derivative at `p` of `-∇f`. Then, on `E` read as the tangent space at `p`
through `ι := (tangentSpaceCastModel 𝓘(ℝ, E) p).symm`, `g_p (ι v, ι (A u))` is minus the critical
Hessian of `f` at `p`, evaluated at `(u, v)`. -/
theorem inner_apply_neg_mgradient_eq_neg_criticalHessian (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f p)
    (hcrit : mvfderiv 𝓘(ℝ, E) f p = 0) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    (u v : E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    inner ℝ ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm v)
        ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm (A u)) =
      -criticalHessian 𝓘(ℝ, E) f p u v := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := 1)
    (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  -- `A` is the chart derivative of the gradient of `-f`, which raises the Hessian of `-f`.
  have hcrit' : mvfderiv 𝓘(ℝ, E) (-f) p = 0 := by
    rw [mvfderiv_neg, hcrit, neg_zero]
  have h := inner_vectorFieldChartDerivative_mgradient (f := -f)
    (mdifferentiableAt_mgradient hf.neg) hf.neg hcrit' ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm u)
    ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm v)
  rw [criticalHessian_neg, vectorFieldChartDerivative_mgradient_neg_apply g hA,
    neg_apply, neg_apply, criticalHessian_apply_eq_fderiv_fderiv,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
  rw [criticalHessian_def]
  -- The two sides differ only in reading `E` as the tangent space at `p`.
  exact h

/-- **Passing from `f` and `P` to `-f` and `1 - P`.** Let `A` be the chart derivative at `p` of
`-∇f`, and `P` an idempotent commuting with `A` that gives an exponential dichotomy of `A`. Then
the chart derivative at `p` of `-∇(-f)` is `-A`, and `1 - P` is an idempotent commuting with `-A`
that gives an exponential dichotomy of `-A`, with the same constants. Since the flow of `-∇(-f)`
is that of `-∇f` reversed (`SymplecticGeometry.negGradientFlow_neg`), this turns results on the
stable set of `p` into results on its unstable set. -/
theorem vectorFieldChartDerivative_neg_mgradient_neg_and_one_sub {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩;
      ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) (-f)) p) ∧
    IsIdempotentElem (1 - P) ∧ Commute (-A) (1 - P) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • -A) ((1 - P) v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
    (∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • -A) (v - (1 - P) v)‖ ≤ K * Real.exp (α * t) * ‖v‖) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine ⟨?_, ContinuousLinearMap.exponential_bounds_neg_one_sub hP hAP hs hu⟩
  rw [mgradient_neg', vectorFieldChartDerivative_neg, ← hA, ContinuousLinearMap.toLinearMap_neg]

end SymplecticGeometry

namespace TauCeti.IsManifoldNondegenerateCriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {p : M}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))

/-- **The negative gradient is a gradient-like field for `-f`.** For a smooth Riemannian metric
`g`, let `f` be `C²` at `p`, and let `A` be the chart derivative at `p` of the negative gradient
of `f`. Then there is a field `X`, gradient-like for `-f` and differentiable at `p`, whose
linearization at `p` is `A`: the gradient of `-f`. This is how the results on gradient-like fields
at a nondegenerate critical point apply to `-grad f`. -/
theorem _root_.ContMDiffAt.exists_isGradientLike_neg_of_neg_mgradient
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p) :
    ∃ X : (x : M) → TangentSpace 𝓘(ℝ, E) x, SymplecticGeometry.IsGradientLike (-f) X ∧
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p ∧
      A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine ⟨mgradient 𝓘(ℝ, E) (-f), SymplecticGeometry.isGradientLike_mgradient g (-f),
    mdifferentiableAt_mgradient hf.neg, ContinuousLinearMap.coe_injective ?_⟩
  rw [hA, sectionLinearization_eq_vectorFieldChartDerivative, SymplecticGeometry.mgradient_neg']

/-- **The negative gradient is hyperbolic at a nondegenerate critical point.** For a smooth
Riemannian metric `g`, let `p` be a nondegenerate critical point of `f`, and let `A` be the chart
derivative at `p` of the negative gradient `-grad f` of `g`. Then `A` has an exponential
dichotomy: a projection `P` commuting with `A`, and `K, α > 0`, such that `exp (t • A)` contracts
the range of `P` at rate `α` forward in time, and the kernel of `P` at rate `α` backward in time.
These are the hypotheses on `A` and `P` of Tau Ceti's stable manifold theorems at a zero of a
vector field. -/
theorem exists_projection_exponential_bounds_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p) :
    ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧ Commute A P ∧ ∃ K α : ℝ≥0, 0 < K ∧ 0 < α ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) := by
  obtain ⟨X, hX, hXp, hA'⟩ := hp.contMDiffAt.exists_isGradientLike_neg_of_neg_mgradient g hA
  exact hX.exists_projection_exponential_bounds hp.neg hXp hA'

/-- **The stable dimension of the negative gradient is the Morse coindex.** For a smooth
Riemannian metric `g`, let `p` be a nondegenerate critical point of `f`, and let `A` be the chart
derivative at `p` of the negative gradient of `f`. For every exponential dichotomy `P` of `A`, as
in `exists_projection_exponential_bounds_neg_mgradient`, the range of `P` has dimension
`finrank ℝ E` minus the Morse index of `f` at `p`. -/
theorem finrank_range_eq_finrank_sub_manifoldMorseIndex_of_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    finrank ℝ P.range = finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f p := by
  obtain ⟨X, hX, hXp, hA'⟩ := hp.contMDiffAt.exists_isGradientLike_neg_of_neg_mgradient g hA
  rw [hX.finrank_range_eq_manifoldMorseIndex hp.neg hXp hA' hP hAP hα hs hu,
    ← hp.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank, Nat.add_sub_cancel]

/-- **The unstable dimension of the negative gradient is the Morse index.** For a smooth
Riemannian metric `g`, let `p` be a nondegenerate critical point of `f`, and let `A` be the chart
derivative at `p` of the negative gradient of `f`. For every exponential dichotomy `P` of `A`, as
in `exists_projection_exponential_bounds_neg_mgradient`, the kernel of `P` has dimension the
Morse index of `f` at `p`. -/
theorem finrank_ker_eq_manifoldMorseIndex_of_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    finrank ℝ P.ker = manifoldMorseIndex 𝓘(ℝ, E) f p := by
  have h := LinearMap.finrank_range_add_finrank_ker (P : E →ₗ[ℝ] E)
  have hr :=
    finrank_range_eq_finrank_sub_manifoldMorseIndex_of_neg_mgradient g hp hA hP hAP hα hs hu
  have hle := hp.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  omega

/-- **The unstable dimension of the negative gradient is the Morse index**, as the range of
`1 - P`. Under the hypotheses of `finrank_ker_eq_manifoldMorseIndex_of_neg_mgradient`, the range
of `1 - P` has dimension the Morse index of `f` at `p`. -/
theorem finrank_range_one_sub_eq_manifoldMorseIndex_of_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    finrank ℝ (LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) =
      manifoldMorseIndex 𝓘(ℝ, E) f p := by
  rw [← ContinuousLinearMap.IsIdempotentElem.ker_eq_range_one_sub hP]
  exact finrank_ker_eq_manifoldMorseIndex_of_neg_mgradient g hp hA hP hAP hα hs hu

/-- **The Hessian is positive definite on the stable subspace of the negative gradient.** For a
smooth Riemannian metric `g`, let `p` be a nondegenerate critical point of `f`, `A` the chart
derivative at `p` of `-grad f`, and `P` a projection giving an exponential dichotomy of `A`. Then
the critical Hessian `H` of `f` at `p` is positive definite on the range of `P`:
`c * ‖P v‖ ^ 2 ≤ H (P v) (P v)` for some `c > 0` and every `v`. The Hessian
of `-f` is a Lyapunov form of `A`, so it is negative definite on the stable subspace
(`ContinuousLinearMap.apply_self_neg_of_mem_stableSubspace`). -/
theorem exists_pos_mul_norm_sq_le_criticalHessian_of_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    ∃ c > 0, ∀ v : E, c * ‖P v‖ ^ 2 ≤
      criticalHessian 𝓘(ℝ, E) f p (P v) (P v) := by
  obtain ⟨X, hX, hXp, hA'⟩ := hp.contMDiffAt.exists_isGradientLike_neg_of_neg_mgradient g hA
  obtain ⟨c, hc, hcB⟩ := hX.exists_pos_mul_norm_sq_le_criticalHessian hp.neg hXp hA'
  rw [criticalHessian_def] at hcB
  set e := extChartAt 𝓘(ℝ, E) p
  set H := fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e p)
  -- `-H` is a Lyapunov form of `A`, so `H` is positive definite on its stable subspace.
  set V := LinearMap.range (P : E →ₗ[ℝ] E)
  have hpos (v : E) (hvV : v ∈ V) (hv : v ≠ 0) : 0 < H v v := by
    have hvs : v ∈ A.stableSubspace := by
      rwa [← ContinuousLinearMap.range_eq_stableSubspace_of_exponential_bounds
        (NNReal.coe_pos.2 hα) hP hAP hs hu]
    have h := ContinuousLinearMap.apply_self_neg_of_mem_stableSubspace
      hp.neg.isSymmSndFDerivAt_comp_extChartAt_symm
      (fun _ ↦ ContinuousLinearMap.apply_apply_pos_of_mul_norm_sq_le
        hp.neg.isSymmSndFDerivAt_comp_extChartAt_symm hc hcB) hvs hv
    rw [Pi.neg_comp, fderiv_fderiv_neg] at h
    simpa [H, e] using h
  obtain ⟨c', hc', hc'H⟩ := H.exists_pos_forall_mem_mul_norm_sq_le hpos
  refine ⟨c', hc', fun v ↦ ?_⟩
  have h : c' * ‖P v‖ ^ 2 ≤ H (P v) (P v) := by
    simpa using hc'H _ (LinearMap.mem_range_self _ v)
  rw [criticalHessian_def]
  -- The two sides differ only in reading `E` as the tangent space at `p`.
  exact h

/-- **The Hessian is negative definite on the unstable subspace of the negative gradient.** For a
smooth Riemannian metric `g`, let `p` be a nondegenerate critical point of `f` and `A` the chart
derivative at `p` of `-grad f`. Then the critical Hessian of `f` at `p` is negative at `(v, v)`
for every nonzero `v` in the unstable subspace of `A`. -/
theorem criticalHessian_apply_self_neg_of_mem_unstableSubspace_of_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {v : E} (hv : v ∈ A.unstableSubspace) (hv0 : v ≠ 0) :
    criticalHessian 𝓘(ℝ, E) f p v v < 0 := by
  -- The Hessian of `-f` is a Lyapunov form of `A`, so it is positive definite on the unstable
  -- subspace of `A`.
  obtain ⟨X, hX, hXp, hA'⟩ := hp.contMDiffAt.exists_isGradientLike_neg_of_neg_mgradient g hA
  obtain ⟨c, hc, hcB⟩ := hX.exists_pos_mul_norm_sq_le_criticalHessian hp.neg hXp hA'
  rw [criticalHessian_def] at hcB
  have h := ContinuousLinearMap.apply_self_pos_of_mem_unstableSubspace
    hp.neg.isSymmSndFDerivAt_comp_extChartAt_symm
    (fun _ ↦ ContinuousLinearMap.apply_apply_pos_of_mul_norm_sq_le
      hp.neg.isSymmSndFDerivAt_comp_extChartAt_symm hc hcB) hv hv0
  rw [Pi.neg_comp, fderiv_fderiv_neg] at h
  have h' :
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p) v v < 0 := by
    simpa using h
  rw [criticalHessian_def]
  -- The two sides differ only in reading `E` as the tangent space at `p`.
  exact h'

/-- **The negative gradient is negative definite on its stable subspace and positive definite on
its unstable subspace, for the metric at the critical point.** For a smooth Riemannian metric
`g`, let `p` be a nondegenerate critical point of `f`, `A` the chart derivative at `p` of `-∇f`,
and `P` a projection giving an exponential dichotomy of `A`. Then there is `c > 0` with
`g_p (P v, A (P v)) ≤ -c * ‖P v‖ ^ 2` and `c * ‖(1 - P) v‖ ^ 2 ≤ g_p ((1 - P) v, A ((1 - P) v))`
for every `v`, the norms being those of `E`. -/
theorem exists_pos_inner_apply_le_of_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ c > 0, (∀ v : E, inner ℝ ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm (P v))
        ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm (A (P v))) ≤ -c * ‖P v‖ ^ 2) ∧
      ∀ v : E, c * ‖(1 - P) v‖ ^ 2 ≤
        inner ℝ ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm ((1 - P) v))
          ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm (A ((1 - P) v))) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hf, hcrit, -⟩ := isManifoldNondegenerateCriticalPoint_iff_criticalHessian.mp hp
  obtain ⟨c₁, hc₁, h₁⟩ := hp.exists_pos_mul_norm_sq_le_criticalHessian_of_neg_mgradient g hA hP hAP
    hα hs hu
  -- The unstable case is the stable case for `-f`, `-A` and `1 - P`.
  obtain ⟨hA', hP', hAP', hs', hu'⟩ :=
    SymplecticGeometry.vectorFieldChartDerivative_neg_mgradient_neg_and_one_sub g hA hP hAP hs hu
  obtain ⟨c₂, hc₂, h₂⟩ := hp.neg.exists_pos_mul_norm_sq_le_criticalHessian_of_neg_mgradient g hA'
    hP' hAP' hα hs' hu'
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun v ↦ ?_, fun v ↦ ?_⟩
  · have h := SymplecticGeometry.inner_apply_neg_mgradient_eq_neg_criticalHessian g hf hcrit hA
      (P v) (P v)
    have hm := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (sq_nonneg ‖P v‖)
    exact h.le.trans (by nlinarith [h₁ v])
  · have h : inner ℝ ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm ((1 - P) v))
        ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm (A ((1 - P) v))) =
        -fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p)
          ((1 - P) v) ((1 - P) v) := by
      have h := SymplecticGeometry.inner_apply_neg_mgradient_eq_neg_criticalHessian g hf hcrit hA
        ((1 - P) v) ((1 - P) v)
      rw [criticalHessian_def] at h
      -- The two sides differ only in reading `E` as the tangent space at `p`.
      exact h
    have h' : c₂ * ‖(1 - P) v‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ ((-f) ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p)
        ((1 - P) v) ((1 - P) v) := by
      have h' := h₂ v
      rw [criticalHessian_def] at h'
      -- The two sides differ only in reading `E` as the tangent space at `p`.
      exact h'
    rw [Pi.neg_comp, fderiv_fderiv_neg, neg_apply, neg_apply] at h'
    have hm := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (sq_nonneg ‖(1 - P) v‖)
    exact le_trans (by nlinarith) h.ge

/-- **The flow of the negative gradient contracts its stable subspace for the metric at the
critical point, at every time.** For a smooth Riemannian metric `g`, let `p` be a nondegenerate
critical point of `f`, `A` the chart derivative at `p` of the negative gradient of `f`, and `P` an
exponential dichotomy of `A` with rate `α`, as in
`exists_projection_exponential_bounds_neg_mgradient`. Then for the norm of `g` at `p` on the
tangent space at `p`, and every `s ≥ 0`, `exp (s • A)` contracts the range of `P` by the factor
`Real.exp (-(α * s))`, with no constant: `‖exp (s • A) (P v)‖ ≤ Real.exp (-(α * s)) * ‖P v‖`. -/
theorem norm_exp_smul_apply_projection_le_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    {s : ℝ} (hs₀ : 0 ≤ s) (v : E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ‖(tangentSpaceCastModel 𝓘(ℝ, E) p).symm (exp (s • A) (P v))‖ ≤
      Real.exp (-(α * s)) * ‖(tangentSpaceCastModel 𝓘(ℝ, E) p).symm (P v)‖ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hf, hcrit, -⟩ := isManifoldNondegenerateCriticalPoint_iff_criticalHessian.mp hp
  -- The tangent space at `p` is `E` with the inner product of `g` at `p`.
  exact ContinuousLinearMap.norm_continuousLinearEquiv_exp_smul_apply_projection_le
    (F := TangentSpace 𝓘(ℝ, E) p)
    (tangentSpaceCastModel 𝓘(ℝ, E) p).symm
    (SymplecticGeometry.inner_apply_comm_neg_mgradient g hf hcrit hA)
    hP hs hs₀ v

/-- **The backward flow of the negative gradient contracts its unstable subspace for the metric at
the critical point, at every time.** For a smooth Riemannian metric `g`, let `p` be a
nondegenerate critical point of `f`, `A` the chart derivative at `p` of the negative gradient of
`f`, and `P` an exponential dichotomy of `A` with rate `α`, as in
`exists_projection_exponential_bounds_neg_mgradient`. Then for the norm of `g` at `p` on the
tangent space at `p`, and every `s ≥ 0`, `exp (-(s • A))` contracts the kernel of `P` by the
factor `Real.exp (-(α * s))`, with no constant:
`‖exp (-(s • A)) (v - P v)‖ ≤ Real.exp (-(α * s)) * ‖v - P v‖`. -/
theorem norm_exp_neg_smul_apply_sub_projection_le_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) {K α : ℝ≥0}
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {s : ℝ} (hs₀ : 0 ≤ s) (v : E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ‖(tangentSpaceCastModel 𝓘(ℝ, E) p).symm (exp (-(s • A)) (v - P v))‖ ≤
      Real.exp (-(α * s)) * ‖(tangentSpaceCastModel 𝓘(ℝ, E) p).symm (v - P v)‖ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hf, hcrit, -⟩ := isManifoldNondegenerateCriticalPoint_iff_criticalHessian.mp hp
  -- The tangent space at `p` is `E` with the inner product of `g` at `p`.
  exact ContinuousLinearMap.norm_continuousLinearEquiv_exp_neg_smul_apply_sub_projection_le
    (F := TangentSpace 𝓘(ℝ, E) p)
    (tangentSpaceCastModel 𝓘(ℝ, E) p).symm
    (SymplecticGeometry.inner_apply_comm_neg_mgradient g hf hcrit hA)
    hP hu hs₀ v

/-- **The flow of the negative gradient contracts its stable subspace for the metric at the
critical point.** For a smooth Riemannian metric `g`, let `p` be a nondegenerate critical point of
`f`, `A` the chart derivative at `p` of the negative gradient of `f`, and `P` an exponential
dichotomy of `A` with rate `α`, as in `exists_projection_exponential_bounds_neg_mgradient`. Then
for the norm of `g` at `p` on the tangent space at `p`, `exp A` contracts the range of `P` by the
factor `Real.exp (-α)`, with no constant: `‖exp A (P v)‖ ≤ Real.exp (-α) * ‖P v‖`. This is the
case `s = 1` of `norm_exp_smul_apply_projection_le_neg_mgradient`. -/
theorem norm_exp_apply_projection_le_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) (v : E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ‖(tangentSpaceCastModel 𝓘(ℝ, E) p).symm (exp A (P v))‖ ≤
      Real.exp (-α) * ‖(tangentSpaceCastModel 𝓘(ℝ, E) p).symm (P v)‖ := by
  simpa only [one_smul, mul_one] using
    hp.norm_exp_smul_apply_projection_le_neg_mgradient g hA hP hs zero_le_one v

/-- **The backward flow of the negative gradient contracts its unstable subspace for the metric at
the critical point.** For a smooth Riemannian metric `g`, let `p` be a nondegenerate critical
point of `f`, `A` the chart derivative at `p` of the negative gradient of `f`, and `P` an
exponential dichotomy of `A` with rate `α`, as in
`exists_projection_exponential_bounds_neg_mgradient`. Then for the norm of `g` at `p` on the
tangent space at `p`, `exp (-A)` contracts the kernel of `P` by the factor `Real.exp (-α)`, with
no constant: `‖exp (-A) (v - P v)‖ ≤ Real.exp (-α) * ‖v - P v‖`. This is the case `s = 1` of
`norm_exp_neg_smul_apply_sub_projection_le_neg_mgradient`. -/
theorem norm_exp_neg_apply_sub_projection_le_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) {K α : ℝ≥0}
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (v : E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ‖(tangentSpaceCastModel 𝓘(ℝ, E) p).symm (exp (-A) (v - P v))‖ ≤
      Real.exp (-α) * ‖(tangentSpaceCastModel 𝓘(ℝ, E) p).symm (v - P v)‖ := by
  simpa only [one_smul, mul_one] using
    hp.norm_exp_neg_smul_apply_sub_projection_le_neg_mgradient g hA hP hu zero_le_one v

/-- **The unstable subspace of the negative gradient is nonzero at a critical point of positive
Morse index.** For a smooth Riemannian metric `g`, let `p` be a nondegenerate critical point of
`f` with positive Morse index, `A` the chart derivative at `p` of the negative gradient of `f`,
and `P` an exponential dichotomy of `A`, as in
`exists_projection_exponential_bounds_neg_mgradient`. Then the image of the kernel of `P` in the
tangent space at `p` under `(tangentSpaceCastModel 𝓘(ℝ, E) p).symm` is nonzero. -/
theorem ne_bot_of_eq_map_ker_of_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f p) :
    ∀ {Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)},
      Eᵤ = P.ker.map ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm : E →ₗ[ℝ] _) → Eᵤ ≠ ⊥ := by
  rintro _ rfl
  refine Submodule.one_le_finrank_iff.1 ?_
  rw [LinearEquiv.finrank_map_eq,
    hp.finrank_ker_eq_manifoldMorseIndex_of_neg_mgradient g hA hP hAP hα hs hu]
  exact hind

/-- **The stable subspace of the negative gradient is nonzero at a critical point of Morse index
less than the dimension.** For a smooth Riemannian metric `g`, let `p` be a nondegenerate critical
point of `f` whose Morse index is less than the dimension of `E`, `A` the chart derivative at `p`
of the negative gradient of `f`, and `P` an exponential dichotomy of `A`, as in
`exists_projection_exponential_bounds_neg_mgradient`. Then the image of the range of `P` in the
tangent space at `p` under `(tangentSpaceCastModel 𝓘(ℝ, E) p).symm` is nonzero. -/
theorem ne_bot_of_eq_map_range_of_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p < finrank ℝ E) :
    ∀ {Eₛ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)},
      Eₛ = P.range.map ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm : E →ₗ[ℝ] _) → Eₛ ≠ ⊥ := by
  rintro _ rfl
  refine Submodule.one_le_finrank_iff.1 ?_
  rw [LinearEquiv.finrank_map_eq,
    hp.finrank_range_eq_finrank_sub_manifoldMorseIndex_of_neg_mgradient g hA hP hAP hα hs hu]
  exact Nat.sub_pos_of_lt hind

/-- **The flow of the negative gradient contracts its stable subspace, as an operator.** Under the
hypotheses of `norm_exp_smul_apply_projection_le_neg_mgradient`, let
`ι = (tangentSpaceCastModel 𝓘(ℝ, E) p).symm` read a vector of `E` in the tangent space at `p`,
which has the norm of `g` at `p`, and let `Eₛ` be the image under `ι` of the range of `P`. Then
every operator `L` of `Eₛ` that acts as `ι ∘ exp (s • A) ∘ ι⁻¹`, `s ≥ 0`, has
`‖L‖ ≤ Real.exp (-(α * s))`. -/
theorem norm_le_of_coe_apply_eq_exp_smul_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    {s : ℝ} (hs₀ : 0 ≤ s) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ {Eₛ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)},
      Eₛ = P.range.map ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm : E →ₗ[ℝ] _) →
      ∀ {L : Eₛ →L[ℝ] Eₛ},
      (∀ x : Eₛ, (L x : TangentSpace 𝓘(ℝ, E) p) = (tangentSpaceCastModel 𝓘(ℝ, E) p).symm
        (exp (s • A) (tangentSpaceCastModel 𝓘(ℝ, E) p x))) →
      ‖L‖ ≤ Real.exp (-(α * s)) := by
  rintro _ rfl L hL
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine L.opNorm_le_bound (Real.exp_pos _).le fun x ↦ ?_
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Submodule.mem_map.1 x.property
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv] at hv
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, hL, ← hv,
    ContinuousLinearEquiv.apply_symm_apply]
  exact hp.norm_exp_smul_apply_projection_le_neg_mgradient g hA hP hs hs₀ v

/-- **The backward flow of the negative gradient contracts its unstable subspace, as an
operator.** Under the hypotheses of `norm_exp_neg_smul_apply_sub_projection_le_neg_mgradient`,
let `ι = (tangentSpaceCastModel 𝓘(ℝ, E) p).symm` read a vector of `E` in the tangent space at
`p`, which has the norm of `g` at `p`, and let `Eᵤ` be the image under `ι` of the kernel of `P`.
Then every operator `L` of `Eᵤ` that acts as `ι ∘ exp (-(s • A)) ∘ ι⁻¹`, `s ≥ 0`, has
`‖L‖ ≤ Real.exp (-(α * s))`. -/
theorem norm_le_of_coe_apply_eq_exp_neg_smul_neg_mgradient
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) {K α : ℝ≥0}
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {s : ℝ} (hs₀ : 0 ≤ s) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ {Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)},
      Eᵤ = P.ker.map ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm : E →ₗ[ℝ] _) →
      ∀ {L : Eᵤ →L[ℝ] Eᵤ},
      (∀ y : Eᵤ, (L y : TangentSpace 𝓘(ℝ, E) p) = (tangentSpaceCastModel 𝓘(ℝ, E) p).symm
        (exp (-(s • A)) (tangentSpaceCastModel 𝓘(ℝ, E) p y))) →
      ‖L‖ ≤ Real.exp (-(α * s)) := by
  rintro _ rfl L hL
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine L.opNorm_le_bound (Real.exp_pos _).le fun y ↦ ?_
  obtain ⟨w, hw, hy⟩ := Submodule.mem_map.1 y.property
  rw [LinearMap.mem_ker] at hw
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv] at hy
  rw [ContinuousLinearMap.coe_coe] at hw
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, hL, ← hy,
    ContinuousLinearEquiv.apply_symm_apply]
  simpa only [hw, sub_zero] using
    hp.norm_exp_neg_smul_apply_sub_projection_le_neg_mgradient g hA hP hu hs₀ w

end TauCeti.IsManifoldNondegenerateCriticalPoint

end
