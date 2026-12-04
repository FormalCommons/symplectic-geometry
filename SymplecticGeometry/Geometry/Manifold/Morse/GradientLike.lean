/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Topology.LocallyFinite.Basic
import TauCeti.Analysis.RCLike.SesquilinearForm
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Comparison
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Topology.OmegaLimit
import SymplecticGeometry.Analysis.Normed.Operator.Functional
import SymplecticGeometry.Geometry.Manifold.Riemannian.Gradient.Basic
import SymplecticGeometry.Geometry.Manifold.Riemannian.NormedSpace
import SymplecticGeometry.Algebra.Order.Field.Basic
import SymplecticGeometry.Algebra.Order.Ring.Basic
import SymplecticGeometry.Dynamics.Flow.OmegaLimit
import SymplecticGeometry.Analysis.Convex.Mul
import SymplecticGeometry.Topology.Compactness.Compact
import SymplecticGeometry.Geometry.Manifold.Riemannian.PullbackPartialDiffeomorph
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Existence
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# Gradient-like vector fields

A vector field `X` on a manifold `M` is *gradient-like* for a function `f : M → ℝ`
(`SymplecticGeometry.IsGradientLike f X`) when, for some smooth Riemannian metric `g` and some
continuous function `δ > 0`,

`δ x * (g x (X x) (X x) + ‖grad f x‖ ^ 2) ≤ df_x (X x)` for every `x`,

where the gradient and its norm are those of `g`. This is the quantitative condition of
McDuff–Salamon, Definition 7.4.5, and of Cieliebak–Eliashberg, the one with which Weinstein
structures are defined. It makes `f` increase strictly along `X` away from the critical points of
`f`, and makes the zeros of `X` exactly these critical points.

## Main declarations

All names below are in the namespace `SymplecticGeometry`.

* `IsGradientLike`: the predicate, with `isGradientLike_def`.
* `IsGradientLike.mvfderiv_apply_pos`: `df(X) > 0` off the critical points of `f`.
* `IsGradientLike.mvfderiv_apply_pos_of_criticalPoints_inter_preimage_eq_empty`:
  `df(X) > 0` at the points of `f⁻¹(s)`, for any set `s` of values such that `f` has no critical
  point in `f⁻¹(s)`.
* `IsGradientLike.mvfderiv_apply_pos_of_isRegularValue`: `df(X) > 0` on the level
  `f⁻¹(c)` of a regular value `c`;
  `IsGradientLike.mvfderiv_apply_pos_of_criticalPoints_inter_preimage_Ico_eq_empty`: the
  same on the level `f⁻¹(a)` when `f` has no critical point in a band `f⁻¹([a, c))` with `a < c`.
* `IsGradientLike.eq_zero_iff`: `X x = 0` exactly when `x` is a critical point of `f`.
  This holds already where the inequality holds at the point itself
  (`eq_zero_iff_mem_criticalPoints_of_mul_le`; there `df(X) > 0` off the critical points,
  `mvfderiv_apply_pos_of_mul_le`), and near a point where `X` is
  gradient-like (`IsGradientLikeAt.eq_zero_iff`), where also `df(X) ≥ 0`, positive off the
  critical points (`IsGradientLikeAt.mvfderiv_apply_nonneg`, `_pos`).
* `IsGradientLike.strictMonoOn_comp`, `IsGradientLike.strictMono_comp`: `f`
  increases strictly along an integral curve of `X`, on a convex set of times or on all of `ℝ`,
  that meets no critical point.
* `IsGradientLike.mvfderiv_apply_nonneg` and `IsGradientLike.monotone_comp`:
  `df(X) ≥ 0` everywhere, so `f` is monotone along every integral curve of `X` along which it is
  differentiable.
* `IsGradientLike.smul`: `a • X` is gradient-like for a continuous positive `a`.
* `IsGradientLike.comp`: `X` is gradient-like for `h ∘ f` when `h` is `C¹` with `h' > 0`.
* `IsGradientLike.mpullback`: the pull-back `VectorField.mpullback Φ X` of a gradient-like
  field along a smooth map `Φ` with invertible differential, such as a diffeomorphism, is
  gradient-like for `f ∘ Φ`.
* `isGradientLike_comp_of_mul_le`: for a smooth `Φ : M → N` with invertible differential and a
  smooth metric on `N`, a constant `c > 0` with `c (‖dΦ X‖² + ‖dφ‖²) ≤ dφ(dΦ X)` at every point
  makes `X` gradient-like for `φ ∘ Φ`, for the metric pulled back along `Φ`; the model of `N` is
  arbitrary.
* `isGradientLike_mgradient`: the gradient of `f` for any smooth metric is gradient-like
  for `f`, with `δ = 1 / 2`.
* `isGradientLike_of_mul_le`: on a finite-dimensional normed space, a constant `c > 0`
  with `c (‖X‖² + ‖df‖²) ≤ df(X)` everywhere suffices, for the metric
  `riemannianMetricToEuclidean` carried over by `toEuclidean`.
* `IsGradientLikeAt f X x`: `X` is gradient-like for `f` near `x`, that is, the inequality
  holds on a neighbourhood of `x` for some metric and some constant `c > 0`; with
  `isGradientLikeAt_def`. These points form an open set
  (`isOpen_setOf_isGradientLikeAt`). On a normed space, a constant `c > 0` with
  `c (‖X‖² + ‖df‖²) ≤ df(X)` near `x` suffices (`isGradientLikeAt_of_eventually_mul_le`).
* `isGradientLike_of_forall_isGradientLikeAt` and
  `IsGradientLike.isGradientLikeAt`: on a σ-compact Hausdorff manifold the condition is
  local, `isGradientLike_iff_forall_isGradientLikeAt`.
* `IsGradientLikeAt.one_sub_smul_add_smul` and
  `IsGradientLike.one_sub_smul_add_smul`: for a fixed field, the condition is convex in
  the function, near a point for differentiable functions, and globally. Near a point, one
  metric and one constant serve for two functions, each with its own field
  (`IsGradientLikeAt.exists_forall_mul_le_and`).
* `exists_isOpen_forall_isGradientLikeAt_of_norm_mvfderiv_sub_le`: along a compact set
  `K`, on which `X` is continuous and nonzero off an open set `O`, the condition holds for every
  `G` whose differential lies uniformly within `ε` of `(1 - s y) df₁_y + s y df₂_y`, for some `s`
  with values in `[0, 1]`, and equals it on `O`.
* `IsGradientLikeAt.one_sub_smul_add_smul_right` and
  `IsGradientLike.one_sub_smul_add_smul_right`: for a fixed function, the condition is
  convex in the field, near a point and globally. Near a point, one metric and one constant serve
  for the whole segment (`IsGradientLikeAt.exists_forall_one_sub_smul_add_smul_right`).
* `exists_isOpen_forall_isGradientLikeAt_one_sub_smul_add_smul_add`: along a compact set
  `K`, the fields `(1 - s) • X + s • X' + Z` stay gradient-like near `K` for every `s` with values
  in `[0, 1]` and every small `Z` that vanishes on an open `O`, when `f` has no critical point on
  `K \ O`.
* `exists_nhds_mul_le_of_mvfderiv_apply_pos`: near a point where `df(X) > 0`, the
  inequality holds for every metric and a small constant, when `f` is `C¹` and `X` continuous.
  Hence `isGradientLikeAt_of_mvfderiv_apply_pos`: on a σ-compact Hausdorff manifold, `X`
  is gradient-like for `f` near such a point.
* `IsGradientLikeAt.of_isLocalDiffeomorphAt`: `X` is gradient-like for `f` near `Φ y` when,
  near `y`, a local diffeomorphism `Φ` carries a field gradient-like for `f'` near `y` to `X` and
  `f ∘ Φ = f'`. `IsGradientLike.isGradientLikeAt_of_isLocalDiffeomorphAt` is the case of a
  field gradient-like everywhere, and `IsGradientLike.isGradientLikeAt_subtypeVal` that of the
  inclusion of an open subset.
* `IsGradientLike.mem_criticalPoints_of_mapClusterPt_atTop` and
  `IsGradientLike.mem_criticalPoints_of_mapClusterPt_atBot`: for a flow `Φ` whose orbits
  are integral curves of `X`, the cluster points of an orbit at `+∞` and at `-∞` are critical
  points of `f`.
* `IsGradientLike.exists_flow_apply_le_or_mapClusterPt_atBot`: when `f ⁻¹' Icc a b` is
  compact, the backward orbit of a point of `{f ≤ b}` either reaches `{f ≤ a}` or clusters at
  `-∞`, only at critical points in `f ⁻¹' Icc a b`.
* `IsGradientLike.exists_mapClusterPt_atTop_of_isCompact` and
  `IsGradientLike.exists_mem_stableSet_of_isCompact`: a forward orbit from `{a ≤ f}` that
  stays in `{f ≤ b}` clusters at `+∞`, only at critical points in `f ⁻¹' Icc a b`, and lies in
  the stable set of one of them when they are finitely many.

## Implementation notes

The metric is a `Bundle.ContMDiffRiemannianMetric`, and the norm of the gradient is taken for the
`RiemannianBundle` instance that it defines, as in
Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.exists_contMDiffRiemannianMetric_neg_mgradient_eq`; this
instance is introduced in the statements only.

For `IsGradientLike.mpullback`, the metric is Tau Ceti's pull-back
`Bundle.ContMDiffRiemannianMetric.pullback` of the metric of `X`, for which `Φ` is a local
isometry (`Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_pullback_of_isInvertible`);
the norm of the gradient is then preserved by
`TauCeti.IsLocalRiemannianIsometry.norm_mgradient_comp`, and the constant is `δ ∘ Φ`.

The local metrics are glued by `TauCeti.exists_contMDiffRiemannianMetric_inner_mem_of_local`,
the case without prescribed values of Tau Ceti's
`TauCeti.exists_contMDiffRiemannianMetric_inner_eq_and_inner_mem_of_locallyFinite`, which
`TauCeti.IsAdaptedPseudoGradient.exists_contMDiffRiemannianMetric_inner_eq_euclideanForm` uses. A
locally finite refinement of the given neighbourhoods first yields, by Tau Ceti's
`LocallyFinite.exists_continuous_pos_lt`, a continuous `δ > 0` below the local constants.
The inequality with constant `δ y` at `y` is then convex in the metric: with
`R = df(X) - δ g(X, X)`, the bound `δ ‖grad f‖ ^ 2 ≤ R` amounts, by Cauchy–Schwarz, to
`δ (df v) ^ 2 ≤ R g(v, v)` for every `v`, and this is convex in `g` by
`SymplecticGeometry.convex_setOfPred_le_mul`: for any `C` the pairs `(p, q)` of nonnegative reals
with `C ≤ p q` form a convex set.

For convex combinations of functions, the metric of `f₁` serves for both functions: on a compact
neighbourhood the metric of `f₂` lies between two positive multiples of it, by Tau Ceti's
`Bundle.ContinuousRiemannianMetric.exists_mul_inner_le_inner_and_inner_le_mul_inner`, which costs
only a smaller constant. For one metric and one constant, the fibrewise condition above is convex
in the differential of the function, since the square is convex. For convex combinations of
fields the same comparison of metrics applies, and the fibrewise condition is convex in the field,
since `df` is linear in it and `v ↦ g(v, v)` is convex.

Both small-perturbation results along a compact set `K` are first proved near each point of `K`,
with one bound for every perturbation, and with the points of `O` and those off `O` treated
apart. The library's `IsCompact.exists_isOpen_forall_of_forall_exists_isOpen` then gives one
open `V ⊇ K` and one bound.

For `IsGradientLikeAt.of_isLocalDiffeomorphAt`, the metric near `Φ y` is the metric of the
field near `y` on `M'` pulled back along the local inverse `Ψ` of `Φ`, which is smooth and
positive definite on the source of `Ψ` (`PartialDiffeomorph.contMDiffOn_pullback`,
`PartialDiffeomorph.pullback_apply_self_pos`). The fibrewise condition with
a constant `c` is carried along `dΨ` from `M'` to `M`. It is imposed only on a closed
neighbourhood `K` of `Φ y`, and the gluing by
`TauCeti.exists_contMDiffRiemannianMetric_inner_mem_of_local` uses any metric off `K` (Tau Ceti's
`TauCeti.nonempty_contMDiffRiemannianMetric`).

The limit points of the flow are treated for any flow `Φ : Flow ℝ M` whose orbits are integral
curves of `X`, such as Tau Ceti's `TauCeti.globalFlow` of a complete field, without any symplectic
structure. Since `f` increases along the orbits, `-f` is a Lyapunov function, so it is constant
along the orbit of a cluster point, by Tau Ceti's `Flow.apply_flow_eq_of_mapClusterPt_of_antitone`
in forward time and the library's `Flow.apply_flow_eq_of_mapClusterPt_atBot_of_antitone` in
backward time; then `df(X) = 0` there, which makes the point critical. This follows the proof of
the library's `TauCeti.mvfderiv_eq_zero_of_mapClusterPt_atBot_globalFlow`
(`Morse/Core/Compression.lean`). The convergence of a forward orbit with finitely many cluster
points is Tau Ceti's `TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §9.3 (the gradient-like condition (9.9)), the proof of Lemma 12.9 (convex combinations of
  fields and their small perturbations), and the proof of Proposition 9.23 (small perturbations
  of convex combinations of functions)
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Proposition 2.1.6.
-/

public section

open Bundle Set
open scoped ContDiff Manifold Topology

open TauCeti TauCeti.Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A vector field `X` is **gradient-like** for a function `f` when there are a smooth Riemannian
metric `g` and a continuous positive function `δ` with
`δ x * (g x (X x) (X x) + ‖grad f x‖ ^ 2) ≤ df_x (X x)` at every point `x`, the gradient and its
norm being those of `g`. -/
def IsGradientLike (f : M → ℝ) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x),
    ∃ δ : M → ℝ, Continuous δ ∧ (∀ x, 0 < δ x) ∧
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x, δ x * (g.inner x (X x) (X x) + ‖mgradient 𝓘(ℝ, E) f x‖ ^ 2) ≤
        mvfderiv 𝓘(ℝ, E) f x (X x)

/-- The definition of `SymplecticGeometry.IsGradientLike`, unfolded. -/
theorem isGradientLike_def (f : M → ℝ) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) :
    IsGradientLike f X ↔
      ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x),
        ∃ δ : M → ℝ, Continuous δ ∧ (∀ x, 0 < δ x) ∧
          letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
          ∀ x, δ x * (g.inner x (X x) (X x) + ‖mgradient 𝓘(ℝ, E) f x‖ ^ 2) ≤
            mvfderiv 𝓘(ℝ, E) f x (X x) :=
  Iff.rfl

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- If `c * (g (X p) (X p) + ‖grad f p‖ ^ 2) ≤ df_p (X p)` at a point `p`, for a Riemannian metric
`g` and a constant `c > 0`, the gradient and its norm being those of `g`, then `X p = 0` exactly
when `p` is a critical point of `f`. -/
theorem eq_zero_iff_mem_criticalPoints_of_mul_le
    (g : RiemannianMetric (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) {c : ℝ} (hc : 0 < c) {p : M}
    (h : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g⟩
      c * (g.inner p (X p) (X p) + ‖mgradient 𝓘(ℝ, E) f p‖ ^ 2) ≤ mvfderiv 𝓘(ℝ, E) f p (X p)) :
    X p = 0 ↔ p ∈ criticalPoints 𝓘(ℝ, E) f := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g⟩
  rw [mem_criticalPoints]
  constructor
  · intro h0
    simp only [h0, map_zero, zero_add] at h
    rw [← mgradient_eq_zero_iff (I := 𝓘(ℝ, E)), ← norm_eq_zero]
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 <|
      le_antisymm (nonpos_of_mul_nonpos_right h hc) (sq_nonneg _)
  · intro h0
    rw [h0, zero_apply] at h
    by_contra hne
    have := g.pos p (X p) hne
    nlinarith [sq_nonneg ‖mgradient 𝓘(ℝ, E) f p‖]

/-- Under the inequality of `eq_zero_iff_mem_criticalPoints_of_mul_le` at a point `p` that is
not critical for `f`, `df_p (X p) > 0`. -/
theorem mvfderiv_apply_pos_of_mul_le
    (g : RiemannianMetric (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) {c : ℝ} (hc : 0 < c) {p : M}
    (h : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g⟩
      c * (g.inner p (X p) (X p) + ‖mgradient 𝓘(ℝ, E) f p‖ ^ 2) ≤ mvfderiv 𝓘(ℝ, E) f p (X p))
    (hp : p ∉ criticalPoints 𝓘(ℝ, E) f) : 0 < mvfderiv 𝓘(ℝ, E) f p (X p) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g⟩
  have hgrad : 0 < ‖mgradient 𝓘(ℝ, E) f p‖ :=
    norm_pos_iff.2 (by rwa [ne_eq, mgradient_eq_zero_iff, ← mem_criticalPoints])
  have : 0 ≤ g.inner p (X p) (X p) := g.inner_self_nonneg p (X p)
  exact lt_of_lt_of_le (by positivity) h

namespace IsGradientLike

/-- A gradient-like field increases `f` strictly at every point that is not critical for `f`. -/
theorem mvfderiv_apply_pos (hX : IsGradientLike f X) {x : M}
    (hx : x ∉ criticalPoints 𝓘(ℝ, E) f) : 0 < mvfderiv 𝓘(ℝ, E) f x (X x) := by
  obtain ⟨g, δ, -, hδ, h⟩ := hX
  exact mvfderiv_apply_pos_of_mul_le g.toRiemannianMetric (hδ x) (h x) hx

/-- A gradient-like field does not decrease `f`: `df(X) ≥ 0` at every point. -/
theorem mvfderiv_apply_nonneg (hX : IsGradientLike f X) (x : M) :
    0 ≤ mvfderiv 𝓘(ℝ, E) f x (X x) := by
  by_cases hx : x ∈ criticalPoints 𝓘(ℝ, E) f
  · simp [mem_criticalPoints.1 hx]
  · exact (hX.mvfderiv_apply_pos hx).le

/-- A gradient-like field increases `f` strictly at every point of the level `f⁻¹(c)` of a
regular value `c` of `f`. -/
theorem mvfderiv_apply_pos_of_isRegularValue (hX : IsGradientLike f X) {c : ℝ}
    (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c) {x : M} (hx : f x = c) :
    0 < mvfderiv 𝓘(ℝ, E) f x (X x) :=
  hX.mvfderiv_apply_pos (isRegularPoint_iff_notMem_criticalPoints.1 (hc.isRegularPoint hx))

/-- A gradient-like field increases `f` strictly at every point `x` with `f x ∈ s`, if `f` has
no critical point in `f⁻¹(s)`. -/
theorem mvfderiv_apply_pos_of_criticalPoints_inter_preimage_eq_empty
    (hX : IsGradientLike f X) {s : Set ℝ} (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' s = ∅)
    {x : M} (hx : f x ∈ s) : 0 < mvfderiv 𝓘(ℝ, E) f x (X x) :=
  hX.mvfderiv_apply_pos fun h ↦ eq_empty_iff_forall_notMem.1 hc x ⟨h, hx⟩

/-- A gradient-like field increases `f` strictly at every point of the level `f⁻¹(a)`, if `a < c`
and `f` has no critical point in the band `f⁻¹([a, c))`. -/
theorem mvfderiv_apply_pos_of_criticalPoints_inter_preimage_Ico_eq_empty
    (hX : IsGradientLike f X) {a c : ℝ} (hac : a < c)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico a c = ∅) {x : M} (hx : f x = a) :
    0 < mvfderiv 𝓘(ℝ, E) f x (X x) :=
  hX.mvfderiv_apply_pos_of_criticalPoints_inter_preimage_eq_empty hc ⟨hx.ge, hx.trans_lt hac⟩

/-- The zeros of a gradient-like field are exactly the critical points of the function. -/
theorem eq_zero_iff (hX : IsGradientLike f X) {x : M} :
    X x = 0 ↔ x ∈ criticalPoints 𝓘(ℝ, E) f := by
  obtain ⟨g, δ, -, hδ, h⟩ := hX
  exact eq_zero_iff_mem_criticalPoints_of_mul_le g.toRiemannianMetric (hδ x) (h x)

/-- Along an integral curve of a gradient-like field on a convex set `s` of times that meets no
critical point of `f`, the function `f` is strictly increasing on `s`. -/
theorem strictMonoOn_comp (hX : IsGradientLike f X) {γ : ℝ → M} {s : Set ℝ} (hs : Convex ℝ s)
    (hγ : IsMIntegralCurveOn γ X s) (hcrit : ∀ t ∈ s, γ t ∉ criticalPoints 𝓘(ℝ, E) f) :
    StrictMonoOn (f ∘ γ) s := by
  have hf : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f (γ t) := fun t ht ↦ by
    by_contra hnd
    exact hcrit t ht (mem_criticalPoints_iff_mfderiv_eq_zero.2
      (mfderiv_zero_of_not_mdifferentiableAt hnd))
  -- Tau Ceti states the decreasing case; apply it to `-f`.
  have hneg := hγ.strictAntiOn_comp (f := -f) hs (fun t ht ↦ (hf t ht).neg) fun t ht ↦ by
    rw [mvfderiv_neg, neg_apply, neg_lt_zero]
    exact hX.mvfderiv_apply_pos (hcrit t (interior_subset ht))
  exact fun a ha b hb hab ↦ neg_lt_neg_iff.1 (hneg ha hb hab)

/-- Along an integral curve of a gradient-like field that meets no critical point of `f`, the
function `f` is strictly increasing. -/
theorem strictMono_comp (hX : IsGradientLike f X) {γ : ℝ → M} (hγ : IsMIntegralCurve γ X)
    (hcrit : ∀ t, γ t ∉ criticalPoints 𝓘(ℝ, E) f) : StrictMono (f ∘ γ) :=
  strictMonoOn_univ.1 <| hX.strictMonoOn_comp convex_univ (hγ.isMIntegralCurveOn univ)
    fun t _ ↦ hcrit t

/-- Along an integral curve of a gradient-like field, if `f` is differentiable at each point of
the curve, then `f` is monotone along it. -/
theorem monotone_comp (hX : IsGradientLike f X) {γ : ℝ → M} (hγ : IsMIntegralCurve γ X)
    (hf : ∀ t, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f (γ t)) : Monotone (f ∘ γ) := by
  -- Tau Ceti states the decreasing case; apply it to `-f`.
  have hneg := hγ.antitone_comp (f := -f) (fun t ↦ (hf t).neg) fun t ↦ by
    rw [mvfderiv_neg, neg_apply, neg_nonpos]
    exact hX.mvfderiv_apply_nonneg (γ t)
  exact fun a b hab ↦ neg_le_neg_iff.1 (hneg hab)

/-- Multiplying a gradient-like field by a continuous positive function gives a gradient-like
field. -/
theorem smul (hX : IsGradientLike f X) {a : M → ℝ} (ha : Continuous a) (ha₀ : ∀ x, 0 < a x) :
    IsGradientLike f fun x ↦ a x • X x := by
  obtain ⟨g, δ, hδc, hδ, h⟩ := hX
  refine ⟨g, fun x ↦ δ x * min (a x) (a x)⁻¹,
    hδc.mul (ha.min (ha.inv₀ fun x ↦ (ha₀ x).ne')), fun x ↦ ?_, fun x ↦ ?_⟩
  · have := ha₀ x; have := hδ x; positivity
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hδx := hδ x
  simp only [map_smul, smul_apply, smul_eq_mul]
  calc δ x * min (a x) (a x)⁻¹ *
        (a x * (a x * g.inner x (X x) (X x)) + ‖mgradient 𝓘(ℝ, E) f x‖ ^ 2)
      = δ x * (min (a x) (a x)⁻¹ *
          (a x ^ 2 * g.inner x (X x) (X x) + ‖mgradient 𝓘(ℝ, E) f x‖ ^ 2)) := by ring
    _ ≤ δ x * (a x * (g.inner x (X x) (X x) + ‖mgradient 𝓘(ℝ, E) f x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (min_inv_mul_sq_mul_add_le (ha₀ x)
        (g.toRiemannianMetric.inner_self_nonneg x (X x)) (by positivity)) hδx.le
    _ ≤ a x * mvfderiv 𝓘(ℝ, E) f x (X x) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h x) (ha₀ x).le

/-- A field that is gradient-like for a differentiable `f` is gradient-like for `h ∘ f`, when `h`
is `C¹` with positive derivative at every value of `f`. -/
theorem comp (hX : IsGradientLike f X) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hh' : ∀ x, 0 < deriv h (f x)) : IsGradientLike (h ∘ f) X := by
  obtain ⟨g, δ, hδc, hδ, H⟩ := hX
  have hb : Continuous fun x ↦ deriv h (f x) :=
    (hh.continuous_deriv le_rfl).comp hf.continuous
  refine ⟨g, fun x ↦ δ x * min (deriv h (f x)) (deriv h (f x))⁻¹,
    hδc.mul (hb.min (hb.inv₀ fun x ↦ (hh' x).ne')), fun x ↦ ?_, fun x ↦ ?_⟩
  · have := hh' x; have := hδ x; positivity
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hdiff : DifferentiableAt ℝ h (f x) := hh.differentiable one_ne_zero _
  have hgrad := mgradient_comp_deriv (I := 𝓘(ℝ, E)) hdiff (hf x)
  set b := deriv h (f x)
  have hbx : 0 < b := hh' x
  have hD : mvfderiv 𝓘(ℝ, E) (h ∘ f) x (X x) = b * mvfderiv 𝓘(ℝ, E) f x (X x) := by
    rw [← inner_mgradient, hgrad, real_inner_smul_left, inner_mgradient]
  rw [hD, hgrad, norm_smul, Real.norm_of_nonneg hbx.le]
  have hδx := hδ x
  calc δ x * min b b⁻¹ * (g.inner x (X x) (X x) + (b * ‖mgradient 𝓘(ℝ, E) f x‖) ^ 2)
      = δ x * (min b b⁻¹ *
          (b ^ 2 * ‖mgradient 𝓘(ℝ, E) f x‖ ^ 2 + g.inner x (X x) (X x))) := by ring
    _ ≤ δ x * (b * (‖mgradient 𝓘(ℝ, E) f x‖ ^ 2 + g.inner x (X x) (X x))) :=
      mul_le_mul_of_nonneg_left (min_inv_mul_sq_mul_add_le hbx (by positivity)
        (g.toRiemannianMetric.inner_self_nonneg x (X x))) hδx.le
    _ ≤ b * mvfderiv 𝓘(ℝ, E) f x (X x) := by
      rw [mul_left_comm, add_comm (_ ^ 2)]
      exact mul_le_mul_of_nonneg_left (H x) hbx.le

/-- **Gradient-like fields pull back along local diffeomorphisms.** If `X` is gradient-like for
`f` on `M`, and `Φ : M' → M` is smooth with invertible differential at every point (for instance a
diffeomorphism), then the pulled-back field `VectorField.mpullback Φ X x = (dΦ_x)⁻¹ (X (Φ x))` is
gradient-like for `f ∘ Φ`. -/
theorem mpullback {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
    (hX : IsGradientLike f X) {Φ : M' → M} (hΦ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ Φ)
    (hΦ' : ∀ x, (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ x).IsInvertible) :
    IsGradientLike (f ∘ Φ) (VectorField.mpullback 𝓘(ℝ, E') 𝓘(ℝ, E) Φ X) := by
  have hX0 := fun y ↦ (hX.eq_zero_iff (x := y)).2
  obtain ⟨g, δ, hδc, hδ, h⟩ := hX
  have hΦ₁ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) (∞ + 1) Φ := by simpa using hΦ
  refine ⟨g.pullback Φ hΦ₁ fun x ↦ (hΦ' x).injective, δ ∘ Φ, hδc.comp hΦ.continuous,
    fun x ↦ hδ (Φ x), fun x ↦ ?_⟩
  let : RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, E') x) :=
    ⟨(g.pullback Φ hΦ₁ fun x ↦ (hΦ' x).injective).toRiemannianMetric⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hiso := g.isLocalRiemannianIsometry_pullback_of_isInvertible hΦ₁ hΦ'
  by_cases hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f (Φ x)
  · rw [ContMDiffRiemannianMetric.pullback_inner, hiso.mfderiv_apply_mpullback,
      hiso.norm_mgradient_comp hf, VectorField.mvfderiv_comp_apply_mpullback hf (hΦ' x)]
    exact h (Φ x)
  · -- Where `f` is not differentiable, `X` vanishes, and so does the pulled-back field; and
    -- `df` vanishes along `Φ` too, by the chain rule for the local diffeomorphism `Φ`.
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ Φ x :=
      isLocalDiffeomorph_of_mfderiv_eq hΦ (by simp) hΦ' x
    have hf0 := mfderiv_zero_of_not_mdifferentiableAt hf
    have hX0x : X (Φ x) = 0 := hX0 _ (mem_criticalPoints_iff_mfderiv_eq_zero.2 hf0)
    have hD : mvfderiv 𝓘(ℝ, E') (f ∘ Φ) x = 0 := mvfderiv_eq_zero_iff.2 (by
      rw [hloc.mfderiv_comp (by simp), hf0, ContinuousLinearMap.zero_comp])
    simp [VectorField.mpullback_apply, hX0x, hD, mgradient_eq_zero_iff.2 hD]

end IsGradientLike

/-- **Gradient-like fields from a pointwise estimate along a local diffeomorphism.** Let
`Φ : M → N` be smooth with invertible differential at every point, `N` carrying a smooth
Riemannian metric `g`, and let `φ : N → ℝ` be differentiable at every point of the image of `Φ`.
If a field `X` on `M` and a constant `c > 0` satisfy, at every `x`,
`c * (‖dΦ_x (X x)‖ ^ 2 + ‖dφ_{Φ x}‖ ^ 2) ≤ dφ_{Φ x} (dΦ_x (X x))`, all norms for `g`, then `X` is
gradient-like for `φ ∘ Φ`, for the metric `Φ^* g` and the constant `c`. The model of `N` may
be any model with corners. -/
theorem isGradientLike_comp_of_mul_le {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) {Φ : M → N}
    (hΦ : ContMDiff 𝓘(ℝ, E) J ∞ Φ) (hΦ' : ∀ x, (mfderiv 𝓘(ℝ, E) J Φ x).IsInvertible)
    {φ : N → ℝ} (hφ : ∀ x, MDifferentiableAt J 𝓘(ℝ) φ (Φ x)) {c : ℝ} (hc : 0 < c)
    (h : letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
      ∀ x, c * (‖mfderiv 𝓘(ℝ, E) J Φ x (X x)‖ ^ 2 + ‖mvfderiv J φ (Φ x)‖ ^ 2) ≤
        mvfderiv J φ (Φ x) (mfderiv 𝓘(ℝ, E) J Φ x (X x))) :
    IsGradientLike (φ ∘ Φ) X := by
  have hΦ₁ : ContMDiff 𝓘(ℝ, E) J (∞ + 1) Φ := by simpa using hΦ
  refine ⟨g.pullback Φ hΦ₁ fun x ↦ (hΦ' x).injective, fun _ ↦ c, continuous_const,
    fun _ ↦ hc, fun x ↦ ?_⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨(g.pullback Φ hΦ₁ fun x ↦ (hΦ' x).injective).toRiemannianMetric⟩
  let : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  have hiso := g.isLocalRiemannianIsometry_pullback_of_isInvertible hΦ₁ hΦ'
  rw [ContMDiffRiemannianMetric.pullback_inner, hiso.norm_mgradient_comp (hφ x),
    norm_mgradient_eq_norm_mvfderiv,
    mvfderiv_comp_apply x (hφ x) ((hΦ x).mdifferentiableAt (by simp)), ← g.norm_sq]
  exact h x

/-- The gradient of any function for a smooth Riemannian metric `g` is gradient-like for it, with
`δ = 1 / 2`. -/
theorem isGradientLike_mgradient
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (f : M → ℝ) :
    IsGradientLike f
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      mgradient 𝓘(ℝ, E) f) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine ⟨g, fun _ ↦ 1 / 2, continuous_const, fun _ ↦ by norm_num, fun x ↦ ?_⟩
  rw [← g.norm_sq, mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq]
  exact le_of_eq (by ring)

/-- On a finite-dimensional real normed space `E`, there are a smooth Riemannian metric `g` and a
constant `C > 0` with `g (v, v) + ‖grad f x‖ ^ 2 ≤ C * (‖v‖ ^ 2 + ‖df_x‖ ^ 2)` for every function
`f`, point `x` and vector `v`, the gradient and its norm being those of `g`. -/
theorem exists_contMDiffRiemannianMetric_inner_add_le_mul :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x),
      ∃ C : ℝ, 0 < C ∧
        letI : RiemannianBundle (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
        ∀ (f : E → ℝ) (x v : E), g.inner x v v + ‖mgradient 𝓘(ℝ, E) f x‖ ^ 2 ≤
          C * (‖v‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2) := by
  -- The metric is the Euclidean one carried over by `toEuclidean`.
  set e := toEuclidean (E := E)
  set g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E)) :=
    (riemannianMetricToEuclidean E).ofLE le_top
  have hg (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) : g.inner x v w = inner ℝ (e v) (e w) := by
    rw [ContMDiffRiemannianMetric.ofLE_inner]
    exact riemannianMetricToEuclidean_inner x v w
  obtain ⟨L, hL⟩ : ∃ L, ∀ v, ‖e v‖ ≤ L * ‖v‖ :=
    ⟨_, e.toContinuousLinearMap.le_opNorm⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ v, ‖v‖ ≤ K * ‖e v‖ :=
    ⟨_, fun v ↦ by simpa using e.symm.toContinuousLinearMap.le_opNorm (e v)⟩
  refine ⟨g, L ^ 2 + K ^ 2 + 1, by positivity, fun f x v ↦ ?_⟩
  let : RiemannianBundle (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set G := mgradient 𝓘(ℝ, E) f x
  set D := fderiv ℝ f x
  have hD (v : E) : mvfderiv 𝓘(ℝ, E) f x v = D v := mvfderiv_eq_fderiv_apply f x v
  have hGG : ‖G‖ ^ 2 = ‖e G‖ ^ 2 := by
    rw [g.norm_sq, hg, real_inner_self_eq_norm_sq]
  have hGD : ‖G‖ ^ 2 = D G :=
    ((mvfderiv_apply_mgradient (I := 𝓘(ℝ, E))).trans (real_inner_self_eq_norm_sq _)).symm.trans
      (hD G)
  -- The norm of the gradient is bounded by that of `df`, as `‖G‖² = df(G) ≤ ‖df‖ ‖G‖`.
  have hbound (v : E) (hv : ‖e v‖ ^ 2 = D v) : ‖e v‖ ^ 2 ≤ K ^ 2 * ‖D‖ ^ 2 := by
    have h1 : ‖e v‖ ^ 2 ≤ ‖D‖ * K * ‖e v‖ := by
      rw [hv]
      calc D v ≤ ‖D‖ * (K * ‖e v‖) := (le_abs_self _).trans (D.le_opNorm_of_le (hK v))
        _ = _ := by ring
    exact (sq_le_sq_of_sq_le_mul h1).trans_eq (by ring)
  have hG : ‖e G‖ ^ 2 ≤ K ^ 2 * ‖D‖ ^ 2 := hbound G (hGG.symm.trans hGD)
  have hX : g.inner x v v ≤ L ^ 2 * ‖v‖ ^ 2 := by
    rw [hg x v v, real_inner_self_eq_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL _) 2
  rw [hGG]
  nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖D‖, sq_nonneg L, sq_nonneg K]

section Local

/-- A vector field `X` is **gradient-like for `f` near `x`** when `x` has a neighbourhood `U`, with
a smooth Riemannian metric `g` and a constant `c > 0`, such that
`c * (g y (X y) (X y) + ‖grad f y‖ ^ 2) ≤ df_y (X y)` for every `y ∈ U`, the gradient and its norm
being those of `g`. On a σ-compact Hausdorff manifold, `X` is gradient-like for `f` exactly when
this holds at every point (`SymplecticGeometry.isGradientLike_iff_forall_isGradientLikeAt`). -/
def IsGradientLikeAt (f : M → ℝ) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (x : M) : Prop :=
  ∃ U ∈ 𝓝 x,
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x),
    ∃ c : ℝ, 0 < c ∧
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ y ∈ U, c * (g.inner y (X y) (X y) + ‖mgradient 𝓘(ℝ, E) f y‖ ^ 2) ≤
        mvfderiv 𝓘(ℝ, E) f y (X y)

/-- The definition of `SymplecticGeometry.IsGradientLikeAt`, unfolded. -/
theorem isGradientLikeAt_def (f : M → ℝ) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (x : M) :
    IsGradientLikeAt f X x ↔ ∃ U ∈ 𝓝 x,
      ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x),
      ∃ c : ℝ, 0 < c ∧
        letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
        ∀ y ∈ U, c * (g.inner y (X y) (X y) + ‖mgradient 𝓘(ℝ, E) f y‖ ^ 2) ≤
          mvfderiv 𝓘(ℝ, E) f y (X y) :=
  Iff.rfl

/-- **A local criterion on a normed space.** On a finite-dimensional real normed space `E`, a
field `X` is gradient-like for `f` near `x` if `c * (‖X y‖ ^ 2 + ‖df_y‖ ^ 2) ≤ df_y (X y)` for a
constant `c > 0` and every `y` near `x`, the norms being those of `E` and the operator norm. -/
theorem isGradientLikeAt_of_eventually_mul_le {f : E → ℝ} {X : E → E} {x : E} {c : ℝ}
    (hc : 0 < c)
    (h : ∀ᶠ y in 𝓝 x, c * (‖X y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2) ≤ fderiv ℝ f y (X y)) :
    IsGradientLikeAt f (fun x ↦ X x : (x : E) → TangentSpace 𝓘(ℝ, E) x) x := by
  obtain ⟨g, C, hC, hg⟩ := exists_contMDiffRiemannianMetric_inner_add_le_mul (E := E)
  refine (isGradientLikeAt_def _ _ x).2 ⟨_, h, g, c / C, by positivity, fun y hy ↦ ?_⟩
  let : RiemannianBundle (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine le_trans ?_ ((hy).trans_eq (mvfderiv_eq_fderiv_apply f y (X y)).symm)
  calc c / C * (g.inner y (X y) (X y) + ‖mgradient 𝓘(ℝ, E) f y‖ ^ 2)
      ≤ c / C * (C * (‖X y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2)) := by gcongr; exact hg f y (X y)
    _ = c * (‖X y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2) := by field_simp

/-- The points near which `X` is gradient-like for `f` form an open set. -/
theorem isOpen_setOf_isGradientLikeAt : IsOpen {x | IsGradientLikeAt f X x} := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  obtain ⟨U, hU, g, c, hc, h⟩ := (isGradientLikeAt_def f X x).1 hx
  filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy
  exact (isGradientLikeAt_def f X y).2 ⟨U, hy, g, c, hc, h⟩

/-- Being gradient-like near `x` depends only on the germ of the function at `x`: if `X` is
gradient-like for `f` near `x` and `f₁` agrees with `f` near `x`, then `X` is gradient-like for
`f₁` near `x`. -/
theorem IsGradientLikeAt.congr_of_eventuallyEq {f₁ : M → ℝ} {x : M}
    (h : IsGradientLikeAt f X x) (hf : f₁ =ᶠ[𝓝 x] f) : IsGradientLikeAt f₁ X x := by
  obtain ⟨U, hU, g, c, hc, hg⟩ := (isGradientLikeAt_def f X x).1 h
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine (isGradientLikeAt_def f₁ X x).2
    ⟨U ∩ {y | f₁ =ᶠ[𝓝 y] f}, Filter.inter_mem hU hf.eventuallyEq_nhds, g, c, hc, ?_⟩
  rintro y ⟨hyU, hy⟩
  rw [mgradient_def, hy.mvfderiv_eq, ← mgradient_def]
  exact hg y hyU

/-- Being gradient-like for `f` near `x` depends only on the field near `x`: if `X` is
gradient-like for `f` near `x` and `Y` agrees with `X` near `x`, then so is `Y`. -/
theorem IsGradientLikeAt.congr_field {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} {x : M}
    (h : IsGradientLikeAt f X x) (hXY : Y =ᶠ[𝓝 x] X) : IsGradientLikeAt f Y x := by
  obtain ⟨U, hU, g, c, hc, hg⟩ := (isGradientLikeAt_def f X x).1 h
  refine (isGradientLikeAt_def f Y x).2 ⟨_, Filter.inter_mem hU hXY, g, c, hc, fun y hy ↦ ?_⟩
  rw [hy.2]
  exact hg y hy.1

/-- If `X` is gradient-like for `f` near `x`, then `X x = 0` exactly when `x` is a critical point
of `f`. -/
theorem IsGradientLikeAt.eq_zero_iff {x : M} (h : IsGradientLikeAt f X x) :
    X x = 0 ↔ x ∈ criticalPoints 𝓘(ℝ, E) f := by
  obtain ⟨U, hU, g, c, hc, hg⟩ := (isGradientLikeAt_def f X x).1 h
  exact eq_zero_iff_mem_criticalPoints_of_mul_le g.toRiemannianMetric hc
    (hg x (mem_of_mem_nhds hU))

/-- If `X` is gradient-like for `f` near `x` and `x` is not a critical point of `f`, then
`df_x (X x) > 0`. -/
theorem IsGradientLikeAt.mvfderiv_apply_pos {x : M} (h : IsGradientLikeAt f X x)
    (hx : x ∉ criticalPoints 𝓘(ℝ, E) f) : 0 < mvfderiv 𝓘(ℝ, E) f x (X x) := by
  obtain ⟨U, hU, g, c, hc, hg⟩ := (isGradientLikeAt_def f X x).1 h
  exact mvfderiv_apply_pos_of_mul_le g.toRiemannianMetric hc (hg x (mem_of_mem_nhds hU)) hx

/-- If `X` is gradient-like for `f` near `x`, then `df_x (X x) ≥ 0`. -/
theorem IsGradientLikeAt.mvfderiv_apply_nonneg {x : M} (h : IsGradientLikeAt f X x) :
    0 ≤ mvfderiv 𝓘(ℝ, E) f x (X x) := by
  by_cases hx : x ∈ criticalPoints 𝓘(ℝ, E) f
  · simp [mem_criticalPoints.1 hx]
  · exact (h.mvfderiv_apply_pos hx).le

/-- The inequality of `IsGradientLike` at `y`, with the constant `δ` and with a bilinear
form `s` on `T_y M` in place of the metric, put in a form that is convex in `s`: the bound
`‖grad f y‖ ^ 2 ≤ R` is replaced by `(df_y v) ^ 2 ≤ R * s v v` for all `v`. -/
private def gradientLikeCondition (f : M → ℝ) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (δ : ℝ)
    (y : M) : Set (TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) :=
  {s | (∀ v, 0 ≤ s v v) ∧ δ * s (X y) (X y) ≤ mvfderiv 𝓘(ℝ, E) f y (X y) ∧
    ∀ v, δ * mvfderiv 𝓘(ℝ, E) f y v ^ 2 ≤
      (mvfderiv 𝓘(ℝ, E) f y (X y) - δ * s (X y) (X y)) * s v v}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem convex_gradientLikeCondition (δ : ℝ) (y : M) :
    Convex ℝ (gradientLikeCondition f X δ y) := by
  rintro s ⟨hs₀, hs₁, hs₂⟩ t ⟨ht₀, ht₁, ht₂⟩ a b ha hb hab
  simp only [gradientLikeCondition, Set.mem_ofPred_eq, add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  set D := mvfderiv 𝓘(ℝ, E) f y (X y)
  refine ⟨fun v ↦ by have := hs₀ v; have := ht₀ v; positivity, ?_, fun v ↦ ?_⟩
  · have hD : D = a * D + b * D := by rw [← add_mul, hab, one_mul]
    nlinarith
  -- With `pᵢ = D - δ sᵢ (X, X) ≥ 0` and `qᵢ = sᵢ (v, v) ≥ 0`, this is `convex_setOfPred_le_mul`.
  have hp : D - δ * (a * s (X y) (X y) + b * t (X y) (X y)) =
      a * (D - δ * s (X y) (X y)) + b * (D - δ * t (X y) (X y)) := by
    linear_combination (-D) * hab
  rw [hp]
  have := convex_setOfPred_le_mul (δ * mvfderiv 𝓘(ℝ, E) f y v ^ 2)
    (x := (D - δ * s (X y) (X y), s v v)) ⟨sub_nonneg.2 hs₁, hs₀ v, hs₂ v⟩
    (y := (D - δ * t (X y) (X y), t v v)) ⟨sub_nonneg.2 ht₁, ht₀ v, ht₂ v⟩ ha hb hab
  simpa only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] using this.2.2

/-- For a metric `g`, the condition `gradientLikeCondition` on `g` at `y` is the inequality of
`SymplecticGeometry.IsGradientLike` at `y`. -/
private theorem inner_mem_gradientLikeCondition_iff
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {δ : ℝ} (hδ : 0 ≤ δ) (y : M) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    g.inner y ∈ gradientLikeCondition f X δ y ↔
      δ * (g.inner y (X y) (X y) + ‖mgradient 𝓘(ℝ, E) f y‖ ^ 2) ≤
        mvfderiv 𝓘(ℝ, E) f y (X y) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set G := mgradient 𝓘(ℝ, E) f y
  have hG : g.inner y G G = ‖G‖ ^ 2 := (g.norm_sq y G).symm
  have hDG : mvfderiv 𝓘(ℝ, E) f y G = ‖G‖ ^ 2 := by
    rw [mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq]
  constructor
  · rintro ⟨-, h₁, h₂⟩
    have h := h₂ G
    rw [hG, hDG] at h
    rcases (sq_nonneg ‖G‖).eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · have : δ * ‖G‖ ^ 2 ≤ mvfderiv 𝓘(ℝ, E) f y (X y) - δ * g.inner y (X y) (X y) :=
        le_of_mul_le_mul_right (by nlinarith) h0
      linarith
  · intro h
    refine ⟨fun v ↦ g.toRiemannianMetric.inner_self_nonneg y v,
      by nlinarith [sq_nonneg ‖G‖], fun v ↦ ?_⟩
    have hcs : mvfderiv 𝓘(ℝ, E) f y v ^ 2 ≤ ‖G‖ ^ 2 * g.inner y v v := by
      rw [← inner_mgradient, ← g.inner_eq, ← real_inner_self_eq_norm_sq, sq]
      exact real_inner_mul_inner_self_le G v
    have hvv : 0 ≤ g.inner y v v := g.toRiemannianMetric.inner_self_nonneg y v
    have hR : δ * ‖G‖ ^ 2 ≤ mvfderiv 𝓘(ℝ, E) f y (X y) - δ * g.inner y (X y) (X y) := by
      linarith
    calc δ * mvfderiv 𝓘(ℝ, E) f y v ^ 2 ≤ δ * ‖G‖ ^ 2 * g.inner y v v := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs hδ
      _ ≤ _ := mul_le_mul_of_nonneg_right hR hvv

/-- If the inequality of `IsGradientLike` holds at `y` for a metric `g` with a constant
`δ'`, then `g` satisfies `gradientLikeCondition` at `y` with any constant `δ ∈ [0, δ']`. -/
private theorem inner_mem_gradientLikeCondition_of_le
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδδ' : δ ≤ δ') {y : M}
    (h : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      δ' * (g.inner y (X y) (X y) + ‖mgradient 𝓘(ℝ, E) f y‖ ^ 2) ≤
        mvfderiv 𝓘(ℝ, E) f y (X y)) :
    g.inner y ∈ gradientLikeCondition f X δ y := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine (inner_mem_gradientLikeCondition_iff g hδ y).2
    ((mul_le_mul_of_nonneg_right hδδ' ?_).trans h)
  exact add_nonneg (g.toRiemannianMetric.inner_self_nonneg y (X y)) (sq_nonneg _)

/-- **Being gradient-like is a local condition.** On a σ-compact Hausdorff manifold, if `X` is
gradient-like for `f` near every point, then `X` is gradient-like for `f`. -/
theorem isGradientLike_of_forall_isGradientLikeAt [T2Space M] [SigmaCompactSpace M]
    (h : ∀ x : M, IsGradientLikeAt f X x) : IsGradientLike f X := by
  choose U hU g c hc hg using fun x ↦ (isGradientLikeAt_def f X x).1 (h x)
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) 𝓘(ℝ, E)
  -- A locally finite open refinement `V` of the interiors of the sets `U x`.
  obtain ⟨V, hVo, hVcov, hVlf, hVU⟩ := precise_refinement (fun x ↦ interior (U x))
    (fun _ ↦ isOpen_interior)
    (iUnion_eq_univ_iff.2 fun x ↦ ⟨x, mem_interior_iff_mem_nhds.2 (hU x)⟩)
  -- A continuous `δ > 0` with `δ ≤ c x` on `V x` for every `x`.
  obtain ⟨δ, hδ₀, hδc⟩ := hVlf.closure.exists_continuous_pos_lt (fun _ ↦ isClosed_closure)
    (ε := fun x _ ↦ c x) (fun _ ↦ continuousOn_const) fun x _ _ ↦ hc x
  have hδ (y : M) : 0 < δ y ∧ ∀ x, y ∈ V x → δ y ≤ c x :=
    ⟨hδ₀ y, fun x hy ↦ (hδc x y (subset_closure hy)).le⟩
  -- Glue the metrics `g x`, under the fibrewise condition with constant `δ`, which is convex.
  obtain ⟨G, hG⟩ := exists_contMDiffRiemannianMetric_inner_mem_of_local
    (IB := 𝓘(ℝ, E)) (n := ⊤) (F := E) (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
    (c := fun y ↦ gradientLikeCondition f X (δ y) y)
    (fun y ↦ convex_gradientLikeCondition (δ y) y) fun y₀ ↦ by
      obtain ⟨x, hx⟩ := mem_iUnion.1 (hVcov ▸ mem_univ y₀)
      refine ⟨V x, (hVo x).mem_nhds hx, (g x).inner, (g x).contMDiff.contMDiffOn,
        fun y hy ↦ ⟨⟨(g x).symm y, (g x).pos y⟩, inner_mem_gradientLikeCondition_of_le (g x)
          (hδ y).1.le ((hδ y).2 x hy) (hg x y (interior_subset (hVU x hy)))⟩⟩
  exact ⟨G, δ, δ.continuous, fun y ↦ (hδ y).1,
    fun y ↦ (inner_mem_gradientLikeCondition_iff G (hδ y).1.le y).1 (hG y)⟩

/-- **A global criterion on a normed space.** On a finite-dimensional real normed space `E`, a
field `X` is gradient-like for `f` if `c * (‖X x‖ ^ 2 + ‖df_x‖ ^ 2) ≤ df_x (X x)` for a constant
`c > 0` and every `x`, the norms being those of `E` and the operator norm. -/
theorem isGradientLike_of_mul_le {f : E → ℝ} {X : E → E} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * (‖X x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ≤ fderiv ℝ f x (X x)) :
    IsGradientLike f (fun x ↦ X x : (x : E) → TangentSpace 𝓘(ℝ, E) x) :=
  isGradientLike_of_forall_isGradientLikeAt fun _ ↦
    isGradientLikeAt_of_eventually_mul_le hc (.of_forall h)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The condition `gradientLikeCondition` is carried back along a linear map `L : T_x M → T_y M'`
that sends `X x` to `X' y` and through which `df_x` factors as `df'_y ∘ L`. -/
private theorem pullback_mem_gradientLikeCondition {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M']
    {f' : M' → ℝ} {X' : (y : M') → TangentSpace 𝓘(ℝ, E') y} {δ : ℝ} {x : M} {y : M'}
    (L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E') y)
    {t : TangentSpace 𝓘(ℝ, E') y →L[ℝ] TangentSpace 𝓘(ℝ, E') y →L[ℝ] ℝ}
    (ht : t ∈ gradientLikeCondition f' X' δ y) (hLX : L (X x) = X' y)
    (hdf : ∀ v, mvfderiv 𝓘(ℝ, E) f x v = mvfderiv 𝓘(ℝ, E') f' y (L v)) :
    (ContinuousLinearMap.precomp ℝ L).comp (t.comp L) ∈ gradientLikeCondition f X δ x := by
  obtain ⟨h₀, h₁, h₂⟩ := ht
  refine ⟨fun v ↦ ?_, ?_, fun v ↦ ?_⟩ <;>
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.precomp_apply, hdf, hLX]
  · exact h₀ (L v)
  · exact h₁
  · exact h₂ (L v)

/-- A gradient-like field is gradient-like near every point: near `x` its metric works with the
constant `δ x / 2`. -/
theorem IsGradientLike.isGradientLikeAt (hX : IsGradientLike f X) (x : M) :
    IsGradientLikeAt f X x := by
  obtain ⟨g, δ, hδc, hδ, h⟩ := hX
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine (isGradientLikeAt_def f X x).2 ⟨_,
    hδc.continuousAt.eventually (lt_mem_nhds (half_lt_self (hδ x))), g, δ x / 2,
    half_pos (hδ x), fun y hy ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_right (le_of_lt hy) ?_).trans (h y)
  exact add_nonneg (g.toRiemannianMetric.inner_self_nonneg y (X y)) (sq_nonneg _)

/-- **The local criterion through a local diffeomorphism.** Let `X'` be gradient-like for `f'`
near `y` in `M'`, and let `Φ : M' → M` be a smooth local diffeomorphism at `y` such that
`f ∘ Φ = f'` near `y` and `dΦ_{y'} (X' y') = X (Φ y')` for `y'` near `y`. Then `X` is
gradient-like for `f` near `Φ y`. -/
theorem IsGradientLikeAt.of_isLocalDiffeomorphAt [T2Space M]
    [SigmaCompactSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M']
    [IsManifold 𝓘(ℝ, E') ∞ M'] {f' : M' → ℝ} {X' : (y : M') → TangentSpace 𝓘(ℝ, E') y}
    {Φ : M' → M} {y : M'} (hX' : IsGradientLikeAt f' X' y)
    (hΦ : IsLocalDiffeomorphAt 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ Φ y) (hf : f ∘ Φ =ᶠ[𝓝 y] f')
    (hX : ∀ᶠ y' in 𝓝 y, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ y' (X' y') = X (Φ y')) :
    IsGradientLikeAt f X (Φ y) := by
  obtain ⟨U, hU, g', c, hc, hg'⟩ := (isGradientLikeAt_def f' X' y).1 hX'
  set Ψ := hΦ.localInverse
  -- The conditions that hold near `y`, read near `Φ y` through the local inverse `Ψ`.
  have hev : ∀ᶠ y' in 𝓝 y, IsLocalDiffeomorphAt 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ Φ y' ∧ y' ∈ U ∧
      f ∘ Φ =ᶠ[𝓝 y'] f' ∧ mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ y' (X' y') = X (Φ y') :=
    hΦ.eventually.and (Filter.Eventually.and hU (hf.eventuallyEq_nhds.and hX))
  obtain ⟨V, hVP, hVo, hyV⟩ := eventually_nhds_iff.1 <| Filter.Eventually.and
    (p := (· ∈ Ψ.source)) (hΦ.localInverse_open_source.mem_nhds hΦ.localInverse_mem_source)
    (hΦ.tendsto_localInverse.eventually hev : ∀ᶠ x in 𝓝 (Φ y), _)
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) 𝓘(ℝ, E)
  obtain ⟨K, hK, hKc, hKV⟩ := exists_mem_nhds_isClosed_subset (hVo.mem_nhds hyV)
  obtain ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  -- On `K`, glue under the fibrewise condition with constant `c`; elsewhere, impose nothing.
  obtain ⟨G, hG⟩ := exists_contMDiffRiemannianMetric_inner_mem_of_local
    (IB := 𝓘(ℝ, E)) (n := ⊤) (F := E) (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
    (c := fun x ↦ {s | x ∈ K → s ∈ gradientLikeCondition f X c x})
    (fun x ↦ by
      by_cases hx : x ∈ K
      · simpa [hx] using convex_gradientLikeCondition c x
      · simpa [hx] using convex_univ) fun x₀ ↦ by
      by_cases hx₀ : x₀ ∈ K
      swap
      · exact ⟨Kᶜ, hKc.isOpen_compl.mem_nhds hx₀, g₀.inner, g₀.contMDiff.contMDiffOn,
          fun b hb ↦ ⟨⟨g₀.symm b, g₀.pos b⟩, fun h ↦ (hb h).elim⟩⟩
      -- Near `K`, the metric `g'` pushed forward along `Φ`, that is pulled back along `Ψ`.
      refine ⟨V, hVo.mem_nhds (hKV hx₀), _, (Ψ.contMDiffOn_pullback g' (by simp)).mono
        fun b hb ↦ (hVP b hb).1, fun b hb ↦ ?_⟩
      obtain ⟨hbs, hloc, hcb, hfb, hXb⟩ := hVP b hb
      have hΦΨ : Φ (Ψ b) = b := hΦ.localInverse_right_inv hbs
      have hinv (w : TangentSpace 𝓘(ℝ, E) b) :
          mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ (Ψ b) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') Ψ b w) = w :=
        hΦ.mfderiv_apply_mfderiv_localInverse_apply (by simp) hbs w
      refine ⟨⟨fun v w ↦ by simp [g'.symm], fun v hv ↦
        Ψ.pullback_apply_self_pos g' (by simp) hbs hv⟩, fun _ ↦ ?_⟩
      refine pullback_mem_gradientLikeCondition _
        (inner_mem_gradientLikeCondition_of_le g' hc.le le_rfl (hg' (Ψ b) hcb)) ?_ fun v ↦ ?_
      · exact (hloc.isInvertible_mfderiv (by simp)).injective (by rw [hinv, hXb, hΦΨ])
      · rw [← hfb.mvfderiv_eq, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
          hloc.mfderiv_comp (by simp), ContinuousLinearMap.comp_apply, hinv, hΦΨ]
  exact (isGradientLikeAt_def f X (Φ y)).2 ⟨K, hK, G, c, hc, fun x hx ↦
    (inner_mem_gradientLikeCondition_iff G hc.le x).1 (hG x hx)⟩

/-- **The local criterion through a local diffeomorphism**, for a field that is gradient-like on
all of `M'`. Let `X'` be gradient-like for `f'` on `M'`, and let `Φ : M' → M` be a smooth local
diffeomorphism at `y` such that `f ∘ Φ = f'` near `y` and `dΦ_{y'} (X' y') = X (Φ y')` for `y'`
near `y`. Then `X` is gradient-like for `f` near `Φ y`. -/
theorem IsGradientLike.isGradientLikeAt_of_isLocalDiffeomorphAt [T2Space M]
    [SigmaCompactSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M']
    [IsManifold 𝓘(ℝ, E') ∞ M'] {f' : M' → ℝ} {X' : (y : M') → TangentSpace 𝓘(ℝ, E') y}
    (hX' : IsGradientLike f' X') {Φ : M' → M} {y : M'}
    (hΦ : IsLocalDiffeomorphAt 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ Φ y) (hf : f ∘ Φ =ᶠ[𝓝 y] f')
    (hX : ∀ᶠ y' in 𝓝 y, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) Φ y' (X' y') = X (Φ y')) :
    IsGradientLikeAt f X (Φ y) :=
  (hX'.isGradientLikeAt y).of_isLocalDiffeomorphAt hΦ hf hX

/-- **The local criterion on an open subset.** Let `X'` be gradient-like for `f'` on an open
subset `U` of `M`, seen as a manifold. If `f = f'` and `X = X'` at the points of `U`, then `X`
is gradient-like for `f` near each point of `U`. -/
theorem IsGradientLike.isGradientLikeAt_subtypeVal [T2Space M] [SigmaCompactSpace M]
    {U : TopologicalSpace.Opens M} {f' : U → ℝ} {X' : (y : U) → TangentSpace 𝓘(ℝ, E) y}
    (hX' : IsGradientLike f' X') (hf : ∀ y : U, f y = f' y) (hX : ∀ y : U, X y = X' y)
    (x : U) : IsGradientLikeAt f X x :=
  hX'.isGradientLikeAt_of_isLocalDiffeomorphAt (isLocalDiffeomorph_subtype_val x)
    (.of_forall hf) (.of_forall fun y ↦ by rw [mfderiv_subtype_val_apply, hX])

/-- Near a point `x` with `df_x (X x) > 0`, the inequality of `IsGradientLike` holds for
every smooth metric `g` with some constant `c > 0`, when `f` is `C¹` at `x` and `X` is continuous
at `x`. -/
theorem exists_nhds_mul_le_of_mvfderiv_apply_pos
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 f x)
    (hX : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 0 (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) x)
    (hx : 0 < mvfderiv 𝓘(ℝ, E) f x (X x)) :
    ∃ U ∈ 𝓝 x, ∃ c : ℝ, 0 < c ∧
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ y ∈ U, c * (g.inner y (X y) (X y) + ‖mgradient 𝓘(ℝ, E) f y‖ ^ 2) ≤
        mvfderiv 𝓘(ℝ, E) f y (X y) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  have hX' := hX.continuousAt
  have hXX : ContinuousAt (fun y ↦ g.inner y (X y) (X y)) x :=
    g.toContinuousRiemannianMetric.continuousAt_inner (b := id) hX' hX'
  have hP : ContinuousAt (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (X y)) x :=
    (ContMDiffAt.comp (g := fun q : TangentBundle 𝓘(ℝ, E) M ↦ mvfderiv 𝓘(ℝ, E) f q.proj q.snd) x
      (ContMDiffAt.contMDiffAt_mvfderiv_apply (p := (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M))
        (m := 0) hf le_rfl) hX).continuousAt
  have hQ : ContinuousAt
      (fun y ↦ g.inner y (X y) (X y) + ‖mgradient 𝓘(ℝ, E) f y‖ ^ 2) x :=
    hXX.add (continuousAt_norm_sq_mgradient hf)
  set P₀ := mvfderiv 𝓘(ℝ, E) f x (X x)
  set Q₀ := g.inner x (X x) (X x) + ‖mgradient 𝓘(ℝ, E) f x‖ ^ 2
  have hQ₀ : 0 ≤ Q₀ :=
    add_nonneg (g.toRiemannianMetric.inner_self_nonneg x (X x)) (sq_nonneg _)
  refine ⟨_, Filter.inter_mem (hP.eventually (lt_mem_nhds (half_lt_self hx)))
    (hQ.eventually (gt_mem_nhds (lt_add_one Q₀))), P₀ / (2 * (Q₀ + 1)), by positivity,
    fun y ⟨hPy, hQy⟩ ↦ ?_⟩
  calc P₀ / (2 * (Q₀ + 1)) * (g.inner y (X y) (X y) + ‖mgradient 𝓘(ℝ, E) f y‖ ^ 2)
      ≤ P₀ / (2 * (Q₀ + 1)) * (Q₀ + 1) :=
        mul_le_mul_of_nonneg_left (le_of_lt hQy) (by positivity)
    _ = P₀ / 2 := by field_simp
    _ ≤ mvfderiv 𝓘(ℝ, E) f y (X y) := le_of_lt hPy

/-- On a σ-compact Hausdorff manifold, `X` is gradient-like for `f` near every point `x` with
`df_x (X x) > 0`, when `f` is `C¹` at `x` and `X` is continuous at `x`. With
`isGradientLike_of_forall_isGradientLikeAt`, this leaves only the critical points of `f`
to check. -/
theorem isGradientLikeAt_of_mvfderiv_apply_pos [T2Space M] [SigmaCompactSpace M] {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 f x)
    (hX : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 0 (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) x)
    (hx : 0 < mvfderiv 𝓘(ℝ, E) f x (X x)) : IsGradientLikeAt f X x := by
  obtain ⟨g⟩ : Nonempty
      (ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) :=
    nonempty_contMDiffRiemannianMetric
  obtain ⟨U, hU, c, hc, h⟩ := exists_nhds_mul_le_of_mvfderiv_apply_pos g hf hX hx
  exact (isGradientLikeAt_def f X x).2 ⟨U, hU, g, c, hc, h⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The condition `gradientLikeCondition` passes from a form `t` to a form `s` with
`l * s ≤ t ≤ L * s` with `L > 0`, for a constant `δ ≥ 0` with `δ ≤ δ' * l` and `δ * L ≤ δ'`. -/
private theorem mem_gradientLikeCondition_of_mul_le_of_le_mul {δ δ' l L : ℝ} {y : M}
    {s t : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ}
    (ht : t ∈ gradientLikeCondition f X δ' y) (hL : 0 < L)
    (hst : ∀ v, l * s v v ≤ t v v) (hts : ∀ v, t v v ≤ L * s v v)
    (hδ : 0 ≤ δ) (hδl : δ ≤ δ' * l) (hδL : δ * L ≤ δ') :
    s ∈ gradientLikeCondition f X δ y := by
  obtain ⟨h₀, h₁, h₂⟩ := ht
  set D := mvfderiv 𝓘(ℝ, E) f y (X y)
  have hs₀ (v) : 0 ≤ s v v := nonneg_of_mul_nonneg_right ((h₀ v).trans (hts v)) hL
  have hδ' : 0 ≤ δ' := (mul_nonneg hδ hL.le).trans hδL
  have hXX : δ * s (X y) (X y) ≤ δ' * t (X y) (X y) :=
    calc δ * s (X y) (X y) ≤ δ' * l * s (X y) (X y) :=
          mul_le_mul_of_nonneg_right hδl (hs₀ _)
      _ = δ' * (l * s (X y) (X y)) := mul_assoc _ _ _
      _ ≤ δ' * t (X y) (X y) := mul_le_mul_of_nonneg_left (hst _) hδ'
  refine ⟨hs₀, hXX.trans h₁, fun v ↦ le_of_mul_le_mul_left ?_ hL⟩
  calc L * (δ * mvfderiv 𝓘(ℝ, E) f y v ^ 2) = δ * L * mvfderiv 𝓘(ℝ, E) f y v ^ 2 := by ring
    _ ≤ δ' * mvfderiv 𝓘(ℝ, E) f y v ^ 2 := mul_le_mul_of_nonneg_right hδL (sq_nonneg _)
    _ ≤ (D - δ' * t (X y) (X y)) * t v v := h₂ v
    _ ≤ (D - δ * s (X y) (X y)) * (L * s v v) :=
      mul_le_mul (by linarith) (hts v) (h₀ v) (by linarith)
    _ = L * ((D - δ * s (X y) (X y)) * s v v) := by ring

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The condition `gradientLikeCondition` on a form `s` with a constant `δ ≥ 0` is convex in the
function: it holds for `f` at `y` if it holds for `f₁` and `f₂` and `df_y = a df₁_y + b df₂_y`
with `a, b ≥ 0` and `a + b = 1`. -/
private theorem mem_gradientLikeCondition_of_mvfderiv_eq {f₁ f₂ : M → ℝ} {δ a b : ℝ} {y : M}
    {s : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ}
    (h₁ : s ∈ gradientLikeCondition f₁ X δ y) (h₂ : s ∈ gradientLikeCondition f₂ X δ y)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hf : mvfderiv 𝓘(ℝ, E) f y = a • mvfderiv 𝓘(ℝ, E) f₁ y + b • mvfderiv 𝓘(ℝ, E) f₂ y) :
    s ∈ gradientLikeCondition f X δ y := by
  obtain ⟨hs₀, h₁₁, h₁₂⟩ := h₁
  obtain ⟨-, h₂₁, h₂₂⟩ := h₂
  set S := s (X y) (X y)
  have hS : δ * S = a * (δ * S) + b * (δ * S) := by linear_combination (-(δ * S)) * hab
  simp only [gradientLikeCondition, mem_ofPred_eq, hf, add_apply, smul_apply, smul_eq_mul]
  refine ⟨hs₀, by nlinarith, fun v ↦ ?_⟩
  set u := mvfderiv 𝓘(ℝ, E) f₁ y v
  set w := mvfderiv 𝓘(ℝ, E) f₂ y v
  -- The square is convex: `(a u + b w) ^ 2 ≤ a u ^ 2 + b w ^ 2`.
  have hsq : (a * u + b * w) ^ 2 ≤ a * u ^ 2 + b * w ^ 2 := by
    have : a * u ^ 2 + b * w ^ 2 - (a * u + b * w) ^ 2 = a * b * (u - w) ^ 2 := by
      linear_combination (-(a * u ^ 2 + b * w ^ 2)) * hab
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - w))]
  calc δ * (a * u + b * w) ^ 2 ≤ a * (δ * u ^ 2) + b * (δ * w ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hsq hδ]
    _ ≤ a * ((mvfderiv 𝓘(ℝ, E) f₁ y (X y) - δ * S) * s v v) +
        b * ((mvfderiv 𝓘(ℝ, E) f₂ y (X y) - δ * S) * s v v) :=
      add_le_add (mul_le_mul_of_nonneg_left (h₁₂ v) ha) (mul_le_mul_of_nonneg_left (h₂₂ v) hb)
    _ = _ := by linear_combination (-(δ * S * s v v)) * hab

/-- On a σ-compact Hausdorff manifold, `X` is gradient-like for `f` exactly when it is
gradient-like for `f` near every point. -/
theorem isGradientLike_iff_forall_isGradientLikeAt [T2Space M] [SigmaCompactSpace M] :
    IsGradientLike f X ↔ ∀ x, IsGradientLikeAt f X x :=
  ⟨IsGradientLike.isGradientLikeAt, isGradientLike_of_forall_isGradientLikeAt⟩

/-- If `X₁` is gradient-like for `f₁` and `X₂` is gradient-like for `f₂` near `x`, then on some
neighbourhood of `x` one smooth metric satisfies `gradientLikeCondition` for both pairs with one
constant `c > 0`: the metric of `X₂` is compared with that of `X₁` on a compact neighbourhood. -/
private theorem exists_forall_mem_gradientLikeCondition_and {f₁ f₂ : M → ℝ}
    {X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {x : M}
    (h₁ : IsGradientLikeAt f₁ X₁ x) (h₂ : IsGradientLikeAt f₂ X₂ x) :
    ∃ K ∈ 𝓝 x,
      ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x),
      ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K,
        g.inner y ∈ gradientLikeCondition f₁ X₁ c y ∧
          g.inner y ∈ gradientLikeCondition f₂ X₂ c y := by
  obtain ⟨U₁, hU₁, g₁, c₁, hc₁, H₁⟩ := (isGradientLikeAt_def f₁ X₁ x).1 h₁
  obtain ⟨U₂, hU₂, g₂, c₂, hc₂, H₂⟩ := (isGradientLikeAt_def f₂ X₂ x).1 h₂
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) 𝓘(ℝ, E)
  -- A compact neighbourhood `K` of `x` inside `U₁ ∩ U₂`.
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (Filter.inter_mem hU₁ hU₂)
  -- On `K`, the metric `g₂` is comparable to `g₁`, which serves for both pairs.
  obtain ⟨l, hl, L, hL, hg⟩ :=
    g₂.toContinuousRiemannianMetric.exists_mul_inner_le_inner_and_inner_le_mul_inner
      g₁.toContinuousRiemannianMetric hKc
  simp only [ContMDiffRiemannianMetric.toContinuousRiemannianMetric_inner] at hg
  set c := min c₁ (min (c₂ * l) (c₂ / L))
  have hc : 0 < c := lt_min hc₁ (lt_min (mul_pos hc₂ hl) (div_pos hc₂ hL))
  refine ⟨K, hK, g₁, c, hc, fun y hy ↦ ?_⟩
  obtain ⟨hy₁, hy₂⟩ := hKU hy
  exact ⟨inner_mem_gradientLikeCondition_of_le g₁ hc.le (min_le_left _ _) (H₁ y hy₁),
    mem_gradientLikeCondition_of_mul_le_of_le_mul
      (inner_mem_gradientLikeCondition_of_le g₂ hc₂.le le_rfl (H₂ y hy₂)) hL
      (fun v ↦ (hg y hy v).1) (fun v ↦ (hg y hy v).2) hc.le
      ((min_le_right _ _).trans (min_le_left _ _))
      ((le_div_iff₀ hL).1 ((min_le_right _ _).trans (min_le_right _ _)))⟩

/-- **Convex combinations of functions, locally.** If `f₁` and `f₂` are differentiable near `x`
and `X` is gradient-like for each of them near `x`, then `X` is gradient-like near `x` for every
function `(1 - s) • f₁ + s • f₂` with `s ∈ [0, 1]`. -/
theorem IsGradientLikeAt.one_sub_smul_add_smul {f₁ f₂ : M → ℝ} {x : M}
    (h₁ : IsGradientLikeAt f₁ X x) (h₂ : IsGradientLikeAt f₂ X x)
    (hf₁ : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f₁ y)
    (hf₂ : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f₂ y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsGradientLikeAt ((1 - s) • f₁ + s • f₂) X x := by
  obtain ⟨K, hK, g, c, hc, H⟩ := exists_forall_mem_gradientLikeCondition_and h₁ h₂
  obtain ⟨hs₀, hs₁⟩ := hs
  refine (isGradientLikeAt_def _ X x).2
    ⟨K ∩ {y | MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f₁ y ∧ MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f₂ y},
      Filter.inter_mem hK (hf₁.and hf₂), g, c, hc, fun y ⟨hy, hd₁, hd₂⟩ ↦ ?_⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine (inner_mem_gradientLikeCondition_iff g hc.le y).1 <|
    mem_gradientLikeCondition_of_mvfderiv_eq (H y hy).1 (H y hy).2
      hc.le (sub_nonneg.2 hs₁) hs₀ (sub_add_cancel 1 s) ?_
  rw [mvfderiv_add (hd₁.const_smul _) (hd₂.const_smul _), mvfderiv_const_smul_field,
    mvfderiv_const_smul_field]

/-- **Convex combinations of functions.** On a σ-compact Hausdorff manifold, a field that is
gradient-like for two differentiable functions `f₁` and `f₂` is gradient-like for
`(1 - s) • f₁ + s • f₂` for every `s ∈ [0, 1]`. -/
theorem IsGradientLike.one_sub_smul_add_smul [T2Space M] [SigmaCompactSpace M] {f₁ f₂ : M → ℝ}
    (h₁ : IsGradientLike f₁ X) (h₂ : IsGradientLike f₂ X)
    (hf₁ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f₁) (hf₂ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f₂) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsGradientLike ((1 - s) • f₁ + s • f₂) X :=
  isGradientLike_of_forall_isGradientLikeAt fun x ↦
    (h₁.isGradientLikeAt x).one_sub_smul_add_smul (h₂.isGradientLikeAt x) (.of_forall hf₁)
      (.of_forall hf₂) hs

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The condition `gradientLikeCondition` on a form `s` with a constant `δ ≥ 0` is convex in the
field: it holds for `a • X + b • X'` at `y` if it holds for `X` and `X'`, with `a, b ≥ 0` and
`a + b = 1`. -/
private theorem mem_gradientLikeCondition_smul_add_smul {X' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {δ a b : ℝ} {y : M} {s : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ}
    (h : s ∈ gradientLikeCondition f X δ y) (h' : s ∈ gradientLikeCondition f X' δ y)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    s ∈ gradientLikeCondition f (fun x ↦ a • X x + b • X' x) δ y := by
  obtain ⟨hs₀, h₁, h₂⟩ := h
  obtain ⟨-, h₁', h₂'⟩ := h'
  set u := X y
  set w := X' y
  set D := mvfderiv 𝓘(ℝ, E) f y
  -- The quadratic form of `s` is convex, since `s` is nonnegative on the diagonal.
  have hQ : s (a • u + b • w) (a • u + b • w) ≤ a * s u u + b * s w w := by
    have := (LinearMap.convexOn_re_apply_self (𝕜 := ℝ) (a := s.toLinearMap₁₂)
      (by simpa using hs₀)).2 (Set.mem_univ u) (Set.mem_univ w) ha hb hab
    simpa using this
  have hR : a * (D u - δ * s u u) + b * (D w - δ * s w w) ≤
      D (a • u + b • w) - δ * s (a • u + b • w) (a • u + b • w) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hQ hδ]
  refine ⟨hs₀, ?_, fun v ↦ ?_⟩
  · nlinarith [mul_nonneg ha (sub_nonneg.2 h₁), mul_nonneg hb (sub_nonneg.2 h₁')]
  · calc δ * D v ^ 2 = a * (δ * D v ^ 2) + b * (δ * D v ^ 2) := by
          linear_combination (-(δ * D v ^ 2)) * hab
      _ ≤ a * ((D u - δ * s u u) * s v v) + b * ((D w - δ * s w w) * s v v) :=
        add_le_add (mul_le_mul_of_nonneg_left (h₂ v) ha) (mul_le_mul_of_nonneg_left (h₂' v) hb)
      _ = (a * (D u - δ * s u u) + b * (D w - δ * s w w)) * s v v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hR (hs₀ v)

/-- **Convex combinations of fields, locally, with a common constant.** If `X` and `X'` are
gradient-like for `f` near `x`, then there are a neighbourhood `U` of `x`, a smooth metric `g` and
a constant `c > 0` with which every field `(1 - s) • X + s • X'`, `s ∈ [0, 1]`, satisfies the
inequality of `SymplecticGeometry.IsGradientLikeAt` on `U`. -/
theorem IsGradientLikeAt.exists_forall_one_sub_smul_add_smul_right
    {X' : (x : M) → TangentSpace 𝓘(ℝ, E) x} {x : M}
    (h : IsGradientLikeAt f X x) (h' : IsGradientLikeAt f X' x) :
    ∃ U ∈ 𝓝 x,
      ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x),
      ∃ c : ℝ, 0 < c ∧
        letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ U,
          c * (g.inner y ((1 - s) • X y + s • X' y) ((1 - s) • X y + s • X' y) +
            ‖mgradient 𝓘(ℝ, E) f y‖ ^ 2) ≤ mvfderiv 𝓘(ℝ, E) f y ((1 - s) • X y + s • X' y) := by
  obtain ⟨K, hK, g, c, hc, H⟩ := exists_forall_mem_gradientLikeCondition_and h h'
  refine ⟨K, hK, g, c, hc, fun s ⟨hs₀, hs₁⟩ y hy ↦ ?_⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact (inner_mem_gradientLikeCondition_iff (X := fun y ↦ (1 - s) • X y + s • X' y) g hc.le
    y).1 <| mem_gradientLikeCondition_smul_add_smul (H y hy).1 (H y hy).2
      hc.le (sub_nonneg.2 hs₁) hs₀ (sub_add_cancel 1 s)

/-- **Convex combinations of fields, locally.** If `X` and `X'` are gradient-like for `f` near
`x`, then so is every field `(1 - s) • X + s • X'` with `s ∈ [0, 1]`. -/
theorem IsGradientLikeAt.one_sub_smul_add_smul_right {X' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {x : M} (h : IsGradientLikeAt f X x) (h' : IsGradientLikeAt f X' x) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsGradientLikeAt f (fun y ↦ (1 - s) • X y + s • X' y) x := by
  obtain ⟨U, hU, g, c, hc, H⟩ := h.exists_forall_one_sub_smul_add_smul_right h'
  exact (isGradientLikeAt_def _ _ x).2 ⟨U, hU, g, c, hc, H s hs⟩

/-- **Convex combinations of fields.** On a σ-compact Hausdorff manifold, if `X` and `X'` are
gradient-like for `f`, then so is every field `(1 - s) • X + s • X'` with `s ∈ [0, 1]`. -/
theorem IsGradientLike.one_sub_smul_add_smul_right [T2Space M] [SigmaCompactSpace M]
    {X' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (h : IsGradientLike f X) (h' : IsGradientLike f X')
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : IsGradientLike f (fun y ↦ (1 - s) • X y + s • X' y) :=
  isGradientLike_of_forall_isGradientLikeAt fun x ↦
    (h.isGradientLikeAt x).one_sub_smul_add_smul_right (h'.isGradientLikeAt x) hs

/-- If `X₁` is gradient-like near `x` for `f₁` and `X₂` for `f₂`, then on some neighbourhood of
`x` one smooth metric `g` and one constant `c > 0` give the inequality of
`SymplecticGeometry.IsGradientLikeAt` for both pairs. -/
theorem IsGradientLikeAt.exists_forall_mul_le_and {f₁ f₂ : M → ℝ}
    {X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {x : M}
    (h₁ : IsGradientLikeAt f₁ X₁ x) (h₂ : IsGradientLikeAt f₂ X₂ x) :
    ∃ U ∈ 𝓝 x,
      ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x),
      ∃ c : ℝ, 0 < c ∧
        letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
        ∀ y ∈ U, c * (g.inner y (X₁ y) (X₁ y) + ‖mgradient 𝓘(ℝ, E) f₁ y‖ ^ 2) ≤
            mvfderiv 𝓘(ℝ, E) f₁ y (X₁ y) ∧
          c * (g.inner y (X₂ y) (X₂ y) + ‖mgradient 𝓘(ℝ, E) f₂ y‖ ^ 2) ≤
            mvfderiv 𝓘(ℝ, E) f₂ y (X₂ y) := by
  obtain ⟨K, hK, g, c, hc, H⟩ := exists_forall_mem_gradientLikeCondition_and h₁ h₂
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact ⟨K, hK, g, c, hc, fun y hy ↦
    ⟨(inner_mem_gradientLikeCondition_iff g hc.le y).1 (H y hy).1,
      (inner_mem_gradientLikeCondition_iff g hc.le y).1 (H y hy).2⟩⟩

/-- The pointwise estimate behind
`exists_isOpen_forall_isGradientLikeAt_of_norm_mvfderiv_sub_le`: if `X y` satisfies the
gradient-like inequality for `f₁` and `f₂` at `y` with the metric `g` and a constant `c > 0`, and
`(dG_y - ((1 - s) df₁_y + s df₂_y)) v` has square at most `e² g(v, v)` for every `v`, where
`s ∈ [0, 1]` and `16 e² ≤ c² g(X y, X y)`, then `X y` satisfies the inequality for `G` with the
constant `c / 2`. -/
private theorem mul_le_mvfderiv_apply_of_sq_sub_apply_le
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {f₁ f₂ G : M → ℝ} {y : M} {c s e : ℝ} (hc : 0 < c) (hs : s ∈ Icc (0 : ℝ) 1) (he : 0 ≤ e)
    (h₁ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      c * (g.inner y (X y) (X y) + ‖mgradient 𝓘(ℝ, E) f₁ y‖ ^ 2) ≤ mvfderiv 𝓘(ℝ, E) f₁ y (X y))
    (h₂ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      c * (g.inner y (X y) (X y) + ‖mgradient 𝓘(ℝ, E) f₂ y‖ ^ 2) ≤ mvfderiv 𝓘(ℝ, E) f₂ y (X y))
    (hG : ∀ v, ((mvfderiv 𝓘(ℝ, E) G y -
      ((1 - s) • mvfderiv 𝓘(ℝ, E) f₁ y + s • mvfderiv 𝓘(ℝ, E) f₂ y)) v) ^ 2 ≤
        e ^ 2 * g.inner y v v)
    (he₁ : 16 * e ^ 2 ≤ c ^ 2 * g.inner y (X y) (X y)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    c / 2 * (g.inner y (X y) (X y) + ‖mgradient 𝓘(ℝ, E) G y‖ ^ 2) ≤
      mvfderiv 𝓘(ℝ, E) G y (X y) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  simp only [norm_mgradient_eq_norm_mvfderiv, ← g.norm_sq] at h₁ h₂ he₁ hG ⊢
  set d := mvfderiv 𝓘(ℝ, E) G y -
    ((1 - s) • mvfderiv 𝓘(ℝ, E) f₁ y + s • mvfderiv 𝓘(ℝ, E) f₂ y) with hd
  have hr : 0 ≤ ‖X y‖ := norm_nonneg _
  -- The error has norm at most `e`, and `4 e ≤ c ‖X y‖`.
  have hDL : ‖d‖ ≤ e :=
    (ContinuousLinearMap.opNorm_le_iff he).2 fun v ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le_of_sq_le_sq (by rw [mul_pow]; exact hG v) (by positivity)
  have he₄ : 4 * e ≤ c * ‖X y‖ := (abs_le_of_sq_le_sq' (by nlinarith) (by positivity)).2
  -- The inequality for `f₁` forces `c² ‖X y‖ ≤ ‖X y‖`.
  have hc₂ : c * (c * ‖X y‖) ≤ ‖X y‖ :=
    (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.mul_norm_le_opNorm_of_mul_le_apply h₁) hc.le).trans
      (ContinuousLinearMap.mul_opNorm_le_norm_of_mul_le_apply h₁)
  have hconv := ContinuousLinearMap.mul_le_one_sub_smul_add_smul_apply hc.le hs h₁ h₂
  rw [← add_sub_cancel ((1 - s) • mvfderiv 𝓘(ℝ, E) f₁ y + s • mvfderiv 𝓘(ℝ, E) f₂ y)
    (mvfderiv 𝓘(ℝ, E) G y), ← hd]
  -- The error step, with `η = 0` if `X y = 0`, and `η = c² / 4` otherwise, where `c ≤ 1`.
  rcases hr.eq_or_lt with h0 | h0
  · refine ContinuousLinearMap.mul_le_add_apply (η := 0) hc hconv (by nlinarith [sq_nonneg c]) ?_
    rw [← h0] at he₄ ⊢
    nlinarith [mul_le_mul_of_nonneg_left hDL hc.le]
  · have hc1 : c ≤ 1 := by nlinarith
    exact ContinuousLinearMap.mul_le_add_apply (η := c ^ 2 / 4) hc hconv (by nlinarith [hc1])
      (by nlinarith [mul_le_mul_of_nonneg_left hDL hc.le])

/-- The local step of `exists_isOpen_forall_isGradientLikeAt_of_norm_mvfderiv_sub_le`.
Let `X` be gradient-like near `y` for `f₁` and `f₂`, and, unless `y ∈ O`, continuous at `y` and
nonzero there. Then near `y` one metric `h`, one constant `c > 0` and one bound `ε > 0` give the
inequality of `IsGradientLikeAt` for every function `G` whose differential at `z` differs
from `(1 - σ) df₁_z + σ df₂_z`, `σ ∈ [0, 1]`, by a form of norm at most `ε` for the metric `g`,
and equals it when `z ∈ O`. -/
private theorem exists_nhds_forall_mul_le_mvfderiv_apply
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {O : Set M} (hO : IsOpen O) {f₁ f₂ : M → ℝ} {y : M}
    (h₁ : IsGradientLikeAt f₁ X y) (h₂ : IsGradientLikeAt f₂ X y)
    (hX : y ∉ O → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 0
      (fun z ↦ (⟨z, X z⟩ : TangentBundle 𝓘(ℝ, E) M)) y ∧ X y ≠ 0) :
    ∃ W ∈ 𝓝 y,
      ∃ h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x),
      ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
        letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨h.toRiemannianMetric⟩
        ∀ z ∈ W, ∀ G : M → ℝ, ∀ σ ∈ Icc (0 : ℝ) 1,
          (∀ v, ((mvfderiv 𝓘(ℝ, E) G z -
            ((1 - σ) • mvfderiv 𝓘(ℝ, E) f₁ z + σ • mvfderiv 𝓘(ℝ, E) f₂ z)) v) ^ 2 ≤
              ε ^ 2 * g.inner z v v) →
          (z ∈ O → mvfderiv 𝓘(ℝ, E) G z =
            (1 - σ) • mvfderiv 𝓘(ℝ, E) f₁ z + σ • mvfderiv 𝓘(ℝ, E) f₂ z) →
          c * (h.inner z (X z) (X z) + ‖mgradient 𝓘(ℝ, E) G z‖ ^ 2) ≤
            mvfderiv 𝓘(ℝ, E) G z (X z) := by
  obtain ⟨U, hU, h, c, hc, H⟩ := h₁.exists_forall_mul_le_and h₂
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) 𝓘(ℝ, E)
  obtain ⟨C, hC, hCU, hCc⟩ := local_compact_nhds hU
  -- On the compact `C`, the metric `g` is bounded by `Λ h`.
  obtain ⟨_, _, Λ, hΛ, hgh⟩ :=
    g.toContinuousRiemannianMetric.exists_mul_inner_le_inner_and_inner_le_mul_inner
      h.toContinuousRiemannianMetric hCc
  simp only [ContMDiffRiemannianMetric.toContinuousRiemannianMetric_inner] at hgh
  by_cases hyO : y ∈ O
  · -- Near a point of `O`, the differential is not perturbed.
    refine ⟨C ∩ O, Filter.inter_mem hC (hO.mem_nhds hyO), h, c / 2, by positivity, 1, one_pos,
      fun z ⟨hzC, hzO⟩ G σ hσ _ hGO ↦ ?_⟩
    refine mul_le_mvfderiv_apply_of_sq_sub_apply_le h hc hσ le_rfl (H z (hCU hzC)).1
      (H z (hCU hzC)).2 (fun v ↦ by simp [hGO hzO]) ?_
    rw [zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (sq_nonneg c) (h.toRiemannianMetric.inner_self_nonneg z (X z))
  -- Away from `O`, `h (X, X)` stays above half its value `q > 0` at `y`.
  obtain ⟨hXc, hXy⟩ := hX hyO
  set q := h.inner y (X y) (X y)
  have hq : 0 < q := h.pos y (X y) hXy
  have hcont : ContinuousAt (fun z ↦ h.inner z (X z) (X z)) y :=
    h.toContinuousRiemannianMetric.continuousAt_inner (b := id) hXc.continuousAt
      hXc.continuousAt
  set ε := min 1 (c ^ 2 * q / (32 * Λ))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεq : ε * (32 * Λ) ≤ c ^ 2 * q := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨C ∩ {z | q / 2 < h.inner z (X z) (X z)},
    Filter.inter_mem hC (hcont.eventually (lt_mem_nhds (half_lt_self hq))), h, c / 2,
    by positivity, ε, hε, fun z ⟨hzC, hzq⟩ G σ hσ hG _ ↦ ?_⟩
  have hzq : q / 2 < h.inner z (X z) (X z) := hzq
  refine mul_le_mvfderiv_apply_of_sq_sub_apply_le (e := ε * √Λ) h hc hσ (by positivity)
    (H z (hCU hzC)).1 (H z (hCU hzC)).2 (fun v ↦ ?_) ?_
  · -- The perturbation has norm at most `ε √Λ` for `h`.
    rw [mul_pow, Real.sq_sqrt hΛ.le, mul_assoc]
    exact (hG v).trans (mul_le_mul_of_nonneg_left ((hgh z hzC v).2) (sq_nonneg ε))
  · rw [mul_pow, Real.sq_sqrt hΛ.le]
    nlinarith [mul_le_mul_of_nonneg_left hε₁ hε.le,
      mul_le_mul_of_nonneg_left hzq.le (sq_nonneg c)]

/-- **Small perturbations of convex combinations of functions along a compact set.** Let `K` be
compact and `O` open, `g` a smooth Riemannian metric, and `X` a field that is gradient-like for
`f₁` and for `f₂` near each point of `K`, and continuous and nonzero at each point of `K \ O`.
Then there are an open `V ⊇ K` and `ε > 0` such that `X` is gradient-like near each point of `V`
for every function `G : M → ℝ` for which, for some `s : M → ℝ` with values in `[0, 1]` on `V`,
the differential `dG_y` at each `y ∈ V` lies within `ε` of `(1 - s y) df₁_y + s y df₂_y` in the
norm of `g`, and equals it when `y ∈ O`. -/
theorem exists_isOpen_forall_isGradientLikeAt_of_norm_mvfderiv_sub_le
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) {f₁ f₂ : M → ℝ}
    (h₁ : ∀ y ∈ K, IsGradientLikeAt f₁ X y) (h₂ : ∀ y ∈ K, IsGradientLikeAt f₂ X y)
    (hX : ∀ y ∈ K \ O, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 0
      (fun z ↦ (⟨z, X z⟩ : TangentBundle 𝓘(ℝ, E) M)) y)
    (hX₀ : ∀ y ∈ K \ O, X y ≠ 0) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ G s : M → ℝ, (∀ y ∈ V, s y ∈ Icc (0 : ℝ) 1) →
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
        ∀ y ∈ V, ‖mvfderiv 𝓘(ℝ, E) G y -
          ((1 - s y) • mvfderiv 𝓘(ℝ, E) f₁ y + s y • mvfderiv 𝓘(ℝ, E) f₂ y)‖ ≤ ε) →
      (∀ y ∈ V ∩ O, mvfderiv 𝓘(ℝ, E) G y =
        (1 - s y) • mvfderiv 𝓘(ℝ, E) f₁ y + s y • mvfderiv 𝓘(ℝ, E) f₂ y) →
      ∀ y ∈ V, IsGradientLikeAt G X y := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine (hK.exists_isOpen_forall_of_forall_exists_isOpen (ι := (M → ℝ) × (M → ℝ))
    (A := fun y ε i ↦ i.2 y ∈ Icc (0 : ℝ) 1 ∧
      ‖mvfderiv 𝓘(ℝ, E) i.1 y -
        ((1 - i.2 y) • mvfderiv 𝓘(ℝ, E) f₁ y + i.2 y • mvfderiv 𝓘(ℝ, E) f₂ y)‖ ≤ ε ∧
      (y ∈ O → mvfderiv 𝓘(ℝ, E) i.1 y =
        (1 - i.2 y) • mvfderiv 𝓘(ℝ, E) f₁ y + i.2 y • mvfderiv 𝓘(ℝ, E) f₂ y))
    (C := fun y i ↦ IsGradientLikeAt i.1 X y)
    (fun _ _ _ _ hεε' h ↦ ⟨h.1, h.2.1.trans hεε', h.2.2⟩) fun y hy ↦ ?_).imp
    fun V ⟨hV, hKV, ε, hε, H⟩ ↦ ⟨hV, hKV, ε, hε, fun G s hs hG hGO ↦
      H (G, s) fun y hy ↦ ⟨hs y hy, hG y hy, fun hyO ↦ hGO y ⟨hy, hyO⟩⟩⟩
  obtain ⟨W, hW, h, c, hc, ε, hε, H⟩ :=
    exists_nhds_forall_mul_le_mvfderiv_apply g hO (h₁ y hy) (h₂ y hy)
      fun hyO ↦ ⟨hX y ⟨hy, hyO⟩, hX₀ y ⟨hy, hyO⟩⟩
  refine ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.2 hW, ε, hε, fun i hi x hx ↦
    (isGradientLikeAt_def i.1 X x).2 ⟨interior W, isOpen_interior.mem_nhds hx, h, c, hc,
      fun z hz ↦ ?_⟩⟩
  obtain ⟨hzs, hzG, hzO⟩ := hi z hz
  refine H z (interior_subset hz) i.1 (i.2 z) hzs (fun v ↦ ?_) hzO
  -- The bound on the operator norm gives the bound on each value.
  have hv := (ContinuousLinearMap.opNorm_le_iff hε.le).1 hzG v
  rw [Real.norm_eq_abs] at hv
  rw [← g.norm_sq, ← mul_pow]
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hv 2)

/-- The step at a point `y` off `O` of
`exists_isOpen_forall_isGradientLikeAt_one_sub_smul_add_smul_add`: if `X` and `X'` are
gradient-like for `f` near `y`, `f` is `C¹` at `y` and `y` is not a critical point of `f`, then
on some open `W ∋ y` every field `(1 - s) • X + s • X' + Z` with `s` in `[0, 1]` and `Z` small for
`g` is gradient-like for `f` near each point of `W`. -/
private theorem exists_isOpen_forall_isGradientLikeAt_add_of_notMem_criticalPoints
    {X' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) {y : M}
    (h : IsGradientLikeAt f X y) (h' : IsGradientLikeAt f X' y)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 f y) (hy : y ∉ criticalPoints 𝓘(ℝ, E) f) :
    ∃ W, IsOpen W ∧ y ∈ W ∧ ∃ ε > 0,
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ s : M → ℝ, (∀ x ∈ W, s x ∈ Icc (0 : ℝ) 1) →
      ∀ Z : (x : M) → TangentSpace 𝓘(ℝ, E) x, (∀ x ∈ W, ‖Z x‖ ≤ ε) →
        ∀ x ∈ W, IsGradientLikeAt f (fun y ↦ (1 - s y) • X y + s y • X' y + Z y) x := by
  obtain ⟨U, hU, g', c, hc, H⟩ := h.exists_forall_one_sub_smul_add_smul_right h'
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) 𝓘(ℝ, E)
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds hU
  -- On `K`, the metric `g'` of the convex combinations is at most a multiple of `g`.
  obtain ⟨_, -, C, hC, hgC⟩ :=
    g'.toContinuousRiemannianMetric.exists_mul_inner_le_inner_and_inner_le_mul_inner
      g.toContinuousRiemannianMetric hKc
  simp only [ContMDiffRiemannianMetric.toContinuousRiemannianMetric_inner] at hgC
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g'.toRiemannianMetric⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  -- The squared norm of the gradient for `g'` is positive at `y`, and continuous there.
  have hGy : 0 < ‖mgradient 𝓘(ℝ, E) f y‖ ^ 2 := by
    rw [sq_pos_iff, norm_ne_zero_iff, Ne, mgradient_eq_zero_iff]
    exact fun h ↦ hy (mem_criticalPoints.2 h)
  set q := ‖mgradient 𝓘(ℝ, E) f y‖ ^ 2 / 2
  obtain ⟨W, hWsub, hWo, hyW⟩ := mem_nhds_iff.1 (Filter.inter_mem hK
    ((continuousAt_norm_sq_mgradient hf).eventually
      (lt_mem_nhds (half_lt_self hGy))))
  set δ := min (c ^ 2 / 4) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  refine ⟨W, hWo, hyW, min 1 (δ ^ 2 * q / C), by positivity, fun s hs Z hZ x hx ↦ ?_⟩
  refine (isGradientLikeAt_def _ _ x).2 ⟨W, hWo.mem_nhds hx, g', c / 2, half_pos hc, fun p hp ↦ ?_⟩
  obtain ⟨hpK, hpG⟩ := hWsub hp
  -- The perturbation at `p`, measured with `g`, then with `g'`.
  have hZg : g.inner p (Z p) (Z p) ≤ δ ^ 2 * q / C := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    have hε := (hZ p hp).trans (min_le_right _ _)
    have hε₁ := (hZ p hp).trans (min_le_left _ _)
    rw [← g.norm_sq]
    nlinarith [norm_nonneg (Z p)]
  set G := mgradient 𝓘(ℝ, E) f p
  have hH := H (s p) (hs p hp) p (hKU hpK)
  have hZ' : ‖Z p‖ ^ 2 ≤ δ ^ 2 * ‖G‖ ^ 2 := by
    rw [g'.norm_sq]
    calc g'.inner p (Z p) (Z p) ≤ C * g.inner p (Z p) (Z p) := (hgC p hpK (Z p)).2
      _ ≤ C * (δ ^ 2 * q / C) := by gcongr
      _ = δ ^ 2 * q := by field_simp
      _ ≤ δ ^ 2 * ‖G‖ ^ 2 := by gcongr; exact hpG.le
  have hb : ‖Z p‖ ≤ δ * ‖G‖ :=
    pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 (by rwa [mul_pow])
  -- `δ ≤ 1` and `δ ≤ c² / 4` give `2 (δ + δ²) ≤ c²`.
  have hη : 2 * (δ + δ ^ 2) ≤ c ^ 2 := by
    nlinarith [min_le_left (c ^ 2 / 4) 1, min_le_right (c ^ 2 / 4) 1]
  rw [← g'.norm_sq] at hH ⊢
  rw [norm_mgradient_eq_norm_mvfderiv] at hH hb ⊢
  exact ContinuousLinearMap.mul_le_apply_add hc.le hH hη hb

/-- **Small perturbations of convex combinations of fields along a compact set.** Let `K` be
compact and `O` open, let `X` and `X'` be gradient-like for `f` near each point of `K`, and let
`f` be `C¹` and without critical points at the points of `K \ O`. For a smooth metric `g`, there
are an open `V ⊇ K` and `ε > 0` such that, for every function `s` with values in `[0, 1]` on `V`
and every field `Z` with `‖Z‖ ≤ ε` for `g` on `V` and `Z = 0` on `V ∩ O`, the field
`(1 - s) • X + s • X' + Z` is gradient-like for `f` near each point of `V`. -/
theorem exists_isOpen_forall_isGradientLikeAt_one_sub_smul_add_smul_add
    {X' : (x : M) → TangentSpace 𝓘(ℝ, E) x} {K O : Set M} (hK : IsCompact K) (hO : IsOpen O)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (hX : ∀ x ∈ K, IsGradientLikeAt f X x) (hX' : ∀ x ∈ K, IsGradientLikeAt f X' x)
    (hf : ∀ x ∈ K \ O, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 f x)
    (hcrit : ∀ x ∈ K \ O, x ∉ criticalPoints 𝓘(ℝ, E) f) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∃ ε > 0,
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ s : M → ℝ, (∀ x ∈ V, s x ∈ Icc (0 : ℝ) 1) →
      ∀ Z : (x : M) → TangentSpace 𝓘(ℝ, E) x, (∀ x ∈ V, ‖Z x‖ ≤ ε) → (∀ x ∈ V ∩ O, Z x = 0) →
        ∀ x ∈ V, IsGradientLikeAt f (fun y ↦ (1 - s y) • X y + s y • X' y + Z y) x := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine (hK.exists_isOpen_forall_of_forall_exists_isOpen
    (ι := (M → ℝ) × ((x : M) → TangentSpace 𝓘(ℝ, E) x))
    (A := fun x ε i ↦ i.1 x ∈ Icc (0 : ℝ) 1 ∧ ‖i.2 x‖ ≤ ε ∧ (x ∈ O → i.2 x = 0))
    (C := fun x i ↦ IsGradientLikeAt f (fun y ↦ (1 - i.1 y) • X y + i.1 y • X' y + i.2 y) x)
    (fun _ _ _ _ hεε' h ↦ ⟨h.1, h.2.1.trans hεε', h.2.2⟩) fun x hx ↦ ?_).imp
    fun V ⟨hV, hKV, ε, hε, H⟩ ↦ ⟨hV, hKV, ε, hε, fun s hs Z hZ hZO ↦
      H (s, Z) fun y hy ↦ ⟨hs y hy, hZ y hy, fun hyO ↦ hZO y ⟨hy, hyO⟩⟩⟩
  by_cases hxO : x ∈ O
  · -- Near a point of `O`, the field is not perturbed and the convex combinations suffice.
    obtain ⟨U, hU, g', c, hc, H⟩ := (hX x hx).exists_forall_one_sub_smul_add_smul_right (hX' x hx)
    obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1 (Filter.inter_mem hU (hO.mem_nhds hxO))
    refine ⟨W, hWo, hxW, 1, one_pos, fun i hi y hy ↦ (isGradientLikeAt_def _ _ y).2
      ⟨W, hWo.mem_nhds hy, g', c, hc, fun p hp ↦ ?_⟩⟩
    have hp' := hWsub hp
    simpa only [(hi p hp).2.2 hp'.2, add_zero] using H (i.1 p) (hi p hp).1 p hp'.1
  · obtain ⟨W, hWo, hxW, ε, hε, H⟩ :=
      exists_isOpen_forall_isGradientLikeAt_add_of_notMem_criticalPoints g (hX x hx) (hX' x hx)
        (hf x ⟨hx, hxO⟩) (hcrit x ⟨hx, hxO⟩)
    exact ⟨W, hWo, hxW, ε, hε, fun i hi ↦
      H i.1 (fun y hy ↦ (hi y hy).1) i.2 fun y hy ↦ (hi y hy).2.1⟩

end Local

section Flow

open Filter Topology

variable {Φ : Flow ℝ M}

/-- An integral curve of a field that is gradient-like for `f` near `γ t₀`, along which `f` is
constant near the time `t₀`, passes at `t₀` through a critical point of `f`. -/
theorem IsGradientLikeAt.mem_criticalPoints_of_eventuallyEq_const {γ : ℝ → M} {t₀ c : ℝ}
    (hX : IsGradientLikeAt f X (γ t₀)) (hγ : IsMIntegralCurveAt γ X t₀)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f (γ t₀)) (hfγ : f ∘ γ =ᶠ[𝓝 t₀] fun _ ↦ c) :
    γ t₀ ∈ criticalPoints 𝓘(ℝ, E) f := by
  by_contra h
  exact (hX.mvfderiv_apply_pos h).ne' <| (mvfderiv_apply_eq_mfderiv_apply ..).trans <|
    hγ.mfderiv_apply_eq_zero_of_eventuallyEq_const hf hfγ

namespace IsGradientLike

/-- A point along whose orbit `f` is constant is a critical point of `f`. -/
theorem mem_criticalPoints_of_forall_flow_apply_eq (hX : IsGradientLike f X) {z : M}
    (hz' : IsMIntegralCurve (fun t ↦ Φ t z) X) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f z)
    (hz : ∀ t, f (Φ t z) = f z) : z ∈ criticalPoints 𝓘(ℝ, E) f := by
  have h := (hX.isGradientLikeAt _).mem_criticalPoints_of_eventuallyEq_const
    (hz'.isMIntegralCurveAt 0) (by simpa only [Flow.map_zero_apply] using hf) (.of_forall hz)
  rwa [Flow.map_zero_apply] at h

/-- **Forward limit points of a gradient-like flow are critical.** If `Φ` is a flow of a
gradient-like field `X` for a differentiable `f`, every cluster point at `+∞` of an orbit of `Φ`
is a critical point of `f`. -/
theorem mem_criticalPoints_of_mapClusterPt_atTop (hX : IsGradientLike f X)
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) X) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f)
    {x z : M} (hz : MapClusterPt z atTop fun t ↦ Φ t x) : z ∈ criticalPoints 𝓘(ℝ, E) f :=
  hX.mem_criticalPoints_of_forall_flow_apply_eq (hΦ z) (hf z) fun t ↦ neg_inj.1 <|
    Flow.apply_flow_eq_of_mapClusterPt_of_antitone (g := -f)
      (fun _ _ h ↦ neg_le_neg (hX.monotone_comp (hΦ x) (fun _ ↦ hf _) h))
      hf.continuous.neg hz t

/-- **Backward limit points of a gradient-like flow are critical.** If `Φ` is a flow of a
gradient-like field `X` for a differentiable `f`, every cluster point at `-∞` of an orbit of `Φ`
is a critical point of `f`. -/
theorem mem_criticalPoints_of_mapClusterPt_atBot (hX : IsGradientLike f X)
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) X) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f)
    {x z : M} (hz : MapClusterPt z atBot fun t ↦ Φ t x) : z ∈ criticalPoints 𝓘(ℝ, E) f :=
  hX.mem_criticalPoints_of_forall_flow_apply_eq (hΦ z) (hf z) fun t ↦ neg_inj.1 <|
    Flow.apply_flow_eq_of_mapClusterPt_atBot_of_antitone (g := -f)
      (fun _ _ h ↦ neg_le_neg (hX.monotone_comp (hΦ x) (fun _ ↦ hf _) h))
      hf.continuous.neg hz t

/-- **Backward orbits in a compact region of a gradient-like flow.** Let `Φ` be a flow of a
gradient-like field `X` for a differentiable `f`, and `a, b` reals with `f ⁻¹' Icc a b` compact.
If `f x ≤ b`, then either `f (Φ t x) ≤ a` for some `t ≤ 0`, or the backward orbit of `x` has a
cluster point at `-∞`, and every such cluster point is a critical point of `f` in
`f ⁻¹' Icc a b`. -/
theorem exists_flow_apply_le_or_mapClusterPt_atBot (hX : IsGradientLike f X)
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) X) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f)
    {a b : ℝ} (hK : IsCompact (f ⁻¹' Icc a b)) {x : M} (hx : f x ≤ b) :
    (∃ t ≤ 0, f (Φ t x) ≤ a) ∨
      ((∃ z, MapClusterPt z atBot fun t ↦ Φ t x) ∧ ∀ z, MapClusterPt z atBot (fun t ↦ Φ t x) →
        z ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc a b) := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  simp only [not_exists, not_and, not_le] at h
  have hmem : ∀ᶠ t in atBot, Φ t x ∈ f ⁻¹' Icc a b :=
    (eventually_le_atBot 0).mono fun t ht ↦ ⟨(h t ht).le,
      (show f (Φ t x) ≤ f x by
        simpa only [Function.comp_apply, Flow.map_zero_apply] using
          hX.monotone_comp (hΦ x) (fun _ ↦ hf _) ht).trans hx⟩
  obtain ⟨z, -, hz⟩ := hK.exists_mapClusterPt_of_frequently hmem.frequently
  exact ⟨⟨z, hz⟩, fun z hz ↦ ⟨hX.mem_criticalPoints_of_mapClusterPt_atBot hΦ hf hz,
    (isClosed_Icc.preimage hf.continuous).mem_of_mapClusterPt hz hmem⟩⟩

/-- The forward orbit of a point of `{a ≤ f}` that stays in `{f ≤ b}` lies in `f ⁻¹' Icc a b`. -/
theorem mapsTo_flow_Ici_preimage_Icc (hX : IsGradientLike f X) {x : M}
    (hx' : IsMIntegralCurve (fun t ↦ Φ t x) X)
    (hf : ∀ t, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f (Φ t x)) {a b : ℝ} (hx : a ≤ f x)
    (hb : ∀ t, 0 ≤ t → f (Φ t x) ≤ b) :
    MapsTo (fun t ↦ Φ t x) (Ici 0) (f ⁻¹' Icc a b) := fun t (ht : 0 ≤ t) ↦ ⟨by
  exact hx.trans (by
    simpa only [Function.comp_apply, Flow.map_zero_apply] using hX.monotone_comp hx' hf ht),
    hb t ht⟩

/-- **Forward orbits in a compact region of a gradient-like flow.** Let `Φ` be a flow of a
gradient-like field `X` for a differentiable `f`, and `a, b` reals with `f ⁻¹' Icc a b` compact.
If `a ≤ f x` and `f (Φ t x) ≤ b` for all `t ≥ 0`, then the forward orbit of `x` has a cluster
point at `+∞`, and every such cluster point is a critical point of `f` in `f ⁻¹' Icc a b`. -/
theorem exists_mapClusterPt_atTop_of_isCompact (hX : IsGradientLike f X)
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) X) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f)
    {a b : ℝ} (hK : IsCompact (f ⁻¹' Icc a b)) {x : M} (hx : a ≤ f x)
    (hb : ∀ t, 0 ≤ t → f (Φ t x) ≤ b) :
    (∃ z, MapClusterPt z atTop fun t ↦ Φ t x) ∧ ∀ z, MapClusterPt z atTop (fun t ↦ Φ t x) →
      z ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc a b := by
  have hmem : ∀ᶠ t in atTop, Φ t x ∈ f ⁻¹' Icc a b :=
    (eventually_ge_atTop 0).mono fun t ht ↦
      hX.mapsTo_flow_Ici_preimage_Icc (hΦ x) (fun _ ↦ hf _) hx hb ht
  obtain ⟨z, -, hz⟩ := hK.exists_mapClusterPt_of_frequently hmem.frequently
  exact ⟨⟨z, hz⟩, fun z hz ↦ ⟨hX.mem_criticalPoints_of_mapClusterPt_atTop hΦ hf hz,
    (isClosed_Icc.preimage hf.continuous).mem_of_mapClusterPt hz hmem⟩⟩

/-- **Forward orbits in a compact region tend to a critical point.** Let `Φ` be a flow of a
gradient-like field `X` for a differentiable `f` on a Hausdorff manifold, and `a, b` reals such
that `f ⁻¹' Icc a b` is compact and contains finitely many critical points of `f`. If `a ≤ f x`
and `f (Φ t x) ≤ b` for all `t ≥ 0`, then `x` lies in the stable set of one of these critical
points. -/
theorem exists_mem_stableSet_of_isCompact [T2Space M] (hX : IsGradientLike f X)
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) X) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f)
    {a b : ℝ} (hK : IsCompact (f ⁻¹' Icc a b))
    (hfin : (criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc a b).Finite) {x : M} (hx : a ≤ f x)
    (hb : ∀ t, 0 ≤ t → f (Φ t x) ≤ b) :
    ∃ p ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc a b, x ∈ Φ.stableSet p := by
  obtain ⟨p, hp, hlim⟩ := exists_tendsto_atTop_of_setOf_mapClusterPt_subset hK
    (Φ.continuous_eval_const x).continuousOn
    (hX.mapsTo_flow_Ici_preimage_Icc (hΦ x) (fun _ ↦ hf _) hx hb) hfin
    (hX.exists_mapClusterPt_atTop_of_isCompact hΦ hf hK hx hb).2
  exact ⟨p, hp, Flow.mem_stableSet.2 hlim⟩

end IsGradientLike

end Flow

end SymplecticGeometry

end
