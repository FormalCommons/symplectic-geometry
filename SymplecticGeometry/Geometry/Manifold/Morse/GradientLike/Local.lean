/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Basic
import TauCeti.Topology.LocallyFinite.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Analysis.RCLike.SesquilinearForm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Topology.VectorBundle.Riemannian.Comparison
import SymplecticGeometry.Geometry.Manifold.Riemannian.Gradient.Basic
import SymplecticGeometry.Geometry.Manifold.Riemannian.NormedSpace
import SymplecticGeometry.Analysis.Convex.Mul
import SymplecticGeometry.Geometry.Manifold.Riemannian.PullbackPartialDiffeomorph
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Existence
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Gradient-like vector fields near a point

`SymplecticGeometry.IsGradientLikeAt f X x` says that the inequality defining
`SymplecticGeometry.IsGradientLike` holds on a neighbourhood of `x`, for some smooth Riemannian
metric and some constant `c > 0`. On a σ-compact Hausdorff manifold, `X` is gradient-like for `f`
exactly when this holds at every point. This file proves that locality, and the results that it
makes local: the convexity of the condition in the function and in the field, and its transport
along local diffeomorphisms.

## Main declarations

All names below are in the namespace `SymplecticGeometry`.

* `IsGradientLikeAt f X x`, with `isGradientLikeAt_def`. These points form an open set
  (`isOpen_setOfPred_isGradientLikeAt`). On a normed space, a constant `c > 0` with
  `c (‖X‖² + ‖df‖²) ≤ df(X)` near `x` suffices (`isGradientLikeAt_of_eventually_mul_le`).
* `IsGradientLikeAt.eq_zero_iff`: near a point where `X` is gradient-like, its zeros are the
  critical points of `f`, and `df(X) ≥ 0`, positive off the critical points
  (`IsGradientLikeAt.mvfderiv_apply_nonneg`, `_pos`), hence wherever `X` does not vanish
  (`IsGradientLikeAt.mvfderiv_apply_pos_of_ne_zero`). So two functions with a common
  gradient-like field have the same critical points, near a point
  (`IsGradientLikeAt.mem_criticalPoints_iff`) and globally (`IsGradientLike.criticalPoints_eq`);
  and a field that agrees with `X` off a set, and vanishes there only at critical points of `f`,
  creates no critical point (`IsGradientLike.criticalPoints_subset`).
* `isGradientLike_of_mul_le`: on a finite-dimensional normed space, a constant `c > 0`
  with `c (‖X‖² + ‖df‖²) ≤ df(X)` everywhere suffices, for the metric
  `riemannianMetricToEuclidean` carried over by `toEuclidean`.
* `isGradientLike_of_forall_isGradientLikeAt` and
  `IsGradientLike.isGradientLikeAt`: on a σ-compact Hausdorff manifold the condition is
  local, `isGradientLike_iff_forall_isGradientLikeAt`; so `Y` is gradient-like for `g` when, near
  each point, both agree with a gradient-like pair (`IsGradientLike.of_forall_exists_eventuallyEq`).
* `IsGradientLikeAt.one_sub_smul_add_smul` and
  `IsGradientLike.one_sub_smul_add_smul`: for a fixed field, the condition is convex in
  the function, near a point for differentiable functions, and globally. Near a point, one
  metric and one constant serve for two functions, each with its own field
  (`IsGradientLikeAt.exists_forall_mul_le_and`).
* `IsGradientLikeAt.one_sub_smul_add_smul_right` and
  `IsGradientLike.one_sub_smul_add_smul_right`: for a fixed function, the condition is
  convex in the field, near a point and globally. Near a point, one metric and one constant serve
  for the whole segment (`IsGradientLikeAt.exists_forall_one_sub_smul_add_smul_right`).
  So a field gradient-like for `f` blends, through a cutoff `χ` with values in `[0, 1]`, with one
  that is gradient-like near the support of `χ`
  (`IsGradientLike.one_sub_smul_add_smul_right_of_forall_mem_tsupport`).
  Gluing with the gradient of a smooth metric, a field gradient-like for `f` near a point agrees
  near it with one gradient-like for `f` everywhere
  (`IsGradientLikeAt.exists_isGradientLike_eventuallyEq`).
* `exists_nhds_mul_le_of_mvfderiv_apply_pos`: near a point where `df(X) > 0`, the
  inequality holds for every metric and a small constant, when `f` is `C¹` and `X` continuous.
  Hence `isGradientLikeAt_of_mvfderiv_apply_pos`: on a σ-compact Hausdorff manifold, `X`
  is gradient-like for `f` near such a point.
* `IsGradientLikeAt.of_isLocalDiffeomorphAt`: `X` is gradient-like for `f` near `Φ y` when,
  near `y`, a local diffeomorphism `Φ` carries a field gradient-like for `f'` near `y` to `X` and
  `f ∘ Φ = f'`. `IsGradientLike.isGradientLikeAt_of_isLocalDiffeomorphAt` is the case of a
  field gradient-like everywhere, and `IsGradientLike.isGradientLikeAt_subtypeVal` that of the
  inclusion of an open subset.

## Implementation notes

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

For `IsGradientLikeAt.of_isLocalDiffeomorphAt`, the metric near `Φ y` is the metric of the
field near `y` on `M'` pulled back along the local inverse `Ψ` of `Φ`, which is smooth and
positive definite on the source of `Ψ` (`PartialDiffeomorph.contMDiffOn_pullback`,
`PartialDiffeomorph.pullback_apply_self_pos`). The fibrewise condition with
a constant `c` is carried along `dΨ` from `M'` to `M`. It is imposed only on a closed
neighbourhood `K` of `Φ y`, and the gluing by
`TauCeti.exists_contMDiffRiemannianMetric_inner_mem_of_local` uses any metric off `K` (Tau Ceti's
`TauCeti.nonempty_contMDiffRiemannianMetric`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §9.3 (the gradient-like condition (9.9), with a constant `δ` where `IsGradientLike` allows a
  positive continuous function), and the proof of Lemma 12.9 (convex combinations of
  fields)
-/

public section

open Bundle Set
open scoped ContDiff Manifold Topology

open TauCeti TauCeti.Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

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
theorem isOpen_setOfPred_isGradientLikeAt : IsOpen {x | IsGradientLikeAt f X x} := by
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

/-- A field is gradient-like near `x` for `f + c`, for a constant `c`, exactly when it is for
`f`. -/
theorem isGradientLikeAt_add_const_iff {x : M} (c : ℝ) :
    IsGradientLikeAt (fun y ↦ f y + c) X x ↔ IsGradientLikeAt f X x := by
  simp only [isGradientLikeAt_def, mgradient_def, mvfderiv_add_const]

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

/-- If `X` is gradient-like near `x` both for `f` and for `g`, then `x` is a critical point of `f`
exactly when it is one of `g`: both say that `X x = 0`. -/
theorem IsGradientLikeAt.mem_criticalPoints_iff {g : M → ℝ} {x : M} (hf : IsGradientLikeAt f X x)
    (hg : IsGradientLikeAt g X x) :
    x ∈ criticalPoints 𝓘(ℝ, E) f ↔ x ∈ criticalPoints 𝓘(ℝ, E) g :=
  hf.eq_zero_iff.symm.trans hg.eq_zero_iff

/-- If `X` is gradient-like for `f` near `x` and `x` is not a critical point of `f`, then
`df_x (X x) > 0`. -/
theorem IsGradientLikeAt.mvfderiv_apply_pos {x : M} (h : IsGradientLikeAt f X x)
    (hx : x ∉ criticalPoints 𝓘(ℝ, E) f) : 0 < mvfderiv 𝓘(ℝ, E) f x (X x) := by
  obtain ⟨U, hU, g, c, hc, hg⟩ := (isGradientLikeAt_def f X x).1 h
  exact mvfderiv_apply_pos_of_mul_le g.toRiemannianMetric hc (hg x (mem_of_mem_nhds hU)) hx

/-- If `X` is gradient-like for `f` near `x` and `X x ≠ 0`, then `df_x (X x) > 0`. -/
theorem IsGradientLikeAt.mvfderiv_apply_pos_of_ne_zero {x : M} (h : IsGradientLikeAt f X x)
    (hx : X x ≠ 0) : 0 < mvfderiv 𝓘(ℝ, E) f x (X x) :=
  h.mvfderiv_apply_pos fun hc ↦ hx (h.eq_zero_iff.2 hc)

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
  exact (isGradientLike_def f X).2 ⟨G, δ, δ.continuous, fun y ↦ (hδ y).1,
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
  obtain ⟨g, δ, hδc, hδ, h⟩ := (isGradientLike_def f X).1 hX
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine (isGradientLikeAt_def f X x).2 ⟨_,
    hδc.continuousAt.eventually (lt_mem_nhds (half_lt_self (hδ x))), g, δ x / 2,
    half_pos (hδ x), fun y hy ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_right (le_of_lt hy) ?_).trans (h y)
  exact add_nonneg (g.toRiemannianMetric.inner_self_nonneg y (X y)) (sq_nonneg _)

/-- Two functions with a common gradient-like field have the same critical points: the zeros of
the field. -/
theorem IsGradientLike.criticalPoints_eq {g : M → ℝ} (hf : IsGradientLike f X)
    (hg : IsGradientLike g X) : criticalPoints 𝓘(ℝ, E) f = criticalPoints 𝓘(ℝ, E) g :=
  Set.ext fun x ↦ (hf.isGradientLikeAt x).mem_criticalPoints_iff (hg.isGradientLikeAt x)

/-- Let `Y` be gradient-like for `g` and `X` for `f`. If `Y = X` off a set `K`, and every zero of
`Y` in `K` is a critical point of `f`, then every critical point of `g` is one of `f`. -/
theorem IsGradientLike.criticalPoints_subset {g : M → ℝ} {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hY : IsGradientLike g Y) (hX : IsGradientLike f X) {K : Set M} (hYX : ∀ x ∉ K, Y x = X x)
    (hK : ∀ x ∈ K, Y x = 0 → x ∈ criticalPoints 𝓘(ℝ, E) f) :
    criticalPoints 𝓘(ℝ, E) g ⊆ criticalPoints 𝓘(ℝ, E) f := by
  intro x hx
  have h0 := hY.eq_zero_iff.2 hx
  by_cases hxK : x ∈ K
  · exact hK x hxK h0
  · exact hX.eq_zero_iff.1 ((hYX x hxK).symm.trans h0)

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
      · rw [← hfb.mvfderiv_eq, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply,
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
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfOne
    (I := 𝓘(ℝ, E)) (M := M)
  have hX' := hX.continuousAt
  have hXX : ContinuousAt (fun y ↦ g.inner y (X y) (X y)) x :=
    g.toContinuousRiemannianMetric.continuousAt_inner (b := id) hX' hX'
  have hP : ContinuousAt (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (X y)) x :=
    (hf.mvfderiv hX le_rfl).continuousAt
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

/-- **Gradient-like fields from local ones.** On a σ-compact Hausdorff manifold, if near each
point `Y` and `g` agree with a field and a function for which that field is gradient-like, then `Y`
is gradient-like for `g`. -/
theorem IsGradientLike.of_forall_exists_eventuallyEq [T2Space M] [SigmaCompactSpace M]
    {g : M → ℝ} {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (h : ∀ x, ∃ (f : M → ℝ) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x),
      IsGradientLike f X ∧ g =ᶠ[𝓝 x] f ∧ Y =ᶠ[𝓝 x] X) : IsGradientLike g Y :=
  isGradientLike_of_forall_isGradientLikeAt fun x ↦
    let ⟨_, _, hX, hgf, hYX⟩ := h x
    ((hX.isGradientLikeAt x).congr_of_eventuallyEq hgf).congr_field hYX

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

/-- **Blending gradient-like fields with a cutoff.** On a σ-compact Hausdorff manifold, let `X`
be gradient-like for `f`, and let `χ : M → ℝ` take values in `[0, 1]`. If `X'` is gradient-like
for `f` near every point of the support of `χ`, then the field `(1 - χ) • X + χ • X'` is
gradient-like for `f`. -/
theorem IsGradientLike.one_sub_smul_add_smul_right_of_forall_mem_tsupport [T2Space M]
    [SigmaCompactSpace M] {X' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX : IsGradientLike f X) {χ : M → ℝ} (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hX' : ∀ x ∈ tsupport χ, IsGradientLikeAt f X' x) :
    IsGradientLike f
      (fun y ↦ (1 - χ y) • X y + χ y • X' y : (x : M) → TangentSpace 𝓘(ℝ, E) x) := by
  refine isGradientLike_of_forall_isGradientLikeAt fun x ↦ ?_
  by_cases hx : x ∈ tsupport χ
  · -- Near the support, one metric and one constant serve every convex combination.
    obtain ⟨U, hU, g, c, hc, H⟩ :=
      (hX.isGradientLikeAt x).exists_forall_one_sub_smul_add_smul_right (hX' x hx)
    exact (isGradientLikeAt_def _ _ x).2 ⟨U, hU, g, c, hc, fun y hy ↦ H (χ y) (hχ y) y hy⟩
  · -- Off the support, the field is `X` near the point.
    refine (hX.isGradientLikeAt x).congr_field ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    have hy' : χ y = 0 := hy
    simp only [hy', sub_zero, one_smul, zero_smul, add_zero]
    -- The two sides differ only in the type `E` or `T_y M` of the vector, which are the same.
    rfl

/-- **Extending a field gradient-like near a point.** On a σ-compact Hausdorff manifold, a field
`Y` gradient-like for `f` near `p` agrees near `p` with a field gradient-like for `f` on all of
the manifold. -/
theorem IsGradientLikeAt.exists_isGradientLike_eventuallyEq [T2Space M] [SigmaCompactSpace M]
    {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} {p : M} (h : IsGradientLikeAt f Y p) :
    ∃ X : (x : M) → TangentSpace 𝓘(ℝ, E) x, IsGradientLike f X ∧ X =ᶠ[𝓝 p] Y := by
  -- Glue `Y` to the gradient of a smooth metric with a cutoff equal to `1` near `p` and supported
  -- where `Y` is gradient-like.
  obtain ⟨g⟩ : Nonempty
      (ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) :=
    nonempty_contMDiffRiemannianMetric
  obtain ⟨χ, -, hχ1, -, hχW, hχ⟩ := isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset
    𝓘(ℝ, E) (isOpen_setOfPred_isGradientLikeAt (f := f) (X := Y)) (singleton_subset_iff.2 h)
  refine ⟨_, (isGradientLike_mgradient g f).one_sub_smul_add_smul_right_of_forall_mem_tsupport hχ
    fun x hx ↦ hχW hx, ?_⟩
  filter_upwards [nhdsSet_singleton (x := p) ▸ hχ1] with y hy
  rw [hy, sub_self, zero_smul, one_smul, zero_add]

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

end SymplecticGeometry

end
