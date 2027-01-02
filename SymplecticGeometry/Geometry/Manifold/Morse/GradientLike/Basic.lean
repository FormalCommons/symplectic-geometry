/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import SymplecticGeometry.Geometry.Manifold.Riemannian.NormedSpace
import SymplecticGeometry.Algebra.Order.Field.Basic
import SymplecticGeometry.Algebra.Order.Ring.Basic
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback

/-!
# Gradient-like vector fields

A vector field `X` on a manifold `M` is *gradient-like* for a function `f : M → ℝ`
(`SymplecticGeometry.IsGradientLike f X`) when, for some smooth Riemannian metric `g` and some
continuous function `δ > 0`,

`δ x * (g x (X x) (X x) + ‖grad f x‖ ^ 2) ≤ df_x (X x)` for every `x`,

where the gradient and its norm are those of `g`. This is the quantitative condition with which
Weinstein structures are defined, after McDuff–Salamon, Definition 7.4.5, and Cieliebak–Eliashberg,
(9.9). Cieliebak–Eliashberg ask for a constant `δ` where this definition allows a positive
continuous function; the two conditions agree on compact sets, and can differ when `X` has
infinitely many zeros. It makes `f` increase strictly along `X` away from the critical points of
`f`, and makes the zeros of `X` exactly these critical points.

This file holds the definition and its global API. The local version `IsGradientLikeAt` and the
locality of the condition are in `Morse/GradientLike/Local.lean`, its small perturbations along a
compact set in `Morse/GradientLike/Perturbation.lean`, and the limit points of flows of
gradient-like fields in `Morse/GradientLike/Flow.lean`.

## Main declarations

All names below are in the namespace `SymplecticGeometry`.

* `IsGradientLike`: the predicate, with `isGradientLike_def`.
* `IsGradientLike.of_isEmpty` and `IsGradientLike.of_subsingleton`: on an empty manifold, and on
  one modelled on a zero-dimensional space, every field is gradient-like for every function.
* `IsGradientLike.mvfderiv_apply_pos`: `df(X) > 0` off the critical points of `f`;
  `IsGradientLike.mvfderiv_apply_pos_of_ne_zero`: the same wherever `X` does not vanish.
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
  `mvfderiv_apply_pos_of_mul_le`).
* `IsGradientLike.strictMonoOn_comp`, `IsGradientLike.strictMono_comp`: `f`
  increases strictly along an integral curve of `X`, on a convex set of times or on all of `ℝ`,
  that meets no critical point.
* `IsGradientLike.mvfderiv_apply_nonneg` and `IsGradientLike.monotone_comp`:
  `df(X) ≥ 0` everywhere, so `f` is monotone along every integral curve of `X` along which it is
  differentiable.
* `IsGradientLike.smul`: `a • X` is gradient-like for a continuous positive `a`.
* `IsGradientLike.comp`: `X` is gradient-like for `h ∘ f` when `h` is `C¹` with `h' > 0`;
  `IsGradientLike.comp_of_contDiffOn` only asks `h` to be `C¹` on an open set of values of `f`.
* `IsGradientLike.mpullback`: the pull-back `VectorField.mpullback Φ X` of a gradient-like
  field along a smooth map `Φ` with invertible differential, such as a diffeomorphism, is
  gradient-like for `f ∘ Φ`; `IsGradientLike.restrict` is the case of the inclusion of an open
  set.
* `isGradientLike_comp_of_mul_le`: for a smooth `Φ : M → N` with invertible differential and a
  smooth metric on `N`, a constant `c > 0` with `c (‖dΦ X‖² + ‖dφ‖²) ≤ dφ(dΦ X)` at every point
  makes `X` gradient-like for `φ ∘ Φ`, for the metric pulled back along `Φ`; the model of `N` is
  arbitrary.
* `isGradientLike_mgradient`: the gradient of `f` for any smooth metric is gradient-like
  for `f`, with `δ = 1 / 2`.
* `exists_contMDiffRiemannianMetric_inner_add_le_mul`: on a finite-dimensional normed space,
  one smooth metric and one constant `C > 0` give `g(v, v) + ‖grad f‖ ^ 2 ≤ C (‖v‖ ^ 2 + ‖df‖ ^ 2)`
  for every function, point and vector.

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

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §9.3 (the gradient-like condition (9.9), where `δ` is a constant; with a constant the condition
  can be stronger when `X` has infinitely many zeros)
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

/-- On an empty manifold, every field is gradient-like for every function. -/
theorem of_isEmpty [IsEmpty M] (f : M → ℝ) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) :
    IsGradientLike f X :=
  ⟨⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩, fun _ ↦ 1,
    continuous_const, fun _ ↦ one_pos, isEmptyElim⟩

/-- On a manifold modelled on a zero-dimensional space, every field is gradient-like for every
function: the tangent spaces are zero, so both sides of the defining inequality vanish, for the
zero metric, which is smooth since the manifold is discrete. -/
theorem of_subsingleton [Subsingleton E] (f : M → ℝ) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) :
    IsGradientLike f X := by
  have : DiscreteTopology M := ChartedSpace.discreteTopology E M
  let g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨fun _ ↦ 0, fun _ _ _ ↦ rfl, fun _ v hv ↦ (hv (Subsingleton.elim (α := E) v 0)).elim,
      fun _ ↦ Bornology.IsVonNBounded.of_subsingleton (E := E), contMDiff_of_discreteTopology⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine ⟨g, fun _ ↦ 1, continuous_const, fun _ ↦ one_pos, fun x ↦ ?_⟩
  have hx : mvfderiv 𝓘(ℝ, E) f x = 0 := mem_criticalPoints.1 (by simp)
  rw [mgradient_eq_zero_iff.2 hx, norm_zero, hx]
  simp [g]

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

/-- A gradient-like field increases `f` strictly at every point where it does not vanish. -/
theorem mvfderiv_apply_pos_of_ne_zero (hX : IsGradientLike f X) {x : M} (hx : X x ≠ 0) :
    0 < mvfderiv 𝓘(ℝ, E) f x (X x) :=
  hX.mvfderiv_apply_pos fun h ↦ hx (hX.eq_zero_iff.2 h)

/-- Along an integral curve of a gradient-like field on a convex set `s` of times that meets no
critical point of `f`, the function `f` is strictly increasing on `s`. -/
theorem strictMonoOn_comp (hX : IsGradientLike f X) {γ : ℝ → M} {s : Set ℝ} (hs : Convex ℝ s)
    (hγ : IsMIntegralCurveOn γ X s) (hcrit : ∀ t ∈ s, γ t ∉ criticalPoints 𝓘(ℝ, E) f) :
    StrictMonoOn (f ∘ γ) s :=
  hγ.strictMonoOn_comp hs fun t ht ↦ hX.mvfderiv_apply_pos (hcrit t ht)

/-- Along an integral curve of a gradient-like field that meets no critical point of `f`, the
function `f` is strictly increasing. -/
theorem strictMono_comp (hX : IsGradientLike f X) {γ : ℝ → M} (hγ : IsMIntegralCurve γ X)
    (hcrit : ∀ t, γ t ∉ criticalPoints 𝓘(ℝ, E) f) : StrictMono (f ∘ γ) :=
  strictMonoOn_univ.1 <| hX.strictMonoOn_comp convex_univ (hγ.isMIntegralCurveOn univ)
    fun t _ ↦ hcrit t

/-- Along an integral curve of a gradient-like field, if `f` is differentiable at each point of
the curve, then `f` is monotone along it. -/
theorem monotone_comp (hX : IsGradientLike f X) {γ : ℝ → M} (hγ : IsMIntegralCurve γ X)
    (hf : ∀ t, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f (γ t)) : Monotone (f ∘ γ) :=
  monotoneOn_univ.1 <| (hγ.isMIntegralCurveOn univ).monotoneOn_comp convex_univ
    (fun t _ ↦ hf t) fun t _ ↦ hX.mvfderiv_apply_nonneg (γ t)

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
is `C¹` on an open set `s` that contains every value of `f`, with positive derivative at every
value of `f`. -/
theorem comp_of_contDiffOn (hX : IsGradientLike f X) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f)
    {h : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hh : ContDiffOn ℝ 1 h s) (hfs : ∀ x, f x ∈ s)
    (hh' : ∀ x, 0 < deriv h (f x)) : IsGradientLike (h ∘ f) X := by
  obtain ⟨g, δ, hδc, hδ, H⟩ := hX
  have hb : Continuous fun x ↦ deriv h (f x) :=
    (hh.continuousOn_deriv_of_isOpen hs le_rfl).comp_continuous hf.continuous hfs
  refine ⟨g, fun x ↦ δ x * min (deriv h (f x)) (deriv h (f x))⁻¹,
    hδc.mul (hb.min (hb.inv₀ fun x ↦ (hh' x).ne')), fun x ↦ ?_, fun x ↦ ?_⟩
  · have := hh' x; have := hδ x; positivity
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hdiff : DifferentiableAt ℝ h (f x) :=
    (hh.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds (hfs x))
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

/-- A field that is gradient-like for a differentiable `f` is gradient-like for `h ∘ f`, when `h`
is `C¹` with positive derivative at every value of `f`. -/
theorem comp (hX : IsGradientLike f X) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hh' : ∀ x, 0 < deriv h (f x)) : IsGradientLike (h ∘ f) X :=
  hX.comp_of_contDiffOn hf isOpen_univ hh.contDiffOn (fun _ ↦ mem_univ _) hh'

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

/-- **Gradient-like fields restrict to open sets.** If `X` is gradient-like for `f` on `M`, then
on an open set `U`, seen as a manifold, the restriction of `X` is gradient-like for the
restriction of `f`. -/
theorem restrict (hX : IsGradientLike f X) (U : TopologicalSpace.Opens M) :
    IsGradientLike (fun x : U ↦ f x) fun x ↦ X x := by
  -- The restriction is the pull-back along the inclusion `U → M`.
  refine (congrArg (IsGradientLike _) (funext fun x ↦ ?_)).mp
    (hX.mpullback contMDiff_subtypeVal isInvertible_mfderiv_subtype_val)
  exact VectorField.mpullback_subtypeVal_apply X x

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

end SymplecticGeometry

end
