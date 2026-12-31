/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Regularity of Riemannian gradients

Tau Ceti's `TauCeti.Manifold.continuous_norm_sq_mgradient` says that the squared length
`‖grad f‖²` of the Riemannian gradient of a function that is `C¹` everywhere is continuous. This
file gives the pointwise form: for a continuous Riemannian metric, the gradient field, as a map
into the tangent bundle, and with it `‖grad f‖²`, are continuous at each point where `f` is `C¹`.
The first is Tau Ceti's `TauCeti.Manifold.contMDiffAt_mgradient` for `n = 0`; the proof of the
second is that of `TauCeti.Manifold.continuous_inner_mgradient`,
with `TauCeti.Manifold.contMDiffAt_mgradient` in place of its global form. It also states Tau
Ceti's pointwise `TauCeti.Manifold.mgradient_neg` for whole functions.

It shows that `f` decreases strictly in the direction of `-grad f` exactly away from its critical
points, the form for `-grad f` of Tau Ceti's `TauCeti.Manifold.mvfderiv_apply_mgradient_pos_iff`,
stated both with `df_x ≠ 0` and with `x ∉ criticalPoints I f`.

Finally, for a map `φ` into a normed space that is `C¹` at `x`, the derivative of `φ` along the
negative gradient of `f`, `y ↦ dφ_y (-grad f y)`, is continuous at `x`: Mathlib's
`ContMDiffAt.mvfderiv` for the field `grad f`, whose regularity comes from Tau Ceti's
`TauCeti.Manifold.contMDiffAt_mgradient`. For `φ = f` this is the rate
`df (-grad f)` at which `f` decreases along the negative gradient flow.

## Main results

* `TauCeti.Manifold.contMDiffAt_zero_mgradient`: `y ↦ (y, grad f y)` is `C⁰`, as a map into the
  tangent bundle, at a point where `f` is `C¹`.
* `SymplecticGeometry.continuousAt_norm_sq_mgradient`: `‖grad f‖²` is continuous at a point
  where `f` is `C¹`.
* `SymplecticGeometry.mgradient_neg'`: `grad (-f) = -grad f` as vector fields.
* `TauCeti.Manifold.mvfderiv_apply_neg_mgradient_lt_zero_iff`: `df_x (-grad f x) < 0` exactly
  where `df_x ≠ 0`.
* `TauCeti.Manifold.mvfderiv_apply_neg_mgradient_lt_zero_iff_notMem_criticalPoints`: the same,
  exactly off the critical points of `f`.
* `ContMDiffAt.continuousAt_mvfderiv_apply_neg_mgradient`: `y ↦ dφ_y (-grad f y)` is continuous
  at a point where `φ` and `f` are `C¹`.
-/

public section

open Bundle
open scoped Manifold

open TauCeti.Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- For a `C⁰` Riemannian metric, the gradient field `y ↦ (y, grad f y)` of a function `f` is
`C⁰`, as a map into the tangent bundle, at each point `x` where `f` is `C¹`: Tau Ceti's
`TauCeti.Manifold.contMDiffAt_mgradient` for `n = 0`. -/
theorem _root_.TauCeti.Manifold.contMDiffAt_zero_mgradient
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) :
    ContMDiffAt I I.tangent 0 (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x := by
  have : IsManifold I (0 + 1) M := by rwa [zero_add]
  exact contMDiffAt_mgradient (by rwa [zero_add])

/-- For a continuous Riemannian metric, the squared length `‖grad f‖²` of the gradient of a
function `f` is continuous at each point `x` where `f` is `C¹`. -/
theorem continuousAt_norm_sq_mgradient
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) :
    ContinuousAt (fun y ↦ ‖mgradient I f y‖ ^ 2) x := by
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hG := (contMDiffAt_zero_mgradient hf).continuousAt
  simpa only [real_inner_self_eq_norm_sq] using ContinuousAt.inner_bundle (b := id) hG hG

/-- The gradient of `-f` is the opposite of the gradient of `f`, as vector fields: Tau Ceti's
pointwise `TauCeti.Manifold.mgradient_neg` for whole functions. -/
@[simp]
theorem mgradient_neg' {f : M → ℝ} : mgradient I (-f) = -mgradient I f :=
  funext fun _ ↦ mgradient_neg

end SymplecticGeometry

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → ℝ} {x : M}

/-- The differential of `f` in the direction of its negative gradient is negative exactly where
the differential does not vanish. -/
theorem mvfderiv_apply_neg_mgradient_lt_zero_iff :
    mvfderiv I f x (-mgradient I f x) < 0 ↔ mvfderiv I f x ≠ 0 := by
  rw [map_neg, neg_lt_zero, mvfderiv_apply_mgradient_pos_iff]

/-- The differential of `f` in the direction of its negative gradient is negative exactly off the
critical points of `f`. -/
theorem mvfderiv_apply_neg_mgradient_lt_zero_iff_notMem_criticalPoints :
    mvfderiv I f x (-mgradient I f x) < 0 ↔ x ∉ criticalPoints I f :=
  mvfderiv_apply_neg_mgradient_lt_zero_iff.trans TauCeti.mem_criticalPoints.not.symm

end TauCeti.Manifold

/-- For a continuous Riemannian metric, if `φ : M → F` and `f : M → ℝ` are `C¹` at `x`, then the
derivative of `φ` along the negative gradient of `f`, `y ↦ dφ_y (-grad f y)`, is continuous at
`x`. -/
theorem ContMDiffAt.continuousAt_mvfderiv_apply_neg_mgradient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    {φ : M → F} {f : M → ℝ} {x : M} (hφ : ContMDiffAt I 𝓘(ℝ, F) 1 φ x)
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) :
    ContinuousAt (fun y ↦ mvfderiv I φ y (-mgradient I f y)) x := by
  simpa only [map_neg, Pi.neg_def] using
    ((hφ.mvfderiv (contMDiffAt_zero_mgradient hf) (by simp)).continuousAt).neg

end
