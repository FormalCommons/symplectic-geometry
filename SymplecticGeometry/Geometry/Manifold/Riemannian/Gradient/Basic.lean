/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Regularity of Riemannian gradients

Tau Ceti's `TauCeti.Manifold.continuous_norm_sq_mgradient` says that the squared length
`‖grad f‖²` of the Riemannian gradient of a function that is `C¹` everywhere is continuous. This
file gives the pointwise form: for a continuous Riemannian metric, `‖grad f‖²` is continuous at
each point where `f` is `C¹`. The proof is that of `TauCeti.Manifold.continuous_inner_mgradient`,
with `TauCeti.Manifold.contMDiffAt_mgradient` in place of its global form. It also states Tau
Ceti's pointwise `TauCeti.Manifold.mgradient_neg` for whole functions.

It shows that `f` decreases strictly in the direction of `-grad f` exactly away from its critical
points, the form for `-grad f` of Tau Ceti's `TauCeti.Manifold.mvfderiv_apply_mgradient_pos_iff`,
stated both with `df_x ≠ 0` and with `x ∉ criticalPoints I f`.

## Main results

* `SymplecticGeometry.continuousAt_norm_sq_mgradient`: `‖grad f‖²` is continuous at a point
  where `f` is `C¹`.
* `SymplecticGeometry.mgradient_neg'`: `grad (-f) = -grad f` as vector fields.
* `TauCeti.Manifold.mvfderiv_apply_neg_mgradient_lt_zero_iff`: `df_x (-grad f x) < 0` exactly
  where `df_x ≠ 0`.
* `TauCeti.Manifold.mvfderiv_apply_neg_mgradient_lt_zero_iff_notMem_criticalPoints`: the same,
  exactly off the critical points of `f`.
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

/-- For a continuous Riemannian metric, the squared length `‖grad f‖²` of the gradient of a
function `f` is continuous at each point `x` where `f` is `C¹`. -/
theorem continuousAt_norm_sq_mgradient
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) :
    ContinuousAt (fun y ↦ ‖mgradient I f y‖ ^ 2) x := by
  have : IsManifold I (0 + 1) M := by rwa [zero_add]
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hG := (contMDiffAt_mgradient (n := 0) (by rwa [zero_add]) :
    ContMDiffAt I I.tangent 0 (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x).continuousAt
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

end
