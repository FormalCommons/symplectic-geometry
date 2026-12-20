/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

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
points, the form for `-grad f` of Tau Ceti's `TauCeti.Manifold.mvfderiv_apply_mgradient_pos_iff`.

It also states Tau Ceti's `TauCeti.Manifold.contMDiff_neg_mgradient_one` for a metric given as an
explicit smooth `Bundle.ContMDiffRiemannianMetric` rather than as an instance, and Tau Ceti's
`TauCeti.Manifold.contMDiff_neg_mgradient` at every order `n : ℕ∞` for such a metric on a smooth
manifold.

## Main results

* `SymplecticGeometry.continuousAt_norm_sq_mgradient`: `‖grad f‖²` is continuous at a point
  where `f` is `C¹`.
* `SymplecticGeometry.mgradient_neg'`: `grad (-f) = -grad f` as vector fields.
* `TauCeti.Manifold.mvfderiv_apply_neg_mgradient_lt_zero_iff`: `df_x (-grad f x) < 0` exactly
  where `df_x ≠ 0`.
* `Bundle.ContMDiffRiemannianMetric.contMDiff_neg_mgradient`: for a smooth metric `g`, the
  negative gradient of a `C²` function is a `C¹` vector field.
* `Bundle.ContMDiffRiemannianMetric.contMDiff_neg_mgradient_add_one`: on a smooth manifold, for a
  smooth metric `g`, the negative gradient of a `C^(n+1)` function is a `C^n` vector field.
-/

public section

open Bundle
open scoped ContDiff Manifold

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

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- For a smooth Riemannian metric `g`, the negative gradient `-∇f` of a `C²` function `f` for `g`
is a `C¹` vector field. -/
theorem contMDiff_neg_mgradient
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    ContMDiff I I.tangent 1 (fun y ↦ (⟨y, (-mgradient I f) y⟩ : TangentBundle I M)) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact contMDiff_neg_mgradient_one hf

/-- For a smooth Riemannian metric `g` on a smooth manifold, the negative gradient `-∇f` of a
`C^(n+1)` function `f` for `g` is a `C^n` vector field. -/
theorem contMDiff_neg_mgradient_add_one [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ} {n : ℕ∞}
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    ContMDiff I I.tangent n (fun y ↦ (⟨y, (-mgradient I f) y⟩ : TangentBundle I M)) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold I (n + 1) M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  exact TauCeti.Manifold.contMDiff_neg_mgradient hf

end Bundle.ContMDiffRiemannianMetric

end
