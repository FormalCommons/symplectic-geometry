/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound

/-!
# Norms of differentials, and uniform bounds on a compact set

Let `f` be a `C¹` map from an open subset `U` of a finite-dimensional real normed space `F` to a
manifold `M` whose tangent spaces carry a continuous Riemannian metric. On a compact `K ⊆ U`, the
differential of `f` is bounded for the Riemannian norm, and if it is injective at every point of
`K`, it is bounded below there.

Both bounds come from the joint continuity of `(z, ξ) ↦ ‖df_z ξ‖`
(Tau Ceti's `ContMDiffOn.continuousOn_norm_mfderiv_apply`) on the compact set `K × S`, `S` the
unit sphere of `F`, together with Mathlib's passage from unit vectors to all vectors
(`ContinuousLinearMap.opNorm_le_of_unit_norm`, `antilipschitz_of_bound_of_norm_one`).

For a function `f` with values in a real inner product space `F`, whose tangent spaces carry the
standard Riemannian metric, `norm_mfderiv_apply_eq_norm_mvfderiv_apply` computes the norm of
`mfderiv I 𝓘(ℝ, F) f x v` as the norm in `F` of `mvfderiv I f x v`. It follows from Mathlib's
`norm_tangentSpace_vectorSpace`; Tau Ceti states the same comparison for inner products as
`TauCeti.Manifold.inner_mfderiv_eq_inner_mvfderiv`.

For such a function, `C¹` at each point of a compact set `K` of a manifold with a continuous
Riemannian metric, `IsCompact.exists_pos_bound_norm_mvfderiv` bounds `‖mvfderiv I f x‖` on `K`.
It reads Tau Ceti's `IsCompact.exists_pos_bound_norm_mfderiv`, for the standard metric on `F`,
through the comparison above.

## Main results

* `norm_mfderiv_apply_eq_norm_mvfderiv_apply`: the norm of the differential of a function with
  values in a real inner product space is the norm of its derivative read in that space.
* `IsCompact.exists_pos_bound_norm_mvfderiv`: the derivative of a `C¹` function with values in
  a real inner product space is bounded on a compact set.
* `ContMDiffOn.exists_norm_mfderiv_le_mul_norm`: the differential of a `C¹` map is bounded on a
  compact subset of its open domain.
* `ContMDiffOn.exists_pos_mul_norm_le_norm_mfderiv`: where the differential is injective on a
  compact set, it is bounded below there.
* `Bundle.ContinuousRiemannianMetric.exists_pos_eventually_norm_mvfderiv_extChartAt_sq_le`: for a
  continuous Riemannian metric `g`, given as data rather than as an instance, the derivative of
  the extended chart at `p` is bounded near `p` by `g`. It installs `g` as the fibre metric and
  applies Mathlib's `eventually_norm_mfderiv_extChartAt_lt`.
* `Bundle.ContinuousRiemannianMetric.exists_pos_eventually_norm_mvfderiv_sq_le_of_eventuallyEq`:
  near `p`, `g` bounds the derivative of a map that is read through the extended chart at `p`,
  by the derivative of its reading. It is the bound above composed with the chain rule
  (Tau Ceti's `TauCeti.mvfderiv_comp_apply_of_differentiableAt`).
-/

public section

open Bundle Set
open scoped ContDiff Manifold

section Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For a function `f` with values in a real inner product space `F`, the norm of
`mfderiv I 𝓘(ℝ, F) f x v`, for the standard Riemannian metric on the tangent spaces of `F`, is the
norm of `mvfderiv I f x v` in `F`. For `F = ℝ` this norm is `|mvfderiv I f x v|`. -/
theorem norm_mfderiv_apply_eq_norm_mvfderiv_apply (f : M → F) (x : M) (v : TangentSpace I x) :
    ‖mfderiv I 𝓘(ℝ, F) f x v‖ = ‖mvfderiv I f x v‖ := by
  rw [norm_tangentSpace_vectorSpace, mvfderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

end Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : F → M} {U K : Set F} {n : ℕ∞ω}

namespace ContMDiffOn

/-- The differential of a `C¹` map from an open subset `U` of a finite-dimensional real normed
space to a manifold with a continuous Riemannian metric is bounded on a compact `K ⊆ U`:
`‖df_y v‖ ≤ C * ‖v‖` for every `y ∈ K` and every `v`. -/
theorem exists_norm_mfderiv_le_mul_norm (hf : ContMDiffOn 𝓘(ℝ, F) I n f U) (hn : 1 ≤ n)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C, ∀ y ∈ K, ∀ v : F, ‖mfderiv 𝓘(ℝ, F) I f y v‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : F) 1)).exists_bound_of_continuousOn
    ((hf.continuousOn_norm_mfderiv_apply hn hU).mono (prod_mono hKU (subset_univ _)))
  refine ⟨max C 0, fun y hy v ↦ ?_⟩
  let L : F →L[ℝ] TangentSpace I (f y) := mfderiv 𝓘(ℝ, F) I f y
  refine L.le_of_opNorm_le (L.opNorm_le_of_unit_norm (le_max_right _ _) fun u hu ↦ ?_) v
  have := hC (y, u) (mk_mem_prod hy (mem_sphere_zero_iff_norm.2 hu))
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

/-- If a `C¹` map from an open subset `U` of a finite-dimensional real normed space to a manifold
with a continuous Riemannian metric has injective differentials on a compact `K ⊆ U`, they are
uniformly bounded below there: `c * ‖v‖ ≤ ‖df_y v‖` for some `0 < c`, every `y ∈ K` and every
`v`. -/
theorem exists_pos_mul_norm_le_norm_mfderiv (hf : ContMDiffOn 𝓘(ℝ, F) I n f U) (hn : 1 ≤ n)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hinj : ∀ y ∈ K, Function.Injective (mfderiv 𝓘(ℝ, F) I f y)) :
    ∃ c, 0 < c ∧ ∀ y ∈ K, ∀ v : F, c * ‖v‖ ≤ ‖mfderiv 𝓘(ℝ, F) I f y v‖ := by
  -- A uniform lower bound `c` on unit vectors gives the bound on all vectors.
  suffices ∃ c, 0 < c ∧ ∀ y ∈ K, ∀ u : F, ‖u‖ = 1 → c ≤ ‖mfderiv 𝓘(ℝ, F) I f y u‖ by
    obtain ⟨c, hc, hcK⟩ := this
    refine ⟨c, hc, fun y hy v ↦ ?_⟩
    let L : F →L[ℝ] TangentSpace I (f y) := mfderiv 𝓘(ℝ, F) I f y
    have hL : AntilipschitzWith (Real.toNNReal c⁻¹) L :=
      antilipschitz_of_bound_of_norm_one (𝕜 := ℝ) L fun u hu ↦ by
        rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), ← div_eq_inv_mul, one_le_div hc]
        exact hcK y hy u hu
    have := hL.le_mul_norm (map_zero L) v
    rwa [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), ← div_eq_inv_mul, le_div_iff₀ hc,
      mul_comm] at this
  rcases (K ×ˢ Metric.sphere (0 : F) 1).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun y hy u hu ↦
      (he.subset (mk_mem_prod hy (mem_sphere_zero_iff_norm.2 hu))).elim⟩
  obtain ⟨⟨y₀, u₀⟩, ⟨hy₀, hu₀⟩, hmin⟩ := (hK.prod (isCompact_sphere (0 : F) 1)).exists_isMinOn
    hne ((hf.continuousOn_norm_mfderiv_apply hn hU).mono (prod_mono hKU (subset_univ _)))
  have hu₀' : u₀ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u₀, hu₀⟩
  refine ⟨‖mfderiv 𝓘(ℝ, F) I f y₀ u₀‖, norm_pos_iff.2 fun h ↦ hu₀' ?_, fun y hy u hu ↦
    hmin (mk_mem_prod hy (mem_sphere_zero_iff_norm.2 hu))⟩
  exact (injective_iff_map_eq_zero
    (mfderiv 𝓘(ℝ, F) I f y₀ : F →L[ℝ] TangentSpace I (f y₀))).1 (hinj y₀ hy₀) u₀ h

end ContMDiffOn

section ExtChartAt

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- For a continuous Riemannian metric `g` on the tangent bundle of `M`, the derivative of the
extended chart at `p` is bounded near `p`, measured by `g` on the tangent spaces of `M` and by
the norm of `E`: there is `C > 0` with `‖d(extChartAt I p)_y v‖ ^ 2 ≤ C * g_y(v, v)` for every
`y` near `p` and every `v`. -/
theorem Bundle.ContinuousRiemannianMetric.exists_pos_eventually_norm_mvfderiv_extChartAt_sq_le
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace I x)) (p : M) :
    ∃ C > 0, ∀ᶠ y in 𝓝 p, ∀ v : TangentSpace I y,
      ‖mvfderiv I (extChartAt I p) y v‖ ^ 2 ≤ C * g.inner y v v := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g
  let _ (y : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) y) :=
    normedAddCommGroupTangentSpaceVectorSpace y
  let _ (y : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) y) := normedSpaceTangentSpaceVectorSpace y
  obtain ⟨C, hC, hCp⟩ := eventually_norm_mfderiv_extChartAt_lt I p
  refine ⟨C ^ 2, by positivity, ?_⟩
  filter_upwards [hCp] with y hy v
  have h := (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y).le_of_opNorm_le hy.le v
  -- With `g` installed as the fibre metric, the norm of `v` is `√(g_y(v, v))`.
  have hv : ‖v‖ ^ 2 = g.inner y v v := (real_inner_self_eq_norm_sq v).symm
  rw [← hv, ← mul_pow]
  gcongr
  -- `mvfderiv` reads `mfderiv` through `NormedSpace.fromTangentSpace`, which is the identity of
  -- `E`, and Mathlib states no lemma for its application.
  exact h

/-- For a continuous Riemannian metric `g` on the tangent bundle of `M`, let `f : M → F` agree
near `p` with `h ∘ extChartAt I p`, where `h : E → F` is differentiable at `extChartAt I p y` for
`y` near `p`. Then there is `C > 0` with
`‖df_y v‖ ^ 2 ≤ ‖dh (extChartAt I p y)‖ ^ 2 * C * g_y(v, v)` for every `y` near `p` and every
`v`. -/
theorem Bundle.ContinuousRiemannianMetric.exists_pos_eventually_norm_mvfderiv_sq_le_of_eventuallyEq
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace I x)) {p : M}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} {h : E → F}
    (hfh : f =ᶠ[𝓝 p] h ∘ extChartAt I p)
    (hh : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ h (extChartAt I p y)) :
    ∃ C > 0, ∀ᶠ y in 𝓝 p, ∀ v : TangentSpace I y,
      ‖mvfderiv I f y v‖ ^ 2 ≤ ‖fderiv ℝ h (extChartAt I p y)‖ ^ 2 * C * g.inner y v v := by
  obtain ⟨C, hC, hCp⟩ := g.exists_pos_eventually_norm_mvfderiv_extChartAt_sq_le p
  refine ⟨C, hC, ?_⟩
  filter_upwards [hCp, hfh.eventuallyEq_nhds, hh, extChartAt_source_mem_nhds (I := I) p] with
    y hy hfy hhy hys v
  rw [Filter.EventuallyEq.mvfderiv_eq hfy, TauCeti.mvfderiv_comp_apply_of_differentiableAt hhy
    (mdifferentiableAt_extChartAt (by simpa using hys))]
  calc _ ≤ (‖fderiv ℝ h (extChartAt I p y)‖ * ‖mvfderiv I (extChartAt I p) y v‖) ^ 2 := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by rw [mul_pow, mul_assoc]; gcongr; exact hy v

end ExtChartAt

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The derivative `mvfderiv I f` of a function `f` with values in a real inner product space,
`C¹` at each point of a compact set `K`, is bounded on `K`, for the Riemannian norm on the tangent
spaces of the source. -/
theorem IsCompact.exists_pos_bound_norm_mvfderiv {f : M → F} {K : Set M} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ, F) 1 f x) :
    ∃ C > 0, ∀ x ∈ K, ‖mvfderiv I f x‖ ≤ C := by
  -- The standard metric on the tangent spaces of `F` is continuous.
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, F)) (n := ω)
    (F := F) (V := fun y : F ↦ TangentSpace 𝓘(ℝ, F) y)
  obtain ⟨C, hC, hfC⟩ := hK.exists_pos_bound_norm_mfderiv hf
  refine ⟨C, hC, fun x hx ↦ ContinuousLinearMap.opNorm_le_bound _ hC.le fun v ↦ ?_⟩
  rw [← norm_mfderiv_apply_eq_norm_mvfderiv_apply]
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (hfC x hx) (norm_nonneg v))

end Compact

end
