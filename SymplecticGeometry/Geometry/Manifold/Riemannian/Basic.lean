/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Constancy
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
through the comparison above. When `f` is `C¹` with compact support, its derivative vanishes off
the support, so `HasCompactSupport.exists_pos_bound_norm_mvfderiv` bounds it on all of `M`.

## Main results

* `norm_mfderiv_apply_eq_norm_mvfderiv_apply`: the norm of the differential of a function with
  values in a real inner product space is the norm of its derivative read in that space.
* `IsCompact.exists_pos_bound_norm_mvfderiv`: the derivative of a `C¹` function with values in
  a real inner product space is bounded on a compact set.
* `HasCompactSupport.exists_pos_bound_norm_mvfderiv`: the derivative of a `C¹` function with
  compact support and values in a real inner product space is bounded.
* `ContMDiffOn.exists_norm_mfderiv_le_mul_norm`: the differential of a `C¹` map is bounded on a
  compact subset of its open domain.
* `ContMDiffOn.exists_pos_mul_norm_le_norm_mfderiv`: where the differential is injective on a
  compact set, it is bounded below there.
* `Bundle.ContinuousRiemannianMetric.exists_pos_eventually_norm_mvfderiv_extChartAt_sq_le`: for a
  continuous Riemannian metric `g`, given as data rather than as an instance, the derivative of
  the extended chart at `p` is bounded near `p` by `g`. It installs `g` as the fibre metric and
  applies Mathlib's `eventually_norm_mfderiv_extChartAt_lt`.
* In the namespace `Bundle.ContinuousRiemannianMetric`,
  `exists_eventually_norm_mvfderiv_comp_extChartAt_sq_le_of_norm_fderiv_le`: near `p`, `g`
  bounds the derivative of `h ∘ extChartAt I p`, for `h` differentiable at the image of each
  point near `p` with derivative there bounded by a constant. It is the bound above composed
  with the chain rule (Tau Ceti's `TauCeti.mvfderiv_comp_apply_of_differentiableAt`).
* `Bundle.ContinuousRiemannianMetric.exists_eventually_norm_mvfderiv_comp_extChartAt_sq_le`: the
  same, for `h` that is `C¹` at the image of `p`, with `‖dh‖` bounded near that image by
  continuity.
* `Bundle.ContinuousRiemannianMetric.exists_eventually_comp_eq_comp_extChartAt`: near `p`, a map
  `Λ ∘ extChartAt I p` lifts through an open partial homeomorphism `P` to
  `P.symm ∘ Λ ∘ extChartAt I p`, whose derivative `g` bounds once that of `P.symm ∘ Λ` is
  bounded near the image of `p`.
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
  rwa [mvfderiv_apply_eq_mfderiv_apply]

namespace Bundle.ContinuousRiemannianMetric

/-- For a continuous Riemannian metric `g` on the tangent bundle of `M`, let `h : E → F` be
differentiable at `extChartAt I p y`, with `‖dh (extChartAt I p y)‖ ≤ B`, for every `y` near `p`.
Then there is `C ≥ 0` such that, for every `y` near `p`, the map `h ∘ extChartAt I p` is
differentiable at `y` and `‖d(h ∘ extChartAt I p)_y v‖ ^ 2 ≤ C * g_y(v, v)` for every `v`. -/
theorem exists_eventually_norm_mvfderiv_comp_extChartAt_sq_le_of_norm_fderiv_le
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace I x)) {p : M}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → F} {B : ℝ}
    (hh : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ h (extChartAt I p y) ∧
      ‖fderiv ℝ h (extChartAt I p y)‖ ≤ B) :
    ∃ C ≥ 0, ∀ᶠ y in 𝓝 p, MDifferentiableAt I 𝓘(ℝ, F) (h ∘ extChartAt I p) y ∧
      ∀ v : TangentSpace I y, ‖mvfderiv I (h ∘ extChartAt I p) y v‖ ^ 2 ≤ C * g.inner y v v := by
  obtain ⟨C, hC, hCp⟩ := g.exists_pos_eventually_norm_mvfderiv_extChartAt_sq_le p
  refine ⟨max B 0 ^ 2 * C, by positivity, ?_⟩
  filter_upwards [hCp, extChartAt_source_mem_nhds (I := I) p, hh] with y hy hys ⟨hhd, hB⟩
  have hχd := mdifferentiableAt_extChartAt (I := I) (by simpa using hys)
  refine ⟨hhd.mdifferentiableAt.comp y hχd, fun v ↦ ?_⟩
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hhd hχd]
  calc _ ≤ (‖fderiv ℝ h (extChartAt I p y)‖ * ‖mvfderiv I (extChartAt I p) y v‖) ^ 2 := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (max B 0 * ‖mvfderiv I (extChartAt I p) y v‖) ^ 2 := by
        gcongr; exact hB.trans (le_max_left _ _)
    _ ≤ _ := by rw [mul_pow, mul_assoc]; gcongr; exact hy v

/-- For a continuous Riemannian metric `g` on the tangent bundle of `M`, let `h : E → F` be `C¹`
at `extChartAt I p p`. Then there is `C ≥ 0` such that, for every `y` near `p`, the map
`h ∘ extChartAt I p` is differentiable at `y` and `‖d(h ∘ extChartAt I p)_y v‖ ^ 2 ≤ C * g_y(v, v)`
for every `v`. -/
theorem exists_eventually_norm_mvfderiv_comp_extChartAt_sq_le
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace I x)) {p : M}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → F}
    (hh : ContDiffAt ℝ 1 h (extChartAt I p p)) :
    ∃ C ≥ 0, ∀ᶠ y in 𝓝 p, MDifferentiableAt I 𝓘(ℝ, F) (h ∘ extChartAt I p) y ∧
      ∀ v : TangentSpace I y, ‖mvfderiv I (h ∘ extChartAt I p) y v‖ ^ 2 ≤ C * g.inner y v v := by
  have hχ := continuousAt_extChartAt (I := I) p
  refine g.exists_eventually_norm_mvfderiv_comp_extChartAt_sq_le_of_norm_fderiv_le
    (B := ‖fderiv ℝ h (extChartAt I p p)‖ + 1) ?_
  filter_upwards [hχ.eventually (hh.eventually (by simp)),
    hχ.eventually ((hh.continuousAt_fderiv (by simp)).norm.eventually
      (gt_mem_nhds (lt_add_one _)))] with y hhy hBy
  exact ⟨hhy.differentiableAt (by simp), hBy.le⟩

/-- For a continuous Riemannian metric `g` on the tangent bundle of `M`, let `P` be an open
partial homeomorphism from `F` to `F'` and `Λ : E → F'` be continuous at `extChartAt I p p`, with
`Λ (extChartAt I p p) ∈ P.target`. Suppose that, for every `y` near `p`, `P.symm ∘ Λ` is
differentiable at `extChartAt I p y` with derivative there of norm at most `B`. Then the map
`G = P.symm ∘ Λ ∘ extChartAt I p` lifts `Λ ∘ extChartAt I p` through `P` near `p`: `G x` tends to
`P.symm (Λ (extChartAt I p p))` as `x` tends to `p`, and there is `K ≥ 0` such that, for every `x`
near `p`, `P (G x) = Λ (extChartAt I p x)`, `G` is differentiable at `x`, and
`‖dG_x v‖ ^ 2 ≤ K * g_x(v, v)` for every `v`. -/
theorem exists_eventually_comp_eq_comp_extChartAt
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace I x)) {p : M}
    {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace F']
    (P : OpenPartialHomeomorph F F') {Λ : E → F'} (hΛ : ContinuousAt Λ (extChartAt I p p))
    (hΛp : Λ (extChartAt I p p) ∈ P.target) {B : ℝ}
    (hB : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ (P.symm ∘ Λ) (extChartAt I p y) ∧
      ‖fderiv ℝ (P.symm ∘ Λ) (extChartAt I p y)‖ ≤ B) :
    Tendsto (P.symm ∘ Λ ∘ extChartAt I p) (𝓝 p) (𝓝 (P.symm (Λ (extChartAt I p p)))) ∧
      ∃ K ≥ 0, ∀ᶠ x in 𝓝 p, P ((P.symm ∘ Λ ∘ extChartAt I p) x) = Λ (extChartAt I p x) ∧
        MDifferentiableAt I 𝓘(ℝ, F) (P.symm ∘ Λ ∘ extChartAt I p) x ∧
        ∀ v : TangentSpace I x,
          ‖mvfderiv I (P.symm ∘ Λ ∘ extChartAt I p) x v‖ ^ 2 ≤ K * g.inner x v v := by
  have hΛχ : ContinuousAt (Λ ∘ extChartAt I p) p := hΛ.comp (continuousAt_extChartAt p)
  obtain ⟨K, hK, hKG⟩ :=
    g.exists_eventually_norm_mvfderiv_comp_extChartAt_sq_le_of_norm_fderiv_le hB
  refine ⟨((P.continuousAt_symm hΛp).comp (f := Λ ∘ extChartAt I p) hΛχ).tendsto, K, hK, ?_⟩
  filter_upwards [hKG, hΛχ.eventually (P.open_target.eventually_mem hΛp)] with x hx hxP
  exact ⟨P.right_inv hxP, hx⟩

end Bundle.ContinuousRiemannianMetric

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

/-- The derivative `mvfderiv I f` of a `C¹` function `f` with compact support and values in a
real inner product space is bounded on all of `M`, for the Riemannian norm on the tangent spaces
of the source. -/
theorem HasCompactSupport.exists_pos_bound_norm_mvfderiv {f : M → F} (hf : HasCompactSupport f)
    (hf₁ : ContMDiff I 𝓘(ℝ, F) 1 f) :
    ∃ C > 0, ∀ x, ‖mvfderiv I f x‖ ≤ C := by
  obtain ⟨C, hC, hfC⟩ := hf.isCompact.exists_pos_bound_norm_mvfderiv fun x _ ↦ hf₁ x
  refine ⟨C, hC, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact hfC x hx
  · rw [mvfderiv_of_notMem_tsupport hx, ContinuousLinearMap.opNorm_zero]
    exact hC.le

end Compact

end
