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
import SymplecticGeometry.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import SymplecticGeometry.Analysis.Normed.Lp.PiLp
import SymplecticGeometry.Topology.VectorBundle.Hom
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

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
For `f` that is `C¹` on all of `M`, `ContMDiff.lowerSemicontinuous_norm_mvfderiv` shows that
`x ↦ ‖mvfderiv I f x‖` is lower semicontinuous: the derivative is a continuous section of the
bundle of maps from the tangent spaces to `F` (Tau Ceti's
`ContMDiff.contMDiff_totalSpaceMk_mvfderiv`), and the operator norm of such a section is lower
semicontinuous (the library's `Continuous.lowerSemicontinuous_norm_bundle`).

Combining the two bounds on the differential of the inverse of an extended chart, injective by
Tau Ceti's `isInvertible_mfderiv_extChartAt_symm`, with the library's
`IsCompact.exists_norm_le_mul_norm_sum_smul_of_linearIndependent`, the Riemannian metric read in
a chart is comparable on a compact subset of the target, uniformly, with the sum of the squared
moduli of the coefficients in any continuous family of linearly independent vectors of the model
space. The sum of the squared moduli is the square of the `L²` norm of the coefficients,
which Tau Ceti's `PiLp.norm_sum_smul_le` compares with the combination, and the library's
`PiLp.norm_le_sqrt_card_mul_of_norm_apply_le` with the sup norm.

## Main results

* `IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace`: a `C¹` metric on the
  tangent bundle is continuous, to be installed as a local instance.
* `norm_mfderiv_apply_eq_norm_mvfderiv_apply`: the norm of the differential of a function with
  values in a real inner product space is the norm of its derivative read in that space.
* `IsCompact.exists_pos_bound_norm_mvfderiv`: the derivative of a `C¹` function with values in
  a real inner product space is bounded on a compact set.
* `HasCompactSupport.exists_pos_bound_norm_mvfderiv`: the derivative of a `C¹` function with
  compact support and values in a real inner product space is bounded.
* `ContMDiff.lowerSemicontinuous_norm_mvfderiv`: the norm of the derivative of a `C¹` function
  with values in a real inner product space is lower semicontinuous.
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
* `IsCompact.exists_mul_sum_norm_sq_le_inner_mfderivWithin_extChartAt_symm_sum_smul`: on a compact
  subset of the target of a chart for a boundaryless model, the squared Riemannian norm of
  `∑ j, F j • X j z`, carried by the differential of the inverse chart, is comparable with
  `∑ j, ‖F j‖ ^ 2`, for a continuous family of linearly independent vectors `X j z`.
-/

public section

open Bundle Set
open scoped ContDiff Manifold RealInnerProductSpace

section Continuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A `C¹` Riemannian metric on the tangent bundle of `M` is continuous. Mathlib's instances
give the `C¹` hypothesis from a `C²`, `C^∞` or analytic metric.

This is Tau Ceti's `IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle` for the tangent
bundle, with `n := 1`. It adapts Tau Ceti's private `isContinuousRiemannianBundle` in
`TauCeti/Geometry/Manifold/Morse/Lojasiewicz/Retraction.lean`, made public. Files install it with
`attribute [local instance]` rather than as a global instance: installed as an instance in
`Complex/Dbar/WeakFormalAdjoint.lean`, it makes elaborating the proof of `adjoint_weakDbar_apply`
run out of heartbeats, and a global instance would install it there and in every other file that
imports this one. -/
theorem IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)

end Continuous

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
  have := IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace (I := 𝓘(ℝ, F))
    (M := F)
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

/-- The pointwise norm `‖mvfderiv I f x‖` of the derivative of a `C¹` function `f` with values in
a real inner product space, for the Riemannian norm on the tangent spaces of the source, is lower
semicontinuous. -/
theorem ContMDiff.lowerSemicontinuous_norm_mvfderiv {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) 1 f) :
    LowerSemicontinuous fun x ↦ ‖mvfderiv I f x‖ :=
  Continuous.lowerSemicontinuous_norm_bundle (E₂ := Bundle.Trivial M F)
    (hf.contMDiff_totalSpaceMk_mvfderiv (n := 0)).continuous

end Compact

section Frame

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι]

/-- **The metric against the coefficients in a frame read in a chart.** Let `X j` be finitely
many maps from a compact subset `K` of the target of the extended chart `φ` at `p`, for a
boundaryless model, to the model space `E`, continuous on `K` and linearly independent over `𝕜`
at each point of `K`. Then there are constants `0 < c ≤ c'` such that, for every `z ∈ K` and every
`F : ι → 𝕜`, the tangent vector `v` at `φ.symm z` that the differential of `φ.symm` gives from
`∑ j, F j • X j z` satisfies `c * ∑ j, ‖F j‖ ^ 2 ≤ ⟪v, v⟫ ≤ c' * ∑ j, ‖F j‖ ^ 2` for the Riemannian
metric. -/
theorem IsCompact.exists_mul_sum_norm_sq_le_inner_mfderivWithin_extChartAt_symm_sum_smul
    {K : Set E} (hK : IsCompact K) {p : M} (hKt : K ⊆ (extChartAt I p).target)
    {X : ι → E → E} (hX : ∀ j, ContinuousOn (X j) K)
    (hli : ∀ z ∈ K, LinearIndependent 𝕜 fun j ↦ X j z) :
    ∃ c c' : ℝ, 0 < c ∧ c ≤ c' ∧ ∀ z ∈ K, ∀ F : ι → 𝕜,
      c * ∑ j, ‖F j‖ ^ 2 ≤
        ⟪mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z (∑ j, F j • X j z : E),
          mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z (∑ j, F j • X j z : E)⟫ ∧
      ⟪mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z (∑ j, F j • X j z : E),
          mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) z (∑ j, F j • X j z : E)⟫ ≤
        c' * ∑ j, ‖F j‖ ^ 2 := by
  set φ := extChartAt I p
  -- Bounds for the frame map `F ↦ ∑ j, F j • X j z` on `K`.
  obtain ⟨A, hA, hAK⟩ := hK.exists_norm_le_mul_norm_sum_smul_of_linearIndependent hX hli
  obtain ⟨B, hBK⟩ := hK.exists_bound_of_continuousOn
    (f := fun z ↦ ∑ j, ‖X j z‖) (continuousOn_finsetSum _ fun j _ ↦ (hX j).norm)
  -- Bounds for the differential of `φ.symm` on `K`.
  have hφ := contMDiffOn_extChartAt_symm (I := I) (n := 1) p
  obtain ⟨d, hd, hdK⟩ := hφ.exists_pos_mul_norm_le_norm_mfderiv le_rfl
    (isOpen_extChartAt_target p) hK hKt fun z hz ↦
      (TauCeti.isInvertible_mfderiv_extChartAt_symm (hKt hz)).injective
  obtain ⟨D, hDK⟩ := hφ.exists_norm_mfderiv_le_mul_norm le_rfl (isOpen_extChartAt_target p) hK hKt
  -- `∑ j, ‖F j‖ ^ 2` is the square of the `L²` norm of `F`, at most `card ι` times its sup norm.
  have hL2 (F : ι → 𝕜) : ‖WithLp.toLp 2 F‖ ^ 2 = ∑ j, ‖F j‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  have hsum (F : ι → 𝕜) : ∑ j, ‖F j‖ ^ 2 ≤ max (Fintype.card ι : ℝ) 1 * ‖F‖ ^ 2 := by
    rw [← hL2]
    calc ‖WithLp.toLp 2 F‖ ^ 2 ≤ (√(Fintype.card ι) * ‖F‖) ^ 2 := by
          gcongr; exact PiLp.norm_le_sqrt_card_mul_of_norm_apply_le fun j ↦ norm_le_pi_norm F j
      _ = Fintype.card ι * ‖F‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ _ := by gcongr; exact le_max_left _ _
  set c := (d / A) ^ 2 / max (Fintype.card ι : ℝ) 1
  set c' := (max D 0 * max B 0) ^ 2
  refine ⟨c, max c' c, by positivity, le_max_right _ _, fun z hz F ↦ ?_⟩
  rw [real_inner_self_eq_norm_sq, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  set ξ := ∑ j, F j • X j z
  constructor
  · calc c * ∑ j, ‖F j‖ ^ 2 ≤ c * (max (Fintype.card ι : ℝ) 1 * ‖F‖ ^ 2) := by
          gcongr; exact hsum F
      _ = (d / A * ‖F‖) ^ 2 := by simp only [c]; field_simp
      _ ≤ (d * ‖ξ‖) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          calc d / A * ‖F‖ ≤ d / A * (A * ‖ξ‖) := by gcongr; exact hAK z hz F
            _ = d * ‖ξ‖ := by field_simp
      _ ≤ _ := by gcongr; exact hdK z hz ξ
  · have hξ : ‖ξ‖ ≤ ‖WithLp.toLp 2 F‖ * max B 0 :=
      (PiLp.norm_sum_smul_le (WithLp.toLp 2 F) (X · z)).trans <| by
        gcongr; exact (le_abs_self _).trans ((hBK z hz).trans (le_max_left _ _))
    calc ‖mfderiv 𝓘(ℝ, E) I φ.symm z ξ‖ ^ 2 ≤ (max D 0 * ‖ξ‖) ^ 2 := by
          gcongr
          exact (hDK z hz ξ).trans (by gcongr; exact le_max_left _ _)
      _ ≤ (max D 0 * (‖WithLp.toLp 2 F‖ * max B 0)) ^ 2 := by gcongr
      _ = c' * ∑ j, ‖F j‖ ^ 2 := by rw [← hL2]; simp only [c']; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _

end Frame

end
