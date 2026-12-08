/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Local
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Comparison
import SymplecticGeometry.Analysis.Normed.Operator.Functional
import SymplecticGeometry.Geometry.Manifold.Riemannian.Gradient.Basic
import SymplecticGeometry.Topology.Compactness.Compact
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic

/-!
# Small perturbations of gradient-like vector fields along a compact set

Two open conditions on gradient-like pairs along a compact set `K`: the condition survives a
small change of the differential of the function, and a small change of the field, uniformly
over convex combinations.

## Main declarations

All names below are in the namespace `SymplecticGeometry`.

* `exists_isOpen_forall_isGradientLikeAt_of_norm_mvfderiv_sub_le`: along a compact set
  `K`, on which `X` is continuous and nonzero off an open set `O`, the condition holds for every
  `G` whose differential lies uniformly within `ε` of `(1 - s y) df₁_y + s y df₂_y`, for some `s`
  with values in `[0, 1]`, and equals it on `O`.
* `exists_isOpen_forall_isGradientLikeAt_one_sub_smul_add_smul_add`: along a compact set
  `K`, the fields `(1 - s) • X + s • X' + Z` stay gradient-like near `K` for every `s` with values
  in `[0, 1]` and every small `Z` that vanishes on an open `O`, when `f` has no critical point on
  `K \ O`.

## Implementation notes

Both results are first proved near each point of `K`, with one bound for every perturbation,
and with the points of `O` and those off `O` treated apart, using one metric and one constant
for both functions or both fields (`IsGradientLikeAt.exists_forall_mul_le_and`,
`IsGradientLikeAt.exists_forall_one_sub_smul_add_smul_right`). The library's
`IsCompact.exists_isOpen_forall_of_forall_exists_isOpen` then gives one open `V ⊇ K` and one
bound.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  the proof of Lemma 12.9 (small perturbations of convex combinations of fields), and the proof
  of Proposition 9.23 (small perturbations of convex combinations of functions)
-/

public section

open Bundle Set
open scoped ContDiff Manifold Topology

open TauCeti TauCeti.Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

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
  have := IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace
    (I := 𝓘(ℝ, E)) (M := M)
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

end SymplecticGeometry

end
