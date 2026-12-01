/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Chart
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Hypersurface

import SymplecticGeometry.Analysis.Complex.LeviForm.CompSymm
import SymplecticGeometry.Analysis.Normed.Module.RCLike.Extend
import SymplecticGeometry.Analysis.RCLike.Extend
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Handle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Margins carried to the manifold by the chart along a disc

Let `Φ` be a chart along an attached disc as `SymplecticGeometry.exists_modelChart` gives it,
holomorphic to order `N` along the core (`SymplecticGeometry.IsHolomorphicToOrderAlongCore`):
near every point `p₀` of the core `ι₀ (ℝᵏ)` of the model space `ℂᵏ × ℂᵐ`, its reading `e` in the
chart of `M` at `Φ p₀` has `‖∂̄e p‖ ≤ C √(t p) ^ N` and `‖D(∂̄e) p‖ ≤ C √(t p) ^ (N - 1)`, where
`t p = (shape p).2`. This file shows that such a chart carries strict plurisubharmonicity with a
margin to `M`: on the handles `{t ≤ γ², s ≤ (1 + γ)²}` with `γ` small, a function `u` whose Levi
form is at least `c γ ^ N₀ max ‖D²u‖ ‖Du‖ ‖v‖²` has `u ∘ Φ⁻¹` strictly plurisubharmonic on `M`,
as soon as `N₀ + 2 ≤ N`.

The handles shrink to the compact disc `ι₀ (closedBall 0 1)` as `γ → 0`
(`SymplecticGeometry.iInter_setOfPred_shape_le_eq`), so for small `γ` they lie in finitely many
of the neighbourhoods where the bounds hold, which gives uniform constants there. The comparison
of Levi forms through a chart that is not holomorphic, `TauCeti.le_re_leviForm_comp_symm` of
`SymplecticGeometry/Analysis/Complex/LeviForm/CompSymm.lean`, then bounds the loss by a constant
times `γ ^ (N₀ + 1) max ‖D²u‖ ‖Du‖ ‖v‖²`, which is at most half the margin for small `γ`. Strict
plurisubharmonicity on `M` is read in the chart at `Φ p₀` by Tau Ceti's
`TauCeti.isManifoldStrictlyPlurisubharmonicAt_iff_of_mem_maximalAtlas`.

The same holds with the margin asked only on the complex tangencies of the levels of `u`, the
vectors `v` with `Du p v = 0` and `Du p (i v) = 0`: then the Levi form of `u ∘ Φ⁻¹` is positive
on the complex tangencies of its levels. A complex tangency `ξ = De_p v` of `u ∘ e⁻¹` need not
give a complex tangency `v` of `u`, since `e` is not holomorphic; but `Du p v = 0`, and
`|Du p (i v)|` is at most `2 K ‖∂̄e p‖ ‖Du p‖ ‖v‖`, by the defect of complex linearity of `e`
(`OpenPartialHomeomorph.norm_fderiv_symm_I_smul_fderiv_apply_sub_I_smul_le`). Splitting off a
multiple of a vector at which the complex-linear extension of `Du p` is `1`
(`StrongDual.exists_extendRCLike_apply_eq_zero_norm_sub_le`) gives a complex tangency `v₀` of `u`
with `‖v - v₀‖ ≤ 4 K ‖∂̄e p‖ ‖v‖`. The move from `v₀` to `v` and the change of chart each cost a
constant times `γ ^ (N₀ + 1) max ‖D²u‖ ‖Du‖ ‖v‖²`, below the margin on `v₀` for small `γ`. The
levels on `M` are read in the chart at `Φ p₀` by
`SymplecticGeometry.isManifoldLeviPosLevelAt_iff_of_mem_maximalAtlas`.

## Main results

* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_comp_modelChart_symm`: the margin
  carried to `M` by the chart.
* `SymplecticGeometry.isManifoldLeviPosLevelAt_comp_modelChart_symm`: the margin on the complex
  tangencies carried to `M` by the chart, for the `J`-convexity of the levels.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  the bound (8.1) and Theorem 4.2 (iv): a function that is `J`-convex with a margin stays
  `J`-convex for an almost complex structure close enough to the standard one; and Corollary 4.3,
  for the `J`-convex levels of such a function.
-/

public section

open Filter Manifold Metric Set Topology TauCeti
open scoped ContDiff

namespace SymplecticGeometry

variable {k m : ℕ}

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The uniform constants of the proof of
`isManifoldStrictlyPlurisubharmonicAt_comp_modelChart_symm`: on a handle of some width
`γ₁ ∈ (0, 1)`, every point lies in the source of `Φ` followed by some chart of `M`, that composite
and its inverse are `C²` there, their first derivatives and the second derivative of the
composite are bounded by one `K`, and the bounds on `∂̄` hold with one constant `C ≥ 0`. -/
private theorem exists_uniform_bounds_modelChart {N : ℕ} [IsManifold 𝓘(ℝ, E) ∞ M]
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) :
    ∃ γ₁ ∈ Ioo (0 : ℝ) 1, ∃ K C : ℝ, 0 ≤ C ∧ ∀ p, (shape p).2 ≤ γ₁ ^ 2 →
      (shape p).1 ≤ (1 + γ₁) ^ 2 → ∃ y : M,
        p ∈ (Φ.toOpenPartialHomeomorph.trans (chartAt E y)).source ∧
        ContDiffAt ℝ 2 (Φ.toOpenPartialHomeomorph.trans (chartAt E y)) p ∧
        ContDiffAt ℝ 2 (Φ.toOpenPartialHomeomorph.trans (chartAt E y)).symm
          (Φ.toOpenPartialHomeomorph.trans (chartAt E y) p) ∧
        ‖fderiv ℝ (Φ.toOpenPartialHomeomorph.trans (chartAt E y)) p‖ ≤ K ∧
        ‖fderiv ℝ (Φ.toOpenPartialHomeomorph.trans (chartAt E y)).symm
          (Φ.toOpenPartialHomeomorph.trans (chartAt E y) p)‖ ≤ K ∧
        ‖fderiv ℝ (fderiv ℝ (Φ.toOpenPartialHomeomorph.trans (chartAt E y))) p‖ ≤ K ∧
        ‖conjWirtingerDeriv (Φ.toOpenPartialHomeomorph.trans (chartAt E y)) p‖ ≤
          C * √(shape p).2 ^ N ∧
        ‖fderiv ℝ (conjWirtingerDeriv (Φ.toOpenPartialHomeomorph.trans (chartAt E y))) p‖ ≤
          C * √(shape p).2 ^ (N - 1) := by
  set V := EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)
  set e : V → OpenPartialHomeomorph V E :=
    fun x ↦ Φ.toOpenPartialHomeomorph.trans (chartAt E (Φ x))
  -- The composites `e x` and their inverses are smooth, and `e x` is the reading of `Φ` at `x`.
  have hsm (x : V) : ContDiffOn ℝ ∞ (e x) (e x).source ∧
      ContDiffOn ℝ ∞ (e x).symm (e x).target := by
    have h := Φ.toOpenPartialHomeomorph.symm.contDiffOn_symm_trans_and_symm_of_contMDiffOn
      (ψ₂ := chartAt E (Φ x)) Φ.symm.contMDiffOn Φ.contMDiffOn contMDiffOn_chart
      contMDiffOn_chart_symm
    rwa [OpenPartialHomeomorph.symm_symm] at h
  have hw (x : V) : writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, E) x Φ = e x := by
    simp [e]
  -- The neighbourhoods of the bounds, and closed balls inside them.
  choose! U hU hUs hUc C hC using (isHolomorphicToOrderAlongCore_def N Φ).1 hΦ
  have hball : ∀ x ∈ range (modelDisc k m), ∃ r > 0, closedBall x r ⊆ U x := fun x hx ↦
    nhds_basis_closedBall.mem_iff.1 (hU x hx)
  choose! r hr hrU using hball
  -- Finitely many balls cover the compact disc `ι₀ (closedBall 0 1)`.
  set K := modelDisc k m '' closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall 0 1).image (modelDisc k m).continuous
  have hKr : K ⊆ range (modelDisc k m) := image_subset_range _ _
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x ↦ ball x (r x))
    fun x hx ↦ ball_mem_nhds x (hr x (hKr hx))
  have hsub : ∀ x ∈ t, closedBall x (r x) ⊆ (e x).source := fun x hx q hq ↦ by
    have := hrU x (hKr (htK x hx)) hq
    rw [OpenPartialHomeomorph.trans_source, Φ.toOpenPartialHomeomorph_source,
      PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
    exact ⟨hUs x (hKr (htK x hx)) this, hUc x (hKr (htK x hx)) this⟩
  -- Bounds on the derivatives of the charts on the closed balls.
  have hbd : ∀ x ∈ t, ∃ B, ∀ q ∈ closedBall x (r x),
      ‖(fderiv ℝ (e x) q, fderiv ℝ (e x).symm (e x q), fderiv ℝ (fderiv ℝ (e x)) q)‖ ≤ B := by
    intro x hx
    have hs := (hsm x).1
    have h1 := hs.continuousOn_fderiv_of_isOpen (e x).open_source (by simp)
    have h2 := (hs.fderiv_of_isOpen (e x).open_source (m := 1)
      (by simp)).continuousOn_fderiv_of_isOpen (e x).open_source le_rfl
    have h3 := ((hsm x).2.continuousOn_fderiv_of_isOpen
      (e x).open_target (by simp)).comp (e x).continuousOn_toFun fun _ hq ↦ (e x).map_source hq
    exact (isCompact_closedBall x (r x)).exists_bound_of_continuousOn
      ((h1.prodMk (h3.prodMk h2)).mono (hsub x hx))
  choose! B hB using hbd
  -- The handles lie in the union of the balls for small `γ`.
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨⟨γ₁, hγ₁⟩, hγ₁W⟩ := exists_subset_nhds_of_isCompact'
    (V := fun γ : Ioo (0 : ℝ) 1 ↦ {p : V | (shape p).2 ≤ (γ : ℝ) ^ 2 ∧
      (shape p).1 ≤ (1 + (γ : ℝ)) ^ 2})
    (fun a b ↦ ⟨⟨min a b, lt_min a.property.1 b.property.1,
        (min_le_left _ _).trans_lt a.property.2⟩,
      setOfPred_shape_le_subset_setOfPred_shape_le (le_min a.property.1.le b.property.1.le)
        (min_le_left _ _),
      setOfPred_shape_le_subset_setOfPred_shape_le (le_min a.property.1.le b.property.1.le)
        (min_le_right _ _)⟩)
    (fun _ ↦ isCompact_setOfPred_shape_le _ _)
    (fun _ ↦ (isCompact_setOfPred_shape_le _ _).isClosed)
    (U := ⋃ x ∈ t, ball x (r x))
    (mem_nhdsSet_iff_forall.2 fun p hp ↦ (isOpen_biUnion fun x _ ↦ isOpen_ball).mem_nhds
      (hKt (iInter_setOfPred_shape_le_eq.subset hp)))
  -- The constants are sums over the finitely many balls.
  have hle {f : V → ℝ} {x : V} (hx : x ∈ t) : f x ≤ ∑ x ∈ t, |f x| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun x ↦ |f x|) (fun _ _ ↦ abs_nonneg _) hx)
  refine ⟨γ₁, hγ₁, ∑ x ∈ t, |B x|, ∑ x ∈ t, |C x|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun p ht hs ↦ ?_⟩
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (hγ₁W ⟨ht, hs⟩)
  have hpx := ball_subset_closedBall hpx
  have hB' := hB x hx p hpx
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at hB'
  have hCe := hC x (hKr (htK x hx)) p (hrU x (hKr (htK x hx)) hpx)
  rw [hw] at hCe
  have hpS := hsub x hx hpx
  exact ⟨Φ x, hpS,
    ((hsm x).1.contDiffAt ((e x).open_source.mem_nhds hpS)).of_le (by simp),
    ((hsm x).2.contDiffAt ((e x).open_target.mem_nhds ((e x).map_source hpS))).of_le (by simp),
    hB'.1.trans (hle hx), hB'.2.1.trans (hle hx),
    hB'.2.2.trans (hle hx), hCe.1.trans (by gcongr; exact hle hx),
    hCe.2.trans (by gcongr; exact hle hx)⟩

/-- A point `p` in the source of `Φ` followed by the chart of `M` at `y` lies in the source of `Φ`,
and `Φ p` lies in the source of that chart. -/
private theorem mem_source_of_mem_trans_chartAt_source
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    {y : M} {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hp : p ∈ (Φ.toOpenPartialHomeomorph.trans (chartAt E y)).source) :
    p ∈ Φ.source ∧ Φ p ∈ (chartAt E y).source := by
  simpa only [OpenPartialHomeomorph.trans_source, Φ.toOpenPartialHomeomorph_source,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, mem_inter_iff, mem_preimage] using hp

/-- The reading of `u ∘ Φ⁻¹` in the chart of `M` at `y`, near a point `Φ p` in that chart's
source: `u ∘ Φ⁻¹` is `C²` at `Φ p`, and in the chart it is `u ∘ e⁻¹` at `e p`, for `e` the map `Φ`
followed by the chart. -/
private theorem modelChart_reading [IsManifold 𝓘(ℝ, E) ∞ M]
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    {y : M} {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hp : p ∈ (Φ.toOpenPartialHomeomorph.trans (chartAt E y)).source)
    {u : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ} (hu : ContDiff ℝ 2 u) :
    Φ p ∈ (chartAt E y).source ∧ ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (u ∘ Φ.symm) (Φ p) ∧
      (u ∘ Φ.symm) ∘ (chartAt E y).symm = u ∘ (Φ.toOpenPartialHomeomorph.trans (chartAt E y)).symm ∧
      chartAt E y (Φ p) = Φ.toOpenPartialHomeomorph.trans (chartAt E y) p := by
  have hmem := mem_source_of_mem_trans_chartAt_source Φ hp
  have hΦp : Φ p ∈ Φ.target := Φ.map_source hmem.1
  refine ⟨hmem.2, hu.contMDiff.contMDiffAt.comp _
    ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hΦp)).of_le (by simp)), ?_, ?_⟩
  · rw [OpenPartialHomeomorph.coe_trans_symm, Φ.coe_toOpenPartialHomeomorph_symm,
      Function.comp_assoc]
  · rw [OpenPartialHomeomorph.trans_apply, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]

/-- The bounds on `∂̄e` at a point `p` with `t p ≤ γ ²`, for `0 < γ ≤ 1`, in terms of `γ`: if
`a ≤ C √(t p) ^ N` and `b ≤ C √(t p) ^ (N - 1)` with `N₀ + 2 ≤ N`, then `a ≤ C γ ^ (N₀ + 1)` and
`a d₂ + (a + b) d₁ ≤ 3 C γ ^ (N₀ + 1) max d₂ d₁` for `d₁, d₂ ≥ 0`. -/
private theorem le_pow_of_le_sqrt_pow {C γ t a b d₂ d₁ : ℝ} {N N₀ : ℕ} (hC : 0 ≤ C) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (ht : t ≤ γ ^ 2) (hN : N₀ + 2 ≤ N) (ha : a ≤ C * √t ^ N)
    (hb : b ≤ C * √t ^ (N - 1)) (hd₂ : 0 ≤ d₂) (hd₁ : 0 ≤ d₁) :
    a ≤ C * γ ^ (N₀ + 1) ∧ a * d₂ + (a + b) * d₁ ≤ 3 * C * γ ^ (N₀ + 1) * max d₂ d₁ := by
  have hsq : √t ≤ γ := by
    rw [← Real.sqrt_sq hγ.le]
    exact Real.sqrt_le_sqrt ht
  have hpow (n : ℕ) (hn : N₀ + 1 ≤ n) : C * √t ^ n ≤ C * γ ^ (N₀ + 1) :=
    calc C * √t ^ n ≤ C * γ ^ n := by gcongr
      _ ≤ C * γ ^ (N₀ + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hγ.le hγ1 hn) hC
  replace ha := ha.trans (hpow N (by omega))
  replace hb := hb.trans (hpow (N - 1) (by omega))
  have hg : 0 ≤ C * γ ^ (N₀ + 1) := mul_nonneg hC (pow_nonneg hγ.le _)
  refine ⟨ha, ?_⟩
  nlinarith [mul_le_mul ha (le_max_left d₂ d₁) hd₂ hg,
    mul_le_mul (add_le_add ha hb) (le_max_right d₂ d₁) hd₁ (add_nonneg hg hg)]

/-- **Margins carried to the manifold by the chart along a disc.** Let `Φ` be a smooth partial
diffeomorphism from the model space `ℂᵏ × ℂᵐ` to the complex manifold `M` that is holomorphic to
order `N` along the core (`IsHolomorphicToOrderAlongCore`), as
`SymplecticGeometry.exists_modelChart` gives it. Let `c > 0` and `N₀ + 2 ≤ N`. Then there is
`γ₀ ∈ (0, 1]` such that, for `0 < γ < γ₀`, the handle `{p | t p ≤ γ² ∧ s p ≤ (1 + γ)²}` lies in
the source of `Φ`, and for every `C²` function `u` on the model space that is strictly
plurisubharmonic at each point `p` of the handle, with
`c γ ^ N₀ max ‖D²u p‖ ‖Du p‖ ‖v‖² ≤ Re L(u)(p)(v, v)` for all `v`, the function `u ∘ Φ⁻¹` is
strictly plurisubharmonic at `Φ p` for every `p` in the handle. Here `(s, t) = shape p`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_comp_modelChart_symm [IsManifold 𝓘(ℂ, E) 2 M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {N : ℕ}
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    (hΦ : IsHolomorphicToOrderAlongCore N Φ)
    {c : ℝ} (hc : 0 < c) {N₀ : ℕ} (hN : N₀ + 2 ≤ N) :
    ∃ γ₀ ∈ Ioc (0 : ℝ) 1, ∀ γ ∈ Ioo 0 γ₀,
      {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ⊆ Φ.source ∧
      ∀ u : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ, ContDiff ℝ 2 u →
        (∀ p, (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 →
          IsStrictlyPlurisubharmonicAt u p ∧
          ∀ v, c * γ ^ N₀ * max ‖fderiv ℝ (fderiv ℝ u) p‖ ‖fderiv ℝ u p‖ * ‖v‖ ^ 2 ≤
            (leviForm u p v v).re) →
        ∀ p, (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 →
          IsManifoldStrictlyPlurisubharmonicAt E (u ∘ Φ.symm) (Φ p) := by
  obtain ⟨γ₁, hγ₁, K, Cc, hCc, hcov⟩ := exists_uniform_bounds_modelChart Φ hΦ
  obtain ⟨C₀, hC₀⟩ := le_re_leviForm_comp_symm
    (V := EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (W := E) K
  set C₀' := max C₀ 0
  have hden : 0 < 2 * (3 * C₀' * Cc + 1) := by positivity
  refine ⟨min γ₁ (c / (2 * (3 * C₀' * Cc + 1))), ⟨lt_min hγ₁.1 (div_pos hc hden),
    (min_le_left _ _).trans hγ₁.2.le⟩, fun γ hγ ↦ ?_⟩
  have hγγ₁ : γ ≤ γ₁ := hγ.2.le.trans (min_le_left _ _)
  have hγ1 : γ ≤ 1 := hγγ₁.trans hγ₁.2.le
  have hcov' (p) (ht : (shape p).2 ≤ γ ^ 2) (hs : (shape p).1 ≤ (1 + γ) ^ 2) :=
    hcov p (setOfPred_shape_le_subset_setOfPred_shape_le hγ.1.le hγγ₁ ⟨ht, hs⟩).1
      (setOfPred_shape_le_subset_setOfPred_shape_le hγ.1.le hγγ₁ ⟨ht, hs⟩).2
  refine ⟨fun p hp ↦ ?_, fun u hu hmargin p ht hs ↦ ?_⟩
  · obtain ⟨y, hpS, -⟩ := hcov' p hp.1 hp.2
    exact (mem_source_of_mem_trans_chartAt_source Φ hpS).1
  obtain ⟨y, hpS, hcd, hcds, hK₁, hK₂, hK₃, ha, hb⟩ := hcov' p ht hs
  set e := Φ.toOpenPartialHomeomorph.trans (chartAt E y)
  -- `u ∘ Φ⁻¹` is `C²` at `Φ p`, and its Levi form is read in the chart at `y`.
  obtain ⟨hy, hu', hsymm, hep⟩ := modelChart_reading Φ hpS hu
  rw [isManifoldStrictlyPlurisubharmonicAt_iff_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas y) hy hu', hsymm, hep, isStrictlyPlurisubharmonicAt_iff]
  intro w hw
  -- Write `w = De_p v` with `v ≠ 0`.
  set v := fderiv ℝ e.symm (e p) w
  have hvw : fderiv ℝ e p v = w := e.fderiv_apply_fderiv_symm_apply_of_mem_source hpS
    (hcd.differentiableAt (by norm_num)) (hcds.differentiableAt (by norm_num)) w
  have hv : v ≠ 0 := fun h ↦ hw (by rw [← hvw, h, map_zero])
  obtain ⟨hpsh, hm⟩ := hmargin p ht hs
  have hcomp := hC₀ e p hpS hcd hcds hK₁ hK₂ hK₃ u hu.contDiffAt v
  rw [hvw] at hcomp
  set a := ‖conjWirtingerDeriv e p‖
  set b := ‖fderiv ℝ (conjWirtingerDeriv e) p‖
  set d₂ := ‖fderiv ℝ (fderiv ℝ u) p‖
  set d₁ := ‖fderiv ℝ u p‖
  set D := max d₂ d₁
  have hL := isStrictlyPlurisubharmonicAt_iff.1 hpsh v hv
  have hmv := hm v
  have hd₁ : 0 ≤ d₁ := norm_nonneg (fderiv ℝ u p)
  obtain ⟨-, hX⟩ := le_pow_of_le_sqrt_pow hCc hγ.1 hγ1 ht hN ha hb
    (norm_nonneg (fderiv ℝ (fderiv ℝ u) p)) hd₁
  have hγc : 3 * C₀' * Cc * γ ≤ c / 2 := by
    have : γ ≤ c / (2 * (3 * C₀' * Cc + 1)) := hγ.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hden] at this
    nlinarith [hγ.1, mul_nonneg (le_max_right C₀ 0) hCc]
  have hX0 : 0 ≤ a * d₂ + (a + b) * d₁ := by positivity
  have hbound : C₀ * (a * d₂ + (a + b) * d₁) ≤ (c / 2) * γ ^ N₀ * D :=
    calc C₀ * (a * d₂ + (a + b) * d₁) ≤ C₀' * (a * d₂ + (a + b) * d₁) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
      _ ≤ C₀' * (3 * Cc * γ ^ (N₀ + 1) * D) := mul_le_mul_of_nonneg_left hX (le_max_right _ _)
      _ = (3 * C₀' * Cc * γ) * (γ ^ N₀ * D) := by ring
      _ ≤ (c / 2) * (γ ^ N₀ * D) :=
          mul_le_mul_of_nonneg_right hγc (mul_nonneg (pow_nonneg hγ.1.le _)
            (hd₁.trans (le_max_right d₂ d₁)))
      _ = (c / 2) * γ ^ N₀ * D := by ring
  have := mul_le_mul_of_nonneg_right hbound (sq_nonneg ‖v‖)
  linarith

/-- **`J`-convex levels carried to the manifold by the chart along a disc.** Let `Φ` be a smooth
partial diffeomorphism from the model space `ℂᵏ × ℂᵐ` to the complex manifold `M` that is
holomorphic to order `N` along the core (`IsHolomorphicToOrderAlongCore`), as
`SymplecticGeometry.exists_modelChart` gives it. Let `c > 0` and `N₀ + 2 ≤ N`. Then there is
`γ₀ ∈ (0, 1]` such that, for `0 < γ < γ₀`, the handle `{p | t p ≤ γ² ∧ s p ≤ (1 + γ)²}` lies in
the source of `Φ`, and for every `C²` function `u` on the model space whose Levi form at each
point `p` of the handle is positive on the complex tangencies of the level of `u` through `p`, with
`c γ ^ N₀ max ‖D²u p‖ ‖Du p‖ ‖v‖² ≤ Re L(u)(p)(v, v)` for those `v` with `Du p v = 0` and
`Du p (i v) = 0`, the Levi form of `u ∘ Φ⁻¹` at `Φ p` is positive on the complex tangencies of the
level of `u ∘ Φ⁻¹` through `Φ p`, for every `p` in the handle. Here `(s, t) = shape p`. -/
theorem isManifoldLeviPosLevelAt_comp_modelChart_symm [IsManifold 𝓘(ℂ, E) 2 M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {N : ℕ}
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    (hΦ : IsHolomorphicToOrderAlongCore N Φ)
    {c : ℝ} (hc : 0 < c) {N₀ : ℕ} (hN : N₀ + 2 ≤ N) :
    ∃ γ₀ ∈ Ioc (0 : ℝ) 1, ∀ γ ∈ Ioo 0 γ₀,
      {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ⊆ Φ.source ∧
      ∀ u : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ, ContDiff ℝ 2 u →
        (∀ p, (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 →
          IsLeviPosLevelAt u p ∧
          ∀ v, fderiv ℝ u p v = 0 → fderiv ℝ u p (Complex.I • v) = 0 →
            c * γ ^ N₀ * max ‖fderiv ℝ (fderiv ℝ u) p‖ ‖fderiv ℝ u p‖ * ‖v‖ ^ 2 ≤
              (leviForm u p v v).re) →
        ∀ p, (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 →
          IsManifoldLeviPosLevelAt E (u ∘ Φ.symm) (Φ p) := by
  obtain ⟨γ₁, hγ₁, K, Cc, hCc, hcov⟩ := exists_uniform_bounds_modelChart Φ hΦ
  obtain ⟨C₀, hC₀⟩ := le_re_leviForm_comp_symm
    (V := EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (W := E) K
  set C₀' := max C₀ 0
  set K' := max K 0
  -- `X γ` bounds the two losses, relative to `γ ^ N₀ max ‖D²u p‖ ‖Du p‖ ‖v‖²`.
  set X := 5 * K' * Cc + 3 * C₀' * Cc with hXdef
  have hK' : 0 ≤ K' := le_max_right _ _
  have hden₁ : 0 < 8 * K' * Cc + 1 := by positivity
  have hden₂ : 0 < 8 * X + 1 := by positivity
  refine ⟨min γ₁ (min (1 / (8 * K' * Cc + 1)) (c / (8 * X + 1))),
    ⟨lt_min hγ₁.1 (lt_min (by positivity) (div_pos hc hden₂)), (min_le_left _ _).trans hγ₁.2.le⟩,
    fun γ hγ ↦ ?_⟩
  have hγγ₁ : γ ≤ γ₁ := hγ.2.le.trans (min_le_left _ _)
  have hγ1 : γ ≤ 1 := hγγ₁.trans hγ₁.2.le
  have hγ0 : 0 < γ := hγ.1
  have hγK : 8 * K' * Cc * γ ≤ 1 := by
    have : γ ≤ 1 / (8 * K' * Cc + 1) := hγ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hden₁] at this
    linarith only [this, hγ0]
  have hγX : X * γ ≤ c / 8 := by
    have : γ ≤ c / (8 * X + 1) := hγ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hden₂] at this
    linarith only [this, hγ0]
  have hcov' (p) (ht : (shape p).2 ≤ γ ^ 2) (hs : (shape p).1 ≤ (1 + γ) ^ 2) :=
    hcov p (setOfPred_shape_le_subset_setOfPred_shape_le hγ.1.le hγγ₁ ⟨ht, hs⟩).1
      (setOfPred_shape_le_subset_setOfPred_shape_le hγ.1.le hγγ₁ ⟨ht, hs⟩).2
  refine ⟨fun p hp ↦ ?_, fun u hu hmargin p ht hs ↦ ?_⟩
  · obtain ⟨y, hpS, -⟩ := hcov' p hp.1 hp.2
    exact (mem_source_of_mem_trans_chartAt_source Φ hpS).1
  obtain ⟨y, hpS, hcd, hcds, hK₁, hK₂, hK₃, ha, hb⟩ := hcov' p ht hs
  set e := Φ.toOpenPartialHomeomorph.trans (chartAt E y)
  -- `u ∘ Φ⁻¹` is `C²` at `Φ p`, and its levels are read in the chart at `y`.
  obtain ⟨hy, hu', hsymm, hep⟩ := modelChart_reading Φ hpS hu
  rw [isManifoldLeviPosLevelAt_iff_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas y) hy hu', hsymm, hep, isLeviPosLevelAt_iff]
  intro ξ hξ h₁ h₂
  have hd : DifferentiableAt ℝ e p := hcd.differentiableAt (by norm_num)
  have hds : DifferentiableAt ℝ e.symm (e p) := hcds.differentiableAt (by norm_num)
  -- Write `ξ = De_p v` with `v ≠ 0`.
  set v := fderiv ℝ e.symm (e p) ξ
  have hvξ : fderiv ℝ e p v = ξ := e.fderiv_apply_fderiv_symm_apply_of_mem_source hpS hd hds ξ
  have hv : v ≠ 0 := fun h ↦ hξ (by rw [← hvξ, h, map_zero])
  obtain ⟨hlev, hm⟩ := hmargin p ht hs
  -- The derivative of `u ∘ e⁻¹` at `e p` is `Du p ∘ De⁻¹`.
  set ℓ := fderiv ℝ u p
  have hchain (z) : fderiv ℝ (u ∘ e.symm) (e p) z = ℓ (fderiv ℝ e.symm (e p) z) := by
    have hu₁ : DifferentiableAt ℝ u (e.symm (e p)) := hu.differentiable (by norm_num) _
    rw [fderiv_comp _ hu₁ hds, ContinuousLinearMap.comp_apply, e.left_inv hpS]
  have hℓv : ℓ v = 0 := (hchain ξ).symm.trans h₁
  have hℓw : ℓ (fderiv ℝ e.symm (e p) (Complex.I • fderiv ℝ e p v)) = 0 := by
    rw [hvξ, ← hchain]
    exact h₂
  -- `ℓ (I • v)` is small, by the defect of complex linearity of `e`.
  set a := ‖conjWirtingerDeriv e p‖
  set n := ‖v‖
  have hK : 0 ≤ K := (norm_nonneg _).trans hK₁
  have hIv : |ℓ (Complex.I • v)| ≤ ‖ℓ‖ * (2 * K * a * n) := by
    have h : ℓ (Complex.I • v) =
        -ℓ (fderiv ℝ e.symm (e p) (Complex.I • fderiv ℝ e p v) - Complex.I • v) := by
      rw [map_sub, hℓw, zero_sub, neg_neg]
    rw [h, abs_neg, ← Real.norm_eq_abs]
    refine ℓ.le_opNorm_of_le ((e.norm_fderiv_symm_I_smul_fderiv_apply_sub_I_smul_le hpS hd hds
      v).trans ?_)
    gcongr
  -- A complex tangency `v₀` of the level of `u` near `v`.
  have hlam : ‖(StrongDual.extendRCLike ℓ : StrongDual ℂ _) v‖ ≤ ‖ℓ‖ * (2 * K * a * n) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [StrongDual.sq_norm_extendRCLike_apply, hℓv, RCLike.I_to_complex, zero_pow two_ne_zero,
      zero_add]
    exact sq_le_sq.2 (hIv.trans (le_abs_self _))
  obtain ⟨v₀, hv₀, hvv₀⟩ :=
    StrongDual.exists_extendRCLike_apply_eq_zero_norm_sub_le ℓ (by positivity) hlam
  rw [StrongDual.extendRCLike_apply_eq_zero_iff, RCLike.I_to_complex] at hv₀
  set d₂ := ‖fderiv ℝ (fderiv ℝ u) p‖
  set D := max d₂ ‖ℓ‖
  have hd₂ : 0 ≤ d₂ := norm_nonneg (fderiv ℝ (fderiv ℝ u) p)
  have hD : 0 ≤ D := hd₂.trans (le_max_left _ _)
  obtain ⟨ha', hloss⟩ := le_pow_of_le_sqrt_pow hCc hγ0 hγ1 ht hN ha hb hd₂ (norm_nonneg ℓ)
  -- `‖v - v₀‖ ≤ 4 K' Cc γ ^ (N₀ + 1) ‖v‖ ≤ ‖v‖ / 2`.
  set δ := ‖v - v₀‖
  have hn : 0 < n := norm_pos_iff.2 hv
  have hγN : γ ^ (N₀ + 1) = γ * γ ^ N₀ := by ring
  have hγN₀ : γ ^ N₀ ≤ 1 := pow_le_one₀ hγ0.le hγ1
  have hδ : δ ≤ 4 * K' * Cc * γ ^ (N₀ + 1) * n := by
    have := mul_le_mul (le_max_left K 0) ha' (norm_nonneg _) hK'
    linarith only [hvv₀, mul_le_mul_of_nonneg_right this hn.le]
  have hδn : δ ≤ n / 2 :=
    calc δ ≤ 4 * K' * Cc * γ ^ (N₀ + 1) * n := hδ
      _ = 4 * K' * Cc * γ * n * γ ^ N₀ := by rw [hγN]; ring
      _ ≤ 4 * K' * Cc * γ * n * 1 := mul_le_mul_of_nonneg_left hγN₀ (by positivity)
      _ ≤ n / 2 := by linarith only [mul_le_mul_of_nonneg_right hγK hn.le]
  have hv₀n : n / 2 ≤ ‖v₀‖ := by
    have := norm_sub_norm_le v (v - v₀)
    rw [sub_sub_cancel] at this
    linarith only [this, hδn]
  have hv₀n' : ‖v₀‖ ≤ n + δ := by
    have := norm_sub_le v (v - v₀)
    rw [sub_sub_cancel] at this
    linarith only [this]
  have hv₀ne : v₀ ≠ 0 := norm_pos_iff.1 (by linarith only [hv₀n, hn])
  -- The margin on `v₀`.
  obtain ⟨G, hGdef⟩ : ∃ G, G = γ ^ N₀ * D * n ^ 2 := ⟨_, rfl⟩
  have hG : 0 ≤ G := by rw [hGdef]; positivity
  have hpos := isLeviPosLevelAt_iff.1 hlev v₀ hv₀ne hv₀.1 hv₀.2
  have hm₀ : c * G / 4 ≤ (leviForm u p v₀ v₀).re := by
    refine le_trans ?_ (hm v₀ hv₀.1 hv₀.2)
    have h : n ^ 2 / 4 ≤ ‖v₀‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hv₀n 2
      linarith only [this]
    calc c * G / 4 = c * γ ^ N₀ * D * (n ^ 2 / 4) := by rw [hGdef]; ring
      _ ≤ c * γ ^ N₀ * D * ‖v₀‖ ^ 2 := mul_le_mul_of_nonneg_left h (by positivity)
  -- The move from `v₀` to `v`.
  have hq (x z : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
      |fderiv ℝ (fderiv ℝ u) p x x - fderiv ℝ (fderiv ℝ u) p z z| ≤ d₂ * (‖x‖ + ‖z‖) * ‖x - z‖ := by
    rw [← Real.norm_eq_abs]
    exact ContinuousLinearMap.norm_apply_apply_sub_apply_apply_le _ x z
  have h₁ := hq v v₀
  have h₂ := hq (Complex.I • v) (Complex.I • v₀)
  rw [← smul_sub, norm_smul, norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul,
    one_mul] at h₂
  have h₃ : d₂ * (n + ‖v₀‖) * δ ≤ 10 * K' * Cc * γ * G :=
    calc d₂ * (n + ‖v₀‖) * δ ≤ D * (5 / 2 * n) * (4 * K' * Cc * γ ^ (N₀ + 1) * n) :=
          mul_le_mul (mul_le_mul (le_max_left _ _) (by linarith only [hv₀n', hδn]) (by positivity)
            hD) hδ
            (norm_nonneg _) (by positivity)
      _ = 10 * K' * Cc * γ * G := by rw [hGdef, hγN]; ring
  have hmove : (leviForm u p v₀ v₀).re - 5 * K' * Cc * γ * G ≤ (leviForm u p v v).re := by
    rw [re_leviForm_apply, re_leviForm_apply]
    linarith only [(abs_le.1 h₁).1, (abs_le.1 h₂).1, h₃]
  -- The change of chart.
  have hcomp := hC₀ e p hpS hcd hcds hK₁ hK₂ hK₃ u hu.contDiffAt v
  rw [hvξ] at hcomp
  have hchart : C₀ * (a * d₂ + (a + ‖fderiv ℝ (conjWirtingerDeriv e) p‖) * ‖ℓ‖) * n ^ 2 ≤
      3 * C₀' * Cc * γ * G :=
    calc C₀ * (a * d₂ + (a + ‖fderiv ℝ (conjWirtingerDeriv e) p‖) * ‖ℓ‖) * n ^ 2
        ≤ C₀' * (3 * Cc * γ ^ (N₀ + 1) * D) * n ^ 2 := by
          gcongr
          · exact le_max_left _ _
      _ = 3 * C₀' * Cc * γ * G := by rw [hGdef, hγN]; ring
  have hXG : (5 * K' * Cc * γ + 3 * C₀' * Cc * γ) * G ≤ c / 8 * G := by
    have := mul_le_mul_of_nonneg_right hγX hG
    rwa [hXdef, add_mul] at this
  linarith only [hcomp, hchart, hmove, hm₀, hpos, hXG]

end Chart

end SymplecticGeometry

end
