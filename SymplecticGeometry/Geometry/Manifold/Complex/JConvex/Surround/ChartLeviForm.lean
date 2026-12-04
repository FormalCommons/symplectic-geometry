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
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Handle
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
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
of the neighbourhoods where the bounds hold (`SymplecticGeometry.exists_setOfPred_shape_le_subset`),
which gives uniform constants there. The comparison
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
(`OpenPartialHomeomorph.norm_fderiv_symm_I_smul_fderiv_apply_sub_I_smul_le`). So `v` is close
to a complex tangency `v₀` of `u`, with `‖v₀‖ ≥ ‖v‖ / 2`, and moving from `v₀` to `v` costs at
most `5 K ‖∂̄e p‖ ‖D²u p‖ ‖v‖²` on the Levi diagonal
(`TauCeti.exists_re_leviForm_sub_le_of_abs_fderiv_I_smul_le`). The move and the change of chart
each cost a constant times `γ ^ (N₀ + 1) max ‖D²u‖ ‖Du‖ ‖v‖²`, below the margin on `v₀` for
small `γ`. The levels on `M` are read in the chart at `Φ p₀` by
`SymplecticGeometry.isManifoldLeviPosLevelAt_iff_of_mem_maximalAtlas`.

That margin is measured against `max ‖D²u p‖ ‖Du p‖`, which changes when `u` is replaced by
another defining function of the same level. The margin `SymplecticGeometry.IsLeviPosLevelMarginAt`
sees only the level of `u` through `p`, and is asked at one point. The chart carries it to `M`
too: at `p`, `IsLeviPosLevelMarginAt.exists_isLeviPosLevelAt_exp_mul_sub` gives
`q y = exp (β (y - p)) (u y - u p)` with the margin above at `p`, for `c / 9` in place of `c`,
so the estimate at one point applies to `q`. On `M`, `q ∘ Φ⁻¹` is a positive factor times
`u ∘ Φ⁻¹ - u p`, and this factor and the constant `u p` change nothing
(`SymplecticGeometry.isManifoldLeviPosLevelAt_mul_iff_of_eq_zero`,
`SymplecticGeometry.isManifoldLeviPosLevelAt_sub_const_iff`).

At a point `p₀` of the core `t = 0`, so for `N ≥ 2` both bounds give `∂̄e p₀ = 0` and
`D(∂̄e) p₀ = 0`; there the chart carries the Levi form exactly
(`TauCeti.leviForm_comp_symm_apply_of_conjWirtingerDeriv_eq_zero`), read on `M` in the chart at
`Φ p₀` as `TauCeti.manifoldLeviForm_def` defines it.

## Main results

* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_comp_modelChart_symm`: the margin
  carried to `M` by the chart.
* `SymplecticGeometry.isManifoldLeviPosLevelAt_comp_modelChart_symm`: the margin on the complex
  tangencies carried to `M` by the chart, for the `J`-convexity of the levels.
* `SymplecticGeometry.isManifoldLeviPosLevelAt_comp_modelChart_symm_of_isLeviPosLevelMarginAt`:
  the margin of a level at one point carried to `M` by the chart.
* `SymplecticGeometry.manifoldLeviForm_comp_symm_mfderiv_apply_of_mem_range`: at a point of the
  core, for `N ≥ 2`, the chart carries the Levi form exactly, on all pairs of vectors.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  the bound (8.1) and Theorem 4.2 (iv): a function that is `J`-convex with a margin stays
  `J`-convex for an almost complex structure close enough to the standard one; Corollary 4.3,
  for the `J`-convex levels of such a function; and §4.7, on the margin of a level rather than
  of a function, for the transfer of `IsLeviPosLevelMarginAt` at one point.
-/

public section

open Filter Manifold Metric Set Topology TauCeti
open scoped ContDiff

namespace SymplecticGeometry

variable {k m : ℕ}

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The map `Φ` followed by the chart of `M` at `y` is smooth on its source, and its inverse on
its target. -/
private theorem contDiffOn_trans_chartAt [IsManifold 𝓘(ℝ, E) ∞ M]
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞) (y : M) :
    ContDiffOn ℝ ∞ (Φ.toOpenPartialHomeomorph.trans (chartAt E y))
        (Φ.toOpenPartialHomeomorph.trans (chartAt E y)).source ∧
      ContDiffOn ℝ ∞ (Φ.toOpenPartialHomeomorph.trans (chartAt E y)).symm
        (Φ.toOpenPartialHomeomorph.trans (chartAt E y)).target := by
  have h := Φ.toOpenPartialHomeomorph.symm.contDiffOn_symm_trans_and_symm_of_contMDiffOn
    (ψ₂ := chartAt E y) Φ.symm.contMDiffOn Φ.contMDiffOn contMDiffOn_chart
    contMDiffOn_chart_symm
  rwa [OpenPartialHomeomorph.symm_symm] at h

/-- The uniform constants of the proof of `exists_bounds_modelChart_handle`: on a handle of some
width `γ₁ ∈ (0, 1)`, every point lies in the source of `Φ` followed by some chart of `M`, that
composite and its inverse are `C²` there, their first derivatives and the second derivative of
the composite are bounded by one `K`, and the bounds on `∂̄` hold with one constant `C ≥ 0`. -/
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
      ContDiffOn ℝ ∞ (e x).symm (e x).target :=
    contDiffOn_trans_chartAt Φ (Φ x)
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
  obtain ⟨γ₁, hγ₁, hγ₁W⟩ :=
    exists_setOfPred_shape_le_subset (isOpen_biUnion fun x _ ↦ isOpen_ball) hKt one_pos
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

/-- The reading of `Φ` in the chart of `M` at `y`, at a point `p` of the source of `e`, the map
`Φ` followed by that chart: `p` lies in the source of `Φ` and `Φ p` in that of the chart, and for
every `C²` function `u` on the model space, `u ∘ Φ⁻¹` is `C²` at `Φ p` and reads as `u ∘ e⁻¹` at
`e p` in the chart. -/
private theorem modelChart_reading [IsManifold 𝓘(ℝ, E) ∞ M]
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    {y : M} {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hp : p ∈ (Φ.toOpenPartialHomeomorph.trans (chartAt E y)).source) :
    p ∈ Φ.source ∧ Φ p ∈ (chartAt E y).source ∧
      ∀ u : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ, ContDiff ℝ 2 u →
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (u ∘ Φ.symm) (Φ p) ∧
        (u ∘ Φ.symm) ∘ (chartAt E y).symm =
          u ∘ (Φ.toOpenPartialHomeomorph.trans (chartAt E y)).symm ∧
        chartAt E y (Φ p) = Φ.toOpenPartialHomeomorph.trans (chartAt E y) p := by
  have hmem : p ∈ Φ.source ∧ Φ p ∈ (chartAt E y).source := by
    simpa only [OpenPartialHomeomorph.trans_source, Φ.toOpenPartialHomeomorph_source,
      PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, mem_inter_iff, mem_preimage] using hp
  have hΦp : Φ p ∈ Φ.target := Φ.map_source hmem.1
  refine ⟨hmem.1, hmem.2, fun u hu ↦ ⟨hu.contMDiff.contMDiffAt.comp _
    ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hΦp)).of_le (by simp)), ?_, ?_⟩⟩
  · rw [OpenPartialHomeomorph.coe_trans_symm, Φ.coe_toOpenPartialHomeomorph_symm,
      Function.comp_assoc]
  · rw [OpenPartialHomeomorph.trans_apply, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]

/-- **The Levi form through the chart along a disc, at a point of the core.** Let `Φ` be a
smooth partial diffeomorphism from the model space `ℂᵏ × ℂᵐ` to the complex manifold `M` that is
holomorphic to order `N ≥ 2` along the core (`IsHolomorphicToOrderAlongCore`). At a point `p₀` of
the core, for every function `g` on the model space that is `C²` at `p₀`, the Levi form of
`g ∘ Φ⁻¹` at `Φ p₀` on `(DΦ_{p₀} v, DΦ_{p₀} w)` is that of `g` at `p₀` on `(v, w)`. -/
theorem manifoldLeviForm_comp_symm_mfderiv_apply_of_mem_range [IsManifold 𝓘(ℝ, E) ∞ M]
    {N : ℕ}
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 2 ≤ N)
    {p₀ : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hp₀ : p₀ ∈ range (modelDisc k m))
    {g : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ} (hg : ContDiffAt ℝ 2 g p₀)
    (v w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    manifoldLeviForm E (g ∘ Φ.symm) (Φ p₀)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ p₀ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ p₀ w) =
      leviForm g p₀ v w := by
  set e := Φ.toOpenPartialHomeomorph.trans (chartAt E (Φ p₀))
  obtain ⟨U, hU, hUs, hUc, C, hC⟩ := (isHolomorphicToOrderAlongCore_def N Φ).1 hΦ p₀ hp₀
  have hw : writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) p₀ Φ = e := by
    simp [e]
  -- At a point of the core `t = 0`, so both bounds on `∂̄e` vanish there, as `N ≥ 2`.
  have ht : (shape p₀).2 = 0 := by
    obtain ⟨x, rfl⟩ := hp₀
    simp
  obtain ⟨h₀, h₁⟩ := hC p₀ (mem_of_mem_nhds hU)
  rw [hw, ht, Real.sqrt_zero, zero_pow (by omega), mul_zero] at h₀ h₁
  have hp : p₀ ∈ e.source := by
    rw [OpenPartialHomeomorph.trans_source, Φ.toOpenPartialHomeomorph_source,
      PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
    exact ⟨hUs (mem_of_mem_nhds hU), hUc (mem_of_mem_nhds hU)⟩
  have hs := contDiffOn_trans_chartAt Φ (Φ p₀)
  have hmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) Φ p₀ :=
    (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds
      (hUs (mem_of_mem_nhds hU)))).mdifferentiableAt (by simp)
  have hmv (x : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ p₀ x =
        fderiv ℝ e p₀ x := by
    rw [← hmd.fderiv_writtenInExtChartAt, hw, extChartAt_self_apply, modelWithCornersSelf_coe,
      id_eq]
    -- The two sides differ only in the instances of the tangent spaces, which are the model
    -- spaces.
    rfl
  have hfun : (g ∘ Φ.symm) ∘ (chartAt E (Φ p₀)).symm = g ∘ e.symm := by
    rw [OpenPartialHomeomorph.coe_trans_symm, Φ.coe_toOpenPartialHomeomorph_symm,
      Function.comp_assoc]
  have hpt : chartAt E (Φ p₀) (Φ p₀) = e p₀ := by
    rw [OpenPartialHomeomorph.trans_apply, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
  rw [hmv, hmv, manifoldLeviForm_def, hfun, hpt]
  exact leviForm_comp_symm_apply_of_conjWirtingerDeriv_eq_zero hp
    ((hs.1.contDiffAt (e.open_source.mem_nhds hp)).of_le (by simp))
    ((hs.2.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).of_le (by simp))
    (norm_le_zero_iff.1 h₀)
    ((ContinuousLinearMap.opNorm_zero_iff _).1 (le_antisymm h₁ (norm_nonneg _))) hg v w

/-- The bounds on `∂̄e` at a point `p` of a handle of width `γ ∈ (0, 1]`, in terms of `γ`: if
`t p ≤ γ ^ 2`, `a ≤ C √(t p) ^ N` and `b ≤ C √(t p) ^ (N - 1)` with `N₀ + 2 ≤ N`, then
`a ≤ C γ ^ (N₀ + 1)` and `a d₂ + (a + b) d₁ ≤ 3 C γ ^ (N₀ + 1) max d₂ d₁` for `d₁, d₂ ≥ 0`. Here
`t p = (shape p).2`. -/
private theorem le_pow_of_shape_le {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    {C γ a b d₂ d₁ : ℝ} {N N₀ : ℕ} (hC : 0 ≤ C) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (ht : (shape p).2 ≤ γ ^ 2) (hN : N₀ + 2 ≤ N) (ha : a ≤ C * √(shape p).2 ^ N)
    (hb : b ≤ C * √(shape p).2 ^ (N - 1)) (hd₂ : 0 ≤ d₂) (hd₁ : 0 ≤ d₁) :
    a ≤ C * γ ^ (N₀ + 1) ∧ a * d₂ + (a + b) * d₁ ≤ 3 * C * γ ^ (N₀ + 1) * max d₂ d₁ := by
  have hsq : √(shape p).2 ≤ γ := by
    rw [← Real.sqrt_sq hγ.le]
    exact Real.sqrt_le_sqrt ht
  have hpow (n : ℕ) (hn : N₀ + 1 ≤ n) : C * √(shape p).2 ^ n ≤ C * γ ^ (N₀ + 1) :=
    calc C * √(shape p).2 ^ n ≤ C * γ ^ n := by gcongr
      _ ≤ C * γ ^ (N₀ + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hγ.le hγ1 hn) hC
  replace ha := ha.trans (hpow N (by omega))
  replace hb := hb.trans (hpow (N - 1) (by omega))
  have hg : 0 ≤ C * γ ^ (N₀ + 1) := mul_nonneg hC (pow_nonneg hγ.le _)
  refine ⟨ha, ?_⟩
  nlinarith [mul_le_mul ha (le_max_left d₂ d₁) hd₂ hg,
    mul_le_mul (add_le_add ha hb) (le_max_right d₂ d₁) hd₁ (add_nonneg hg hg)]

/-- The opening shared by the proofs of
`isManifoldStrictlyPlurisubharmonicAt_comp_modelChart_symm` and
`isManifoldLeviPosLevelAt_comp_modelChart_symm_of_le`. For `N₀ + 2 ≤ N` there are a width
`γ₁ ∈ (0, 1)` and constants `K` and `A ≥ 0` such that, for `0 < γ ≤ γ₁`, every point `p` of the
handle of width `γ` lies in the source of `Φ`, and there are a point `y` of `M` and a map `e`
(in the proof, `Φ` followed by the chart at `y`) with `p` in the source of `e`, `Φ p` in that of
the chart; `e` differentiable at `p` and `e⁻¹` at `e p`, with `‖De⁻¹‖ ≤ K` and
`‖∂̄e p‖ ≤ A γ ^ (N₀ + 1)`; and, for every `C²` function `u` on the model space, `u ∘ Φ⁻¹` is
`C²` at `Φ p` and reads as `u ∘ e⁻¹` at `e p` in the chart, and the change of chart loses at
most `A γ ^ (N₀ + 1) max ‖D²u p‖ ‖Du p‖ ‖v‖²` on the Levi diagonal. Here `(s, t) = shape p`. -/
private theorem exists_bounds_modelChart_handle [IsManifold 𝓘(ℝ, E) ∞ M] {N N₀ : ℕ}
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : N₀ + 2 ≤ N) :
    ∃ γ₁ ∈ Ioo (0 : ℝ) 1, ∃ K A : ℝ, 0 ≤ A ∧ ∀ γ, 0 < γ → γ ≤ γ₁ → ∀ p,
      (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 → p ∈ Φ.source ∧
      ∃ (y : M) (e : OpenPartialHomeomorph
        (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) E),
        p ∈ e.source ∧ Φ p ∈ (chartAt E y).source ∧ DifferentiableAt ℝ e p ∧
        DifferentiableAt ℝ e.symm (e p) ∧ ‖fderiv ℝ e.symm (e p)‖ ≤ K ∧
        ‖conjWirtingerDeriv e p‖ ≤ A * γ ^ (N₀ + 1) ∧
        ∀ u : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ, ContDiff ℝ 2 u →
          ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (u ∘ Φ.symm) (Φ p) ∧
          (u ∘ Φ.symm) ∘ (chartAt E y).symm = u ∘ e.symm ∧ chartAt E y (Φ p) = e p ∧
          ∀ v, (leviForm u p v v).re -
              A * γ ^ (N₀ + 1) * max ‖fderiv ℝ (fderiv ℝ u) p‖ ‖fderiv ℝ u p‖ * ‖v‖ ^ 2 ≤
            (leviForm (u ∘ e.symm) (e p) (fderiv ℝ e p v) (fderiv ℝ e p v)).re := by
  obtain ⟨γ₁, hγ₁, K, Cc, hCc, hcov⟩ := exists_uniform_bounds_modelChart Φ hΦ
  obtain ⟨C₀, hC₀⟩ := le_re_leviForm_comp_symm
    (V := EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (W := E) K
  set C₀' := max C₀ 0
  have hC₀' : 0 ≤ C₀' := le_max_right _ _
  refine ⟨γ₁, hγ₁, K, (3 * C₀' + 1) * Cc, by positivity, fun γ hγ hγγ₁ p ht hs ↦ ?_⟩
  have hp := setOfPred_shape_le_subset_setOfPred_shape_le hγ.le hγγ₁ ⟨ht, hs⟩
  obtain ⟨y, hpS, hcd, hcds, hK₁, hK₂, hK₃, ha, hb⟩ := hcov p hp.1 hp.2
  set e := Φ.toOpenPartialHomeomorph.trans (chartAt E y)
  obtain ⟨hpΦ, hy, hread⟩ := modelChart_reading Φ hpS
  have hγ1 : γ ≤ 1 := hγγ₁.trans hγ₁.2.le
  have hg : 0 ≤ Cc * γ ^ (N₀ + 1) := mul_nonneg hCc (pow_nonneg hγ.le _)
  have hle : Cc * γ ^ (N₀ + 1) ≤ (3 * C₀' + 1) * Cc * γ ^ (N₀ + 1) := by nlinarith
  refine ⟨hpΦ, y, e, hpS, hy, hcd.differentiableAt (by norm_num),
    hcds.differentiableAt (by norm_num), hK₂,
    ((le_pow_of_shape_le hCc hγ hγ1 ht hN ha hb le_rfl le_rfl).1.trans hle),
    fun u hu ↦ ⟨(hread u hu).1, (hread u hu).2.1, (hread u hu).2.2, fun v ↦ ?_⟩⟩
  -- The loss from the change of chart, by `le_re_leviForm_comp_symm`.
  have hcomp := hC₀ e p hpS hcd hcds hK₁ hK₂ hK₃ u hu.contDiffAt v
  set a := ‖conjWirtingerDeriv e p‖
  set b := ‖fderiv ℝ (conjWirtingerDeriv e) p‖
  set d₂ := ‖fderiv ℝ (fderiv ℝ u) p‖
  set d₁ := ‖fderiv ℝ u p‖
  have hd₂ : 0 ≤ d₂ := norm_nonneg (fderiv ℝ (fderiv ℝ u) p)
  have hd₁ : 0 ≤ d₁ := norm_nonneg (fderiv ℝ u p)
  obtain ⟨-, hX⟩ := le_pow_of_shape_le hCc hγ hγ1 ht hN ha hb hd₂ hd₁
  have hD : 0 ≤ max d₂ d₁ := hd₁.trans (le_max_right _ _)
  have hbound : C₀ * (a * d₂ + (a + b) * d₁) ≤
      (3 * C₀' + 1) * Cc * γ ^ (N₀ + 1) * max d₂ d₁ :=
    calc C₀ * (a * d₂ + (a + b) * d₁) ≤ C₀' * (a * d₂ + (a + b) * d₁) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C₀' * (3 * Cc * γ ^ (N₀ + 1) * max d₂ d₁) := mul_le_mul_of_nonneg_left hX hC₀'
      _ ≤ (3 * C₀' + 1) * Cc * γ ^ (N₀ + 1) * max d₂ d₁ := by
          nlinarith [mul_nonneg hg hD]
  have := mul_le_mul_of_nonneg_right hbound (sq_nonneg ‖v‖)
  linarith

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
  obtain ⟨γ₁, hγ₁, K, A, hA, hcov⟩ := exists_bounds_modelChart_handle Φ hΦ hN
  have hden : 0 < 2 * A + 1 := by positivity
  refine ⟨min γ₁ (c / (2 * A + 1)), ⟨lt_min hγ₁.1 (div_pos hc hden),
    (min_le_left _ _).trans hγ₁.2.le⟩, fun γ hγ ↦ ?_⟩
  have hγγ₁ : γ ≤ γ₁ := hγ.2.le.trans (min_le_left _ _)
  refine ⟨fun p hp ↦ (hcov γ hγ.1 hγγ₁ p hp.1 hp.2).1, fun u hu hmargin p ht hs ↦ ?_⟩
  obtain ⟨-, y, e, hpS, hy, hd, hds, -, -, hread⟩ := hcov γ hγ.1 hγγ₁ p ht hs
  -- `u ∘ Φ⁻¹` is `C²` at `Φ p`, and its Levi form is read in the chart at `y`.
  obtain ⟨hu', hsymm, hep, hcomp⟩ := hread u hu
  rw [isManifoldStrictlyPlurisubharmonicAt_iff_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas y) hy hu', hsymm, hep, isStrictlyPlurisubharmonicAt_iff]
  intro w hw
  -- Write `w = De_p v` with `v ≠ 0`.
  set v := fderiv ℝ e.symm (e p) w
  have hvw : fderiv ℝ e p v = w := e.fderiv_apply_fderiv_symm_apply_of_mem_source hpS hd hds w
  have hv : v ≠ 0 := fun h ↦ hw (by rw [← hvw, h, map_zero])
  obtain ⟨hpsh, hm⟩ := hmargin p ht hs
  have hcv := hcomp v
  rw [hvw] at hcv
  have hL := isStrictlyPlurisubharmonicAt_iff.1 hpsh v hv
  have hmv := hm v
  -- The loss from the change of chart is at most half the margin, since `A γ ≤ c / 2`.
  set D := max ‖fderiv ℝ (fderiv ℝ u) p‖ ‖fderiv ℝ u p‖
  have hD : 0 ≤ D := (norm_nonneg _).trans (le_max_right _ _)
  have hγA : A * γ ≤ c / 2 := by
    have : γ ≤ c / (2 * A + 1) := hγ.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hden] at this
    nlinarith [hγ.1]
  have hγN : γ ^ (N₀ + 1) = γ * γ ^ N₀ := by ring
  rw [hγN] at hcv
  have h := mul_le_mul_of_nonneg_right hγA
    (mul_nonneg (mul_nonneg (pow_nonneg hγ.1.le N₀) hD) (sq_nonneg ‖v‖))
  linarith only [hcv, hL, hmv, h]

/-- The estimate in the chart behind `isManifoldLeviPosLevelAt_comp_modelChart_symm_of_le`. Let
`e` be differentiable at `p ∈ e.source`, with `e.symm` differentiable at `e p` and
`‖De⁻¹‖ ≤ K`, so that `8 K ‖∂̄e p‖ ≤ 1`. Let the change of chart lose at most `L ‖v‖²` on the
Levi diagonal of `u` at `p`, and let the Levi form of `u` at `p` be positive on the complex
tangencies of its level, and at least `μ ‖v‖²` there, with `μ ≥ 0`. If the two losses,
`5 K ‖∂̄e p‖ ‖D²u p‖` from the move to a complex tangency and `L` from the change of chart, are
at most `μ / 8`, then the Levi form of `u ∘ e⁻¹` at `e p` is positive on the complex tangencies
of its level. -/
private theorem isLeviPosLevelAt_comp_symm_of_le
    {e : OpenPartialHomeomorph (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) E}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    {u : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ} {K L μ : ℝ}
    (hp : p ∈ e.source) (hd : DifferentiableAt ℝ e p) (hds : DifferentiableAt ℝ e.symm (e p))
    (hK : ‖fderiv ℝ e.symm (e p)‖ ≤ K) (hu : DifferentiableAt ℝ u p)
    (hcomp : ∀ v, (leviForm u p v v).re - L * ‖v‖ ^ 2 ≤
      (leviForm (u ∘ e.symm) (e p) (fderiv ℝ e p v) (fderiv ℝ e p v)).re)
    (hlev : IsLeviPosLevelAt u p)
    (hm : ∀ v, fderiv ℝ u p v = 0 → fderiv ℝ u p (Complex.I • v) = 0 →
      μ * ‖v‖ ^ 2 ≤ (leviForm u p v v).re)
    (hμ : 0 ≤ μ) (hKa : 8 * K * ‖conjWirtingerDeriv e p‖ ≤ 1)
    (hloss : 5 * K * ‖conjWirtingerDeriv e p‖ * ‖fderiv ℝ (fderiv ℝ u) p‖ + L ≤ μ / 8) :
    IsLeviPosLevelAt (u ∘ e.symm) (e p) := by
  rw [isLeviPosLevelAt_iff]
  intro ξ hξ h₁ h₂
  -- Write `ξ = De_p v` with `v ≠ 0`.
  set v := fderiv ℝ e.symm (e p) ξ
  have hvξ : fderiv ℝ e p v = ξ := e.fderiv_apply_fderiv_symm_apply_of_mem_source hp hd hds ξ
  have hv : v ≠ 0 := fun h ↦ hξ (by rw [← hvξ, h, map_zero])
  -- The derivative of `u ∘ e⁻¹` at `e p` is `Du p ∘ De⁻¹`.
  set ℓ := fderiv ℝ u p
  have hchain (z) : fderiv ℝ (u ∘ e.symm) (e p) z = ℓ (fderiv ℝ e.symm (e p) z) := by
    rw [fderiv_comp _ (by rwa [e.left_inv hp]) hds, ContinuousLinearMap.comp_apply,
      e.left_inv hp]
  have hℓv : ℓ v = 0 := (hchain ξ).symm.trans h₁
  have hℓw : ℓ (fderiv ℝ e.symm (e p) (Complex.I • fderiv ℝ e p v)) = 0 := by
    rw [hvξ, ← hchain]
    exact h₂
  -- `ℓ (I • v)` is small, by the defect of complex linearity of `e`.
  set a := ‖conjWirtingerDeriv e p‖
  set n := ‖v‖
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans hK
  have hIv : |ℓ (Complex.I • v)| ≤ ‖ℓ‖ * (2 * K * a * n) := by
    have h : ℓ (Complex.I • v) =
        -ℓ (fderiv ℝ e.symm (e p) (Complex.I • fderiv ℝ e p v) - Complex.I • v) := by
      rw [map_sub, hℓw, zero_sub, neg_neg]
    rw [h, abs_neg, ← Real.norm_eq_abs]
    refine ℓ.le_opNorm_of_le ((e.norm_fderiv_symm_I_smul_fderiv_apply_sub_I_smul_le hp hd hds
      v).trans ?_)
    gcongr
  -- A complex tangency `v₀` of the level of `u` near `v`, with the margin on it.
  obtain ⟨v₀, hv₀, hIv₀, hv₀n, hmove⟩ :=
    exists_re_leviForm_sub_le_of_abs_fderiv_I_smul_le
      (mul_nonneg (mul_nonneg two_pos.le hK₀) (norm_nonneg _)) (by linarith only [hKa]) hℓv hIv
  have hn : 0 < n := norm_pos_iff.2 hv
  have hv₀ne : v₀ ≠ 0 := norm_pos_iff.1 (by linarith only [hv₀n, hn])
  have hpos := isLeviPosLevelAt_iff.1 hlev v₀ hv₀ne hv₀ hIv₀
  have hm₀ : μ * (n ^ 2 / 4) ≤ (leviForm u p v₀ v₀).re := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hμ) (hm v₀ hv₀ hIv₀)
    have := pow_le_pow_left₀ (by positivity) hv₀n 2
    linarith only [this]
  -- The two losses are at most half the margin on `v₀`.
  have hcomp' := hcomp v
  rw [hvξ] at hcomp'
  have hloss' := mul_le_mul_of_nonneg_right hloss (sq_nonneg n)
  linarith only [hcomp', hmove, hm₀, hpos, hloss']

variable [IsManifold 𝓘(ℂ, E) 2 M] [IsManifold 𝓘(ℝ, E) ∞ M] {N : ℕ}
  (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
    𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)

/-- The step at one point of the proof of
`isManifoldLeviPosLevelAt_comp_modelChart_symm_of_isLeviPosLevelMarginAt`: at a point `p` of the
handle, if the Levi form of a `C²` function `u` is positive on the complex tangencies of the level
of `u` through `p`, and at least `c γ ^ N₀ max ‖D²u p‖ ‖Du p‖ ‖v‖²` on each of them, then the
Levi form of `u ∘ Φ⁻¹` at `Φ p` is positive on the complex tangencies of the level of `u ∘ Φ⁻¹`
through `Φ p`. The width `γ₀` depends only on `Φ`, `c` and `N₀`. Here `(s, t) = shape p`. -/
private theorem isManifoldLeviPosLevelAt_comp_modelChart_symm_of_le
    (hΦ : IsHolomorphicToOrderAlongCore N Φ)
    {c : ℝ} (hc : 0 < c) {N₀ : ℕ} (hN : N₀ + 2 ≤ N) :
    ∃ γ₀ ∈ Ioc (0 : ℝ) 1, ∀ γ ∈ Ioo 0 γ₀,
      {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ⊆ Φ.source ∧
      ∀ p, (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 →
        ∀ u : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ, ContDiff ℝ 2 u →
          IsLeviPosLevelAt u p →
          (∀ v, fderiv ℝ u p v = 0 → fderiv ℝ u p (Complex.I • v) = 0 →
            c * γ ^ N₀ * max ‖fderiv ℝ (fderiv ℝ u) p‖ ‖fderiv ℝ u p‖ * ‖v‖ ^ 2 ≤
              (leviForm u p v v).re) →
          IsManifoldLeviPosLevelAt E (u ∘ Φ.symm) (Φ p) := by
  obtain ⟨γ₁, hγ₁, K, A, hA, hcov⟩ := exists_bounds_modelChart_handle Φ hΦ hN
  set K' := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  -- `X γ` bounds the two losses, relative to `γ ^ N₀ max ‖D²u p‖ ‖Du p‖ ‖v‖²`.
  set X := 5 * K' * A + A with hXdef
  have hden₁ : 0 < 8 * K' * A + 1 := by positivity
  have hden₂ : 0 < 8 * X + 1 := by positivity
  refine ⟨min γ₁ (min (1 / (8 * K' * A + 1)) (c / (8 * X + 1))),
    ⟨lt_min hγ₁.1 (lt_min (by positivity) (div_pos hc hden₂)), (min_le_left _ _).trans hγ₁.2.le⟩,
    fun γ hγ ↦ ?_⟩
  have hγγ₁ : γ ≤ γ₁ := hγ.2.le.trans (min_le_left _ _)
  have hγ1 : γ ≤ 1 := hγγ₁.trans hγ₁.2.le
  have hγ0 : 0 < γ := hγ.1
  have hγK : 8 * K' * A * γ ≤ 1 := by
    have : γ ≤ 1 / (8 * K' * A + 1) := hγ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hden₁] at this
    linarith only [this, hγ0]
  have hγX : X * γ ≤ c / 8 := by
    have : γ ≤ c / (8 * X + 1) := hγ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hden₂] at this
    linarith only [this, hγ0]
  refine ⟨fun p hp ↦ (hcov γ hγ0 hγγ₁ p hp.1 hp.2).1, fun p ht hs u hu hlev hm ↦ ?_⟩
  obtain ⟨-, y, e, hpS, hy, hd, hds, hK, ha, hread⟩ := hcov γ hγ0 hγγ₁ p ht hs
  -- `u ∘ Φ⁻¹` is `C²` at `Φ p`, and its levels are read in the chart at `y`.
  obtain ⟨hu', hsymm, hep, hcomp⟩ := hread u hu
  rw [isManifoldLeviPosLevelAt_iff_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas y) hy hu', hsymm, hep]
  set a := ‖conjWirtingerDeriv e p‖
  set d₂ := ‖fderiv ℝ (fderiv ℝ u) p‖
  set D := max d₂ ‖fderiv ℝ u p‖
  have hd₂ : 0 ≤ d₂ := norm_nonneg (fderiv ℝ (fderiv ℝ u) p)
  have hD : 0 ≤ D := hd₂.trans (le_max_left _ _)
  have hγN : γ ^ (N₀ + 1) = γ * γ ^ N₀ := by ring
  have hKa : K * a ≤ K' * (A * (γ * γ ^ N₀)) := by
    rw [← hγN]
    exact mul_le_mul (le_max_left K 0) ha (norm_nonneg _) hK'
  rw [hγN] at hcomp
  refine isLeviPosLevelAt_comp_symm_of_le hpS hd hds hK (hu.differentiable (by norm_num) p)
    hcomp hlev hm (mul_nonneg (mul_nonneg hc.le (pow_nonneg hγ0.le _)) hD) ?_ ?_
  · -- `8 K a ≤ 8 K' A γ γ ^ N₀ ≤ 1`.
    have : 8 * K' * A * γ * γ ^ N₀ ≤ 8 * K' * A * γ * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hγ0.le hγ1) (by positivity)
    linarith only [hKa, this, hγK]
  · -- Both losses are at most `X γ γ ^ N₀ D ≤ c γ ^ N₀ D / 8`.
    have h₁ : K * a * d₂ ≤ K' * (A * (γ * γ ^ N₀)) * D :=
      mul_le_mul hKa (le_max_left _ _) hd₂ (by positivity)
    have h₃ : X * γ * (γ ^ N₀ * D) ≤ c / 8 * (γ ^ N₀ * D) :=
      mul_le_mul_of_nonneg_right hγX (by positivity)
    rw [hXdef] at h₃
    linarith only [h₁, h₃]

/-- **Margins of levels carried to the manifold by the chart along a disc.** Let `Φ` be a smooth
partial diffeomorphism from the model space `ℂᵏ × ℂᵐ` to the complex manifold `M` that is
holomorphic to order `N` along the core (`IsHolomorphicToOrderAlongCore`), as
`SymplecticGeometry.exists_modelChart` gives it. Let `c > 0` and `N₀ + 2 ≤ N`. Then there is
`γ₀ ∈ (0, 1]` such that, for `0 < γ < γ₀`, the handle `{p | t p ≤ γ² ∧ s p ≤ (1 + γ)²}` lies in
the source of `Φ`, and for every `C²` function `u` on the model space and every point `p` of the
handle, the margin `IsLeviPosLevelMarginAt (c γ ^ N₀) u p` of the level of `u` through `p` makes
the Levi form of `u ∘ Φ⁻¹` at `Φ p` positive on the complex tangencies of the level of
`u ∘ Φ⁻¹` through `Φ p`. The margin is asked at `p` alone, so `u` may depend on `p`. Here
`(s, t) = shape p`. -/
theorem isManifoldLeviPosLevelAt_comp_modelChart_symm_of_isLeviPosLevelMarginAt
    (hΦ : IsHolomorphicToOrderAlongCore N Φ)
    {c : ℝ} (hc : 0 < c) {N₀ : ℕ} (hN : N₀ + 2 ≤ N) :
    ∃ γ₀ ∈ Ioc (0 : ℝ) 1, ∀ γ ∈ Ioo 0 γ₀,
      {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ⊆ Φ.source ∧
      ∀ p, (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 →
        ∀ u : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ, ContDiff ℝ 2 u →
          IsLeviPosLevelMarginAt (c * γ ^ N₀) u p →
          IsManifoldLeviPosLevelAt E (u ∘ Φ.symm) (Φ p) := by
  obtain ⟨γ₀, hγ₀, hstep⟩ :=
    isManifoldLeviPosLevelAt_comp_modelChart_symm_of_le Φ hΦ (c := c / 9) (by positivity) hN
  refine ⟨γ₀, hγ₀, fun γ hγ ↦ ⟨(hstep γ hγ).1, fun p ht hs u hu hmargin ↦ ?_⟩⟩
  have hε : 0 < c * γ ^ N₀ := mul_pos hc (pow_pos hγ.1 _)
  -- The normalization `q = g (u - u p)` of `u` at `p`, with the margin `c / 9 γ ^ N₀` at `p`.
  obtain ⟨β, hDq, hlev, hm⟩ := hmargin.exists_isLeviPosLevelAt_exp_mul_sub hu.contDiffAt hε
  set g : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ :=
    fun y ↦ Real.exp (β (y - p))
  have hg : ContDiff ℝ 2 g := by fun_prop
  have hq := (hstep γ hγ).2 p ht hs (fun y ↦ g y * (u y - u p)) (hg.mul (hu.sub contDiff_const))
    hlev fun v h₁ h₂ ↦ by
      rw [hDq] at h₁ h₂
      have h := hm v h₁ h₂
      rwa [mul_div_right_comm] at h
  -- On `M`, `q ∘ Φ⁻¹` is `(g ∘ Φ⁻¹) (u ∘ Φ⁻¹ - u p)`, where `g ∘ Φ⁻¹ = 1` at `Φ p`.
  have hpΦ : p ∈ Φ.source := (hstep γ hγ).1 ⟨ht, hs⟩
  have hleft : Φ.symm (Φ p) = p := Φ.left_inv hpΦ
  have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 2
      Φ.symm (Φ p) :=
    (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hpΦ))).of_le (by simp)
  have hcomp {f : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ}
      (hf : ContDiff ℝ 2 f) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (f ∘ Φ.symm) (Φ p) :=
    hf.contMDiff.contMDiffAt.comp _ hsymm
  have hfun : (fun y ↦ g y * (u y - u p)) ∘ Φ.symm =
      (g ∘ Φ.symm) * fun y ↦ (u ∘ Φ.symm) y - u p := rfl
  rwa [hfun, isManifoldLeviPosLevelAt_mul_iff_of_eq_zero ((hcomp hu).sub contMDiffAt_const)
    (hcomp hg) (by rw [Function.comp_apply, hleft, sub_self]) (Real.exp_pos _),
    isManifoldLeviPosLevelAt_sub_const_iff] at hq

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
theorem isManifoldLeviPosLevelAt_comp_modelChart_symm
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
  obtain ⟨γ₀, hγ₀, h⟩ :=
    isManifoldLeviPosLevelAt_comp_modelChart_symm_of_isLeviPosLevelMarginAt Φ hΦ hc hN
  refine ⟨γ₀, hγ₀, fun γ hγ ↦ ⟨(h γ hγ).1, fun u hu hmargin p ht hs ↦ ?_⟩⟩
  obtain ⟨hlev, hm⟩ := hmargin p ht hs
  exact (h γ hγ).2 p ht hs u hu (hlev.isLeviPosLevelMarginAt hm)

end Chart

end SymplecticGeometry

end
