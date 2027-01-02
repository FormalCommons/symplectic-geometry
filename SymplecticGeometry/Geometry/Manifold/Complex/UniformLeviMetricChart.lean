/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.LeviMetricChart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import SymplecticGeometry.Geometry.Manifold.ChartedSpace
import SymplecticGeometry.Geometry.Manifold.IsManifold.ExtChartAt
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Bounds on the metric of a smooth function in holomorphic charts, uniform on a compact set

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, and let
`φ` be a smooth real function on `M` that is strictly plurisubharmonic at every point, such as a
Stein function (`SymplecticGeometry.IsSteinFunction.isStrictlyPlurisubharmonic`). In the
holomorphic chart `e = extChartAt 𝓘(ℂ, E) x₀` at a point `x₀`, the metric `g_φ` reads as the family
of bilinear forms `G = leviMetricInChart φ x₀` and `φ` as `f = φ ∘ e.symm`. For a compact set `K`
inside the chart's source, this file gives a radius `r > 0` and constants `0 < c ≤ C` and `L`
such that for every `x ∈ K`, with `z₀ = e x`, the closed ball of radius `r` about `z₀` lies in the
chart's target and, for `z` in it:

* `c ‖v‖² ≤ G z v v ≤ C ‖v‖²`;
* `‖G z - G z₀‖ ≤ L ‖z - z₀‖`;
* `|f z - f z₀ - Df(z₀) (z - z₀)| ≤ L ‖z - z₀‖²`, and `‖Df(z₀)‖ ≤ L`;

and `G z₀` is `g_φ` at `x` read through the differential of `e.symm`
(`IsCompact.exists_bounds_leviMetricInChart`). Covering an arbitrary compact set `K ⊆ M` by
finitely many compact sets, each inside the source of one chart, gives the same bounds with
constants that do not depend on the chart
(`IsCompact.exists_finset_bounds_leviMetricInChart`).

The radius is that of a closed thickening of the image of `K` that stays inside the chart's
target. On that compact thickening the first two derivatives of `f` and the first derivative of
`G` are bounded, which gives the upper bounds through the mean value inequality (for the
remainder of `f`, Tau Ceti's `LipschitzOnWith.norm_sub_sub_fderiv_le`); the lower bound
is Tau Ceti's uniform coercivity of a continuous family of positive forms on a compact set,
`IsCompact.exists_pos_forall_mul_norm_sq_le`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 2.
* [E. Giroux, J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], §3.
-/

public section

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Uniform bounds in one holomorphic chart.** Let `φ` be a smooth real function on `M`,
strictly plurisubharmonic at every point, and `K` a compact subset of the source of the chart at
`x₀`. Write `e = extChartAt 𝓘(ℂ, E) x₀`, `G = leviMetricInChart φ x₀` and `f = φ ∘ e.symm`. There
are `r > 0`, `0 < c ≤ C` and `L` such that for every `x ∈ K`, with `z₀ = e x`:
the closed ball of radius `r` about `z₀` lies in the target of `e`; for `z` in it,
`c ‖v‖² ≤ G z v v ≤ C ‖v‖²`, `‖G z - G z₀‖ ≤ L ‖z - z₀‖` and
`|φ (e.symm z) - φ x - Df(z₀) (z - z₀)| ≤ L ‖z - z₀‖²`; `‖Df(z₀)‖ ≤ L`; and `G z₀ u v` is the
metric `leviMetric φ` at `x` on the images of `u` and `v` under the differential of `e.symm`
at `z₀`. -/
theorem _root_.IsCompact.exists_bounds_leviMetricInChart {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hφ : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x) {x₀ : M} {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ (chartAt E x₀).source) :
    ∃ r > 0, ∃ c > 0, ∃ C, c ≤ C ∧ ∃ L, ∀ x ∈ K,
      closedBall (extChartAt 𝓘(ℂ, E) x₀ x) r ⊆ (extChartAt 𝓘(ℂ, E) x₀).target ∧
      (∀ z ∈ closedBall (extChartAt 𝓘(ℂ, E) x₀ x) r,
        (∀ v, c * ‖v‖ ^ 2 ≤ leviMetricInChart φ x₀ z v v ∧
          leviMetricInChart φ x₀ z v v ≤ C * ‖v‖ ^ 2) ∧
        ‖leviMetricInChart φ x₀ z - leviMetricInChart φ x₀ (extChartAt 𝓘(ℂ, E) x₀ x)‖ ≤
          L * ‖z - extChartAt 𝓘(ℂ, E) x₀ x‖ ∧
        |φ ((extChartAt 𝓘(ℂ, E) x₀).symm z) - φ x -
            fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (extChartAt 𝓘(ℂ, E) x₀ x)
              (z - extChartAt 𝓘(ℂ, E) x₀ x)| ≤
          L * ‖z - extChartAt 𝓘(ℂ, E) x₀ x‖ ^ 2) ∧
      ‖fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (extChartAt 𝓘(ℂ, E) x₀ x)‖ ≤ L ∧
      ∀ u v, leviMetric φ x
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℂ, E) x₀).symm (extChartAt 𝓘(ℂ, E) x₀ x) u)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℂ, E) x₀).symm (extChartAt 𝓘(ℂ, E) x₀ x) v) =
        leviMetricInChart φ x₀ (extChartAt 𝓘(ℂ, E) x₀ x) u v := by
  have : FiniteDimensional ℝ E := .complexToReal E
  have : ProperSpace E := FiniteDimensional.proper_real E
  set e := extChartAt 𝓘(ℂ, E) x₀ with he
  set f := φ ∘ e.symm with hf_def
  set G := leviMetricInChart φ x₀
  have hU : IsOpen e.target := isOpen_extChartAt_target x₀
  have hKe : K ⊆ e.source := by rwa [he, extChartAt_source]
  have hT : IsCompact (e '' K) := hK.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hKe)
  have hTU : e '' K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKe hx)
  -- A closed thickening `S` of the image of `K` inside the target, compact.
  obtain ⟨r, hr, hrU⟩ := hT.exists_cthickening_subset_open hU hTU
  set S := cthickening r (e '' K)
  have hS : IsCompact S := hT.cthickening
  have hball : ∀ x ∈ K, closedBall (e x) r ⊆ S := fun x hx ↦
    closedBall_subset_cthickening (mem_image_of_mem e hx) r
  -- Smoothness of `f` and `G` on the target, and bounds on `S`.
  have hf : ContDiffOn ℝ ∞ f e.target := by
    have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
    rw [hf_def, he, extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ]
    exact contMDiffOn_iff_contDiffOn.1 <|
      φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
  have hG : ContDiffOn ℝ ∞ G e.target := contDiffOn_leviMetricInChart φ x₀
  have hf₁ : ContDiffOn ℝ ∞ (fderiv ℝ f) e.target := hf.fderiv_of_isOpen hU (by simp)
  have hdiff₁ : ∀ z ∈ S, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.differentiableOn (by simp) z (hrU hz)).differentiableAt (hU.mem_nhds (hrU hz))
  have hdiff₂ : ∀ z ∈ S, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz ↦
    (hf₁.differentiableOn (by simp) z (hrU hz)).differentiableAt (hU.mem_nhds (hrU hz))
  have hdiffG : ∀ z ∈ S, DifferentiableAt ℝ G z := fun z hz ↦
    (hG.differentiableOn (by simp) z (hrU hz)).differentiableAt (hU.mem_nhds (hrU hz))
  obtain ⟨A₁, hA₁⟩ := hS.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).mono hrU)
  obtain ⟨A₂, hA₂⟩ := hS.exists_bound_of_continuousOn
    ((hf₁.continuousOn_fderiv_of_isOpen hU (by simp)).mono hrU)
  obtain ⟨A₃, hA₃⟩ := hS.exists_bound_of_continuousOn
    ((hG.continuousOn_fderiv_of_isOpen hU (by simp)).mono hrU)
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (f := G) (hG.continuousOn.mono hrU)
  -- The lower bound: `G` is a continuous family of positive forms on `S`.
  obtain ⟨c, hc, hcG⟩ := hS.exists_pos_forall_mul_norm_sq_le (hG.continuousOn.mono hrU)
    fun z hz v hv ↦ leviMetricInChart_apply_self_pos (hrU hz) (hφ _) hv
  refine ⟨r, hr, c, hc, max B c, le_max_right _ _, max A₁ (max A₂ A₃), fun x hx ↦ ?_⟩
  have hxe : x ∈ e.source := hKe hx
  have hz₀ : e x ∈ closedBall (e x) r := mem_closedBall_self hr.le
  have hz₀S : e x ∈ S := hball x hx hz₀
  refine ⟨(hball x hx).trans hrU, fun z hz ↦ ⟨fun v ↦ ⟨hcG z (hball x hx hz) v, ?_⟩, ?_, ?_⟩,
    (hA₁ _ hz₀S).trans (le_max_left _ _), fun u v ↦ ?_⟩
  · -- The upper bound on `G`.
    calc G z v v ≤ ‖G z v v‖ := Real.le_norm_self _
      _ ≤ ‖G z‖ * ‖v‖ * ‖v‖ := (G z).le_opNorm₂ v v
      _ = ‖G z‖ * ‖v‖ ^ 2 := by ring
      _ ≤ max B c * ‖v‖ ^ 2 := by
        gcongr
        exact (hB z (hball x hx hz)).trans (le_max_left _ _)
  · -- The Lipschitz bound on `G`.
    refine ((convex_closedBall (e x) r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ hdiffG w (hball x hx hw)) (fun w hw ↦ hA₃ w (hball x hx hw)) hz₀ hz).trans ?_
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)
  · -- The first-order remainder of `f`: its derivative is Lipschitz on the ball.
    have hA₂0 : 0 ≤ A₂ := (norm_nonneg _).trans (hA₂ _ hz₀S)
    have hlip : LipschitzOnWith (Real.toNNReal A₂) (fderiv ℝ f) (closedBall (e x) r) :=
      (convex_closedBall _ _).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun y hy ↦ hdiff₂ y (hball x hx hy)) fun y hy ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hA₂0]
          exact hA₂ y (hball x hx hy)
    have hrem := LipschitzOnWith.norm_sub_sub_fderiv_le hlip (fun w hw ↦ hdiff₁ w (hball x hx hw))
      (convex_closedBall _ _) hz₀ hz
    have hfx : f (e x) = φ x := by rw [hf_def, Function.comp_apply, e.left_inv hxe]
    rw [hfx, Real.norm_eq_abs, Real.coe_toNNReal _ hA₂0] at hrem
    refine hrem.trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · -- The metric at `x` read in the chart.
    have h := leviMetric_mfderiv_extChartAt_symm φ (hTU (mem_image_of_mem e hx)) u v
    rwa [e.left_inv hxe] at h

/-- **Uniform bounds in finitely many holomorphic charts.** Let `φ` be a smooth real function on
`M`, strictly plurisubharmonic at every point, and `K ⊆ M` compact. Then `K` is the union of
finitely many compact sets `Kᵢ`, indexed by points `i` of a finite set `s`, with `Kᵢ` inside the
source of the chart at `i`, and there are `r > 0`, `0 < c ≤ C` and `L` such that for every
`i ∈ s` and `x ∈ Kᵢ` the bounds of `IsCompact.exists_bounds_leviMetricInChart` hold in the
holomorphic chart `e = extChartAt 𝓘(ℂ, E) i`, with `G = leviMetricInChart φ i` and
`z₀ = e x`. -/
theorem _root_.IsCompact.exists_finset_bounds_leviMetricInChart [R1Space M]
    {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hφ : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x)
    {K : Set M} (hK : IsCompact K) :
    ∃ (s : Finset M) (Ks : M → Set M), (∀ i, IsCompact (Ks i)) ∧ (∀ i, Ks i ⊆ K) ∧
      (∀ i, Ks i ⊆ (chartAt E i).source) ∧ K = ⋃ i ∈ s, Ks i ∧
      ∃ r > 0, ∃ c > 0, ∃ C, c ≤ C ∧ ∃ L, ∀ i ∈ s, ∀ x ∈ Ks i,
        closedBall (extChartAt 𝓘(ℂ, E) i x) r ⊆ (extChartAt 𝓘(ℂ, E) i).target ∧
        (∀ z ∈ closedBall (extChartAt 𝓘(ℂ, E) i x) r,
          (∀ v, c * ‖v‖ ^ 2 ≤ leviMetricInChart φ i z v v ∧
            leviMetricInChart φ i z v v ≤ C * ‖v‖ ^ 2) ∧
          ‖leviMetricInChart φ i z - leviMetricInChart φ i (extChartAt 𝓘(ℂ, E) i x)‖ ≤
            L * ‖z - extChartAt 𝓘(ℂ, E) i x‖ ∧
          |φ ((extChartAt 𝓘(ℂ, E) i).symm z) - φ x -
              fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) i).symm) (extChartAt 𝓘(ℂ, E) i x)
                (z - extChartAt 𝓘(ℂ, E) i x)| ≤
            L * ‖z - extChartAt 𝓘(ℂ, E) i x‖ ^ 2) ∧
        ‖fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) i).symm) (extChartAt 𝓘(ℂ, E) i x)‖ ≤ L ∧
        ∀ u v, leviMetric φ x
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℂ, E) i).symm (extChartAt 𝓘(ℂ, E) i x) u)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℂ, E) i).symm (extChartAt 𝓘(ℂ, E) i x) v) =
          leviMetricInChart φ i (extChartAt 𝓘(ℂ, E) i x) u v := by
  obtain ⟨s, Ks, hKc, hKK, hKs, hKU⟩ := hK.exists_finset_isCompact_subset_chartAt_source E
  choose r hr c hc C _ L h using fun i ↦ (hKc i).exists_bounds_leviMetricInChart hφ (hKs i)
  -- Constants that work for every chart of the finite family.
  obtain ⟨r₀, hr₀s, hr₀⟩ : ∃ r₀, (∀ i ∈ s, r₀ ≤ r i) ∧ 0 < r₀ :=
    (((eventually_all_finset s).2 fun i _ ↦ eventually_le_nhds (hr i)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨c₀, hc₀s, hc₀⟩ : ∃ c₀, (∀ i ∈ s, c₀ ≤ c i) ∧ 0 < c₀ :=
    (((eventually_all_finset s).2 fun i _ ↦ eventually_le_nhds (hc i)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨C₀, hC₀s, hcC₀⟩ : ∃ C₀, (∀ i ∈ s, C i ≤ C₀) ∧ c₀ ≤ C₀ :=
    (((eventually_all_finset s).2 fun i _ ↦ eventually_ge_atTop (C i)).and
      (eventually_ge_atTop c₀)).exists
  obtain ⟨L₀, hL₀s⟩ : ∃ L₀, ∀ i ∈ s, L i ≤ L₀ :=
    ((eventually_all_finset s).2 fun i _ ↦ eventually_ge_atTop (L i)).exists
  refine ⟨s, Ks, hKc, hKK, hKs, hKU, r₀, hr₀, c₀, hc₀, C₀, hcC₀, L₀, fun i hi x hx ↦ ?_⟩
  obtain ⟨hU, hz, hD, hG₀⟩ := h i x hx
  have hsub := closedBall_subset_closedBall (x := extChartAt 𝓘(ℂ, E) i x) (hr₀s i hi)
  refine ⟨hsub.trans hU, fun z hz' ↦ ?_, hD.trans (hL₀s i hi), hG₀⟩
  obtain ⟨hv, hlip, hrem⟩ := hz z (hsub hz')
  refine ⟨fun v ↦ ⟨?_, ?_⟩, hlip.trans ?_, hrem.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_right (hc₀s i hi) (by positivity)).trans (hv v).1
  · exact (hv v).2.trans (mul_le_mul_of_nonneg_right (hC₀s i hi) (by positivity))
  · exact mul_le_mul_of_nonneg_right (hL₀s i hi) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (hL₀s i hi) (by positivity)

end SymplecticGeometry

end
