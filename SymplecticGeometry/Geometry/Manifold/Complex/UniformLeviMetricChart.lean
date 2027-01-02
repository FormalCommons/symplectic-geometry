/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.HolomorphicTwoJet
public import SymplecticGeometry.Geometry.Manifold.Complex.LeviMetricChart
import Mathlib.Topology.MetricSpace.Thickening
import SymplecticGeometry.Geometry.Manifold.ChartedSpace
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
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

The last lemma needs no plurisubharmonicity: for any smooth real `φ` and `ε > 0`, one radius
serves every `x ∈ K` in the estimate of `φ ∘ e.symm` near `e x` by the real part of its
holomorphic 2-jet `SymplecticGeometry.holomorphicTwoJet` at `e x` minus its Levi form there, with
error at most `ε ‖z - e x‖²`
(`IsCompact.exists_pos_forall_abs_re_holomorphicTwoJet_comp_extChartAt_symm_sub_le`). It is
`SymplecticGeometry.exists_pos_forall_abs_re_holomorphicTwoJet_sub_le` applied to the image of
`K` in the chart.

The proof applies Tau Ceti's estimates over a compact set to the image of `K` in the chart. Its
`IsCompact.exists_pos_cthickening_subset_forall_mul_norm_sq_le` gives a closed thickening of the
image inside the chart's target on which `G` is uniformly coercive, and
`IsCompact.exists_forall_le_mul_norm_sq` bounds `G` above on it. For the constant families
`fun _ ↦ G` and `fun _ ↦ f`, `IsCompact.exists_pos_forall_norm_sub_le_mul` gives the Lipschitz
bound on `G` and `IsCompact.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul` the quadratic
remainder of `f`. The radius is the least of the radii that these lemmas give.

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
  have hf : ContDiffOn ℝ ∞ f e.target := by
    have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
    rw [hf_def, he, extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ]
    exact contMDiffOn_iff_contDiffOn.1 <|
      φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
  have hG : ContDiffOn ℝ ∞ G e.target := contDiffOn_leviMetricInChart φ x₀
  -- A closed thickening of the image of `K` inside the target, on which `G` is coercive.
  obtain ⟨ρ, hρ, hρU, c, hc, hcG⟩ := hT.exists_pos_cthickening_subset_forall_mul_norm_sq_le hU
    hTU hG.continuousOn fun z hz v hv ↦ leviMetricInChart_apply_self_pos (hTU hz) (hφ _) hv
  -- The upper bound on `G` over that compact thickening.
  obtain ⟨B, hB⟩ := hT.cthickening.exists_forall_le_mul_norm_sq (hG.continuousOn.mono hρU)
  -- The Lipschitz bound on `G` and the quadratic remainder of `f` at the points of `e '' K`,
  -- for the constant families `fun _ ↦ G` and `fun _ ↦ f` over `e '' K`.
  have hGT : ∀ z ∈ e '' K, ContDiffAt ℝ 1 (Function.uncurry fun (_ : E) ↦ G) (z, z) :=
    fun z hz ↦ by simpa [Function.uncurry_def, Function.comp_def] using
      ((hG.contDiffAt (hU.mem_nhds (hTU hz))).of_le (by simp)).comp (z, z) contDiffAt_snd
  have hfT : ∀ z ∈ e '' K, ContDiffAt ℝ 2 (Function.uncurry fun (_ : E) ↦ f) (z, z) :=
    fun z hz ↦ by simpa [Function.uncurry_def, Function.comp_def] using
      ((hf.contDiffAt (hU.mem_nhds (hTU hz))).of_le (by simp)).comp (z, z) contDiffAt_snd
  obtain ⟨δ₁, hδ₁, L₁, hL₁⟩ :=
    hT.exists_pos_forall_norm_sub_le_mul hGT (x := fun z ↦ z) continuousOn_id
  obtain ⟨δ₂, hδ₂, L₂, hL₂⟩ :=
    hT.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul hfT (x := fun z ↦ z) continuousOn_id
  -- The bound on `Df` over `e '' K`.
  obtain ⟨A, hA⟩ := hT.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).mono hTU)
  set r := min ρ (min δ₁ δ₂)
  have hball : ∀ x ∈ K, closedBall (e x) r ⊆ cthickening ρ (e '' K) := fun x hx ↦
    (closedBall_subset_closedBall (min_le_left _ _)).trans
      (closedBall_subset_cthickening (mem_image_of_mem e hx) ρ)
  refine ⟨r, by positivity, c, hc, max B c, le_max_right _ _, max A (max L₁ L₂), fun x hx ↦ ?_⟩
  have hxe : x ∈ e.source := hKe hx
  have hex : e x ∈ e '' K := mem_image_of_mem e hx
  refine ⟨(hball x hx).trans hρU, fun z hz ↦ ?_, (hA _ hex).trans (le_max_left _ _), fun u v ↦ ?_⟩
  · have hzr : ‖z - e x‖ ≤ r := by rwa [← dist_eq_norm, ← mem_closedBall]
    refine ⟨fun v ↦ ⟨hcG z (hball x hx hz) v, ?_⟩, ?_, ?_⟩
    · -- The upper bound on `G`.
      exact (hB z (hball x hx hz) v).trans (by gcongr; exact le_max_left _ _)
    · -- The Lipschitz bound on `G`.
      refine (hL₁ _ hex z (hzr.trans ((min_le_right _ _).trans (min_le_left _ _)))).trans ?_
      gcongr
      exact (le_max_left _ _).trans (le_max_right _ _)
    · -- The first-order remainder of `f`.
      have hrem := hL₂ _ hex (z - e x) 0 (hzr.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (by simpa using hδ₂.le)
      have hfx : f (e x) = φ x := by rw [hf_def, Function.comp_apply, e.left_inv hxe]
      simp only [add_sub_cancel, add_zero, sub_zero, norm_zero, norm_nonneg, max_eq_left, hfx,
        Real.norm_eq_abs] at hrem
      refine hrem.trans ?_
      rw [mul_assoc, ← sq]
      gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)
  · -- The metric at `x` read in the chart.
    have h := leviMetric_mfderiv_extChartAt_symm φ (hTU hex) u v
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

omit [FiniteDimensional ℂ E] in
/-- **A uniform radius for the holomorphic 2-jets of a function read in a chart.** Let `φ` be a
smooth real function on `M` and `K` a compact subset of the source of the holomorphic chart
`e = extChartAt 𝓘(ℂ, E) x₀`, and write `f = φ ∘ e.symm`. For every `ε > 0` there is `r > 0`
such that for `x ∈ K` and `‖w - e x‖ ≤ r`, the real part of `holomorphicTwoJet f (e x) w`
differs from `φ (e.symm w)` minus the Levi form of `f` at `e x` on `w - e x` by at most
`ε ‖w - e x‖²`. -/
theorem _root_.IsCompact.exists_pos_forall_abs_re_holomorphicTwoJet_comp_extChartAt_symm_sub_le
    (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {x₀ : M} {K : Set M} (hK : IsCompact K)
    (hKs : K ⊆ (chartAt E x₀).source) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x ∈ K, ∀ w, ‖w - extChartAt 𝓘(ℂ, E) x₀ x‖ ≤ r →
      |(holomorphicTwoJet (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (extChartAt 𝓘(ℂ, E) x₀ x) w).re -
        (φ ((extChartAt 𝓘(ℂ, E) x₀).symm w) -
          (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (extChartAt 𝓘(ℂ, E) x₀ x)
            (w - extChartAt 𝓘(ℂ, E) x₀ x) (w - extChartAt 𝓘(ℂ, E) x₀ x)).re)| ≤
        ε * ‖w - extChartAt 𝓘(ℂ, E) x₀ x‖ ^ 2 := by
  have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  have hsrc : K ⊆ (extChartAt 𝓘(ℂ, E) x₀).source := by
    rw [extChartAt_source]; exact hKs
  have hf : ContDiffOn ℝ ∞ (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (extChartAt 𝓘(ℂ, E) x₀).target := by
    rw [extChartAt_modelWithCornersSelf_congr_scalars ℂ ℝ]
    exact φ.contMDiff.contDiffOn_comp_extChartAt_symm x₀
  obtain ⟨r, hr, h⟩ := exists_pos_forall_abs_re_holomorphicTwoJet_sub_le
    (hK.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hsrc))
    (f := φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hf.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
        ((extChartAt 𝓘(ℂ, E) x₀).map_source (hsrc hx)))).of_le (by simp)) hε
  exact ⟨r, hr, fun x hx w hw ↦ h _ ⟨x, hx, rfl⟩ w hw⟩

end SymplecticGeometry

end
