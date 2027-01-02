/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import SymplecticGeometry.Analysis.Complex.CauchyEstimate
import SymplecticGeometry.Geometry.Manifold.ChartedSpace
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas

/-!
# Cauchy's estimate on a compact subset of a complex manifold

For a complex manifold `M` modelled on a complex normed space `E`, a compact set `K` inside an
open set `U`, and a map `f` holomorphic on `U` with `‖f‖ ≤ ε` there, these bound the derivative
of `f` read in charts on `K` by `C * ε`, with `C` depending only on `K`, `U` and the charts:

* `IsCompact.exists_norm_fderiv_comp_symm_le_of_mem_maximalAtlas`: in one chart of the maximal
  atlas whose source contains `K`;
* `IsCompact.exists_norm_fderiv_comp_extChartAt_symm_le`: the same in the chart at a point whose
  source contains `K`;
* `IsCompact.exists_finset_norm_fderiv_comp_extChartAt_symm_le`: `K` is the union of finitely
  many compact pieces, each inside the source of one chart, and the bound holds on each piece in
  its chart, with one `C` for all of them.

The bound in one chart is the estimate on a compact subset of `E`,
`IsCompact.exists_norm_fderiv_le_mul`, applied to `f` read in the chart, on the image of `K`; the
last applies the one in the chart at a point to the compact pieces of `K` that
`IsCompact.exists_finset_isCompact_subset_chartAt_source` gives.
-/

public section

open Set
open scoped Manifold

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]

/-- **Cauchy's estimate in a chart.** Let `K` be a compact set inside an open set `U` of a
complex manifold, with `K` inside the source of a chart `e` of the maximal atlas. There is `C ≥ 0`
such that every `f` holomorphic on `U` with `‖f‖ ≤ ε` on `U` has, read in `e`, derivative of norm
at most `C * ε` at each point of `K`. -/
theorem IsCompact.exists_norm_fderiv_comp_symm_le_of_mem_maximalAtlas {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 M) (hKe : K ⊆ e.source) :
    ∃ C, 0 ≤ C ∧ ∀ (f : M → F) (ε : ℝ), MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, F) f U →
      (∀ y ∈ U, ‖f y‖ ≤ ε) → ∀ y ∈ K, ‖fderiv ℂ (f ∘ e.symm) (e y)‖ ≤ C * ε := by
  have hL : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKe)
  have hLW : e '' K ⊆ e.target ∩ e.symm ⁻¹' U := by
    rw [← e.image_source_inter_eq']
    exact image_mono (subset_inter hKe hKU)
  obtain ⟨C, hC0, hC⟩ :=
    hL.exists_norm_fderiv_le_mul (F := F) (e.isOpen_inter_preimage_symm hU) hLW
  exact ⟨C, hC0, fun f ε hf hfε y hy ↦ hC _ ε (hf.differentiableOn_comp_symm_of_mem_maximalAtlas he)
    (fun z hz ↦ hfε _ hz.2) _ ⟨y, hy, rfl⟩⟩

/-- **Cauchy's estimate in the chart at a point.** Let `K` be a compact set inside an open set `U`
of a complex manifold, with `K` inside the source of the chart at `x₀`. There is `C ≥ 0` such that
every `f` holomorphic on `U` with `‖f‖ ≤ ε` on `U` has, read in the chart at `x₀`, derivative
of norm at most `C * ε` at each point of `K`. -/
theorem IsCompact.exists_norm_fderiv_comp_extChartAt_symm_le {K U : Set M} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {x₀ : M} (hKx₀ : K ⊆ (chartAt E x₀).source) :
    ∃ C, 0 ≤ C ∧ ∀ (f : M → F) (ε : ℝ), MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, F) f U →
      (∀ y ∈ U, ‖f y‖ ≤ ε) → ∀ y ∈ K,
        ‖fderiv ℂ (f ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (extChartAt 𝓘(ℂ, E) x₀ y)‖ ≤ C * ε := by
  obtain ⟨C, hC0, hC⟩ := hK.exists_norm_fderiv_comp_symm_le_of_mem_maximalAtlas (F := F) hU hKU
    (IsManifold.chart_mem_maximalAtlas x₀) hKx₀
  refine ⟨C, hC0, fun f ε hf hfε y hy ↦ ?_⟩
  rw [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp]
  exact hC f ε hf hfε y hy

/-- **Cauchy's estimate on a compact set, in finitely many charts.** Let `K` be a compact set
inside an open set `U` of a Hausdorff complex manifold. Then `K` is the union of finitely many
compact sets `L x`, for `x` in a finite set `s`, each inside the source of the chart at `x`, and
there is `C ≥ 0` such that every `f` holomorphic on `U` with `‖f‖ ≤ ε` on `U` has, read in the
chart at `x`, derivative of norm at most `C * ε` at each point of `L x`. -/
theorem IsCompact.exists_finset_norm_fderiv_comp_extChartAt_symm_le [T2Space M] {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (s : Finset M) (L : M → Set M) (C : ℝ), 0 ≤ C ∧ K = ⋃ x ∈ s, L x ∧
      (∀ x, IsCompact (L x) ∧ L x ⊆ (chartAt E x).source) ∧
      ∀ x ∈ s, ∀ y ∈ L x, ∀ (f : M → F) (ε : ℝ), MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, F) f U →
        (∀ z ∈ U, ‖f z‖ ≤ ε) →
          ‖fderiv ℂ (f ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x y)‖ ≤ C * ε := by
  obtain ⟨t, L, hLc, hLK, hLs, hKL⟩ := hK.exists_finset_isCompact_subset_chartAt_source E
  choose C hC0 hC using fun x ↦
    (hLc x).exists_norm_fderiv_comp_extChartAt_symm_le (F := F) hU ((hLK x).trans hKU) (hLs x)
  refine ⟨t, L, ∑ x ∈ t, C x, Finset.sum_nonneg fun x _ ↦ hC0 x, hKL,
    fun x ↦ ⟨hLc x, hLs x⟩, fun x hx y hy f ε hf hfε ↦ ?_⟩
  refine (hC x f ε hf hfε y hy).trans ?_
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ ↦ hC0 i) hx)
    ((norm_nonneg _).trans (hfε y (hKU (hLK x hy))))
