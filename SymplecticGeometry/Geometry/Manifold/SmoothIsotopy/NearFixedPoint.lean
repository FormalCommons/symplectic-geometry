/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import SymplecticGeometry.Analysis.Normed.Module.Ball.Homeomorph
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Comp
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Neighborhood
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.UnivBall
import SymplecticGeometry.Geometry.Manifold.SmoothIsotopy.DiscTheorem
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Extend
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# A diffeotopy near a fixed point ending at a given local diffeomorphism

TODO
-/

public section

open Set Metric Function Filter OpenPartialHomeomorph TauCeti Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

theorem exists_diffeotopy_forall_apply_eq_self_eventuallyEq
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) {O : Set M} (hO : IsOpen O) (hpO : p ∈ O)
    {ψ : M → M} (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ O) (hψp : ψ p = p)
    (hψd : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p))
    (hdet : 0 < (fderiv ℝ (chartAt E p ∘ ψ ∘ (chartAt E p).symm) (chartAt E p p)).det) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, E) ∞ M, ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧ (∀ t, Φ (t, p) = p) ∧ Φ.final =ᶠ[𝓝 p] ψ := by
  set φ := chartAt E p
  set c := φ p with hc
  have hsc : φ.symm c = p := φ.left_inv (mem_chart_source E p)
  -- `ψ` is a smooth embedding near `p`.
  obtain ⟨W, hpW, hWO, hW⟩ := exists_isOpen_isSmoothEmbedding_of_injOn hO hψ isCompact_singleton
    (singleton_subset_iff.2 hpO) (injOn_singleton _ _) (by simpa using hψd)
  have hpW : p ∈ W := hpW rfl
  -- The manifold in which the disc theorem is applied.
  let V : TopologicalSpace.Opens M := ⟨φ.source ∩ U, φ.open_source.inter hU⟩
  have hpV : p ∈ V := ⟨mem_chart_source E p, hp⟩
  have : SecondCountableTopology V :=
    have := φ.secondCountableTopology_source
    (IsEmbedding.inclusion (s := (V : Set M)) inter_subset_left).secondCountableTopology
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  have : SigmaCompactSpace V := inferInstance
  -- A ball about `c` that the chart inverse maps into `W ∩ V ∩ ψ ⁻¹' V`.
  have hS : IsOpen ((W : Set M) ∩ V ∩ ψ ⁻¹' V) :=
    (hψ.continuousOn.mono (inter_subset_left.trans hWO)).isOpen_inter_preimage
      (W.isOpen.inter V.isOpen) V.isOpen
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 (φ.isOpen_inter_preimage_symm hS) c
    ⟨φ.map_source (mem_chart_source E p), by
      rw [mem_preimage, hsc]
      exact ⟨⟨hpW, hpV⟩, by rw [mem_preimage, hψp]; exact hpV⟩⟩
  set e := univBall c r
  have heT (x : E) : e x ∈ φ.target ∩ φ.symm ⁻¹' ((W : Set M) ∩ V ∩ ψ ⁻¹' V) :=
    hrT (range_univBall c hr ▸ mem_range_self x)
  have hball : ball c r ⊆ φ.target := fun x hx ↦ (hrT hx).1
  let f₀ : E → M := φ.symm ∘ e
  have hf₀e : IsOpenEmbedding f₀ := isOpenEmbedding_symm_comp_univBall hr hball
  have hf₀ : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f₀ :=
    isSmoothEmbedding_comp_isLocalDiffeomorph (f := id)
      (isLocalDiffeomorph_symm_comp_univBall le_rfl (IsManifold.chart_mem_maximalAtlas p) hr hball)
      hf₀e.isEmbedding Manifold.IsSmoothEmbedding.id
  have hg₀ : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ψ ∘ f₀) :=
    hW.comp_of_boundaryless (hf₀.codRestrict W fun x ↦ (heT x).2.1.1) (by simp)
  let F := SmoothEmbedding.ofIsSmoothEmbedding _ (hf₀.codRestrict V fun x ↦ (heT x).2.1.2)
  let G := SmoothEmbedding.ofIsSmoothEmbedding _ (hg₀.codRestrict V fun x ↦ (heT x).2.2)
  have hF (x : E) : (F x : M) = φ.symm (e x) := by
    rw [SmoothEmbedding.ofIsSmoothEmbedding_apply]
    rfl
  have hG (x : E) : (G x : M) = ψ (φ.symm (e x)) := by
    rw [SmoothEmbedding.ofIsSmoothEmbedding_apply]
    rfl
  have he0 : e 0 = c := univBall_apply_zero c r
  have hF0 : (F 0 : M) = p := by rw [hF, he0, hc, φ.left_inv (mem_chart_source E p)]
  have hFG : F 0 = G 0 := Subtype.ext (by rw [hF0, hG, ← hF, hF0, hψp])
  -- The two embeddings read in the chart at the centre.
  have hch : (chartAt E (F 0) : V → E) = fun z : V ↦ φ z := by
    rw [TopologicalSpace.Opens.chartAt_eq, subtypeRestr_coe, hF0]
    rfl
  have hFc : chartAt E (F 0) ∘ F = e := by
    funext x
    simp only [comp_apply, hch, hF, φ.right_inv (heT x).1]
  have hGc : chartAt E (F 0) ∘ G = (φ ∘ ψ ∘ φ.symm) ∘ e := by
    funext x
    simp only [comp_apply, hch, hG]
  have hdiff : DifferentiableAt ℝ (φ ∘ ψ ∘ φ.symm) (e 0) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm c :=
      contMDiffOn_chart_symm.contMDiffAt (φ.open_target.mem_nhds (φ.map_source
        (mem_chart_source E p)))
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ (φ.symm c) := by
      rw [hc, φ.left_inv (mem_chart_source E p)]
      exact hψ.contMDiffAt (hO.mem_nhds hpO)
    have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (ψ (φ.symm c)) := by
      rw [hc, φ.left_inv (mem_chart_source E p), hψp]
      exact contMDiffOn_chart.contMDiffAt (φ.open_source.mem_nhds (mem_chart_source E p))
    rw [he0]
    exact (contMDiffAt_iff_contDiffAt.1 (h3.comp c (h2.comp c h1))).differentiableAt (by simp)
  have hde : (fderiv ℝ e 0).det = r ^ Module.finrank ℝ E := by
    rw [(hasFDerivAt_univBall hr c 0).fderiv]
    simp
  have hdet' : 0 < (fderiv ℝ (chartAt E (F 0) ∘ F) 0).det *
      (fderiv ℝ (chartAt E (F 0) ∘ G) 0).det := by
    rw [hFc, hGc, fderiv_comp _ hdiff ((hasFDerivAt_univBall hr c 0).differentiableAt),
      ContinuousLinearMap.det_comp, hde, he0]
    have := pow_pos hr (Module.finrank ℝ E)
    positivity
  -- The disc theorem in `V`, and the extension to `M`.
  obtain ⟨Λ, K', hK', hΛK, hΛc, hΛ⟩ :=
    F.exists_diffeotopy_forall_apply_eq_self_eqOn_of_det_chartAt_mul_pos G hFG hdet'
      (isCompact_closedBall 0 1)
  obtain ⟨Φ, hΦΛ, hΦK⟩ := Diffeotopy.exists_extend_of_isCompact isLocalDiffeomorph_subtype_val
    V.isOpen.isOpenEmbedding_subtypeVal Λ hK' hΛK
  refine ⟨Φ, Subtype.val '' K', hK'.image continuous_subtypeVal,
    (image_subset_range _ _).trans (by simp [V]), hΦK, fun t ↦ ?_, ?_⟩
  · rw [← hF0, hΦΛ, hΛc]
  · have hY : f₀ '' ball 0 1 ∈ 𝓝 p := by
      refine (hf₀e.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self one_pos, ?_⟩
      exact (hF 0).symm.trans hF0
    filter_upwards [hY]
    rintro _ ⟨x, hx, rfl⟩
    have h := hΛ (ball_subset_closedBall hx)
    rw [comp_apply, Diffeotopy.final_apply] at h
    rw [Diffeotopy.final_apply, show f₀ x = (F x : M) from (hF x).symm, hΦΛ, h, hG, hF]

end SymplecticGeometry
