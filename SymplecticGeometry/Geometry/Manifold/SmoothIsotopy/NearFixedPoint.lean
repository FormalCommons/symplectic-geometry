/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Comp
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Neighborhood
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.UnivBall
import SymplecticGeometry.Geometry.Manifold.SmoothIsotopy.DiscTheorem
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Extend
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# A diffeotopy fixing a point and ending at a given local diffeomorphism near it

Let `M` be a Hausdorff manifold without boundary modelled on a finite-dimensional real normed
space `E`, let `U ⊆ M` be open with `p ∈ U`, and let `ψ` be smooth near `p` with `ψ p = p`, and
with derivative at `p`, read in the chart at `p`, of positive determinant. Then a smooth
diffeotopy of `M`, supported in a compact subset of `U` and fixing `p` at every time, ends at a
diffeomorphism equal to `ψ` near `p`
(`SymplecticGeometry.exists_diffeotopy_forall_apply_eq_self_eventuallyEq`).

The proof works in the open set `V = (chartAt E p).source ∩ U`, which is σ-compact since the
chart embeds it in `E`. A small coordinate ball about `p`, written `F : E → V`, and its image
`G = ψ ∘ F` are smooth embeddings with the same centre and the same orientation at `0`, so the
disc theorem with the centre fixed
(`TauCeti.SmoothEmbedding.exists_diffeotopy_forall_apply_eq_self_eqOn_of_det_chartAt_mul_pos`)
gives a compactly supported diffeotopy of `V` fixing `p` with final map carrying `F` to `G` on the
closed unit ball. Tau Ceti's `TauCeti.Diffeotopy.exists_extend_of_isCompact` extends it by the
identity to `M`.

Here `E` need not be an inner product space: the coordinate ball is the chart inverse after the
local diffeomorphism of `E` given by
`OpenPartialHomeomorph.exists_source_eq_univ_isLocalDiffeomorph_hasFDerivAt_smul`, whose
derivative at `0` is a positive multiple of the identity.

## Main results

* `SymplecticGeometry.exists_diffeotopy_forall_apply_eq_self_eventuallyEq`: a diffeotopy
  supported near a fixed point `p`, fixing `p`, ending at a given orientation-preserving local
  diffeomorphism near `p`.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 8, §1 (isotopy
  extension) and §3 (isotopy of discs).
* [R. Palais, *Extending diffeomorphisms*][Palais1960].
-/

public section

open scoped Manifold ContDiff
open Set Metric Function Filter OpenPartialHomeomorph TauCeti Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The step of `exists_diffeotopy_forall_apply_eq_self_eventuallyEq` before the disc theorem: in
an open set `V` containing `p`, a small coordinate ball `F` about `p` and its image `G` under `ψ`,
as smooth embeddings of `E` into `V` with the same centre `p`, whose derivatives at `0` read in
the chart at `p` have determinants of positive product. -/
private theorem exists_smoothEmbedding_det_chartAt_mul_pos [T2Space M] {p : M}
    {V : TopologicalSpace.Opens M} (hpV : p ∈ V) {O : Set M} (hO : IsOpen O) (hpO : p ∈ O)
    {ψ : M → M} (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ O) (hψp : ψ p = p)
    (hdet : 0 < (fderiv ℝ (chartAt E p ∘ ψ ∘ (chartAt E p).symm) (chartAt E p p)).det) :
    ∃ F G : SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ E V, (F 0 : M) = p ∧ F 0 = G 0 ∧
      0 < (fderiv ℝ (chartAt E (F 0) ∘ F) 0).det * (fderiv ℝ (chartAt E (F 0) ∘ G) 0).det ∧
      IsOpenEmbedding (fun x ↦ (F x : M)) ∧ ∀ x, (G x : M) = ψ (F x) := by
  set φ := chartAt E p
  set c := φ p
  have hsc : φ.symm c = p := φ.left_inv (mem_chart_source E p)
  have hψp' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ p := hψ.contMDiffAt (hO.mem_nhds hpO)
  -- The derivative of `ψ` at `p` is invertible, as its reading in the chart at `p` has nonzero
  -- determinant, so `ψ` is a smooth embedding of a neighbourhood `W` of `p`.
  have hψd : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p) := by
    rw [(hψp'.mdifferentiableAt (by simp)).mfderiv_abuse]
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ, hψp]
    exact ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet.ne'))).1
  obtain ⟨W, hpW, hWO, hW⟩ := exists_isOpen_isSmoothEmbedding_of_injOn hO hψ isCompact_singleton
    (singleton_subset_iff.2 hpO) (injOn_singleton _ _) (by simpa using hψd)
  have hpW : p ∈ W := hpW rfl
  -- A coordinate ball `φ.symm ∘ e` about `p`, inside `W ∩ V ∩ ψ ⁻¹' V`.
  have hS : IsOpen ((W : Set M) ∩ V ∩ ψ ⁻¹' V) :=
    (hψ.continuousOn.mono (inter_subset_left.trans hWO)).isOpen_inter_preimage
      (W.isOpen.inter V.isOpen) V.isOpen
  obtain ⟨e, hes, heT, he0, hel, s, hs, hde⟩ :=
    exists_source_eq_univ_isLocalDiffeomorph_hasFDerivAt_smul
      ((φ.isOpen_inter_preimage_symm hS).mem_nhds ⟨φ.map_source (mem_chart_source E p), by
        rw [mem_preimage, hsc]
        exact ⟨⟨hpW, hpV⟩, by rw [mem_preimage, hψp]; exact hpV⟩⟩)
  let f₀ : E → M := φ.symm ∘ e
  have hf₀e : IsOpenEmbedding f₀ := by
    have h : (e.trans φ.symm).source = univ := by
      rw [trans_source, hes, symm_source, univ_inter]
      exact eq_univ_of_forall fun x ↦ (heT x).1
    have := (e.trans φ.symm).isOpenEmbedding h
    rwa [coe_trans] at this
  have hf₀ : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f₀ :=
    isSmoothEmbedding_comp_isLocalDiffeomorph (f := id)
      (fun x ↦ (hel x).comp (hg := φ.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas p) (heT x).1))
      hf₀e.isEmbedding Manifold.IsSmoothEmbedding.id
  have hg₀ : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ψ ∘ f₀) :=
    hW.comp_of_boundaryless (hf₀.codRestrict W fun x ↦ (heT x).2.1.1) (by simp)
  let F := SmoothEmbedding.ofIsSmoothEmbedding _ (hf₀.codRestrict V fun x ↦ (heT x).2.1.2)
  let G := SmoothEmbedding.ofIsSmoothEmbedding _ (hg₀.codRestrict V fun x ↦ (heT x).2.2)
  have hF (x : E) : (F x : M) = φ.symm (e x) := by
    rw [SmoothEmbedding.ofIsSmoothEmbedding_apply]
    rfl
  have hG (x : E) : (G x : M) = ψ (F x) := by
    rw [SmoothEmbedding.ofIsSmoothEmbedding_apply, hF]
    rfl
  have hF0 : (F 0 : M) = p := by rw [hF, he0, hsc]
  -- The two embeddings read in the chart at the centre are `e` and `(φ ∘ ψ ∘ φ.symm) ∘ e`.
  have hch : (chartAt E (F 0) : V → E) = fun z : V ↦ φ z := by
    rw [TopologicalSpace.Opens.chartAt_eq, subtypeRestr_coe, hF0]
    -- `Set.restrict` unfolds to the composite with the inclusion of `V`
    rfl
  have hFc : chartAt E (F 0) ∘ F = e := by
    funext x
    simp only [comp_apply, hch, hF, φ.right_inv (heT x).1]
  have hGc : chartAt E (F 0) ∘ G = (φ ∘ ψ ∘ φ.symm) ∘ e := by
    funext x
    simp only [comp_apply, hch, hG, hF]
  have hdiff : DifferentiableAt ℝ (φ ∘ ψ ∘ φ.symm) (e 0) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm c :=
      contMDiffOn_chart_symm.contMDiffAt (φ.open_target.mem_nhds (φ.map_source
        (mem_chart_source E p)))
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ (φ.symm c) := hsc ▸ hψp'
    have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (ψ (φ.symm c)) := by
      rw [hsc, hψp]
      exact contMDiffOn_chart.contMDiffAt (φ.open_source.mem_nhds (mem_chart_source E p))
    rw [he0]
    exact (contMDiffAt_iff_contDiffAt.1 (h3.comp c (h2.comp c h1))).differentiableAt (by simp)
  have hde' : (fderiv ℝ e 0).det = s ^ Module.finrank ℝ E := by
    rw [hde.fderiv]
    simp
  refine ⟨F, G, hF0, Subtype.ext (by rw [hF0, hG, hF0, hψp]), ?_, ?_, hG⟩
  · rw [hFc, hGc, fderiv_comp _ hdiff hde.differentiableAt, ContinuousLinearMap.det_comp, hde',
      he0]
    have := pow_pos hs (Module.finrank ℝ E)
    positivity
  · convert hf₀e using 1
    funext x
    exact hF x

/-- **A diffeotopy fixing a point and ending at a given local diffeomorphism near it.** Let `M` be
a Hausdorff manifold without boundary modelled on a finite-dimensional real normed space `E`, let
`U ⊆ M` be open and `p ∈ U`, and let `ψ : M → M` be smooth on an open neighbourhood `O` of `p`,
with `ψ p = p` and with derivative at `p`, read in the chart at `p`, of positive determinant. Then
there are a smooth diffeotopy `Φ` of `M` and a compact set `K ⊆ U` such that every `Φ t` is the
identity outside `K` and fixes `p`, and the final map of `Φ` agrees with `ψ` near `p`. -/
theorem exists_diffeotopy_forall_apply_eq_self_eventuallyEq [T2Space M] {U : Set M}
    (hU : IsOpen U) {p : M} (hp : p ∈ U) {O : Set M} (hO : IsOpen O) (hpO : p ∈ O)
    {ψ : M → M} (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ O) (hψp : ψ p = p)
    (hdet : 0 < (fderiv ℝ (chartAt E p ∘ ψ ∘ (chartAt E p).symm) (chartAt E p p)).det) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, E) ∞ M, ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧ (∀ t, Φ (t, p) = p) ∧ Φ.final =ᶠ[𝓝 p] ψ := by
  -- The σ-compact manifold `V` in which the disc theorem is applied.
  let V : TopologicalSpace.Opens M := ⟨(chartAt E p).source ∩ U, (chartAt E p).open_source.inter hU⟩
  have : SecondCountableTopology V :=
    have := (chartAt E p).secondCountableTopology_source
    (IsEmbedding.inclusion (s := (V : Set M)) inter_subset_left).secondCountableTopology
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  obtain ⟨F, G, hF0, hFG, hdet', hFe, hG⟩ := exists_smoothEmbedding_det_chartAt_mul_pos
    (V := V) ⟨mem_chart_source E p, hp⟩ hO hpO hψ hψp hdet
  -- The disc theorem in `V`, and the extension of its diffeotopy to `M`.
  obtain ⟨Λ, K', hK', hΛK, hΛc, hΛ⟩ :=
    F.exists_diffeotopy_forall_apply_eq_self_eqOn_of_det_chartAt_mul_pos G hFG hdet'
      (isCompact_closedBall 0 1)
  obtain ⟨Φ, hΦΛ, hΦK⟩ := Diffeotopy.exists_extend_of_isCompact isLocalDiffeomorph_subtype_val
    V.isOpen.isOpenEmbedding_subtypeVal Λ hK' hΛK
  refine ⟨Φ, Subtype.val '' K', hK'.image continuous_subtypeVal,
    (image_subset_range _ _).trans (by simp [V]), hΦK, fun t ↦ ?_, ?_⟩
  · rw [← hF0, hΦΛ, hΛc]
  · have hY : (fun x ↦ (F x : M)) '' ball 0 1 ∈ 𝓝 p :=
      (hFe.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self one_pos, hF0⟩
    filter_upwards [hY]
    rintro _ ⟨x, hx, rfl⟩
    have h := hΛ (ball_subset_closedBall hx)
    rw [comp_apply, Diffeotopy.final_apply] at h
    rw [Diffeotopy.final_apply, hΦΛ, h, hG]

end SymplecticGeometry
