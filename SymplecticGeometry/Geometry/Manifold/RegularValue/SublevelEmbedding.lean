/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ModelWithCorners.ModelHomeomorph

/-!
# The inclusion of a regular sublevel is a smooth embedding

Let `s` be a subset of a boundaryless manifold `M` of dimension `n + 1`, with an atlas of
half-space restrictions of charts of `M`, as in Tau Ceti's
`TauCeti.isManifold_of_forall_mem_atlas_halfSpaceChart`. This file shows that the inclusion
`s → M` is a smooth embedding, also at the boundary points of `s`
(`TauCeti.isSmoothEmbedding_subtypeVal_of_forall_mem_atlas_halfSpaceChart`). Near each point, the
preferred chart of `s` is an ambient chart of `M` read on `s`
(`TauCeti.exists_eventuallyEq_extChartAt_of_forall_mem_atlas_halfSpaceChart`); that ambient chart,
identified with a chart of `M` by a linear isomorphism `ℝⁿ⁺¹ ≃ E`, reads the inclusion as the
identity.

The main case is the sublevel `{f ≤ a}` at a regular value `a` of a `C^m` function, `1 ≤ m`, with
Tau Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace`
(`TauCeti.isSmoothEmbedding_subtypeVal_scalarRegularSublevel`).

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013),
  Proposition 5.47 (regular sublevel sets are regular domains) and Theorem 5.51.
-/

public section

open Module Set Topology OpenPartialHomeomorph
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] {m : ℕ∞ω} [IsManifold I m M] {n : ℕ}

/-- **The inclusion of a regular domain is a smooth embedding.** If every chart of a charted space
on a subset `s` of a manifold `M` of dimension `n + 1` is a half-space restriction of a chart
satisfying `OpenPartialHomeomorph.IsExtendTransChart` for `C^m`, then the inclusion `s → M` is a
`C^m` smooth embedding, also at the boundary points of `s`. -/
theorem isSmoothEmbedding_subtypeVal_of_forall_mem_atlas_halfSpaceChart (hn : finrank ℝ E = n + 1)
    {s : Set M} [ChartedSpace (EuclideanHalfSpace (n + 1)) s]
    (h : ∀ e ∈ atlas (EuclideanHalfSpace (n + 1)) s,
      ∃ (e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
        (he' : ∀ w ∈ e'.source, w ∈ s ↔ 0 ≤ e' w 0) (x : s),
        e'.IsExtendTransChart I m ∧ e = e'.halfSpaceChart he' x) :
    Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) I m (Subtype.val : s → M) := by
  have := isManifold_of_forall_mem_atlas_halfSpaceChart h
  -- A linear isomorphism `ℝⁿ⁺¹ ≃ E`, read as a homeomorphism `ℝⁿ⁺¹ ≃ H` through the model.
  let L : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hn])
  have hL : L '' range 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) = range I := by
    simp [I.range_eq_univ]
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun x ↦ ?_,
    IsEmbedding.subtypeVal⟩
  obtain ⟨e, hc, hcs, hx, heq⟩ :=
    exists_eventuallyEq_extChartAt_of_forall_mem_atlas_halfSpaceChart h x
  -- The target chart: `e` followed by `L`, as a chart of `M`.
  let ψ := e.transHomeomorph (L.modelHomeomorph hL)
  have hψ : ψ ∈ IsManifold.maximalAtlas I m M :=
    ψ.mem_maximalAtlas_of_contMDiffOn
      ((L.contMDiff_modelHomeomorph hL).comp_contMDiffOn hc)
      (hcs.comp (L.contMDiff_modelHomeomorph_symm hL).contMDiffOn fun _ hv ↦ hv)
  -- The source chart: the preferred chart of `s` at `x`, restricted to where it agrees with `e`.
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1 (Filter.inter_mem heq
    ((e.open_source.preimage continuous_subtypeVal).mem_nhds hx))
  let φ := (chartAt (EuclideanHalfSpace (n + 1)) x).restr W
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ (n + 1)) m s :=
    restr_mem_maximalAtlas (contDiffGroupoid m (𝓡∂ (n + 1)))
      (IsManifold.chart_mem_maximalAtlas x) hWo
  have hφs : φ.source = (chartAt (EuclideanHalfSpace (n + 1)) x).source ∩ W :=
    restr_source' _ _ hWo
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts
    ((ContinuousLinearEquiv.prodUnique ℝ _ PUnit.{1}).trans L) φ ψ
    (by rw [hφs]; exact ⟨mem_chart_source _ x, hxW⟩) hx hφ hψ
    (fun y hy ↦ (hWsub (hφs ▸ hy).2).2) fun z hz ↦ ?_
  -- At a point `y` of the source chart, `e y` is the preferred chart's value, so `ψ y = L z`.
  have hψI (p : M) : I (ψ p) = L (e p) := by
    simp only [ψ, transHomeomorph_apply]
    exact L.model_modelHomeomorph hL (e p)
  have hy := (φ.extend (𝓡∂ (n + 1))).map_target hz
  rw [extend_source, hφs] at hy
  have hz' : φ.extend (𝓡∂ (n + 1)) ((φ.extend (𝓡∂ (n + 1))).symm z) = z :=
    (φ.extend (𝓡∂ (n + 1))).right_inv hz
  have hey := (hWsub hy.2).1
  simp only [mem_ofPred_eq, Function.comp_apply] at hey
  simp only [Function.comp_apply, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.prodUnique_apply, extend_coe]
  rw [hψI, hey, extChartAt_coe]
  nth_rw 2 [← hz']
  simp [φ]

/-- **The inclusion of a regular sublevel is a smooth embedding.** For a regular value `a` of a
`C^m` function `f`, `1 ≤ m`, on a boundaryless manifold of dimension `n + 1`, the inclusion of the
sublevel `{f ≤ a}`, with Tau Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace`, into `M` is
a `C^m` smooth embedding. -/
theorem isSmoothEmbedding_subtypeVal_scalarRegularSublevel {f : M → ℝ} {a : ℝ}
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hm : 1 ≤ m)
    (hf : ContMDiff I 𝓘(ℝ) m f) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
    Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) I m (Subtype.val : {x | f x ≤ a} → M) :=
  letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  isSmoothEmbedding_subtypeVal_of_forall_mem_atlas_halfSpaceChart hn
    (forall_mem_atlas_scalarRegularSublevel hreg hn hm hf)

end TauCeti

end
