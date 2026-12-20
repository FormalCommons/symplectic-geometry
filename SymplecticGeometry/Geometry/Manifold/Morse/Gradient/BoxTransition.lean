/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.ImageSlice
import SymplecticGeometry.Geometry.Manifold.Flow.TangentCone
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Tangent
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import SymplecticGeometry.LinearAlgebra.Projection
import TauCeti.Dynamics.Flow.Stable
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The transition between two box charts along the negative gradient flow

Let `f` be a `C²` function on a compact boundaryless manifold `M` with a Riemannian metric `g`,
and `φ` the flow of `-∇f`. Take two charts `q`, `q'` of the maximal `C¹` atlas, of the kind that
`SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`
(`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic`) builds at critical points `c`
and `c'`: with projections `P`, `P'` and radii `ρ`, `ρ'`, the chart `q` sends the unstable set of
`c` near `c` onto `ker P`, and `q'` sends the stable set of `c'` near `c'` onto `range P'`. Let
`z` be a point of `ker P` in the ball of radius `ρ`, and `z'` a point of `range P'` in the ball
of radius `ρ'`, with `φ T (q.symm z) = q'.symm z'`. Then `q.symm z` lies in
`W^u(c) ∩ W^s(c')`, and the transition `Ψ = q' ∘ φ T ∘ q.symm` is strictly differentiable at
`z` with invertible derivative `D`
(`SymplecticGeometry.exists_hasStrictFDerivAt_comp_negGradientFlow_comp_symm`). This file
proves:

* `D` carries `ker P`, the tangent space of `W^u(c)` read in `q`, onto the tangent space of
  `W^u(c)` at `q'.symm z'` read in `q'`, since the flow preserves `W^u(c)`;
* if the negative gradient is Morse–Smale, the image of `ker P` under `D` and `range P'` span `E`;
* if moreover `c` and `c'` are nondegenerate, their intersection is the tangent space of
  `W^u(c) ∩ W^s(c')` at `q'.symm z'`, read in `q'`;
* read in the product `range P' × ker P'` through the splitting of `E` that `P'` gives, the image
  of `ker P` and the first factor span the product. This is the hypothesis of
  `SymplecticGeometry.exists_lipschitzOnWith_slice`
  (`SymplecticGeometry.Analysis.Calculus.Morse.Gluing.TransverseSlice`);
* for a family of graphs over `ker P` near `z` that tend to `ker P` in the Lipschitz sense, the
  images under the transition, read in the two products, are cut into Lipschitz graphs over
  balls of `ker P'`, the entrance discs at `c'`, by
  `SymplecticGeometry.exists_lipschitzOnWith_slice_image_graph`
  (`SymplecticGeometry.Analysis.Calculus.Morse.Gluing.ImageSlice`). At the limit parameter the
  discs lie in `W^u(c)`, and their points on `range P'` lie in `W^s(c')` and are indexed
  homeomorphically by a ball of the subspace `W` of `range P'` where the image of `ker P` meets
  it.

The charts' properties are taken as hypotheses, as in
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Tangent`, so that any charts with them
can be used. In Tau Ceti's model of the gluing through two boxes,
`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`
(`TauCeti.Analysis.Calculus.Morse.Gluing.Corner`), the transition between the boxes is a map
`Ψ` that is assumed to be strictly differentiable at the broken exit point, with the expanding
component of its derivative invertible on a space of unstable directions. The results here give
the corresponding facts for the transition along the negative gradient flow: it is strictly
differentiable, and its derivative carries the unstable factor to a subspace transverse to the
stable factor.

The proof of `SymplecticGeometry.map_ker_fderiv_comp_negGradientFlow_comp_symm` carries the
tangent space of `W^u(c)` along the time-`T` map with `Flow.span_mtangentConeAt_apply`
(`SymplecticGeometry.Geometry.Manifold.Flow.TangentCone`). It passes from `ker P` to that tangent
space through the differential of `q.symm`, using
`OpenPartialHomeomorph.MDifferentiable.map_mfderiv_symm_eq_comap_mfderiv`
(`SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas`).

## Main results

* `SymplecticGeometry.map_ker_fderiv_comp_negGradientFlow_comp_symm`: `D` carries `ker P` onto the
  tangent space of `W^u(c)` at the end point, read in `q'`.
* `SymplecticGeometry.map_ker_fderiv_comp_negGradientFlow_comp_symm_sup_range_eq_top`: the image
  of `ker P` and `range P'` span `E`.
* `SymplecticGeometry.map_ker_fderiv_comp_negGradientFlow_comp_symm_inf_range`: their intersection
  is the tangent space of `W^u(c) ∩ W^s(c')` at the end point, read in `q'`.
* `SymplecticGeometry.map_ker_fderiv_comp_negGradientFlow_comp_symm_sup_range_inl_eq_top`:
  the same transversality, read in `range P' × ker P'`.
* `SymplecticGeometry.exists_lipschitzOnWith_slice_image_graph_comp_negGradientFlow_comp_symm`:
  the images of graphs near `ker P` under the transition, cut into entrance discs at `c'`.

## References

* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004], Chapter 4
  (the stable manifold theorem for the gradient flow of a Morse function).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (charts near the critical points).
-/

public section

open Bundle Function Metric Set Filter Topology TauCeti
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The transition carries the unstable factor onto the tangent space of the unstable set.** Let
`q`, `q'` be charts of the maximal `C¹` atlas, `P` a linear map of `E` and `ρ` a radius such that
the closed ball of radius `ρ` lies in the target of `q` and, for `w` in that ball, `q.symm w` lies
in the unstable set of `c` if and only if `P w = 0`. Let `‖z‖ < ρ` with `P z = 0`, and `T` a time
such that `φ T (q.symm z)` lies in the source of `q'`, `φ` being the negative gradient flow. Then
the derivative at `z` of the transition `q' ∘ φ T ∘ q.symm` carries `ker P` onto the image under
the differential of `q'` of the tangent space of the unstable set of `c` at `φ T (q.symm z)`. -/
theorem map_ker_fderiv_comp_negGradientFlow_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {c : M} {P : E →L[ℝ] E} {q q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {ρ : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c ↔ P w = 0))
    {z : E} (hz : ‖z‖ < ρ) (hPz : P z = 0) {T : ℝ}
    (hTz : negGradientFlow g hf T (q.symm z) ∈ q'.source) :
    (LinearMap.ker (P : E →ₗ[ℝ] E)).map
        (fderiv ℝ (q' ∘ negGradientFlow g hf T ∘ q.symm) z : E →ₗ[ℝ] E) =
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Flow.unstableSet (negGradientFlow g hf) c)
          (negGradientFlow g hf T (q.symm z)))).map
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q' (negGradientFlow g hf T (q.symm z))).toLinearMap :
          E →ₗ[ℝ] E) := by
  have hzt : z ∈ q.target := hρq (mem_closedBall_zero_iff.2 hz.le)
  have ha : q.symm z ∈ q.source := q.map_target hzt
  have hqa : q (q.symm z) = z := q.right_inv hzt
  have hD := fderiv_comp_negGradientFlow_comp_symm g hf hq hq' T ha hTz
  rw [hqa] at hD
  have hTu := span_mtangentConeAt_unstableSet_negGradientFlow_eq_comap_ker g hf le_rfl hq hρq hU
    hz hPz
  have hφ := Flow.span_mtangentConeAt_apply (I := 𝓘(ℝ, E))
    (contMDiff_negGradientFlow_apply g hf (n := 1) le_rfl hf) (by simp)
    (Flow.isInvariant_unstableSet (negGradientFlow g hf) c) T (q.symm z)
  rw [hD, hφ, hTu,
    ← (TauCeti.mdifferentiable_of_mem_maximalAtlas hq).map_mfderiv_symm_eq_comap_mfderiv hzt]
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp]
  exact (Submodule.map_comp _ _ _).trans (congrArg _ (Submodule.map_comp _ _ _))

/-- **Both factors at the end point of the transition.** Let `q`, `ρ`, `P` be as in
`map_ker_fderiv_comp_negGradientFlow_comp_symm` for the unstable set of `c`, and `q'` a chart of
the maximal `C¹` atlas with a linear map `P'` and a radius `ρ'` such that the closed ball of
radius `ρ'` lies in the target of `q'` and, for `w` in that ball, `q'.symm w` lies in the stable
set of `c'` if and only if `w` lies in the range of `P'`. Let `‖z‖ < ρ` with `P z = 0`,
`‖z'‖ < ρ'` in the range of `P'`, and `T` a time with `φ T (q.symm z) = q'.symm z'`. Then
`q'.symm z'` lies in `W^u(c) ∩ W^s(c')`, the derivative at `z` of the transition
`q' ∘ φ T ∘ q.symm` carries `ker P` onto the image under the differential of `q'` at `q'.symm z'`
of the tangent space of `W^u(c)` there, and the range of `P'` is the image of the tangent space of
`W^s(c')` there. -/
theorem mem_inter_and_map_ker_fderiv_comp_negGradientFlow_comp_symm_and_range_eq
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c c' : M}
    {P P' : E →L[ℝ] E} {q q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {ρ ρ' : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c ↔ P w = 0))
    (hρq' : closedBall (0 : E) ρ' ⊆ q'.target)
    (hS' : ∀ w ∈ closedBall (0 : E) ρ',
      (q'.symm w ∈ Flow.stableSet (negGradientFlow g hf) c' ↔ w ∈ range P'))
    {z z' : E} (hz : ‖z‖ < ρ) (hPz : P z = 0) (hz' : ‖z'‖ < ρ') (hPz' : z' ∈ range P') {T : ℝ}
    (hT : negGradientFlow g hf T (q.symm z) = q'.symm z') :
    q'.symm z' ∈ Flow.unstableSet (negGradientFlow g hf) c ∩
        Flow.stableSet (negGradientFlow g hf) c' ∧
      (LinearMap.ker (P : E →ₗ[ℝ] E)).map
          (fderiv ℝ (q' ∘ negGradientFlow g hf T ∘ q.symm) z : E →ₗ[ℝ] E) =
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Flow.unstableSet (negGradientFlow g hf) c)
            (q'.symm z'))).map
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q' (q'.symm z')).toLinearMap : E →ₗ[ℝ] E) ∧
      LinearMap.range (P' : E →ₗ[ℝ] E) =
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) c')
            (q'.symm z'))).map
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q' (q'.symm z')).toLinearMap : E →ₗ[ℝ] E) := by
  have ha' : q'.symm z' ∈ q'.source := q'.map_target (hρq' (mem_closedBall_zero_iff.2 hz'.le))
  have hK := map_ker_fderiv_comp_negGradientFlow_comp_symm g hf hq hq' hρq hU hz hPz
    (hT ▸ ha')
  rw [hT] at hK
  exact ⟨⟨hT ▸ Flow.isInvariant_unstableSet _ c T ((hU z (mem_closedBall_zero_iff.2 hz.le)).2 hPz),
    (hS' z' (mem_closedBall_zero_iff.2 hz'.le)).2 hPz'⟩, hK,
    (map_span_mtangentConeAt_stableSet_negGradientFlow_eq_range g hf le_rfl hq' hρq' hS' hz'
      hPz').symm⟩

/-- **The transition is transverse to the stable factor.** Let the negative gradient of `f` be
Morse–Smale, and `c`, `c'` critical points of `f`. Let `q`, `ρ`, `P` be as in
`map_ker_fderiv_comp_negGradientFlow_comp_symm` for the unstable set of `c`, and `q'` a chart of
the maximal `C¹` atlas with a linear map `P'` and a radius `ρ'` such that the closed ball of
radius `ρ'` lies in the target of `q'` and, for `w` in that ball, `q'.symm w` lies in the stable
set of `c'` if and only if `w` lies in the range of `P'`. Let `‖z‖ < ρ` with `P z = 0`,
`‖z'‖ < ρ'` in the range of `P'`, and `T` a time with `φ T (q.symm z) = q'.symm z'`. Then the
image of `ker P` under the derivative at `z` of the transition `q' ∘ φ T ∘ q.symm` and the range
of `P'` span `E`. -/
theorem map_ker_fderiv_comp_negGradientFlow_comp_symm_sup_range_eq_top
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c c' : M}
    (hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c = 0) (hc' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c' = 0)
    {P P' : E →L[ℝ] E} {q q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {ρ ρ' : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c ↔ P w = 0))
    (hρq' : closedBall (0 : E) ρ' ⊆ q'.target)
    (hS' : ∀ w ∈ closedBall (0 : E) ρ',
      (q'.symm w ∈ Flow.stableSet (negGradientFlow g hf) c' ↔ w ∈ range P'))
    {z z' : E} (hz : ‖z‖ < ρ) (hPz : P z = 0) (hz' : ‖z'‖ < ρ') (hPz' : z' ∈ range P') {T : ℝ}
    (hT : negGradientFlow g hf T (q.symm z) = q'.symm z') :
    (LinearMap.ker (P : E →ₗ[ℝ] E)).map
        (fderiv ℝ (q' ∘ negGradientFlow g hf T ∘ q.symm) z : E →ₗ[ℝ] E) ⊔
      LinearMap.range (P' : E →ₗ[ℝ] E) = ⊤ := by
  have ha' : q'.symm z' ∈ q'.source := q'.map_target (hρq' (mem_closedBall_zero_iff.2 hz'.le))
  obtain ⟨hus, hK, hR⟩ := mem_inter_and_map_ker_fderiv_comp_negGradientFlow_comp_symm_and_range_eq
    g hf hq hq' hρq hU hρq' hS' hz hPz hz' hPz' hT
  rw [hK, hR]
  exact (Submodule.map_sup _ _ _).symm.trans <|
    (congrArg (Submodule.map _) (h.span_mtangentConeAt_sup_eq_top hf hc hc' hus)).trans <|
      (Submodule.map_top _).trans
        (LinearMap.range_eq_top.2 (isInvertible_mfderiv_chart hq' ha').surjective)

/-- **The transition cuts the stable factor in the tangent space of the connecting set.** Let the
negative gradient of `f` be Morse–Smale, and `c`, `c'` nondegenerate critical points of `f`, with
`q`, `q'`, `P`, `P'`, `ρ`, `ρ'`, `z`, `z'` and `T` as in
`map_ker_fderiv_comp_negGradientFlow_comp_symm_sup_range_eq_top`. Then the intersection of the
image of `ker P` under the derivative at `z` of the transition `q' ∘ φ T ∘ q.symm` with the range
of `P'` is the image under the differential of `q'` of the tangent space of `W^u(c) ∩ W^s(c')` at
`q'.symm z'`. -/
theorem map_ker_fderiv_comp_negGradientFlow_comp_symm_inf_range
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c c' : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hc' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c')
    {P P' : E →L[ℝ] E} {q q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {ρ ρ' : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c ↔ P w = 0))
    (hρq' : closedBall (0 : E) ρ' ⊆ q'.target)
    (hS' : ∀ w ∈ closedBall (0 : E) ρ',
      (q'.symm w ∈ Flow.stableSet (negGradientFlow g hf) c' ↔ w ∈ range P'))
    {z z' : E} (hz : ‖z‖ < ρ) (hPz : P z = 0) (hz' : ‖z'‖ < ρ') (hPz' : z' ∈ range P') {T : ℝ}
    (hT : negGradientFlow g hf T (q.symm z) = q'.symm z') :
    (LinearMap.ker (P : E →ₗ[ℝ] E)).map
        (fderiv ℝ (q' ∘ negGradientFlow g hf T ∘ q.symm) z : E →ₗ[ℝ] E) ⊓
      LinearMap.range (P' : E →ₗ[ℝ] E) =
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          (Flow.unstableSet (negGradientFlow g hf) c ∩ Flow.stableSet (negGradientFlow g hf) c')
          (q'.symm z'))).map
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q' (q'.symm z')).toLinearMap : E →ₗ[ℝ] E) := by
  have ha' : q'.symm z' ∈ q'.source := q'.map_target (hρq' (mem_closedBall_zero_iff.2 hz'.le))
  obtain ⟨hus, hK, hR⟩ := mem_inter_and_map_ker_fderiv_comp_negGradientFlow_comp_symm_and_range_eq
    g hf hq hq' hρq hU hρq' hS' hz hPz hz' hPz' hT
  rw [hK, hR]
  exact (Submodule.map_inf _ (isInvertible_mfderiv_chart hq' ha').injective).symm.trans <|
    congrArg (Submodule.map _)
      (h.span_mtangentConeAt_unstableSet_inter_stableSet hf hc hc' hus).symm

/-- **The transition is transverse to the stable factor, in the product form.** Under the
hypotheses of `map_ker_fderiv_comp_negGradientFlow_comp_symm_sup_range_eq_top`, with `P'`
idempotent, read `E` as the product `range P' × ker P'` through the splitting that `P'` gives
(`Submodule.prodEquivOfIsCompl`). Then the image there of `ker P` under the derivative at `z` of
the transition `q' ∘ φ T ∘ q.symm` and the first factor `range P' × {0}` span the product. -/
theorem map_ker_fderiv_comp_negGradientFlow_comp_symm_sup_range_inl_eq_top
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c c' : M}
    (hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c = 0) (hc' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c' = 0)
    {P P' : E →L[ℝ] E} (hP' : IsIdempotentElem P') {q q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {ρ ρ' : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c ↔ P w = 0))
    (hρq' : closedBall (0 : E) ρ' ⊆ q'.target)
    (hS' : ∀ w ∈ closedBall (0 : E) ρ',
      (q'.symm w ∈ Flow.stableSet (negGradientFlow g hf) c' ↔ w ∈ range P'))
    {z z' : E} (hz : ‖z‖ < ρ) (hPz : P z = 0) (hz' : ‖z'‖ < ρ') (hPz' : z' ∈ range P') {T : ℝ}
    (hT : negGradientFlow g hf T (q.symm z) = q'.symm z') :
    ((LinearMap.ker (P : E →ₗ[ℝ] E)).map
        (fderiv ℝ (q' ∘ negGradientFlow g hf T ∘ q.symm) z : E →ₗ[ℝ] E)).map
        ((Submodule.prodEquivOfIsCompl _ _
          (ContinuousLinearMap.IsIdempotentElem.isCompl hP')).symm :
          E →ₗ[ℝ] LinearMap.range (P' : E →ₗ[ℝ] E) × LinearMap.ker (P' : E →ₗ[ℝ] E)) ⊔
      LinearMap.range (LinearMap.inl ℝ (LinearMap.range (P' : E →ₗ[ℝ] E))
        (LinearMap.ker (P' : E →ₗ[ℝ] E))) = ⊤ :=
  (Submodule.map_prodEquivOfIsCompl_symm_sup_range_inl_eq_top_iff _ _).2 <|
    map_ker_fderiv_comp_negGradientFlow_comp_symm_sup_range_eq_top g h hf hc hc' hq hq' hρq hU
      hρq' hS' hz hPz hz' hPz' hT

/-- The transition `q' ∘ φ T ∘ q.symm`, read in `range P × ker P` and `range P' × ker P'`, is
strictly differentiable at `(0, z)` and sends it to `(z', 0)`; its derivative is injective on
the second factor, and sends that factor onto the image of `ker P` under the derivative of the
transition, read in `range P' × ker P'`. The transition itself is continuous at `z`. -/
private theorem exists_hasStrictFDerivAt_prodEquivOfIsCompl_comp_negGradientFlow_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {P P' : E →L[ℝ] E} (hP : IsIdempotentElem P)
    (hP' : IsIdempotentElem P') {q q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {z z' : E} (hzt : z ∈ q.target)
    (hz't : z' ∈ q'.target) (hPz : P z = 0) (hPz' : z' ∈ range P') {T : ℝ}
    (hT : negGradientFlow g hf T (q.symm z) = q'.symm z')
    {Ψ : LinearMap.range (P : E →ₗ[ℝ] E) × LinearMap.ker (P : E →ₗ[ℝ] E) →
      LinearMap.range (P' : E →ₗ[ℝ] E) × LinearMap.ker (P' : E →ₗ[ℝ] E)}
    (hΨ : ∀ x, Ψ x = (Submodule.prodEquivOfIsCompl _ _
      (ContinuousLinearMap.IsIdempotentElem.isCompl hP')).symm
        ((q' ∘ negGradientFlow g hf T ∘ q.symm)
          (Submodule.prodEquivOfIsCompl _ _ (ContinuousLinearMap.IsIdempotentElem.isCompl hP) x)))
    {V : Submodule ℝ (LinearMap.range (P' : E →ₗ[ℝ] E) × LinearMap.ker (P' : E →ₗ[ℝ] E))}
    (hV : V = ((LinearMap.ker (P : E →ₗ[ℝ] E)).map
        (fderiv ℝ (q' ∘ negGradientFlow g hf T ∘ q.symm) z : E →ₗ[ℝ] E)).map
        ((Submodule.prodEquivOfIsCompl _ _
          (ContinuousLinearMap.IsIdempotentElem.isCompl hP')).symm :
          E →ₗ[ℝ] LinearMap.range (P' : E →ₗ[ℝ] E) × LinearMap.ker (P' : E →ₗ[ℝ] E))) :
    ∃ Dt : LinearMap.range (P : E →ₗ[ℝ] E) × LinearMap.ker (P : E →ₗ[ℝ] E) →L[ℝ]
        LinearMap.range (P' : E →ₗ[ℝ] E) × LinearMap.ker (P' : E →ₗ[ℝ] E),
      HasStrictFDerivAt Ψ Dt (0, ⟨z, hPz⟩) ∧ Ψ (0, ⟨z, hPz⟩) = (⟨z', hPz'⟩, 0) ∧
      Injective (Dt ∘L ContinuousLinearMap.inr ℝ _ _) ∧
      (LinearMap.range (LinearMap.inr ℝ _ _)).map
        (Dt : LinearMap.range (P : E →ₗ[ℝ] E) × LinearMap.ker (P : E →ₗ[ℝ] E) →ₗ[ℝ] _) = V ∧
      ContinuousAt (q' ∘ negGradientFlow g hf T ∘ q.symm) z := by
  set F := q' ∘ negGradientFlow g hf T ∘ q.symm
  set e := (Submodule.prodEquivOfIsCompl _ _
    (ContinuousLinearMap.IsIdempotentElem.isCompl hP)).toContinuousLinearEquiv
  set e' := (Submodule.prodEquivOfIsCompl _ _
    (ContinuousLinearMap.IsIdempotentElem.isCompl hP')).toContinuousLinearEquiv
  have he : ∀ x, (e x : E) = x.1 + x.2 := fun x ↦ by
    rw [LinearEquiv.coe_toContinuousLinearEquiv', Submodule.coe_prodEquivOfIsCompl']
  have hΨe : ∀ x, Ψ x = e'.symm (F (e x)) := fun x ↦ by
    rw [hΨ, LinearEquiv.coe_toContinuousLinearEquiv_symm', LinearEquiv.coe_toContinuousLinearEquiv']
  have ha : q.symm z ∈ q.source := q.map_target hzt
  have hTa : negGradientFlow g hf T (q.symm z) ∈ q'.source := hT ▸ q'.map_target hz't
  have he₀ : e (0, ⟨z, hPz⟩) = z := by simp [he]
  have hFz : F z = z' := by simp [F, hT, q'.right_inv hz't]
  obtain ⟨D, hD, -⟩ := exists_hasStrictFDerivAt_comp_negGradientFlow_comp_symm g hf hq hq' T ha
    hTa
  rw [q.right_inv hzt] at hD
  have hDf : fderiv ℝ F z = D := hD.hasFDerivAt.fderiv
  have hrange : (LinearMap.range (LinearMap.inr ℝ (LinearMap.range (P : E →ₗ[ℝ] E))
      (LinearMap.ker (P : E →ₗ[ℝ] E)))).map e.toContinuousLinearMap.toLinearMap =
        LinearMap.ker (P : E →ₗ[ℝ] E) := by
    rw [← LinearMap.range_comp]
    convert Submodule.range_subtype (LinearMap.ker (P : E →ₗ[ℝ] E))
    ext x
    simp [he]
  refine ⟨e'.symm.toContinuousLinearMap ∘L D.toContinuousLinearMap ∘L e.toContinuousLinearMap,
    ?_, ?_, fun a b hab ↦ ?_, ?_, hD.continuousAt⟩
  · rw [← he₀] at hD
    exact (funext hΨe) ▸ e'.symm.hasStrictFDerivAt.comp _ (hD.comp _ e.hasStrictFDerivAt)
  · rw [hΨe, he₀, hFz]
    exact Submodule.prodEquivOfIsCompl_symm_apply_left _ _
      (ContinuousLinearMap.IsIdempotentElem.isCompl hP') ⟨z', hPz'⟩
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hab
    exact (Prod.mk.inj (e.injective (D.injective (e'.symm.injective hab)))).2
  · rw [hV, hDf]
    refine Eq.trans ?_ (congrArg (fun S : Submodule ℝ E ↦ (S.map ((D : E →L[ℝ] E) : E →ₗ[ℝ] E)).map
      ((Submodule.prodEquivOfIsCompl _ _ (ContinuousLinearMap.IsIdempotentElem.isCompl hP')).symm :
        E →ₗ[ℝ] LinearMap.range (P' : E →ₗ[ℝ] E) × LinearMap.ker (P' : E →ₗ[ℝ] E))) hrange)
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    -- Both sides are the same composite of linear maps: on the left it is the coercion of a
    -- composite of continuous linear maps, which unfolds to the composite of their coercions.
    rfl

/-- **Carrying graphs near the unstable factor through the box transition.** Let the negative
gradient of `f` be Morse–Smale, `c`, `c'` critical points of `f`, and `q`, `q'`, `P`, `P'`, `ρ`,
`ρ'`, `z`, `z'`, `T` as in `map_ker_fderiv_comp_negGradientFlow_comp_symm_sup_range_eq_top`, with
`P` and `P'` idempotent. Read the source of the transition `q' ∘ φ T ∘ q.symm` as
`range P × ker P` and its target as `range P' × ker P'` (`Submodule.prodEquivOfIsCompl`), and let
`Ψ` be the transition in these readings, so that `Ψ (0, z) = (z', 0)`. Let `V` be the image of
`ker P` under the derivative of the transition at `z`, read in `range P' × ker P'`, let
`W = {x | (x, 0) ∈ V}`, and `C` a complement of `W` in `range P'`. Let `k p : ker P → range P`,
for `p ∈ A`, be continuous in `p` at each point of the closed ball of radius `R` around `z`, and,
for every `δ > 0`, `δ`-Lipschitz with sup norm at most `δ` on that ball for all `p ∈ A` near
`p₀`.

Then the images under `Ψ` of the graphs of the `k p` split into entrance discs at `c'`: there are
a constant `L`, radii `ρ₀ ≤ R` and `δ`, a neighbourhood `U` of `p₀` and maps
`γ p s : ker P' → range P'`, for `s ∈ W`, with the properties of
`exists_lipschitzOnWith_slice_image_graph` for `Ψ`: each `γ p s` is `L`-Lipschitz on the ball of
radius `δ`, its graph lies in the image under `Ψ` of the graph of `k p` over the ball of radius
`ρ₀` around `z`, and in `z' + s + C × ker P'`; every point of that image in
`z' + s + C × ker P'` with second component in the ball of radius `δ` is on it; and `γ` is
continuous in `(p, s, w)`. Moreover, if `p₀ ∈ A`, the discs `γ p₀ s` lie in the unstable set of
`c`, read in `q'`, and their points on the stable factor, `w = 0`, lie in the stable set of `c'`,
read in `q'`; and `s ↦ γ p₀ s 0` is a homeomorphism from the ball of radius `δ` of `W` onto the
set of `x ∈ range P'` such that `(x, 0)` lies in the image under `Ψ` of `{0} × ker P` over the
ball of radius `ρ₀` around `z` and the component of `x - z'` in `W` along `C` has norm at most
`δ`. -/
theorem exists_lipschitzOnWith_slice_image_graph_comp_negGradientFlow_comp_symm
    (h : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c c' : M}
    (hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c = 0) (hc' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c' = 0)
    {P P' : E →L[ℝ] E} (hP : IsIdempotentElem P) (hP' : IsIdempotentElem P')
    {q q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {ρ ρ' : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c ↔ P w = 0))
    (hρq' : closedBall (0 : E) ρ' ⊆ q'.target)
    (hS' : ∀ w ∈ closedBall (0 : E) ρ',
      (q'.symm w ∈ Flow.stableSet (negGradientFlow g hf) c' ↔ w ∈ range P'))
    {z z' : E} (hz : ‖z‖ < ρ) (hPz : P z = 0) (hz' : ‖z'‖ < ρ') (hPz' : z' ∈ range P') {T : ℝ}
    (hT : negGradientFlow g hf T (q.symm z) = q'.symm z')
    {Ψ : LinearMap.range (P : E →ₗ[ℝ] E) × LinearMap.ker (P : E →ₗ[ℝ] E) →
      LinearMap.range (P' : E →ₗ[ℝ] E) × LinearMap.ker (P' : E →ₗ[ℝ] E)}
    (hΨ : ∀ x, Ψ x = (Submodule.prodEquivOfIsCompl _ _
      (ContinuousLinearMap.IsIdempotentElem.isCompl hP')).symm
        ((q' ∘ negGradientFlow g hf T ∘ q.symm)
          (Submodule.prodEquivOfIsCompl _ _ (ContinuousLinearMap.IsIdempotentElem.isCompl hP) x)))
    {V : Submodule ℝ (LinearMap.range (P' : E →ₗ[ℝ] E) × LinearMap.ker (P' : E →ₗ[ℝ] E))}
    (hV : V = ((LinearMap.ker (P : E →ₗ[ℝ] E)).map
        (fderiv ℝ (q' ∘ negGradientFlow g hf T ∘ q.symm) z : E →ₗ[ℝ] E)).map
        ((Submodule.prodEquivOfIsCompl _ _
          (ContinuousLinearMap.IsIdempotentElem.isCompl hP')).symm :
          E →ₗ[ℝ] LinearMap.range (P' : E →ₗ[ℝ] E) × LinearMap.ker (P' : E →ₗ[ℝ] E)))
    {C : Submodule ℝ (LinearMap.range (P' : E →ₗ[ℝ] E))}
    (hC : IsCompl (V.comap (LinearMap.inl ℝ _ _)) C)
    {R : ℝ} (hR : 0 < R) {X : Type*} [TopologicalSpace X] {A : Set X} {p₀ : X}
    {k : X → LinearMap.ker (P : E →ₗ[ℝ] E) → LinearMap.range (P : E →ₗ[ℝ] E)}
    (hkc : ∀ u ∈ closedBall (⟨z, hPz⟩ : LinearMap.ker (P : E →ₗ[ℝ] E)) R,
      ContinuousOn (fun p ↦ k p u) A)
    (hk : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ p in 𝓝[A] p₀,
      LipschitzOnWith δ (k p) (closedBall ⟨z, hPz⟩ R) ∧
        ∀ u ∈ closedBall (⟨z, hPz⟩ : LinearMap.ker (P : E →ₗ[ℝ] E)) R, ‖k p u‖ ≤ δ) :
    ∃ L : ℝ≥0, ∃ ρ₀ > (0 : ℝ), ρ₀ ≤ R ∧ ∃ δ > (0 : ℝ), ∃ U ∈ 𝓝 p₀,
      ∃ γ : X → V.comap (LinearMap.inl ℝ _ _) → LinearMap.ker (P' : E →ₗ[ℝ] E) →
        LinearMap.range (P' : E →ₗ[ℝ] E),
      (∀ p ∈ U ∩ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ,
        LipschitzOnWith L (γ p s) (closedBall 0 δ)) ∧
      (∀ p ∈ U ∩ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ,
        ∀ w ∈ closedBall (0 : LinearMap.ker (P' : E →ₗ[ℝ] E)) δ,
        (γ p s w, w) ∈ Ψ '' ((fun u ↦ (k p u, u)) '' closedBall ⟨z, hPz⟩ ρ₀) ∧
          γ p s w - ⟨z', hPz'⟩ - s ∈ C) ∧
      (∀ p ∈ U ∩ A, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ,
        ∀ u ∈ closedBall (⟨z, hPz⟩ : LinearMap.ker (P : E →ₗ[ℝ] E)) ρ₀,
        (Ψ (k p u, u)).1 - ⟨z', hPz'⟩ - s ∈ C → (Ψ (k p u, u)).2 ∈ closedBall 0 δ →
        γ p s (Ψ (k p u, u)).2 = (Ψ (k p u, u)).1) ∧
      ContinuousOn (fun x : X × V.comap (LinearMap.inl ℝ _ _) ×
          LinearMap.ker (P' : E →ₗ[ℝ] E) ↦ γ x.1 x.2.1 x.2.2)
        ((U ∩ A) ×ˢ closedBall 0 δ ×ˢ closedBall 0 δ) ∧
      (p₀ ∈ A → ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ,
        ∀ w ∈ closedBall (0 : LinearMap.ker (P' : E →ₗ[ℝ] E)) δ,
        q'.symm ((γ p₀ s w : E) + w) ∈ Flow.unstableSet (negGradientFlow g hf) c ∧
          (w = 0 → q'.symm (γ p₀ s w : E) ∈ Flow.stableSet (negGradientFlow g hf) c')) ∧
      (p₀ ∈ A → ∃ Φ : closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ ≃ₜ
          {x : LinearMap.range (P' : E →ₗ[ℝ] E) |
            (x, 0) ∈ Ψ '' ((fun u ↦ (0, u)) '' closedBall ⟨z, hPz⟩ ρ₀) ∧
              ‖Submodule.projectionOnto _ C hC (x - ⟨z', hPz'⟩)‖ ≤ δ},
        ∀ s, (Φ s : LinearMap.range (P' : E →ₗ[ℝ] E)) = γ p₀ s 0) := by
  set φ := negGradientFlow g hf
  set F := q' ∘ φ T ∘ q.symm
  set e := (Submodule.prodEquivOfIsCompl _ _
    (ContinuousLinearMap.IsIdempotentElem.isCompl hP)).toContinuousLinearEquiv
  set e' := (Submodule.prodEquivOfIsCompl _ _
    (ContinuousLinearMap.IsIdempotentElem.isCompl hP')).toContinuousLinearEquiv
  have he : ∀ x, (e x : E) = x.1 + x.2 := fun x ↦ by
    rw [LinearEquiv.coe_toContinuousLinearEquiv', Submodule.coe_prodEquivOfIsCompl']
  have he' : ∀ x, (e' x : E) = x.1 + x.2 := fun x ↦ by
    rw [LinearEquiv.coe_toContinuousLinearEquiv', Submodule.coe_prodEquivOfIsCompl']
  have hΨe : ∀ x, Ψ x = e'.symm (F (e x)) := fun x ↦ by
    rw [hΨ, LinearEquiv.coe_toContinuousLinearEquiv_symm', LinearEquiv.coe_toContinuousLinearEquiv']
  set u₀ : LinearMap.ker (P : E →ₗ[ℝ] E) := ⟨z, hPz⟩
  have hzt : z ∈ q.target := hρq (mem_closedBall_zero_iff.2 hz.le)
  have hz't : z' ∈ q'.target := hρq' (mem_closedBall_zero_iff.2 hz'.le)
  have hTa : φ T (q.symm z) ∈ q'.source := hT ▸ q'.map_target hz't
  have hFz : F z = z' := by simp [F, φ, hT, q'.right_inv hz't]
  obtain ⟨Dt, hΨD, hΨ₀, hDi, hDV, hFc⟩ :=
    exists_hasStrictFDerivAt_prodEquivOfIsCompl_comp_negGradientFlow_comp_symm g hf hP hP' hq hq'
      hzt hz't hPz hPz' hT hΨ hV
  have hVt : V ⊔ LinearMap.range (LinearMap.inl ℝ _ _) = ⊤ := hV ▸
    map_ker_fderiv_comp_negGradientFlow_comp_symm_sup_range_inl_eq_top g h hf hc hc' hP' hq hq'
      hρq hU hρq' hS' hz hPz hz' hPz' hT
  -- A ball around `z` on which the transition is defined and lands in the ball of radius `ρ'`.
  have hN : {x : E | x ∈ ball 0 ρ ∧ φ T (q.symm x) ∈ q'.source ∧ F x ∈ ball 0 ρ'} ∈ 𝓝 z := by
    refine (inter_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)) (inter_mem ?_ ?_) :
      ball 0 ρ ∩ ((φ T ∘ q.symm) ⁻¹' q'.source ∩ F ⁻¹' ball 0 ρ') ∈ 𝓝 z)
    · exact ((φ.continuous continuous_const continuous_id).continuousAt.comp
        (q.continuousAt_symm hzt)).preimage_mem_nhds (q'.open_source.mem_nhds hTa)
    · exact hFc.preimage_mem_nhds
        (isOpen_ball.mem_nhds (show F z ∈ ball 0 ρ' by rw [hFz]; exact mem_ball_zero_iff.2 hz'))
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  have hR₀ : 0 < min R (r / 2) := lt_min hR (half_pos hr)
  have hball : closedBall u₀ (min R (r / 2)) ⊆ closedBall u₀ R :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hmem : ∀ u ∈ closedBall u₀ (min R (r / 2)),
      (u : E) ∈ {x : E | x ∈ ball 0 ρ ∧ φ T (q.symm x) ∈ q'.source ∧ F x ∈ ball 0 ρ'} :=
    fun u hu ↦ hrN <| by
      have hu' := mem_closedBall.1 hu
      rw [Subtype.dist_eq] at hu'
      exact mem_ball.2 (hu'.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr)))
  obtain ⟨L, ρ₀, hρ₀, hρ₀R, δ, hδ, U, hUn, γ, hγL, hγ, hγu, hγc, hγ₀⟩ :=
    exists_lipschitzOnWith_slice_image_graph hΨD hΨ₀ hDi hDV hVt hC hR₀
      (fun u hu ↦ hkc u (hball hu))
      (fun δ hδ ↦ (hk δ hδ).mono fun p hp ↦
        ⟨hp.1.mono hball, fun u hu ↦ hp.2 u (hball hu)⟩)
  -- The index of the discs at `p₀`: `s` is the component along `C` of `γ p₀ s 0 - z'`.
  set pr := Submodule.projectionOnto _ C hC
  set S : Set (LinearMap.range (P' : E →ₗ[ℝ] E)) :=
    {x | (x, 0) ∈ Ψ '' ((fun u ↦ (0, u)) '' closedBall u₀ ρ₀) ∧ ‖pr (x - ⟨z', hPz'⟩)‖ ≤ δ}
  have hΦ : p₀ ∈ A → ∃ Φ : closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ ≃ₜ S,
      ∀ s, (Φ s : LinearMap.range (P' : E →ₗ[ℝ] E)) = γ p₀ s 0 := by
    intro hp₀
    have hp₀U : p₀ ∈ U ∩ A := ⟨mem_of_mem_nhds hUn, hp₀⟩
    have h0 : (0 : LinearMap.ker (P' : E →ₗ[ℝ] E)) ∈ closedBall 0 δ := mem_closedBall_self hδ.le
    have hpr : ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ,
        pr (γ p₀ s 0 - ⟨z', hPz'⟩) = s := fun s hs ↦ by
      have hC' := (Submodule.projectionOnto_apply_eq_zero_iff hC).2 (hγ p₀ hp₀U s hs 0 h0).2
      rw [map_sub, Submodule.projectionOnto_apply_left, sub_eq_zero] at hC'
      exact hC'
    have hk0 : ∀ u ∈ closedBall u₀ R, k p₀ u = 0 := fun u hu ↦ by
      refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη ↦ ?_)
      have := ((hk ⟨η, hη.le⟩ (by exact_mod_cast hη)).self_of_nhdsWithin hp₀).2 u hu
      rw [zero_add]
      exact this
    have hfwd : ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ, γ p₀ s 0 ∈ S :=
      fun s hs ↦ ⟨hγ₀ hp₀ s hs 0 h0, by rw [hpr s hs]; exact mem_closedBall_zero_iff.1 hs⟩
    have hbwd : ∀ x ∈ S, pr (x - ⟨z', hPz'⟩) ∈ closedBall 0 δ := fun x hx ↦
      mem_closedBall_zero_iff.2 hx.2
    have hright : ∀ x ∈ S, γ p₀ (pr (x - ⟨z', hPz'⟩)) 0 = x := by
      rintro x ⟨⟨_, ⟨u, hu, rfl⟩, hΨu⟩, hxδ⟩
      have hku := hk0 u (closedBall_subset_closedBall (hρ₀R.trans (min_le_left _ _)) hu)
      have hsC : x - ⟨z', hPz'⟩ - pr (x - ⟨z', hPz'⟩) ∈ C := by
        rw [← Submodule.projectionOnto_apply_eq_zero_iff hC, map_sub,
          Submodule.projectionOnto_apply_left, sub_self]
      have := hγu p₀ hp₀U _ (hbwd x ⟨⟨_, ⟨u, hu, rfl⟩, hΨu⟩, hxδ⟩) u hu
      simp only [hku, hΨu] at this
      exact this hsC h0
    have hcont : Continuous fun s : closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ ↦
        γ p₀ s 0 :=
      hγc.comp_continuous (continuous_const.prodMk (continuous_subtypeVal.prodMk
        continuous_const)) fun s ↦ ⟨hp₀U, s.property, h0⟩
    have hcont' : Continuous fun x : S ↦ pr ((x : LinearMap.range (P' : E →ₗ[ℝ] E)) -
        ⟨z', hPz'⟩) :=
      pr.continuous_of_finiteDimensional.comp (continuous_subtypeVal.sub continuous_const)
    exact ⟨{
      toFun := fun s ↦ ⟨γ p₀ s 0, hfwd s s.property⟩
      invFun := fun x ↦ ⟨pr (x - ⟨z', hPz'⟩), hbwd x x.property⟩
      left_inv := fun s ↦ Subtype.ext (hpr s s.property)
      right_inv := fun x ↦ Subtype.ext (hright x x.property)
      continuous_toFun := hcont.subtype_mk _
      continuous_invFun := hcont'.subtype_mk _ }, fun s ↦ rfl⟩
  refine ⟨L, ρ₀, hρ₀, hρ₀R.trans (min_le_left _ _), δ, hδ, U, hUn, γ, hγL, hγ, hγu, hγc,
    fun hp₀ s hs w hw ↦ ?_, hΦ⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hΨu⟩ := hγ₀ hp₀ s hs w hw
  obtain ⟨huρ, huq, huρ'⟩ := hmem u (closedBall_subset_closedBall hρ₀R hu)
  -- The point `(γ p₀ s w, w)` is `Ψ (0, u)`, the image of `q.symm u ∈ W^u(c)`.
  have hFu : F u = (γ p₀ s w : E) + w := by
    have := congrArg e' hΨu
    rw [hΨe, ContinuousLinearEquiv.apply_symm_apply] at this
    simp only [he, he'] at this
    simpa using this
  have hsymm : q'.symm ((γ p₀ s w : E) + w) = φ T (q.symm u) := by
    rw [← hFu]
    exact q'.left_inv huq
  refine ⟨hsymm ▸ Flow.isInvariant_unstableSet φ c T
    ((hU u (mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 huρ).le)).2 u.property), ?_⟩
  rintro rfl
  have hFu0 : F u = γ p₀ s 0 := by simpa using hFu
  have hγρ : (γ p₀ s 0 : E) ∈ closedBall 0 ρ' := by
    rw [mem_closedBall_zero_iff, ← hFu0]
    exact (mem_ball_zero_iff.1 huρ').le
  exact (hS' _ hγρ).2 (γ p₀ s 0).property
end SymplecticGeometry

end
