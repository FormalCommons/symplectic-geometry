/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Normed.Operator.LipschitzFamily
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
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
  it;
* the same for a family `k τ p` of graphs, `p` in any set `Q` of a topological space, that tend
  to `ker P` as `τ → 0⁺` uniformly in `p`: one choice of the constants serves every `p ∈ Q` and
  all small `τ ≥ 0`, the discs depend continuously on `(τ, p)`, and at `τ = 0` they do not depend
  on `p`. This follows from the previous item applied once, to the parameter space of pairs of a
  time and a map on a ball of `ker P`, with the product topology.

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

* `SymplecticGeometry.mem_source_and_continuousAt_comp_negGradientFlow_comp_symm`: the transition
  is defined and continuous at `z`, and sends it to `z'`, for any two partial homeomorphisms.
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
* `exists_lipschitzOnWith_slice_image_graph_comp_negGradientFlow_comp_symm_uniform`:
  the same, uniformly for a family of graphs tending to `ker P`.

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

/-- **The transition at a point of an orbit between two charts.** Let `q`, `q'` be partial
homeomorphisms from `M` to `E`, `z` a point of the target of `q` and `z'` one of the target of
`q'`, and `T` a time with `φ T (q.symm z) = q'.symm z'`, `φ` being the negative gradient flow.
Then `φ T (q.symm z)` lies in the source of `q'`, the maps `φ T ∘ q.symm` and
`q' ∘ φ T ∘ q.symm` are continuous at `z`, and the transition `q' ∘ φ T ∘ q.symm` sends `z` to
`z'`. -/
theorem mem_source_and_continuousAt_comp_negGradientFlow_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {q q' : OpenPartialHomeomorph M E} {z z' : E}
    (hzt : z ∈ q.target) (hz't : z' ∈ q'.target) {T : ℝ}
    (hT : negGradientFlow g hf T (q.symm z) = q'.symm z') :
    negGradientFlow g hf T (q.symm z) ∈ q'.source ∧
      ContinuousAt (negGradientFlow g hf T ∘ q.symm) z ∧
      ContinuousAt (q' ∘ negGradientFlow g hf T ∘ q.symm) z ∧
      (q' ∘ negGradientFlow g hf T ∘ q.symm) z = z' := by
  have hTa : negGradientFlow g hf T (q.symm z) ∈ q'.source := hT ▸ q'.map_target hz't
  have hc : ContinuousAt (negGradientFlow g hf T ∘ q.symm) z :=
    ((negGradientFlow g hf).continuous continuous_const continuous_id).continuousAt.comp
      (q.continuousAt_symm hzt)
  exact ⟨hTa, hc, (q'.continuousAt hTa).comp (f := negGradientFlow g hf T ∘ q.symm) hc, by
    rw [comp_apply, comp_apply, hT, q'.right_inv hz't]⟩

/-- The transition `q' ∘ φ T ∘ q.symm`, read in `range P × ker P` and `range P' × ker P'`, is
strictly differentiable at `(0, z)` and sends it to `(z', 0)`; its derivative is injective on
the second factor, and sends that factor onto the image of `ker P` under the derivative of the
transition, read in `range P' × ker P'`. -/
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
        (Dt : LinearMap.range (P : E →ₗ[ℝ] E) × LinearMap.ker (P : E →ₗ[ℝ] E) →ₗ[ℝ] _) = V := by
  obtain ⟨hTa, -, -, hFz⟩ :=
    mem_source_and_continuousAt_comp_negGradientFlow_comp_symm g hf hzt hz't hT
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
  have he₀ : e (0, ⟨z, hPz⟩) = z := by simp [he]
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
    ?_, ?_, fun a b hab ↦ ?_, ?_⟩
  · rw [← he₀] at hD
    exact (funext hΨe) ▸ e'.symm.hasStrictFDerivAt.comp _ (hD.comp _ e.hasStrictFDerivAt)
  · rw [hΨe, he₀, hFz]
    exact Submodule.prodEquivOfIsCompl_symm_apply_left _ _
      (ContinuousLinearMap.IsIdempotentElem.isCompl hP') ⟨z', hPz'⟩
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hab
    exact (Prod.mk.inj (e.injective (D.injective (e'.symm.injective hab)))).2
  · rw [hV, hDf]
    conv_rhs => rw [← hrange, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (fun l ↦ (LinearMap.range (LinearMap.inr ℝ _ _)).map l)
      (LinearMap.ext fun x ↦ by simp [e'])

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
    (hk : EventuallyFlatOn (𝓝[A] p₀) (univ : Set Unit) (fun p _ ↦ k p)
      (closedBall ⟨z, hPz⟩ R)) :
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
  have hzt : z ∈ q.target := hρq (mem_closedBall_zero_iff.2 hz.le)
  have hz't : z' ∈ q'.target := hρq' (mem_closedBall_zero_iff.2 hz'.le)
  obtain ⟨Dt, hΨD, hΨ₀, hDi, hDV⟩ :=
    exists_hasStrictFDerivAt_prodEquivOfIsCompl_comp_negGradientFlow_comp_symm g hf hP hP' hq hq'
      hzt hz't hPz hPz' hT hΨ hV
  obtain ⟨hTa, hφc, hFc, hFz⟩ :=
    mem_source_and_continuousAt_comp_negGradientFlow_comp_symm g hf hzt hz't hT
  set φ := negGradientFlow g hf
  set F := q' ∘ φ T ∘ q.symm
  set u₀ : LinearMap.ker (P : E →ₗ[ℝ] E) := ⟨z, hPz⟩
  have hVt : V ⊔ LinearMap.range (LinearMap.inl ℝ _ _) = ⊤ := hV ▸
    map_ker_fderiv_comp_negGradientFlow_comp_symm_sup_range_inl_eq_top g h hf hc hc' hP' hq hq'
      hρq hU hρq' hS' hz hPz hz' hPz' hT
  -- A ball around `z` on which the transition is defined and lands in the ball of radius `ρ'`.
  have hN : {x : E | x ∈ ball 0 ρ ∧ φ T (q.symm x) ∈ q'.source ∧ F x ∈ ball 0 ρ'} ∈ 𝓝 z := by
    refine (inter_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)) (inter_mem ?_ ?_) :
      ball 0 ρ ∩ ((φ T ∘ q.symm) ⁻¹' q'.source ∩ F ⁻¹' ball 0 ρ') ∈ 𝓝 z)
    · exact hφc.preimage_mem_nhds (q'.open_source.mem_nhds hTa)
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
  obtain ⟨L, ρ₀, hρ₀, hρ₀R, δ, hδ, U, hUn, γ, hγL, hγ, hγu, hγc, hγ₀, hΦ⟩ :=
    exists_lipschitzOnWith_slice_image_graph hΨD hΨ₀ hDi hDV hVt hC hR₀
      (fun u hu ↦ hkc u (hball hu))
      (hk.mono subset_rfl hball)
  refine ⟨L, ρ₀, hρ₀, hρ₀R.trans (min_le_left _ _), δ, hδ, U, hUn, γ, hγL, hγ, hγu, hγc,
    fun hp₀ s hs w hw ↦ ?_, hΦ⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hΨu⟩ := hγ₀ hp₀ s hs w hw
  obtain ⟨huρ, huq, huρ'⟩ := hmem u (closedBall_subset_closedBall hρ₀R hu)
  -- The point `(γ p₀ s w, w)` is `Ψ (0, u)`, the image of `q.symm u ∈ W^u(c)`.
  have hFu : F u = (γ p₀ s w : E) + w := by
    rw [hΨ, LinearEquiv.symm_apply_eq] at hΨu
    simpa [Submodule.coe_prodEquivOfIsCompl'] using hΨu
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
/-- **Carrying a family of graphs tending to the unstable factor through the box transition,
uniformly in the family.** Take `f`, `c`, `c'`, `q`, `q'`, `P`, `P'`, `ρ`, `ρ'`, `z`, `z'`, `T`,
`Ψ`, `V` and `C` as in `exists_lipschitzOnWith_slice_image_graph_comp_negGradientFlow_comp_symm`.
Let `Q` be a set of a topological space `X`, `τ₁ > 0`, and `k τ p : ker P → range P`, for
`τ : ℝ` and `p : X`, such that `(τ, p) ↦ k τ p u` is continuous on `[0, τ₁] × Q` for each `u` in
the closed ball of radius `R` around `z`, and such that the maps `k τ p` become flat on that ball
as `τ → 0⁺`, uniformly in `p ∈ Q` (`SymplecticGeometry.EventuallyFlatOn`): for every `δ > 0` and
all `τ ≥ 0` near `0`, every `k τ p` with `p ∈ Q` is `δ`-Lipschitz with sup norm at most `δ` on
that ball. (So `k 0 p` vanishes on the ball for `p ∈ Q`.)

Then there are one constant `L`, radii `ρ₀ ≤ R` and `δ`, a time `τ₀ > 0` and maps
`γ τ p s : ker P' → range P'`, for `s ∈ W = {x | (x, 0) ∈ V}`, such that for `τ ∈ [0, τ₀]` and
`p ∈ Q` the maps `γ τ p` have, for the graph of `k τ p`, the properties of
`exists_lipschitzOnWith_slice_image_graph_comp_negGradientFlow_comp_symm`: each `γ τ p s` is
`L`-Lipschitz on the ball of radius `δ`, its graph lies in the image under `Ψ` of the graph of
`k τ p` over the ball of radius `ρ₀` around `z` and in `z' + s + C × ker P'`, and every point of
that image in `z' + s + C × ker P'` with second component in the ball of radius `δ` is on it.
Moreover `γ` is continuous in `(τ, p, s, w)` on `([0, τ₀] × Q) × B_δ × B_δ`, and at `τ = 0` it
does not depend on `p ∈ Q`: the discs `γ 0 p s` lie in the unstable set of `c`, read in `q'`,
their points with `w = 0` lie in the stable set of `c'`, and `s ↦ γ 0 p s 0` is a homeomorphism
from the ball of radius `δ` of `W` onto the set of the earlier theorem.

The proof applies the earlier theorem once, with the parameter space `ℝ × (B → range P)`, `B`
the closed ball of radius `R` around `z` as a subtype, with the product topology; the parameter
set is the image of `[0, τ₁] × Q` under `ι : (τ, p) ↦ (τ, k τ p ∘ (↑))`, and the limit
parameter is `(0, 0)`, the image of every `(0, p)`. The uniform sup bound makes `ι` tend to
`(0, 0)` as `τ → 0⁺`, uniformly in `p ∈ Q`, so the neighbourhood of `(0, 0)` that the earlier
theorem gives contains the image of `[0, τ₀] × Q` for some `τ₀ > 0`; continuity in `(τ, p)`
comes from the continuity of `ι`. No compactness of `Q` is needed. -/
theorem exists_lipschitzOnWith_slice_image_graph_comp_negGradientFlow_comp_symm_uniform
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
    {R : ℝ} (hR : 0 < R) {X : Type*} [TopologicalSpace X] {Q : Set X} {τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    {k : ℝ → X → LinearMap.ker (P : E →ₗ[ℝ] E) → LinearMap.range (P : E →ₗ[ℝ] E)}
    (hkc : ∀ u ∈ closedBall (⟨z, hPz⟩ : LinearMap.ker (P : E →ₗ[ℝ] E)) R,
      ContinuousOn (fun x : ℝ × X ↦ k x.1 x.2 u) (Icc 0 τ₁ ×ˢ Q))
    (hk : EventuallyFlatOn (𝓝[≥] 0) Q k (closedBall ⟨z, hPz⟩ R)) :
    ∃ L : ℝ≥0, ∃ ρ₀ > (0 : ℝ), ρ₀ ≤ R ∧ ∃ δ > (0 : ℝ), ∃ τ₀ > (0 : ℝ),
      ∃ γ : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → LinearMap.ker (P' : E →ₗ[ℝ] E) →
        LinearMap.range (P' : E →ₗ[ℝ] E),
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ,
        LipschitzOnWith L (γ τ p s) (closedBall 0 δ)) ∧
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ,
        ∀ w ∈ closedBall (0 : LinearMap.ker (P' : E →ₗ[ℝ] E)) δ,
        (γ τ p s w, w) ∈ Ψ '' ((fun u ↦ (k τ p u, u)) '' closedBall ⟨z, hPz⟩ ρ₀) ∧
          γ τ p s w - ⟨z', hPz'⟩ - s ∈ C) ∧
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ,
        ∀ u ∈ closedBall (⟨z, hPz⟩ : LinearMap.ker (P : E →ₗ[ℝ] E)) ρ₀,
        (Ψ (k τ p u, u)).1 - ⟨z', hPz'⟩ - s ∈ C → (Ψ (k τ p u, u)).2 ∈ closedBall 0 δ →
        γ τ p s (Ψ (k τ p u, u)).2 = (Ψ (k τ p u, u)).1) ∧
      ContinuousOn (fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) ×
          LinearMap.ker (P' : E →ₗ[ℝ] E) ↦ γ x.1.1 x.1.2 x.2.1 x.2.2)
        ((Icc 0 τ₀ ×ˢ Q) ×ˢ closedBall 0 δ ×ˢ closedBall 0 δ) ∧
      (∀ p ∈ Q, ∀ p' ∈ Q, γ 0 p = γ 0 p') ∧
      (∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ,
        ∀ w ∈ closedBall (0 : LinearMap.ker (P' : E →ₗ[ℝ] E)) δ,
        q'.symm ((γ 0 p s w : E) + w) ∈ Flow.unstableSet (negGradientFlow g hf) c ∧
          (w = 0 → q'.symm (γ 0 p s w : E) ∈ Flow.stableSet (negGradientFlow g hf) c')) ∧
      (∀ p ∈ Q, ∃ Φ : closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ ≃ₜ
          {x : LinearMap.range (P' : E →ₗ[ℝ] E) |
            (x, 0) ∈ Ψ '' ((fun u ↦ (0, u)) '' closedBall ⟨z, hPz⟩ ρ₀) ∧
              ‖Submodule.projectionOnto _ C hC (x - ⟨z', hPz'⟩)‖ ≤ δ},
        ∀ s, (Φ s : LinearMap.range (P' : E →ₗ[ℝ] E)) = γ 0 p s 0) := by
  classical
  set B := closedBall (⟨z, hPz⟩ : LinearMap.ker (P : E →ₗ[ℝ] E)) R
  -- At `τ = 0` the maps `k 0 p` vanish on the ball `B`.
  have hk₀ : ∀ p ∈ Q, ∀ u ∈ B, k 0 p u = 0 := fun _ hp _ hu ↦
    hk.apply_eq_zero (pure_le_nhdsWithin self_mem_Ici) hp hu
  replace hk := eventuallyFlatOn_iff.1 hk
  -- The family as a map into the parameter space `ℝ × (B → range P)`.
  let ι : ℝ × X → ℝ × (B → LinearMap.range (P : E →ₗ[ℝ] E)) := fun x ↦ (x.1, fun b ↦ k x.1 x.2 b)
  let k' : ℝ × (B → LinearMap.range (P : E →ₗ[ℝ] E)) → LinearMap.ker (P : E →ₗ[ℝ] E) →
      LinearMap.range (P : E →ₗ[ℝ] E) := fun x u ↦ if hu : u ∈ B then x.2 ⟨u, hu⟩ else 0
  have hk' : ∀ τ p u, u ∈ B → k' (ι (τ, p)) u = k τ p u := fun τ p u hu ↦ by
    simp [k', ι, hu]
  have hι₀ : ∀ p ∈ Q, ι (0, p) = (0, 0) := fun p hp ↦
    Prod.ext rfl (funext fun b ↦ hk₀ p hp b b.property)
  have hιc : ContinuousOn ι (Icc 0 τ₁ ×ˢ Q) :=
    continuousOn_fst.prodMk (continuousOn_pi.2 fun b ↦ hkc b b.property)
  set A := ι '' (Icc 0 τ₁ ×ˢ Q)
  have hkc' : ∀ u ∈ B, ContinuousOn (fun x ↦ k' x u) A := fun u hu ↦
    ((continuous_apply (⟨u, hu⟩ : B)).comp continuous_snd).continuousOn.congr fun x _ ↦ by
      simp [k', hu]
  have hkA : EventuallyFlatOn (𝓝[A] ((0 : ℝ), (0 : B → LinearMap.range (P : E →ₗ[ℝ] E))))
      (univ : Set Unit) (fun x _ ↦ k' x) B := by
    refine eventuallyFlatOn_univ_unit_iff.2 fun δ hδ ↦ ?_
    obtain ⟨ε, hε, hεk⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (hk δ hδ)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_fst.isOpen_preimage _ isOpen_Iio).mem_nhds (show (0 : ℝ) ∈ Iio ε from hε))]
    rintro _ ⟨⟨τ, p⟩, ⟨hτ, hp⟩, rfl⟩ hτε
    obtain ⟨hL, hb⟩ := hεk ⟨hτ.1, hτε⟩ p hp
    refine ⟨?_, fun u hu ↦ hk' τ p u hu ▸ hb u hu⟩
    intro u hu v hv
    rw [hk' τ p u hu, hk' τ p v hv]
    exact hL hu hv
  -- As `τ → 0⁺`, uniformly in `p ∈ Q`, the family tends to the limit parameter `(0, 0)`.
  have hιt : Tendsto ι (𝓝[≥] 0 ×ˢ 𝓟 Q) (𝓝 (0, 0)) := by
    refine (tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds
      (tendsto_pi_nhds.2 fun b ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
    filter_upwards [prod_mem_prod (hk (ε / 2).toNNReal (Real.toNNReal_pos.2 (half_pos hε)))
      (mem_principal_self Q)]
    rintro ⟨τ, p⟩ ⟨hτ, hp⟩
    have := (hτ p hp).2 b b.property
    rw [Real.coe_toNNReal _ (half_pos hε).le] at this
    simpa using this.trans_lt (half_lt_self hε)
  obtain ⟨L, ρ₀, hρ₀, hρ₀R, δ, hδ, U, hU₀, γ, hγL, hγ, hγu, hγc, hγ₀, hΦ⟩ :=
    exists_lipschitzOnWith_slice_image_graph_comp_negGradientFlow_comp_symm g h hf hc hc' hP hP'
      hq hq' hρq hU hρq' hS' hz hPz hz' hPz' hT hΨ hV hC hR hkc' hkA
  obtain ⟨t, ht, t', ht', htU⟩ := mem_prod_iff.1 (hιt hU₀)
  obtain ⟨ε, hε, hεt⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 ht
  have hτ₀ : 0 < min (ε / 2) τ₁ := lt_min (half_pos hε) hτ₁
  have hτ₀₁ : Icc 0 (min (ε / 2) τ₁) ⊆ Icc 0 τ₁ := Icc_subset_Icc_right (min_le_right _ _)
  have hUA : ∀ τ ∈ Icc 0 (min (ε / 2) τ₁), ∀ p ∈ Q, ι (τ, p) ∈ U ∩ A := fun τ hτ p hp ↦
    ⟨htU ⟨hεt ⟨hτ.1, hτ.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))⟩,
      mem_principal.1 ht' hp⟩, mem_image_of_mem _ ⟨hτ₀₁ hτ, hp⟩⟩
  have hρB : closedBall (⟨z, hPz⟩ : LinearMap.ker (P : E →ₗ[ℝ] E)) ρ₀ ⊆ B :=
    closedBall_subset_closedBall hρ₀R
  have himg : ∀ τ p, (fun u ↦ (k' (ι (τ, p)) u, u)) '' closedBall ⟨z, hPz⟩ ρ₀ =
      (fun u ↦ (k τ p u, u)) '' closedBall ⟨z, hPz⟩ ρ₀ := fun τ p ↦
    image_congr fun u hu ↦ by rw [hk' τ p u (hρB hu)]
  have hA : ∀ p ∈ Q, ((0 : ℝ), (0 : B → LinearMap.range (P : E →ₗ[ℝ] E))) ∈ A := fun p hp ↦
    ⟨(0, p), ⟨left_mem_Icc.2 hτ₁.le, hp⟩, hι₀ p hp⟩
  refine ⟨L, ρ₀, hρ₀, hρ₀R, δ, hδ, min (ε / 2) τ₁, hτ₀, fun τ p ↦ γ (ι (τ, p)),
    fun τ hτ p hp ↦ hγL _ (hUA τ hτ p hp),
    fun τ hτ p hp s hs w hw ↦ himg τ p ▸ hγ _ (hUA τ hτ p hp) s hs w hw,
    fun τ hτ p hp s hs u hu ↦ ?_, ?_, fun p hp p' hp' ↦ by
      beta_reduce
      rw [hι₀ p hp, hι₀ p' hp'],
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [← hk' τ p u (hρB hu)]
    exact hγu _ (hUA τ hτ p hp) s hs u hu
  · exact hγc.comp ((hιc.mono (prod_mono hτ₀₁ subset_rfl)).prodMap continuousOn_id)
      fun x hx ↦ ⟨hUA _ hx.1.1 _ hx.1.2, hx.2⟩
  · beta_reduce
    rw [hι₀ p hp]
    exact hγ₀ (hA p hp)
  · beta_reduce
    rw [hι₀ p hp]
    exact hΦ (hA p hp)

end SymplecticGeometry

end
