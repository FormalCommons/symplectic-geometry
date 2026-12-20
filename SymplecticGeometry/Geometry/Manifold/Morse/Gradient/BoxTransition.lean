/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
public import TauCeti.Geometry.Manifold.TangentCone.Basic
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
  (`SymplecticGeometry.Analysis.Calculus.Morse.Gluing.TransverseSlice`).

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

## References

* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004], Chapter 4
  (the stable manifold theorem for the gradient flow of a Morse function).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (charts near the critical points).
-/

public section

open Bundle Metric Set TauCeti
open scoped ContDiff Manifold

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

end SymplecticGeometry

end
