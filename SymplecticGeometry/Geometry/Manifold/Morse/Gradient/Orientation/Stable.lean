/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Flow.TangentCone
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
import TauCeti.Dynamics.Flow.Stable
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

/-!
# Coorientations of the stable sets of a negative gradient flow

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, `f` a `C²` function and `q` a point of `M`. The stable set of `q`
under the negative gradient flow `SymplecticGeometry.negGradientFlow g hf` is invariant under the
flow, and near each of its points it is flattened onto a subspace `L` of `E` by a chart of the
maximal atlas when `q` is a nondegenerate critical point
(`SymplecticGeometry.exists_submodule_forall_isSliceChart_stableSet_negGradientFlow`). The
normal space of the stable set at a point is then read in such a chart as `E ⧸ L`.

This file shows that the flow preserves the orientations of `E ⧸ L` so read, as long as the orbit
stays in the source of the chart: this is what makes a coorientation of the stable set read near
`q` independent of the time at which it is read. No assumption is made on `g` near `q`.

## Main results

* `SymplecticGeometry.det_mapQ_mfderiv_negGradientFlow_pos`: for a chart `e` of the maximal `C¹`
  atlas flattening the stable set of `q` onto `L`, a point `y` of the stable set and a time `s`
  such that the orbit of `y` stays in the source of `e` between the times `0` and `s`, the
  differential of the time-`s` map at `y`, read in `e` at both ends, maps `L` into itself and
  induces an endomorphism of `E ⧸ L` of positive determinant.

## Implementation notes

The statement is the case of the negative gradient flow of `Flow.det_mapQ_mfderiv_comp_inverse_pos`
(`SymplecticGeometry.Geometry.Manifold.Flow.TangentCone`), for any jointly `C¹` flow and any
invariant set flattened by a slice chart. That proof follows Tau Ceti's
`TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_family_eq_id`: the maps at the times
between `0` and `s` form a continuous family of invertible maps starting at the identity, so
their determinants keep the sign of the determinant at time `0`. Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.isOrientationPreservingAt_flow` applies that lemma to the flow
of an adapted pseudo-gradient, on the whole tangent space.
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The negative gradient flow preserves the coorientation of a stable set read in a slice
chart.** Let `g` be a smooth Riemannian metric on a compact boundaryless manifold, `f` a `C²`
function and `q` a point. Let `e` be a chart of the maximal `C¹` atlas that flattens the stable
set of `q` under the flow of `-∇f` onto a subspace `L` of the model, `y` a point of that stable
set, and `s` a time such that the flow of `y` stays in the source of `e` at all times between `0`
and `s`. Then the differential of the time-`s` map at `y`, read in `e` at both ends, maps `L` into
itself, and the endomorphism of `E ⧸ L` that it induces has positive determinant, so that it
preserves every orientation of `E ⧸ L` (`Orientation.map_eq_iff_det_pos`). -/
theorem det_mapQ_mfderiv_negGradientFlow_pos (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {q : M}
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    {L : Submodule ℝ E}
    (hslice : IsSliceChart e (L : Set E) (Flow.stableSet (negGradientFlow g hf) q)) {y : M}
    (hy : y ∈ Flow.stableSet (negGradientFlow g hf) q) {s : ℝ}
    (hsrc : ∀ u ∈ uIcc 0 s, negGradientFlow g hf u y ∈ e.source) :
    ∃ hL : L ≤ L.comap ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s y) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) y ∘L
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y).inverse : E →L[ℝ] E) : E →ₗ[ℝ] E),
      0 < LinearMap.det (L.mapQ L _ hL) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- the flow is jointly `C¹`, since `-∇f` is a `C¹` vector field
  have hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1
      (fun p : ℝ × M ↦ negGradientFlow g hf p.1 p.2) := by
    simp only [negGradientFlow_apply]
    have h := contMDiff_globalFlow_uncurry
      (isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf)) le_rfl
      (contMDiff_neg_mgradient_one hf)
    simp only [globalFlow_apply] at h
    exact_mod_cast h
  have hS := Flow.isInvariant_stableSet (negGradientFlow g hf) q
  have hye : y ∈ e.source := by simpa using hsrc 0 left_mem_uIcc
  have hL := Flow.le_comap_mfderiv_comp_inverse_of_isSliceChart
    (fun t ↦ hΦ.comp (contMDiff_const.prodMk contMDiff_id)) hS he hslice
    L.isClosed_of_finiteDimensional hy hye (hsrc s right_mem_uIcc)
  exact ⟨hL, Flow.det_mapQ_mfderiv_comp_inverse_pos hΦ hS he hslice hy hsrc hL⟩

end SymplecticGeometry

end
