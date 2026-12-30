/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Trajectory
public import SymplecticGeometry.Geometry.Manifold.TangentCone.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Transversality at the far end of a once-broken trajectory, read in charts

Let the negative gradient of `f` for `g` be Morse–Smale (`SymplecticGeometry.IsMorseSmaleGradient`),
`r` and `q` nondegenerate critical points of `f`, and `z₀` a point of `W^u(r) ∩ W^s(q)`, the far
end of a trajectory broken at `r`. Read tangent vectors at `z₀` in two charts of the maximal `C¹`
atlas: a chart `e`, in which the tangent space of `W^u(r)` at `z₀` is carried by a linear
equivalence `D` onto a subspace `V` of `E` (`D v = de_{z₀} v`), and a chart `e'` that is a slice
chart of `W^s(q)` onto a subspace `L`. With `G = de'_{z₀} ∘ (de_{z₀})⁻¹` the change of charts on
tangent vectors, consider

`L₀ = L.mkQL ∘L G ∘L V.subtypeL : V →L[ℝ] E ⧸ L`,

the reading in `V` of the tangent space of `W^u(r)`, carried into `e'` and projected to the
normal directions `E ⧸ L` of `W^s(q)` there. This file shows that `L₀ ∘ D` is the map
`v ↦ [v]` from the tangent space of `W^u(r)` to the normal space of `W^s(q)` at `z₀`, followed by
the reading `TauCeti.IsSliceChart.mfderivQuotientEquiv` of that normal space in `e'`, and hence,
by the transversality of `W^u(r)` and `W^s(q)` at `z₀`, that `L₀` is onto and that its kernel is
the image under `D` of the tangent space of `W^u(r) ∩ W^s(q)` at `z₀`. These are the facts about
the far end that the comparison of orientations near a once-broken trajectory uses, where the
maps `L₀` arise as limits of the same readings at nearby points.

## Main results

* `SymplecticGeometry.mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL_apply`: `L₀ (D v)` is
  the class of `v` in the normal space of `W^s(q)`, read in the slice chart `e'`.

In the namespace `SymplecticGeometry.IsMorseSmaleGradient`:

* `surjective_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL`: `L₀` is onto.
* `ker_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL`: the kernel of `L₀` is the image
  under `D` of the tangent space of `W^u(r) ∩ W^s(q)`.
* `exists_basis_ker_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL_and_shortExact_eq`: a
  positive basis of that tangent space, read in `e`, is a basis of the kernel of `L₀`, and with the
  coorientation of `W^s(q)` read in `e'` it induces on `V` the image under `D` of the unstable
  orientation.

The first is `TauCeti.IsSliceChart.mkQ_mfderiv_comp_inverse_mfderiv_apply` at `z₀`; the next two
transport the short exact sequence of `W^u(r) ∩ W^s(q)` at `z₀`
(`exact_inclusion_mkQ_comp_subtype_unstableSet_inter_stableSet` and
`surjective_mkQ_comp_subtype_unstableSet`, in the namespace
`SymplecticGeometry.IsMorseSmaleGradient`) along the
linear equivalences `D` and `TauCeti.IsSliceChart.mfderivQuotientEquiv`. The last carries the
orientation of that sequence along the same equivalences (Tau Ceti's `Orientation.map_shortExact`).

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (orientations of the connecting manifolds).
-/

public section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {r q z₀ : M}
  {e e' : OpenPartialHomeomorph M E} {L V : Submodule ℝ E}

/-- **Normal vectors of a stable set at the far end, read through a change of charts.** Let `e`
and `e'` be charts of the maximal `C¹` atlas at a point `z₀` of `W^s(q)`, `e'` a slice chart of
`W^s(q)` onto `L`, and `D` a linear equivalence from the tangent space of `W^u(r)` at `z₀` onto a
subspace `V` of `E` given by the differential of `e`. Then, for `v` tangent to `W^u(r)` at `z₀`,
the vector `D v`, carried by the change of charts `de'_{z₀} ∘ (de_{z₀})⁻¹` and projected to
`E ⧸ L`, is the class of `v` in the normal space of `W^s(q)` at `z₀`, read in `e'` by
`TauCeti.IsSliceChart.mfderivQuotientEquiv`. -/
theorem mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL_apply
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hz₀e : z₀ ∈ e.source)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hz₀e' : z₀ ∈ e'.source)
    (hslice : IsSliceChart e' (L : Set E) ((negGradientFlow g hf).stableSet q))
    (hz₀ : z₀ ∈ (negGradientFlow g hf).stableSet q)
    (D : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) z₀)
      ≃ₗ[ℝ] V)
    (hD : ∀ v, (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ (v : E))
    (v : Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) z₀)) :
    (L.mkQL ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' z₀ ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀).inverse :
        E →L[ℝ] E) ∘L V.subtypeL) (D v) =
      hslice.mfderivQuotientEquiv one_ne_zero he' L.isClosed_of_finiteDimensional hz₀e' hz₀
        (((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).stableSet q) z₀)).mkQ ∘ₗ
            (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
              ((negGradientFlow g hf).unstableSet r) z₀)).subtype) v) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.mkQL_apply,
    Submodule.subtypeL_apply, hD, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.subtype_apply]
  exact hslice.mkQ_mfderiv_comp_inverse_mfderiv_apply one_ne_zero he he'
    L.isClosed_of_finiteDimensional hz₀e hz₀e' hz₀ (v : E)

namespace IsMorseSmaleGradient

variable (h : IsMorseSmaleGradient g f)
  (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
  (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)

include h hr hq

omit hr hq in
/-- **Transversality at the far end, read in charts: onto.** In the setting of
`SymplecticGeometry.mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL_apply`, for critical
points `r` and `q` and `z₀ ∈ W^u(r) ∩ W^s(q)`, the map `L₀ = [·] ∘ de'_{z₀} ∘ (de_{z₀})⁻¹` on `V`,
into `E ⧸ L`, is onto, since `W^u(r)` and `W^s(q)` are transverse at `z₀`. -/
theorem surjective_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL
    (hr : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0) (hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hz₀e : z₀ ∈ e.source)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hz₀e' : z₀ ∈ e'.source)
    (hslice : IsSliceChart e' (L : Set E) ((negGradientFlow g hf).stableSet q))
    (D : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) z₀)
      ≃ₗ[ℝ] V)
    (hD : ∀ v, (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ (v : E)) :
    Function.Surjective (L.mkQL ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' z₀ ∘L
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀).inverse : E →L[ℝ] E) ∘L V.subtypeL) := by
  refine Function.Surjective.of_comp (g := D) fun w ↦ ?_
  obtain ⟨u, rfl⟩ := (hslice.mfderivQuotientEquiv one_ne_zero he' L.isClosed_of_finiteDimensional
    hz₀e' hz₀.2).surjective w
  obtain ⟨v, rfl⟩ := h.surjective_mkQ_comp_subtype_unstableSet hf hr hq hz₀ u
  exact ⟨v, mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL_apply he hz₀e he' hz₀e' hslice
    hz₀.2 D hD v⟩

/-- **Transversality at the far end, read in charts: the kernel.** In the setting of
`SymplecticGeometry.mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL_apply`, for
nondegenerate critical points `r` and `q` and `z₀ ∈ W^u(r) ∩ W^s(q)`, the kernel of the map
`L₀ = [·] ∘ de'_{z₀} ∘ (de_{z₀})⁻¹` on `V` is the image under `D` of the tangent space of
`W^u(r) ∩ W^s(q)` at `z₀`, seen inside that of `W^u(r)`. -/
theorem ker_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL
    (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hz₀e : z₀ ∈ e.source)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hz₀e' : z₀ ∈ e'.source)
    (hslice : IsSliceChart e' (L : Set E) ((negGradientFlow g hf).stableSet q))
    (D : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) z₀)
      ≃ₗ[ℝ] V)
    (hD : ∀ v, (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ (v : E)) :
    LinearMap.ker ((L.mkQL ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' z₀ ∘L
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀).inverse : E →L[ℝ] E) ∘L V.subtypeL : V →L[ℝ] E ⧸ L) :
        V →ₗ[ℝ] E ⧸ L) =
      LinearMap.range (D.toLinearMap ∘ₗ Submodule.inclusion
        (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf
          (q := q) (z := z₀))) := by
  ext w
  obtain ⟨v, rfl⟩ := D.surjective w
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL_apply he hz₀e he'
    hz₀e' hslice hz₀.2 D hD v, LinearEquiv.map_eq_zero_iff, LinearMap.range_comp,
    Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    ← (h.exact_inclusion_mkQ_comp_subtype_unstableSet_inter_stableSet hf hr hq
      hz₀).linearMap_ker_eq,
    LinearMap.mem_ker]

/-- **The orientations at the far end, read in charts.** In the setting of
`SymplecticGeometry.mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL_apply`, for
nondegenerate critical points `r` and `q` with `ind r = k + ind q`, orientations `or` and `oq` of
their unstable tangent spaces, and `z₀ ∈ W^u(r) ∩ W^s(q)`, let `b` be a basis of the tangent space
of `W^u(r) ∩ W^s(q)` at `z₀` positive for `unstableSetInterStableSetOrientation`. Then the vectors
`de_{z₀} (b j)` form a basis `b₀` of the kernel of `L₀ = [·] ∘ de'_{z₀} ∘ (de_{z₀})⁻¹` on `V`, and
the orientation of `V` induced, subspace first, through `0 → ker L₀ → V → E ⧸ L → 0` by `b₀` and
by the coorientation `stableCoorientation g hf hq oq` read in `e'` is the image under `D` of
`unstableSetOrientation g hf hr or` at `z₀`. -/
theorem exists_basis_ker_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL_and_shortExact_eq
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) {k : ℕ}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f r = k + manifoldMorseIndex 𝓘(ℝ, E) f q)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hz₀e : z₀ ∈ e.source)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hz₀e' : z₀ ∈ e'.source)
    (hslice : IsSliceChart e' (L : Set E) ((negGradientFlow g hf).stableSet q))
    (D : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) z₀)
      ≃ₗ[ℝ] V)
    (hD : ∀ v, (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ (v : E))
    (b : Module.Basis (Fin k) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q) z₀)))
    (hb : b.orientation = h.unstableSetInterStableSetOrientation hf hr hq or oq hk hz₀) :
    ∃ b₀ : Module.Basis (Fin k) ℝ (LinearMap.ker ((L.mkQL ∘L
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' z₀ ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀).inverse : E →L[ℝ] E) ∘L
          V.subtypeL : V →L[ℝ] E ⧸ L) : V →ₗ[ℝ] E ⧸ L)),
      (∀ j, ((b₀ j : V) : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ (b j : E)) ∧
      Orientation.shortExact (LinearMap.ker _).subtype_injective
          (LinearMap.exact_subtype_ker_map _)
          (h.surjective_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL
            (mem_criticalPoints_iff_mfderiv_eq_zero.1 hr.mem_criticalPoints)
            (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints) hz₀ he hz₀e he'
            hz₀e' hslice D hD)
          b₀.orientation
          ((stableCoorientation g hf hq oq hz₀.2).map _
            (hslice.mfderivQuotientEquiv one_ne_zero he' L.isClosed_of_finiteDimensional hz₀e'
              hz₀.2))
          ((Module.finrank_eq_card_basis b₀).trans (Fintype.card_fin k))
          ((hslice.mfderivQuotientEquiv one_ne_zero he' L.isClosed_of_finiteDimensional hz₀e'
            hz₀.2).finrank_eq.symm.trans
            (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz₀.2)) =
        Orientation.map _ D
          (Orientation.reindex ℝ _ (finCongr hk) (unstableSetOrientation g hf hr or hz₀.1)) := by
  have hle := span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet (g := g) hf
    (p := r) (q := q) (z := z₀)
  have hinj : Function.Injective (D.toLinearMap ∘ₗ Submodule.inclusion hle) :=
    D.injective.comp (Submodule.inclusion_injective hle)
  -- The tangent space of the intersection, carried by `D` onto the kernel of `L₀`.
  let eU := (LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _
    (h.ker_mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL hr hq hz₀ he hz₀e he' hz₀e'
      hslice D hD).symm)
  refine ⟨b.map eU, fun j ↦ ?_, ?_⟩
  · rw [Module.Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
      LinearEquiv.ofInjective_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hD,
      Submodule.coe_inclusion]
  rw [Module.Basis.orientation_map, hb,
    ← h.shortExact_unstableSetInterStableSetOrientation hf hr hq or oq hk hz₀]
  exact (Orientation.map_shortExact _ _ _ _ _ _ _ _ eU D _ (LinearMap.ext fun _ ↦ rfl)
    (LinearMap.ext fun v ↦ mkQL_comp_mfderiv_comp_inverse_mfderiv_comp_subtypeL_apply he hz₀e he'
      hz₀e' hslice hz₀.2 D hD v) _ _).symm

end IsMorseSmaleGradient

end SymplecticGeometry

end
