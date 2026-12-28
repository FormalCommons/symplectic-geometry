/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Flow.TangentCone
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.OrientationLine
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.Dynamics.Flow.Stable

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
stays in the source of the chart, and builds from it the coorientations of the stable set: for an
orientation `o` of the unstable tangent space at a nondegenerate critical point `q`, an
orientation of the normal space of the stable set of `q` at each of its points. No assumption is
made on `g` near `q`.

## Main definitions

* `SymplecticGeometry.stableSliceChart g hf hq`: a chart of the maximal `C¹` atlas at `q` that
  flattens the stable set of `q` onto the subspace `SymplecticGeometry.stableSlice g hf hq`,
  chosen once and for all;
* `SymplecticGeometry.stableSliceOrientation g hf hq o`: the orientation of
  `E ⧸ stableSlice g hf hq` that `o` induces through the normal space of the stable set at `q`;
* `SymplecticGeometry.stableCoorientationAt g hf hq o hz s`: the orientation of the normal space at
  a point `z` of the stable set obtained by flowing `z` for the time `s` and reading the normal
  space at the image in `stableSliceChart g hf hq`; that map carries it to
  `stableSliceOrientation g hf hq o` (`SymplecticGeometry.map_stableCoorientationAt`);
* `SymplecticGeometry.stableCoorientation g hf hq o hz`: the coorientation of the stable set at
  `z`, the reading at a time from which the orbit of `z` stays in the source of the chart.

## Main results

* `SymplecticGeometry.det_mapQ_mfderiv_negGradientFlow_pos`: for a chart `e` of the maximal `C¹`
  atlas flattening the stable set of `q` onto `L`, a point `y` of the stable set and a time `s`
  such that the orbit of `y` stays in the source of `e` between the times `0` and `s`, the
  differential of the time-`s` map at `y`, read in `e` at both ends, maps `L` into itself and
  induces an endomorphism of `E ⧸ L` of positive determinant.
* `SymplecticGeometry.stableCoorientation_self`: at `q`, the coorientation is the image of `o`
  under `SymplecticGeometry.unstableTangentEquivQuotientStable`;
* `SymplecticGeometry.stableCoorientation_neg`: reversing `o` reverses the coorientation;
* `SymplecticGeometry.stableCoorientation_negGradientFlow`: the maps that the flow induces on the
  normal spaces (`Flow.mfderivQuotientEquiv`) carry the coorientation at `z` to the coorientation
  at its image;
* `SymplecticGeometry.stableCoorientation_eq`: the coorientation at `z` is the reading at any time
  from which the orbit of `z` stays in the source of `stableSliceChart g hf hq`.

## Implementation notes

The statement is the case of the negative gradient flow of `Flow.det_mapQ_mfderiv_comp_inverse_pos`
(`SymplecticGeometry.Geometry.Manifold.Flow.TangentCone`), for any jointly `C¹` flow and any
invariant set flattened by a slice chart. That proof follows Tau Ceti's
`TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_family_eq_id`: the maps at the times
between `0` and `s` form a continuous family of invertible maps starting at the identity, so
their determinants keep the sign of the determinant at time `0`. Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.isOrientationPreservingAt_flow` applies that lemma to the flow
of an adapted pseudo-gradient, on the whole tangent space.

The coorientations follow the pattern of Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.stableNormal`
and `TauCeti.IsAdaptedPseudoGradient.stableNormalOrientation`
(`TauCeti.Geometry.Manifold.Morse.Stable.Frame`,
`TauCeti.Geometry.Manifold.Morse.Stable.Orientation.Basic`): the normal space at a point of the
stable set is read in a chart at `q` after flowing the point close to `q`. There the chart is a
Morse chart in which the field is linear, so readings at different times differ by positive
scalars; here the chart is any slice chart, and the readings at different times are compared by
`Flow.det_mapQ_mfderiv_comp_inverse_pos`, in its form for orientations
`Flow.orientation_map_mfderivQuotientEquiv_isSliceChart`.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (coorientations of the stable manifolds).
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
  -- the flow is jointly `C¹`, since `f` is `C²`
  have hΦ := contMDiff_negGradientFlow_uncurry g hf le_rfl (by exact_mod_cast hf)
  have hΦd (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (negGradientFlow g hf t) := hΦ.curry_right
  have hS := Flow.isInvariant_stableSet (negGradientFlow g hf) q
  have hye : y ∈ e.source := by simpa using hsrc 0 left_mem_uIcc
  have hL := Flow.le_comap_mfderiv_comp_inverse_of_isSliceChart hΦd hS he hslice
    L.isClosed_of_finiteDimensional hy hye (hsrc s right_mem_uIcc)
  exact ⟨hL, Flow.det_mapQ_mfderiv_comp_inverse_pos hΦ hS he hslice hy hsrc hL⟩

section Coorientation

/-! ### The coorientations -/

variable (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {q : M}
  (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)

include hq

/-- At a nondegenerate critical point `q`, some chart of the maximal `C¹` atlas at `q` flattens
the stable set of `q` onto a subspace of the model
(`exists_submodule_forall_isSliceChart_stableSet_negGradientFlow`, at the point `q`). -/
theorem exists_isSliceChart_stableSet_negGradientFlow_self :
    ∃ L : Submodule ℝ E, ∃ e : OpenPartialHomeomorph M E, q ∈ e.source ∧
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧
      IsSliceChart e (L : Set E) (Flow.stableSet (negGradientFlow g hf) q) := by
  obtain ⟨L, -, h⟩ := exists_submodule_forall_isSliceChart_stableSet_negGradientFlow g hf hq
  exact ⟨L, h 1 hf q (self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints)⟩

/-- The subspace of the model onto which `stableSliceChart g hf hq` flattens the stable set of
`q`. -/
noncomputable def stableSlice : Submodule ℝ E :=
  (exists_isSliceChart_stableSet_negGradientFlow_self g hf hq).choose

/-- A chart of the maximal `C¹` atlas at the nondegenerate critical point `q` that flattens the
stable set of `q` onto the subspace `stableSlice g hf hq`; it is chosen once and for all, and
the coorientations of the stable set are read in it near `q`. -/
noncomputable def stableSliceChart : OpenPartialHomeomorph M E :=
  (exists_isSliceChart_stableSet_negGradientFlow_self g hf hq).choose_spec.choose

/-- The point `q` lies in the source of `stableSliceChart g hf hq`. -/
theorem mem_stableSliceChart_source : q ∈ (stableSliceChart g hf hq).source :=
  (exists_isSliceChart_stableSet_negGradientFlow_self g hf hq).choose_spec.choose_spec.1

/-- The chart `stableSliceChart g hf hq` belongs to the maximal `C¹` atlas. -/
theorem stableSliceChart_mem_maximalAtlas :
    stableSliceChart g hf hq ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
  (exists_isSliceChart_stableSet_negGradientFlow_self g hf hq).choose_spec.choose_spec.2.1

/-- The chart `stableSliceChart g hf hq` flattens the stable set of `q` onto
`stableSlice g hf hq`. -/
theorem isSliceChart_stableSliceChart :
    IsSliceChart (stableSliceChart g hf hq) (stableSlice g hf hq : Set E)
      (Flow.stableSet (negGradientFlow g hf) q) :=
  (exists_isSliceChart_stableSet_negGradientFlow_self g hf hq).choose_spec.choose_spec.2.2

/-- The normal space of the stable set of `q` at a point `y` of the source of
`stableSliceChart g hf hq`, read in that chart as the quotient of the model by
`stableSlice g hf hq` (`TauCeti.IsSliceChart.mfderivQuotientEquiv`). -/
noncomputable def stableSliceQuotientEquiv {y : M} (hye : y ∈ (stableSliceChart g hf hq).source)
    (hy : y ∈ Flow.stableSet (negGradientFlow g hf) q) :
    (TangentSpace 𝓘(ℝ, E) y ⧸
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) q) y)) ≃ₗ[ℝ]
      E ⧸ stableSlice g hf hq :=
  (isSliceChart_stableSliceChart g hf hq).mfderivQuotientEquiv one_ne_zero
    (stableSliceChart_mem_maximalAtlas g hf hq) (stableSlice g hf hq).isClosed_of_finiteDimensional
    hye hy

/-- The orientation of `E ⧸ stableSlice g hf hq` that an orientation `o` of the unstable tangent
space at `q` induces: `o` is carried to the normal space of the stable set at `q` by
`unstableTangentEquivQuotientStable`, and then read in `stableSliceChart g hf hq`. -/
noncomputable def stableSliceOrientation
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) :
    Orientation ℝ (E ⧸ stableSlice g hf hq) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) :=
  (o.map _ (unstableTangentEquivQuotientStable g hf hq)).map _
    (stableSliceQuotientEquiv g hf hq (mem_stableSliceChart_source g hf hq)
      (self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints))

/-- `stableSliceOrientation g hf hq o` is the image of `o` under
`unstableTangentEquivQuotientStable`, followed by the reading at `q` in the chart. -/
theorem stableSliceOrientation_def
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) :
    stableSliceOrientation g hf hq o =
      (o.map _ (unstableTangentEquivQuotientStable g hf hq)).map _
        (stableSliceQuotientEquiv g hf hq (mem_stableSliceChart_source g hf hq)
          (self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints)) :=
  (rfl)

/-- The equivalence `stableSliceQuotientEquiv g hf hq hye hy` sends the class of `v` to the class
of the image of `v` under the differential of `stableSliceChart g hf hq` at `y`. -/
@[simp]
theorem stableSliceQuotientEquiv_mk {y : M} (hye : y ∈ (stableSliceChart g hf hq).source)
    (hy : y ∈ Flow.stableSet (negGradientFlow g hf) q) (v : TangentSpace 𝓘(ℝ, E) y) :
    stableSliceQuotientEquiv g hf hq hye hy (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (stableSliceChart g hf hq) y v) :=
  TauCeti.IsSliceChart.mfderivQuotientEquiv_mk _ _ _ _ _ _ v

/-- The quotient of the model by `stableSlice g hf hq` has dimension the Morse index of `q`: it is
isomorphic to the normal space of the stable set at `q`, hence to the unstable tangent space. -/
theorem finrank_quotient_stableSlice :
    Module.finrank ℝ (E ⧸ stableSlice g hf hq) = manifoldMorseIndex 𝓘(ℝ, E) f q :=
  ((unstableTangentEquivQuotientStable g hf hq).trans (stableSliceQuotientEquiv g hf hq
    (mem_stableSliceChart_source g hf hq)
      (self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints))).finrank_eq.symm.trans
    (finrank_unstableTangent hq)

variable {g hf} in
/-- The orbit of a point of the stable set of `q` enters the source of `stableSliceChart g hf hq`
and stays there from some time on. -/
theorem exists_forall_le_negGradientFlow_mem_stableSliceChart_source {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) :
    ∃ t, ∀ u, t ≤ u → negGradientFlow g hf u z ∈ (stableSliceChart g hf hq).source :=
  Filter.eventually_atTop.1 ((Flow.mem_stableSet.1 hz).eventually
    ((stableSliceChart g hf hq).open_source.mem_nhds (mem_stableSliceChart_source g hf hq)))

/-- The orientation of the normal space of the stable set of `q` at `z` read at time `s`: the
orientation `stableSliceOrientation g hf hq o` of `E ⧸ stableSlice g hf hq`, pulled back along the
map that the flow at time `s` induces from the normal space at `z` to the one at `w = Φ s z`,
followed by the reading of the latter in `stableSliceChart g hf hq`. -/
noncomputable def stableCoorientationAt
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) (s : ℝ) {w : M}
    (hw : negGradientFlow g hf s z = w) (hws : w ∈ (stableSliceChart g hf hq).source) :
    Orientation ℝ (TangentSpace 𝓘(ℝ, E) z ⧸
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) q) z))
      (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) :=
  (stableSliceOrientation g hf hq o).map _
    ((Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf) one_ne_zero
        (Flow.isInvariant_stableSet _ q) s hw).trans
      (stableSliceQuotientEquiv g hf hq hws (hw ▸ Flow.isInvariant_stableSet _ q s hz))).symm

/-- `stableCoorientationAt g hf hq o hz s hw hws` is the pullback of
`stableSliceOrientation g hf hq o` along the map that the flow at time `s` induces on normal spaces,
followed by the reading in `stableSliceChart g hf hq`. -/
theorem stableCoorientationAt_def
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) (s : ℝ) {w : M}
    (hw : negGradientFlow g hf s z = w) (hws : w ∈ (stableSliceChart g hf hq).source) :
    stableCoorientationAt g hf hq o hz s hw hws =
      (stableSliceOrientation g hf hq o).map _
        ((Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf) one_ne_zero
            (Flow.isInvariant_stableSet _ q) s hw).trans
          (stableSliceQuotientEquiv g hf hq hws (hw ▸ Flow.isInvariant_stableSet _ q s hz))).symm :=
  (rfl)

/-- **The reading at time `s` is the orientation read in the chart.** The map that the flow at
time `s` induces from the normal space at `z` to the one at `w = Φ s z`, followed by the reading of
the latter in `stableSliceChart g hf hq`, carries `stableCoorientationAt g hf hq o hz s` to
`stableSliceOrientation g hf hq o`. -/
theorem map_stableCoorientationAt
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) (s : ℝ) {w : M}
    (hw : negGradientFlow g hf s z = w) (hws : w ∈ (stableSliceChart g hf hq).source) :
    (stableCoorientationAt g hf hq o hz s hw hws).map _
        ((Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf) one_ne_zero
            (Flow.isInvariant_stableSet _ q) s hw).trans
          (stableSliceQuotientEquiv g hf hq hws (hw ▸ Flow.isInvariant_stableSet _ q s hz))) =
      stableSliceOrientation g hf hq o := by
  rw [stableCoorientationAt_def]
  exact Orientation.map_map_symm _ _

/-- The readings at times `s` and `d + s`, `0 ≤ d`, agree when the orbit stays in the source of
the chart after time `s`. -/
private theorem stableCoorientationAt_add
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) {s d : ℝ} (hd : 0 ≤ d) {w w' : M}
    (hw : negGradientFlow g hf s z = w) (hw' : negGradientFlow g hf (d + s) z = w')
    (hs : ∀ u, s ≤ u → negGradientFlow g hf u z ∈ (stableSliceChart g hf hq).source) :
    stableCoorientationAt g hf hq o hz (d + s) hw' (hw' ▸ hs _ (by linarith)) =
      stableCoorientationAt g hf hq o hz s hw (hw ▸ hs s le_rfl) := by
  have hS := Flow.isInvariant_stableSet (negGradientFlow g hf) q
  have hΦd := contMDiff_negGradientFlow_apply g hf le_rfl hf
  have hdw : negGradientFlow g hf d w = w' := by
    rw [← hw, ← hw', Flow.map_add]
  have hwS : w ∈ Flow.stableSet (negGradientFlow g hf) q := hw ▸ hS s hz
  have hsrc (u : ℝ) (hu : u ∈ Set.uIcc 0 d) : negGradientFlow g hf u w ∈
      (stableSliceChart g hf hq).source := by
    rw [Set.uIcc_of_le hd] at hu
    rw [← hw, ← Flow.map_add]
    exact hs _ (by linarith [hu.1])
  have K := Flow.orientation_map_mfderivQuotientEquiv_isSliceChart
    (contMDiff_negGradientFlow_uncurry g hf le_rfl hf) hΦd hS
    (stableSliceChart_mem_maximalAtlas g hf hq) (isSliceChart_stableSliceChart g hf hq) hwS hsrc
    hdw (by rw [Fintype.card_fin, finrank_quotient_stableSlice])
    (stableSliceOrientation g hf hq o)
  simp only [stableCoorientationAt_def]
  rw [Flow.mfderivQuotientEquiv_add _ _ _ hw hdw hw']
  rw [← Orientation.map_symm, ← Orientation.map_symm, Equiv.symm_apply_eq, Orientation.map_symm]
  simp only [Orientation.map_trans, LinearEquiv.trans_symm, Orientation.map_map_symm] at K ⊢
  exact K.symm

/-- The readings at two times `s ≤ r` agree when the orbit stays in the source of the chart after
time `s`. -/
theorem stableCoorientationAt_eq_of_le
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) {s r : ℝ} (hsr : s ≤ r) {w w' : M}
    (hw : negGradientFlow g hf s z = w) (hw' : negGradientFlow g hf r z = w')
    (hs : ∀ u, s ≤ u → negGradientFlow g hf u z ∈ (stableSliceChart g hf hq).source)
    (hws : w ∈ (stableSliceChart g hf hq).source)
    (hws' : w' ∈ (stableSliceChart g hf hq).source) :
    stableCoorientationAt g hf hq o hz r hw' hws' =
      stableCoorientationAt g hf hq o hz s hw hws := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ r = d + s := ⟨r - s, by linarith, by ring⟩
  exact stableCoorientationAt_add g hf hq o hz hd hw hw' hs

/-- **The coorientation of the stable set of a nondegenerate critical point.** Let `q` be a
nondegenerate critical point of `f` and `o` an orientation of the unstable tangent space at `q`.
At a point `z` of the stable set of `q`, this is the orientation of the normal space of the
stable set at `z`, the quotient of the tangent space by the span of the tangent cone of the stable
set, that `o` induces: at `q` it is the image of `o` under `unstableTangentEquivQuotientStable`
(`stableCoorientation_self`), and the maps that the flow induces on the normal spaces carry it
along the orbits (`stableCoorientation_negGradientFlow`). It is read in `stableSliceChart g hf hq`
at a time from which the orbit of `z` stays in the source of that chart; it does not depend on
that time (`stableCoorientation_eq`). -/
noncomputable def stableCoorientation
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) :
    Orientation ℝ (TangentSpace 𝓘(ℝ, E) z ⧸
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) q) z))
      (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) :=
  stableCoorientationAt g hf hq o hz _ rfl
    ((exists_forall_le_negGradientFlow_mem_stableSliceChart_source hq hz).choose_spec _ le_rfl)

/-- **The coorientation is determined by any late enough time.** If the orbit of `z` stays in the
source of `stableSliceChart g hf hq` from time `s` on, then `stableCoorientation g hf hq o hz` is
the reading of `o` at time `s`, `stableCoorientationAt g hf hq o hz s`. -/
theorem stableCoorientation_eq
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) {s : ℝ} {w : M}
    (hw : negGradientFlow g hf s z = w)
    (hs : ∀ u, s ≤ u → negGradientFlow g hf u z ∈ (stableSliceChart g hf hq).source) :
    stableCoorientation g hf hq o hz =
      stableCoorientationAt g hf hq o hz s hw (hw ▸ hs s le_rfl) := by
  set t := (exists_forall_le_negGradientFlow_mem_stableSliceChart_source hq hz).choose
  have ht := (exists_forall_le_negGradientFlow_mem_stableSliceChart_source hq hz).choose_spec
  rw [stableCoorientation, ← stableCoorientationAt_eq_of_le g hf hq o hz (le_max_left t s) rfl rfl
      ht _ (ht _ (le_max_left t s)),
    ← stableCoorientationAt_eq_of_le g hf hq o hz (le_max_right t s) hw rfl hs]

/-- **At `q` the coorientation is the given orientation**, carried to the normal space of the
stable set at `q` by `unstableTangentEquivQuotientStable`, the restriction to the unstable tangent
space of the quotient map. -/
theorem stableCoorientation_self
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) :
    stableCoorientation g hf hq o (self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints) =
      o.map _ (unstableTangentEquivQuotientStable g hf hq) := by
  have hfix := negGradientFlow_eq_self g hf hq.mem_criticalPoints
  rw [stableCoorientation_eq g hf hq o _ (hfix 0) fun u _ ↦ by
    rw [hfix u]; exact mem_stableSliceChart_source g hf hq]
  simp only [stableCoorientationAt_def, stableSliceOrientation_def, Flow.mfderivQuotientEquiv_zero,
    LinearEquiv.refl_trans]
  exact Orientation.map_symm_map _ _

/-- **Reversing the orientation reverses the coorientation.** -/
@[simp]
theorem stableCoorientation_neg
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) :
    stableCoorientation g hf hq (-o) hz = -stableCoorientation g hf hq o hz := by
  obtain ⟨T, hT⟩ := exists_forall_le_negGradientFlow_mem_stableSliceChart_source hq hz
  rw [stableCoorientation_eq g hf hq (-o) hz rfl hT, stableCoorientation_eq g hf hq o hz rfl hT,
    stableCoorientationAt_def, stableCoorientationAt_def, stableSliceOrientation_def,
    stableSliceOrientation_def, Orientation.map_neg]
  exact (congrArg _ (Orientation.map_neg _ _)).trans (Orientation.map_neg _ _)

/-- **The flow carries the coorientation along its orbits.** The map that the time-`t` map of the
negative gradient flow induces from the normal space of the stable set of `q` at `z` to the one at
its image (`Flow.mfderivQuotientEquiv`) carries the coorientation at `z` to the coorientation at
the image. -/
theorem stableCoorientation_negGradientFlow
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) (t : ℝ) :
    (stableCoorientation g hf hq o hz).map _
        (Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf) one_ne_zero
          (Flow.isInvariant_stableSet _ q) t rfl) =
      stableCoorientation g hf hq o (Flow.isInvariant_stableSet _ q t hz) := by
  obtain ⟨T, hT⟩ := exists_forall_le_negGradientFlow_mem_stableSliceChart_source hq hz
  have hw : negGradientFlow g hf (T - t) (negGradientFlow g hf t z) =
      negGradientFlow g hf (T - t + t) z := (Flow.map_add _ _ _ _).symm
  rw [stableCoorientation_eq g hf hq o hz rfl (s := T - t + t) fun u hu ↦ hT u (by linarith),
    stableCoorientation_eq g hf hq o _ hw fun u hu ↦ by
      rw [← Flow.map_add]; exact hT _ (by linarith)]
  simp only [stableCoorientationAt_def]
  rw [Flow.mfderivQuotientEquiv_add _ _ _ rfl hw rfl]
  simp only [LinearEquiv.trans_symm, Orientation.map_trans, Orientation.map_map_symm]

end Coorientation

end SymplecticGeometry

end
