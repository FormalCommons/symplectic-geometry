/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Flow.TangentCone
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.OrientationLine
public import SymplecticGeometry.Topology.OpenPartialHomeomorph.SourceRestrict
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.LinearAlgebra.Orientation.Basic
import SymplecticGeometry.Dynamics.Flow.Stable
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.MapQ

/-!
# Coorientations of the stable sets of a negative gradient flow

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, `f` a `C²` function and `q` a point of `M`. The stable set of `q`
under the negative gradient flow `SymplecticGeometry.negGradientFlow g hf` is invariant under the
flow, and near each of its points it is flattened onto a subspace `L` of `E` by a chart of the
maximal atlas when `q` is a nondegenerate critical point
(`SymplecticGeometry.exists_submodule_forall_isSliceChart_stableSet_negGradientFlow`). The
normal space of the stable set at a point is then read in such a chart as `E ⧸ L`.

The flow preserves the orientations of `E ⧸ L` so read, as long as the orbit stays in the source
of the chart (`Flow.orientation_map_mfderivQuotientEquiv_isSliceChart`). This file builds from
it the coorientations of the stable set: for an orientation `o` of the unstable tangent space at
a nondegenerate critical point `q`, an orientation of the normal space of the stable set of `q`
at each of its points. No assumption is made on `g` near `q`.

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
  `z`, the reading at a time from which the orbit of `z` stays in the source of the chart;
* `SymplecticGeometry.unstableTangentEquivQuotientOfIsSliceChart hq he hslice hqe`: for a slice
  chart `e` of the stable set onto `L` whose source contains `q`, the linear equivalence from the
  unstable tangent space at `q` onto `E ⧸ L` through the normal space of the stable set at `q`,
  read in `e`;
* `SymplecticGeometry.unstableTangentEquivQuotientRange hq he hρ hS hqe hq0`: for a chart `e` at
  `q` that reads the stable set as `range P` on a ball, the linear equivalence from the unstable
  tangent space at `q` onto `E ⧸ range P` through the normal space of the stable set at `q`, read
  in `e` restricted to the ball, the instance of `unstableTangentEquivQuotientOfIsSliceChart` for
  that chart.

## Main results

* `SymplecticGeometry.finrank_quotient_of_isSliceChart_stableSet`: for a slice chart of the
  stable set of `q` onto `L` whose source meets the stable set, `E ⧸ L` has dimension the Morse
  index of `q`;
* `SymplecticGeometry.exists_eventually_forall_le_negGradientFlow_mem_stableSliceChart_source`:
  one flow time brings the orbits of all points of the stable set close to a given one into the
  source of `stableSliceChart g hf hq`, where they then stay;
* `SymplecticGeometry.stableCoorientation_self`: at `q`, the coorientation is the image of `o`
  under `SymplecticGeometry.unstableTangentEquivQuotientStable`;
* `SymplecticGeometry.stableCoorientation_neg`: reversing `o` reverses the coorientation;
* `SymplecticGeometry.stableCoorientation_positiveOrientation_of_isEmpty`: when `ind q = 0`,
  the positive orientation gives the positive coorientation;
* `SymplecticGeometry.stableCoorientation_negGradientFlow`: the maps that the flow induces on the
  normal spaces (`Flow.mfderivQuotientEquiv`) carry the coorientation at `z` to the coorientation
  at its image;
* `SymplecticGeometry.stableCoorientation_eq`: the coorientation at `z` is the reading at any time
  from which the orbit of `z` stays in the source of `stableSliceChart g hf hq`;
* `SymplecticGeometry.eventually_map_stableCoorientation_eq`: read in any slice chart of the
  maximal `C¹` atlas, through `TauCeti.IsSliceChart.mfderivQuotientEquiv`, the coorientation is
  constant near each point of the stable set;
* `SymplecticGeometry.map_stableCoorientation_eq_of_forall_mem_source`: read in a slice chart
  whose source contains `q`, the coorientation at a point whose forward orbit stays in that source
  is the image of `o` read in the chart at `q`;
* `SymplecticGeometry.map_stableCoorientation_eq_of_forall_norm_lt`: the same for a chart that
  reads the stable set as `range P` on a ball, as a box chart does, restricted to the open ball
  (`TauCeti.isSliceChart_restr_ball_range`), at the points of the local stable disc whose
  forward orbits stay in that ball.

## Implementation notes

A single flow time for the points of the stable set near a given one comes from continuity of the
flow (`Flow.exists_eventually_forall_le_mem_of_eventually`), once the points of the stable set
near `q` have forward orbits in the source of the chart
(`SymplecticGeometry.eventually_forall_negGradientFlow_mem_of_mem_stableSet`).

The comparison of readings rests on `Flow.det_mapQ_mfderiv_comp_inverse_pos`
(`SymplecticGeometry.Geometry.Manifold.Flow.TangentCone`), for any jointly `C¹` flow and any
invariant set flattened by a slice chart, applied here to the negative gradient flow, which is
jointly `C¹` since `f` is `C²`. That proof follows Tau Ceti's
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

For the local constancy in a slice chart `e` at `z₀`, one time `s` serves all points `z` of the
stable set near `z₀`. The coorientation at `z`, read in `e`, is then
`stableSliceOrientation g hf hq o` pulled back along the map `E ⧸ L → E ⧸ stableSlice g hf hq`
induced by the differential of `stableSliceChart g hf hq ∘ φ s`, read in `e` at `z`; that
differential depends continuously on `z`
(`ContMDiffAt.continuousAt_mfderiv_comp_inverse_mfderiv_chart`). Composed with the inverse of its
value at `z₀`, it gives endomorphisms of `E` that preserve `L` and tend to the identity, so the
induced endomorphisms of `E ⧸ L` have positive determinant near `z₀`
(`Filter.Tendsto.eventually_det_mapQ_pos`). This is the stable counterpart of
`SymplecticGeometry.exists_trivialization_span_mtangentConeAt_unstableSet`, which reads the
orientations of the unstable manifolds through a chart at the critical point after one flow time
in the same way.

The reading in a slice chart `e` at `q` at a point `z` whose forward orbit stays in the source of
`e` does not change along the orbit (`Flow.orientation_map_mfderivQuotientEquiv_isSliceChart`,
with `stableCoorientation_negGradientFlow`), and the orbit tends to `q`, near which the reading
is the one at `q` (`SymplecticGeometry.eventually_map_stableCoorientation_eq`).

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (coorientations of the stable manifolds).
* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2
  (local stable manifolds of hyperbolic singularities).
-/

public section

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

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

variable {g hf} in
/-- **The reading of the unstable tangent space in a slice chart at the critical point.** Let `e`
be a chart of the maximal `C¹` atlas that flattens the stable set of `q` onto a subspace `L` of `E`
and whose source contains `q`. This is the linear equivalence from `unstableTangent g hf q` onto
`E ⧸ L` through the normal space of the stable set at `q` (`unstableTangentEquivQuotientStable`),
read in `e` (`TauCeti.IsSliceChart.mfderivQuotientEquiv`). It sends `v` to the class of the
differential of `e` at `q` on `v` (`unstableTangentEquivQuotientOfIsSliceChart_apply`). -/
noncomputable def unstableTangentEquivQuotientOfIsSliceChart {L : Submodule ℝ E}
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hslice : IsSliceChart e (L : Set E) (Flow.stableSet (negGradientFlow g hf) q))
    (hqe : q ∈ e.source) :
    unstableTangent g hf q ≃ₗ[ℝ] E ⧸ L :=
  (unstableTangentEquivQuotientStable g hf hq).trans
    (hslice.mfderivQuotientEquiv one_ne_zero he L.isClosed_of_finiteDimensional hqe
      (self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints))

variable {g hf} in
/-- `unstableTangentEquivQuotientOfIsSliceChart` is `unstableTangentEquivQuotientStable` followed
by the reading of the normal space at `q` in the slice chart. -/
theorem unstableTangentEquivQuotientOfIsSliceChart_def {L : Submodule ℝ E}
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hslice : IsSliceChart e (L : Set E) (Flow.stableSet (negGradientFlow g hf) q))
    (hqe : q ∈ e.source) :
    unstableTangentEquivQuotientOfIsSliceChart hq he hslice hqe =
      (unstableTangentEquivQuotientStable g hf hq).trans
        (hslice.mfderivQuotientEquiv one_ne_zero he L.isClosed_of_finiteDimensional hqe
          (self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints)) :=
  (rfl)

variable {g hf} in
/-- `unstableTangentEquivQuotientOfIsSliceChart` sends a vector `v` of the unstable tangent space
at `q` to the class in `E ⧸ L` of the differential of `e` at `q` on `v`. -/
@[simp]
theorem unstableTangentEquivQuotientOfIsSliceChart_apply {L : Submodule ℝ E}
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hslice : IsSliceChart e (L : Set E) (Flow.stableSet (negGradientFlow g hf) q))
    (hqe : q ∈ e.source) (v : unstableTangent g hf q) :
    unstableTangentEquivQuotientOfIsSliceChart hq he hslice hqe v =
      Submodule.Quotient.mk (M := E)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q (v : TangentSpace 𝓘(ℝ, E) q)) := by
  rw [unstableTangentEquivQuotientOfIsSliceChart_def]
  -- The class that `unstableTangentEquivQuotientStable_apply` gives is one of the tangent space at
  -- `q`, the same type as `E` by definition; `rw` cannot see through this, `congrArg` can.
  exact (congrArg _ (unstableTangentEquivQuotientStable_apply g hf hq v)).trans
    (hslice.mfderivQuotientEquiv_mk one_ne_zero he L.isClosed_of_finiteDimensional hqe
      (self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints) _)

/-- The orientation of `E ⧸ stableSlice g hf hq` that an orientation `o` of the unstable tangent
space at `q` induces: `o` is carried to the normal space of the stable set at `q` by
`unstableTangentEquivQuotientStable`, and then read in `stableSliceChart g hf hq`
(`unstableTangentEquivQuotientOfIsSliceChart`). -/
noncomputable def stableSliceOrientation
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) :
    Orientation ℝ (E ⧸ stableSlice g hf hq) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) :=
  o.map _ (unstableTangentEquivQuotientOfIsSliceChart hq (stableSliceChart_mem_maximalAtlas g hf hq)
    (isSliceChart_stableSliceChart g hf hq) (mem_stableSliceChart_source g hf hq))

/-- `stableSliceOrientation g hf hq o` is the image of `o` under the reading
`unstableTangentEquivQuotientOfIsSliceChart` of the unstable tangent space in
`stableSliceChart g hf hq`. -/
theorem stableSliceOrientation_def
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) :
    stableSliceOrientation g hf hq o =
      o.map _ (unstableTangentEquivQuotientOfIsSliceChart hq
        (stableSliceChart_mem_maximalAtlas g hf hq) (isSliceChart_stableSliceChart g hf hq)
        (mem_stableSliceChart_source g hf hq)) :=
  (rfl)

/-- Read in `stableSliceChart g hf hq`, `unstableTangentEquivQuotientOfIsSliceChart` is
`unstableTangentEquivQuotientStable` followed by `stableSliceQuotientEquiv g hf hq` at `q`. -/
theorem unstableTangentEquivQuotientOfIsSliceChart_stableSliceChart :
    unstableTangentEquivQuotientOfIsSliceChart hq (stableSliceChart_mem_maximalAtlas g hf hq)
        (isSliceChart_stableSliceChart g hf hq) (mem_stableSliceChart_source g hf hq) =
      (unstableTangentEquivQuotientStable g hf hq).trans
        (stableSliceQuotientEquiv g hf hq (mem_stableSliceChart_source g hf hq)
          (self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints)) :=
  (rfl)

/-- `stableSliceOrientation g hf hq o` is obtained from `o` in two steps: its image under
`unstableTangentEquivQuotientStable`, then the image of that under `stableSliceQuotientEquiv` at
`q`. -/
theorem stableSliceOrientation_eq_map_map
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) :
    stableSliceOrientation g hf hq o =
      (o.map _ (unstableTangentEquivQuotientStable g hf hq)).map _
        (stableSliceQuotientEquiv g hf hq (mem_stableSliceChart_source g hf hq)
          (self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints)) := by
  rw [stableSliceOrientation_def, unstableTangentEquivQuotientOfIsSliceChart_stableSliceChart]
  exact Orientation.map_trans _ _ o

/-- The equivalence `stableSliceQuotientEquiv g hf hq hye hy` sends the class of `v` to the class
of the image of `v` under the differential of `stableSliceChart g hf hq` at `y`. -/
@[simp]
theorem stableSliceQuotientEquiv_mk {y : M} (hye : y ∈ (stableSliceChart g hf hq).source)
    (hy : y ∈ Flow.stableSet (negGradientFlow g hf) q) (v : TangentSpace 𝓘(ℝ, E) y) :
    stableSliceQuotientEquiv g hf hq hye hy (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (stableSliceChart g hf hq) y v) :=
  TauCeti.IsSliceChart.mfderivQuotientEquiv_mk _ _ _ _ _ _ v

/-- **The flow followed by the reading in the chart, read in a slice chart.** Let `e` be a chart of
the maximal `C¹` atlas that flattens the stable set of `q` onto `L`, and `z` a point of the
stable set in its source whose image `Φ s z` lies in the source of `stableSliceChart g hf hq`.
Identify the normal space at `z` with `E ⧸ L` through `e`, follow the map that the flow at time
`s` induces on normal spaces, and read the result in `stableSliceChart g hf hq`. This sends the
class of `v` to the class of the image of `v` under the differential of
`stableSliceChart g hf hq ∘ Φ s` at `z`, read in `e`. -/
theorem stableSliceQuotientEquiv_mfderivQuotientEquiv_isSliceChart_symm_mk {L : Submodule ℝ E}
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hslice : IsSliceChart e (L : Set E) (Flow.stableSet (negGradientFlow g hf) q)) {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) (hze : z ∈ e.source) (s : ℝ)
    (hsz : negGradientFlow g hf s z ∈ (stableSliceChart g hf hq).source) (v : E) :
    stableSliceQuotientEquiv g hf hq hsz (Flow.isInvariant_stableSet _ q s hz)
        (Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf) one_ne_zero
          (Flow.isInvariant_stableSet _ q) s rfl
          ((hslice.mfderivQuotientEquiv one_ne_zero he L.isClosed_of_finiteDimensional hze hz).symm
            (Submodule.Quotient.mk v))) =
      Submodule.Quotient.mk
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (stableSliceChart g hf hq ∘ negGradientFlow g hf s) z ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z).inverse) v) := by
  rw [TauCeti.IsSliceChart.mfderivQuotientEquiv_symm_mk]
  -- the class is that of a vector of the tangent space at `z`, which `rw` does not see as `E`
  refine (congrArg _ (Flow.mfderivQuotientEquiv_mk _ _ _ _ _ _)).trans <|
    (stableSliceQuotientEquiv_mk g hf hq hsz _ _).trans ?_
  rw [mfderiv_comp z
      (mdifferentiableAt_of_mem_maximalAtlas (stableSliceChart_mem_maximalAtlas g hf hq) hsz)
      ((contMDiff_negGradientFlow_apply g hf le_rfl hf s).mdifferentiableAt one_ne_zero)]
  -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as `E`
  rfl

/-- The quotient of the model by `stableSlice g hf hq` has dimension the Morse index of `q`: it is
isomorphic to the normal space of the stable set at `q`, hence to the unstable tangent space. -/
theorem finrank_quotient_stableSlice :
    Module.finrank ℝ (E ⧸ stableSlice g hf hq) = manifoldMorseIndex 𝓘(ℝ, E) f q :=
  (unstableTangentEquivQuotientOfIsSliceChart hq (stableSliceChart_mem_maximalAtlas g hf hq)
    (isSliceChart_stableSliceChart g hf hq)
      (mem_stableSliceChart_source g hf hq)).finrank_eq.symm.trans (finrank_unstableTangent hq)

variable {g hf} in
/-- For a chart `e` of the maximal `C¹` atlas that flattens the stable set of `q` onto `L`,
and a point `z` of the stable set in its source, the quotient of the model by `L` has dimension
the Morse index of `q`: through `e` it is isomorphic to the normal space of the stable set at
`z`. -/
theorem finrank_quotient_of_isSliceChart_stableSet {L : Submodule ℝ E}
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hslice : IsSliceChart e (L : Set E) (Flow.stableSet (negGradientFlow g hf) q)) {z : M}
    (hze : z ∈ e.source) (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) :
    Module.finrank ℝ (E ⧸ L) = manifoldMorseIndex 𝓘(ℝ, E) f q :=
  (hslice.mfderivQuotientEquiv one_ne_zero he L.isClosed_of_finiteDimensional hze
    hz).finrank_eq.symm.trans
      (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz)

variable {g hf} in
/-- The orbit of a point of the stable set of `q` enters the source of `stableSliceChart g hf hq`
and stays there from some time on. -/
theorem exists_forall_le_negGradientFlow_mem_stableSliceChart_source {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) :
    ∃ t, ∀ u, t ≤ u → negGradientFlow g hf u z ∈ (stableSliceChart g hf hq).source :=
  Filter.eventually_atTop.1 ((Flow.mem_stableSet.1 hz).eventually
    ((stableSliceChart g hf hq).open_source.mem_nhds (mem_stableSliceChart_source g hf hq)))

variable {g hf} in
/-- **One flow time brings the points of the stable set near a given one into the slice chart.**
For a point `z₀` of the stable set of `q`, there is a time `s` such that the orbit of every point
of the stable set close enough to `z₀` lies in the source of `stableSliceChart g hf hq` from time
`s` on. This is the uniform version of
`exists_forall_le_negGradientFlow_mem_stableSliceChart_source`. -/
theorem exists_eventually_forall_le_negGradientFlow_mem_stableSliceChart_source {z₀ : M}
    (hz₀ : z₀ ∈ Flow.stableSet (negGradientFlow g hf) q) :
    ∃ s, ∀ᶠ z in 𝓝 z₀, z ∈ Flow.stableSet (negGradientFlow g hf) q →
      ∀ u, s ≤ u → negGradientFlow g hf u z ∈ (stableSliceChart g hf hq).source :=
  Flow.exists_eventually_forall_le_mem_of_eventually
    (eventually_forall_negGradientFlow_mem_of_mem_stableSet g hf hq.mem_criticalPoints
      hq.eventually_notMem_criticalPoints
      ((stableSliceChart g hf hq).open_source.mem_nhds (mem_stableSliceChart_source g hf hq)))
    hz₀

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
  simp only [stableCoorientationAt_def, stableSliceOrientation_eq_map_map,
    Flow.mfderivQuotientEquiv_zero, LinearEquiv.refl_trans]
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
  exact Orientation.map_neg _ _

/-- **In index zero, the positive orientation gives the positive coorientation.** -/
theorem stableCoorientation_positiveOrientation_of_isEmpty
    [IsEmpty (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))] {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) :
    stableCoorientation g hf hq positiveOrientation hz = positiveOrientation := by
  obtain ⟨T, hT⟩ := exists_forall_le_negGradientFlow_mem_stableSliceChart_source hq hz
  rw [stableCoorientation_eq g hf hq _ hz rfl hT, stableCoorientationAt_def,
    stableSliceOrientation_def, Orientation.map_positiveOrientation_of_isEmpty,
    Orientation.map_positiveOrientation_of_isEmpty]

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

variable {g hf} in
/-- **The coorientation of the stable set is locally constant in a slice chart.** Let `z₀` be a
point of the stable set `W^s(q)` and `e` a chart of the maximal `C¹` atlas at `z₀` that flattens
`W^s(q)` onto a subspace `L` of `E`. At the points `z` of `W^s(q)` in the source of `e`, the
differential of `e` identifies the normal space of `W^s(q)` with `E ⧸ L`
(`TauCeti.IsSliceChart.mfderivQuotientEquiv`). For `z` close enough to `z₀`, the image of the
coorientation `stableCoorientation g hf hq o` at `z` under this identification is its image at
`z₀`. -/
theorem eventually_map_stableCoorientation_eq
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    {z₀ : M} (hz₀ : z₀ ∈ Flow.stableSet (negGradientFlow g hf) q) {L : Submodule ℝ E}
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hslice : IsSliceChart e (L : Set E) (Flow.stableSet (negGradientFlow g hf) q))
    (hz₀e : z₀ ∈ e.source) :
    ∀ᶠ z in 𝓝 z₀, ∀ (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) (hze : z ∈ e.source),
      (stableCoorientation g hf hq o hz).map _
          (hslice.mfderivQuotientEquiv one_ne_zero he L.isClosed_of_finiteDimensional hze hz) =
        (stableCoorientation g hf hq o hz₀).map _
          (hslice.mfderivQuotientEquiv one_ne_zero he L.isClosed_of_finiteDimensional hz₀e
            hz₀) := by
  set φ := negGradientFlow g hf
  set C := stableSliceChart g hf hq
  set S := Flow.stableSet φ q
  have hS := Flow.isInvariant_stableSet φ q
  have hφ (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (φ t) :=
    contMDiff_negGradientFlow_apply g hf le_rfl hf t
  have hC := stableSliceChart_mem_maximalAtlas g hf hq
  obtain ⟨s, hs⟩ := exists_eventually_forall_le_negGradientFlow_mem_stableSliceChart_source hq hz₀
  have hs₀ : φ s z₀ ∈ C.source := hs.self_of_nhds hz₀ s le_rfl
  -- The derivative of `C ∘ φ s`, read in `e`.
  let G : M → E →L[ℝ] E := fun z ↦
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (C ∘ φ s) z ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z).inverse
  have hGc : ContinuousAt G z₀ :=
    ((contMDiffAt_of_mem_maximalAtlas hC hs₀).comp _
      (hφ s).contMDiffAt).continuousAt_mfderiv_comp_inverse_mfderiv_chart he hz₀e
  -- The map `E ⧸ L → E ⧸ stableSlice g hf hq` through the normal space at `z`.
  let B : ∀ z (hz : z ∈ S), φ s z ∈ C.source → _ := fun z hz hsz ↦
    (Flow.mfderivQuotientEquiv S hφ one_ne_zero hS s (y := z) rfl).trans
      (stableSliceQuotientEquiv g hf hq hsz (hS s hz))
  let A : ∀ z (hz : z ∈ S) (hze : z ∈ e.source), _ := fun z hz hze ↦
    hslice.mfderivQuotientEquiv one_ne_zero he L.isClosed_of_finiteDimensional hze hz
  have hQ (z : M) (hz : z ∈ S) (hze : z ∈ e.source) (hsz : φ s z ∈ C.source) (v : E) :
      ((A z hz hze).symm.trans (B z hz hsz)) (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk (G z v) :=
    stableSliceQuotientEquiv_mfderivQuotientEquiv_isSliceChart_symm_mk g hf hq he hslice hz hze s
      hsz v
  have hGinv : (G z₀).IsInvertible :=
    (isInvertible_mfderiv_comp (isInvertible_mfderiv_chart hC hs₀)
      ((φ.isLocalDiffeomorphAt hφ s z₀).isInvertible_mfderiv one_ne_zero)).comp
        (isInvertible_mfderiv_chart he hz₀e).inverse
  -- The endomorphisms of `E` that compare the readings at `z` and at `z₀`.
  let D : M → E →L[ℝ] E := fun z ↦ (G z₀).inverse ∘L G z
  have hD : Tendsto D (𝓝[S ∩ e.source] z₀) (𝓝 (ContinuousLinearMap.id ℝ E)) := by
    have h := (continuousAt_const (y := (G z₀).inverse)).clm_comp hGc
    rw [ContinuousAt, hGinv.inverse_comp_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hDQ (z : M) (hz : z ∈ S) (hze : z ∈ e.source) (hsz : φ s z ∈ C.source) (v : E) :
      Submodule.Quotient.mk (p := L) (D z v) =
        ((A z hz hze).symm.trans (B z hz hsz)).trans
          ((A z₀ hz₀ hz₀e).symm.trans (B z₀ hz₀ hs₀)).symm (Submodule.Quotient.mk v) := by
    rw [LinearEquiv.trans_apply, LinearEquiv.eq_symm_apply, hQ, hQ]
    simp only [D, ContinuousLinearMap.comp_apply, hGinv.self_apply_inverse]
  have hpos := hD.eventually_det_mapQ_pos (L := L) <| by
    filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with z hsz ⟨hz, hze⟩ v hv
    rw [Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero, ContinuousLinearMap.coe_coe,
      hDQ z hz hze (hsz hz s le_rfl), (Submodule.Quotient.mk_eq_zero L).2 hv, map_zero]
  have hcard : Fintype.card (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) =
      Module.finrank ℝ (E ⧸ L) := by
    rw [Fintype.card_fin, ← finrank_quotient_stableSlice g hf hq,
      ((A z₀ hz₀ hz₀e).symm.trans (B z₀ hz₀ hs₀)).finrank_eq]
  filter_upwards [eventually_nhdsWithin_iff.1 hpos, hs] with z hp hsz hz hze
  obtain ⟨h, hdet⟩ := hp ⟨hz, hze⟩
  set T := (A z hz hze).symm.trans (B z hz (hsz hz s le_rfl))
  set T₀ := (A z₀ hz₀ hz₀e).symm.trans (B z₀ hz₀ hs₀)
  set ωq := stableSliceOrientation g hf hq o
  have hdet' : 0 < LinearMap.det (T.trans T₀.symm : (E ⧸ L) →ₗ[ℝ] E ⧸ L) := by
    convert hdet using 2
    ext v
    exact (hDQ z hz hze (hsz hz s le_rfl) v).symm
  have hfix := (Orientation.map_eq_iff_det_pos (ωq.map _ T₀.symm) _ hcard).2 hdet'
  have key : ωq.map _ T.symm = ωq.map _ T₀.symm := by
    rw [Orientation.map_trans] at hfix
    have := congrArg (Orientation.map _ T₀) hfix
    rw [Orientation.map_map_symm, Orientation.map_map_symm] at this
    conv_lhs => rw [← this]
    exact Orientation.map_symm_map _ _
  rw [stableCoorientation_eq g hf hq o hz rfl (hsz hz),
    stableCoorientation_eq g hf hq o hz₀ rfl (hs.self_of_nhds hz₀), stableCoorientationAt_def,
    stableCoorientationAt_def, ← Orientation.map_trans, ← Orientation.map_trans]
  simp only [T, T₀, A, B, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    Orientation.map_trans] at key ⊢
  exact key

variable {g hf} in
/-- **The reading of the coorientation in a slice chart at the critical point.** Let `e` be a
chart of the maximal `C¹` atlas that flattens the stable set `W^s(q)` onto a subspace `L` of `E`
and whose source contains `q`, and `z` a point of `W^s(q)` whose forward orbit stays in the source
of `e`. Read in `e` through `TauCeti.IsSliceChart.mfderivQuotientEquiv`, the coorientation
`stableCoorientation g hf hq o` at `z` is the image of `o` under the reading
`unstableTangentEquivQuotientOfIsSliceChart` of the unstable tangent space in `e` at `q`: the image
of `o` under the differential of `e` at `q`, restricted to the unstable tangent space and followed
by the quotient map onto `E ⧸ L`. -/
theorem map_stableCoorientation_eq_of_forall_mem_source
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    {L : Submodule ℝ E} {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hslice : IsSliceChart e (L : Set E) (Flow.stableSet (negGradientFlow g hf) q))
    (hqe : q ∈ e.source) {z : M} (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q)
    (hze : ∀ t, 0 ≤ t → negGradientFlow g hf t z ∈ e.source) :
    (stableCoorientation g hf hq o hz).map _
        (hslice.mfderivQuotientEquiv one_ne_zero he L.isClosed_of_finiteDimensional
          (by simpa using hze 0 le_rfl) hz) =
      o.map _ (unstableTangentEquivQuotientOfIsSliceChart hq he hslice hqe) := by
  have hS := Flow.isInvariant_stableSet (negGradientFlow g hf) q
  have hq' := self_mem_stableSet_negGradientFlow g hf hq.mem_criticalPoints
  have hz0 : z ∈ e.source := by simpa using hze 0 le_rfl
  have hcard : Fintype.card (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) =
      Module.finrank ℝ (E ⧸ L) := by
    rw [Fintype.card_fin, ← finrank_unstableTangent hq]
    exact (unstableTangentEquivQuotientOfIsSliceChart hq he hslice hqe).finrank_eq
  -- The reading in `e` is the same at every point of the forward orbit of `z`.
  have hconst (t : ℝ) (ht : 0 ≤ t) :
      (stableCoorientation g hf hq o (hS t hz)).map _
          (hslice.mfderivQuotientEquiv one_ne_zero he L.isClosed_of_finiteDimensional
            (hze t ht) (hS t hz)) =
        (stableCoorientation g hf hq o hz).map _
          (hslice.mfderivQuotientEquiv one_ne_zero he L.isClosed_of_finiteDimensional hz0
            hz) := by
    have K := Flow.orientation_map_mfderivQuotientEquiv_isSliceChart
      (contMDiff_negGradientFlow_uncurry g hf le_rfl hf)
      (contMDiff_negGradientFlow_apply g hf le_rfl hf) hS he hslice hz
      (fun u hu ↦ hze u (by rw [Set.uIcc_of_le ht] at hu; exact hu.1)) rfl hcard
      ((stableCoorientation g hf hq o hz).map _
        (hslice.mfderivQuotientEquiv one_ne_zero he L.isClosed_of_finiteDimensional hz0 hz))
    rw [← stableCoorientation_negGradientFlow g hf hq o hz t, ← Orientation.map_trans]
    conv_rhs => rw [← K]
    rw [← Orientation.map_trans]
    congr 1
    ext v
    simp
  -- Near `q`, the reading is the one at `q`, where the coorientation is the image of `o`.
  obtain ⟨t, htq, ht⟩ := (((Flow.mem_stableSet.1 hz).eventually
    (eventually_map_stableCoorientation_eq hq o hq' he hslice hqe)).and
      (eventually_ge_atTop 0)).exists
  rw [← hconst t ht, htq (hS t hz) (hze t ht), stableCoorientation_self,
    unstableTangentEquivQuotientOfIsSliceChart_def]
  -- The two maps of quotients have the tangent space at `q` and `E` as domains, the same type by
  -- definition; `rw [Orientation.map_trans]` cannot see through this, `Eq.symm` can.
  exact (Orientation.map_trans _ _ o).symm

variable {g hf} in
/-- **The reading of the unstable tangent space in a chart that flattens the stable set on a
ball.** Let `e` be a chart of the maximal `C¹` atlas at `q` with `e q = 0`, and `P`, `ρ > 0` such
that a point `w` of the closed ball of radius `ρ` is read from `W^s(q)` exactly when
`w ∈ range P`. This is the linear equivalence from `unstableTangent g hf q` onto `E ⧸ range P`
through the normal space of `W^s(q)` at `q` (`unstableTangentEquivQuotientStable`), read in `e`
restricted to the open ball of radius `ρ`, a slice chart of `W^s(q)` onto `range P`
(`TauCeti.isSliceChart_restr_ball_range`): the instance of
`unstableTangentEquivQuotientOfIsSliceChart` for that chart. It sends
`v` to the class of the differential of `e` at `q` on `v`
(`unstableTangentEquivQuotientRange_apply`). -/
noncomputable def unstableTangentEquivQuotientRange
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    {P : E →L[ℝ] E} {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (e.symm w ∈ Flow.stableSet (negGradientFlow g hf) q ↔ w ∈ range P))
    (hqe : q ∈ e.source) (hq0 : e q = 0) :
    unstableTangent g hf q ≃ₗ[ℝ] E ⧸ LinearMap.range (P : E →ₗ[ℝ] E) :=
  unstableTangentEquivQuotientOfIsSliceChart hq
    (restr_mem_maximalAtlas _ he (e.isOpen_inter_preimage isOpen_ball))
    (isSliceChart_restr_ball_range fun w hw ↦ hS w (ball_subset_closedBall hw))
    ((e.mem_restr_inter_preimage_source isOpen_ball).2 ⟨hqe, by rw [hq0]; exact mem_ball_self hρ⟩)

variable {g hf} in
/-- `unstableTangentEquivQuotientRange` is `unstableTangentEquivQuotientOfIsSliceChart` for `e`
restricted to the open ball. -/
theorem unstableTangentEquivQuotientRange_def
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    {P : E →L[ℝ] E} {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (e.symm w ∈ Flow.stableSet (negGradientFlow g hf) q ↔ w ∈ range P))
    (hqe : q ∈ e.source) (hq0 : e q = 0) :
    unstableTangentEquivQuotientRange hq he hρ hS hqe hq0 =
      unstableTangentEquivQuotientOfIsSliceChart hq
        (restr_mem_maximalAtlas _ he (e.isOpen_inter_preimage isOpen_ball))
        (isSliceChart_restr_ball_range fun w hw ↦ hS w (ball_subset_closedBall hw))
        ((e.mem_restr_inter_preimage_source isOpen_ball).2
          ⟨hqe, by rw [hq0]; exact mem_ball_self hρ⟩) :=
  (rfl)

variable {g hf} in
/-- `unstableTangentEquivQuotientRange` sends a vector `v` of the unstable tangent space at `q` to
the class in `E ⧸ range P` of the differential of `e` at `q` on `v`. -/
@[simp]
theorem unstableTangentEquivQuotientRange_apply
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    {P : E →L[ℝ] E} {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (e.symm w ∈ Flow.stableSet (negGradientFlow g hf) q ↔ w ∈ range P))
    (hqe : q ∈ e.source) (hq0 : e q = 0) (v : unstableTangent g hf q) :
    unstableTangentEquivQuotientRange hq he hρ hS hqe hq0 v =
      Submodule.Quotient.mk (M := E)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q (v : TangentSpace 𝓘(ℝ, E) q)) := by
  rw [unstableTangentEquivQuotientRange_def]
  exact (unstableTangentEquivQuotientOfIsSliceChart_apply hq _ _ _ v).trans
    (by rw [OpenPartialHomeomorph.restr_apply])

variable {g hf} in
/-- **The reading of the coorientation in a chart that flattens the stable set on a ball.** Let
`e` be a chart of the maximal `C¹` atlas at `q` with `e q = 0`, and `P`, `ρ` such that a point
`w` of the closed ball of radius `ρ` is read from `W^s(q)` exactly when `w ∈ range P`, as for a box
chart (`NegGradientBoxChart.ReadsInvariantSets`). Restricted to the open ball, `e` is a slice
chart of `W^s(q)` onto `range P` (`TauCeti.isSliceChart_restr_ball_range`). Let `z` be
a point of `W^s(q)` whose forward orbit stays in the source of `e`, with readings in the open
ball. Then the coorientation `stableCoorientation g hf hq o` at `z`, read in this slice chart in
`E ⧸ range P`, is the image of `o` under the reading `unstableTangentEquivQuotientRange` of the
unstable tangent space in that chart at `q`: the image of `o` under the differential of `e` at `q`,
restricted to the unstable tangent space and followed by the quotient map. -/
theorem map_stableCoorientation_eq_of_forall_norm_lt
    (o : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    {P : E →L[ℝ] E} {ρ : ℝ}
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      (e.symm w ∈ Flow.stableSet (negGradientFlow g hf) q ↔ w ∈ range P))
    (hqe : q ∈ e.source) (hq0 : e q = 0) {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q)
    (hze : ∀ t, 0 ≤ t →
      negGradientFlow g hf t z ∈ e.source ∧ ‖e (negGradientFlow g hf t z)‖ < ρ) :
    (stableCoorientation g hf hq o hz).map _
        ((isSliceChart_restr_ball_range fun w hw ↦ hS w (ball_subset_closedBall hw)
          ).mfderivQuotientEquiv one_ne_zero
          (restr_mem_maximalAtlas _ he (e.isOpen_inter_preimage isOpen_ball))
          (Submodule.isClosed_of_finiteDimensional _)
          ((e.mem_restr_inter_preimage_source isOpen_ball).2 <| by
            simpa only [Flow.map_zero_apply, mem_ball_zero_iff] using hze 0 le_rfl) hz) =
      o.map _ (unstableTangentEquivQuotientRange hq he
        ((norm_nonneg _).trans_lt (hze 0 le_rfl).2) hS hqe hq0) := by
  rw [unstableTangentEquivQuotientRange_def]
  exact map_stableCoorientation_eq_of_forall_mem_source hq o
    (restr_mem_maximalAtlas _ he (e.isOpen_inter_preimage isOpen_ball))
    (isSliceChart_restr_ball_range fun w hw ↦ hS w (ball_subset_closedBall hw)) _ hz
    fun t ht ↦ (e.mem_restr_inter_preimage_source isOpen_ball).2
      ⟨(hze t ht).1, mem_ball_zero_iff.2 (hze t ht).2⟩

end Coorientation

end SymplecticGeometry

end
