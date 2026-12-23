/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.ExtraMark
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FollowedMarks
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.PullbackIso

/-!
# The regular locus of thickened Floer trajectories: the moving term

This file builds Pardon's moving term for thickened Floer trajectories ([Pardon2016], §10 and
Appendix C), in which the extra marks of a datum move with the map. It first finds, for a pair
`(u, s)` of a map and a simplex coordinate on the punctured domain near those of a thickened
trajectory `x`, the points that play the part of the extra marks. Everything is taken on the
normalization `Σ _ : (x.domain.segment (x.start α) (x.stop α) _).V, OnePoint ℂ` of the segment
of a datum `α`, on which `x.φ α` and the marking `x.marking α` act. For unfoldings `w α` of the
charts at the points `x.b α` (`SymplecticGeometry.CurveChart.Unfolding`):

* `SymplecticGeometry.Floer.ThickenedTrajectory.markNbhd x w α k`: an open neighbourhood of the
  `k`-th extra mark of `α`, with no other extra mark in its closure, whose closure lies over the
  punctured domain, and such that tuples of points of these neighbourhoods are carried by `x.φ α`
  into the open set of `w α`. It is the neighbourhood
  `SymplecticGeometry.CurveChart.Unfolding.markNbhd` of `w α` for `x.φ α`, which stable maps
  share, with closure inside the points over the punctured domain
  (`ThickenedTrajectory.setOf_mk_segmentIncl_mem_punctured_mem_nhds`).
* `SymplecticGeometry.Floer.ThickenedTrajectory.divisorPoints x α u s`: the points over the
  punctured domain that `(u, t, s)` sends into the divisor of `α`, with `t` the circle
  coordinate of the domain and `s` read through the face of the place of `α`, as
  `Floer.PreTrajectory.faceMap` reads the map of `x`. The extra marks are such points for the
  map and the simplex coordinate of `x`
  (`ThickenedTrajectory.marking_point_inr_mem_divisorPoints`).
* `SymplecticGeometry.Floer.ThickenedTrajectory.FollowsMarks x w α u s`: each of these
  neighbourhoods has exactly one point of `x.divisorPoints α u s`, in the sense of
  `SymplecticGeometry.CurveChart.Unfolding.FollowsMarks`; these points are the followed marks
  (`SymplecticGeometry.CurveChart.Unfolding.followedMarks`).
* `ThickenedTrajectory.followsMarks_self` and `ThickenedTrajectory.followedMarks_self`: the map
  and the simplex coordinate of `x` follow the marks, and their followed marks are the extra
  marks (`SymplecticGeometry.CurveChart.Unfolding.followsMarks_of_forall_mem_closure_markNbhd`),
  since in the closure of a neighbourhood of a mark the only point that the map of `x` sends into
  the divisor is the mark (`ThickenedTrajectory.eq_marking_point_inr_of_mem_closure_markNbhd`).
  This holds by the condition `mem_divisor_iff` of a thickened trajectory, and since the segment
  is glued as the domain is
  (`Floer.TrajectoryDomain.mk_segmentIncl_eq_mk_segmentIncl_iff`).
* `SymplecticGeometry.Floer.ThickenedTrajectory.movingPullback x w α e u s z y`: Pardon's moving
  term. When `(u, s)` follows the marks, it is the pullback of the perturbation of `e` along
  `ThickenedTrajectory.movingIso`, which is `x.φ α`, read with the extra marks moved to the
  followed marks, followed by the arrow of `w α` at their image to a curve of the chart; for any
  other pair it is the pullback along `x.φ α`, as in the frozen term. Like
  `ThickenedTrajectory.markTerm`, it is taken at a point `z` of the normalization of the segment
  for the constant map with a value `y`, so that it is read on the cylinders and spheres of the
  domain as `ThickeningDatum.cylinderPerturbation` and `ThickeningDatum.spherePerturbation` read
  the frozen term. It is linear in `e`, and at the map and the simplex coordinate of `x` it is
  the pullback along `x.φ α` (`ThickenedTrajectory.movingPullback_self`), since the arrow of an
  unfolding at the present position of the marks is an identity of the total space of the chart
  (`SymplecticGeometry.CurveChart.Unfolding.pullback_withAuxiliary_trans_iso_of_mapPosition_eq`).
  For a pair that
  follows the marks, it is the pullback along the arrow of the unfolding at `x.φ α z`, composed
  with the differential of `x.φ α`
  (`ThickenedTrajectory.movingPullback_eq_comp_of_followsMarks`), by the pullback along a
  composite (`SymplecticGeometry.CurveChart.pullback_trans_apply`). In the same way the frozen
  pullback along `x.φ α` is, for every map, the pullback along the arrow of the unfolding at its
  centre, composed with the differential of `x.φ α`
  (`ThickenedTrajectory.pullback_eq_comp_iso_center`, an instance of
  `SymplecticGeometry.CurveChart.Unfolding.pullback_eq_comp_iso_center`).
* `ThickenedTrajectory.Variation.eventually_forall_mem_closure_markNbhd_diff_notMem_divisorPoints`:
  along a variation, for `τ` near `0`, the closure of a neighbourhood of a mark has no point
  outside a given neighbourhood of the mark that is sent into the divisor. The closure is
  compact, and the variation read through a face is jointly continuous
  (`Floer.ThickenedTrajectory.Variation.continuous_uncurry_faceMap`). The continuation of an
  extra mark uses it away from the mark, through
  `ThickenedTrajectory.Variation.eventually_mem_markNbhd_and_mem_divisorPoints_iff`: a path from
  the mark that is, for `τ` near `0`, the only point of some neighbourhood of the mark sent into
  the divisor is then the only such point of the whole of `markNbhd`.

The constructions and proofs of the moving term adapt those of the stable-map side,
`SymplecticGeometry.StableMap.ThickenedMap.movingIso`,
`SymplecticGeometry.StableMap.ThickenedMap.pullback_movingIso_apply` and
`SymplecticGeometry.StableMap.ThickenedMap.movingPullback` with its API, to the segment of a
datum and to the map read through a face. The argument away from the mark along a variation
adapts the compactness step of
`SymplecticGeometry.StableMap.ThickenedMap.exists_contMDiffAt_continuation_mem_markNbhd`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup Set TauCeti TauCeti.NodalGluing
open scoped Manifold Topology
open SymplecticGeometry.CurveChart.Unfolding (followedMarks mapPosition_followedMarks_mem
  followedMarks_mem_auxiliaryPositions)

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ γx γy β h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ γx γy β h 𝔰 A) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (α : A)

/-- The points of the normalization of the segment of `α` that lie over the punctured domain form
a neighbourhood of each extra mark of `α`. -/
theorem setOf_mk_segmentIncl_mem_punctured_mem_nhds (k : Fin α.val.2.r) :
    {z | Quotient.mk (gluedRelSetoid x.domain.data)
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z) ∈ x.domain.punctured} ∈
      𝓝 ((x.marking α).point (.inr k)) :=
  (TrajectoryDomain.isOpen_setOf_mk_segmentIncl_mem_punctured (x.start_lt_stop α)).mem_nhds
    (x.mk_segmentIncl_marking_point_inr_mem_punctured α k)

/-- **The neighbourhoods of the extra marks** of a datum `α`, in the normalization of its
segment, in which the moving term looks for the points that a map sends into the divisor of `α`:
those of the unfolding `w α` for `x.φ α` (`CurveChart.Unfolding.markNbhd`), with closures over
the punctured domain. The `k`-th is an open set that contains the `k`-th extra mark and no other
extra mark in its closure, and a tuple with its `k`-th point in the `k`-th set, for each `k`, is
carried by `x.φ α` into the open set of `w α`. -/
abbrev markNbhd (k : Fin α.val.2.r) :
    Set (Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :=
  (w α).markNbhd (x.φ α) (x.setOf_mk_segmentIncl_mem_punctured_mem_nhds α) k

/-- A point of a neighbourhood of an extra mark lies over the punctured domain. -/
theorem mk_segmentIncl_mem_punctured_of_mem_markNbhd {k : Fin α.val.2.r}
    {z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ}
    (hz : z ∈ x.markNbhd w α k) :
    Quotient.mk (gluedRelSetoid x.domain.data)
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z) ∈ x.domain.punctured :=
  (w α).closure_markNbhd_subset _ _ k (subset_closure hz)

/-- **The points that a pair `(u, s)` sends into the divisor** of a datum `α`, for a map `u` and
a simplex coordinate `s` on the punctured domain: the points `z` of the normalization of the
segment of `α` that lie over the punctured domain and at whose punctured point the triple of `u`,
the circle coordinate `t` of the domain and `s` read in the face of the place of `α`
(`TrajectoryDomain.faceMap`) lies in the divisor of `α`. At
`(x.u, x.domain.simplexCoord x.flowLine)` this triple is the value of `x.faceMap`
(`PreTrajectory.domain_faceMap`). -/
def divisorPoints (u : x.domain.punctured → M) (s : x.domain.punctured → Fin n → ℝ) :
    Set (Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :=
  {z | ∃ hz : Quotient.mk (gluedRelSetoid x.domain.data)
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z) ∈ x.domain.punctured,
    x.domain.faceMap u s α.val.fst.val.e ⟨_, hz⟩ ∈ simplexIncl M _ '' α.val.2.divisor}

/-- A point lies in `x.divisorPoints α u s` exactly when it lies over the punctured domain and
the triple of `u`, the circle coordinate of the domain and `s` read in the face of the place of `α`
lies in the divisor of `α` there. -/
theorem mem_divisorPoints_iff {u : x.domain.punctured → M} {s : x.domain.punctured → Fin n → ℝ}
    {z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ} :
    z ∈ x.divisorPoints α u s ↔ ∃ hz : Quotient.mk (gluedRelSetoid x.domain.data)
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z) ∈ x.domain.punctured,
      x.domain.faceMap u s α.val.fst.val.e ⟨_, hz⟩ ∈ simplexIncl M _ '' α.val.2.divisor :=
  Iff.rfl

/-- If a point `q` of the punctured domain lies under a point `z` of the normalization of the
segment of `α`, then `z` lies in `x.divisorPoints α u s` exactly when the triple of `u`, the circle
coordinate of the domain and `s` read in the face of the place of `α` lies in the divisor of `α`
at `q`. -/
theorem mem_divisorPoints_iff_of_coe_eq {u : x.domain.punctured → M}
    {s : x.domain.punctured → Fin n → ℝ}
    {z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ}
    {q : x.domain.punctured} (hq : (q : GluedCurve x.domain.data) =
      Quotient.mk _ (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z)) :
    z ∈ x.divisorPoints α u s ↔
      x.domain.faceMap u s α.val.fst.val.e q ∈ simplexIncl M _ '' α.val.2.divisor := by
  obtain ⟨q, hp⟩ := q
  subst hq
  exact ⟨fun ⟨_, hd⟩ ↦ hd, fun hd ↦ ⟨hp, hd⟩⟩

/-- **The extra marks are points of the divisor** for the map and the simplex coordinate of `x`:
the `k`-th extra mark of `α` lies in
`x.divisorPoints α x.u (x.domain.simplexCoord x.flowLine)`. -/
theorem marking_point_inr_mem_divisorPoints (k : Fin α.val.2.r) :
    (x.marking α).point (.inr k) ∈
      x.divisorPoints α x.u (x.domain.simplexCoord x.flowLine) := by
  have hp : x.extraMarkPoint α k = ⟨_, x.mk_segmentIncl_marking_point_inr_mem_punctured α k⟩ :=
    Subtype.ext (x.coe_extraMarkPoint α k)
  refine x.mem_divisorPoints_iff α |>.2 ⟨x.mk_segmentIncl_marking_point_inr_mem_punctured α k, ?_⟩
  rw [← hp]
  -- `x.faceMap` is by definition `x.domain.faceMap` at the map and simplex coordinate of `x`;
  -- a rewrite by `PreTrajectory.domain_faceMap` fails, since the dimension of the face and
  -- that of the triple of the place only agree up to unfolding `Stratum.Place.triple`
  exact x.faceMap_mem_divisor α k

/-- **A pair `(u, s)` follows the extra marks** of a datum `α`, for a map `u` and a simplex
coordinate `s` on the punctured domain: for each `k`, exactly one point of the `k`-th
neighbourhood `x.markNbhd w α k` is sent into the divisor of `α` by `(u, s)`, in the sense of
`x.divisorPoints α u s` (`CurveChart.Unfolding.FollowsMarks`). Its followed marks are
`CurveChart.Unfolding.followedMarks`. -/
abbrev FollowsMarks (u : x.domain.punctured → M) (s : x.domain.punctured → Fin n → ℝ) : Prop :=
  (w α).FollowsMarks (x.φ α) (x.setOf_mk_segmentIncl_mem_punctured_mem_nhds α)
    (x.divisorPoints α u s)

/-- **The only point of the closure of a neighbourhood of an extra mark that the map of `x` sends
into the divisor is the mark**: a point of the closure of the `k`-th neighbourhood that lies in
`x.divisorPoints α x.u (x.domain.simplexCoord x.flowLine)` is the `k`-th extra mark. -/
theorem eq_marking_point_inr_of_mem_closure_markNbhd {k : Fin α.val.2.r}
    {z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ}
    (hz : z ∈ closure (x.markNbhd w α k))
    (hu : z ∈ x.divisorPoints α x.u (x.domain.simplexCoord x.flowLine)) :
    z = (x.marking α).point (.inr k) := by
  obtain ⟨hp, hu⟩ := (x.mem_divisorPoints_iff α).1 hu
  -- `hu` is about `x.faceMap`, by definition; see `marking_point_inr_mem_divisorPoints`
  obtain ⟨j, hj⟩ := (x.mem_divisor_iff α _ ⟨_, mem_range_self z, rfl⟩).1 hu
  exact (w α).eq_point_inr_of_mem_closure_markNbhd _ _ hz <|
    ((x.marking α).mk_eq_mk_point_iff _ z).1
      ((TrajectoryDomain.mk_segmentIncl_eq_mk_segmentIncl_iff (x.start_lt_stop α)).1 hj)

/-- **The map and the simplex coordinate of a thickened trajectory follow its extra marks**, and
they are its followed marks (`ThickenedTrajectory.followedMarks_self`). -/
theorem followsMarks_self : x.FollowsMarks w α x.u (x.domain.simplexCoord x.flowLine) :=
  (w α).followsMarks_of_forall_mem_closure_markNbhd _ _ (x.marking_point_inr_mem_divisorPoints α)
    fun _ _ ↦ x.eq_marking_point_inr_of_mem_closure_markNbhd w α

/-- The followed marks of the map and the simplex coordinate of a thickened trajectory are its
extra marks. -/
theorem followedMarks_self :
    followedMarks (x.followsMarks_self w α) = (x.marking α).point ∘ Sum.inr :=
  (w α).followedMarks_of_forall_mem_closure_markNbhd _ _ (x.marking_point_inr_mem_divisorPoints α)
    fun _ _ ↦ x.eq_marking_point_inr_of_mem_closure_markNbhd w α

variable {u : x.domain.punctured → M} {s : x.domain.punctured → Fin n → ℝ}

/-! ### The moving term -/

section MovingPullback

open scoped TauCeti.ComplexManifold

variable {x w α}

/-- **The arrow along which the moving term pulls back**, for a pair `(u, s)` that follows the
extra marks of `α`: the isomorphism `x.φ α`, from the segment with the extra marks moved to the
followed marks to the curve over `x.b α` with its auxiliary marks moved to their image, followed
by the arrow `iso` of the unfolding `w α` there to a curve of the chart. -/
def movingIso (hf : x.FollowsMarks w α u s) :
    AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) ((x.marking α).withAuxiliary (followedMarks hf)
        (followedMarks_mem_auxiliaryPositions hf))
      (α.val.2.chart.fibre ((w α).base ⟨_, mapPosition_followedMarks_mem hf⟩)).marking :=
  ((x.φ α).withAuxiliary _ _).trans ((w α).iso ⟨_, mapPosition_followedMarks_mem hf⟩)

theorem movingIso_def (hf : x.FollowsMarks w α u s) :
    movingIso hf =
      ((x.φ α).withAuxiliary _ (followedMarks_mem_auxiliaryPositions hf)).trans
        ((w α).iso ⟨_, mapPosition_followedMarks_mem hf⟩) :=
  (rfl)

/-- The arrow along which the moving term pulls back is `x.φ α` followed by the arrow `iso` of
the unfolding at the image of the followed marks. -/
theorem movingIso_apply (hf : x.FollowsMarks w α u s)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    movingIso hf z = ((w α).iso ⟨_, mapPosition_followedMarks_mem hf⟩).toIso (x.φ α z) := by
  rw [movingIso_def]
  refine (AuxiliaryIso.trans_apply _ _ z).trans ?_
  rw [AuxiliaryIso.coe_withAuxiliaryOfApplyEq]
  -- The arrow `iso` of the unfolding, a morphism of marked curves, is read as an
  -- `AuxiliaryIso` on the left and through `toIso` on the right; both act alike.
  rfl

/-- **The pullback along the moving arrow through the unfolding**, on a tangent vector: for a
pair `(u, s)` that follows the extra marks of `α` and any map `u'` on the normalization of the
segment, the pullback along `movingIso hf` for `u'` at `z`, on `v`, is the pullback along the
arrow `iso` of the unfolding `w α` at the image of the followed marks, at `x.φ α z` and for the
constant map with value `u' z`, on the image of `v` under the differential of `x.φ α` at `z`. -/
theorem pullback_movingIso_apply (e : α.val.2.E) (hf : x.FollowsMarks w α u s)
    (u' : (Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) →
      M)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    α.val.2.chart.pullback (α.val.2.perturbation e).val (movingIso hf) u' z v =
      α.val.2.chart.pullback (α.val.2.perturbation e).val
          ((w α).iso ⟨_, mapPosition_followedMarks_mem hf⟩) (fun _ ↦ u' z)
        (x.φ α z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z v) := by
  rw [movingIso_def]
  refine (α.val.2.chart.pullback_trans_apply (α.val.2.perturbation e).val _ _ u' z v).trans ?_
  rw [AuxiliaryIso.coe_withAuxiliaryOfApplyEq]
  -- The two sides differ only in how the arrow of the unfolding, a morphism of marked curves, is
  -- read as an `AuxiliaryIso`.
  rfl

variable (x w α)

/-- The image under `x.φ α` of the followed marks of the map and the simplex coordinate of `x` is
the centre of the unfolding `w α`: these followed marks are the extra marks. -/
theorem mapPosition_followedMarks_self :
    (x.φ α).mapPosition (followedMarks (x.followsMarks_self w α)) =
      (α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr :=
  (congrArg (x.φ α).mapPosition (x.followedMarks_self w α)).trans
    (AuxiliaryIso.mapPosition_point_comp_inr _)

/-- For every map `u'` on the normalization of the segment, the pullback along the moving arrow
of the map and the simplex coordinate of `x` is the pullback along `x.φ α`: their followed marks
are the extra marks, where the arrow of the unfolding is an identity of the total space of the
chart. -/
theorem pullback_movingIso_followsMarks_self (e : α.val.2.E)
    (u' : (Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) →
      M) :
    α.val.2.chart.pullback (α.val.2.perturbation e).val (movingIso (x.followsMarks_self w α)) u' =
      α.val.2.chart.pullback (α.val.2.perturbation e).val (x.φ α) u' := by
  rw [movingIso_def]
  exact (w α).pullback_withAuxiliary_trans_iso_of_mapPosition_eq _ (x.φ α) _ _
    (x.mapPosition_followedMarks_self w α) u'

/-- **The frozen pullback through the unfolding at its centre**: for every map `u'` on the
normalization of the segment, the pullback along `x.φ α` at `z` is the pullback along the arrow
`iso` of the unfolding `w α` at the present position of the auxiliary marks, at `x.φ α z` and
for the constant map with value `u' z`, composed with the differential of `x.φ α` at `z`. -/
theorem pullback_eq_comp_iso_center (e : α.val.2.E)
    (u' : (Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) →
      M)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    α.val.2.chart.pullback (α.val.2.perturbation e).val (x.φ α) u' z =
      α.val.2.chart.pullback (α.val.2.perturbation e).val ((w α).iso ⟨_, (w α).center_mem⟩)
          (fun _ ↦ u' z) (x.φ α z) ∘ₗ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (x.φ α z)) :=
  (w α).pullback_eq_comp_iso_center _ (x.φ α) u' z

open scoped Classical in
/-- **The moving term** of a datum `α` of a thickened trajectory `x`, for unfoldings `w` of the
charts at the points `x.b α` ([Pardon2016], §10), for a vector `e`, a map `u` and a simplex
coordinate `s` on the punctured domain, at a point `z` of the normalization of the segment of
`α` and for a target point `y`. When `(u, s)` follows the extra marks of `α`
(`ThickenedTrajectory.FollowsMarks`), it is the pullback of the perturbation of `e` along the
arrow from the segment with its extra marks moved to the followed marks to a curve of the chart
(`ThickenedTrajectory.movingIso`); otherwise it is the pullback along the fixed isomorphism
`x.φ α`, as in the frozen term. As in `ThickenedTrajectory.markTerm`, the pullback is taken for
the constant map with value `y`; it agrees with the pullback for any map with value `y` at `z`
(`CurveChart.pullback_eq_pullback_const`). -/
def movingPullback (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) : TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I y :=
  if hf : x.FollowsMarks w α u s then
    α.val.2.chart.pullback (α.val.2.perturbation e).val (movingIso hf) (fun _ ↦ y) z
  else α.val.2.chart.pullback (α.val.2.perturbation e).val (x.φ α) (fun _ ↦ y) z

open scoped Classical in
theorem movingPullback_def (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) :
    x.movingPullback w α e u s z y =
      if hf : x.FollowsMarks w α u s then
        α.val.2.chart.pullback (α.val.2.perturbation e).val (movingIso hf) (fun _ ↦ y) z
      else α.val.2.chart.pullback (α.val.2.perturbation e).val (x.φ α) (fun _ ↦ y) z :=
  (rfl)

variable {x w α} in
/-- For a pair that follows the extra marks, the moving term is the pullback along the arrow
`ThickenedTrajectory.movingIso`. -/
theorem movingPullback_of_followsMarks (e : α.val.2.E) (hf : x.FollowsMarks w α u s)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) :
    x.movingPullback w α e u s z y =
      α.val.2.chart.pullback (α.val.2.perturbation e).val (movingIso hf) (fun _ ↦ y) z :=
  (x.movingPullback_def w α e u s z y).trans (dite_eq_left hf)

variable {x w α} in
/-- For a pair that does not follow the extra marks, the moving term is the pullback along the
fixed isomorphism `x.φ α`. -/
theorem movingPullback_of_not_followsMarks (e : α.val.2.E) (hf : ¬x.FollowsMarks w α u s)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) :
    x.movingPullback w α e u s z y =
      α.val.2.chart.pullback (α.val.2.perturbation e).val (x.φ α) (fun _ ↦ y) z :=
  (x.movingPullback_def w α e u s z y).trans (dite_eq_right hf)

/-- The moving term of the zero vector is zero. -/
@[simp]
theorem movingPullback_zero (u : x.domain.punctured → M) (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) : x.movingPullback w α 0 u s z y = 0 := by
  simp only [movingPullback_def]
  split_ifs <;> simp

/-- The moving term is additive in the vector of the obstruction space. -/
theorem movingPullback_add (e e' : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) :
    x.movingPullback w α (e + e') u s z y =
      x.movingPullback w α e u s z y + x.movingPullback w α e' u s z y := by
  simp only [movingPullback_def]
  split_ifs <;> simp only [map_add, Submodule.coe_add, CurveChart.pullback_add]

/-- The moving term is homogeneous in the vector of the obstruction space. -/
theorem movingPullback_smul (t : ℝ) (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) : x.movingPullback w α (t • e) u s z y = t • x.movingPullback w α e u s z y := by
  simp only [movingPullback_def]
  split_ifs <;> simp only [map_smul, Submodule.coe_smul, CurveChart.pullback_smul]

/-- **At the map and the simplex coordinate of a thickened trajectory, the moving term is the
frozen one**: the followed marks are the extra marks, which the unfolding leaves where they are,
so the moving term is the pullback along `x.φ α`. -/
theorem movingPullback_self (e : α.val.2.E)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) :
    x.movingPullback w α e x.u (x.domain.simplexCoord x.flowLine) z y =
      α.val.2.chart.pullback (α.val.2.perturbation e).val (x.φ α) (fun _ ↦ y) z := by
  rw [movingPullback_of_followsMarks e (x.followsMarks_self w α),
    x.pullback_movingIso_followsMarks_self w α e]

variable {x w α} in
/-- **The moving term through the unfolding**, on a tangent vector: for a pair `(u, s)` that
follows the extra marks of `α`, the moving term at `z` for the target point `y`, on `v`, is the
pullback of the perturbation of `e` along the arrow `iso` of the unfolding `w α` at the image of
the followed marks, at `x.φ α z` and for the constant map with value `y`, on the image of `v`
under the differential of `x.φ α` at `z`. -/
theorem movingPullback_apply_of_followsMarks (e : α.val.2.E) (hf : x.FollowsMarks w α u s)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    x.movingPullback w α e u s z y v =
      α.val.2.chart.pullback (α.val.2.perturbation e).val
          ((w α).iso ⟨_, mapPosition_followedMarks_mem hf⟩) (fun _ ↦ y)
        (x.φ α z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z v) := by
  rw [movingPullback_of_followsMarks e hf]
  exact pullback_movingIso_apply e hf (fun _ ↦ y) z v

variable {x w α} in
/-- **The moving term through the unfolding**, as linear maps: for a pair `(u, s)` that follows
the extra marks of `α`, the moving term at `z` for the target point `y` is the pullback of the
perturbation of `e` along the arrow `iso` of the unfolding `w α` at the image of the followed
marks, at `x.φ α z` and for the constant map with value `y`, composed with the differential of
`x.φ α` at `z`. -/
theorem movingPullback_eq_comp_of_followsMarks (e : α.val.2.E) (hf : x.FollowsMarks w α u s)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) :
    x.movingPullback w α e u s z y =
      α.val.2.chart.pullback (α.val.2.perturbation e).val
          ((w α).iso ⟨_, mapPosition_followedMarks_mem hf⟩) (fun _ ↦ y) (x.φ α z) ∘ₗ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (x.φ α z)) := by
  ext v
  exact movingPullback_apply_of_followsMarks e hf z y v

end MovingPullback

/-! ### Away from the marks, along a variation -/

namespace Variation

variable {x} (v : x.Variation)

/-- **Away from its mark, the closure of a neighbourhood of an extra mark stays off the divisor
along a variation**: for a neighbourhood `N` of the `k`-th extra mark of `α`, for `τ` near `0`, no
point of the closure of `x.markNbhd w α k` outside the interior of `N` is sent into the divisor of
`α` by `v.u τ` and the simplex coordinate of `v.flowLine τ`. The closure of `markNbhd` is compact,
lies over the punctured domain, and meets the points that `x` sends into the divisor only at the
mark (`ThickenedTrajectory.eq_marking_point_inr_of_mem_closure_markNbhd`); the variation read
through the face is jointly continuous (`Variation.continuous_uncurry_faceMap`). -/
theorem eventually_forall_mem_closure_markNbhd_diff_notMem_divisorPoints (k : Fin α.val.2.r)
    {N : Set (Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)}
    (hN : N ∈ 𝓝 ((x.marking α).point (.inr k))) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ z ∈ closure (x.markNbhd w α k) \ interior N,
      z ∉ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) := by
  set S := {z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ | Quotient.mk (gluedRelSetoid x.domain.data)
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z) ∈ x.domain.punctured}
  have hSo : IsOpen S :=
    TrajectoryDomain.isOpen_setOf_mk_segmentIncl_mem_punctured (x.start_lt_stop α)
  -- the variation read through the face, at the point of the punctured domain under a point of `S`
  have hF := (v.continuous_uncurry_faceMap α.val.fst.val.e).comp
    (continuous_fst.prodMk (((continuous_quotient_mk'.comp
      ((TrajectoryDomain.continuous_segmentIncl (x.start_lt_stop α)).comp
        continuous_subtypeVal)).subtype_mk _).comp continuous_snd) :
      Continuous fun q : ℝ × S ↦ (q.1, (⟨_, q.2.property⟩ : x.domain.punctured)))
  have hD : IsClosed (simplexIncl M _ '' α.val.2.divisor) :=
    (α.val.2.isCompact_divisor.image (isEmbedding_simplexIncl M _).continuous).isClosed
  refine (isClosed_closure.sdiff isOpen_interior).isCompact.eventually_forall_of_forall_eventually
    fun z ⟨hzc, hzN⟩ ↦ ?_
  have hzS : z ∈ S := (w α).closure_markNbhd_subset _ _ k hzc
  have h0 : x.domain.faceMap (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) α.val.fst.val.e
      ⟨_, hzS⟩ ∉ simplexIncl M _ '' α.val.2.divisor := fun hd ↦ by
    have hz : z ∈ x.divisorPoints α x.u (x.domain.simplexCoord x.flowLine) := by
      rw [← v.u_zero, ← v.flowLine_zero]
      exact (x.mem_divisorPoints_iff α).2 ⟨hzS, hd⟩
    exact hzN (x.eq_marking_point_inr_of_mem_closure_markNbhd w α hzc hz ▸
      mem_interior_iff_mem_nhds.2 hN)
  have hU : Prod.map id Subtype.val '' (_ ⁻¹' (simplexIncl M _ '' α.val.2.divisor)ᶜ) ∈
      𝓝 ((0 : ℝ), z) :=
    ((Topology.IsOpenEmbedding.id.prodMap hSo.isOpenEmbedding_subtypeVal).isOpenMap _
      (hD.isOpen_compl.preimage hF)).mem_nhds ⟨(0, ⟨z, hzS⟩), h0, rfl⟩
  filter_upwards [hU]
  rintro _ ⟨⟨τ, z', hz'⟩, hF', rfl⟩ hzD
  exact hF' ((x.mem_divisorPoints_iff α).1 hzD).2

/-- **From a neighbourhood of an extra mark to the whole of `markNbhd`, along a variation**: let
`Q` be a path in the normalization of the segment of `α`, continuous at `0` and starting at the
`k`-th extra mark, and let `N` be a neighbourhood of that mark such that, for `τ` near `0`, `Q τ`
lies in `N` and is the only point of `N` that `v.u τ` and the simplex coordinate of
`v.flowLine τ` send into the divisor of `α`. Then, for `τ` near `0`, `Q τ` lies in
`x.markNbhd w α k` and is the only point of `x.markNbhd w α k` sent into that divisor
(`Variation.eventually_forall_mem_closure_markNbhd_diff_notMem_divisorPoints`). -/
theorem eventually_mem_markNbhd_and_mem_divisorPoints_iff (k : Fin α.val.2.r)
    {Q : ℝ → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ}
    (hQ : ContinuousAt Q 0) (hQ₀ : Q 0 = (x.marking α).point (.inr k))
    {N : Set (Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)}
    (hN : N ∈ 𝓝 ((x.marking α).point (.inr k)))
    (hQN : ∀ᶠ τ in 𝓝 (0 : ℝ), Q τ ∈ N ∧ ∀ z ∈ N,
      z ∈ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) ↔ z = Q τ) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), Q τ ∈ x.markNbhd w α k ∧ ∀ z ∈ x.markNbhd w α k,
      z ∈ x.divisorPoints α (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) ↔ z = Q τ := by
  filter_upwards [hQN, v.eventually_forall_mem_closure_markNbhd_diff_notMem_divisorPoints w α k hN,
    hQ.preimage_mem_nhds (((w α).isOpen_markNbhd _ _ k).mem_nhds
      (hQ₀ ▸ (w α).point_inr_mem_markNbhd _ _ k))] with τ ⟨hτN, hiff⟩ hτK hτM
  refine ⟨hτM, fun z hz ↦ ⟨fun hzD ↦ ?_, fun h ↦ (hiff _ (h ▸ hτN)).2 h⟩⟩
  have hzN : z ∈ interior N := by
    by_contra h
    exact hτK z ⟨subset_closure hz, h⟩ hzD
  exact (hiff z (interior_subset hzN)).1 hzD

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
