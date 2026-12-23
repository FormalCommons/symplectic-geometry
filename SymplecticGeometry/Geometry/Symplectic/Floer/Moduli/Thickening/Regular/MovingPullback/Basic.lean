/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.ExtraMark
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford

/-!
# The regular locus of thickened Floer trajectories: following the extra marks

Towards Pardon's moving term for thickened Floer trajectories ([Pardon2016], §10 and
Appendix C), in which the extra marks of a datum move with the map, this file finds, for a pair
`(u, s)` of a map and a simplex coordinate on the punctured domain near those of a thickened
trajectory `x`, the points that play the part of the extra marks. Everything is taken on the
normalization `Σ _ : (x.domain.segment (x.start α) (x.stop α) _).V, OnePoint ℂ` of the segment
of a datum `α`, on which `x.φ α` and the marking `x.marking α` act. For unfoldings `w α` of the
charts at the points `x.b α` (`SymplecticGeometry.CurveChart.Unfolding`):

* `SymplecticGeometry.Floer.ThickenedTrajectory.markNbhd x w α k`: an open neighbourhood of the
  `k`-th extra mark of `α`, with no other extra mark in its closure, whose closure lies over the
  punctured domain (`ThickenedTrajectory.closure_markNbhd_subset`), and such that tuples of points
  of these neighbourhoods are carried by `x.φ α` into the open set of `w α`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.FollowsMarks x w α u s`: in each of these
  neighbourhoods exactly one point is sent into the divisor of `α` by `(u, t, s)`, read through
  the face of the place of `α` as `Floer.PreTrajectory.faceMap` reads the map of `x`; these
  points are the followed marks (`ThickenedTrajectory.followedMarks`).
* `ThickenedTrajectory.followsMarks_self` and `ThickenedTrajectory.followedMarks_self`: the map
  and the simplex coordinate of `x` follow the marks, and their followed marks are the extra
  marks. In a neighbourhood of a mark, the only point that the map of `x` sends into the divisor
  is the mark (`ThickenedTrajectory.eq_marking_point_inr_of_mem_markNbhd`), by the condition
  `mem_divisor_iff` of a thickened trajectory and since the segment is glued as the domain is
  (`Floer.TrajectoryDomain.mk_segmentIncl_eq_mk_segmentIncl_iff`).

The construction and the proofs adapt those of the stable-map side,
`SymplecticGeometry.StableMap.ThickenedMap.exists_markNbhd`,
`SymplecticGeometry.StableMap.ThickenedMap.followsMarks_u` and
`SymplecticGeometry.StableMap.ThickenedMap.followedMarks_u`, to the segment of a datum and to
the map read through a face.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup Set TauCeti TauCeti.NodalGluing
open scoped Manifold Topology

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

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q h 𝔰 A) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (α : A)

/-- Neighbourhoods of the extra marks of a datum in the normalization of its segment: open, each
containing its mark and no other mark in its closure, with closure over the punctured domain,
and with product carried by `x.φ α` into the open set of the unfolding. -/
theorem exists_markNbhd : ∃ N : Fin α.val.2.r →
      Set (Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ),
    (∀ k, IsOpen (N k)) ∧ (∀ k, (x.marking α).point (.inr k) ∈ N k) ∧
    (∀ j k, j ≠ k → (x.marking α).point (.inr j) ∉ closure (N k)) ∧
    (∀ k, closure (N k) ⊆ {z | Quotient.mk (gluedRelSetoid x.domain.data)
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z) ∈ x.domain.punctured}) ∧
    Set.univ.pi N ⊆ (x.φ α).mapPosition ⁻¹' (w α).U := by
  have hS : (x.φ α).mapPosition ⁻¹' (w α).U ∈ 𝓝 ((x.marking α).point ∘ Sum.inr) :=
    ((w α).U.isOpen.preimage (x.φ α).continuous_mapPosition).mem_nhds
      (by simpa using (w α).center_mem)
  rw [nhds_pi, Filter.mem_pi'] at hS
  obtain ⟨s, t, ht, hst⟩ := hS
  have hP := TrajectoryDomain.isOpen_setOf_mk_segmentIncl_mem_punctured (x.start_lt_stop α)
  have hO (k : Fin α.val.2.r) : (t k ∩ {z | ∀ j, j ≠ k → z ≠ (x.marking α).point (.inr j)}) ∩
      {z | Quotient.mk (gluedRelSetoid x.domain.data)
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z) ∈
          x.domain.punctured} ∈ 𝓝 ((x.marking α).point (.inr k)) := by
    refine Filter.inter_mem (Filter.inter_mem (ht k) (Filter.eventually_all.2 fun j ↦ ?_))
      (hP.mem_nhds (x.mk_segmentIncl_marking_point_inr_mem_punctured α k))
    by_cases hjk : j = k
    · exact .of_forall fun _ h ↦ (h hjk).elim
    · filter_upwards [compl_singleton_mem_nhds fun h ↦
        hjk (Sum.inr_injective ((x.marking α).point_injective h)).symm] with z hz _
      exact hz
  choose C hC hCc hCs using fun k ↦ exists_mem_nhds_isClosed_subset (hO k)
  refine ⟨fun k ↦ interior (C k), fun k ↦ isOpen_interior,
    fun k ↦ mem_interior_iff_mem_nhds.mpr (hC k), fun j k hjk h ↦ ?_,
    fun k z hz ↦ (hCs k (closure_minimal interior_subset (hCc k) hz)).2,
    fun y hy ↦ hst fun k _ ↦ (hCs k (interior_subset (hy k trivial))).1.1⟩
  exact (hCs k (closure_minimal interior_subset (hCc k) h)).1.2 j hjk rfl

/-- **The neighbourhoods of the extra marks** of a datum `α`, in the normalization of its
segment, in which the moving term looks for the points that a map sends into the divisor of `α`:
the `k`-th is an open set that contains the `k`-th extra mark and no other extra mark in its
closure, its closure lies over the punctured domain, and a tuple with its `k`-th point in the
`k`-th set, for each `k`, is carried by `x.φ α` into the open set of the unfolding `w α`. -/
def markNbhd (k : Fin α.val.2.r) :
    Set (Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :=
  (x.exists_markNbhd w α).choose k

/-- The neighbourhoods of the extra marks are open. -/
theorem isOpen_markNbhd (k : Fin α.val.2.r) : IsOpen (x.markNbhd w α k) :=
  (x.exists_markNbhd w α).choose_spec.1 k

/-- The `k`-th neighbourhood contains the `k`-th extra mark. -/
theorem point_inr_mem_markNbhd (k : Fin α.val.2.r) :
    (x.marking α).point (.inr k) ∈ x.markNbhd w α k :=
  (x.exists_markNbhd w α).choose_spec.2.1 k

/-- The closure of the `k`-th neighbourhood contains no other extra mark. -/
theorem point_inr_notMem_closure_markNbhd {j k : Fin α.val.2.r} (hjk : j ≠ k) :
    (x.marking α).point (.inr j) ∉ closure (x.markNbhd w α k) :=
  (x.exists_markNbhd w α).choose_spec.2.2.1 j k hjk

/-- The closure of each neighbourhood lies over the punctured domain. -/
theorem closure_markNbhd_subset (k : Fin α.val.2.r) :
    closure (x.markNbhd w α k) ⊆ {z | Quotient.mk (gluedRelSetoid x.domain.data)
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z) ∈ x.domain.punctured} :=
  (x.exists_markNbhd w α).choose_spec.2.2.2.1 k

/-- A point of a neighbourhood of an extra mark lies over the punctured domain. -/
theorem mk_segmentIncl_mem_punctured_of_mem_markNbhd {k : Fin α.val.2.r}
    {z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ}
    (hz : z ∈ x.markNbhd w α k) :
    Quotient.mk (gluedRelSetoid x.domain.data)
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z) ∈ x.domain.punctured :=
  x.closure_markNbhd_subset w α k (subset_closure hz)

/-- A tuple with its `k`-th point in the `k`-th neighbourhood, for each `k`, is carried by `x.φ α`
into the open set of the unfolding `w α`. -/
theorem mapPosition_mem_of_forall_mem_markNbhd
    {t : Fin α.val.2.r →
      Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ}
    (ht : ∀ k, t k ∈ x.markNbhd w α k) : (x.φ α).mapPosition t ∈ (w α).U :=
  (x.exists_markNbhd w α).choose_spec.2.2.2.2 fun k _ ↦ ht k

/-- **A pair `(u, s)` follows the extra marks** of a datum `α`, for a map `u` and a simplex
coordinate `s` on the punctured domain: for each `k`, exactly one point `z` of the `k`-th
neighbourhood `x.markNbhd w α k` is sent into the divisor of `α` by `(u, t, s)`, read at the
punctured point of `z` with `s` in the face of the place of `α`, `t` being the circle coordinate
of `x.map`. At `(x.u, x.map)` this reading is `x.faceMap` (`PreTrajectory.faceMap_def`). -/
def FollowsMarks (u : x.domain.punctured → M) (s : x.domain.punctured → Fin n → ℝ) : Prop :=
  ∀ k, ∃! z, ∃ hz : z ∈ x.markNbhd w α k,
    (u ⟨_, x.mk_segmentIncl_mem_punctured_of_mem_markNbhd w α hz⟩,
      (x.map ⟨_, x.mk_segmentIncl_mem_punctured_of_mem_markNbhd w α hz⟩).2.1,
      simplexFaceRetract α.val.fst.val.e
        (s ⟨_, x.mk_segmentIncl_mem_punctured_of_mem_markNbhd w α hz⟩)) ∈
      simplexIncl M _ '' α.val.2.divisor

/-- A pair follows the extra marks of `α` if and only if, for each `k`, exactly one point of the
`k`-th neighbourhood is sent into the divisor of `α`. -/
theorem followsMarks_iff (u : x.domain.punctured → M) (s : x.domain.punctured → Fin n → ℝ) :
    x.FollowsMarks w α u s ↔ ∀ k, ∃! z, ∃ hz : z ∈ x.markNbhd w α k,
      (u ⟨_, x.mk_segmentIncl_mem_punctured_of_mem_markNbhd w α hz⟩,
        (x.map ⟨_, x.mk_segmentIncl_mem_punctured_of_mem_markNbhd w α hz⟩).2.1,
        simplexFaceRetract α.val.fst.val.e
          (s ⟨_, x.mk_segmentIncl_mem_punctured_of_mem_markNbhd w α hz⟩)) ∈
        simplexIncl M _ '' α.val.2.divisor :=
  Iff.rfl

/-- The map of `x`, read through the face of the place of `α`, takes a value in the divisor of
`α` exactly when the triple of its map, its circle coordinate and its simplex coordinate read in
the face does (`PreTrajectory.faceMap_def`). -/
theorem faceMap_mem_divisor_iff (z : x.domain.punctured) :
    x.faceMap α.val.fst.val.e z ∈ simplexIncl M _ '' α.val.2.divisor ↔
      (x.u z, (x.map z).2.1, simplexFaceRetract α.val.fst.val.e ((x.map z).2.2 : Fin n → ℝ)) ∈
        simplexIncl M _ '' α.val.2.divisor :=
  -- the dimension of the face and that of the triple of the place type the two sides
  Iff.of_eq (congrArg (· ∈ simplexIncl M _ '' α.val.2.divisor) (x.faceMap_def _ z))

/-- **The only point of a neighbourhood of an extra mark that the map of `x` sends into the
divisor is the mark**: a point of the `k`-th neighbourhood at whose punctured point the map of
`x`, read through the face of the place of `α`, takes a value in the divisor of `α` is the
`k`-th extra mark. -/
theorem eq_marking_point_inr_of_mem_markNbhd {k : Fin α.val.2.r}
    {z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ}
    (hz : z ∈ x.markNbhd w α k)
    (hu : x.faceMap α.val.fst.val.e ⟨_, x.mk_segmentIncl_mem_punctured_of_mem_markNbhd w α hz⟩ ∈
      simplexIncl M _ '' α.val.2.divisor) :
    z = (x.marking α).point (.inr k) := by
  obtain ⟨j, hj⟩ := (x.mem_divisor_iff α _ ⟨_, mem_range_self z, rfl⟩).1 hu
  have hzj : z = (x.marking α).point (.inr j) :=
    ((x.marking α).mk_eq_mk_point_iff _ z).1
      ((TrajectoryDomain.mk_segmentIncl_eq_mk_segmentIncl_iff (x.start_lt_stop α)).1 hj)
  obtain rfl | hjk := eq_or_ne j k
  · exact hzj
  · exact (x.point_inr_notMem_closure_markNbhd w α hjk (hzj ▸ subset_closure hz)).elim

variable {x w α} {u : x.domain.punctured → M} {s : x.domain.punctured → Fin n → ℝ}

/-- **The extra marks followed** by a pair that follows them: the `k`-th is the point of the
`k`-th neighbourhood that the pair sends into the divisor. -/
def followedMarks (hf : x.FollowsMarks w α u s) (k : Fin α.val.2.r) :
    Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ :=
  (hf k).exists.choose

/-- The `k`-th followed mark lies in the `k`-th neighbourhood. -/
theorem followedMarks_mem_markNbhd (hf : x.FollowsMarks w α u s) (k : Fin α.val.2.r) :
    followedMarks hf k ∈ x.markNbhd w α k :=
  (hf k).exists.choose_spec.fst

/-- The pair sends each followed mark into the divisor. -/
theorem followedMarks_mem_divisor (hf : x.FollowsMarks w α u s) (k : Fin α.val.2.r) :
    (u ⟨_, x.mk_segmentIncl_mem_punctured_of_mem_markNbhd w α (followedMarks_mem_markNbhd hf k)⟩,
      (x.map ⟨_, x.mk_segmentIncl_mem_punctured_of_mem_markNbhd w α
        (followedMarks_mem_markNbhd hf k)⟩).2.1,
      simplexFaceRetract α.val.fst.val.e
        (s ⟨_, x.mk_segmentIncl_mem_punctured_of_mem_markNbhd w α
          (followedMarks_mem_markNbhd hf k)⟩)) ∈
      simplexIncl M _ '' α.val.2.divisor :=
  (hf k).exists.choose_spec.snd

/-- The point of the `k`-th neighbourhood that a pair following the marks sends into the divisor
is the `k`-th followed mark. -/
theorem eq_followedMarks (hf : x.FollowsMarks w α u s) {k : Fin α.val.2.r}
    {z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ}
    (hz : z ∈ x.markNbhd w α k)
    (hu : (u ⟨_, x.mk_segmentIncl_mem_punctured_of_mem_markNbhd w α hz⟩,
      (x.map ⟨_, x.mk_segmentIncl_mem_punctured_of_mem_markNbhd w α hz⟩).2.1,
      simplexFaceRetract α.val.fst.val.e
        (s ⟨_, x.mk_segmentIncl_mem_punctured_of_mem_markNbhd w α hz⟩)) ∈
      simplexIncl M _ '' α.val.2.divisor) :
    z = followedMarks hf k :=
  (hf k).unique ⟨hz, hu⟩ (hf k).exists.choose_spec

/-- The followed marks, carried by `x.φ α`, lie in the open set of the unfolding. -/
theorem mapPosition_followedMarks_mem (hf : x.FollowsMarks w α u s) :
    (x.φ α).mapPosition (followedMarks hf) ∈ (w α).U :=
  x.mapPosition_mem_of_forall_mem_markNbhd w α (followedMarks_mem_markNbhd hf)

/-- The followed marks are a position of the extra marks. -/
theorem followedMarks_mem_auxiliaryPositions (hf : x.FollowsMarks w α u s) :
    followedMarks hf ∈ (x.marking α).auxiliaryPositions :=
  (x.φ α).mapPosition_mem_auxiliaryPositions_iff.mp
    ((w α).subset_auxiliaryPositions (mapPosition_followedMarks_mem hf))

variable (x w α)

/-- **The map and the simplex coordinate of a thickened trajectory follow its extra marks.** -/
theorem followsMarks_self : x.FollowsMarks w α x.u fun z ↦ ((x.map z).2.2 : Fin n → ℝ) := by
  intro k
  refine ⟨_, ⟨x.point_inr_mem_markNbhd w α k, ?_⟩, fun z ⟨hz, hu⟩ ↦
    x.eq_marking_point_inr_of_mem_markNbhd w α hz ((x.faceMap_mem_divisor_iff α _).2 hu)⟩
  have hp : (⟨_, x.mk_segmentIncl_mem_punctured_of_mem_markNbhd w α
      (x.point_inr_mem_markNbhd w α k)⟩ : x.domain.punctured) = x.extraMarkPoint α k :=
    Subtype.ext (x.coe_extraMarkPoint α k).symm
  rw [hp]
  exact (x.faceMap_mem_divisor_iff α _).1 (x.faceMap_mem_divisor α k)

/-- The followed marks of the map and the simplex coordinate of a thickened trajectory are its
extra marks. -/
theorem followedMarks_self :
    followedMarks (x.followsMarks_self w α) = (x.marking α).point ∘ Sum.inr :=
  funext fun k ↦ x.eq_marking_point_inr_of_mem_markNbhd w α (followedMarks_mem_markNbhd _ k)
    ((x.faceMap_mem_divisor_iff α _).2 (followedMarks_mem_divisor (x.followsMarks_self w α) k))

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
