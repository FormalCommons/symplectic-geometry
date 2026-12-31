/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.TrivialComponent
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.CylinderExp
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The extra marks of a thickened trajectory lie on no trivial component

For a thickened Floer trajectory `x` and a datum `α`, each extra mark `k` of `α` is a point of the
segment of `α` that does not lie over a puncture
(`Floer.ThickenedTrajectory.mk_segmentIncl_marking_point_inr_mem_punctured`) and at no special
point of the domain (`segmentIncl_marking_point_inr_notMem_specialPoints`), so a point of the
punctured domain (`Floer.ThickenedTrajectory.extraMarkPoint`), and the map of `x`, read through the
face of the place of `α` (`Floer.PreTrajectory.faceMap`), sends it into the divisor of `α`
(`Floer.ThickenedTrajectory.faceMap_mem_divisor`), away from its essential boundary
(`Floer.ThickenedTrajectory.faceMap_notMem_essBoundary`). On a cylinder the mark is the point of
some coordinates `(s, t)` (`exists_cylinderPoint_eq_extraMarkPoint`), and then lies at
`e^{2π(s + i t)}` on its component of the segment (`snd_marking_point_inr_eq_of_cylinderPoint_eq`);
on a sphere it is the point
`spherePoint` of its position (`spherePoint_eq_extraMarkPoint`); in both cases the map read
through the face on that component is transverse to the divisor at the mark and sends it into
the divisor (`isTransverseAt_cylinder_extraMark`, `faceMap_cylinderPoint_mem_divisor`,
`isTransverseAt_sphere_extraMark`, `faceMap_spherePoint_mem_divisor`).

For `y = (s, t)`, the point `e^{2π(s + i t)}` of the component of the `k`-th extra mark of `α` in
the normalization of the segment is `Floer.ThickenedTrajectory.cylinderMarkPoint x α k y`. When
the mark lies on the cylinder `i`, this point lies over the point of coordinates `y` of the
cylinder (`coe_cylinderPoint_eq_mk_segmentIncl_cylinderMarkPoint`), it is the mark at the
coordinates of the mark (`cylinderMarkPoint_eq_point_inr`), and `y ↦ cylinderMarkPoint x α k y` is
smooth (`contMDiff_cylinderMarkPoint`), continuous and open, since `(s, t) ↦ e^{2π(s + i t)}` is
(`Complex.isOpenMap_cylinderExp`).

The divisor has a chart at each of its points, so a map whose derivative there has rank
at most one is not transverse to it
(`Floer.IsDivisorModel.not_isTransverseAt_of_rank_mfderiv_le_one`).
The map read through a face takes the same value at two points where the map `w` does
(`Floer.PreTrajectory.faceMap_eq_of_map_eq`).

The component that carries the mark is therefore not trivial in the sense of
`Floer.PreTrajectory.IsTrivialComponent`:

* on a sphere where `u` is constant, the map read through the face is constant, since on a tree of
  spheres the other two coordinates are those of the point of attachment
  (`Floer.ThickenedTrajectory.not_forall_sphereMap_eq_of_marking_inr`);
* on a cylinder whose flow line is constant and whose map does not depend on `s`, the map read
  through the face depends only on `t`, so its derivative has rank at most one
  at each `cylinderPoint`, which every point of the punctured cylinder is
  (`Floer.TrajectoryDomain.exists_cylinderPoint_eq`; Tau Ceti's `TauCeti.mfderiv_comp_snd`,
  `Floer.ThickenedTrajectory.not_isTrivialComponent_cylinders_of_marking_inr`).

`Floer.ThickenedTrajectory.not_isTrivialComponent_marking_inr` puts the two cases together.

An isomorphism `e : x.Iso y` of thickened trajectories matches the extra marks label by label:
the homeomorphism of punctured domains that it induces sends the `k`-th extra mark of `x` for `α`
to that of `y` (`Floer.ThickenedTrajectory.Iso.puncturedHomeomorph_extraMarkPoint`, the condition
`KeepsThickening.domainIso_segmentIncl_marking_point_inr` read on the glued curves). So the maps
`w`, the maps `u`, the simplex coordinates and the maps read through a face of `x` and of `y`
agree at the two marks (`Iso.map_extraMarkPoint`, `Iso.u_extraMarkPoint`,
`Iso.simplexCoord_extraMarkPoint`, `Iso.faceMap_extraMarkPoint`), by the lemmas
`Floer.PreTrajectory.Iso.map_puncturedHomeomorph`,
`Floer.PreTrajectory.Iso.u_puncturedHomeomorph`,
`Floer.PreTrajectory.Iso.simplexCoord_puncturedHomeomorph` and
`Floer.PreTrajectory.Iso.faceMap_puncturedHomeomorph`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2, the transversality of a thickened
  Floer trajectory to the divisor of a thickening datum.
-/

public section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti TauCeti.NodalGluing Set
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A)

/-- **An extra mark lies over no puncture.** The extra mark `k` of a datum `α`, carried into the
normalization of the domain by `segmentIncl`, lies in the punctured domain: it is neither of the
two marks of the segment, which are its marks `inl`. -/
theorem mk_segmentIncl_marking_point_inr_mem_punctured (α : A) (k : Fin α.val.2.r) :
    Quotient.mk (gluedRelSetoid x.domain.data)
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))) ∈ x.domain.punctured :=
  TrajectoryDomain.mk_segmentIncl_mem_punctured (x.start_lt_stop α) <|
    (x.domain.segment _ _ (x.start_lt_stop α)).mk_point_mem_punctured (x.marking α) fun l hl ↦ by
      rw [← x.marking_point_inl] at hl
      exact Sum.inr_ne_inl ((x.marking α).point_injective hl)

/-- **The `k`-th extra mark of a datum `α`** as a point of the punctured domain: the class of the
image of `(x.marking α).point (.inr k)` under `segmentIncl`
(`mk_segmentIncl_marking_point_inr_mem_punctured`). -/
def extraMarkPoint (α : A) (k : Fin α.val.2.r) : x.domain.punctured :=
  ⟨_, x.mk_segmentIncl_marking_point_inr_mem_punctured α k⟩

theorem coe_extraMarkPoint (α : A) (k : Fin α.val.2.r) :
    (x.extraMarkPoint α k : GluedCurve x.domain.data) =
      Quotient.mk _ (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
        ((x.marking α).point (.inr k))) :=
  (rfl)

/-- **An extra mark is no special point of the domain.** The extra mark `k` of a datum `α`,
carried into the normalization of the domain by `segmentIncl`, is neither a flag point of
`x.domain` nor one of its marks `x⁻` and `x⁺`. -/
theorem segmentIncl_marking_point_inr_notMem_specialPoints (α : A) (k : Fin α.val.2.r) :
    (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
        ((x.marking α).point (.inr k))).2 ∉
      x.domain.marking.specialPoints (x.domain.segmentIncl (x.start α) (x.stop α)
        (x.start_lt_stop α) ((x.marking α).point (.inr k))).1 := by
  have hp := x.mk_segmentIncl_marking_point_inr_mem_punctured α k
  rw [Marking.mem_specialPoints_iff]
  rintro (h | ⟨l, hl⟩)
  · exact TrajectoryDomain.segmentIncl_notMem_flagPointSet (x.start_lt_stop α)
      ((x.marking α).point_notMem_flagPointSet _) hp h
  · exact x.domain.mk_marking_point_notMem_punctured l (hl ▸ hp)

/-- **The map sends each extra mark into the divisor.** At the extra mark `k` of a datum `α`, the
map of `x` read through the face of the place of `α` takes a value in the divisor of `α`. -/
theorem faceMap_mem_divisor (α : A) (k : Fin α.val.2.r) :
    x.faceMap α.val.fst.val.e (x.extraMarkPoint α k) ∈ simplexIncl M _ '' α.val.2.divisor :=
  (x.mem_divisor_iff α _ ⟨_, mem_range_self _, rfl⟩).2 ⟨k, rfl⟩

/-- **The map sends each extra mark off the essential boundary of the divisor.** At the extra
mark `k` of a datum `α`, the map of `x` read through the face of the place of `α` takes a value
outside the essential boundary of the divisor of `α`. -/
theorem faceMap_notMem_essBoundary (α : A) (k : Fin α.val.2.r) :
    x.faceMap α.val.fst.val.e (x.extraMarkPoint α k) ∉
      simplexIncl M _ '' essBoundary I α.val.2.divisor := by
  rw [← ThickeningDatum.essBoundary_def]
  refine Set.disjoint_left.1 (x.disjoint_closure_essBoundary α) (subset_closure ⟨_, ?_, rfl⟩)
  rw [mem_ofPred_eq, coe_extraMarkPoint]
  exact mem_image_of_mem _ (mem_range_self _)

/-- If the `k`-th extra mark of `α` lies on the cylinder `i`, it is the point of that cylinder of
some coordinates `(s, t)`. -/
theorem exists_cylinderPoint_eq_extraMarkPoint (α : A) (k : Fin α.val.2.r)
    {i : Fin (x.domain.length + 1)}
    (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 = x.domain.cylinders i) :
    ∃ y, x.domain.cylinderPoint i y = x.extraMarkPoint α k := by
  have hp := x.mk_segmentIncl_marking_point_inr_mem_punctured α k
  set P := x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
    ((x.marking α).point (.inr k))
  have hPeq : P = ⟨x.domain.cylinders i, P.2⟩ := Sigma.ext hk .rfl
  obtain ⟨y, hy⟩ := x.domain.exists_cylinderPoint_eq (hPeq ▸ hp)
  exact ⟨y, hy.trans (Subtype.ext (congrArg (Quotient.mk _) hPeq.symm))⟩

/-- If the `k`-th extra mark of `α` lies on a component that is not a cylinder, it is the point
`spherePoint` of its position on that component. -/
theorem spherePoint_eq_extraMarkPoint (α : A) (k : Fin α.val.2.r)
    (hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∉ range x.domain.cylinders) :
    x.domain.spherePoint hv (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).2 = x.extraMarkPoint α k :=
  Subtype.ext ((TrajectoryDomain.coe_spherePoint _ hv _).trans (x.coe_extraMarkPoint α k).symm)

section Cylinder

variable {α : A} {k : Fin α.val.2.r} {i : Fin (x.domain.length + 1)}

/-- When the `k`-th extra mark of `α` lies on the cylinder `i`, the map read through the face of
the place of `α` on that cylinder is transverse to the divisor of `α` at every point `y`, in
particular at a point of coordinates of the mark. -/
theorem isTransverseAt_cylinder_extraMark
    (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 = x.domain.cylinders i) {y : ℝ × ℝ} :
    IsTransverseAt 𝓘(ℝ, ℝ × ℝ) I α.val.2.divisor
      (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i z)) y :=
  (x.isTransverse_cylinder α i (hk ▸ TrajectoryDomain.fst_segmentIncl_mem_segmentSet
    (x.start_lt_stop α) ((x.marking α).point (.inr k)))).isTransverseAt y

/-- At a point of coordinates of the `k`-th extra mark, the map read through the face of the place
of `α` takes a value in the divisor of `α`. -/
theorem faceMap_cylinderPoint_mem_divisor {y : ℝ × ℝ}
    (hy : x.domain.cylinderPoint i y = x.extraMarkPoint α k) :
    x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i y) ∈
      simplexIncl M _ '' α.val.2.divisor :=
  hy ▸ x.faceMap_mem_divisor α k

/-- **The position of an extra mark on its cylinder.** If the `k`-th extra mark of `α` lies on
the cylinder `i` and is its point of coordinates `y = (s, t)`, then its position on that component
of the segment is `e^{2π(s + i t)}`. -/
theorem snd_marking_point_inr_eq_of_cylinderPoint_eq
    (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 = x.domain.cylinders i)
    {y : ℝ × ℝ} (hy : x.domain.cylinderPoint i y = x.extraMarkPoint α k) :
    ((x.marking α).point (.inr k)).2 =
      ((Complex.cylinderExp (y.1, (y.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) := by
  have hp := x.mk_segmentIncl_marking_point_inr_mem_punctured α k
  have hc : x.domain.cylinderCoord (x.extraMarkPoint α k : GluedCurve x.domain.data) =
      (y.1, (y.2 : AddCircle (1 : ℝ))) := by
    rw [← hy, TrajectoryDomain.cylinderCoord_cylinderPoint]
  rw [coe_extraMarkPoint] at hc
  set P := x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
    ((x.marking α).point (.inr k))
  have hP2 : P.2 = ((x.marking α).point (.inr k)).2 :=
    TrajectoryDomain.snd_segmentIncl _ _
  have hPeq : P = ⟨x.domain.cylinders i, P.2⟩ := Sigma.ext hk .rfl
  rw [hPeq] at hp
  obtain ⟨h0, hinf⟩ := x.domain.mk_mem_punctured_iff.1 hp i
  rw [← hP2]
  induction hz : P.2 using OnePoint.rec with
  | infty => exact absurd (by rw [hz]) hinf
  | coe z =>
    have hz0 : z ≠ 0 := fun h0' ↦ h0 (by rw [hz, h0'])
    rw [hPeq, hz, TrajectoryDomain.cylinderCoord_mk_cylinders] at hc
    rw [← hc, Complex.cylinderExp_cylinderCoord hz0]

/-! #### The point of the component of a mark at coordinates of a cylinder -/

section CylinderMarkPoint

variable (α k)

/-- **The point of the component of an extra mark at coordinates `(s, t)`.** For the `k`-th extra
mark of a datum `α` and `y = (s, t)`, the point `e^{2π(s + i t)}` of the component of the mark in
the normalization of the segment of `α`. When the mark lies on the cylinder `i`, this point lies
over the point of coordinates `y` of that cylinder
(`coe_cylinderPoint_eq_mk_segmentIncl_cylinderMarkPoint`). -/
noncomputable def cylinderMarkPoint (y : ℝ × ℝ) :
    Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ :=
  ⟨((x.marking α).point (.inr k)).1,
    ((Complex.cylinderExp (y.1, (y.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩

theorem cylinderMarkPoint_def (y : ℝ × ℝ) :
    x.cylinderMarkPoint α k y = ⟨((x.marking α).point (.inr k)).1,
      ((Complex.cylinderExp (y.1, (y.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ :=
  (rfl)

@[simp]
theorem fst_cylinderMarkPoint (y : ℝ × ℝ) :
    (x.cylinderMarkPoint α k y).1 = ((x.marking α).point (.inr k)).1 := by
  rw [cylinderMarkPoint_def]

@[simp]
theorem snd_cylinderMarkPoint (y : ℝ × ℝ) :
    (x.cylinderMarkPoint α k y).2 =
      ((Complex.cylinderExp (y.1, (y.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) := by
  rw [cylinderMarkPoint_def]

/-- The map `(s, t) ↦ e^{2π(s + i t)}` into the component of an extra mark is `C^m` for every
`m`, since the map `(s, t) ↦ e^{2π(s + i t)}` into the Riemann sphere is
(`OnePoint.contMDiff_coe_cylinderExp_mk`). -/
theorem contMDiff_cylinderMarkPoint {m : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) m (x.cylinderMarkPoint α k) := by
  simp_rw [funext (x.cylinderMarkPoint_def α k)]
  exact (contMDiff_sigmaMk _).comp OnePoint.contMDiff_coe_cylinderExp_mk

@[fun_prop]
theorem continuous_cylinderMarkPoint : Continuous (x.cylinderMarkPoint α k) :=
  (x.contMDiff_cylinderMarkPoint α k (m := 0)).continuous

/-- The map `(s, t) ↦ e^{2π(s + i t)}` into the component of an extra mark is open. -/
theorem isOpenMap_cylinderMarkPoint : IsOpenMap (x.cylinderMarkPoint α k) := by
  simp_rw [funext (x.cylinderMarkPoint_def α k)]
  exact (isOpenMap_sigmaMk.comp OnePoint.isOpenEmbedding_coe.isOpenMap).comp
    (Complex.isOpenMap_cylinderExp.comp (IsOpenMap.id.prodMap
      (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)))))

variable {α k}
  (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
    ((x.marking α).point (.inr k))).1 = x.domain.cylinders i)
include hk

/-- When the `k`-th extra mark of `α` lies on the cylinder `i`, the point `cylinderMarkPoint` at
`y` lies over the point of coordinates `y` of that cylinder. -/
theorem coe_cylinderPoint_eq_mk_segmentIncl_cylinderMarkPoint (y : ℝ × ℝ) :
    (x.domain.cylinderPoint i y : GluedCurve x.domain.data) = Quotient.mk _
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
        (x.cylinderMarkPoint α k y)) := by
  rw [TrajectoryDomain.coe_cylinderPoint, cylinderMarkPoint_def,
    TrajectoryDomain.segmentIncl_mk (x.start_lt_stop α) ((x.marking α).point (.inr k)).1]
  rw [← hk, TrajectoryDomain.fst_segmentIncl]

/-- When the `k`-th extra mark of `α` lies on the cylinder `i` at the point of coordinates `y`,
the point `cylinderMarkPoint` at `y` is the mark. -/
theorem cylinderMarkPoint_eq_point_inr {y : ℝ × ℝ}
    (hy : x.domain.cylinderPoint i y = x.extraMarkPoint α k) :
    x.cylinderMarkPoint α k y = (x.marking α).point (.inr k) := by
  rw [cylinderMarkPoint_def]
  exact Sigma.ext rfl (heq_of_eq (x.snd_marking_point_inr_eq_of_cylinderPoint_eq hk hy).symm)

end CylinderMarkPoint

end Cylinder

section Sphere

variable {α : A} {k : Fin α.val.2.r}
  (hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
    ((x.marking α).point (.inr k))).1 ∉ range x.domain.cylinders)
include hv

/-- The map read through the face of the place of `α` on the component of the `k`-th extra mark,
when that component is not a cylinder, is transverse to the divisor of `α` at the mark. -/
theorem isTransverseAt_sphere_extraMark :
    IsTransverseAt 𝓘(ℝ, ℂ) I α.val.2.divisor
      (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.spherePoint hv z))
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
        ((x.marking α).point (.inr k))).2 :=
  (x.isTransverse_sphere α _ hv (TrajectoryDomain.fst_segmentIncl_mem_segmentSet
    (x.start_lt_stop α) ((x.marking α).point (.inr k)))).isTransverseAt _

/-- At the `k`-th extra mark, on a component that is not a cylinder, the map read through the face
of the place of `α` takes a value in the divisor of `α`. -/
theorem faceMap_spherePoint_mem_divisor :
    x.faceMap α.val.fst.val.e (x.domain.spherePoint hv
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))).2) ∈
      simplexIncl M _ '' α.val.2.divisor := by
  rw [x.spherePoint_eq_extraMarkPoint α k hv]
  exact x.faceMap_mem_divisor α k

end Sphere

/-- **No extra mark lies on a sphere where `u` is constant.** If the extra mark `k` of a datum `α`
lies on a component `v` that is not a cylinder, then the map of the sphere `v` is not constant:
otherwise the map read through the face would be constant on `v`, and could not be transverse to
the divisor at the mark. -/
theorem not_forall_sphereMap_eq_of_marking_inr (α : A) (k : Fin α.val.2.r) {v : x.domain.V}
    (hv : v ∉ range x.domain.cylinders)
    (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 = v) :
    ¬∀ z z', x.sphereMap hv z = x.sphereMap hv z' := by
  intro hconst
  subst hk
  set P := x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
    ((x.marking α).point (.inr k))
  set f := fun z ↦ x.faceMap α.val.fst.val.e (x.domain.spherePoint hv z)
  have hfc : f = fun _ ↦ f P.2 := funext fun z ↦
    x.faceMap_eq_of_map_eq _ <| by
      rw [PreTrajectory.map_spherePoint, PreTrajectory.map_spherePoint,
        ← PreTrajectory.sphereMap_apply, ← PreTrajectory.sphereMap_apply, hconst z P.2]
  have hz : f P.2 ∈ _ := x.faceMap_spherePoint_mem_divisor hv
  have ht := x.isTransverseAt_sphere_extraMark hv
  refine α.val.2.isDivisorModel_divisor.not_isTransverseAt_of_rank_mfderiv_le_one
    (n := α.val.fst.val.k) hz ?_ ht
  rw [hfc, mfderiv_const, ContinuousLinearMap.toLinearMap_zero, LinearMap.rank_zero]
  exact zero_le_one

/-- **No extra mark lies on a trivial cylinder.** If the extra mark `k` of a datum `α` lies on the
cylinder `i`, then that cylinder is not trivial (`PreTrajectory.IsTrivialComponent`): its flow
line is not constant or its map depends on `s`. Otherwise the map read through the face would
depend only on `t` on the cylinder, so that its derivative would have rank at most one, and it
could not be transverse to the divisor at the mark. -/
theorem not_isTrivialComponent_cylinders_of_marking_inr (α : A) (k : Fin α.val.2.r)
    {i : Fin (x.domain.length + 1)}
    (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 = x.domain.cylinders i) :
    ¬x.IsTrivialComponent (x.domain.cylinders i) := by
  intro h
  obtain ⟨y, hy⟩ := x.exists_cylinderPoint_eq_extraMarkPoint α k hk
  set f := fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i z)
  have hfs : f = (fun t ↦ f (0, t)) ∘ Prod.snd := funext fun z ↦
    x.faceMap_eq_of_map_eq _ <| by simpa using h.map_cylinderPoint_add z.1 0 z.2
  have hz : f y ∈ _ := x.faceMap_cylinderPoint_mem_divisor hy
  have ht := x.isTransverseAt_cylinder_extraMark hk (y := y)
  refine α.val.2.isDivisorModel_divisor.not_isTransverseAt_of_rank_mfderiv_le_one
    (n := α.val.fst.val.k) hz ?_ ht
  rw [← mfderiv_prod_modelWithCornersSelf_source, hfs, TauCeti.mfderiv_comp_snd,
    ContinuousLinearMap.toLinearMap_comp]
  exact (LinearMap.rank_comp_le_left _ _).trans
    ((LinearMap.rank_le_domain _).trans_eq (Module.rank_self ℝ))

/-- **No extra mark lies on a trivial component.** The component of the domain that carries the
extra mark `k` of a datum `α` is not trivial (`PreTrajectory.IsTrivialComponent`): it is not
a cylinder whose flow line is constant and whose map does not depend on `s`
(`not_isTrivialComponent_cylinders_of_marking_inr`), nor a sphere where `u` is constant
(`not_forall_sphereMap_eq_of_marking_inr`). -/
theorem not_isTrivialComponent_marking_inr (α : A) (k : Fin α.val.2.r) :
    ¬x.IsTrivialComponent (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 := by
  intro h
  by_cases hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∈ range x.domain.cylinders
  · obtain ⟨i, hi⟩ := hv
    exact x.not_isTrivialComponent_cylinders_of_marking_inr α k hi.symm (hi ▸ h)
  · exact x.not_forall_sphereMap_eq_of_marking_inr α k hv rfl
      ((x.isTrivialComponent_iff_of_notMem_range hv).1 h)

/-! ### The extra marks under an isomorphism -/

namespace Iso

variable {x} {y : ThickenedTrajectory σ p q β h 𝔰 A}

/-- **An isomorphism of thickened trajectories matches the extra marks**: the homeomorphism of
punctured domains that it induces sends the `k`-th extra mark of `x` for a datum `α` to the
`k`-th extra mark of `y` for `α`. -/
@[simp]
theorem puncturedHomeomorph_extraMarkPoint (e : x.Iso y) (α : A) (k : Fin α.val.2.r) :
    TrajectoryDomain.puncturedHomeomorph (PreTrajectory.Iso.domainIso e.val.hom)
        (x.extraMarkPoint α k) = y.extraMarkPoint α k := by
  ext1
  rw [TrajectoryDomain.coe_puncturedHomeomorph_apply, coe_extraMarkPoint, coe_extraMarkPoint,
    NodalGluing.Iso.gluedCurveHomeomorph_mk, AuxiliaryIso.coe_toIso,
    e.keepsThickening.domainIso_segmentIncl_marking_point_inr]

/-- **The maps `w` agree at the extra marks**: an isomorphism of thickened trajectories gives the
`k`-th extra mark of `y` for `α` the value of the map `w` of `x` at the `k`-th extra mark of `x`
for `α`. -/
theorem map_extraMarkPoint (e : x.Iso y) (α : A) (k : Fin α.val.2.r) :
    y.map (y.extraMarkPoint α k) = x.map (x.extraMarkPoint α k) := by
  rw [← e.puncturedHomeomorph_extraMarkPoint α k, PreTrajectory.Iso.map_puncturedHomeomorph]

/-- **The maps `u` agree at the extra marks** of two isomorphic thickened trajectories. -/
theorem u_extraMarkPoint (e : x.Iso y) (α : A) (k : Fin α.val.2.r) :
    y.u (y.extraMarkPoint α k) = x.u (x.extraMarkPoint α k) := by
  rw [← e.puncturedHomeomorph_extraMarkPoint α k, PreTrajectory.Iso.u_puncturedHomeomorph]

/-- **The simplex coordinates agree at the extra marks** of two isomorphic thickened
trajectories. -/
theorem simplexCoord_extraMarkPoint (e : x.Iso y) (α : A) (k : Fin α.val.2.r) :
    y.domain.simplexCoord y.flowLine (y.extraMarkPoint α k) =
      x.domain.simplexCoord x.flowLine (x.extraMarkPoint α k) := by
  rw [← e.puncturedHomeomorph_extraMarkPoint α k,
    PreTrajectory.Iso.simplexCoord_puncturedHomeomorph]

/-- **The maps read through a face agree at the extra marks** of two isomorphic thickened
trajectories, for every face `e'` of the simplex. -/
theorem faceMap_extraMarkPoint (e : x.Iso y) {m : ℕ} (e' : Fin (m + 1) → Fin (n + 1)) (α : A)
    (k : Fin α.val.2.r) :
    y.faceMap e' (y.extraMarkPoint α k) = x.faceMap e' (x.extraMarkPoint α k) := by
  rw [← e.puncturedHomeomorph_extraMarkPoint α k, PreTrajectory.Iso.faceMap_puncturedHomeomorph]

end Iso

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
