/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Marking
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.GluedSegment
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Centered
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.ExtraMark

/-!
# The marking of the glued segment of a datum

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter with radii `hr` that fit
the necks, and `α ∈ A` a datum. The glued segment `g.gluedSegment hr α`
(`Gluing/GluedSegment.lean`) carries the two marks of a trajectory domain. This file adds `r`
further marks to it, at the images of points `w j` of the segment of `x.domain` between
`x.start α` and `x.stop α`, after Pardon's Appendix C [Pardon2016].

A point `p` of that segment is read in the segment of the moved domain `g.deformDomain`, which has
the same components (`deformSegmentPoint`, `mem_segmentSet_deformDomain_iff`), then sent into the
normalization of the gluing of that segment by `TreeCurve.smoothingNormalizationMap` and
`TrajectoryDomain.glueSmoothingIso`, and into the glued segment by `gluedSegmentIso`
(`gluedSegmentPoint`). Its class in the glued domain is the image of `p` under
`TrajectoryDomain.glueIncl` of the moved domain (`restrictGluedIncl_mk_gluedSegmentPoint`). At
the gluing parameter `0`, where the glued domain is `x.domain` (`glueDomainZeroIso`), that class
is the class of the point of `x.domain` with the component and coordinate of `p`
(`gluedCurveHomeomorph_glueDomainZeroIso_restrictGluedIncl_mk_gluedSegmentPoint`).

For these images to form a `Marking`, the positions `w` must be admissible (`admissibleMarks`):
each `w j` lies off the square-root cores of the necks (`TreeCurve.offSqrtCores`), no `w j` is a
special point of the segment of the moved domain, and the `w j` are pairwise distinct. These
conditions do not involve the radii of `hr`, which are only known to exist. Off the square-root
cores the images in the smoothed tree of the extra marks of `deformSegmentMarking` form a marking
(`TreeCurve.smoothingMarking`), so they are pairwise distinct and miss the flag points, and a point
there that is not a special point does not meet the two marks
(`TrajectoryDomain.glueIncl_ne_glueIncl_specialPoint_of_forall_ne`). The marking itself adds the
extra marks to those of the glued segment by `TauCeti.NodalGluing.Marking.sumElim`.

Before gluing, the segment of the moved domain carries the same marks (`deformSegmentMarking`):
its two marks are the punctures of the segment of `x.domain`, which moving the special points
keeps (`deformSegmentPoint_marking_point`), and its extra marks are the points `w j` read in the
moved domain.

Smoothing the segment of the moved domain marked by `deformSegmentMarking`, at the gluing
parameters of the segment, gives the glued segment marked by `gluedMarking` (`gluedMarkingIso`).
The marks of `deformSegmentMarking` lie off the square-root cores
(`deformSegmentMarking_point_mem_offSqrtCores`), so `TreeCurve.smoothingWithMarkingIso` carries
this smoothing onto the smoothed segment with the images of the marks; then
`TrajectoryDomain.glueSmoothingIso` and `gluedSegmentIso` carry the smoothed segment onto the
glued segment, and the images of the marks onto those of `gluedMarking`. On the image of a point
under `TreeCurve.smoothingNormalizationMap`, the isomorphism acts as these last two
(`gluedMarkingIso_smoothingNormalizationMap`), which is how `gluedSegmentPoint` is built.

The positions of the extra marks of `α`, `(x.marking α).point ∘ Sum.inr`, and all positions near
them are admissible for small gluing parameters (`eventually_marking_mem_admissibleMarks`). More
generally this holds near any pairwise distinct positions `w₀` that are not special points of
`x.domain` (`eventually_mem_admissibleMarks`), one condition at a time. As the gluing parameters
tend to `0`, the centred coordinate at a moved flag point tends to that at the flag point
(`tendsto_centeredMatrix_stratumPoint`), while at `w₀ j` the first coordinate at each branch out
of its component is nonzero, so `w` stays off the square-root cores. The special points of the
moved domain tend to those of `x.domain`, which `w₀` avoids. And the injective positions form an
open set (`TauCeti.isOpen_setOf_injective`).

## Main definitions

All in the namespace `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam`:

* `deformSegmentPoint`: a point of the segment of a datum, read in the segment of the moved domain.
* `admissibleMarks`: the admissible positions of the extra marks.
* `gluedSegmentPoint`: a point of the segment of a datum, sent into the glued segment.
* `gluedMarking`: the marking of the glued segment by its two marks and the extra marks at
  admissible positions.
* `deformSegmentMarking`: the marking of the segment of the moved domain by its two marks and the
  extra marks at admissible positions.
* `gluedMarkingIso`: the isomorphism from the smoothing of the segment of the moved domain
  marked by `deformSegmentMarking` onto the glued segment marked by `gluedMarking`.

## Main results

* `gluedMarking_point_inl`, `gluedMarking_point_inr`: the marks.
* `deformSegmentMarking_point`: the point of the segment of `x.domain` that a mark of
  `deformSegmentMarking` stands for.
* `reindex_inl_gluedMarking`, `specialPoints_gluedMarking`: forgetting the extra marks gives back
  the marking of the glued segment, and the special points of a component.
* `restrictGluedIncl_mk_gluedMarking_point_inr`: the class of an extra mark in the glued domain is
  the image of its position under `TrajectoryDomain.glueIncl`.
* `exists_neckDiscs_withMarking_deformSegmentMarking`: radii fit the necks of the marked segment
  of the moved domain.
* `gluedMarkingIso_smoothingNormalizationMap`,
  `gluedMarkingIso_smoothingNormalizationMap_deformSegmentPoint`: how `gluedMarkingIso` acts on the
  images of points of the segment.
* `tendsto_centeredMatrix_stratumPoint`: along small gluing parameters, the centred coordinate
  at a moved flag point tends to that at the flag point.
* `eventually_mem_admissibleMarks`, `eventually_marking_mem_admissibleMarks`: for small gluing
  parameters, the positions near the extra marks of a datum are admissible.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open TauCeti NodalGluing SymplecticGeometry.StableCurve

namespace SymplecticGeometry

namespace Floer

namespace ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace GluingParam

variable (g : x.GluingParam)

/-! ### The segment of a datum in the moved domain -/

/-- A component of `x.domain` lies in the segment of a datum in the moved domain exactly when it
lies in the segment of that datum in `x.domain`: moving the special points does not change the
cylinder to which a component is attached. -/
theorem mem_segmentSet_deformDomain_iff (α : A) {v : x.domain.V} :
    v ∈ g.deformDomain.segmentSet (g.deformStart α) (g.deformStop α) ↔
      v ∈ x.domain.segmentSet (x.start α) (x.stop α) := by
  have key : (g.deformDomain.attachedIndex v : ℕ) = x.domain.attachedIndex v := by
    exact (congrArg Fin.val (TrajectoryDomain.attachedIndex_stratumDeform _ _ v)).trans
      (Fin.val_cast _ _)
  exact (TrajectoryDomain.mem_segmentSet_iff (D := g.deformDomain) (v := v)).trans
    (by rw [key, val_deformStart, val_deformStop, TrajectoryDomain.mem_segmentSet_iff])

/-- **A point of the segment of a datum, read in the moved domain**: the point of the same
component, with the same coordinate, of the segment of `g.deformDomain` between `g.deformStart α`
and `g.deformStop α` (`mem_segmentSet_deformDomain_iff`). -/
def deformSegmentPoint (α : A)
    (p : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    Σ _ : (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).V, OnePoint ℂ :=
  ⟨⟨p.1.val, (g.mem_segmentSet_deformDomain_iff α).2 p.1.property⟩, p.2⟩

@[simp]
theorem val_fst_deformSegmentPoint (α : A)
    (p : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    ((g.deformSegmentPoint α p).1.val : x.domain.V) = p.1.val :=
  (rfl)

@[simp]
theorem snd_deformSegmentPoint (α : A)
    (p : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    (g.deformSegmentPoint α p).2 = p.2 :=
  (rfl)

/-- The point `g.deformSegmentPoint α p`, read in the moved domain, is the point of `x.domain`
of the same component and the same coordinate as `p`. -/
theorem segmentIncl_deformSegmentPoint (α : A)
    (p : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    g.deformDomain.segmentIncl _ _ (g.deformStart_lt_deformStop α) (g.deformSegmentPoint α p) =
      (⟨p.1.val, p.2⟩ : Σ _ : g.deformDomain.V, OnePoint ℂ) := by
  rw [TrajectoryDomain.segmentIncl_def]
  exact TreeCurve.restrictIncl_mk _ _ _

/-- Reading points in the segment of the moved domain is injective. -/
theorem deformSegmentPoint_injective (α : A) : Function.Injective (g.deformSegmentPoint α) := by
  rintro ⟨⟨u, hu⟩, z⟩ ⟨⟨v, hv⟩, w⟩ h
  simp only [deformSegmentPoint] at h
  obtain ⟨rfl, h⟩ := h
  simp_all

/-! ### The admissible positions of the extra marks -/

/-- **The admissible positions of `r` extra marks** on the segment of a datum `α`: the maps `w`
from `Fin r` to the normalization of the segment of `x.domain` between `x.start α` and
`x.stop α` such that

* each `w j`, read in the moved domain `g.deformDomain`, lies off the square-root cores of the
  necks (`TreeCurve.offSqrtCores`) in the centred coordinates of `g.deformDomain`, at the gluing
  parameters of the glued domain;
* no `w j`, read in the segment of `g.deformDomain` (`deformSegmentPoint`), is a special point of
  that segment;
* the `w j` are pairwise distinct.

None of these conditions mentions radii that fit the necks. -/
def admissibleMarks (α : A) (r : ℕ) :
    Set (Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) :=
  {w | (∀ j, (⟨(w j).1.val, (w j).2⟩ : Σ _ : g.deformDomain.V, OnePoint ℂ) ∈
      g.deformDomain.offSqrtCores g.deformDomain.centeredCoord
        (g.deformDomain.glueParam g.glueBreakParam g.nodeParam)) ∧
    (∀ j s, g.deformSegmentPoint α (w j) ≠
      (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).marking.specialPoint s) ∧
    Function.Injective w}

theorem mem_admissibleMarks_iff {α : A} {r : ℕ}
    {w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ} :
    w ∈ g.admissibleMarks α r ↔
      (∀ j, (⟨(w j).1.val, (w j).2⟩ : Σ _ : g.deformDomain.V, OnePoint ℂ) ∈
        g.deformDomain.offSqrtCores g.deformDomain.centeredCoord
          (g.deformDomain.glueParam g.glueBreakParam g.nodeParam)) ∧
      (∀ j s, g.deformSegmentPoint α (w j) ≠
        (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).marking.specialPoint s) ∧
      Function.Injective w :=
  Iff.rfl

/-! ### The marking of the segment of the moved domain -/

/-- **The marks of the segment of the moved domain** are those of the segment of `x.domain`,
read in the moved domain (`deformSegmentPoint`): the punctures `0` and `∞` of the end cylinders,
which moving the special points keeps. -/
theorem deformSegmentPoint_marking_point (α : A) (l : Fin 2) :
    g.deformSegmentPoint α
        ((x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).marking.point l) =
      (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).marking.point l := by
  match l with
  | 0 =>
    rw [TrajectoryDomain.marking_point_segment_zero, TrajectoryDomain.marking_point_segment_zero]
    refine Sigma.ext (Subtype.ext ?_) (heq_of_eq (g.snd_deformSegmentPoint α _))
    simp only [val_fst_deformSegmentPoint, cylinders_deformDomain]
    exact congrArg _ (Fin.ext (g.val_deformStart α).symm)
  | 1 =>
    rw [TrajectoryDomain.marking_point_segment_one, TrajectoryDomain.marking_point_segment_one]
    refine Sigma.ext (Subtype.ext ?_) (heq_of_eq (g.snd_deformSegmentPoint α _))
    simp only [val_fst_deformSegmentPoint, cylinders_deformDomain]
    exact congrArg _ (Fin.ext (congrArg (· - 1) (g.val_deformStop α).symm))

/-- **The marking of the segment of the moved domain by the extra marks**, the counterpart of
`gluedMarking` before gluing. For admissible positions `w` of `r` extra marks
(`admissibleMarks`), the marks of the segment of the moved domain `g.deformDomain` between
`g.deformStart α` and `g.deformStop α` labelled by `Fin 2 ⊕ Fin r`: the label `inl l` marks the
mark `l` of the segment, and the label `inr j` the point `w j` read in the moved domain
(`deformSegmentPoint`, `TauCeti.NodalGluing.Marking.sumElim`). -/
def deformSegmentMarking (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) :
    Marking (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).data (Fin 2 ⊕ Fin r) :=
  (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).marking.sumElim (fun j ↦ g.deformSegmentPoint α (w j))
    ((g.deformSegmentPoint_injective α).comp (g.mem_admissibleMarks_iff.1 hw).2.2) fun j ↦
      ⟨fun h ↦ by
          rw [flagPointSet_eq_range] at h
          obtain ⟨e, he⟩ := h
          refine (g.mem_admissibleMarks_iff.1 hw).2.1 j (.inl e) ?_
          rw [Marking.specialPoint_inl]
          exact he.symm,
        fun l hl ↦ (g.mem_admissibleMarks_iff.1 hw).2.1 j (.inr l) <| by
          rw [Marking.specialPoint_inr]
          exact hl⟩

/-- The mark `inl l` of `deformSegmentMarking` is the mark `l` of the segment of the moved
domain. -/
@[simp]
theorem deformSegmentMarking_point_inl (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) (l : Fin 2) :
    (g.deformSegmentMarking α w hw).point (.inl l) =
      (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).marking.point l :=
  Marking.point_sumElim_inl ..

/-- The mark `inr j` of `deformSegmentMarking` is the point `w j` read in the moved domain. -/
@[simp]
theorem deformSegmentMarking_point_inr (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) (j : Fin r) :
    (g.deformSegmentMarking α w hw).point (.inr j) = g.deformSegmentPoint α (w j) :=
  Marking.point_sumElim_inr ..

/-- Forgetting the extra marks of `deformSegmentMarking` gives back the marking of the segment of
the moved domain. -/
@[simp]
theorem reindex_inl_deformSegmentMarking (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) :
    (g.deformSegmentMarking α w hw).reindex .inl =
      (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).marking :=
  Marking.reindex_inl_sumElim ..

/-- The point of the segment of `x.domain` that a mark of `deformSegmentMarking` stands for: the
mark `l` of the segment for `inl l`, and `w j` for `inr j`. -/
theorem deformSegmentMarking_point (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) (l : Fin 2 ⊕ Fin r) :
    (g.deformSegmentMarking α w hw).point l = g.deformSegmentPoint α
      (Sum.elim (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).marking.point w
        l) := by
  rcases l with l | j
  · rw [deformSegmentMarking_point_inl, Sum.elim_inl, deformSegmentPoint_marking_point]
  · rw [deformSegmentMarking_point_inr, Sum.elim_inr]

/-! ### The marking of the glued segment -/

variable (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
  g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)

/-- **A point of the segment of a datum, in the glued segment.** The point `p` of the segment of
`x.domain`, read in the segment of the moved domain (`deformSegmentPoint`), sent into the
normalization of the gluing of that segment by `TreeCurve.smoothingNormalizationMap` and
`TrajectoryDomain.glueSmoothingIso`, and then into the glued segment by `gluedSegmentIso`. -/
def gluedSegmentPoint (α : A)
    (p : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    Σ _ : (g.gluedSegment hr α).V, OnePoint ℂ :=
  g.gluedSegmentIso hr α (TrajectoryDomain.glueSmoothingIso
    (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
    (TrajectoryDomain.segmentParam_nonneg _ g.glueBreakParam_nonneg)
    ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).toTreeCurve.smoothingNormalizationMap _ _
      (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).eq_of_det_specialVector_eq_zero
      (g.deformSegmentPoint α p)))

theorem gluedSegmentPoint_def (α : A)
    (p : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    g.gluedSegmentPoint hr α p =
      g.gluedSegmentIso hr α (TrajectoryDomain.glueSmoothingIso
        (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
        (TrajectoryDomain.segmentParam_nonneg _ g.glueBreakParam_nonneg)
        ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).toTreeCurve.smoothingNormalizationMap _ _
          (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
            (g.deformStart_lt_deformStop α)).eq_of_det_specialVector_eq_zero
          (g.deformSegmentPoint α p))) :=
  (rfl)

/-- **The class of a point of the segment in the glued domain.** The class of
`g.gluedSegmentPoint hr α p` in the glued curve of the glued segment, read in the glued curve of
`g.glueDomain hr`, is the image under `TrajectoryDomain.glueIncl` of the moved domain of the point
of `x.domain` of the same component and coordinate as `p`. -/
theorem restrictGluedIncl_mk_gluedSegmentPoint (α : A)
    (p : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    (g.glueDomain hr).data.restrictGluedIncl
        ((g.glueDomain hr).segmentSet (g.glueStart hr α) (g.glueStop hr α))
        (Quotient.mk _ (g.gluedSegmentPoint hr α p)) =
      TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg
        (⟨p.1.val, p.2⟩ : Σ _ : g.deformDomain.V, OnePoint ℂ) := by
  have h1 : Quotient.mk _ (g.gluedSegmentPoint hr α p) =
      (g.gluedSegmentIso hr α).toIso.gluedCurveHomeomorph (TrajectoryDomain.glueIncl
        (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
        (TrajectoryDomain.segmentParam_nonneg _ g.glueBreakParam_nonneg)
        (g.deformSegmentPoint α p)) := by
    rw [TrajectoryDomain.glueIncl_def, TreeCurve.smoothingIncl_def]
    -- `erw`: the flags of `x.domain` are those of `g.deformDomain` only after unfolding
    -- `deformDomain`, so `rw` does not see the terms as type correct.
    erw [NodalGluing.Iso.gluedCurveHomeomorph_mk, NodalGluing.Iso.gluedCurveHomeomorph_mk]
    rw [AuxiliaryIso.coe_toIso, AuxiliaryIso.coe_toIso, gluedSegmentPoint_def]
  erw [h1]
  rw [restrictGluedIncl_gluedCurveHomeomorph_gluedSegmentIso_glueIncl,
    segmentIncl_deformSegmentPoint]

/-- **At the gluing parameter `0`, a point of the segment is itself in the glued domain.** At the
gluing parameter `0`, the class of `gluedSegmentPoint hr α p` in the glued curve of the glued
segment, read in the glued curve of `glueDomain hr` and carried to `x.domain` by the
homeomorphism of glued curves of `glueDomainZeroIso`, is the class of the point of `x.domain` of
the same component and coordinate as `p`. -/
theorem gluedCurveHomeomorph_glueDomainZeroIso_restrictGluedIncl_mk_gluedSegmentPoint (α : A)
    (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
      (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
      ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
        (0 : x.GluingParam).nodeParam) r)
    (p : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    (glueDomainZeroIso hr).toIso.gluedCurveHomeomorph
        (((0 : x.GluingParam).glueDomain hr).data.restrictGluedIncl
          (((0 : x.GluingParam).glueDomain hr).segmentSet ((0 : x.GluingParam).glueStart hr α)
            ((0 : x.GluingParam).glueStop hr α))
          (Quotient.mk _ ((0 : x.GluingParam).gluedSegmentPoint hr α p))) =
      Quotient.mk _ (⟨p.1.val, p.2⟩ : Σ _ : x.domain.V, OnePoint ℂ) := by
  rw [restrictGluedIncl_mk_gluedSegmentPoint, glueDomainZeroIso_def]
  -- Composed as a term: the nodes of `x.domain` are those of the moved domain only up to
  -- unfolding `deformDomain`, so `rw` cannot use the lemma; the cast along `deformDomain_zero`
  -- is then the identity.
  exact TrajectoryDomain.gluedCurveHomeomorph_glueIsoOfEqZero_glueIncl _ _ _ _ _ _

/-- An admissible position of an extra mark, read in the segment of the moved domain, lies off the
square-root cores of that segment and is no flag point of a node with vanishing gluing
parameter. -/
theorem deformSegmentPoint_mem_offSqrtCores_diff_zeroFlagPoints {α : A} {r : ℕ}
    {w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ} (hw : w ∈ g.admissibleMarks α r) (j : Fin r) :
    g.deformSegmentPoint α (w j) ∈
      (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).offSqrtCores
        (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).centeredCoord
        ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).glueParam
          (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α) g.glueBreakParam)
          (g.nodeParam ∘ Subtype.val)) \
      (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).zeroFlagPoints
        (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).specialVector
        ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).glueParam
          (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α) g.glueBreakParam)
          (g.nodeParam ∘ Subtype.val)) := by
  refine ⟨TrajectoryDomain.mem_offSqrtCores_segment _ (hw.1 j), fun hz ↦ ?_⟩
  apply TreeCurve.marking_point_notMem_zeroFlagPoints
    (m := (g.deformSegmentMarking α w hw).reindex Function.Embedding.inr) _ j
  rwa [Marking.point_reindex, Function.Embedding.inr_apply, deformSegmentMarking_point_inr]

/-- The point of an admissible position of an extra mark in the glued segment is the image, under
`TrajectoryDomain.glueSmoothingIso` and `gluedSegmentIso`, of the mark of the smoothed segment
given by `TreeCurve.smoothingMarking` for the extra marks of `deformSegmentMarking`. -/
private theorem gluedSegmentPoint_eq_smoothingMarking_point {α : A} {r : ℕ}
    {w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ} (hw : w ∈ g.admissibleMarks α r) (j : Fin r) :
    g.gluedSegmentPoint hr α (w j) =
      g.gluedSegmentIso hr α (TrajectoryDomain.glueSmoothingIso
        (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
        (TrajectoryDomain.segmentParam_nonneg _ g.glueBreakParam_nonneg)
        ((TreeCurve.smoothingMarking
          (m := (g.deformSegmentMarking α w hw).reindex Function.Embedding.inr) _
          (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
          (TreeCurve.eq_of_det_specialVector_eq_zero _)
          fun k ↦ by
            rw [Marking.point_reindex, Function.Embedding.inr_apply,
              deformSegmentMarking_point_inr]
            exact (g.deformSegmentPoint_mem_offSqrtCores_diff_zeroFlagPoints hw k).1).point
          j)) := by
  rw [gluedSegmentPoint_def, TreeCurve.smoothingMarking_point, Marking.point_reindex,
    Function.Embedding.inr_apply, deformSegmentMarking_point_inr]

/-- Admissible positions of extra marks give pairwise distinct points of the glued segment, by
`TreeCurve.smoothingMarking`. -/
private theorem gluedSegmentPoint_injective {α : A} {r : ℕ}
    {w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ} (hw : w ∈ g.admissibleMarks α r) :
    Function.Injective fun j ↦ g.gluedSegmentPoint hr α (w j) := by
  intro j k hjk
  simp only [g.gluedSegmentPoint_eq_smoothingMarking_point hr hw,
    EmbeddingLike.apply_eq_iff_eq] at hjk
  exact Marking.point_injective _ hjk

/-- The point of an admissible position of an extra mark in the glued segment is no flag point,
by `TreeCurve.smoothingMarking`. -/
private theorem gluedSegmentPoint_notMem_flagPointSet {α : A} {r : ℕ}
    {w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ} (hw : w ∈ g.admissibleMarks α r) (j : Fin r) :
    g.gluedSegmentPoint hr α (w j) ∉ flagPointSet (g.gluedSegment hr α).data := by
  rw [g.gluedSegmentPoint_eq_smoothingMarking_point hr hw, AuxiliaryIso.apply_mem_flagPointSet_iff,
    AuxiliaryIso.apply_mem_flagPointSet_iff]
  exact Marking.point_notMem_flagPointSet _ j

/-- The point of an admissible position of an extra mark in the glued segment is neither of the
two marks of the glued segment
(`TrajectoryDomain.glueIncl_ne_glueIncl_specialPoint_of_forall_ne`). -/
private theorem gluedSegmentPoint_ne_marking_point {α : A} {r : ℕ}
    {w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ} (hw : w ∈ g.admissibleMarks α r) (j : Fin r) (l : Fin 2) :
    g.gluedSegmentPoint hr α (w j) ≠ (g.gluedSegment hr α).marking.point l := by
  have hP := (g.deformSegmentPoint_mem_offSqrtCores_diff_zeroFlagPoints hw j).1
  have hr' := (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α)
    hr).choose_spec
  intro heq
  rw [← (g.gluedSegmentIso hr α).apply_point l, gluedSegmentPoint_def,
    EmbeddingLike.apply_eq_iff_eq] at heq
  refine TrajectoryDomain.glueIncl_ne_glueIncl_specialPoint_of_forall_ne
    (h := TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
    (TrajectoryDomain.segmentParam_nonneg _ g.glueBreakParam_nonneg) hr'
    (hr'.offSqrtCores_subset_offNecks hP) (hw.2.1 j) (σ := .inr l) (by simp) ?_
  rw [Marking.specialPoint_inr, TrajectoryDomain.glueIncl_marking_point,
    TrajectoryDomain.glueIncl_def, TreeCurve.smoothingIncl_def]
  -- `erw`, as in `restrictGluedIncl_mk_gluedSegmentPoint`: the flags of `x.domain` are those of
  -- `g.deformDomain` only after unfolding.
  erw [NodalGluing.Iso.gluedCurveHomeomorph_mk]
  rw [AuxiliaryIso.coe_toIso]
  exact congrArg (Quotient.mk _) heq

/-- **The marking of the glued segment by the extra marks.** For admissible positions `w` of `r`
extra marks (`admissibleMarks`), the marks of the glued segment `g.gluedSegment hr α` labelled by
`Fin 2 ⊕ Fin r`: the label `inl l` marks the mark `l` of the glued segment, and the label `inr j`
the point `g.gluedSegmentPoint hr α (w j)` (`TauCeti.NodalGluing.Marking.sumElim`). -/
def gluedMarking (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) :
    Marking (g.gluedSegment hr α).data (Fin 2 ⊕ Fin r) :=
  (g.gluedSegment hr α).marking.sumElim (fun j ↦ g.gluedSegmentPoint hr α (w j))
    (g.gluedSegmentPoint_injective hr hw) fun j ↦
      ⟨g.gluedSegmentPoint_notMem_flagPointSet hr hw j,
        g.gluedSegmentPoint_ne_marking_point hr hw j⟩

/-- The mark `inl l` of `gluedMarking` is the mark `l` of the glued segment. -/
@[simp]
theorem gluedMarking_point_inl (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) (l : Fin 2) :
    (g.gluedMarking hr α w hw).point (.inl l) = (g.gluedSegment hr α).marking.point l :=
  Marking.point_sumElim_inl ..

/-- The mark `inr j` of `gluedMarking` is the point of `w j` in the glued segment. -/
@[simp]
theorem gluedMarking_point_inr (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) (j : Fin r) :
    (g.gluedMarking hr α w hw).point (.inr j) = g.gluedSegmentPoint hr α (w j) :=
  Marking.point_sumElim_inr ..

/-- Forgetting the extra marks of `gluedMarking` gives back the marking of the glued segment. -/
@[simp]
theorem reindex_inl_gluedMarking (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) :
    (g.gluedMarking hr α w hw).reindex .inl = (g.gluedSegment hr α).marking :=
  Marking.reindex_inl_sumElim ..

/-- The special points of a component for `gluedMarking` are those for the marking of the glued
segment, together with the extra marks that lie on that component. -/
@[simp]
theorem specialPoints_gluedMarking (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) (i : (g.gluedSegment hr α).V) :
    (g.gluedMarking hr α w hw).specialPoints i =
      (g.gluedSegment hr α).marking.specialPoints i ∪
        Sigma.mk (β := fun _ ↦ OnePoint ℂ) i ⁻¹'
          Set.range fun j ↦ g.gluedSegmentPoint hr α (w j) :=
  Marking.specialPoints_sumElim ..

/-- **The class of the mark `inr j` in the glued domain.** The class of the mark `inr j` of
`gluedMarking` in the glued curve of the glued segment, read in the glued curve of
`g.glueDomain hr`, is the image under `TrajectoryDomain.glueIncl` of the moved domain of the point
of `x.domain` of the same component and coordinate as `w j`. -/
theorem restrictGluedIncl_mk_gluedMarking_point_inr (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) (j : Fin r) :
    (g.glueDomain hr).data.restrictGluedIncl
        ((g.glueDomain hr).segmentSet (g.glueStart hr α) (g.glueStop hr α))
        (Quotient.mk _ ((g.gluedMarking hr α w hw).point (.inr j))) =
      TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg
        (⟨(w j).1.val, (w j).2⟩ : Σ _ : g.deformDomain.V, OnePoint ℂ) := by
  rw [gluedMarking_point_inr, restrictGluedIncl_mk_gluedSegmentPoint]

/-! ### The smoothing of the marked segment of the moved domain -/

include hr in
/-- **The marks of the segment of the moved domain lie off the square-root cores**, in the centred
coordinates of the segment and at its gluing parameters: the two marks since radii fit the necks
of the segment (`TrajectoryDomain.exists_neckDiscs_segment`), and the extra marks since their
positions are admissible. -/
theorem deformSegmentMarking_point_mem_offSqrtCores (α : A) {r : ℕ}
    {w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ} (hw : w ∈ g.admissibleMarks α r) (l : Fin 2 ⊕ Fin r) :
    (g.deformSegmentMarking α w hw).point l ∈
      (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).offSqrtCores
        (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).centeredCoord
        ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).glueParam
          (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α) g.glueBreakParam)
          (g.nodeParam ∘ Subtype.val)) := by
  rcases l with l | j
  · rw [deformSegmentMarking_point_inl]
    have := (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α)
      hr).choose_spec.mk_specialPoint_mem_offSqrtCores (p := .inr l) (by simp)
    rwa [TreeCurve.ofHomogeneous_specialVector, Marking.specialPoint_inr, Sigma.eta] at this
  · rw [deformSegmentMarking_point_inr]
    exact (g.deformSegmentPoint_mem_offSqrtCores_diff_zeroFlagPoints hw j).1

include hr in
/-- Radii fit the necks of the segment of the moved domain marked by `deformSegmentMarking`, in
its centred coordinates and with its vectors, at the gluing parameters of the segment
(`TreeCurve.exists_neckDiscs_withMarking`). -/
theorem exists_neckDiscs_withMarking_deformSegmentMarking (α : A) {r : ℕ}
    {w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ} (hw : w ∈ g.admissibleMarks α r) :
    ∃ ρ, ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
          (g.deformSegmentMarking α w hw)).NeckDiscs
      ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
          (g.deformSegmentMarking α w hw)).centeredCoord
      ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
          (g.deformSegmentMarking α w hw)).specialVector
      ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).glueParam
        (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α) g.glueBreakParam)
        (g.nodeParam ∘ Subtype.val)) ρ :=
  TreeCurve.exists_neckDiscs_withMarking _
    (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
    (g.deformSegmentMarking_point_mem_offSqrtCores hr α hw)

include hr in
/-- Radii fit the necks of the segment of the moved domain marked by `deformSegmentMarking`, in
the centred coordinates of the segment and with the vectors of the marked segment, at the gluing
parameters of the segment: `exists_neckDiscs_withMarking_deformSegmentMarking`, since marking the
segment does not change its centred coordinates (`TreeCurve.centeredCoord_withMarking`). -/
theorem exists_neckDiscs_withMarking_deformSegmentMarking_centeredCoord (α : A) {r : ℕ}
    {w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ} (hw : w ∈ g.admissibleMarks α r) :
    ∃ ρ, ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
          (g.deformSegmentMarking α w hw)).NeckDiscs
      (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).centeredCoord
      ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
          (g.deformSegmentMarking α w hw)).specialVector
      ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).glueParam
        (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α) g.glueBreakParam)
        (g.nodeParam ∘ Subtype.val)) ρ := by
  simpa only [TreeCurve.centeredCoord_withMarking] using
    g.exists_neckDiscs_withMarking_deformSegmentMarking hr α hw

/-- **The marks of the smoothed marked segment go to the marks of the marked glued segment.**
The isomorphism `TrajectoryDomain.glueSmoothingIso` of the segment of the moved domain, followed
by `gluedSegmentIso`, sends the mark of each label of `TreeCurve.smoothingMarking` of
`deformSegmentMarking` at `w` to the mark of the same label of `gluedMarking` at `w`. -/
theorem glueSmoothingIso_trans_gluedSegmentIso_smoothingMarking_point (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) (l : Fin 2 ⊕ Fin r) :
    ((TrajectoryDomain.glueSmoothingIso
        (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
        (TrajectoryDomain.segmentParam_nonneg _ g.glueBreakParam_nonneg)).trans
          (g.gluedSegmentIso hr α)).toIso
        ((TreeCurve.smoothingMarking _
          (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
          (TreeCurve.eq_of_det_specialVector_eq_zero _)
          (g.deformSegmentMarking_point_mem_offSqrtCores hr α hw)).point l) =
      (g.gluedMarking hr α w hw).point l := by
  rw [AuxiliaryIso.coe_toIso, AuxiliaryIso.trans_apply, TreeCurve.smoothingMarking_point]
  rcases l with l | j
  · rw [deformSegmentMarking_point_inl, TreeCurve.smoothingNormalizationMap_marking_point,
      TreeCurve.Iso.apply_point, gluedMarking_point_inl]
    -- Not `rw`: the flags of `x.domain` are those of `g.deformDomain` only after unfolding
    -- `deformDomain`, as in `restrictGluedIncl_mk_gluedSegmentPoint`.
    exact (g.gluedSegmentIso hr α).apply_point l
  · rw [deformSegmentMarking_point_inr, gluedMarking_point_inr, gluedSegmentPoint_def]

/-- **The smoothing of the marked segment of the moved domain is the marked glued segment.** For
admissible positions `w` of `r` extra marks, the segment of the moved domain `g.deformDomain`
between `g.deformStart α` and `g.deformStop α`, marked by `deformSegmentMarking` and smoothed at
the gluing parameters of the segment in its centred coordinates and with its vectors, is
isomorphic to the glued segment `g.gluedSegment hr α` marked by `gluedMarking`. It is
`TreeCurve.smoothingWithMarkingIso`, followed by `TrajectoryDomain.glueSmoothingIso` and
`gluedSegmentIso` of the segment (`gluedMarkingIso_smoothingNormalizationMap`). -/
def gluedMarkingIso (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) :
    (((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
          (g.deformSegmentMarking α w hw)).smoothing
      ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).glueParam
        (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α) g.glueBreakParam)
        (g.nodeParam ∘ Subtype.val))
      (g.exists_neckDiscs_withMarking_deformSegmentMarking hr α hw)
      (TreeCurve.eq_of_det_specialVector_eq_zero _)).Iso
      ((g.gluedSegment hr α).toTreeCurve.withMarking (g.gluedMarking hr α w hw)) :=
  (TreeCurve.smoothingWithMarkingIso _
      (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
      (TreeCurve.eq_of_det_specialVector_eq_zero _) _ _
      (g.deformSegmentMarking_point_mem_offSqrtCores hr α hw)).trans
    (TreeCurve.Iso.mk' ((TrajectoryDomain.glueSmoothingIso
        (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
        (TrajectoryDomain.segmentParam_nonneg _ g.glueBreakParam_nonneg)).trans
          (g.gluedSegmentIso hr α)).toIso
      (g.glueSmoothingIso_trans_gluedSegmentIso_smoothingMarking_point hr α w hw))

/-- `gluedMarkingIso` is `TreeCurve.smoothingWithMarkingIso`, followed by the isomorphism of marked
trees given by `TrajectoryDomain.glueSmoothingIso` and `gluedSegmentIso` of the segment. -/
theorem gluedMarkingIso_def (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) :
    g.gluedMarkingIso hr α w hw =
      (TreeCurve.smoothingWithMarkingIso _
          (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
          (TreeCurve.eq_of_det_specialVector_eq_zero _) _ _
          (g.deformSegmentMarking_point_mem_offSqrtCores hr α hw)).trans
        (TreeCurve.Iso.mk' ((TrajectoryDomain.glueSmoothingIso
            (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
            (TrajectoryDomain.segmentParam_nonneg _ g.glueBreakParam_nonneg)).trans
              (g.gluedSegmentIso hr α)).toIso
          (g.glueSmoothingIso_trans_gluedSegmentIso_smoothingMarking_point hr α w hw)) :=
  (rfl)

/-- **`gluedMarkingIso` on the image of a point of the segment.** The isomorphism `gluedMarkingIso`
sends the image of a point `p` of the segment of the moved domain under
`TreeCurve.smoothingNormalizationMap` of the marked segment to its image under that of the
segment, followed by `TrajectoryDomain.glueSmoothingIso` and `gluedSegmentIso`. -/
theorem gluedMarkingIso_smoothingNormalizationMap (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r)
    (p : Σ _ : (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).V, OnePoint ℂ) :
    g.gluedMarkingIso hr α w hw
        (((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
            (g.deformSegmentMarking α w hw)).smoothingNormalizationMap _
          (g.exists_neckDiscs_withMarking_deformSegmentMarking hr α hw)
          (TreeCurve.eq_of_det_specialVector_eq_zero _) p) =
      g.gluedSegmentIso hr α (TrajectoryDomain.glueSmoothingIso
        (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
        (TrajectoryDomain.segmentParam_nonneg _ g.glueBreakParam_nonneg)
        ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).toTreeCurve.smoothingNormalizationMap _ _
          (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
            (g.deformStart_lt_deformStop α)).eq_of_det_specialVector_eq_zero p)) := by
  rw [gluedMarkingIso_def, AuxiliaryIso.trans_apply, TreeCurve.Iso.coe_mk',
    AuxiliaryIso.coe_toIso, AuxiliaryIso.trans_apply]
  -- Not `rw`: as in `gluedMarkingIso`, the flags of `x.domain` are those of `g.deformDomain`
  -- only after unfolding, so the rewrite is not type correct.
  exact congrArg (fun q ↦ g.gluedSegmentIso hr α (TrajectoryDomain.glueSmoothingIso _ _ q))
    (TreeCurve.smoothingWithMarkingIso_smoothingNormalizationMap _ _ _ _ _ _ p)

/-- `gluedMarkingIso` sends the image of the point `p` of the segment of `x.domain`, read in the
segment of the moved domain (`deformSegmentPoint`), under `TreeCurve.smoothingNormalizationMap`
of the marked segment, to its point `gluedSegmentPoint` in the glued segment. -/
theorem gluedMarkingIso_smoothingNormalizationMap_deformSegmentPoint (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r)
    (p : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    g.gluedMarkingIso hr α w hw
        (((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
            (g.deformSegmentMarking α w hw)).smoothingNormalizationMap _
          (g.exists_neckDiscs_withMarking_deformSegmentMarking hr α hw)
          (TreeCurve.eq_of_det_specialVector_eq_zero _) (g.deformSegmentPoint α p)) =
      g.gluedSegmentPoint hr α p := by
  rw [gluedMarkingIso_smoothingNormalizationMap, gluedSegmentPoint_def]

/-! ### Small gluing parameters give admissible positions -/

section Eventually

open Filter Topology Matrix

variable (x) in
/-- **The centred coordinate at a moved flag point tends to the unmoved one.** Along small gluing
parameters (`nearZero`), the centred matrix of the moved flag point
`x.domain.stratumPoint g.y (.inl e)` of a branch `e` tends to that of the flag point of `e`.
The centred matrix is continuous on `ℂ`, and the parameters of the slice vanish at the special
points at `∞` (`TrajectoryDomain.eq_zero_of_mem_stratumSlice_of_eq_infty`), so this is
`StableCurve.TreeCurve.tendsto_comp_stratumPoint_nhdsWithin`. -/
theorem tendsto_centeredMatrix_stratumPoint (e : x.domain.Flag × Bool) :
    Tendsto (fun g : x.GluingParam ↦ OnePoint.centeredMatrix (x.domain.stratumPoint g.y (.inl e)))
      (nearZero x) (𝓝 (OnePoint.centeredMatrix (x.domain.marking.specialPoint (.inl e)).2)) :=
  (StableCurve.TreeCurve.tendsto_comp_stratumPoint_nhdsWithin (G := OnePoint.centeredMatrix)
      (by simp only [OnePoint.centeredMatrix_coe]; fun_prop) (.inl e)).comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_y_nearZero x, .of_forall fun g _ hq ↦
      TrajectoryDomain.eq_zero_of_mem_stratumSlice_of_eq_infty g.y_mem_stratumSlice hq⟩)

/-- The condition of `TreeCurve.offSqrtCores` at one branch `e`, for the moved flag point of `e`
and the gluing parameter of `e.1`, holds for small gluing parameters and points near a point
`z₀` other than the flag point of `e`. Since the condition does not change when the homogeneous
coordinates are scaled, it may be read on coordinates that are continuous at `z₀`
(`OnePoint.exists_contMDiffAt_toHomogeneous_eq_smul`); at the limit the gluing parameter is `0`
and the first coordinate is not
(`OnePoint.adjugate_centeredMatrix_mulVec_toHomogeneous_zero_eq_zero_iff`). -/
private theorem eventually_norm_mul_sq_lt_sq (e : x.domain.Flag × Bool) {z₀ : OnePoint ℂ}
    (hz₀ : z₀ ≠ (x.domain.marking.specialPoint (.inl e)).2) :
    ∀ᶠ p : x.GluingParam × OnePoint ℂ in nearZero x ×ˢ 𝓝 z₀,
      ‖x.domain.glueParam p.1.breakParam p.1.nodeParam e.1‖ *
          ‖(adjugate (OnePoint.centeredMatrix (x.domain.stratumPoint p.1.y (.inl e))) *ᵥ
            OnePoint.toHomogeneous p.2) 1‖ ^ 2 <
        ‖(adjugate (OnePoint.centeredMatrix (x.domain.stratumPoint p.1.y (.inl e))) *ᵥ
            OnePoint.toHomogeneous p.2) 0‖ ^ 2 := by
  obtain ⟨u, hu, hev⟩ := OnePoint.exists_contMDiffAt_toHomogeneous_eq_smul (𝕜 := ℂ) 0 z₀
  have hτ : Tendsto (fun g : x.GluingParam ↦ x.domain.glueParam g.breakParam g.nodeParam e.1)
      (nearZero x) (𝓝 0) :=
    tendsto_pi_nhds.1 (tendsto_glueParam_nearZero x) e.1
  have hc : Continuous fun q : Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ) ↦ adjugate q.1 *ᵥ q.2 :=
    continuous_fst.matrix_adjugate.matrix_mulVec continuous_snd
  have hv := (hc.tendsto _).comp (((tendsto_centeredMatrix_stratumPoint x e).comp
    (tendsto_fst (g := 𝓝 z₀))).prodMk_nhds (hu.continuousAt.tendsto.comp tendsto_snd))
  have hS : IsOpen {q : ℂ × (Fin 2 → ℂ) | ‖q.1‖ * ‖q.2 1‖ ^ 2 < ‖q.2 0‖ ^ 2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h0 : (adjugate (OnePoint.centeredMatrix (x.domain.marking.specialPoint (.inl e)).2) *ᵥ
      u z₀) 0 ≠ 0 := by
    obtain ⟨c, -, hcu⟩ := hev.self_of_nhds
    have h := OnePoint.adjugate_centeredMatrix_mulVec_toHomogeneous_zero_eq_zero_iff.not.2 hz₀
    rw [hcu, mulVec_smul, Pi.smul_apply, smul_eq_mul] at h
    exact right_ne_zero_of_mul h
  filter_upwards [((hτ.comp tendsto_fst).prodMk_nhds hv) (hS.mem_nhds (by
      simpa using pow_pos (norm_pos_iff.2 h0) 2)),
    tendsto_snd.eventually hev] with p hp ⟨c, hc, hpc⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply] at hp
  rw [hpc, mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  calc _ = ‖c‖ ^ 2 * (‖x.domain.glueParam p.1.breakParam p.1.nodeParam e.1‖ *
        ‖(adjugate (OnePoint.centeredMatrix (x.domain.stratumPoint p.1.y (.inl e))) *ᵥ
          u p.2) 1‖ ^ 2) := by ring
    _ < ‖c‖ ^ 2 * ‖(adjugate (OnePoint.centeredMatrix (x.domain.stratumPoint p.1.y (.inl e))) *ᵥ
          u p.2) 0‖ ^ 2 := mul_lt_mul_of_pos_left hp (by positivity)

/-- **Positions near distinct non-special points are admissible for small gluing parameters**
([Pardon2016], §C.1). Let `w₀` be pairwise distinct points of the segment of a datum `α`, none of
them, read in `x.domain`, a special point of its component. Then for all small gluing parameters
`g` (`nearZero`) and all positions `w` near `w₀`, the positions `w` are admissible for `g`
(`admissibleMarks`). -/
theorem eventually_mem_admissibleMarks (α : A) {r : ℕ}
    {w₀ : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ}
    (hw₀ : Function.Injective w₀)
    (hsp : ∀ j, (w₀ j).2 ∉ x.domain.marking.specialPoints (w₀ j).1.val) :
    ∀ᶠ p in nearZero x ×ˢ 𝓝 w₀, p.2 ∈ p.1.admissibleMarks α r := by
  have hne (j : Fin r) (q : x.domain.Flag × Bool ⊕ Fin 2)
      (hq : (x.domain.marking.specialPoint q).1 = (w₀ j).1.val) :
      (w₀ j).2 ≠ (x.domain.marking.specialPoint q).2 := fun h' ↦
    hsp j (by rw [h', ← hq]; exact Marking.specialPoint_snd_mem_specialPoints _ _)
  have hfst : ∀ᶠ w in 𝓝 w₀, ∀ j, (w j).1 = (w₀ j).1 := eventually_all.2 fun j ↦
    (continuous_apply j).continuousAt.preimage_mem_nhds
      ((isOpen_sigma_fst_preimage {(w₀ j).1}).mem_nhds rfl)
  have hsnd (j : Fin r) : Tendsto (fun p : x.GluingParam × (Fin r → Σ _ :
      (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) ↦ (p.2 j).2)
      (nearZero x ×ˢ 𝓝 w₀) (𝓝 (w₀ j).2) :=
    (((continuous_sigma fun _ ↦ continuous_id).comp (continuous_apply j)).tendsto w₀).comp
      tendsto_snd
  -- Off the square-root cores, read on the branches of `x.domain`.
  have h1 : ∀ᶠ p in nearZero x ×ˢ 𝓝 w₀, ∀ j, ∀ e : x.domain.Flag × Bool,
      (x.domain.marking.specialPoint (.inl e)).1 = (w₀ j).1.val →
      ‖x.domain.glueParam p.1.breakParam p.1.nodeParam e.1‖ *
          ‖(adjugate (OnePoint.centeredMatrix (x.domain.stratumPoint p.1.y (.inl e))) *ᵥ
            OnePoint.toHomogeneous (p.2 j).2) 1‖ ^ 2 <
        ‖(adjugate (OnePoint.centeredMatrix (x.domain.stratumPoint p.1.y (.inl e))) *ᵥ
            OnePoint.toHomogeneous (p.2 j).2) 0‖ ^ 2 :=
    eventually_all.2 fun j ↦ eventually_all.2 fun e ↦ by
      by_cases he : (x.domain.marking.specialPoint (.inl e)).1 = (w₀ j).1.val
      · exact ((tendsto_fst.prodMk (hsnd j)).eventually
          (eventually_norm_mul_sq_lt_sq e (hne j _ he))).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ absurd h he
  -- Off the moved special points of `x.domain`.
  have h2 : ∀ᶠ p in nearZero x ×ˢ 𝓝 w₀, ∀ j, ∀ q : x.domain.Flag × Bool ⊕ Fin 2,
      (x.domain.marking.specialPoint q).1 = (w₀ j).1.val →
      (p.2 j).2 ≠ x.domain.stratumPoint p.1.y q :=
    eventually_all.2 fun j ↦ eventually_all.2 fun q ↦ by
      by_cases hq : (x.domain.marking.specialPoint q).1 = (w₀ j).1.val
      · exact ((hsnd j).prodMk_nhds
          ((tendsto_stratumPoint_nearZero x q).comp (tendsto_fst (g := 𝓝 w₀))) |>.eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds (hne j q hq))).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ absurd h hq
  filter_upwards [tendsto_snd.eventually hfst, h1, h2,
    tendsto_snd.eventually (TauCeti.isOpen_setOf_injective.mem_nhds hw₀)] with
    p hf h1 h2 hinj
  obtain ⟨g, w⟩ := p
  rw [mem_admissibleMarks_iff]
  refine ⟨fun j ↦ TreeCurve.mem_offSqrtCores_iff.2 fun e _ hcomp ↦ ?_, fun j s hs ↦ ?_, hinj⟩
  · -- The branches, centred coordinates and gluing parameters of the moved domain are those of
    -- `x.domain`, with the flag points moved.
    have hτ := congrFun (g.glueParam_deformDomain g.nodeParam) e.1
    rw [g.centeredCoord_deformDomain e, hτ]
    exact h1 j e (((congrArg Sigma.fst (specialPoint_deformDomain g (.inl e))).symm.trans
      hcomp).trans (congrArg Subtype.val (hf j)))
  · -- A special point of the segment of the moved domain is a special point of the moved domain.
    have h := congrArg (g.deformDomain.segmentIncl _ _ (g.deformStart_lt_deformStop α)) hs
    rw [segmentIncl_deformSegmentPoint] at h
    obtain ⟨q, hq⟩ := TrajectoryDomain.exists_segmentIncl_specialPoint_eq_specialPoint
      (g.deformStart_lt_deformStop α) s
    rw [hq] at h
    obtain ⟨h₁, h₂⟩ := Sigma.ext_iff.1 (h.trans (specialPoint_deformDomain g q))
    exact h2 j q (h₁.symm.trans (congrArg Subtype.val (hf j))) (eq_of_heq h₂)

/-- **The extra marks are admissible for small gluing parameters** ([Pardon2016], §C.1): for all
small gluing parameters `g` (`nearZero`) and all positions `w` near the positions
`(x.marking α).point ∘ Sum.inr` of the extra marks of the datum `α`, the positions `w` are
admissible for `g` (`admissibleMarks`), so that `gluedMarking` marks the glued segment by them. -/
theorem eventually_marking_mem_admissibleMarks (α : A) :
    ∀ᶠ p in nearZero x ×ˢ 𝓝 ((x.marking α).point ∘ Sum.inr),
      p.2 ∈ p.1.admissibleMarks α α.val.2.r :=
  eventually_mem_admissibleMarks α ((x.marking α).point_injective.comp Sum.inr_injective)
    fun k ↦ by
      simpa only [TrajectoryDomain.snd_segmentIncl, TrajectoryDomain.fst_segmentIncl,
        Function.comp_apply] using
        x.segmentIncl_marking_point_inr_notMem_specialPoints α k

end Eventually

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
