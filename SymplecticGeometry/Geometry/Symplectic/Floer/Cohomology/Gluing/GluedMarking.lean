/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.GluedSegment
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks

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
`TrajectoryDomain.glueIncl` of the moved domain (`restrictGluedIncl_mk_gluedSegmentPoint`).

For these images to form a `Marking`, the positions `w` must be admissible (`admissibleMarks`):
each `w j` lies off the square-root cores of the necks (`TreeCurve.offSqrtCores`), no `w j` is a
special point of the segment of the moved domain, and the `w j` are pairwise distinct. These
conditions do not involve the radii of `hr`, which are only known to exist. Off the square-root
cores the map into the smoothed tree is injective (`TreeCurve.injOn_smoothingIncl`) and misses the
flag points (`TreeCurve.NeckDiscs.smoothingNormalizationMap_notMem_flagPointSet`), and a point
there that is not a special point does not meet the two marks
(`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_specialPoint_iff`).

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.deformSegmentPoint`: a point of the
  segment of a datum, read in the segment of the moved domain.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.admissibleMarks`: the admissible
  positions of the extra marks.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.gluedSegmentPoint`: a point of the
  segment of a datum, sent into the glued segment.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.gluedMarking`: the marking of the
  glued segment by its two marks and the extra marks at admissible positions.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.gluedMarking_point_inl`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.gluedMarking_point_inr`: the marks.
* `GluingParam.restrictGluedIncl_mk_gluedMarking_point_inr`: the class of an extra mark in the
  glued domain is the image of its position under `TrajectoryDomain.glueIncl`.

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

/-- **The points off the square-root cores, read in the segment.** Let `p` be a point of the
segment of a datum in `x.domain` which, read in the moved domain, lies off the square-root cores
of the necks at the gluing parameters of the glued domain, in the centred coordinates of
`g.deformDomain`. Then `g.deformSegmentPoint α p` lies off the square-root
cores of the segment of `g.deformDomain`, glued at its own parameters: the centred coordinates
and the gluing parameters of the segment are those of `g.deformDomain` at its branches and nodes
(`TreeCurve.centeredCoord_restrict`, `TrajectoryDomain.glueParam_segment`). -/
theorem deformSegmentPoint_mem_offSqrtCores (α : A)
    {p : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ}
    (hp : (⟨p.1.val, p.2⟩ : Σ _ : g.deformDomain.V, OnePoint ℂ) ∈
      g.deformDomain.offSqrtCores g.deformDomain.centeredCoord
        (g.deformDomain.glueParam g.glueBreakParam g.nodeParam)) :
    g.deformSegmentPoint α p ∈
      (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).offSqrtCores
        (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).centeredCoord
        ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).glueParam
          (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α) g.glueBreakParam)
          (g.nodeParam ∘ Subtype.val)) := by
  rw [TreeCurve.mem_offSqrtCores_iff] at hp ⊢
  intro e he hu
  have hc := congrFun (g.deformDomain.toTreeCurve.centeredCoord_restrict
    (g.deformDomain.isConvex_segmentSet (g.deformStart_lt_deformStop α))
    ⟨_, g.deformDomain.cylinders_castPred_mem_segmentSet (g.deformStart_lt_deformStop α)⟩ _) e
  have hτ := congrFun (TrajectoryDomain.glueParam_segment (g.deformStart_lt_deformStop α)
    g.glueBreakParam g.nodeParam) e.1
  -- `erw`: the node parameters `g.nodeParam ∘ Subtype.val` of the segment are typed by the flags
  -- of `x.domain`, which are those of `g.deformDomain` only after unfolding `deformDomain`, so
  -- `rw` does not see the terms as type correct.
  erw [hτ] at he ⊢
  erw [hc]
  have hf : ((serreGraphRestrictHom g.deformDomain.data
      (g.deformDomain.segmentSet (g.deformStart α) (g.deformStop α))).mapE e).1 = e.1.val :=
    congrArg Prod.fst (serreGraphRestrictHom_mapE _ _ e)
  have hp' := hp ((serreGraphRestrictHom _ _).mapE e)
  rw [hf] at hp'
  refine hp' he ?_
  have := congrArg Sigma.fst (g.deformDomain.toTreeCurve.restrictIncl_specialPoint_restrict_inl
    (g.deformDomain.isConvex_segmentSet (g.deformStart_lt_deformStop α))
    ⟨_, g.deformDomain.cylinders_castPred_mem_segmentSet (g.deformStart_lt_deformStop α)⟩
    (g.deformDomain.segmentMarking (g.deformStart_lt_deformStop α)) e)
  rw [TreeCurve.fst_restrictIncl] at this
  rw [← this]
  exact congrArg Subtype.val hu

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
    -- `erw`, as in `deformSegmentPoint_mem_offSqrtCores`: the flags of `x.domain` are those of
    -- `g.deformDomain` only after unfolding.
    erw [NodalGluing.Iso.gluedCurveHomeomorph_mk, NodalGluing.Iso.gluedCurveHomeomorph_mk]
    rw [AuxiliaryIso.coe_toIso, AuxiliaryIso.coe_toIso, gluedSegmentPoint_def]
  erw [h1]
  rw [restrictGluedIncl_gluedCurveHomeomorph_gluedSegmentIso_glueIncl,
    segmentIncl_deformSegmentPoint]

/-- An admissible position of an extra mark, read in the segment of the moved domain, lies off the
square-root cores of that segment and is no flag point of a node with vanishing gluing
parameter. -/
private theorem deformSegmentPoint_mem_offSqrtCores_diff_zeroFlagPoints {α : A} {r : ℕ}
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
  refine ⟨g.deformSegmentPoint_mem_offSqrtCores α (hw.1 j), ?_⟩
  · intro hz
    obtain ⟨e, -, he⟩ := TreeCurve.mem_zeroFlagPoints_iff.1 hz
    rw [TreeCurve.ofHomogeneous_specialVector] at he
    exact hw.2.1 j (.inl e) he

/-- Admissible positions of extra marks give pairwise distinct points of the glued segment:
off the square-root cores, `TreeCurve.smoothingIncl` is injective (`TreeCurve.injOn_smoothingIncl`).
-/
private theorem gluedSegmentPoint_injective {α : A} {r : ℕ}
    {w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ} (hw : w ∈ g.admissibleMarks α r) :
    Function.Injective fun j ↦ g.gluedSegmentPoint hr α (w j) := by
  intro j k hjk
  simp only [gluedSegmentPoint_def, EmbeddingLike.apply_eq_iff_eq] at hjk
  refine hw.2.2 (g.deformSegmentPoint_injective α (TreeCurve.injOn_smoothingIncl
    (h := TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
    (hy := TreeCurve.eq_of_det_specialVector_eq_zero _) (TreeCurve.specialVector_ne_zero _)
    (g.deformSegmentPoint_mem_offSqrtCores_diff_zeroFlagPoints hw j)
    (g.deformSegmentPoint_mem_offSqrtCores_diff_zeroFlagPoints hw k) ?_))
  rw [TreeCurve.smoothingIncl_def, TreeCurve.smoothingIncl_def, hjk]

/-- The point of an admissible position of an extra mark in the glued segment is no flag point
(`TreeCurve.NeckDiscs.smoothingNormalizationMap_notMem_flagPointSet`). -/
private theorem gluedSegmentPoint_notMem_flagPointSet {α : A} {r : ℕ}
    {w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ} (hw : w ∈ g.admissibleMarks α r) (j : Fin r) :
    g.gluedSegmentPoint hr α (w j) ∉ flagPointSet (g.gluedSegment hr α).data := by
  have hP := g.deformSegmentPoint_mem_offSqrtCores_diff_zeroFlagPoints hw j
  have hr' := (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α)
    hr).choose_spec
  rw [gluedSegmentPoint_def, AuxiliaryIso.apply_mem_flagPointSet_iff,
    AuxiliaryIso.apply_mem_flagPointSet_iff]
  exact hr'.smoothingNormalizationMap_notMem_flagPointSet
    (TreeCurve.specialVector_ne_zero _) ⟨hr'.offSqrtCores_subset_offNecks hP.1, hP.2⟩

/-- The point of an admissible position of an extra mark in the glued segment is neither of the
two marks of the glued segment
(`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_specialPoint_iff`).
-/
private theorem marking_point_ne_gluedSegmentPoint {α : A} {r : ℕ}
    {w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ} (hw : w ∈ g.admissibleMarks α r) (l : Fin 2) (j : Fin r) :
    (g.gluedSegment hr α).marking.point l ≠ g.gluedSegmentPoint hr α (w j) := by
  have hP := g.deformSegmentPoint_mem_offSqrtCores_diff_zeroFlagPoints hw j
  have hr' := (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α)
    hr).choose_spec
  intro heq
  rw [← (g.gluedSegmentIso hr α).apply_point l, gluedSegmentPoint_def,
    EmbeddingLike.apply_eq_iff_eq] at heq
  have h2 : TrajectoryDomain.glueIncl
      (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
      (TrajectoryDomain.segmentParam_nonneg _ g.glueBreakParam_nonneg)
      ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).marking.point l) =
    TrajectoryDomain.glueIncl
      (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
      (TrajectoryDomain.segmentParam_nonneg _ g.glueBreakParam_nonneg)
      (g.deformSegmentPoint α (w j)) := by
    rw [TrajectoryDomain.glueIncl_marking_point, TrajectoryDomain.glueIncl_def,
      TreeCurve.smoothingIncl_def]
    -- `erw`, as in `deformSegmentPoint_mem_offSqrtCores`.
    erw [heq, NodalGluing.Iso.gluedCurveHomeomorph_mk]
    rw [AuxiliaryIso.coe_toIso]
  rw [TrajectoryDomain.glueIncl_def, TrajectoryDomain.glueIncl_def] at h2
  have h3 := (TrajectoryDomain.glueSmoothingIso _ _).toIso.gluedCurveHomeomorph.injective h2
  rw [← Marking.specialPoint_inr] at h3
  have hv : (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).marking.specialPoint (.inr l) =
        ⟨((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).marking.specialPoint (.inr l)).1,
        OnePoint.ofHomogeneous ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).specialVector (.inr l))⟩ := by
    rw [TreeCurve.ofHomogeneous_specialVector]
  rw [hv] at h3
  rcases (hr'.smoothingIncl_eq_smoothingIncl_specialPoint_iff
      (TreeCurve.specialVector_ne_zero _) (hr'.offSqrtCores_subset_offNecks hP.1)
      (σ := .inr l) (by simp)).1 h3.symm with h | ⟨f, s, -, h, -⟩
  · rw [TreeCurve.ofHomogeneous_specialVector] at h
    exact hw.2.1 j (.inr l) h
  · rw [TreeCurve.ofHomogeneous_specialVector] at h
    exact hw.2.1 j _ h


/-- **The marking of the glued segment by the extra marks.** For admissible positions `w` of `r`
extra marks (`admissibleMarks`), the marks of the glued segment `g.gluedSegment hr α` labelled by
`Fin 2 ⊕ Fin r`: the label `inl l` marks the mark `l` of the glued segment, and the label `inr j`
the point `g.gluedSegmentPoint hr α (w j)`. -/
def gluedMarking (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) :
    Marking (g.gluedSegment hr α).data (Fin 2 ⊕ Fin r) where
  point := Sum.elim (g.gluedSegment hr α).marking.point fun j ↦ g.gluedSegmentPoint hr α (w j)
  point_injective := (g.gluedSegment hr α).marking.point_injective.sumElim
    (g.gluedSegmentPoint_injective hr hw) (g.marking_point_ne_gluedSegmentPoint hr hw)
  point_notMem_flagPointSet
    | .inl l => (g.gluedSegment hr α).marking.point_notMem_flagPointSet l
    | .inr j => g.gluedSegmentPoint_notMem_flagPointSet hr hw j

/-- The mark `inl l` of `gluedMarking` is the mark `l` of the glued segment. -/
@[simp]
theorem gluedMarking_point_inl (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) (l : Fin 2) :
    (g.gluedMarking hr α w hw).point (.inl l) = (g.gluedSegment hr α).marking.point l :=
  (rfl)

/-- The mark `inr j` of `gluedMarking` is the point of `w j` in the glued segment. -/
@[simp]
theorem gluedMarking_point_inr (α : A) {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) (j : Fin r) :
    (g.gluedMarking hr α w hw).point (.inr j) = g.gluedSegmentPoint hr α (w j) :=
  (rfl)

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

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
