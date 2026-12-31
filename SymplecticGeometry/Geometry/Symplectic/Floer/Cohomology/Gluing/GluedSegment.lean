/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Domain
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Segment.Basic

/-!
# The glued segment of a datum

Let `x` be a thickened trajectory over the stratum `𝔰`, `g : x.GluingParam` a gluing parameter
and `α ∈ A` a datum, whose segment is the segment of `x.domain` between the punctures
`x.start α < x.stop α`. This file says what that segment becomes in the glued domain
`g.glueDomain hr`, after Pardon's Appendix C [Pardon2016].

The two punctures are the ends of the place of `α`, a place above `𝔰`, so the capped solutions
there are cut pairs of `𝔰` (`Stratum.sigma_mk_mem_cuts_of_mem_placesAbove`,
`Stratum.sigma_mk_last_mem_cuts_of_mem_placesAbove`). A break of `x.domain` at either of them is
therefore a cut break (`ThickenedTrajectory.isCutBreak_of_eq_start`,
`ThickenedTrajectory.isCutBreak_of_eq_stop`), whose break parameter is `0`, and the punctures
survive the gluing of the moved domain `g.deformDomain` at `g.glueBreakParam`
(`ThickenedTrajectory.GluingParam.punctureSurvives_deformStart`,
`ThickenedTrajectory.GluingParam.punctureSurvives_deformStop`). No hypothesis on `g` or on the
stratum is needed.

The punctures of the glued domain that they become, `glueStart` and `glueStop`, bound the glued
segment `gluedSegment`, and the general statement `TrajectoryDomain.glueSegmentIso` of
`Glue/Segment/Basic.lean` identifies it with the segment of the moved domain glued at its own
parameters (`gluedSegmentIso`). Under this isomorphism, `TrajectoryDomain.glueIncl` of the
segment is `glueIncl` of the moved domain after `segmentIncl`
(`restrictGluedIncl_gluedCurveHomeomorph_gluedSegmentIso_glueIncl`).

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.deformStart`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.deformStop`: the punctures
  `x.start α` and `x.stop α`, read in the moved domain.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueStart`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueStop`: the punctures of the glued
  domain that bound the segment of `α`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.gluedSegment`: the glued segment.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.gluedSegmentIso`: its isomorphism with
  the gluing of the segment of the moved domain.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.punctureSurvives_deformStart`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.punctureSurvives_deformStop`: the
  punctures of the segment survive the gluing.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueStart_lt_glueStop`.
* `GluingParam.restrictGluedIncl_gluedCurveHomeomorph_gluedSegmentIso_glueIncl`:
  the isomorphism carries `glueIncl` of the segment to `glueIncl` of the moved domain after
  `segmentIncl`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1 and §C.3.
-/

public noncomputable section

open TauCeti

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

/-! ### The breaks at the ends of a segment are cut breaks -/

/-- **A break at the start of the segment of a datum is a cut break.** The capped solution at
`x.start α` is the last end of the place of `α`, a place above `𝔰`, hence a cut pair of `𝔰`. -/
theorem isCutBreak_of_eq_start (α : A) {j : Fin x.domain.length}
    (hj : j.castSucc.succ = x.start α) : x.IsCutBreak j := by
  rw [isCutBreak_iff, hj, x.orbit_start]
  exact ⟨_, Stratum.sigma_mk_last_mem_cuts_of_mem_placesAbove
    (Stratum.atlasIndex.place_mem_placesAbove α.val), rfl⟩

/-- **A break at the stop of the segment of a datum is a cut break.** The capped solution at
`x.stop α` is the first end of the place of `α`, a place above `𝔰`, hence a cut pair of `𝔰`. -/
theorem isCutBreak_of_eq_stop (α : A) {j : Fin x.domain.length}
    (hj : j.castSucc.succ = x.stop α) : x.IsCutBreak j := by
  rw [isCutBreak_iff, hj, x.orbit_stop]
  exact ⟨_, Stratum.sigma_mk_mem_cuts_of_mem_placesAbove
    (Stratum.atlasIndex.place_mem_placesAbove α.val), rfl⟩

namespace GluingParam

variable (g : x.GluingParam)

/-! ### The punctures of the segment in the moved domain -/

/-- **The start of the segment of a datum in the moved domain**: the puncture `x.start α`, read
in `g.deformDomain`, which has the cylinders of `x.domain`. -/
def deformStart (α : A) : Fin (g.deformDomain.length + 2) :=
  Fin.cast (congrArg (· + 2) g.length_deformDomain.symm) (x.start α)

/-- **The stop of the segment of a datum in the moved domain**: the puncture `x.stop α`, read in
`g.deformDomain`. -/
def deformStop (α : A) : Fin (g.deformDomain.length + 2) :=
  Fin.cast (congrArg (· + 2) g.length_deformDomain.symm) (x.stop α)

@[simp]
theorem val_deformStart (α : A) : (g.deformStart α : ℕ) = x.start α :=
  (rfl)

@[simp]
theorem val_deformStop (α : A) : (g.deformStop α : ℕ) = x.stop α :=
  (rfl)

theorem deformStart_lt_deformStop (α : A) : g.deformStart α < g.deformStop α :=
  Fin.lt_def.2 (x.start_lt_stop α)

/-- **The start of the segment of a datum survives the gluing**: a break of the moved domain at
`g.deformStart α` is a cut break, so its parameter `g.glueBreakParam` vanishes. -/
theorem punctureSurvives_deformStart (α : A) :
    TrajectoryDomain.PunctureSurvives g.glueBreakParam (g.deformStart α) :=
  (TrajectoryDomain.punctureSurvives_def _).2 fun _ hj ↦ by
    rw [glueBreakParam_def]
    exact g.breakParam_of_isCutBreak (isCutBreak_of_eq_start α
      (Fin.ext (by simpa [Fin.ext_iff] using hj)))

/-- **The stop of the segment of a datum survives the gluing**: a break of the moved domain at
`g.deformStop α` is a cut break, so its parameter `g.glueBreakParam` vanishes. -/
theorem punctureSurvives_deformStop (α : A) :
    TrajectoryDomain.PunctureSurvives g.glueBreakParam (g.deformStop α) :=
  (TrajectoryDomain.punctureSurvives_def _).2 fun _ hj ↦ by
    rw [glueBreakParam_def]
    exact g.breakParam_of_isCutBreak (isCutBreak_of_eq_stop α
      (Fin.ext (by simpa [Fin.ext_iff] using hj)))

/-! ### The glued segment -/

variable (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
  g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)

/-- **The start of the glued segment of a datum**: the puncture of the glued domain
`g.glueDomain hr` that `g.deformStart α` becomes. -/
def glueStart (α : A) : Fin ((g.glueDomain hr).length + 2) :=
  TrajectoryDomain.gluePunctureIndex hr g.glueBreakParam_nonneg (g.deformStart α)

/-- **The stop of the glued segment of a datum**: the puncture of the glued domain
`g.glueDomain hr` that `g.deformStop α` becomes. -/
def glueStop (α : A) : Fin ((g.glueDomain hr).length + 2) :=
  TrajectoryDomain.gluePunctureIndex hr g.glueBreakParam_nonneg (g.deformStop α)

theorem glueStart_def (α : A) :
    g.glueStart hr α =
      TrajectoryDomain.gluePunctureIndex hr g.glueBreakParam_nonneg (g.deformStart α) :=
  (rfl)

theorem glueStop_def (α : A) :
    g.glueStop hr α =
      TrajectoryDomain.gluePunctureIndex hr g.glueBreakParam_nonneg (g.deformStop α) :=
  (rfl)

/-- The start of the glued segment of a datum is below its stop. -/
theorem glueStart_lt_glueStop (α : A) : g.glueStart hr α < g.glueStop hr α :=
  TrajectoryDomain.gluePunctureIndex_lt_gluePunctureIndex hr g.glueBreakParam_nonneg
    (g.punctureSurvives_deformStart α) (g.punctureSurvives_deformStop α)
    (g.deformStart_lt_deformStop α)

/-- **The glued segment of a datum**: the segment of the glued domain `g.glueDomain hr` between
the punctures `g.glueStart hr α` and `g.glueStop hr α`.

Its body is exposed, so that other files see its components and nodes as those of the segment,
and its curve data as the restriction of that of the glued domain. -/
@[expose]
def gluedSegment (α : A) : TrajectoryDomain :=
  (g.glueDomain hr).segment (g.glueStart hr α) (g.glueStop hr α) (g.glueStart_lt_glueStop hr α)

theorem gluedSegment_def (α : A) :
    g.gluedSegment hr α =
      (g.glueDomain hr).segment (g.glueStart hr α) (g.glueStop hr α)
        (g.glueStart_lt_glueStop hr α) :=
  (rfl)

open scoped Classical in
/-- **The glued segment of a datum is the gluing of its segment.** The segment of the moved domain
`g.deformDomain` between `g.deformStart α` and `g.deformStop α`, glued at its own parameters
(`TrajectoryDomain.segmentParam` of `g.glueBreakParam` at its breaks, `g.nodeParam` at its
nodes), is isomorphic to the glued segment `g.gluedSegment hr α`: the isomorphism
`TrajectoryDomain.glueSegmentIso`. -/
def gluedSegmentIso (α : A) :
    ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).glue
      (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α) g.glueBreakParam)
      (g.nodeParam ∘ Subtype.val)
      (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
      (TrajectoryDomain.segmentParam_nonneg _ g.glueBreakParam_nonneg)).toTreeCurve.Iso
      (g.gluedSegment hr α).toTreeCurve :=
  TrajectoryDomain.glueSegmentIso hr g.glueBreakParam_nonneg (g.punctureSurvives_deformStart α)
    (g.punctureSurvives_deformStop α) (g.deformStart_lt_deformStop α)

open scoped Classical in
/-- **`glueIncl` of the segment is `glueIncl` of the moved domain after `segmentIncl`.** For a
point `p` of the normalization of the segment of `g.deformDomain` between `g.deformStart α` and
`g.deformStop α`, the homeomorphism of glued curves of `gluedSegmentIso` sends the image of `p`
under `TrajectoryDomain.glueIncl` of the segment to a point of the glued curve of the glued
segment which, read in the glued curve of `g.glueDomain hr` by
`TauCeti.NodalGluing.FlagPairData.restrictGluedIncl`, is the image under `glueIncl` of the moved
domain of the point `segmentIncl p` of `g.deformDomain`. -/
theorem restrictGluedIncl_gluedCurveHomeomorph_gluedSegmentIso_glueIncl (α : A)
    (p : Σ _ : (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).V, OnePoint ℂ) :
    (g.glueDomain hr).data.restrictGluedIncl
        ((g.glueDomain hr).segmentSet (g.glueStart hr α) (g.glueStop hr α))
        ((g.gluedSegmentIso hr α).toIso.gluedCurveHomeomorph
          (TrajectoryDomain.glueIncl
            (TrajectoryDomain.exists_neckDiscs_segment (g.deformStart_lt_deformStop α) hr)
            (TrajectoryDomain.segmentParam_nonneg _ g.glueBreakParam_nonneg) p)) =
      TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg
        (g.deformDomain.segmentIncl _ _ (g.deformStart_lt_deformStop α) p) :=
  TrajectoryDomain.restrictGluedIncl_gluedCurveHomeomorph_glueSegmentIso_glueIncl hr
    g.glueBreakParam_nonneg (g.punctureSurvives_deformStart α) (g.punctureSurvives_deformStop α)
    (g.deformStart_lt_deformStop α) p

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
