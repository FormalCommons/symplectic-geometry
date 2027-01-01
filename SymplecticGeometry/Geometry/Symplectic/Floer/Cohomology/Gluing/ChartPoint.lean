/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.PlumbedSegment
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Perturbation
public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedProj.Arrow

/-!
# The chart points and perturbation terms of the glued segments

Let `x` be a thickened trajectory, `α ∈ A` a datum, `g : x.GluingParam` a gluing parameter and
`x'` positions of the auxiliary marks of the curve over `x.b α`. A thickened trajectory glued
from `x` at `g` needs, for each datum `α`, a point of the base of the chart of `α` and an arrow
from the glued segment of `α`, marked by its punctures and its extra marks, onto the curve over
that point; the perturbation term of `α` on the glued domain is read through that arrow. Pardon
takes these from the universal property of the universal curve ([Pardon2016], §C.1). Here they
come from a regluing `Rg : α.val.2.chart.Regluing (x.branchCoord α)` in the branch coordinates of
the datum, which the regluing clause `CurveChart.IsGluingChart.nonempty_regluing` provides for a
chart with that property:

* the chart point `g.chartPoint α Rg x'` is `Rg.base` of the regluing parameter
  `x.reglueParam α g x'`;
* the chart arrow `g.chartArrow hr α Rg hg x' hp hw hU` is the arrow
  `GluingParam.gluedPlumbedCurveIso` from the marked glued segment onto the plumbed curve of the
  regluing parameter, followed by `CurveChart.Regluing.plumbedArrow` onto the curve over the
  chart point;
* the perturbation terms `g.gluedCylinderPerturbation` and `g.gluedSpherePerturbation` are
  `ThickeningDatum.cylinderPerturbation` and `ThickeningDatum.spherePerturbation` of the glued
  domain, on the glued segment marked by `GluingParam.gluedMarking`, along the chart arrow.

The hypotheses of the chart arrow hold for all small gluing parameters and all auxiliary marks
near the present ones (`ThickenedTrajectory.eventually_chartArrow_hypotheses`). On the points of
the segment that `x.φ α` sends into the plumbed domain, the chart arrow, read in the total space
of the chart, is `Rg.glue` of the regluing parameter after `x.φ α`
(`GluingParam.fibreHomeomorph_chartArrow_gluedSegmentPoint`); at the gluing parameter `0` and the
present auxiliary marks it is the map of the curve over `x.b α` onto its fibre after `x.φ α`
(`ThickenedTrajectory.fibreHomeomorph_chartArrow_zero_gluedSegmentPoint`): read in the total
space of the chart, the chart arrow at `g = 0` is the arrow `x.φ α` of `x`.

Floer bubble nodes come with a gluing parameter only: the regluing parameter moves the nodes of
the curve over `x.b α` by the positions of the moved domain (`reglueNodePos`) and glues them at
the gluing parameters of `x.domain` rescaled by `x.branchScale α` (`reglueGlue`). No derivative
in the node positions or the gluing parameters is used: a regluing gives its base and its map
only continuously in them, and, for fixed node positions and gluing parameters, smoothly in the
auxiliary marks (`CurveChart.Regluing.contMDiffOn_base`). So, for a fixed gluing parameter, the
chart point is smooth in the auxiliary marks (`GluingParam.contMDiffOn_chartPoint`).

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.chartPoint`: the chart point of a
  datum at a gluing parameter and positions of the auxiliary marks.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.chartArrow`: the arrow from the marked
  glued segment onto the curve over the chart point.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.gluedCylinderPerturbation`,
  `GluingParam.gluedSpherePerturbation`: the perturbation terms of a datum on the glued domain.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.eventually_chartArrow_hypotheses`: the
  hypotheses of `chartArrow` hold near the centre.
* `GluingParam.contMDiffOn_chartPoint`: for a fixed gluing parameter, the chart point is smooth
  in the auxiliary marks.
* `GluingParam.chartPoint_zero`, `GluingParam.tendsto_chartPoint`: at the gluing parameter `0`
  and the present auxiliary marks the chart point is `x.b α`, and it tends to `x.b α` near them.
* `GluingParam.fibreHomeomorph_chartArrow_gluedSegmentPoint`: on the points of the segment, the
  chart arrow is `Rg.glue` after `x.φ α`.
* `ThickenedTrajectory.fibreHomeomorph_chartArrow_zero_gluedSegmentPoint`: at zero parameters,
  the chart arrow is the map of the curve over `x.b α` after `x.φ α`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Filter Topology TauCeti TauCeti.NodalGluing CategoryTheory
open scoped Manifold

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
  (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
  (α : A) (Rg : α.val.2.chart.Regluing (x.branchCoord α))

/-- **The chart point of a datum at a gluing parameter** ([Pardon2016], §C.1): for a regluing
`Rg` in the branch coordinates of the datum `α` and positions `x'` of the auxiliary marks of the
curve over `x.b α`, the point `Rg.base` of the regluing parameter `x.reglueParam α g x'` of the
base of the chart of `α`.

Its body is exposed, so that the curve over it is, for other files too, the curve over
`Rg.base` of the regluing parameter, in which `CurveChart.Regluing.plumbedArrow` lands. -/
@[expose]
def chartPoint (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i) :
    α.val.2.chart.B :=
  Rg.base (x.reglueParam α g x')

theorem chartPoint_def (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i) :
    g.chartPoint α Rg x' = Rg.base (x.reglueParam α g x') :=
  (rfl)

/-- **The chart point is smooth in the auxiliary marks** ([Pardon2016], §C.1): for a fixed
gluing parameter `g`, the chart point `g.chartPoint α Rg x'` depends smoothly on the positions
`x'` of the auxiliary marks whose regluing parameter lies in the open set of the regluing, since
the regluing parameter moves the nodes and glues them by `g` alone
(`CurveChart.Regluing.contMDiffOn_base`). -/
theorem contMDiffOn_chartPoint :
    ContMDiffOn (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ))
      𝓘(ℝ, CurveChartModel 0 2 α.val.2.r) ((⊤ : ℕ∞) : WithTop ℕ∞) (g.chartPoint α Rg)
      {x' | x.reglueParam α g x' ∈ Rg.U} := by
  have h : g.chartPoint α Rg = fun x' ↦
      Rg.base (x.reglueNodePos α g.y, x.reglueGlue α g.breakParam g.nodeParam, x') :=
    funext fun x' ↦ by rw [chartPoint_def, reglueParam_def]
  simp only [h, reglueParam_def]
  exact Rg.contMDiffOn_base _ _

/-- **The chart point at the gluing parameter `0`**: with the present auxiliary marks of the
curve over `x.b α`, the chart point is `x.b α`. -/
@[simp]
theorem chartPoint_zero :
    (0 : x.GluingParam).chartPoint α Rg
      ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr) = x.b α := by
  rw [chartPoint_def, x.reglueParam_zero α, Rg.base_center]

/-- **The chart point tends to `x.b α`**: along small gluing parameters
(`GluingParam.nearZero`) and auxiliary marks tending to the present ones, the chart point tends
to `x.b α`. -/
theorem tendsto_chartPoint :
    Tendsto (fun q : x.GluingParam × _ ↦ q.1.chartPoint α Rg q.2)
      (nearZero x ×ˢ 𝓝 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr))
      (𝓝 (x.b α)) := by
  have h := (Rg.continuousOn_base.continuousAt
    (Rg.U.isOpen.mem_nhds Rg.center_mem)).tendsto.comp (x.tendsto_reglueParam α)
  rw [Rg.base_center] at h
  exact h

/-- **The arrow from the marked glued segment onto the curve over the chart point**
([Pardon2016], §C.1). Under the hypotheses of `gluedPlumbedCurveIso`, and for a regluing
parameter `x.reglueParam α g x'` in the open set of the regluing `Rg`, the arrow
from the glued segment `g.gluedSegment hr α` marked by `gluedMarking` at
`(x.φ α)⁻¹ ∘ x'` onto the curve over `g.chartPoint α Rg x'`: the arrow `gluedPlumbedCurveIso`
onto the plumbed curve of the regluing parameter, followed by `Rg.plumbedArrow`. The hypotheses
hold for small gluing parameters and auxiliary marks near the present ones
(`eventually_chartArrow_hypotheses`). -/
def chartArrow (hg : g ∈ x.plumbedSegmentParams α)
    (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
    (hp : x.reglueParam α g x' ∈ (x.branchCoord α).plumbingParameters)
    (hw : (fun j ↦ (x.φ α).toIso.symm (x' j)) ∈ g.admissibleMarks α α.val.2.r)
    (hU : x.reglueParam α g x' ∈ Rg.U) :
    ((g.gluedSegment hr α).toTreeCurve.withMarking
        (g.gluedMarking hr α _ hw)).toAuxiliaryMarkedCurve ⟶
      α.val.2.chart.fibre (g.chartPoint α Rg x') :=
  g.gluedPlumbedCurveIso α hr hg x' hp hw ≫ Rg.plumbedArrow hU hp

theorem chartArrow_def (hg : g ∈ x.plumbedSegmentParams α)
    (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
    (hp : x.reglueParam α g x' ∈ (x.branchCoord α).plumbingParameters)
    (hw : (fun j ↦ (x.φ α).toIso.symm (x' j)) ∈ g.admissibleMarks α α.val.2.r)
    (hU : x.reglueParam α g x' ∈ Rg.U) :
    g.chartArrow hr α Rg hg x' hp hw hU =
      g.gluedPlumbedCurveIso α hr hg x' hp hw ≫ Rg.plumbedArrow hU hp :=
  (rfl)

/-- **The chart arrow on the points of the segment** ([Pardon2016], §C.1). For a point `z` of
the segment of `x.domain` that `x.φ α` sends into the plumbed domain of the regluing parameter,
the chart arrow sends the class of the point `gluedSegmentPoint hr α z` of the glued segment to
the point of the curve over the chart point that, in the total space of the chart, is
`Rg.glue (x.reglueParam α g x')` of the image of `z` under `x.φ α`. -/
theorem fibreHomeomorph_chartArrow_gluedSegmentPoint {hg : g ∈ x.plumbedSegmentParams α}
    {x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i}
    {hp : x.reglueParam α g x' ∈ (x.branchCoord α).plumbingParameters}
    {hw : (fun j ↦ (x.φ α).toIso.symm (x' j)) ∈ g.admissibleMarks α α.val.2.r}
    {hU : x.reglueParam α g x' ∈ Rg.U}
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (hz : (x.φ α).toIso z ∈
      (x.branchCoord α).plumbedDomain (x.reglueParam α g x').1 (x.reglueParam α g x').2.1) :
    (α.val.2.chart.fibreHomeomorph (g.chartPoint α Rg x')
        ((AuxiliaryIso.toIso
          (m := ((g.gluedSegment hr α).toTreeCurve.withMarking
            (g.gluedMarking hr α _ hw)).toAuxiliaryMarkedCurve.marking)
          (m' := (α.val.2.chart.fibre (g.chartPoint α Rg x')).marking)
          (g.chartArrow hr α Rg hg x' hp hw hU)).gluedCurveHomeomorph
          (Quotient.mk _ (g.gluedSegmentPoint hr α z))) : α.val.2.chart.X) =
      Rg.glue (x.reglueParam α g x') ((x.φ α).toIso z) := by
  rw [chartArrow_def, AuxiliaryMarkedCurve.comp_def, AuxiliaryIso.toIso_trans]
  -- The curve over the chart point is the curve over `Rg.base` of the regluing parameter only
  -- after unfolding `chartPoint`, so `rw` cannot match the lemmas below; they are composed as
  -- terms.
  exact (congrArg (fun w ↦ (α.val.2.chart.fibreHomeomorph _ w : α.val.2.chart.X))
    ((DFunLike.congr_fun (Iso.gluedCurveHomeomorph_trans
        (g.gluedPlumbedCurveIso α hr hg x' hp hw).toIso (Rg.plumbedArrow hU hp).toIso)
          (Quotient.mk _ (g.gluedSegmentPoint hr α z))).trans
      (congrArg (Rg.plumbedArrow hU hp).toIso.gluedCurveHomeomorph
        (gluedCurveHomeomorph_gluedPlumbedCurveIso_mk_gluedSegmentPoint z)))).trans
    (Rg.fibreHomeomorph_plumbedArrow_plumbedProj hU hp hz)

end GluingParam

variable (x) in
/-- **The hypotheses of the chart arrow hold near the centre**: for all small gluing parameters
`g` and all auxiliary marks `x'` near the present ones, `g` is one at which the marked segment
and the plumbed tree compare, the regluing parameter `x.reglueParam α g x'` is a parameter of
the plumbed tree and lies in the open set of the regluing `Rg`, and the extra marks
`(x.φ α)⁻¹ ∘ x'` are admissible for `g`. -/
theorem eventually_chartArrow_hypotheses (α : A)
    (Rg : α.val.2.chart.Regluing (x.branchCoord α)) :
    ∀ᶠ q in GluingParam.nearZero x ×ˢ
        𝓝 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr),
      q.1 ∈ x.plumbedSegmentParams α ∧
        x.reglueParam α q.1 q.2 ∈ (x.branchCoord α).plumbingParameters ∧
        (fun j ↦ (x.φ α).toIso.symm (q.2 j)) ∈ q.1.admissibleMarks α α.val.2.r ∧
        x.reglueParam α q.1 q.2 ∈ Rg.U := by
  filter_upwards [eventually_mem_plumbedSegmentParams_and_reglueParam_mem x α,
    eventually_φ_symm_mem_admissibleMarks x α, x.eventually_reglueParam_mem α Rg] with
    q h₁ h₂ h₃
  exact ⟨h₁.1, h₁.2, h₂, h₃⟩

/-- **The chart arrow at zero parameters** ([Pardon2016], §C.1). At the gluing parameter `0` and
the present auxiliary marks `x₀` of the curve over `x.b α`, the chart arrow sends the class of the
point `gluedSegmentPoint hr α z` of the glued segment to the point of the curve over the chart
point that, in the total space of the chart, is the image under the map
`fibreHomeomorph (x.b α)` of the chart of the class of the point that `x.φ α` gives for `z`:
the regluing parameter is `(0, 0, x₀)`
(`reglueParam_zero`), where the plumbed domain is everything and `Rg.glue` is the map of the
curve over `x.b α` onto its fibre (the field `glue_center`). -/
theorem fibreHomeomorph_chartArrow_zero_gluedSegmentPoint (α : A)
    (Rg : α.val.2.chart.Regluing (x.branchCoord α))
    {hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
      (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
      ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
        (0 : x.GluingParam).nodeParam) r}
    {hg : (0 : x.GluingParam) ∈ x.plumbedSegmentParams α}
    {hp : x.reglueParam α 0 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr) ∈
      (x.branchCoord α).plumbingParameters}
    {hw : (fun j ↦ (x.φ α).toIso.symm ((α.val.2.chart.fibre (x.b α)).marking.point (.inr j))) ∈
      (0 : x.GluingParam).admissibleMarks α α.val.2.r}
    {hU : x.reglueParam α 0 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr) ∈ Rg.U}
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    (α.val.2.chart.fibreHomeomorph ((0 : x.GluingParam).chartPoint α Rg _)
        ((AuxiliaryIso.toIso
          (m := (((0 : x.GluingParam).gluedSegment hr α).toTreeCurve.withMarking
            ((0 : x.GluingParam).gluedMarking hr α _ hw)).toAuxiliaryMarkedCurve.marking)
          (m' := (α.val.2.chart.fibre ((0 : x.GluingParam).chartPoint α Rg _)).marking)
          ((0 : x.GluingParam).chartArrow hr α Rg hg _ hp hw hU)).gluedCurveHomeomorph
          (Quotient.mk _ ((0 : x.GluingParam).gluedSegmentPoint hr α z))) :
        α.val.2.chart.X) =
      α.val.2.chart.fibreHomeomorph (x.b α) (Quotient.mk _ ((x.φ α).toIso z)) := by
  have hz : (x.φ α).toIso z ∈ (x.branchCoord α).plumbedDomain
      (x.reglueParam α 0 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr)).1
      (x.reglueParam α 0 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr)).2.1 := by
    rw [x.reglueParam_zero α, CurveChart.BranchCoordinates.plumbedDomain_zero]
    trivial
  rw [GluingParam.fibreHomeomorph_chartArrow_gluedSegmentPoint _ _ _ _ _ hz, x.reglueParam_zero α]
  exact Rg.glue_center _

namespace GluingParam

variable (g : x.GluingParam)
  (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
  (α : A) (Rg : α.val.2.chart.Regluing (x.branchCoord α)) (hg : g ∈ x.plumbedSegmentParams α)
  (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
  (hp : x.reglueParam α g x' ∈ (x.branchCoord α).plumbingParameters)
  (hw : (fun j ↦ (x.φ α).toIso.symm (x' j)) ∈ g.admissibleMarks α α.val.2.r)
  (hU : x.reglueParam α g x' ∈ Rg.U)

/-- **The perturbation term of a datum on a cylinder of the glued domain** ([Pardon2016], §C.1):
`ThickeningDatum.cylinderPerturbation` of the glued domain `g.glueDomain hr`, on its segment
between `g.glueStart hr α` and `g.glueStop hr α` marked by `gluedMarking` at `(x.φ α)⁻¹ ∘ x'`,
for the vector `e` of the obstruction space of `α` and along the chart arrow. -/
def gluedCylinderPerturbation (e : α.val.2.E) (u : (g.glueDomain hr).punctured → M)
    (i : Fin ((g.glueDomain hr).length + 1)) (s : ℝ × ℝ) :
    (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u ((g.glueDomain hr).cylinderPoint i s)) :=
  α.val.2.cylinderPerturbation (g.glueStart_lt_glueStop hr α) (g.gluedMarking hr α _ hw) e
    (g.chartArrow hr α Rg hg x' hp hw hU) u i s

theorem gluedCylinderPerturbation_def (e : α.val.2.E) (u : (g.glueDomain hr).punctured → M)
    (i : Fin ((g.glueDomain hr).length + 1)) (s : ℝ × ℝ) :
    g.gluedCylinderPerturbation hr α Rg hg x' hp hw hU e u i s =
      α.val.2.cylinderPerturbation (g.glueStart_lt_glueStop hr α) (g.gluedMarking hr α _ hw) e
        (g.chartArrow hr α Rg hg x' hp hw hU) u i s :=
  (rfl)

/-- **The perturbation term of a datum on a sphere of the glued domain** ([Pardon2016], §C.1):
`ThickeningDatum.spherePerturbation` of the glued domain `g.glueDomain hr`, on its segment
between `g.glueStart hr α` and `g.glueStop hr α` marked by `gluedMarking` at `(x.φ α)⁻¹ ∘ x'`,
for the vector `e` of the obstruction space of `α` and along the chart arrow. -/
def gluedSpherePerturbation (e : α.val.2.E) (u : (g.glueDomain hr).punctured → M)
    {v : (g.glueDomain hr).V} (hv : v ∉ Set.range (g.glueDomain hr).cylinders) (z : OnePoint ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u ((g.glueDomain hr).spherePoint hv z)) :=
  α.val.2.spherePerturbation (g.glueStart_lt_glueStop hr α) (g.gluedMarking hr α _ hw) e
    (g.chartArrow hr α Rg hg x' hp hw hU) u hv z

theorem gluedSpherePerturbation_def (e : α.val.2.E) (u : (g.glueDomain hr).punctured → M)
    {v : (g.glueDomain hr).V} (hv : v ∉ Set.range (g.glueDomain hr).cylinders) (z : OnePoint ℂ) :
    g.gluedSpherePerturbation hr α Rg hg x' hp hw hU e u hv z =
      α.val.2.spherePerturbation (g.glueStart_lt_glueStop hr α) (g.gluedMarking hr α _ hw) e
        (g.chartArrow hr α Rg hg x' hp hw hU) u hv z :=
  (rfl)

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
