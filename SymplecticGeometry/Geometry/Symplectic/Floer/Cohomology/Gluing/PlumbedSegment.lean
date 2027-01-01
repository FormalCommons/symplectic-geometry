/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.ReglueParam
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.GluedSegment
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.GluedMarking
public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedCurve
public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedProj.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedProj.Zero
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Iso
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Segment.Param
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate

/-!
# The glued segment of a datum and the plumbed tree of its regluing parameter

Let `x` be a thickened trajectory, `α ∈ A` a datum, `ζ = x.branchCoord α` its branch
coordinates, `ε = x.branchScale α` their rescaling factor, `g : x.GluingParam` a gluing
parameter and `x'` positions of the auxiliary marks of the curve over `x.b α`. Two smoothings of
trees of spheres come from these data, after Pardon's Appendix C, §C.1 [Pardon2016]:

* the segment of the moved domain `g.deformDomain` between `g.deformStart α` and
  `g.deformStop α`, glued at its own parameters, which is the glued segment of `α`
  (`Floer.ThickenedTrajectory.GluingParam.gluedSegmentIso`);
* the plumbed tree `ζ.plumbedTree p hp` of the regluing parameter `p = x.reglueParam α g x'`,
  a smoothing of the tree of spheres `c.fibreTree (x.b α)` of the curve over `x.b α`.

This file compares the two. The regluing parameter lies in the
set `ζ.plumbingParameters` on which the plumbed tree is defined, for small gluing parameters and
auxiliary marks near the present ones
(`Floer.ThickenedTrajectory.eventually_reglueParam_mem_plumbingParameters`): that set is open
and contains the centre `(0, 0, x₀)`, to which the regluing parameter tends
(`Floer.ThickenedTrajectory.tendsto_reglueParam`), as for the open set of a regluing in
`Floer.ThickenedTrajectory.eventually_reglueParam_mem`.

The nodes of the segment of the moved domain are those of the segment of `x.domain`
(`Floer.ThickenedTrajectory.GluingParam.deformSegmentFlagEquiv`), which `x.φ α` carries to the
nodes of the curve over `x.b α`. At each node, the gluing parameter of the segment of the moved
domain is `ε ^ 2` times the gluing parameter `p.2.1` of the regluing parameter at the image node
(`Floer.ThickenedTrajectory.GluingParam.glueParam_segment_deformDomain`), since `p.2.1` is the
gluing parameter of `x.domain` times `ε⁻²` (`Floer.ThickenedTrajectory.reglueGlue_def`) and the
moved domain has the gluing parameters of `x.domain`
(`Floer.ThickenedTrajectory.GluingParam.glueParam_deformDomain`). Read on the tree
`c.fibreTree (x.b α)` along `x.φ α` followed by `c.fibreTreeIso (x.b α)`, this gives, for the
gluing parameters of the segment multiplied by `ε⁻²`, the identity that the hypothesis `hτ` of
`StableCurve.TreeCurve.smoothingIsoOfSerreGraphIso` asks for at each flag
(`Floer.ThickenedTrajectory.GluingParam.reglueGlue_comp_edgeEquiv_symm_fibreTreeIso`). That
identity is `hτ` for the isomorphism of Serre graphs
`Floer.ThickenedTrajectory.GluingParam.fibreTreeSerreGraphIso`, below, whose map on nodes is this
map of flags.

There is no tree isomorphism with this map of flags in general, since moving the special points
of a component changes their cross ratios. But a smoothing sees a tree only through its Serre
graph, the components of its marks and its data, so the two smoothings are compared along an
isomorphism of Serre graphs. The segment of the moved domain has the components and the nodes
of the segment of `x.domain`
(`Floer.ThickenedTrajectory.GluingParam.deformSegmentSerreGraphIso`); followed by the
isomorphism of Serre graphs of `x.φ α` and `c.fibreTreeIso (x.b α)`, this gives
`Floer.ThickenedTrajectory.GluingParam.fibreTreeSerreGraphIso` onto the Serre graph of
`c.fibreTree (x.b α)`. Along it, the coordinates of the two smoothings correspond for small
gluing parameters (`Floer.ThickenedTrajectory.eventually_mobiusMatrix_mul_reglueParam_eq_smul`):
the coordinate of the plumbed tree at the image of a branch `e` is a nonzero multiple of
`x.fibreTreeMatrix α v` times the centred coordinate of the moved domain at `e` rescaled by `ε`,
for `v` the component under `e`. This combines the Möbius matrices of the branch coordinates
(`Floer.ThickenedTrajectory.exists_mobiusMatrix_branchCoord_eq_smul`), the moved node in these
coordinates (`Floer.ThickenedTrajectory.reglueNodePos_def`) and the centred coordinates of the
moved domain, which for small gluing parameters are those of `x.domain` followed by a translation
(`Floer.ThickenedTrajectory.GluingParam.eventually_centeredCoord_deformDomain`).

The marks enter through the extra marks at `w = (x.φ α)⁻¹ ∘ x'`. For admissible `w`
(`Floer.ThickenedTrajectory.GluingParam.admissibleMarks`), the segment of the moved domain is
marked by its two punctures and the points `w j`
(`Floer.ThickenedTrajectory.GluingParam.deformSegmentMarking`, in `Gluing/GluedMarking.lean`).
When each `x' j` lies on the component of the auxiliary mark `j`, `fibreTreeSerreGraphIso` sends
the component of each mark to the component of the mark of `c.fibreTree (x.b α)` with the same
label
(`GluingParam.fibreTreeSerreGraphIso_equivV_fst_deformSegmentMarking_point`).
The vectors of the special points correspond along it
(`Floer.ThickenedTrajectory.eventually_reglueVector_eq_smul_fibreTreeMatrix_mulVec`): the vector
`ζ.reglueVector` at the image of a special point is a nonzero multiple of `x.fibreTreeMatrix α v`
applied to its homogeneous coordinates in the marked segment. At a node this is the identity of
the coordinates applied to `![0, 1]`, since the vector of a flag point is its centred coordinate
applied to `![0, 1]`; at a mark it is the action of `x.φ α` and `c.fibreTreeIso (x.b α)` on the
sphere of its component (`Floer.ThickenedTrajectory.apply_mk_eq_fibreTreeMatrix_smul`).

These are the hypotheses of `StableCurve.TreeCurve.smoothingIsoOfSerreGraphIso` along
`fibreTreeSerreGraphIso`, with `M v = x.fibreTreeMatrix α v`, for the marked segment taken at the
coordinates `centeredCoord e * !![ε, 0; 0, 1]` and at its gluing parameters multiplied by `ε⁻²`.
Radii that fit the necks of the marked segment at its own coordinates give radii for these
(`StableCurve.TreeCurve.NeckDiscs.mul_dilation_inv_sq_smul`), and the regluing parameter supplies
those of the plumbed tree. So, at the gluing parameters
`Floer.ThickenedTrajectory.plumbedSegmentParams`, which contain all small ones, the smoothing of
the marked segment at rescaled coordinates is the plumbed tree
(`Floer.ThickenedTrajectory.GluingParam.plumbedSegmentIso`), acting on the class of a component
`v` by `x.fibreTreeMatrix α v` (`GluingParam.plumbedSegmentIso_mk`).

The glued segment marked by `gluedMarking` at `w` is the smoothing of the marked segment at its
centred coordinates and its own gluing parameters (`GluingParam.gluedMarkingIso`), and that
smoothing is, by the identity on classes, the one at the coordinates rescaled by `ε` and the
gluing parameters multiplied by `ε⁻²` (`StableCurve.TreeCurve.smoothingIsoOfDilation`). So the
inverse of `gluedMarkingIso`, followed by these two isomorphisms, is an isomorphism from the
marked glued segment onto the plumbed tree
(`Floer.ThickenedTrajectory.GluingParam.gluedPlumbedTreeIso`), and an arrow onto the plumbed
curve `ζ.plumbedCurve p hp` (`GluingParam.gluedPlumbedCurveIso`). Each of the three maps is
described on the image of a point under `TreeCurve.smoothingNormalizationMap`, so on the glued
curves the arrow sends the class of the point of the glued segment of a point `z` of the segment
of `x.domain` (`GluingParam.gluedSegmentPoint`) to `ζ.plumbedProj (x.reglueParam α g x') hp` of
the image of `z` under `x.φ α`
(`GluingParam.gluedCurveHomeomorph_gluedPlumbedCurveIso_mk_gluedSegmentPoint`).

At the gluing parameter `0` and the present auxiliary marks `x₀`, the regluing parameter is
`(0, 0, x₀)`, and the plumbed curve there is the curve over `x.b α` by
`ζ.plumbedCurveZeroIso`. With every gluing parameter zero, the map
`TreeCurve.smoothingNormalizationMap` by which `gluedPlumbedTreeIso` acts on the points of the
segment is the inverse of `TreeCurve.smoothingZeroIso`, as in `ζ.plumbedCurveZeroIso`
(`CurveChart.BranchCoordinates.toIso_plumbedCurveIsoOfEqZero_apply`). So the arrow from the
marked glued segment agrees with `ζ.plumbedCurveZeroIso`, carried along this equality, after
`x.φ α`, on the points of the segment
(`Floer.ThickenedTrajectory.toIso_gluedPlumbedCurveIso_zero_gluedSegmentPoint`; see also
`GluingParam.gluedCurveHomeomorph_glueDomainZeroIso_restrictGluedIncl_mk_gluedSegmentPoint` in
`Gluing/GluedMarking.lean`).

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.deformSegmentFlagEquiv`,
  `GluingParam.deformSegmentVertexEquiv`: the nodes and the components of the segment of the moved
  domain are those of the segment of `x.domain`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.deformSegmentSerreGraphIso`,
  `GluingParam.fibreTreeSerreGraphIso`: the isomorphisms of Serre graphs from the segment of the
  moved domain onto that of `x.domain`, and onto that of `c.fibreTree (x.b α)`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.plumbedSegmentParams`: the gluing parameters at
  which the coordinates and the vectors of the marked segment and of the plumbed tree correspond.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.plumbedSegmentIso`: the smoothing of
  the marked segment at rescaled coordinates is the plumbed tree.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.gluedPlumbedTreeIso`,
  `GluingParam.gluedPlumbedCurveIso`: the marked glued segment is the plumbed tree, and the
  plumbed curve.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.eventually_reglueParam_mem_plumbingParameters`:
  the regluing parameter is eventually a parameter of the plumbed tree.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueParam_segment_deformDomain`,
  `GluingParam.reglueGlue_comp_edgeEquiv_symm_fibreTreeIso`:
  the gluing parameters of the two smoothings correspond, up to the factor `ε ^ 2`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.eventually_mobiusMatrix_mul_reglueParam_eq_smul`:
  the coordinates of the two smoothings correspond along `fibreTreeSerreGraphIso`.
* `GluingParam.fibreTreeSerreGraphIso_equivV_fst_deformSegmentMarking_point`: the marks go to the
  components of the marks with the same label.
* `ThickenedTrajectory.eventually_reglueVector_eq_smul_fibreTreeMatrix_mulVec`:
  the vectors of the special points of the two smoothings correspond.
* `ThickenedTrajectory.eventually_mem_plumbedSegmentParams_and_reglueParam_mem`: the hypotheses
  of `plumbedSegmentIso` on `g` and on the regluing parameter hold near the centre.
* `ThickenedTrajectory.eventually_φ_symm_mem_admissibleMarks`: the extra marks
  `(x.φ α)⁻¹ ∘ x'` are admissible near the centre.
* `GluingParam.plumbedSegmentIso_mk`: `plumbedSegmentIso` acts by `x.fibreTreeMatrix α v` on the
  class of `v`.
* `GluingParam.gluedCurveHomeomorph_gluedPlumbedCurveIso_mk_gluedSegmentPoint`: on the points of
  the segment, the arrow onto the plumbed curve is `x.φ α` followed by `ζ.plumbedProj p hp`.
* `ThickenedTrajectory.toIso_gluedPlumbedCurveIso_zero_gluedSegmentPoint`: at the
  gluing parameter `0` and the present auxiliary marks, the arrow onto the plumbed curve agrees
  with `ζ.plumbedCurveZeroIso` after `x.φ α` on the points of the segment.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Filter Topology TauCeti TauCeti.NodalGluing Matrix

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

/-- **The regluing parameter of a datum is eventually a parameter of the plumbed tree**
([Pardon2016], §C.1): for all small gluing parameters `g` (`GluingParam.nearZero`) and all
auxiliary marks `x'` near the present ones, the regluing parameter `x.reglueParam α g x'` lies in
the set `(x.branchCoord α).plumbingParameters` on which the plumbed tree is defined. -/
theorem eventually_reglueParam_mem_plumbingParameters (x : ThickenedTrajectory σ p q β h 𝔰 A)
    (α : A) :
    ∀ᶠ q in GluingParam.nearZero x ×ˢ
        𝓝 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr),
      x.reglueParam α q.1 q.2 ∈ (x.branchCoord α).plumbingParameters :=
  x.tendsto_reglueParam α ((x.branchCoord α).isOpen_plumbingParameters.mem_nhds
    (x.branchCoord α).zero_zero_mem_plumbingParameters)

variable {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace GluingParam

variable (g : x.GluingParam) (α : A)

/-! ### The nodes of the segment of the moved domain -/

/-- **The nodes of the segment of a datum in the moved domain** are those of the segment of
`x.domain`: a node of `g.deformDomain` joins two components of the segment between
`g.deformStart α` and `g.deformStop α` exactly when, as a node of `x.domain`, it joins two
components of the segment between `x.start α` and `x.stop α`
(`mem_segmentSet_deformDomain_iff`). -/
def deformSegmentFlagEquiv :
    (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).Flag ≃
      (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).Flag :=
  Equiv.subtypeEquivRight fun _ ↦
    and_congr (g.mem_segmentSet_deformDomain_iff α) (g.mem_segmentSet_deformDomain_iff α)

/-- The equivalence of nodes sends a node of the segment of the moved domain to the same node of
`x.domain`. -/
@[simp]
theorem val_deformSegmentFlagEquiv
    (f : (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).Flag) :
    (g.deformSegmentFlagEquiv α f).val = f.val :=
  (rfl)

/-- The inverse equivalence of nodes sends a node of the segment of `x.domain` to the same node
of the moved domain. -/
@[simp]
theorem val_deformSegmentFlagEquiv_symm
    (f : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).Flag) :
    ((g.deformSegmentFlagEquiv α).symm f).val = f.val :=
  (rfl)

/-- **The components of the segment of a datum in the moved domain** are those of the segment of
`x.domain` (`mem_segmentSet_deformDomain_iff`). -/
def deformSegmentVertexEquiv :
    (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).V ≃
      (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V :=
  Equiv.subtypeEquivRight fun _ ↦ g.mem_segmentSet_deformDomain_iff α

/-- The equivalence of components sends a component of the segment of the moved domain to the
same component of `x.domain`. -/
@[simp]
theorem val_deformSegmentVertexEquiv
    (v : (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).V) :
    (g.deformSegmentVertexEquiv α v).val = v.val :=
  (rfl)

/-- The inverse equivalence of components sends a component of the segment of `x.domain` to the
same component of the moved domain. -/
@[simp]
theorem val_deformSegmentVertexEquiv_symm
    (v : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V) :
    ((g.deformSegmentVertexEquiv α).symm v).val = v.val :=
  (rfl)

/-- **The Serre graph of the segment of a datum in the moved domain is that of the segment of
`x.domain`**: the identity on components (`deformSegmentVertexEquiv`) and on nodes
(`deformSegmentFlagEquiv`), keeping the side of each branch. Moving the special points changes
neither the component that carries a flag point nor the segment of a component. -/
def deformSegmentSerreGraphIso :
    (serreGraph (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).data).Iso
      (serreGraph (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).data) where
  equivV := g.deformSegmentVertexEquiv α
  equivE := (g.deformSegmentFlagEquiv α).prodCongr (Equiv.refl Bool)
  map_src e := by
    -- Both sources are, as components of `x.domain`, the component of the flag point of `e`.
    have h₁ := (serreGraphRestrictHom x.domain.data
      (x.domain.segmentSet (x.start α) (x.stop α))).map_src
      ((g.deformSegmentFlagEquiv α).prodCongr (Equiv.refl Bool) e)
    have h₂ := (serreGraphRestrictHom g.deformDomain.data
      (g.deformDomain.segmentSet (g.deformStart α) (g.deformStop α))).map_src e
    have h₃ : (serreGraph x.domain.data).src (e.1.val, e.2) =
        (serreGraph g.deformDomain.data).src (e.1.val, e.2) := by
      rw [serreGraph_src, serreGraph_src, ← Marking.specialPoint_inl x.domain.marking,
        ← Marking.specialPoint_inl g.deformDomain.marking]
      exact (congrArg Sigma.fst (g.specialPoint_deformDomain (.inl (e.1.val, e.2)))).symm
    rw [serreGraphRestrictHom_mapE _ _ e] at h₂
    rw [serreGraphRestrictHom_mapE _ _
      ((g.deformSegmentFlagEquiv α).prodCongr (Equiv.refl Bool) e)] at h₁
    simp only [serreGraphRestrictHom_mapV] at h₁ h₂
    exact Subtype.val_injective (h₁.symm.trans (h₃.trans h₂))
  map_rev _ := rfl

/-- The isomorphism of Serre graphs is the identity on components. -/
@[simp]
theorem deformSegmentSerreGraphIso_equivV :
    (g.deformSegmentSerreGraphIso α).equivV = g.deformSegmentVertexEquiv α :=
  (rfl)

/-- The isomorphism of Serre graphs is the identity on nodes and keeps the side of each branch. -/
@[simp]
theorem deformSegmentSerreGraphIso_equivE :
    (g.deformSegmentSerreGraphIso α).equivE =
      (g.deformSegmentFlagEquiv α).prodCongr (Equiv.refl Bool) :=
  (rfl)

/-- **The Serre graph of the segment of a datum in the moved domain, onto that of the tree of the
curve over `x.b α`**: `deformSegmentSerreGraphIso` followed by the isomorphism of Serre graphs of
`x.φ α` and `c.fibreTreeIso (x.b α)`. No isomorphism of trees of spheres joins the two trees,
since moving the special points changes the cross ratios on a component. -/
def fibreTreeSerreGraphIso :
    (serreGraph (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).data).Iso
      (serreGraph (α.val.2.chart.fibreTree (x.b α)).data) :=
  (g.deformSegmentSerreGraphIso α).trans
    ((x.φ α).trans (α.val.2.chart.fibreTreeIso (x.b α))).toIso.toSerreGraphIso

theorem fibreTreeSerreGraphIso_def :
    g.fibreTreeSerreGraphIso α = (g.deformSegmentSerreGraphIso α).trans
      ((x.φ α).trans (α.val.2.chart.fibreTreeIso (x.b α))).toIso.toSerreGraphIso :=
  (rfl)

/-- On components, the isomorphism of Serre graphs onto the tree of the curve over `x.b α` is the
component map of `x.φ α` followed by `c.fibreTreeIso (x.b α)`. -/
@[simp]
theorem fibreTreeSerreGraphIso_equivV :
    (g.fibreTreeSerreGraphIso α).equivV = (g.deformSegmentVertexEquiv α).trans
      ((x.φ α).trans (α.val.2.chart.fibreTreeIso (x.b α))).toIso.vertexEquiv := by
  rw [fibreTreeSerreGraphIso_def, SerreGraph.Iso.trans_equivV, deformSegmentSerreGraphIso_equivV,
    Iso.toSerreGraphIso_equivV]

/-- On branches, the isomorphism of Serre graphs onto the tree of the curve over `x.b α` is the
branch map of `x.φ α` followed by `c.fibreTreeIso (x.b α)`. -/
@[simp]
theorem fibreTreeSerreGraphIso_equivE :
    (g.fibreTreeSerreGraphIso α).equivE =
      ((g.deformSegmentFlagEquiv α).prodCongr (Equiv.refl Bool)).trans
        ((x.φ α).trans (α.val.2.chart.fibreTreeIso (x.b α))).toIso.branchEquiv := by
  rw [fibreTreeSerreGraphIso_def, SerreGraph.Iso.trans_equivE, deformSegmentSerreGraphIso_equivE,
    Iso.toSerreGraphIso_equivE]

/-! ### The gluing parameters -/

/-- **The gluing parameters of the segment and of the regluing parameter** ([Pardon2016], §C.1).
At each node `f` of the segment of the moved domain `g.deformDomain` between `g.deformStart α` and
`g.deformStop α`, its gluing parameter (that of `gluedSegmentIso`) is `ε ^ 2` times the gluing
parameter of the regluing parameter `x.reglueParam α g x'` at the node of the curve over `x.b α`
that `x.φ α` gives for `f`, where `ε = x.branchScale α`. -/
theorem glueParam_segment_deformDomain
    (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
    (f : (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).Flag) :
    (g.deformDomain.segment _ _ (g.deformStart_lt_deformStop α)).glueParam
        (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α) g.glueBreakParam)
        (g.nodeParam ∘ Subtype.val) f =
      (x.branchScale α : ℂ) ^ 2 * (x.reglueParam α g x').2.1
        ((x.φ α).toIso.edgeEquiv (g.deformSegmentFlagEquiv α f)) := by
  refine (congrFun (TrajectoryDomain.glueParam_segment (D := g.deformDomain)
    (g.deformStart_lt_deformStop α) g.glueBreakParam g.nodeParam) f).trans
    ((congrFun (g.glueParam_deformDomain g.nodeParam) f.val).trans ?_)
  simp only [reglueParam_def, reglueGlue_def, fst_domainBranch_edgeEquiv,
    val_deformSegmentFlagEquiv]
  rw [mul_inv_cancel_left₀ (x.branchScale_sq_ne_zero α)]

/-- **The gluing parameters of the plumbed tree along the segment** ([Pardon2016], §C.1). Carry
the nodes of the segment of the moved domain `g.deformDomain` between `g.deformStart α` and
`g.deformStop α` to the tree `c.fibreTree (x.b α)` of the curve over `x.b α` by
`deformSegmentFlagEquiv`, `x.φ α` and `c.fibreTreeIso (x.b α)`. The gluing parameters
`p.2.1 ∘ (c.fibreTreeIso (x.b α)).toIso.edgeEquiv.symm` of the plumbed tree of the regluing
parameter `p = x.reglueParam α g x'` at the image of a node `f` are those of the segment at `f`
multiplied by `ε⁻²`, for `ε = x.branchScale α`. This is the hypothesis `hτ` of
`StableCurve.TreeCurve.smoothingIsoOfSerreGraphIso` along `fibreTreeSerreGraphIso`, whose map on
nodes is this map of flags, for the segment with its gluing parameters multiplied by `ε⁻²`.
Moving the special points changes their cross ratios, so in general no tree isomorphism has this
map on flags. -/
theorem reglueGlue_comp_edgeEquiv_symm_fibreTreeIso
    (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
    (f : (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).Flag) :
    ((x.reglueParam α g x').2.1 ∘
        (α.val.2.chart.fibreTreeIso (x.b α)).toIso.edgeEquiv.symm)
        ((g.deformSegmentFlagEquiv α).trans
          ((x.φ α).trans (α.val.2.chart.fibreTreeIso (x.b α))).toIso.edgeEquiv f) =
      (((x.branchScale α : ℂ) ^ 2)⁻¹ •
        (g.deformDomain.segment _ _ (g.deformStart_lt_deformStop α)).glueParam
          (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α) g.glueBreakParam)
          (g.nodeParam ∘ Subtype.val)) f := by
  simp [g.glueParam_segment_deformDomain α x', x.branchScale_sq_ne_zero α, Iso.edgeEquiv_trans]

/-- **The gluing parameters of the plumbed tree along `fibreTreeSerreGraphIso`.** At the image
under `fibreTreeSerreGraphIso` of a branch `e` of the segment of the moved domain, the gluing
parameters `p.2.1 ∘ (c.fibreTreeIso (x.b α)).toIso.edgeEquiv.symm` of the plumbed tree of the
regluing parameter `p = x.reglueParam α g x'` are those of the segment at the node of `e`
multiplied by `ε⁻²`, for `ε = x.branchScale α` (`reglueGlue_comp_edgeEquiv_symm_fibreTreeIso`).
This is the hypothesis `hτ` of `StableCurve.TreeCurve.smoothingIsoOfSerreGraphIso` along
`fibreTreeSerreGraphIso`. -/
theorem reglueGlue_comp_edgeEquiv_symm_fst_fibreTreeSerreGraphIso_equivE
    (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
    (e : (serreGraph (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).data).E) :
    ((x.reglueParam α g x').2.1 ∘
        (α.val.2.chart.fibreTreeIso (x.b α)).toIso.edgeEquiv.symm)
        ((g.fibreTreeSerreGraphIso α).equivE e).1 =
      (((x.branchScale α : ℂ) ^ 2)⁻¹ •
        (g.deformDomain.segment _ _ (g.deformStart_lt_deformStop α)).glueParam
          (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α) g.glueBreakParam)
          (g.nodeParam ∘ Subtype.val)) e.1 := by
  rw [fibreTreeSerreGraphIso_equivE, Equiv.trans_apply, TauCeti.NodalGluing.Iso.fst_branchEquiv,
    Equiv.prodCongr_apply, Prod.map_fst]
  simpa only [Equiv.trans_apply] using g.reglueGlue_comp_edgeEquiv_symm_fibreTreeIso α x' e.1

end GluingParam

/-! ### The coordinates at the branches -/

open GluingParam in
variable (x) in
/-- **The coordinates of the segment of the moved domain and of the plumbed tree correspond**
([Pardon2016], §C.1). For all small gluing parameters `g` (`GluingParam.nearZero`), all
auxiliary marks `x'` and every branch `e` of the segment of the moved domain `g.deformDomain`, the
coordinate of the plumbed tree of `p = x.reglueParam α g x'` at the image of `e` under
`fibreTreeSerreGraphIso`, the Möbius matrix of `x.branchCoord α` through `c.fibreTreeIso (x.b α)`
followed by the translation by the node position `p.1` there, is a nonzero multiple of
`x.fibreTreeMatrix α v * (centeredCoord e * !![ε, 0; 0, 1])`, where `v` is the component of
`x.domain` under `e` and `ε = x.branchScale α`. This is the hypothesis `hZ` of a comparison of the
two smoothings along `fibreTreeSerreGraphIso`, the segment taking its centred coordinates
rescaled by `ε`. At a finite flag point `a` moved to `a'`, both coordinates are, up to a factor,
`(z - a') / ε`; a flag point at `∞` does not move, and both are, up to a factor, `1 / (ε z)`. -/
theorem eventually_mobiusMatrix_mul_reglueParam_eq_smul (α : A) :
    ∀ᶠ g in nearZero x, ∀ (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
      (e : (serreGraph (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).data).E),
      ∃ k : ℂ, k ≠ 0 ∧
        ((x.branchCoord α).mobiusMatrix (α.val.2.chart.fibreTreeIso (x.b α))
            ((g.fibreTreeSerreGraphIso α).equivE e) : Matrix (Fin 2) (Fin 2) ℂ) *
          !![1, (x.reglueParam α g x').1
            ((α.val.2.chart.fibreTreeIso (x.b α)).toIso.branchEquiv.symm
              ((g.fibreTreeSerreGraphIso α).equivE e)); 0, 1] =
        k • ((x.fibreTreeMatrix α ((g.deformSegmentSerreGraphIso α).equivV
            ((serreGraph (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
              (g.deformStart_lt_deformStop α)).data).src e)) : Matrix (Fin 2) (Fin 2) ℂ) *
          ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
              (g.deformStart_lt_deformStop α)).centeredCoord e *
            !![(x.branchScale α : ℂ), 0; 0, 1])) := by
  filter_upwards [eventually_centeredCoord_deformDomain x] with g hg x' e
  obtain ⟨f, b⟩ := e
  obtain ⟨k, hk, hM⟩ :=
    x.exists_mobiusMatrix_branchCoord_eq_smul α (g.deformSegmentFlagEquiv α f, b)
  refine ⟨k, hk, ?_⟩
  have hV := ((g.deformSegmentSerreGraphIso α).map_src (f, b)).symm
  have hσ : (α.val.2.chart.fibreTreeIso (x.b α)).toIso.branchEquiv.symm
      (((x.φ α).trans (α.val.2.chart.fibreTreeIso (x.b α))).toIso.branchEquiv
        (g.deformSegmentFlagEquiv α f, b)) =
      (x.φ α).toIso.branchEquiv (g.deformSegmentFlagEquiv α f, b) := by
    simp
  have hdom : x.domainBranch α ((x.φ α).toIso.branchEquiv (g.deformSegmentFlagEquiv α f, b)) =
      (f.val, b) := by
    rw [domainBranch_def, Equiv.symm_apply_apply]
    exact Prod.ext (g.val_deformSegmentFlagEquiv α f) rfl
  -- The centred coordinates of both segments are those of the whole domains.
  have hcX : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).centeredCoord
      (g.deformSegmentFlagEquiv α f, b) = x.domain.centeredCoord (f.val, b) :=
    (TrajectoryDomain.centeredCoord_segment (x.start_lt_stop α) _).trans
      (congrArg x.domain.centeredCoord (Prod.ext (g.val_deformSegmentFlagEquiv α f) rfl))
  have hcD : (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).centeredCoord (f, b) =
        g.deformDomain.centeredCoord (f.val, b) :=
    TrajectoryDomain.centeredCoord_segment (g.deformStart_lt_deformStop α) _
  rw [fibreTreeSerreGraphIso_equivE, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, hM, hσ]
  simp only [reglueParam_def]
  rw [reglueNodePos_def, hdom, hV, deformSegmentSerreGraphIso_equivE, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, serreGraph_src, hcX, hcD.trans (hg (f.val, b)).1]
  -- `!![ε, 0; 0, 1] * !![1, ε⁻¹ s; 0, 1] = !![1, s; 0, 1] * !![ε, 0; 0, 1]`.
  have hε : (x.branchScale α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (x.branchScale_pos α).ne'
  rw [smul_mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hε]
  -- The two sides name the flag of `f` as a flag of `x.domain` and of `g.deformDomain`, which
  -- has the flags of `x.domain` by the exposed body of `deformDomain`.
  rfl

/-! ### The marks of the segment of the moved domain -/

namespace GluingParam

variable (g : x.GluingParam) (α : A)

/-- The component of the segment of `x.domain` of a point read in the moved domain is the
component of the point. -/
@[simp]
theorem deformSegmentVertexEquiv_fst_deformSegmentPoint
    (p : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    g.deformSegmentVertexEquiv α (g.deformSegmentPoint α p).1 = p.1 :=
  Subtype.ext ((g.val_deformSegmentVertexEquiv α _).trans (g.val_fst_deformSegmentPoint α p))

/-- **The marks go to the components of the marks with the same label** along
`fibreTreeSerreGraphIso`, for the extra marks at `w = (x.φ α)⁻¹ ∘ x'` where each `x' j` lies on
the component of the auxiliary mark `j` of the curve over `x.b α`: the component of the mark `l`
of `deformSegmentMarking` goes to the component of the mark `l` of `c.fibreTree (x.b α)`. This is
the condition on the marks of a comparison of the smoothings of the two trees along
`fibreTreeSerreGraphIso`. -/
theorem fibreTreeSerreGraphIso_equivV_fst_deformSegmentMarking_point
    (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
    (hx' : ∀ j, (x' j).1 = ((α.val.2.chart.fibre (x.b α)).marking.point (.inr j)).1)
    (hw : (fun j ↦ (x.φ α).toIso.symm (x' j)) ∈ g.admissibleMarks α α.val.2.r)
    (l : Fin 2 ⊕ Fin α.val.2.r) :
    (g.fibreTreeSerreGraphIso α).equivV ((g.deformSegmentMarking α _ hw).point l).1 =
      ((α.val.2.chart.fibreTree (x.b α)).marking.point l).1 := by
  rw [fibreTreeSerreGraphIso_equivV, Equiv.trans_apply, deformSegmentMarking_point,
    deformSegmentVertexEquiv_fst_deformSegmentPoint, ← Iso.fst_apply]
  rcases l with l | j
  · rw [Sum.elim_inl, ← x.marking_point_inl α l, AuxiliaryIso.coe_toIso, AuxiliaryIso.apply_inl]
  · rw [Sum.elim_inr, AuxiliaryIso.toIso_trans, Iso.trans_apply, Iso.apply_symm_apply]
    exact α.val.2.chart.fst_fibreTreeIso_apply (x.b α) (hx' j)

end GluingParam

/-! ### The vectors of the special points -/

open GluingParam in
variable (x) in
/-- **The vectors of the segment of the moved domain and of the plumbed tree correspond**
([Pardon2016], §C.1). For all small gluing parameters `g` (`GluingParam.nearZero`), all
auxiliary marks `x'` such that `w = (x.φ α)⁻¹ ∘ x'` are admissible positions of extra marks
(`admissibleMarks`), and every special point `q` of the segment of the moved domain marked by
`deformSegmentMarking` at `w`, the vector `ζ.reglueVector` of the regluing parameter
`p = x.reglueParam α g x'` at the image of `q` under `fibreTreeSerreGraphIso` is a nonzero
multiple of `x.fibreTreeMatrix α v *ᵥ` the vector `TreeCurve.specialVector` of `q`, where `v` is
the component of `x.domain` of `q` and `ζ = x.branchCoord α`. This is the hypothesis `hyM` of a
comparison of the two smoothings along `fibreTreeSerreGraphIso`; the vectors of the marked segment
do not vanish (`StableCurve.TreeCurve.specialVector_ne_zero`), which is its hypothesis `hy0`. -/
theorem eventually_reglueVector_eq_smul_fibreTreeMatrix_mulVec (α : A) :
    ∀ᶠ g in nearZero x, ∀ (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
      (hw : (fun j ↦ (x.φ α).toIso.symm (x' j)) ∈ g.admissibleMarks α α.val.2.r)
      (q : (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).Flag × Bool ⊕ (Fin 2 ⊕ Fin α.val.2.r)),
      ∃ a : ℂ, a ≠ 0 ∧
        (x.branchCoord α).reglueVector (α.val.2.chart.fibreTreeIso (x.b α))
            (x.reglueParam α g x').1 (x.reglueParam α g x').2.2
            (Sum.map (g.fibreTreeSerreGraphIso α).equivE id q) =
          a • ((x.fibreTreeMatrix α (g.deformSegmentVertexEquiv α
              (((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
                (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
                  (g.deformSegmentMarking α _ hw)).marking.specialPoint q).1) :
              Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
            ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
              (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
                (g.deformSegmentMarking α _ hw)).specialVector q) := by
  filter_upwards [eventually_mobiusMatrix_mul_reglueParam_eq_smul x α] with g hg x' hw q
  rcases q with e | l
  · obtain ⟨k, hk, h⟩ := hg x' e
    refine ⟨k, hk, ?_⟩
    have h' := congrArg (· *ᵥ ![(0 : ℂ), 1]) h
    rw [Matrix.mul_affine_mulVec_vecCons_one, add_zero, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mul_dilation_mulVec_vecCons_one, mul_zero] at h'
    rw [Sum.map_inl, CurveChart.BranchCoordinates.reglueVector_inl, h',
      StableCurve.TreeCurve.specialVector_inl,
      ← deformSegmentSerreGraphIso_equivV]
    congr 3
    · rw [Marking.specialPoint_inl, serreGraph_src]
    · exact (congrFun (StableCurve.TreeCurve.centeredCoord_withMarking
        (C := (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).toTreeCurve) (g.deformSegmentMarking α _ hw)) e).symm
  · -- The homogeneous coordinates of the image of the point of the segment of `x.domain` that
    -- the mark `l` stands for.
    have key : ∀ p : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
        OnePoint ℂ, ∃ a : ℂ, a ≠ 0 ∧
          OnePoint.toHomogeneous
              (((x.φ α).trans (α.val.2.chart.fibreTreeIso (x.b α))).toIso p).2 =
            a • ((x.fibreTreeMatrix α p.1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
              OnePoint.toHomogeneous p.2) := by
      rintro ⟨v, z⟩
      rw [x.apply_mk_eq_fibreTreeMatrix_smul α v z]
      exact OnePoint.exists_toHomogeneous_smul_eq_smul_mulVec _ z
    obtain ⟨a, ha, h⟩ := key (Sum.elim (x.domain.segment (x.start α) (x.stop α)
      (x.start_lt_stop α)).marking.point (fun j ↦ (x.φ α).toIso.symm (x' j)) l)
    refine ⟨a, ha, ?_⟩
    rw [Sum.map_inr, id_eq, StableCurve.TreeCurve.specialVector_def,
      StableCurve.TreeCurve.marking_withMarking, Marking.specialPoint_inr,
      g.deformSegmentMarking_point α _ hw l, deformSegmentVertexEquiv_fst_deformSegmentPoint,
      snd_deformSegmentPoint, ← h, AuxiliaryIso.toIso_trans, Iso.trans_apply]
    rcases l with l | j
    · rw [Sum.elim_inl, CurveChart.BranchCoordinates.reglueVector_inr_inl,
        CurveChart.BranchCoordinates.specialVector_inr, ← x.marking_point_inl α l,
        (x.φ α).coe_toIso, AuxiliaryIso.apply_inl, AuxiliaryIso.coe_toIso,
        CurveChart.fibreTreeIso_point]
    · rw [Sum.elim_inr, CurveChart.BranchCoordinates.reglueVector_inr_inr, reglueParam_def,
        Iso.apply_symm_apply]

/-! ### The smoothing of the marked segment is the plumbed tree -/

variable (x) in
/-- **The gluing parameters at which the marked segment and the plumbed tree compare**: the `g`
at which, for all auxiliary marks `x'`, the coordinates of the plumbed tree of
`x.reglueParam α g x'` at the branches are nonzero multiples of `x.fibreTreeMatrix α v` times the
centred coordinates of the segment of the moved domain rescaled by `ε = x.branchScale α`
(`eventually_mobiusMatrix_mul_reglueParam_eq_smul`), and, for admissible extra marks at
`(x.φ α)⁻¹ ∘ x'`, the vectors of its special points are nonzero multiples of
`x.fibreTreeMatrix α v` applied to those of the marked segment
(`eventually_reglueVector_eq_smul_fibreTreeMatrix_mulVec`). Every small gluing parameter is one
(`eventually_mem_plumbedSegmentParams`). -/
def plumbedSegmentParams (α : A) : Set x.GluingParam :=
  {g | (∀ (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
      (e : (serreGraph (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).data).E),
      ∃ k : ℂ, k ≠ 0 ∧
        ((x.branchCoord α).mobiusMatrix (α.val.2.chart.fibreTreeIso (x.b α))
            ((g.fibreTreeSerreGraphIso α).equivE e) : Matrix (Fin 2) (Fin 2) ℂ) *
          !![1, (x.reglueParam α g x').1
            ((α.val.2.chart.fibreTreeIso (x.b α)).toIso.branchEquiv.symm
              ((g.fibreTreeSerreGraphIso α).equivE e)); 0, 1] =
        k • ((x.fibreTreeMatrix α ((g.deformSegmentSerreGraphIso α).equivV
            ((serreGraph (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
              (g.deformStart_lt_deformStop α)).data).src e)) : Matrix (Fin 2) (Fin 2) ℂ) *
          ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
              (g.deformStart_lt_deformStop α)).centeredCoord e *
            !![(x.branchScale α : ℂ), 0; 0, 1]))) ∧
    ∀ (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
      (hw : (fun j ↦ (x.φ α).toIso.symm (x' j)) ∈ g.admissibleMarks α α.val.2.r)
      (q : (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).Flag × Bool ⊕ (Fin 2 ⊕ Fin α.val.2.r)),
      ∃ a : ℂ, a ≠ 0 ∧
        (x.branchCoord α).reglueVector (α.val.2.chart.fibreTreeIso (x.b α))
            (x.reglueParam α g x').1 (x.reglueParam α g x').2.2
            (Sum.map (g.fibreTreeSerreGraphIso α).equivE id q) =
          a • ((x.fibreTreeMatrix α (g.deformSegmentVertexEquiv α
              (((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
                (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
                  (g.deformSegmentMarking α _ hw)).marking.specialPoint q).1) :
              Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
            ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
              (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
                (g.deformSegmentMarking α _ hw)).specialVector q)}

/-- Membership in `plumbedSegmentParams`: the coordinates of the plumbed tree at the branches
and the vectors of its special points are nonzero multiples of those of the marked segment,
carried by `x.fibreTreeMatrix α v`. -/
theorem mem_plumbedSegmentParams_iff {α : A} {g : x.GluingParam} :
    g ∈ x.plumbedSegmentParams α ↔
    (∀ (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
        (e : (serreGraph (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).data).E),
        ∃ k : ℂ, k ≠ 0 ∧
          ((x.branchCoord α).mobiusMatrix (α.val.2.chart.fibreTreeIso (x.b α))
              ((g.fibreTreeSerreGraphIso α).equivE e) : Matrix (Fin 2) (Fin 2) ℂ) *
            !![1, (x.reglueParam α g x').1
              ((α.val.2.chart.fibreTreeIso (x.b α)).toIso.branchEquiv.symm
                ((g.fibreTreeSerreGraphIso α).equivE e)); 0, 1] =
          k • ((x.fibreTreeMatrix α ((g.deformSegmentSerreGraphIso α).equivV
              ((serreGraph (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
                (g.deformStart_lt_deformStop α)).data).src e)) : Matrix (Fin 2) (Fin 2) ℂ) *
            ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
                (g.deformStart_lt_deformStop α)).centeredCoord e *
              !![(x.branchScale α : ℂ), 0; 0, 1]))) ∧
      ∀ (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
        (hw : (fun j ↦ (x.φ α).toIso.symm (x' j)) ∈ g.admissibleMarks α α.val.2.r)
        (q : (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).Flag × Bool ⊕ (Fin 2 ⊕ Fin α.val.2.r)),
        ∃ a : ℂ, a ≠ 0 ∧
          (x.branchCoord α).reglueVector (α.val.2.chart.fibreTreeIso (x.b α))
              (x.reglueParam α g x').1 (x.reglueParam α g x').2.2
              (Sum.map (g.fibreTreeSerreGraphIso α).equivE id q) =
            a • ((x.fibreTreeMatrix α (g.deformSegmentVertexEquiv α
                (((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
                  (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
                    (g.deformSegmentMarking α _ hw)).marking.specialPoint q).1) :
                Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
              ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
                (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
                  (g.deformSegmentMarking α _ hw)).specialVector q) :=
  (Iff.rfl)

variable (x) in
/-- Every small gluing parameter is one at which the marked segment and the plumbed tree
compare. -/
theorem eventually_mem_plumbedSegmentParams (α : A) :
    ∀ᶠ g in GluingParam.nearZero x, g ∈ x.plumbedSegmentParams α :=
  (eventually_mobiusMatrix_mul_reglueParam_eq_smul x α).and
    (eventually_reglueVector_eq_smul_fibreTreeMatrix_mulVec x α)

variable (x) in
/-- **The hypotheses of `GluingParam.plumbedSegmentIso` hold near the centre**: for all small
gluing parameters `g` and all auxiliary marks `x'` near the present ones, `g` is one at which the
marked segment and the plumbed tree compare, and the regluing parameter `x.reglueParam α g x'`
is a parameter of the plumbed tree. -/
theorem eventually_mem_plumbedSegmentParams_and_reglueParam_mem (α : A) :
    ∀ᶠ q in GluingParam.nearZero x ×ˢ
        𝓝 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr),
      q.1 ∈ x.plumbedSegmentParams α ∧
        x.reglueParam α q.1 q.2 ∈ (x.branchCoord α).plumbingParameters :=
  ((eventually_mem_plumbedSegmentParams x α).prod_inl _).and
    (eventually_reglueParam_mem_plumbingParameters x α)

variable (x) in
/-- **The extra marks of the auxiliary marks are admissible near the centre**: for all small
gluing parameters `g` and all auxiliary marks `x'` near the present ones, the extra marks
`w = (x.φ α)⁻¹ ∘ x'` are admissible for `g` (`GluingParam.admissibleMarks`). Since `x.φ α`
keeps every label (`perm_φ_eq_one`), the map `x' ↦ (x.φ α)⁻¹ ∘ x'` is
`(x.φ α).symm.mapPosition`, which is continuous (`AuxiliaryIso.continuous_mapPosition`) and
sends the present auxiliary marks to the extra marks of the datum `α`
(`AuxiliaryIso.mapPosition_point_comp_inr`), near which
`GluingParam.eventually_marking_mem_admissibleMarks` applies. -/
theorem eventually_φ_symm_mem_admissibleMarks (α : A) :
    ∀ᶠ q in GluingParam.nearZero x ×ˢ
        𝓝 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr),
      (fun j ↦ (x.φ α).toIso.symm (q.2 j)) ∈ q.1.admissibleMarks α α.val.2.r := by
  have he : ∀ x', (fun j ↦ (x.φ α).toIso.symm (x' j)) = (x.φ α).symm.mapPosition x' := fun x' ↦
    funext fun j ↦ by
      simp [AuxiliaryIso.mapPosition_apply, x.perm_φ_eq_one, ← AuxiliaryIso.coe_toIso]
  simp only [he]
  exact (tendsto_id.prodMap (((x.φ α).symm.continuous_mapPosition.tendsto _).trans_eq
    (by rw [AuxiliaryIso.mapPosition_point_comp_inr]))).eventually
    (GluingParam.eventually_marking_mem_admissibleMarks (x := x) α)

namespace GluingParam

variable (g : x.GluingParam) (α : A)

/-- At a parameter of the plumbed tree, each auxiliary mark `x' j` lies on the component of the
auxiliary mark `j` of the curve over `x.b α`. -/
theorem fst_eq_of_reglueParam_mem_plumbingParameters
    {x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i}
    (hp : x.reglueParam α g x' ∈ (x.branchCoord α).plumbingParameters) (j : Fin α.val.2.r) :
    (x' j).1 = ((α.val.2.chart.fibre (x.b α)).marking.point (.inr j)).1 := by
  have := ((x.branchCoord α).mem_plumbingParameters_iff.1 hp).2 j
  rwa [reglueParam_def] at this

/-- **The smoothing of the marked segment at rescaled coordinates is the plumbed tree**
([Pardon2016], §C.1). Let `ε = x.branchScale α`, `g` a gluing parameter at which the marked
segment and the plumbed tree compare (`plumbedSegmentParams`), `x'` auxiliary marks whose
regluing parameter `p = x.reglueParam α g x'` is a parameter of the plumbed tree, with
admissible extra marks `w = (x.φ α)⁻¹ ∘ x'`, and `h` radii that fit the necks of the segment of
the moved domain marked by `deformSegmentMarking` at `w`, at its centred coordinates, its vectors
and its gluing parameters. Smooth that marked segment at the coordinates
`centeredCoord e * !![ε, 0; 0, 1]`, its vectors and its gluing parameters multiplied by `ε⁻²`
(radii from `TreeCurve.NeckDiscs.mul_dilation_inv_sq_smul`). This is an isomorphism of trees of
spheres from that smoothing onto the plumbed tree `(x.branchCoord α).plumbedTree p hp`:
`TreeCurve.smoothingIsoOfSerreGraphIso` along `fibreTreeSerreGraphIso`, acting on the class of
a component `v` by `x.fibreTreeMatrix α v` (`plumbedSegmentIso_mk`). All the hypotheses hold
for small gluing parameters and auxiliary marks near the present ones
(`eventually_mem_plumbedSegmentParams_and_reglueParam_mem`), except `hw` and `h`. -/
def plumbedSegmentIso (hg : g ∈ x.plumbedSegmentParams α)
    (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
    (hp : x.reglueParam α g x' ∈ (x.branchCoord α).plumbingParameters)
    (hw : (fun j ↦ (x.φ α).toIso.symm (x' j)) ∈ g.admissibleMarks α α.val.2.r)
    (h : ∃ r, ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
          (g.deformSegmentMarking α _ hw)).NeckDiscs
        (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).centeredCoord
        ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
            (g.deformSegmentMarking α _ hw)).specialVector
        ((g.deformDomain.segment _ _ (g.deformStart_lt_deformStop α)).glueParam
          (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α) g.glueBreakParam)
          (g.nodeParam ∘ Subtype.val)) r) :
    (((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
          (g.deformSegmentMarking α _ hw)).smoothing
        (Z := fun e ↦ (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).centeredCoord e * !![(x.branchScale α : ℂ), 0; 0, 1])
        (((x.branchScale α : ℂ) ^ 2)⁻¹ •
          (g.deformDomain.segment _ _ (g.deformStart_lt_deformStop α)).glueParam
            (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α) g.glueBreakParam)
            (g.nodeParam ∘ Subtype.val))
        (h.elim fun _ hr ↦ ⟨_, hr.mul_dilation_inv_sq_smul
          (Complex.ofReal_ne_zero.2 (x.branchScale_pos α).ne')⟩)
        (StableCurve.TreeCurve.eq_of_det_specialVector_eq_zero _)).Iso
      ((x.branchCoord α).plumbedTree _ hp) :=
  -- The plumbed tree is, by its exposed body (`plumbedTree_def`), the smoothing of
  -- `c.fibreTree (x.b α)` that this isomorphism has for target.
  StableCurve.TreeCurve.smoothingIsoOfSerreGraphIso
    (C := (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking (g.deformSegmentMarking α _ hw))
    (C' := α.val.2.chart.fibreTree (x.b α)) (g.fibreTreeSerreGraphIso α)
    (fun v ↦ x.fibreTreeMatrix α (g.deformSegmentVertexEquiv α v))
    (g.fibreTreeSerreGraphIso_equivV_fst_deformSegmentMarking_point α x'
      (g.fst_eq_of_reglueParam_mem_plumbingParameters α hp) hw)
    (g.reglueGlue_comp_edgeEquiv_symm_fst_fibreTreeSerreGraphIso_equivE α x')
    ((mem_plumbedSegmentParams_iff.1 hg).1 x') ((mem_plumbedSegmentParams_iff.1 hg).2 x' hw)
    (StableCurve.TreeCurve.specialVector_ne_zero _)
    _ _ _ (CurveChart.BranchCoordinates.eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp)

variable {g α} {hg : g ∈ x.plumbedSegmentParams α}
  {x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i}
  {hp : x.reglueParam α g x' ∈ (x.branchCoord α).plumbingParameters}
  {hw : (fun j ↦ (x.φ α).toIso.symm (x' j)) ∈ g.admissibleMarks α α.val.2.r}
  {h : ∃ r, ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
    (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
      (g.deformSegmentMarking α _ hw)).NeckDiscs
    (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).centeredCoord
    ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
        (g.deformSegmentMarking α _ hw)).specialVector
    ((g.deformDomain.segment _ _ (g.deformStart_lt_deformStop α)).glueParam
      (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α) g.glueBreakParam)
      (g.nodeParam ∘ Subtype.val)) r}

/-- The isomorphism from the smoothing of the marked segment at rescaled coordinates onto the
plumbed tree is `TreeCurve.smoothingIsoOfSerreGraphIso` along `fibreTreeSerreGraphIso`, with the
matrix `x.fibreTreeMatrix α (g.deformSegmentVertexEquiv α v)` at each component `v`. -/
theorem plumbedSegmentIso_def :
    g.plumbedSegmentIso α hg x' hp hw h =
    StableCurve.TreeCurve.smoothingIsoOfSerreGraphIso
      (C := (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking (g.deformSegmentMarking α _ hw))
      (C' := α.val.2.chart.fibreTree (x.b α)) (g.fibreTreeSerreGraphIso α)
      (fun v ↦ x.fibreTreeMatrix α (g.deformSegmentVertexEquiv α v))
      (g.fibreTreeSerreGraphIso_equivV_fst_deformSegmentMarking_point α x'
        (g.fst_eq_of_reglueParam_mem_plumbingParameters α hp) hw)
      (g.reglueGlue_comp_edgeEquiv_symm_fst_fibreTreeSerreGraphIso_equivE α x')
      -- `by exact` elaborates these after the coordinates and the vectors are fixed by the left
      -- side; elaborated at once, they fix them first, in a form that does not match it.
      (by exact (mem_plumbedSegmentParams_iff.1 hg).1 x')
      (by exact (mem_plumbedSegmentParams_iff.1 hg).2 x' hw)
      (StableCurve.TreeCurve.specialVector_ne_zero _)
      _ _ _
      (CurveChart.BranchCoordinates.eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp) :=
  (rfl)

/-- **The isomorphism onto the plumbed tree acts by `x.fibreTreeMatrix α v` on the class of
`v`**: `plumbedSegmentIso` sends the point `smoothingMoebius v • z` of the class of a component
`v` of the marked segment, in the coordinates `centeredCoord e * !![ε, 0; 0, 1]` and at the
gluing parameters multiplied by `ε⁻²`, to the point
`smoothingMoebius v' • (x.fibreTreeMatrix α v • z)` of the class in the plumbed tree of the image
`v'` of `v` under `fibreTreeSerreGraphIso` (`TreeCurve.smoothingIsoOfSerreGraphIso_mk`). -/
theorem plumbedSegmentIso_mk
    (v : ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
        (g.deformSegmentMarking α _ hw)).V) (z : OnePoint ℂ) :
    g.plumbedSegmentIso α hg x' hp hw h
        ⟨(((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
            (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
              (g.deformSegmentMarking α _ hw)).smoothingComponentEquiv _ _ _).symm
            (((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
              (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
                (g.deformSegmentMarking α _ hw)).data.contractClass _ v),
          ((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
            (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
              (g.deformSegmentMarking α _ hw)).smoothingMoebius
            (fun e ↦ (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
              (g.deformStart_lt_deformStop α)).centeredCoord e *
                !![(x.branchScale α : ℂ), 0; 0, 1])
            (((x.branchScale α : ℂ) ^ 2)⁻¹ •
              (g.deformDomain.segment _ _ (g.deformStart_lt_deformStop α)).glueParam
                (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α)
                  g.glueBreakParam)
                (g.nodeParam ∘ Subtype.val)) v • z⟩ =
      ⟨((α.val.2.chart.fibreTree (x.b α)).smoothingComponentEquiv
            ((x.reglueParam α g x').2.1 ∘
              (α.val.2.chart.fibreTreeIso (x.b α)).toIso.edgeEquiv.symm)
            ⟨_, CurveChart.BranchCoordinates.neckDiscs_of_mem_plumbingParameters hp⟩
            (CurveChart.BranchCoordinates.eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters
              hp)).symm
          ((α.val.2.chart.fibreTree (x.b α)).data.contractClass _
            ((g.fibreTreeSerreGraphIso α).equivV v)),
        (α.val.2.chart.fibreTree (x.b α)).smoothingMoebius
            (fun e ↦ ((x.branchCoord α).mobiusMatrix (α.val.2.chart.fibreTreeIso (x.b α)) e :
                Matrix (Fin 2) (Fin 2) ℂ) *
              !![1, (x.reglueParam α g x').1
                ((α.val.2.chart.fibreTreeIso (x.b α)).toIso.branchEquiv.symm e); 0, 1])
            ((x.reglueParam α g x').2.1 ∘
              (α.val.2.chart.fibreTreeIso (x.b α)).toIso.edgeEquiv.symm)
            ((g.fibreTreeSerreGraphIso α).equivV v) •
          (x.fibreTreeMatrix α (g.deformSegmentVertexEquiv α v) • z)⟩ :=
  StableCurve.TreeCurve.smoothingIsoOfSerreGraphIso_mk _ _ v z

/-- `plumbedSegmentIso` on the image of a point `q` of the segment of the moved domain under
`TreeCurve.smoothingNormalizationMap` at rescaled coordinates: it is the image under
`TreeCurve.smoothingNormalizationMap` of `c.fibreTree (x.b α)` of the point of the component
`(fibreTreeSerreGraphIso g α).equivV q.1` with coordinate `x.fibreTreeMatrix α v • q.2`, for `v`
the component of `x.domain` of `q`
(`TreeCurve.smoothingIsoOfSerreGraphIso_smoothingNormalizationMap`). -/
theorem plumbedSegmentIso_smoothingNormalizationMap
    (q : Σ _ : (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).V, OnePoint ℂ) :
    g.plumbedSegmentIso α hg x' hp hw h
        (((g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
            (g.deformSegmentMarking α _ hw)).smoothingNormalizationMap
          (Z := fun e ↦ (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
            (g.deformStart_lt_deformStop α)).centeredCoord e *
              !![(x.branchScale α : ℂ), 0; 0, 1])
          (((x.branchScale α : ℂ) ^ 2)⁻¹ •
            (g.deformDomain.segment _ _ (g.deformStart_lt_deformStop α)).glueParam
              (g.deformDomain.segmentParam _ _ (g.deformStart_lt_deformStop α)
                g.glueBreakParam)
              (g.nodeParam ∘ Subtype.val))
          (h.elim fun _ hr ↦ ⟨_, hr.mul_dilation_inv_sq_smul
            (Complex.ofReal_ne_zero.2 (x.branchScale_pos α).ne')⟩)
          (StableCurve.TreeCurve.eq_of_det_specialVector_eq_zero _) q) =
      (α.val.2.chart.fibreTree (x.b α)).smoothingNormalizationMap
        (Z := fun e ↦ ((x.branchCoord α).mobiusMatrix (α.val.2.chart.fibreTreeIso (x.b α)) e :
            Matrix (Fin 2) (Fin 2) ℂ) *
          !![1, (x.reglueParam α g x').1
            ((α.val.2.chart.fibreTreeIso (x.b α)).toIso.branchEquiv.symm e); 0, 1])
        ((x.reglueParam α g x').2.1 ∘
          (α.val.2.chart.fibreTreeIso (x.b α)).toIso.edgeEquiv.symm)
        ⟨_, CurveChart.BranchCoordinates.neckDiscs_of_mem_plumbingParameters hp⟩
        (CurveChart.BranchCoordinates.eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp)
        ⟨(g.fibreTreeSerreGraphIso α).equivV q.1,
          x.fibreTreeMatrix α (g.deformSegmentVertexEquiv α q.1) • q.2⟩ := by
  rw [plumbedSegmentIso_def]
  exact StableCurve.TreeCurve.smoothingIsoOfSerreGraphIso_smoothingNormalizationMap
    (C := (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
      (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking (g.deformSegmentMarking α _ hw))
    _ _ q

end GluingParam

/-! ### The marked glued segment is the plumbed curve -/

namespace GluingParam

variable (g : x.GluingParam) (α : A)
  (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)

/-- **The marked glued segment is the plumbed tree** ([Pardon2016], §C.1). Let `g` be a gluing
parameter at which the marked segment and the plumbed tree compare (`plumbedSegmentParams`) and
`x'` auxiliary marks whose regluing parameter `p = x.reglueParam α g x'` is a parameter of the
plumbed tree, with admissible extra marks `w = (x.φ α)⁻¹ ∘ x'`. This is an isomorphism of trees
of spheres from the glued segment `g.gluedSegment hr α`, marked by `gluedMarking` at `w`, onto the
plumbed tree `(x.branchCoord α).plumbedTree p hp`: the inverse of `gluedMarkingIso`, followed by
`TreeCurve.smoothingIsoOfDilation` from the centred coordinates of the marked segment to these
coordinates rescaled by `ε = x.branchScale α`, with the gluing parameters multiplied by `ε⁻²`, and
by `plumbedSegmentIso`. On the points of the segment it acts by `x.φ α`
(`gluedPlumbedTreeIso_gluedSegmentPoint`). The hypotheses `hg` and `hp` hold for small gluing
parameters and auxiliary marks near the present ones
(`eventually_mem_plumbedSegmentParams_and_reglueParam_mem`), and so does `hw`
(`eventually_φ_symm_mem_admissibleMarks`). -/
def gluedPlumbedTreeIso (hg : g ∈ x.plumbedSegmentParams α)
    (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
    (hp : x.reglueParam α g x' ∈ (x.branchCoord α).plumbingParameters)
    (hw : (fun j ↦ (x.φ α).toIso.symm (x' j)) ∈ g.admissibleMarks α α.val.2.r) :
    ((g.gluedSegment hr α).toTreeCurve.withMarking (g.gluedMarking hr α _ hw)).Iso
      ((x.branchCoord α).plumbedTree _ hp) :=
  (g.gluedMarkingIso hr α _ hw).symm.trans
    ((StableCurve.TreeCurve.smoothingIsoOfDilation
        (C := (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
            (g.deformSegmentMarking α _ hw))
        (Z' := fun e ↦ (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).centeredCoord e *
            !![(x.branchScale α : ℂ), 0; 0, 1])
        (Complex.ofReal_ne_zero.2 (x.branchScale_pos α).ne')
        (fun e ↦ congrArg (· * _)
          (congrFun (StableCurve.TreeCurve.centeredCoord_withMarking _ _) e).symm) rfl
        (g.exists_neckDiscs_withMarking_deformSegmentMarking hr α hw) _
        (StableCurve.TreeCurve.eq_of_det_specialVector_eq_zero _)).trans
      (g.plumbedSegmentIso α hg x' hp hw
        (g.exists_neckDiscs_withMarking_deformSegmentMarking_centeredCoord hr α hw)))

/-- **The marked glued segment is the plumbed curve** ([Pardon2016], §C.1). Under the hypotheses
of `gluedPlumbedTreeIso`, this is the arrow, keeping every label, from the glued segment
`g.gluedSegment hr α` marked by `gluedMarking` at `w = (x.φ α)⁻¹ ∘ x'`, with its two punctures as
ordered marks and the points `w j` as auxiliary marks, onto the plumbed curve
`(x.branchCoord α).plumbedCurve p hp` of `p = x.reglueParam α g x'`. Its isomorphism of nodal
curves is that of `gluedPlumbedTreeIso` (`toIso_gluedPlumbedCurveIso`), and on the glued curves
it acts by `x.φ α` on the points of the segment
(`gluedCurveHomeomorph_gluedPlumbedCurveIso_mk_gluedSegmentPoint`). -/
def gluedPlumbedCurveIso (hg : g ∈ x.plumbedSegmentParams α)
    (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i)
    (hp : x.reglueParam α g x' ∈ (x.branchCoord α).plumbingParameters)
    (hw : (fun j ↦ (x.φ α).toIso.symm (x' j)) ∈ g.admissibleMarks α α.val.2.r) :
    ((g.gluedSegment hr α).toTreeCurve.withMarking
        (g.gluedMarking hr α _ hw)).toAuxiliaryMarkedCurve ⟶
      (x.branchCoord α).plumbedCurve _ hp :=
  AuxiliaryIso.ofApplyEq (g.gluedPlumbedTreeIso α hr hg x' hp hw).toIso
    -- The mark `l` of a tree of spheres is, as a curve with ordered and auxiliary marks, the mark
    -- of the same label (`toAuxiliaryMarkedCurve` is reducible).
    fun l ↦ StableCurve.TreeCurve.Iso.apply_point _ l

variable {g α hr} {hg : g ∈ x.plumbedSegmentParams α}
  {x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i}
  {hp : x.reglueParam α g x' ∈ (x.branchCoord α).plumbingParameters}
  {hw : (fun j ↦ (x.φ α).toIso.symm (x' j)) ∈ g.admissibleMarks α α.val.2.r}

/-- The isomorphism from the marked glued segment onto the plumbed tree is the inverse of
`gluedMarkingIso`, followed by `TreeCurve.smoothingIsoOfDilation` and by `plumbedSegmentIso`. -/
theorem gluedPlumbedTreeIso_def :
    g.gluedPlumbedTreeIso α hr hg x' hp hw =
      (g.gluedMarkingIso hr α _ hw).symm.trans
        ((StableCurve.TreeCurve.smoothingIsoOfDilation
            (C := (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
              (g.deformStart_lt_deformStop α)).toTreeCurve.withMarking
                (g.deformSegmentMarking α _ hw))
            (Z' := fun e ↦ (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
              (g.deformStart_lt_deformStop α)).centeredCoord e *
                !![(x.branchScale α : ℂ), 0; 0, 1])
            (Complex.ofReal_ne_zero.2 (x.branchScale_pos α).ne')
            (fun e ↦ congrArg (· * _)
              (congrFun (StableCurve.TreeCurve.centeredCoord_withMarking _ _) e).symm) rfl
            (g.exists_neckDiscs_withMarking_deformSegmentMarking hr α hw) _
            (StableCurve.TreeCurve.eq_of_det_specialVector_eq_zero _)).trans
          (g.plumbedSegmentIso α hg x' hp hw
            (g.exists_neckDiscs_withMarking_deformSegmentMarking_centeredCoord hr α hw))) :=
  (rfl)

/-- The arrow from the marked glued segment onto the plumbed curve is
`TauCeti.NodalGluing.AuxiliaryIso.ofApplyEq` of the isomorphism of nodal curves of
`gluedPlumbedTreeIso`. -/
theorem gluedPlumbedCurveIso_def :
    g.gluedPlumbedCurveIso α hr hg x' hp hw =
      AuxiliaryIso.ofApplyEq (g.gluedPlumbedTreeIso α hr hg x' hp hw).toIso
        fun l ↦ StableCurve.TreeCurve.Iso.apply_point _ l :=
  (rfl)

/-- The isomorphism of nodal curves of the arrow `gluedPlumbedCurveIso` is that of
`gluedPlumbedTreeIso`. -/
@[simp]
theorem toIso_gluedPlumbedCurveIso :
    AuxiliaryIso.toIso
        (m := ((g.gluedSegment hr α).toTreeCurve.withMarking
          (g.gluedMarking hr α _ hw)).toAuxiliaryMarkedCurve.marking)
        (m' := ((x.branchCoord α).plumbedCurve _ hp).marking)
        (g.gluedPlumbedCurveIso α hr hg x' hp hw) =
      (g.gluedPlumbedTreeIso α hr hg x' hp hw).toIso := by
  rw [gluedPlumbedCurveIso_def]
  exact AuxiliaryIso.toIso_ofApplyEq ..

/-- **The isomorphism onto the plumbed tree on the points of the segment.** The isomorphism
`gluedPlumbedTreeIso` sends the point `gluedSegmentPoint hr α z` of the glued segment of a point
`z` of the segment of `x.domain` to the image under `TreeCurve.smoothingNormalizationMap` of
`c.fibreTree (x.b α)`, at the data of the plumbed tree, of the image of `z` under `x.φ α` followed
by `c.fibreTreeIso (x.b α)`. -/
theorem gluedPlumbedTreeIso_gluedSegmentPoint
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    g.gluedPlumbedTreeIso α hr hg x' hp hw (g.gluedSegmentPoint hr α z) =
      (α.val.2.chart.fibreTree (x.b α)).smoothingNormalizationMap
        (Z := fun e ↦ ((x.branchCoord α).mobiusMatrix (α.val.2.chart.fibreTreeIso (x.b α)) e :
            Matrix (Fin 2) (Fin 2) ℂ) *
          !![1, (x.reglueParam α g x').1
            ((α.val.2.chart.fibreTreeIso (x.b α)).toIso.branchEquiv.symm e); 0, 1])
        ((x.reglueParam α g x').2.1 ∘
          (α.val.2.chart.fibreTreeIso (x.b α)).toIso.edgeEquiv.symm)
        ⟨_, CurveChart.BranchCoordinates.neckDiscs_of_mem_plumbingParameters hp⟩
        (CurveChart.BranchCoordinates.eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp)
        ((α.val.2.chart.fibreTreeIso (x.b α)).toIso ((x.φ α).toIso z)) := by
  obtain ⟨v, z⟩ := z
  have hB : (⟨(g.fibreTreeSerreGraphIso α).equivV (g.deformSegmentPoint α ⟨v, z⟩).1,
      x.fibreTreeMatrix α (g.deformSegmentVertexEquiv α (g.deformSegmentPoint α ⟨v, z⟩).1) •
        (g.deformSegmentPoint α ⟨v, z⟩).2⟩ : Σ _ : (α.val.2.chart.fibreTree (x.b α)).V,
          OnePoint ℂ) =
      (α.val.2.chart.fibreTreeIso (x.b α)).toIso ((x.φ α).toIso ⟨v, z⟩) := by
    rw [fibreTreeSerreGraphIso_equivV, Equiv.trans_apply,
      deformSegmentVertexEquiv_fst_deformSegmentPoint, snd_deformSegmentPoint, ← Iso.trans_apply,
      ← AuxiliaryIso.toIso_trans, apply_mk_eq_fibreTreeMatrix_smul]
  rw [gluedPlumbedTreeIso_def, AuxiliaryIso.trans_apply, AuxiliaryIso.trans_apply,
    ← g.gluedMarkingIso_smoothingNormalizationMap_deformSegmentPoint hr α _ hw,
    AuxiliaryIso.symm_apply_apply,
    StableCurve.TreeCurve.smoothingIsoOfDilation_smoothingNormalizationMap,
    plumbedSegmentIso_smoothingNormalizationMap, hB]

/-- **The arrow onto the plumbed curve acts by `x.φ α` on the points of the segment**
([Pardon2016], §C.1). The map of glued curves of `gluedPlumbedCurveIso` sends the class of the
point `gluedSegmentPoint hr α z` of the glued segment, which in the glued curve of
`g.glueDomain hr` is the image under `TrajectoryDomain.glueIncl` of the point of `x.domain` of the
same component and coordinate as `z` (`restrictGluedIncl_mk_gluedSegmentPoint`), to the image
under `(x.branchCoord α).plumbedProj (x.reglueParam α g x') hp` of the point that `x.φ α` gives
for `z`. -/
theorem gluedCurveHomeomorph_gluedPlumbedCurveIso_mk_gluedSegmentPoint
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    (AuxiliaryIso.toIso
        (m := ((g.gluedSegment hr α).toTreeCurve.withMarking
          (g.gluedMarking hr α _ hw)).toAuxiliaryMarkedCurve.marking)
        (m' := ((x.branchCoord α).plumbedCurve _ hp).marking)
        (g.gluedPlumbedCurveIso α hr hg x' hp hw)).gluedCurveHomeomorph
        (Quotient.mk _ (g.gluedSegmentPoint hr α z)) =
      (x.branchCoord α).plumbedProj _ hp ((x.φ α).toIso z) := by
  rw [toIso_gluedPlumbedCurveIso]
  -- Composed as terms: the glued curves of the plumbed curve and of the plumbed tree agree only up
  -- to unfolding `toAuxiliaryMarkedCurve`, so `rw` cannot use `gluedCurveHomeomorph_mk` here.
  exact (NodalGluing.Iso.gluedCurveHomeomorph_mk _ _).trans
    ((congrArg (Quotient.mk _) (gluedPlumbedTreeIso_gluedSegmentPoint z)).trans
      ((CurveChart.BranchCoordinates.plumbedProj_def _ _ hp _).trans
        (StableCurve.TreeCurve.smoothingIncl_def _ _ _ _ _)).symm)

/-- **The arrow onto the plumbed curve at a regluing parameter `(0, 0, x')`.** When the regluing
parameter `x.reglueParam α g x'` is `(0, 0, x')`, no node moved and none glued, the arrow
`gluedPlumbedCurveIso` sends the point `gluedSegmentPoint hr α z` of the glued segment to the
image under `(x.branchCoord α).plumbedCurveZeroIso`, carried along this equality
(`CurveChart.BranchCoordinates.plumbedCurveIsoOfEqZero`), of the point that `x.φ α` gives for
`z`. -/
theorem toIso_gluedPlumbedCurveIso_gluedSegmentPoint_of_eq_zero
    (hx : x' ∈ (α.val.2.chart.fibre (x.b α)).marking.auxiliaryPositions)
    (hpx : x.reglueParam α g x' = (0, 0, x'))
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    AuxiliaryIso.toIso
        (m := ((g.gluedSegment hr α).toTreeCurve.withMarking
          (g.gluedMarking hr α _ hw)).toAuxiliaryMarkedCurve.marking)
        (m' := ((x.branchCoord α).plumbedCurve _ hp).marking)
        (g.gluedPlumbedCurveIso α hr hg x' hp hw) (g.gluedSegmentPoint hr α z) =
      AuxiliaryIso.toIso
        (m := ((α.val.2.chart.fibre (x.b α)).withAuxiliary x' hx).marking)
        (m' := ((x.branchCoord α).plumbedCurve _ hp).marking)
        ((x.branchCoord α).plumbedCurveIsoOfEqZero hx hp hpx) ((x.φ α).toIso z) := by
  rw [toIso_gluedPlumbedCurveIso, CurveChart.BranchCoordinates.toIso_plumbedCurveIsoOfEqZero_apply]
  exact gluedPlumbedTreeIso_gluedSegmentPoint z

end GluingParam

/-- **The arrow onto the plumbed curve at zero parameters** ([Pardon2016], §C.1). At the gluing
parameter `0` and the present auxiliary marks `x₀` of the curve over `x.b α`, the regluing
parameter is `(0, 0, x₀)` (`reglueParam_zero`), and the arrow `gluedPlumbedCurveIso` from the
glued segment, marked at `(x.φ α)⁻¹ ∘ x₀`, onto the plumbed curve agrees with
`(x.branchCoord α).plumbedCurveZeroIso`, carried along that equality, after `x.φ α`: it sends the
point `gluedSegmentPoint hr α z` of the glued segment of a point `z` of the segment of `x.domain`
to the image under that arrow of the point that `x.φ α` gives for `z`. See also
`GluingParam.gluedCurveHomeomorph_glueDomainZeroIso_restrictGluedIncl_mk_gluedSegmentPoint`. -/
theorem toIso_gluedPlumbedCurveIso_zero_gluedSegmentPoint (α : A)
    (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
      (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
      ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
        (0 : x.GluingParam).nodeParam) r)
    (hg : (0 : x.GluingParam) ∈ x.plumbedSegmentParams α)
    (hp : x.reglueParam α 0 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr) ∈
      (x.branchCoord α).plumbingParameters)
    (hw : (fun j ↦ (x.φ α).toIso.symm ((α.val.2.chart.fibre (x.b α)).marking.point (.inr j))) ∈
      (0 : x.GluingParam).admissibleMarks α α.val.2.r)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    AuxiliaryIso.toIso
        (m := (((0 : x.GluingParam).gluedSegment hr α).toTreeCurve.withMarking
          ((0 : x.GluingParam).gluedMarking hr α _ hw)).toAuxiliaryMarkedCurve.marking)
        (m' := ((x.branchCoord α).plumbedCurve _ hp).marking)
        ((0 : x.GluingParam).gluedPlumbedCurveIso α hr hg _ hp hw)
        ((0 : x.GluingParam).gluedSegmentPoint hr α z) =
      AuxiliaryIso.toIso
        (m := ((α.val.2.chart.fibre (x.b α)).withAuxiliary _
          (α.val.2.chart.fibre (x.b α)).marking.point_comp_inr_mem_auxiliaryPositions).marking)
        (m' := ((x.branchCoord α).plumbedCurve _ hp).marking)
        ((x.branchCoord α).plumbedCurveIsoOfEqZero _ hp (x.reglueParam_zero α))
        ((x.φ α).toIso z) :=
  GluingParam.toIso_gluedPlumbedCurveIso_gluedSegmentPoint_of_eq_zero _ _ z

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
