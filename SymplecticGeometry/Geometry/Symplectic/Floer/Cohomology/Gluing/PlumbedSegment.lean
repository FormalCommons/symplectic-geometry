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
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Segment.Param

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

This file gives the first steps of the comparison of the two. The regluing parameter lies in the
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
`StableCurve.TreeCurve.Iso.smoothing` asks for at each flag
(`Floer.ThickenedTrajectory.GluingParam.reglueGlue_comp_edgeEquiv_symm_fibreTreeIso`). That
hypothesis is stated along the edge map of a tree isomorphism, so the identity is not `hτ`
itself: it is the hypothesis on the gluing parameters of the comparison along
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
(`Floer.ThickenedTrajectory.GluingParam.deformSegmentMarking`); the punctures are the points `0`
and `∞` of the end cylinders, which do not move
(`Floer.ThickenedTrajectory.GluingParam.deformSegmentPoint_marking_point`). When each `x' j` lies
on the component of the auxiliary mark `j`, `fibreTreeSerreGraphIso` sends the component of each
mark to the component of the mark of `c.fibreTree (x.b α)` with the same label
(`GluingParam.fibreTreeSerreGraphIso_equivV_fst_deformSegmentMarking_point`).
The vectors of the special points correspond along it
(`Floer.ThickenedTrajectory.eventually_reglueVector_eq_smul_fibreTreeMatrix_mulVec`): the vector
`ζ.reglueVector` at the image of a special point is a nonzero multiple of `x.fibreTreeMatrix α v`
applied to its homogeneous coordinates in the marked segment. At a node this is the identity of
the coordinates applied to `![0, 1]`, since the vector of a flag point is its centred coordinate
applied to `![0, 1]`; at a mark it is the action of `x.φ α` and `c.fibreTreeIso (x.b α)` on the
sphere of its component (`Floer.ThickenedTrajectory.apply_mk_eq_fibreTreeMatrix_smul`).

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.deformSegmentFlagEquiv`,
  `GluingParam.deformSegmentVertexEquiv`: the nodes and the components of the segment of the moved
  domain are those of the segment of `x.domain`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.deformSegmentSerreGraphIso`,
  `GluingParam.fibreTreeSerreGraphIso`: the isomorphisms of Serre graphs from the segment of the
  moved domain onto that of `x.domain`, and onto that of `c.fibreTree (x.b α)`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.deformSegmentMarking`: the marking of
  the segment of the moved domain by its punctures and the extra marks.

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
multiplied by `ε⁻²`, for `ε = x.branchScale α`. This is the hypothesis on the gluing parameters
of the comparison of the two smoothings along `fibreTreeSerreGraphIso`, whose map on nodes is
this map of flags, for the segment with its gluing parameters multiplied by `ε⁻²`. It is not the
hypothesis `hτ` of `StableCurve.TreeCurve.Iso.smoothing`, which is stated along a tree
isomorphism: moving the special points changes their cross ratios, so in general no tree
isomorphism has this map on flags. -/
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

/-- **The marks of the segment of the moved domain** are those of the segment of `x.domain`,
read in the moved domain (`deformSegmentPoint`): the punctures `0` and `∞` of the end cylinders,
which moving the special points keeps. -/
theorem deformSegmentPoint_marking_point (l : Fin 2) :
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

/-- The component of the segment of `x.domain` of a point read in the moved domain is the
component of the point. -/
@[simp]
theorem deformSegmentVertexEquiv_fst_deformSegmentPoint
    (p : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    g.deformSegmentVertexEquiv α (g.deformSegmentPoint α p).1 = p.1 :=
  Subtype.ext ((g.val_deformSegmentVertexEquiv α _).trans (g.val_fst_deformSegmentPoint α p))

/-- **The marking of the segment of the moved domain by the extra marks.** For admissible
positions `w` of `r` extra marks (`admissibleMarks`), the marks of the segment of the moved domain
`g.deformDomain` between `g.deformStart α` and `g.deformStop α` labelled by `Fin 2 ⊕ Fin r`: the
label `inl l` marks the mark `l` of the segment, and the label `inr j` the point `w j` read in the
moved domain (`deformSegmentPoint`, `TauCeti.NodalGluing.Marking.sumElim`). -/
def deformSegmentMarking {r : ℕ}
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
theorem deformSegmentMarking_point_inl {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) (l : Fin 2) :
    (g.deformSegmentMarking α w hw).point (.inl l) =
      (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).marking.point l :=
  Marking.point_sumElim_inl ..

/-- The mark `inr j` of `deformSegmentMarking` is the point `w j` read in the moved domain. -/
@[simp]
theorem deformSegmentMarking_point_inr {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) (j : Fin r) :
    (g.deformSegmentMarking α w hw).point (.inr j) = g.deformSegmentPoint α (w j) :=
  Marking.point_sumElim_inr ..

/-- Forgetting the extra marks of `deformSegmentMarking` gives back the marking of the segment of
the moved domain. -/
@[simp]
theorem reindex_inl_deformSegmentMarking {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) :
    (g.deformSegmentMarking α w hw).reindex .inl =
      (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
        (g.deformStart_lt_deformStop α)).marking :=
  Marking.reindex_inl_sumElim ..

/-- The point of the segment of `x.domain` that a mark of `deformSegmentMarking` stands for: the
mark `l` of the segment for `inl l`, and `w j` for `inr j`. -/
theorem deformSegmentMarking_point {r : ℕ}
    (w : Fin r → Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V,
      OnePoint ℂ) (hw : w ∈ g.admissibleMarks α r) (l : Fin 2 ⊕ Fin r) :
    (g.deformSegmentMarking α w hw).point l = g.deformSegmentPoint α
      (Sum.elim (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).marking.point w
        l) := by
  rcases l with l | j
  · rw [deformSegmentMarking_point_inl, Sum.elim_inl, deformSegmentPoint_marking_point]
  · rw [deformSegmentMarking_point_inr, Sum.elim_inr]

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

/-- The isomorphism `x.φ α` followed by `c.fibreTreeIso (x.b α)` carries the homogeneous
coordinates of a point `p` of the segment of `α` to a nonzero multiple of
`x.fibreTreeMatrix α p.1 *ᵥ` those of `p`. -/
private theorem exists_toHomogeneous_apply_eq_smul (α : A)
    (p : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    ∃ a : ℂ, a ≠ 0 ∧
      OnePoint.toHomogeneous (((x.φ α).trans (α.val.2.chart.fibreTreeIso (x.b α))).toIso p).2 =
        a • ((x.fibreTreeMatrix α p.1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          OnePoint.toHomogeneous p.2) := by
  have hne : (x.fibreTreeMatrix α p.1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
      OnePoint.toHomogeneous p.2 ≠ 0 := fun h0 ↦ OnePoint.toHomogeneous_ne_zero p.2
    (Matrix.eq_zero_of_mulVec_eq_zero (x.fibreTreeMatrix α p.1).det_ne_zero h0)
  obtain ⟨a, ha, h⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hne
  rw [OnePoint.ofHomogeneous_mulVec_toHomogeneous] at h
  refine ⟨a, ha, ?_⟩
  rw [← h, x.apply_mk_eq_fibreTreeMatrix_smul α p.1 p.2]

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
    have hU : !![1, (x.reglueParam α g x').1
        ((α.val.2.chart.fibreTreeIso (x.b α)).toIso.branchEquiv.symm
          ((g.fibreTreeSerreGraphIso α).equivE e)); 0, 1] *ᵥ ![0, 1] =
        ![(x.reglueParam α g x').1
          ((α.val.2.chart.fibreTreeIso (x.b α)).toIso.branchEquiv.symm
            ((g.fibreTreeSerreGraphIso α).equivE e)), 1] := by
      ext i; fin_cases i <;> simp
    have hD : !![(x.branchScale α : ℂ), 0; 0, 1] *ᵥ ![0, 1] = ![0, 1] := by
      ext i; fin_cases i <;> simp
    have h' := congrArg (· *ᵥ ![(0 : ℂ), 1]) h
    simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hU, hD] at h'
    rw [Sum.map_inl, CurveChart.BranchCoordinates.reglueVector_inl, h',
      StableCurve.TreeCurve.specialVector_inl,
      ← deformSegmentSerreGraphIso_equivV]
    congr 3
    · rw [Marking.specialPoint_inl, serreGraph_src]
    · exact (congrFun (StableCurve.TreeCurve.centeredCoord_withMarking
        (C := (g.deformDomain.segment (g.deformStart α) (g.deformStop α)
          (g.deformStart_lt_deformStop α)).toTreeCurve) (g.deformSegmentMarking α _ hw)) e).symm
  · obtain ⟨a, ha, h⟩ := exists_toHomogeneous_apply_eq_smul α
      (Sum.elim (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).marking.point
        (fun j ↦ (x.φ α).toIso.symm (x' j)) l)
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

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
