/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.NeckReadBack

/-!
# Reading sections and one-forms of the glued domain on the ends at an unsmoothed node

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter with radii `hr` that fit
the necks, `ρ₀` a radius and `e` a branch of `x.domain`, over the node `e.1`, with source `v`.
When the gluing parameter of the node vanishes, `g.nodeParam e.1 = 0`, the node is not smoothed:
each of its two sides is an end `s ∈ [0, ∞)` in the coordinates `(s, t)` of
`Gluing/NeckCoord.lean`, where the centred coordinate at the moved flag point of `e` is
`w = ρ₀ e^{-s - 2π i t}`. The side map `GluingParam.neckSide`, the read-back of sections
`GluingParam.neckSection` and the read-back of one-forms `GluingParam.neckForm` of
`Gluing/NeckReadBack.lean` are defined for every `(s, t)`, so on the end `s ≥ 0` they are the end
map and the read-backs, with their linearity lemmas and `GluingParam.neckForm_apply_zero_one` for
`(0,1)`-forms. This file adds what the ends have and the necks do not, the point of the node:

* the node point `GluingParam.endNode` is the image in the glued domain of the moved flag point of
  `e`, the point of centred coordinate `0`. The side map tends to it as `s → ∞`, uniformly in `t`
  (`GluingParam.tendsto_neckSide_atTop`), and for a node that is not a break, with
  `g.nodeParam e.1 = 0`, both sides give the same point, the node of the glued domain
  (`GluingParam.endNode_rev`);
* the value of a section `ξ` at the node point is its anchor (`GluingParam.endAnchor`), linear in
  `ξ`; the read-back of a section continuous at the node tends to the anchor
  (`GluingParam.tendsto_neckSection_atTop`).

The maps are defined for every `(s, t)` and every gluing parameter; only the later estimates need
the discs of radius `ρ₀` about the special points to be pairwise disjoint.

Following [Pardon2016], §C.4 and §C.6, the later steps measure the read-backs on the ends, with
the weight `e^{δ_b s}` and the value at the node as the anchor.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.endNode`: the point of the node in the
  glued domain, seen from the side of a branch.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.endAnchor`: the value of a section at
  the node.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.tendsto_neckSide_atTop`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.tendsto_neckSection_atTop`: the side
  map tends to the node point, and the read-back of a section continuous there to its anchor, as
  `s → ∞`, uniformly in `t`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.endNode_rev`: at an unsmoothed node
  that is not a break, the two sides give the same node point.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing
open scoped Matrix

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

/-! ### The node point -/

/-- **The node point of a side of a node**: the image in the glued domain `g.glueDomain hr`, under
`TrajectoryDomain.glueIncl`, of the flag point of the branch `e` in the moved domain. -/
def endNode (e : x.domain.Flag × Bool) : GluedCurve (g.glueDomain hr).data :=
  TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg (flagPoint g.deformDomain.data e)

theorem endNode_def (e : x.domain.Flag × Bool) :
    g.endNode hr e =
      TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg (flagPoint g.deformDomain.data e) :=
  (rfl)

/-- **The node point in the centred coordinate**: the node point of the side of `e` is the point
`g.sideMoebius e • 0` of the class `g.coreClass hr v` of the source `v` of `e`, the point of
centred coordinate `0`, as in `GluingParam.neckSide_eq_mk`. -/
theorem endNode_eq_mk (e : x.domain.Flag × Bool) :
    g.endNode hr e = Quotient.mk _
      (⟨g.coreClass hr ((serreGraph g.deformDomain.data).src e),
        g.sideMoebius e • ((0 : ℂ) : OnePoint ℂ)⟩ :
        Σ _ : (g.glueDomain hr).V, OnePoint ℂ) := by
  -- The flag point is the point of centred coordinate `0`, on the source of `e`.
  have h0 : flagPoint g.deformDomain.data e = ⟨(serreGraph g.deformDomain.data).src e,
      g.deformDomain.centeredMoebius e • ((0 : ℂ) : OnePoint ℂ)⟩ := by
    rw [← g.deformDomain.centeredPoint_zero e]
    exact Sigma.ext ((g.deformDomain.fst_centeredPoint e 0).trans (serreGraph_src e).symm)
      (heq_of_eq (g.deformDomain.snd_centeredPoint e 0))
  rw [endNode_def, h0, sideMoebius_def, mul_smul]
  exact g.glueIncl_eq_mk hr _ _

/-- The node point of the side of `e` is the point of the glued domain over the centred coordinate
`0` (`GluingParam.centeredIncl`). -/
theorem endNode_eq_centeredIncl (e : x.domain.Flag × Bool) :
    g.endNode hr e = g.centeredIncl hr e 0 := by
  rw [endNode_eq_mk, centeredIncl_eq_mk]

/-- **At an unsmoothed node, both sides give the node of the glued domain.** For a branch `e` over
a node that is not a break, with `g.nodeParam e.1 = 0`, the node point of the side of `e` is the
node of the glued domain that `e.1` gives (`TrajectoryDomain.glueNodeEquiv`). -/
theorem endNode_eq_nodeOfFlag {e : x.domain.Flag × Bool}
    (he : e.1 ∉ range x.domain.breakNode) (hf : g.nodeParam e.1 = 0) :
    g.endNode hr e = nodeOfFlag (g.glueDomain hr).data
      ((TrajectoryDomain.glueNodeEquiv hr g.glueBreakParam_nonneg).symm
        ⟨e.1, by rwa [g.glueParam_deformDomain_of_notMem_range he]⟩) :=
  TrajectoryDomain.glueIncl_flagPoint_of_eq_zero hr g.glueBreakParam_nonneg _ e.2

/-- **The node point does not depend on the side.** For a branch `e` over a node that is not a
break, with `g.nodeParam e.1 = 0`, the node points of the sides of `e` and of its reverse are the
same point of the glued domain: the node is counted once for its two branches. The reverse of
`e` is `(e.1, !e.2)` (`TauCeti.NodalGluing.serreGraph_rev`). -/
theorem endNode_rev {e : x.domain.Flag × Bool}
    (he : e.1 ∉ range x.domain.breakNode) (hf : g.nodeParam e.1 = 0) :
    g.endNode hr (e.1, !e.2) = g.endNode hr e := by
  rw [g.endNode_eq_nodeOfFlag hr (e := (e.1, !e.2)) he hf, g.endNode_eq_nodeOfFlag hr he hf]

/-- **The side map tends to the node point** as `s → ∞`, uniformly in `t`: along the filter
`atTop ×ˢ ⊤` on `(s, t)`, since the centred coordinate `ρ₀ e^{-s - 2π i t}` tends to `0`
(`Complex.tendsto_neckExp_atTop_prod_top`). On the end `s ≥ 0` of a node with
`g.nodeParam e.1 = 0`, the side map is the end map. No hypothesis on the node or on `ρ₀` is
needed. -/
theorem tendsto_neckSide_atTop (ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    Tendsto (fun st : ℝ × ℝ ↦ g.neckSide hr ρ₀ e st.1 st.2) (atTop ×ˢ ⊤)
      (𝓝 (g.endNode hr e)) := by
  simp_rw [neckSide_eq_mk, endNode_eq_mk]
  exact ((continuous_quotient_mk'.comp (continuous_sigmaMk.comp
    (continuous_const_smul (g.sideMoebius e)))).tendsto _).comp
    ((OnePoint.continuous_coe.tendsto _).comp (Complex.tendsto_neckExp_atTop_prod_top ρ₀))

/-! ### The anchor of a section at the node -/

variable {W : Type*} [AddCommMonoid W] [Module ℝ W]

/-- **The anchor of a section at a node**: the value of a function `ξ` on the glued domain at the
node point of the side of `e`, linear in `ξ`. -/
def endAnchor (e : x.domain.Flag × Bool) : (GluedCurve (g.glueDomain hr).data → W) →ₗ[ℝ] W :=
  LinearMap.proj (g.endNode hr e)

@[simp]
theorem endAnchor_apply (e : x.domain.Flag × Bool) (ξ : GluedCurve (g.glueDomain hr).data → W) :
    g.endAnchor hr e ξ = ξ (g.endNode hr e) :=
  (rfl)

/-- At a node that is not a break, with `g.nodeParam e.1 = 0`, the anchors of the two sides are
the same. -/
theorem endAnchor_rev {e : x.domain.Flag × Bool} (he : e.1 ∉ range x.domain.breakNode)
    (hf : g.nodeParam e.1 = 0) :
    (g.endAnchor hr (e.1, !e.2) :
      (GluedCurve (g.glueDomain hr).data → W) →ₗ[ℝ] W) = g.endAnchor hr e := by
  ext ξ
  rw [endAnchor_apply, endAnchor_apply, g.endNode_rev hr he hf]

/-- **The read-back of a section tends to its anchor**: if `ξ` is continuous at the node point,
its read-back `g.neckSection hr ρ₀ e ξ` tends to the value of `ξ` at the node as `s → ∞`,
uniformly in `t`. -/
theorem tendsto_neckSection_atTop [TopologicalSpace W] (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    {ξ : GluedCurve (g.glueDomain hr).data → W} (hξ : ContinuousAt ξ (g.endNode hr e)) :
    Tendsto (g.neckSection hr ρ₀ e ξ) (atTop ×ˢ ⊤) (𝓝 (g.endAnchor hr e ξ)) := by
  simp_rw [endAnchor_apply, funext (g.neckSection_apply hr ρ₀ e ξ)]
  exact hξ.tendsto.comp (g.tendsto_neckSide_atTop hr ρ₀ e)

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
