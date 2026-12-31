/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.ReglueParam
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.GluedSegment
public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedCurve
import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.GluedMarking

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
`c.fibreTree (x.b α)` along `x.φ α` followed by `c.fibreTreeIso (x.b α)`, this is the hypothesis
on the gluing parameters of `StableCurve.TreeCurve.Iso.smoothing`, for the gluing parameters of
the segment multiplied by `ε⁻²`
(`Floer.ThickenedTrajectory.GluingParam.reglueGlue_comp_edgeEquiv_symm_fibreTreeIso`).

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.deformSegmentFlagEquiv`: the nodes of
  the segment of the moved domain are those of the segment of `x.domain`.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.eventually_reglueParam_mem_plumbingParameters`:
  the regluing parameter is eventually a parameter of the plumbed tree.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.glueParam_segment_deformDomain`,
  `GluingParam.reglueGlue_comp_edgeEquiv_symm_fibreTreeIso`:
  the gluing parameters of the two smoothings correspond, up to the factor `ε ^ 2`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Filter Topology TauCeti TauCeti.NodalGluing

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
      (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).Flag where
  toFun f := ⟨f.val, (g.mem_segmentSet_deformDomain_iff α).1 f.property.1,
    (g.mem_segmentSet_deformDomain_iff α).1 f.property.2⟩
  invFun f := ⟨f.val, (g.mem_segmentSet_deformDomain_iff α).2 f.property.1,
    (g.mem_segmentSet_deformDomain_iff α).2 f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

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
  have hε : (x.branchScale α : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (x.branchScale_pos α).ne')
  have hf : (x.domainBranch α
      ((x.φ α).toIso.edgeEquiv (g.deformSegmentFlagEquiv α f), false)).1 = f.val := by
    rw [domainBranch_def, ← Iso.branchEquiv_symm, Iso.fst_branchEquiv, Iso.edgeEquiv_symm,
      Equiv.symm_apply_apply, val_deformSegmentFlagEquiv]
  refine (congrFun (TrajectoryDomain.glueParam_segment (D := g.deformDomain)
    (g.deformStart_lt_deformStop α) g.glueBreakParam g.nodeParam) f).trans
    ((congrFun (g.glueParam_deformDomain g.nodeParam) f.val).trans ?_)
  simp only [reglueParam_def, reglueGlue_def, hf]
  rw [← mul_assoc, mul_inv_cancel₀ hε, one_mul]

/-- **The gluing parameters of the plumbed tree along the segment** ([Pardon2016], §C.1). Carry
the nodes of the segment of the moved domain `g.deformDomain` between `g.deformStart α` and
`g.deformStop α` to the tree `c.fibreTree (x.b α)` of the curve over `x.b α` by
`deformSegmentFlagEquiv`, `x.φ α` and `c.fibreTreeIso (x.b α)`. The gluing parameters
`p.2.1 ∘ (c.fibreTreeIso (x.b α)).toIso.edgeEquiv.symm` of the plumbed tree of the regluing
parameter `p = x.reglueParam α g x'` at the image of a node `f` are those of the segment at `f`
multiplied by `ε⁻²`, for `ε = x.branchScale α`: the hypothesis on the gluing parameters of
`StableCurve.TreeCurve.Iso.smoothing` for the segment with its gluing parameters multiplied by
`ε⁻²`. -/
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
  rw [Pi.smul_apply, g.glueParam_segment_deformDomain α x', smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (x.branchScale_pos α).ne')),
    one_mul, Function.comp_apply, Equiv.trans_apply, AuxiliaryIso.toIso_trans,
    Iso.edgeEquiv_trans, Equiv.trans_apply, Equiv.symm_apply_apply]

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
