/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.MobiusBranchCoordinates
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Centered
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate

/-!
# The branch coordinates of a datum

Let `x : Floer.ThickenedTrajectory σ p q β h 𝔰 A` be a thickened trajectory and `α ∈ A` a datum.
The segment of `α`, `x.domain.segment (x.start α) (x.stop α) _`, is a tree of spheres; marked by
the marking `x.marking α`, which adds the extra marks of `α` to the two marks of the segment, it
is `Floer.ThickenedTrajectory.datumTreeCurve x α`, and `x.φ α` is an isomorphism of marked curves
from it onto the curve over `x.b α` of the chart of `α`.

This file gives Möbius coordinates at the branches of the nodes of that curve
(`CurveChart.BranchCoordinates`), as in Pardon's §C.1, which the gluing of a datum starts from:

* at a branch of the segment, take the coordinate `TreeCurve.centeredCoord` centred at its flag
  point (`z - a` at a finite flag point `a`, `1 / z` at `∞`); it depends only on the gluing data,
  so it is the coordinate that `Floer.TrajectoryDomain.glue` uses for the segment
  (`TreeCurve.centeredCoord_withMarking`);
* rescale it by `w ↦ ε w`, the same `ε = Floer.ThickenedTrajectory.branchScale x α > 0` at every
  branch, chosen so small that the discs of radius `2` are pairwise disjoint and miss the marks,
  the extra marks of `α` included
  (`TreeCurve.eventually_radiusTwoDiscs_centeredCoord_mul_dilation`);
* carry it to the curve over `x.b α` by `x.φ α`
  (`CurveChart.BranchCoordinates.ofMobiusMatrix`).

The point with coordinate `w` at a branch `e` of the curve over `x.b α` is then the image under
`x.φ α` of the point with centred coordinate `ε w` at the branch of the segment that `x.φ α`
sends to `e` (`Floer.ThickenedTrajectory.pt_branchCoord`). So a gluing parameter `τ` of the segment
at a node becomes `ε⁻² τ` in these coordinates, and a displacement `y` of a node becomes `ε⁻¹ y`.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.datumTreeCurve`: the segment of a datum, marked
  by its marking.
* `SymplecticGeometry.Floer.ThickenedTrajectory.branchScale`: the rescaling factor `ε > 0`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.branchCoord`: the branch coordinates of a datum.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.branchScale_pos`: `0 < ε`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.pt_branchCoord`: the point with coordinate `w` at
  a branch, in terms of `x.φ α` and the centred coordinate of the segment.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Filter Topology TauCeti TauCeti.NodalGluing Matrix
open OnePoint (ofHomogeneous)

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
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (α : A)

/-- **The segment of a datum, marked by its marking.** The tree of spheres of the segment of `α`,
with its marks replaced by `x.marking α`: the two marks of the segment and the extra marks of
`α`. The isomorphism `x.φ α` goes from it onto the curve over `x.b α`. -/
abbrev datumTreeCurve : StableCurve.TreeCurve (Fin 2 ⊕ Fin α.val.2.r) :=
  (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).toTreeCurve.withMarking
    (x.marking α)

/-- **The rescaling factor of the branch coordinates of a datum**: a number `ε > 0` such that the
closed discs of radius `2` in the rescaled centred coordinates
`centeredCoord e * !![ε, 0; 0, 1]` of the segment of `α` are pairwise disjoint on each component
and miss the marks of `x.marking α`. It exists by
`TreeCurve.eventually_radiusTwoDiscs_centeredCoord_mul_dilation`. -/
def branchScale : ℝ :=
  ((x.datumTreeCurve α).eventually_radiusTwoDiscs_centeredCoord_mul_dilation.and
    self_mem_nhdsWithin).exists.choose

/-- The rescaled centred coordinates of the segment of `α` by `x.branchScale α` have disjoint
discs of radius `2` free of marks. -/
theorem radiusTwoDiscs_branchScale :
    (x.datumTreeCurve α).RadiusTwoDiscs
      (fun e ↦ (x.datumTreeCurve α).centeredCoord e * !![(x.branchScale α : ℂ), 0; 0, 1])
      (x.datumTreeCurve α).specialVector :=
  ((x.datumTreeCurve α).eventually_radiusTwoDiscs_centeredCoord_mul_dilation.and
    self_mem_nhdsWithin).exists.choose_spec.1

/-- The rescaling factor of the branch coordinates of a datum is positive. -/
theorem branchScale_pos : 0 < x.branchScale α :=
  ((x.datumTreeCurve α).eventually_radiusTwoDiscs_centeredCoord_mul_dilation.and
    self_mem_nhdsWithin).exists.choose_spec.2

/-- The rescaled centred coordinate of the segment of `α` at a branch, as an invertible
matrix. -/
private def branchMatrix (e : (x.datumTreeCurve α).Flag × Bool) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero
    ((x.datumTreeCurve α).centeredCoord e * !![(x.branchScale α : ℂ), 0; 0, 1])
    ((x.datumTreeCurve α).det_centeredCoord_mul_dilation_ne_zero
      (Complex.ofReal_ne_zero.2 (x.branchScale_pos α).ne') e)

private theorem coe_branchMatrix (e : (x.datumTreeCurve α).Flag × Bool) :
    (x.branchMatrix α e : Matrix (Fin 2) (Fin 2) ℂ) =
      (x.datumTreeCurve α).centeredCoord e * !![(x.branchScale α : ℂ), 0; 0, 1] :=
  GeneralLinearGroup.val_mkOfDetNeZero _ _

private theorem ofHomogeneous_branchMatrix_mulVec (e : (x.datumTreeCurve α).Flag × Bool) :
    ofHomogeneous ((x.branchMatrix α e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![0, 1]) =
      (flagPoint (x.datumTreeCurve α).data e).2 := by
  rw [coe_branchMatrix, mul_dilation_mulVec_vecCons_one, mul_zero,
    ← StableCurve.TreeCurve.specialVector_inl,
    StableCurve.TreeCurve.ofHomogeneous_specialVector, Marking.specialPoint_inl]

private theorem radiusTwoDiscs_branchMatrix :
    (x.datumTreeCurve α).RadiusTwoDiscs
      (fun e ↦ (x.branchMatrix α e : Matrix (Fin 2) (Fin 2) ℂ))
      (x.datumTreeCurve α).specialVector := by
  simpa only [coe_branchMatrix] using x.radiusTwoDiscs_branchScale α

/-- **The branch coordinates of a datum** ([Pardon2016], §C.1): Möbius coordinates at the
branches of the nodes of the curve over `x.b α` of the chart of `α`. The coordinate at a branch
`e` is the centred coordinate `TreeCurve.centeredCoord` of the segment of `α`, at the branch that
`x.φ α` sends to `e`, rescaled by `w ↦ x.branchScale α * w` and carried to the curve over
`x.b α` by `x.φ α`. -/
def branchCoord : α.val.2.chart.BranchCoordinates (x.b α) :=
  CurveChart.BranchCoordinates.ofMobiusMatrix (x.φ α) (x.ofHomogeneous_branchMatrix_mulVec α)
    (x.radiusTwoDiscs_branchMatrix α)

/-- **The point with coordinate `w` at the image of a branch.** For a branch `e` of the segment of
`α`, the point with coordinate `w` in `x.branchCoord α` at the branch that `x.φ α` sends `e` to is
the image under `x.φ α` of the point with centred coordinate `x.branchScale α * w` at `e`. -/
theorem pt_branchCoord_branchEquiv
    (e : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).Flag × Bool) (w : ℂ) :
    (x.branchCoord α).pt ((x.φ α).toIso.branchEquiv e) w =
      x.φ α ⟨(flagPoint (x.domain.segment (x.start α) (x.stop α) _).data e).1,
        ofHomogeneous ((x.domain.segment (x.start α) (x.stop α) _).centeredCoord e *ᵥ
          ![(x.branchScale α : ℂ) * w, 1])⟩ := by
  rw [branchCoord, CurveChart.BranchCoordinates.pt_ofMobiusMatrix_branchEquiv, coe_branchMatrix,
    mul_dilation_mulVec_vecCons_one, StableCurve.TreeCurve.centeredCoord_withMarking]

/-- **The point with coordinate `w` at a branch.** The point with coordinate `w` in
`x.branchCoord α` at a branch `e` of the curve over `x.b α` is the image under `x.φ α` of the
point with centred coordinate `x.branchScale α * w` at the branch of the segment of `α` that
`x.φ α` sends to `e`. -/
theorem pt_branchCoord (e : (α.val.2.chart.fibre (x.b α)).Flag × Bool) (w : ℂ) :
    (x.branchCoord α).pt e w =
      x.φ α ⟨(flagPoint (x.domain.segment (x.start α) (x.stop α) _).data
          ((x.φ α).toIso.branchEquiv.symm e)).1,
        ofHomogeneous ((x.domain.segment (x.start α) (x.stop α) _).centeredCoord
          ((x.φ α).toIso.branchEquiv.symm e) *ᵥ ![(x.branchScale α : ℂ) * w, 1])⟩ := by
  rw [← pt_branchCoord_branchEquiv, Equiv.apply_symm_apply]

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
