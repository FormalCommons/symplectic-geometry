/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.MobiusBranchCoordinates
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Centered
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Domain
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Branch
public import SymplecticGeometry.Geometry.Symplectic.StableMap.BranchCoordinateTree
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.ComponentMatrix
import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Restrict
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate

/-!
# The branch coordinates and the regluing parameter of a datum

Let `x : Floer.ThickenedTrajectory σ p q β h 𝔰 A` be a thickened trajectory and `α ∈ A` a datum.
The segment of `α`, `x.domain.segment (x.start α) (x.stop α) _`, is a tree of spheres; marked by
the marking `x.marking α`, which adds the extra marks of `α` to the two marks of the segment, it
is `Floer.ThickenedTrajectory.markedSegment x α`, and `x.φ α` is an isomorphism of marked curves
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

Read through the arrow `c.fibreTreeIso (x.b α)` onto the tree of spheres of the curve over
`x.b α`, these coordinates have Möbius matrices (`CurveChart.BranchCoordinates.mobiusMatrix`).
The isomorphism `x.φ α` followed by that arrow acts on each component `v` of the segment by a
matrix `Floer.ThickenedTrajectory.fibreTreeMatrix x α v`, and at each branch `e` of `v` the Möbius
matrix at the image of `e` is a nonzero multiple of that matrix times `centeredCoord e`, rescaled
by `ε` (`Floer.ThickenedTrajectory.exists_mobiusMatrix_branchCoord_eq_smul`), since two invertible
matrices with the same Möbius transformation differ by a nonzero scalar
(`Matrix.GeneralLinearGroup.forall_smul_onePoint_eq_iff`).

A gluing parameter `g : x.GluingParam` then gives a parameter `(σ, τ, x')` of the regluing clause
of the chart of `α` in these coordinates (`Floer.ThickenedTrajectory.reglueParam`). Its `τ` is
the parameter `Floer.TrajectoryDomain.glueParam` of the gluing at the node of `x.domain` under
each node of the curve, times `ε⁻²`. Its `σ` is, at each branch, the affine coordinate
(`TreeCurve.branchAffineCoord`) of the moved flag point `TreeCurve.stratumPoint g.y (inl e')` in
the rescaled coordinate; away from the pole of that coordinate, the moved node is the point with
that coordinate (`Floer.ThickenedTrajectory.pt_branchCoord_reglueNodePos`). The motion of the
marks is carried by `x'` alone. Both are also given as functions of the break parameters, the
node parameters and the positions `y` (`Floer.ThickenedTrajectory.reglueGlue`,
`Floer.ThickenedTrajectory.reglueNodePos`). At `g = 0`, with the present auxiliary marks, the
parameter is the centre `(0, 0, x₀)` of every regluing
(`Floer.ThickenedTrajectory.reglueParam_zero`).

Along the small gluing parameters `Floer.ThickenedTrajectory.GluingParam.nearZero`, the
parameter tends to the centre: `τ` through `Floer.TrajectoryDomain.tendsto_glueParam`, and `σ`
by `TreeCurve.tendsto_branchAffineCoord_centeredCoord_stratumPoint_inl`, since the affine
coordinate is continuous at the unmoved node, which is not the pole of the centred coordinate.
As the open set of a regluing contains the centre, small gluing parameters and auxiliary marks
near the present ones give parameters of every regluing
(`Floer.ThickenedTrajectory.eventually_reglueParam_mem`).

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.branchScale`: the rescaling factor `ε > 0`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.branchCoord`: the branch coordinates of a datum.
* `SymplecticGeometry.Floer.ThickenedTrajectory.fibreTreeMatrix`: the Möbius matrices of the
  isomorphism `x.φ α` followed by `c.fibreTreeIso (x.b α)` on the components of the segment.
* `SymplecticGeometry.Floer.ThickenedTrajectory.domainBranch`: the branch of `x.domain` under a
  branch of the curve over `x.b α`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.reglueGlue`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.reglueNodePos`: the gluing parameters and the node
  positions of a datum, from plain data.
* `SymplecticGeometry.Floer.ThickenedTrajectory.reglueParam`: the regluing parameter of a gluing
  parameter.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.branchScale_pos`: `0 < ε`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.pt_branchCoord`: the point with coordinate `w` at
  a branch, in terms of `x.φ α` and the centred coordinate of the segment.
* `SymplecticGeometry.Floer.ThickenedTrajectory.exists_mobiusMatrix_branchCoord_eq_smul`: the
  Möbius matrices of `x.branchCoord α` through `c.fibreTreeIso (x.b α)` are, up to nonzero
  scalars, `x.fibreTreeMatrix α` times the rescaled centred coordinates of the segment.
* `SymplecticGeometry.Floer.ThickenedTrajectory.pt_branchCoord_reglueNodePos`: the moved node is
  the point with coordinate `σ e`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.reglueParam_zero`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.reglueParam_zero_mem`: at `g = 0` the parameter is
  the centre of every regluing.
* `SymplecticGeometry.Floer.ThickenedTrajectory.tendsto_reglueParam`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.eventually_reglueParam_mem`: for small gluing
  parameters and nearby auxiliary marks the parameter is near the centre, and lies in the open set
  of every regluing.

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

/-- A rescaling factor `ε > 0` whose rescaled centred coordinates of the segment of `α` have
disjoint discs of radius `2` free of marks. -/
private theorem exists_radiusTwoDiscs_centeredCoord_mul_dilation :
    ∃ ε : ℝ, (x.markedSegment α).RadiusTwoDiscs
      (fun e ↦ (x.markedSegment α).centeredCoord e * !![(ε : ℂ), 0; 0, 1])
      (x.markedSegment α).specialVector ∧ 0 < ε :=
  ((x.markedSegment α).eventually_radiusTwoDiscs_centeredCoord_mul_dilation.and
    self_mem_nhdsWithin).exists

/-- **The rescaling factor of the branch coordinates of a datum**: a number `ε > 0` such that the
closed discs of radius `2` in the rescaled centred coordinates
`centeredCoord e * !![ε, 0; 0, 1]` of the segment of `α` are pairwise disjoint on each component
and miss the marks of `x.marking α`. It exists by
`TreeCurve.eventually_radiusTwoDiscs_centeredCoord_mul_dilation`. -/
def branchScale : ℝ :=
  (x.exists_radiusTwoDiscs_centeredCoord_mul_dilation α).choose

/-- The rescaled centred coordinates of the segment of `α` by `x.branchScale α` have disjoint
discs of radius `2` free of marks. -/
theorem radiusTwoDiscs_branchScale :
    (x.markedSegment α).RadiusTwoDiscs
      (fun e ↦ (x.markedSegment α).centeredCoord e * !![(x.branchScale α : ℂ), 0; 0, 1])
      (x.markedSegment α).specialVector :=
  (x.exists_radiusTwoDiscs_centeredCoord_mul_dilation α).choose_spec.1

/-- The rescaling factor of the branch coordinates of a datum is positive. -/
theorem branchScale_pos : 0 < x.branchScale α :=
  (x.exists_radiusTwoDiscs_centeredCoord_mul_dilation α).choose_spec.2

/-- The square of the rescaling factor of the branch coordinates of a datum, as a complex
number, is nonzero. -/
theorem branchScale_sq_ne_zero : ((x.branchScale α : ℂ) ^ 2) ≠ 0 := by
  have := x.branchScale_pos α
  positivity

/-- The rescaled centred coordinate of the segment of `α` at a branch, as an invertible
matrix. -/
private def branchMatrix (e : (x.markedSegment α).Flag × Bool) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero
    ((x.markedSegment α).centeredCoord e * !![(x.branchScale α : ℂ), 0; 0, 1])
    ((x.markedSegment α).det_centeredCoord_mul_dilation_ne_zero
      (Complex.ofReal_ne_zero.2 (x.branchScale_pos α).ne') e)

private theorem coe_branchMatrix (e : (x.markedSegment α).Flag × Bool) :
    (x.branchMatrix α e : Matrix (Fin 2) (Fin 2) ℂ) =
      (x.markedSegment α).centeredCoord e * !![(x.branchScale α : ℂ), 0; 0, 1] :=
  GeneralLinearGroup.val_mkOfDetNeZero _ _

private theorem ofHomogeneous_branchMatrix_mulVec (e : (x.markedSegment α).Flag × Bool) :
    ofHomogeneous ((x.branchMatrix α e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![0, 1]) =
      (flagPoint (x.markedSegment α).data e).2 := by
  rw [coe_branchMatrix]
  exact (x.markedSegment α).ofHomogeneous_centeredCoord_mul_dilation_mulVec_zero_one _ e

private theorem radiusTwoDiscs_branchMatrix :
    (x.markedSegment α).RadiusTwoDiscs
      (fun e ↦ (x.branchMatrix α e : Matrix (Fin 2) (Fin 2) ℂ))
      (x.markedSegment α).specialVector := by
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

/-- **The Möbius matrices of the tree isomorphism of a datum.** The isomorphism `x.φ α` from the
segment of `α` onto the curve over `x.b α`, followed by the arrow `c.fibreTreeIso (x.b α)` onto
its tree of spheres, acts on the sphere of each component `v` of the segment by a Möbius
transformation; this is its matrix there (`TreeCurve.componentMatrix`). -/
def fibreTreeMatrix (v : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V) :
    GL (Fin 2) ℂ :=
  StableCurve.TreeCurve.componentMatrix
    ((x.φ α).trans (α.val.2.chart.fibreTreeIso (x.b α))).toIso v

theorem fibreTreeMatrix_def
    (v : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V) :
    x.fibreTreeMatrix α v = StableCurve.TreeCurve.componentMatrix
      ((x.φ α).trans (α.val.2.chart.fibreTreeIso (x.b α))).toIso v :=
  (rfl)

/-- The isomorphism `x.φ α` followed by `c.fibreTreeIso (x.b α)` carries the point `z` of the
component `v` of the segment of `α` to the point `x.fibreTreeMatrix α v • z` of the image
component. -/
theorem apply_mk_eq_fibreTreeMatrix_smul
    (v : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V) (z : OnePoint ℂ) :
    ((x.φ α).trans (α.val.2.chart.fibreTreeIso (x.b α))).toIso ⟨v, z⟩ =
      ⟨((x.φ α).trans (α.val.2.chart.fibreTreeIso (x.b α))).toIso.vertexEquiv v,
        x.fibreTreeMatrix α v • z⟩ := by
  rw [fibreTreeMatrix_def, StableCurve.TreeCurve.apply_mk_eq_componentMatrix_smul]

/-- **The Möbius matrices of the branch coordinates of a datum, through the tree isomorphism.**
At each branch `e` of the segment of `α`, the Möbius matrix of `x.branchCoord α` read through
`c.fibreTreeIso (x.b α)`, at the image of `e`, is a nonzero multiple of
`x.fibreTreeMatrix α v * (centeredCoord e * !![ε, 0; 0, 1])`, for `v` the component of `e` and
`ε = x.branchScale α`: both matrices give the same Möbius transformation
(`Matrix.GeneralLinearGroup.forall_smul_onePoint_eq_iff`). -/
theorem exists_mobiusMatrix_branchCoord_eq_smul
    (e : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).Flag × Bool) :
    ∃ k : ℂ, k ≠ 0 ∧
      ((x.branchCoord α).mobiusMatrix (α.val.2.chart.fibreTreeIso (x.b α))
        (((x.φ α).trans (α.val.2.chart.fibreTreeIso (x.b α))).toIso.branchEquiv e) :
          Matrix (Fin 2) (Fin 2) ℂ) =
        k • ((x.fibreTreeMatrix α (flagPoint
            (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).data e).1 :
            Matrix (Fin 2) (Fin 2) ℂ) *
          ((x.domain.segment (x.start α) (x.stop α) _).centeredCoord e *
            !![(x.branchScale α : ℂ), 0; 0, 1])) := by
  set φT := α.val.2.chart.fibreTreeIso (x.b α)
  have hact (w : OnePoint ℂ) :
      (x.fibreTreeMatrix α (flagPoint
          (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).data e).1 *
        x.branchMatrix α e) • w =
      (x.branchCoord α).mobiusMatrix φT (((x.φ α).trans φT).toIso.branchEquiv e) • w := by
    -- Both sides are the coordinate of `x.branchCoord α` at the image of `e`, read through `φT`.
    have h1 := (x.branchCoord α).mk_treeCoord φT ((x.φ α).toIso.branchEquiv e) w
    rw [branchCoord, CurveChart.BranchCoordinates.coord_ofMobiusMatrix] at h1
    have h3 := CurveChart.mk_mobiusCoord_branchEquiv (x.φ α) (x.branchMatrix α) e w
    have h5 := x.apply_mk_eq_fibreTreeMatrix_smul α
      (flagPoint (x.domain.segment (x.start α) (x.stop α) _).data e).1 (x.branchMatrix α e • w)
    rw [AuxiliaryIso.toIso_trans, Iso.trans_apply, AuxiliaryIso.coe_toIso] at h5
    have h4 := congrArg Sigma.snd (h1.trans ((congrArg φT.toIso h3).trans h5))
    rw [mul_smul, AuxiliaryIso.toIso_trans, Iso.branchEquiv_trans, Equiv.trans_apply,
      ← CurveChart.BranchCoordinates.treeCoord_apply, branchCoord]
    exact h4.symm
  obtain ⟨k, hk, hkeq⟩ := GeneralLinearGroup.forall_smul_onePoint_eq_iff.1 hact
  refine ⟨k, hk, ?_⟩
  rw [hkeq, Units.val_mul, coe_branchMatrix, StableCurve.TreeCurve.centeredCoord_withMarking]

/-! ### The regluing parameter of a datum -/

/-- **The branch of the domain under a branch of the curve of a datum**: the branch of
`x.domain` that the branch `e` of the curve over `x.b α` comes from, through `x.φ α` and the
inclusion of the segment of `α` into `x.domain`. -/
def domainBranch (e : (α.val.2.chart.fibre (x.b α)).Flag × Bool) :
    (serreGraph x.domain.data).E :=
  (serreGraphRestrictHom x.domain.data _).mapE ((x.φ α).toIso.branchEquiv.symm e)

theorem domainBranch_def (e : (α.val.2.chart.fibre (x.b α)).Flag × Bool) :
    x.domainBranch α e =
      (((x.φ α).toIso.branchEquiv.symm e).1.val, ((x.φ α).toIso.branchEquiv.symm e).2) :=
  serreGraphRestrictHom_mapE _ _ _

/-- For a flag `f` of the segment of `α`, the branches of the domain under the image of `f` by
`x.φ α` lie at the flag `f` of `x.domain`. -/
@[simp]
theorem fst_domainBranch_edgeEquiv
    (f : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).Flag) (b : Bool) :
    (x.domainBranch α ((x.φ α).toIso.edgeEquiv f, b)).1 = f.val := by
  rw [domainBranch_def, ← Iso.branchEquiv_symm, Iso.fst_branchEquiv, Iso.edgeEquiv_symm,
    Equiv.symm_apply_apply]

/-- **The gluing parameters of a datum, from plain data.** For break parameters `a` and node
parameters `t` of `x.domain`, the parameter at a flag `f` of the curve over `x.b α` is
`ε⁻² * TrajectoryDomain.glueParam a t f'`, for `ε = x.branchScale α` and `f'` the flag of
`x.domain` that `f` comes from (`domainBranch`): `a j ^ (2π)` if `f'` is the break `j`, and
`t f'` otherwise. -/
def reglueGlue (a : Fin x.domain.length → ℝ) (t : x.domain.Flag → ℂ)
    (f : (α.val.2.chart.fibre (x.b α)).Flag) : ℂ :=
  ((x.branchScale α : ℂ) ^ 2)⁻¹ * x.domain.glueParam a t (x.domainBranch α (f, false)).1

theorem reglueGlue_def (a : Fin x.domain.length → ℝ) (t : x.domain.Flag → ℂ)
    (f : (α.val.2.chart.fibre (x.b α)).Flag) :
    x.reglueGlue α a t f =
      ((x.branchScale α : ℂ) ^ 2)⁻¹ * x.domain.glueParam a t (x.domainBranch α (f, false)).1 :=
  (rfl)

/-- With no break glued and no node smoothed, the gluing parameters of a datum vanish. -/
@[simp]
theorem reglueGlue_zero : x.reglueGlue α 0 0 = 0 := by
  funext f
  rw [reglueGlue_def, TrajectoryDomain.glueParam_zero, Pi.zero_apply, mul_zero, Pi.zero_apply]

/-- **The node positions of a datum, from plain data.** For positions `y` of the special points of
`x.domain`, the position at a branch `e` of the curve over `x.b α` is `ε⁻¹` times the affine
coordinate (`TreeCurve.branchAffineCoord`) of the moved flag point
`TreeCurve.stratumPoint y (inl e')` in the centred coordinate at `e'`, for `ε = x.branchScale α`
and `e'` the branch of `x.domain` that `e` comes from (`domainBranch`). -/
def reglueNodePos (y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ)
    (e : (α.val.2.chart.fibre (x.b α)).Flag × Bool) : ℂ :=
  (x.branchScale α : ℂ)⁻¹ * x.domain.branchAffineCoord x.domain.centeredCoord 0
    (x.domainBranch α e)
    (OnePoint.toHomogeneous (x.domain.stratumPoint y (.inl (x.domainBranch α e))))

theorem reglueNodePos_def (y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ)
    (e : (α.val.2.chart.fibre (x.b α)).Flag × Bool) :
    x.reglueNodePos α y e = (x.branchScale α : ℂ)⁻¹ * x.domain.branchAffineCoord
      x.domain.centeredCoord 0 (x.domainBranch α e)
      (OnePoint.toHomogeneous (x.domain.stratumPoint y (.inl (x.domainBranch α e)))) :=
  (rfl)

/-- The node position at a branch is the affine coordinate of the moved flag point in the
rescaled centred coordinate there. -/
theorem reglueNodePos_eq_branchAffineCoord_mul_dilation (y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ)
    (e : (α.val.2.chart.fibre (x.b α)).Flag × Bool) :
    x.reglueNodePos α y e = x.domain.branchAffineCoord
      (fun e' ↦ x.domain.centeredCoord e' * !![(x.branchScale α : ℂ), 0; 0, 1]) 0
      (x.domainBranch α e)
      (OnePoint.toHomogeneous (x.domain.stratumPoint y (.inl (x.domainBranch α e)))) := by
  rw [StableCurve.TreeCurve.branchAffineCoord_mul_dilation, smul_zero, reglueNodePos_def]

/-- **The moved node in the branch coordinates of a datum.** Where the moved flag point
`TreeCurve.stratumPoint y (inl e')` of the branch `e'` of `x.domain` under a branch `e` is not the
pole of the centred coordinate at `e'`, the point with coordinate `x.reglueNodePos α y e` at `e`
in `x.branchCoord α` is the image under `x.φ α` of that moved flag point. -/
theorem pt_branchCoord_reglueNodePos (y : x.domain.Flag × Bool ⊕ Fin 2 → ℂ)
    (e : (α.val.2.chart.fibre (x.b α)).Flag × Bool)
    (h : x.domain.branchCoord x.domain.centeredCoord 0 (x.domainBranch α e)
      (OnePoint.toHomogeneous (x.domain.stratumPoint y (.inl (x.domainBranch α e)))) 1 ≠ 0) :
    (x.branchCoord α).pt e (x.reglueNodePos α y e) =
      x.φ α ⟨(flagPoint (x.domain.segment (x.start α) (x.stop α) _).data
          ((x.φ α).toIso.branchEquiv.symm e)).1,
        x.domain.stratumPoint y (.inl (x.domainBranch α e))⟩ := by
  have hc : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).centeredCoord
      ((x.φ α).toIso.branchEquiv.symm e) = x.domain.centeredCoord (x.domainBranch α e) :=
    congrFun (x.domain.toTreeCurve.centeredCoord_restrict
      (x.domain.isConvex_segmentSet (x.start_lt_stop α))
      ⟨_, x.domain.cylinders_castPred_mem_segmentSet (x.start_lt_stop α)⟩ _) _
  have hp := (x.domain.ofHomogeneous_eq_ofHomogeneous_mulVec_iff x.domain.centeredCoord 0
    (x.domainBranch α e) (x.domain.det_centeredCoord_ne_zero _)
    (OnePoint.toHomogeneous_ne_zero _) _).2 ⟨h, rfl⟩
  rw [OnePoint.ofHomogeneous_toHomogeneous, Pi.zero_apply, zero_add] at hp
  rw [pt_branchCoord, hc, reglueNodePos_def, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (x.branchScale_pos α).ne'), one_mul, ← hp]

/-- With no special point moved, the node positions of a datum vanish. -/
@[simp]
theorem reglueNodePos_zero : x.reglueNodePos α 0 = 0 := by
  funext e
  rw [reglueNodePos_def, StableCurve.TreeCurve.stratumPoint_zero,
    ← StableCurve.TreeCurve.specialVector_def,
    StableCurve.TreeCurve.branchAffineCoord_centeredCoord_specialVector_inl, mul_zero,
    Pi.zero_apply]

/-- **The regluing parameter of a datum** ([Pardon2016], §C.1). For a gluing parameter `g` of `x`
and positions `x'` of the auxiliary marks of the curve over `x.b α`, the parameter `(σ, τ, x')`
of the regluing clause of the chart of `α`, in the branch coordinates `x.branchCoord α`:

* `τ = reglueGlue x α g.breakParam g.nodeParam`: at each node of the segment of `α`, the break
  parameter `a ^ (2π)` at a break and the plumbing parameter `g.τ` at a bubble node, multiplied
  by `ε⁻²` for the rescaled coordinates;
* `σ = reglueNodePos x α g.y`: the position of each moved node in these coordinates. It carries
  the motion of the nodes of the segment; the motion of its marks, those of `α` included, is
  carried by `x'` alone. -/
def reglueParam (g : x.GluingParam)
    (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i) :
    CurveChart.ReglueParam α.val.2.chart (x.b α) :=
  (x.reglueNodePos α g.y, x.reglueGlue α g.breakParam g.nodeParam, x')

theorem reglueParam_def (g : x.GluingParam)
    (x' : Fin α.val.2.r → Σ i, (α.val.2.chart.fibre (x.b α)).X i) :
    x.reglueParam α g x' =
      (x.reglueNodePos α g.y, x.reglueGlue α g.breakParam g.nodeParam, x') :=
  (rfl)

/-- **The regluing parameter of the gluing parameter `0`**: with the present auxiliary marks, it
is the centre `(0, 0, x₀)` of every regluing. -/
@[simp]
theorem reglueParam_zero :
    x.reglueParam α 0 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr) =
      (0, 0, (α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr) := by
  rw [reglueParam_def, GluingParam.y_zero, GluingParam.breakParam_zero,
    GluingParam.nodeParam_zero, reglueNodePos_zero, reglueGlue_zero]

/-- The regluing parameter of the gluing parameter `0`, with the present auxiliary marks, lies in
the open set of every regluing in the branch coordinates of the datum. -/
theorem reglueParam_zero_mem (R : α.val.2.chart.Regluing (x.branchCoord α)) :
    x.reglueParam α 0 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr) ∈ R.U := by
  rw [reglueParam_zero]
  exact R.center_mem

/-- The node positions of a datum tend to `0` as the positions of the special points do. -/
theorem tendsto_reglueNodePos : Tendsto (x.reglueNodePos α) (𝓝 0) (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun e ↦ ?_
  simpa only [reglueNodePos_def, Pi.zero_apply, mul_zero] using
    (x.domain.tendsto_branchAffineCoord_centeredCoord_stratumPoint_inl
      (x.domainBranch α e)).const_mul ((x.branchScale α : ℂ)⁻¹)

/-- The gluing parameters of a datum tend to `0` as the break parameters and the node parameters
do. -/
theorem tendsto_reglueGlue :
    Tendsto (fun p : (Fin x.domain.length → ℝ) × (x.domain.Flag → ℂ) ↦ x.reglueGlue α p.1 p.2)
      (𝓝 0) (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun f ↦ ?_
  have h := (tendsto_pi_nhds.1 x.domain.tendsto_glueParam (x.domainBranch α (f, false)).1).const_mul
    ((x.branchScale α : ℂ) ^ 2)⁻¹
  simpa only [reglueGlue_def, Pi.zero_apply, mul_zero] using h

/-- **The regluing parameter of a datum tends to the centre**: along small gluing parameters `g`
(`GluingParam.nearZero`) and auxiliary marks `x'` tending to the present ones `x₀`, the regluing
parameter `x.reglueParam α g x'` tends to `(0, 0, x₀)`. -/
theorem tendsto_reglueParam :
    Tendsto (fun p ↦ x.reglueParam α p.1 p.2)
      (GluingParam.nearZero x ×ˢ 𝓝 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr))
      (𝓝 (0, 0, (α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr)) := by
  have hσ := (x.tendsto_reglueNodePos α).comp ((GluingParam.tendsto_y_nearZero x).comp
    (tendsto_fst (g := 𝓝 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr))))
  have hτ := (x.tendsto_reglueGlue α).comp
    (((GluingParam.tendsto_breakParam_nearZero x).prodMk_nhds
      (GluingParam.tendsto_nodeParam_nearZero x)).comp
      (tendsto_fst (g := 𝓝 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr))))
  simp only [reglueParam_def]
  exact hσ.prodMk_nhds (hτ.prodMk_nhds tendsto_snd)

/-- **Small gluing parameters give parameters of every regluing** ([Pardon2016], §C.1): for any
regluing `R` in the branch coordinates of the datum `α`, the regluing parameter
`x.reglueParam α g x'` lies in the open set `R.U` for all small gluing parameters `g`
(`GluingParam.nearZero`) and all auxiliary marks `x'` near the present ones. -/
theorem eventually_reglueParam_mem (R : α.val.2.chart.Regluing (x.branchCoord α)) :
    ∀ᶠ p in GluingParam.nearZero x ×ˢ
        𝓝 ((α.val.2.chart.fibre (x.b α)).marking.point ∘ Sum.inr),
      x.reglueParam α p.1 p.2 ∈ R.U :=
  x.tendsto_reglueParam α (R.U.isOpen.mem_nhds R.center_mem)

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
