/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Convex.OrderPolytope.FaceDirections
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted

/-!
# The dimension of the flow-line directions of a thickened trajectory

For a thickened trajectory `x` over `σ : JHSimplex ω n`, the space `x.flowLineDirections` of
`Sobolev/Weighted.lean` is, for each flow line `i`, the space `faceDirections (x.flowLine i 0)`
of directions of the smallest face of the order polytope that contains the starting point
(`ThickenedTrajectory.mem_flowLineDirections_iff_forall_mem_faceDirections`). This file computes
its dimension from `finrank_faceDirections`: the number of distinct values in `(0, 1)` of the
coordinates of `x.flowLine i 0`, added up over the lines.

The coordinates of `x.flowLine i 0` in `(0, 1)` number the difference of the start and end
vertices of the line (`SimplexFlowLine.card_filter_apply_mem_Ioo`), and they number `n` in all,
since the lines run in a chain from the vertex `n` to the vertex `0`
(`SimplexFlowLine.sum_card_filter_apply_mem_Ioo`). So the dimension is at most `n`
(`SimplexFlowLine.card_image_filter_apply_mem_Ioo_le`), and it is `n` exactly when no line has
two equal coordinates in `(0, 1)` (`SimplexFlowLine.card_image_filter_apply_mem_Ioo_eq_iff`). It
can be smaller: two coordinates that are equal at one time are equal along the whole
line, which then lies in a face of the simplex of smaller dimension than the difference of its
vertices (`SimplexFlowLine.card_image_filter_through_half_apply_mem_Ioo`).

## Main results

* `ThickenedTrajectory.finrank_flowLineDirections`: the dimension of `x.flowLineDirections` is
  the sum over the lines of the number of distinct values in `(0, 1)` of their starting points.
* `ThickenedTrajectory.finrank_flowLineDirections_le`: it is at most `n`.
* `ThickenedTrajectory.finrank_flowLineDirections_eq_iff`: it is `n` exactly when, on each line,
  the coordinates of the starting point in `(0, 1)` are distinct.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 (flow lines on the simplex)
-/

public section

open Finset Set TauCeti

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A)

/-- The flow-line directions are the vectors whose component on each flow line `i` lies in the
directions `faceDirections (x.flowLine i 0)` of the face of the order polytope through its
starting point. -/
theorem mem_flowLineDirections_iff_forall_mem_faceDirections
    {c : Fin (x.domain.length + 1) → Fin n → ℝ} :
    c ∈ x.flowLineDirections ↔ ∀ i, c i ∈ faceDirections (x.flowLine i 0) := by
  simp only [mem_flowLineDirections_iff, mem_faceDirections_iff]

/-- **The dimension of the flow-line directions**: the sum over the flow lines `i` of the number
of distinct values in `(0, 1)` taken by the coordinates of the starting point `x.flowLine i 0`. -/
theorem finrank_flowLineDirections :
    Module.finrank ℝ x.flowLineDirections =
      ∑ i, #(({k | x.flowLine i 0 k ∈ Ioo (0 : ℝ) 1} : Finset (Fin n)).image (x.flowLine i 0)) := by
  let f := LinearMap.piMap fun i ↦ (faceDirections (x.flowLine i 0)).subtype ∘ₗ
    (faceDirectionsEquiv ((x.flowLine i).apply_mem_Icc 0)).toLinearMap
  have hf : Function.Injective f := by
    rw [LinearMap.coe_piMap]
    exact Function.Injective.piMap fun i ↦
      Subtype.val_injective.comp (faceDirectionsEquiv _).injective
  have hrange : LinearMap.range f = x.flowLineDirections := by
    refine SetLike.coe_injective ?_
    rw [LinearMap.coe_range, LinearMap.coe_piMap, Set.range_piMap]
    ext c
    simp only [Set.mem_pi, Set.mem_univ, true_implies, SetLike.mem_coe,
      x.mem_flowLineDirections_iff_forall_mem_faceDirections, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap, Submodule.coe_subtype, Set.range_comp,
      (faceDirectionsEquiv _).surjective.range_eq, Set.image_univ, Subtype.range_coe_subtype,
      Set.mem_ofPred_eq]
  rw [← hrange, LinearMap.finrank_range_of_inj hf, Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- The coordinates of the starting points of the flow lines that lie in `(0, 1)` number `n` in
all: on each line they number the difference of its vertices, and the lines run in a chain from
the vertex `n` to the vertex `0`. -/
theorem sum_card_filter_flowLine_apply_mem_Ioo :
    ∑ i, #({k | x.flowLine i 0 k ∈ Ioo (0 : ℝ) 1} : Finset (Fin n)) = n :=
  SimplexFlowLine.sum_card_filter_apply_mem_Ioo x.flowLine x.startVertex_flowLine_zero
    x.startVertex_flowLine_succ x.endVertex_flowLine_last fun _ ↦ 0

/-- The flow-line directions of a thickened trajectory over an `n`-simplex have dimension at
most `n`. -/
theorem finrank_flowLineDirections_le : Module.finrank ℝ x.flowLineDirections ≤ n := by
  refine x.finrank_flowLineDirections.trans_le
    ((sum_le_sum fun i _ ↦ ?_).trans_eq x.sum_card_filter_flowLine_apply_mem_Ioo)
  rw [SimplexFlowLine.card_filter_apply_mem_Ioo]
  exact (x.flowLine i).card_image_filter_apply_mem_Ioo_le 0

/-- The flow-line directions of a thickened trajectory over an `n`-simplex have dimension `n`
exactly when, on each flow line, no two coordinates of the starting point in `(0, 1)` are equal,
that is, when each line lies in the open face of the simplex spanned by the vertices from its
end vertex to its start vertex. -/
theorem finrank_flowLineDirections_eq_iff :
    Module.finrank ℝ x.flowLineDirections = n ↔
      ∀ i, Set.InjOn (x.flowLine i 0) {k | x.flowLine i 0 k ∈ Ioo (0 : ℝ) 1} := by
  refine (Eq.congr_right x.sum_card_filter_flowLine_apply_mem_Ioo.symm).trans ?_
  rw [finrank_flowLineDirections]
  simp only [SimplexFlowLine.card_filter_apply_mem_Ioo]
  rw [sum_eq_sum_iff_of_le fun i _ ↦ (x.flowLine i).card_image_filter_apply_mem_Ioo_le 0]
  simp only [Finset.mem_univ, true_implies, SimplexFlowLine.card_image_filter_apply_mem_Ioo_eq_iff]

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
