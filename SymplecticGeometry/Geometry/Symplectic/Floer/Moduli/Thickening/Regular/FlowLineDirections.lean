/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Convex.OrderPolytope.FaceDirections
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
import SymplecticGeometry.Analysis.Convex.OrderPolytope.Deriv

/-!
# The directions of the starting points of the flow lines of a thickened trajectory

For a thickened Floer trajectory `x`, the starting points `x.flowLine i 0` of its flow lines lie
in the order polytope. This file defines the space of directions in which these starting points
can move while staying in the smallest face of the order polytope that contains each of them, and
shows that the starting points of the flow lines of any variation of `x` move in these directions
to first order. The weighted domain of the linearization (`Sobolev/Weighted/Realization.lean`)
constrains its flow-line component to this space, and `Gluing/Linear/FlowLine.lean` computes its
dimension.

## Main definitions

* `ThickenedTrajectory.flowLineDirections`: the product over the lines `i` of the spaces
  `faceDirections (x.flowLine i 0)`, the directions that keep the coordinates of each starting
  point equal to `0` or `1` fixed and its equal coordinates equal.

## Main results

* `ThickenedTrajectory.mem_flowLineDirections_iff`: membership in `flowLineDirections`, spelled
  out coordinate by coordinate.
* `ThickenedTrajectory.Variation.deriv_χ_zero_mem_flowLineDirections`: the velocity of the
  starting points of the flow lines of a variation lies in `flowLineDirections`, since these
  points stay in the order polytope.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open TauCeti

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
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

variable (x) in
/-- **The directions of the starting points of the flow lines**: the vectors
`c : Fin (x.domain.length + 1) → Fin n → ℝ` such that, for each flow line `i`, `c i` lies in
`faceDirections (x.flowLine i 0)`: it vanishes on every coordinate where the starting point
`x.flowLine i 0` is `0` or `1`, and takes equal values on any two coordinates where
`x.flowLine i 0` takes equal values. These are the directions of the smallest face of the order
polytope that contains `x.flowLine i 0`: a smooth curve in the order polytope through this point
keeps such coordinates equal to `0`, to `1` and to each other to first order, since their
differences have a fixed sign along it. -/
def flowLineDirections : Submodule ℝ (Fin (x.domain.length + 1) → Fin n → ℝ) :=
  Submodule.pi Set.univ fun i ↦ faceDirections (x.flowLine i 0)

theorem flowLineDirections_def :
    x.flowLineDirections = Submodule.pi Set.univ fun i ↦ faceDirections (x.flowLine i 0) :=
  (rfl)

theorem mem_flowLineDirections_iff {c : Fin (x.domain.length + 1) → Fin n → ℝ} :
    c ∈ x.flowLineDirections ↔
      ∀ i, (∀ j, x.flowLine i 0 j = 0 ∨ x.flowLine i 0 j = 1 → c i j = 0) ∧
        ∀ j k, x.flowLine i 0 j = x.flowLine i 0 k → c i j = c i k := by
  simp only [flowLineDirections_def, Submodule.mem_pi, Set.mem_univ, true_implies,
    mem_faceDirections_iff]

/-- **The flow-line directions of a variation.** For a variation `v`, the velocity
`deriv v.χ 0` of the starting points of the flow lines lies in `x.flowLineDirections`: each
`v.χ τ i` stays in the order polytope, so a coordinate equal to `0` or `1` at `τ = 0`, and the
difference of two coordinates equal at `τ = 0`, have a local extremum at `τ = 0`, where their
derivative vanishes. -/
theorem Variation.deriv_χ_zero_mem_flowLineDirections (v : x.Variation) :
    deriv v.χ 0 ∈ x.flowLineDirections := by
  have hχ := v.hasDerivAt_χ_apply 0
  have h₀ (i) : v.χ 0 i = x.flowLine i 0 := by simp
  refine x.mem_flowLineDirections_iff.2 fun i ↦ ⟨fun j hj ↦ ?_, fun j k hjk ↦ ?_⟩
  · exact (hχ i).apply_eq_zero_of_mem_orderPolytope (v.mem_orderPolytope · i) (h₀ i ▸ hj)
  rcases le_total j k with hle | hle
  · exact (hχ i).apply_eq_apply_of_mem_orderPolytope (v.mem_orderPolytope · i) hle (h₀ i ▸ hjk)
  · exact ((hχ i).apply_eq_apply_of_mem_orderPolytope (v.mem_orderPolytope · i) hle
      (h₀ i ▸ hjk.symm)).symm


end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
