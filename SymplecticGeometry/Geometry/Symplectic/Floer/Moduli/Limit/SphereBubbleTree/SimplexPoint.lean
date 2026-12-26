/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine

/-!
# The limit point of the simplex of sphere components attached near one point of a cylinder

A `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit` of sphere components `v k` of
trajectories `x k` has a point `b₀` of the simplex, the limit of the points of the flow line of the
cylinder of `v k` at the coordinate `s` of the attachment point of `v k`. For a component and its
parent this point is the same, as both are attached at the same point. This file shows that it is
also the same for two components attached to the same cylinder `j k` at points whose coordinates
`s_k` and `s'_k` satisfy `s_k - τ k → s₀` and `s'_k - τ k → s₀`: every flow line on the simplex is
Lipschitz with constant `π` (`SymplecticGeometry.Floer.SimplexFlowLine.lipschitzWith`), so the two
points of the simplex at `s_k` and `s'_k` on the flow line of `j k` are at distance at most
`π |s_k - s'_k| → 0`. The limits of the sphere components then have their spheres
pseudoholomorphic for the same almost complex structure `σ.J b₀`.

## Main results

* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.b₀_eq_of_attachedIndex_eq`: two
  sphere components attached to one cylinder at coordinates `s` that tend to the same point after
  the same shifts have the same limit point of the simplex.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Filter Function OnePoint Set Topology TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)}

namespace Trajectory.SphereBubbleTreeLimit

/-- **Components attached near one point of one cylinder have the same limit point of the
simplex.** Let `v k` and `v' k` be sphere components of `x k`, with limits `L` and `L'`, both
attached to the cylinder `j k`, at points whose coordinates `s_k` and `s'_k` satisfy
`s_k - τ k → s₀` and `s'_k - τ k → s₀`. Then `L.b₀ = L'.b₀`. -/
theorem b₀_eq_of_attachedIndex_eq {δ η δ' η' : ℝ}
    {v v' : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
    {g g' : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (L : SphereBubbleTreeLimit e δ η x v g) (L' : SphereBubbleTreeLimit e δ' η' x v' g')
    {j : ∀ k, Fin ((x k).domain.length + 1)} (hj : ∀ k, (x k).domain.attachedIndex (v k) = j k)
    (hj' : ∀ k, (x k).domain.attachedIndex (v' k) = j k) {τ : ℕ → ℝ} {s₀ : ℝ}
    (hs₀ : Tendsto (fun k ↦ (cylinderCoord ((x k).domain.attachmentPoint (v k))).1 - τ k)
      atTop (𝓝 s₀))
    (hs₀' : Tendsto (fun k ↦ (cylinderCoord ((x k).domain.attachmentPoint (v' k))).1 - τ k)
      atTop (𝓝 s₀)) :
    L.b₀ = L'.b₀ := by
  refine tendsto_nhds_unique (L.tendsto_curve.congr_dist ?_) L'.tendsto_curve
  -- The two coordinates `s` differ by a sequence that tends to `0`.
  have hd : Tendsto (fun k ↦ dist (cylinderCoord ((x k).domain.attachmentPoint (v k))).1
      (cylinderCoord ((x k).domain.attachmentPoint (v' k))).1) atTop (𝓝 0) := by
    simpa [Real.dist_eq] using (hs₀.sub hs₀').abs
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) (by simpa using hd.const_mul Real.pi)
  rw [hj, hj', Subtype.dist_eq, SimplexFlowLine.coe_curve_apply,
    SimplexFlowLine.coe_curve_apply]
  simpa [Real.coe_toNNReal _ Real.pi_pos.le] using
    ((x k).flowLine (j k)).lipschitzWith.dist_le_mul _ _

end Trajectory.SphereBubbleTreeLimit

end SymplecticGeometry.Floer

end
