/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Parent
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine

/-!
# The limit point of the simplex of sphere components attached near one point of a cylinder

A `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit` of sphere components `v k` of
trajectories `x k` has a point `b₀` of the simplex, the limit of the points of the flow line of the
cylinder of `v k` at the coordinate `s` of the attachment point of `v k`. For a component and its
parent this point is the same, as both are attached at the same point, and so it is for a
component and each component below it in the forest of sphere components
(`SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_of_isAncestor`). This file shows
that, and that it is also the same for two components attached to the same cylinder `j k` at
points whose coordinates `s_k` and `s'_k` satisfy `s_k - τ k → s₀` and `s'_k - τ k → s₀`: every
flow line on the simplex is Lipschitz with constant `π`
(`SymplecticGeometry.Floer.SimplexFlowLine.lipschitzWith`), so the two
points of the simplex at `s_k` and `s'_k` on the flow line of `j k` are at distance at most
`π |s_k - s'_k| → 0`. The limits of the sphere components then have their spheres
pseudoholomorphic for the same almost complex structure `σ.J b₀`.

When the flow lines of the cylinders `j k` at the shifts `τ k` tend to a flow line `ℓ`, in the
sense that `(x k).flowLine (j k) (τ k) → ℓ 0`, the common point is `ℓ.curve s₀`: the point at time
`s_k` of the flow line of `j k` is the point at time `s_k - τ k` of the flow through its point at
time `τ k`, and the flow on the simplex is continuous jointly in the time and the point
(`SymplecticGeometry.Floer.SimplexFlowLine.tendsto_curve_add`). So a component attached near a
bubbling point `z` of the limit cylinder has its spheres pseudoholomorphic for the almost complex
structure `σ.J (ℓ.curve z.1)` of the limit cylinder at `z`.

## Main results

* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.b₀_eq_of_isAncestor`: a component
  and each component below it in the forest have the same limit point of the simplex.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.b₀_eq_of_attachedIndex_eq`: two
  sphere components attached to one cylinder at coordinates `s` that tend to the same point after
  the same shifts have the same limit point of the simplex.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.b₀_eq_curve_of_tendsto_sub`: that
  point is the point of the limit flow line at the limit of the shifted coordinates.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.b₀_eq_curve_of_cylinderCoord_eq`: the
  form for components attached at shifted points that tend to a point `z`, along a subsequence.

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

/-- **Components below one another in the forest have the same limit point of the simplex.** Let
`v k` and `v' k` be sphere components of `x k`, with limits `L` and `L'`, such that `v' k` lies
below `v k` in the forest of sphere components of `x k`, for every `k`. Then `L'.b₀ = L.b₀`. -/
theorem b₀_eq_of_isAncestor {δ η δ' η' : ℝ} {v v' : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
    {g g' : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (L : SphereBubbleTreeLimit e δ η x v g) (L' : SphereBubbleTreeLimit e δ' η' x v' g')
    (h : ∀ k, IsAncestor (x k).domain.parent (v k) (v' k)) :
    L'.b₀ = L.b₀ :=
  tendsto_nhds_unique L'.tendsto_curve (L.tendsto_curve.congr fun k ↦ by
    rw [(x k).domain.attachedIndex_of_isAncestor (h k),
      (x k).domain.attachmentPoint_of_isAncestor (h k)])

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
  simpa using ((x k).flowLine (j k)).lipschitzWith.dist_le_mul _ _

/-- **The limit point of the simplex of a component attached near a point of a limit cylinder.**
Let `v k` be sphere components of `x k`, with limit `L`, attached to the cylinders `i k` at points
whose coordinates `s_k` satisfy `s_k - c k → s₀`, and let the points `(x k).flowLine (i k) (c k)`
tend to the point `ℓ 0` of a flow line `ℓ`. Then `L.b₀ = ℓ.curve s₀`. -/
theorem b₀_eq_curve_of_tendsto_sub {δ η : ℝ} {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
    {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (L : SphereBubbleTreeLimit e δ η x v g) {i : ∀ k, Fin ((x k).domain.length + 1)}
    (hi : ∀ k, (x k).domain.attachedIndex (v k) = i k) {c : ℕ → ℝ} {ℓ : SimplexFlowLine n}
    (hℓ : Tendsto (fun k ↦ (x k).flowLine (i k) (c k)) atTop (𝓝 (ℓ 0))) {s₀ : ℝ}
    (hs₀ : Tendsto (fun k ↦ (cylinderCoord ((x k).domain.attachmentPoint (v k))).1 - c k)
      atTop (𝓝 s₀)) :
    L.b₀ = ℓ.curve s₀ := by
  refine tendsto_nhds_unique L.tendsto_curve
    ((SimplexFlowLine.tendsto_curve_add hℓ hs₀).congr fun k ↦ ?_)
  rw [hi, add_sub_cancel]

/-- **The limit point of the simplex of a component at a bubbling point of a limit cylinder.**
Let `a k` be sphere components of `x k` attached to the cylinders `i k` at points with the
coordinates `(c k + s, t)` for some `y k = (s, t')` with `t` the class of `t'`, where `y k → z`,
and let the points `(x k).flowLine (i k) (c k)` tend to the point `ℓ 0` of a flow line `ℓ`. Then
every limit `L` of the components `a (χ k)` along a sequence `χ k → ∞`, such as a subsequence, has
`L.b₀ = ℓ.curve z.1`: its spheres are pseudoholomorphic for the almost complex structure
`σ.J (ℓ.curve z.1)` of the limit cylinder at `z`. -/
theorem b₀_eq_curve_of_cylinderCoord_eq {δ η : ℝ} {χ : ℕ → ℕ} (hχ : Tendsto χ atTop atTop)
    {a : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
    {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (L : SphereBubbleTreeLimit e δ η (fun k ↦ x (χ k)) (fun k ↦ a (χ k)) g)
    {i : ∀ k, Fin ((x k).domain.length + 1)} (hi : ∀ k, (x k).domain.attachedIndex (a k) = i k)
    {c : ℕ → ℝ} {y : ℕ → ℝ × ℝ}
    (hy : ∀ k, cylinderCoord ((x k).domain.attachmentPoint (a k)) =
      (c k + (y k).1, ((y k).2 : AddCircle (1 : ℝ))))
    {z : ℝ × ℝ} (hyz : Tendsto y atTop (𝓝 z)) {ℓ : SimplexFlowLine n}
    (hℓ : Tendsto (fun k ↦ (x k).flowLine (i k) (c k)) atTop (𝓝 (ℓ 0))) :
    L.b₀ = ℓ.curve z.1 :=
  L.b₀_eq_curve_of_tendsto_sub (fun k ↦ hi (χ k)) (hℓ.comp hχ)
    ((TrajectoryDomain.IsAttachmentLift.tendsto_cylinderCoord_fst_sub
      (D := fun k ↦ (x k).domain) ⟨hyz, hy⟩).comp hχ)

end Trajectory.SphereBubbleTreeLimit

end SymplecticGeometry.Floer

end
