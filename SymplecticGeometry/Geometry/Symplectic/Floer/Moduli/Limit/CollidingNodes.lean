/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates
import SymplecticGeometry.Topology.Instances.AddCircle.Lift

/-!
# Lifts of the attachment points of roots attached near one point

Let `x ν` be Floer trajectories and `v a ν`, for `a` in a type `s`, distinct sphere components of
`x ν` without parent, all attached to one cylinder `j ν`, whose attachment points, in the
coordinates of the cylinder shifted by `τ ν`, tend to one point of `ℝ × ℝ/ℤ`. To compare these
points, as in a tree of rescaled differences
(`SymplecticGeometry.Floer.exists_strictMono_bubbleLevelTree_of_tendsto`), they are lifted to
`ℝ × ℝ`. The lifts are chosen to converge, with `AddCircle.exists_coe_eq_tendsto_of_tendsto`, and
they are pairwise distinct, since distinct roots on one cylinder are attached at points with
distinct coordinates (`TrajectoryDomain.injective_of_cylinderCoord_attachmentPoint_eq`).

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_injective_tendsto_lift_of_parent_eq_none`: lifts to
  `ℝ × ℝ` of the shifted attachment points of distinct roots on one cylinder, pairwise distinct and
  convergent.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 and Appendix D.
-/

public section

open Filter Function OnePoint Topology TauCeti

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)} {s : Type}
  {v : s → ∀ k, {v // v ∉ Set.range (x k).domain.cylinders}}

namespace Trajectory

/-- **Lifts of the shifted attachment points of distinct roots.** Let `v a k`, for `a` in a type
`s`, be distinct components of `x k` without parent, all attached to the cylinder `j k`, at points
whose coordinates `(s_{a,k}, t_{a,k})` satisfy `s_{a,k} - τ k → s₀` and `t_{a,k} → t₀`, and let
`t₁ ∈ ℝ` be a lift of `t₀`. Then there are lifts `y a k ∈ ℝ × ℝ` of the shifted coordinates
`(s_{a,k} - τ k, t_{a,k})` that are pairwise distinct for every `k` and tend to `(s₀, t₁)`. -/
theorem exists_injective_tendsto_lift_of_parent_eq_none
    (hv : ∀ k, Injective (v · k)) (hroot : ∀ a k, (x k).domain.parent (v a k) = none)
    {j : ∀ k, Fin ((x k).domain.length + 1)} (hj : ∀ a k, (x k).domain.attachedIndex (v a k) = j k)
    {τ : ℕ → ℝ} {s₀ : ℝ} {t₀ : AddCircle (1 : ℝ)}
    (hs₀ : ∀ a, Tendsto (fun k ↦ (cylinderCoord ((x k).domain.attachmentPoint (v a k))).1 - τ k)
      atTop (𝓝 s₀))
    (ht₀ : ∀ a, Tendsto (fun k ↦ (cylinderCoord ((x k).domain.attachmentPoint (v a k))).2) atTop
      (𝓝 t₀))
    {t₁ : ℝ} (ht₁ : (t₁ : AddCircle (1 : ℝ)) = t₀) :
    ∃ y : s → ℕ → ℝ × ℝ,
      (∀ a k, (y a k).1 = (cylinderCoord ((x k).domain.attachmentPoint (v a k))).1 - τ k ∧
        ((y a k).2 : AddCircle (1 : ℝ)) =
          (cylinderCoord ((x k).domain.attachmentPoint (v a k))).2) ∧
      (∀ k, Injective (y · k)) ∧ ∀ a, Tendsto (y a) atTop (𝓝 (s₀, t₁)) := by
  -- Lift the coordinates `t` to `ℝ` so that the lifts converge to `t₁`.
  choose t' hcoe ht' using fun a ↦ AddCircle.exists_coe_eq_tendsto_of_tendsto (ht₁ ▸ ht₀ a)
  set y : s → ℕ → ℝ × ℝ := fun a k ↦
    ((cylinderCoord ((x k).domain.attachmentPoint (v a k))).1 - τ k, t' a k) with hy
  -- The points `y · k` are distinct, as distinct roots are attached at distinct points.
  have hinj (k : ℕ) : Injective (y · k) :=
    (x k).domain.injective_of_cylinderCoord_attachmentPoint_eq (hv k) (hroot · k) (hj · k)
      (c := τ k) fun a ↦ Prod.ext (by simp [hy]) (hcoe a k).symm
  exact ⟨y, fun a k ↦ ⟨rfl, hcoe a k⟩, hinj, fun a ↦ (hs₀ a).prodMk_nhds (ht' a)⟩

end Trajectory

end SymplecticGeometry.Floer

end
