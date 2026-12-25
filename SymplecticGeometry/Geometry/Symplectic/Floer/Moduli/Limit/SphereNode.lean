/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.NotBubbling
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates

/-!
# The limit of a sphere component at its node toward its parent sphere

Let `x k` be Floer trajectories, `v k` a sphere component of the domain of `x k` whose parent is
the sphere component `u k`, and read both through diffeomorphisms of the Riemann sphere: `v k`
through `g k`, which takes `∞` to the point of `v k` at its node toward `u k`, and `u k` through
`g' k`. Suppose that both readings have a limit,
`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit`
`Lv` and `Lu`, that the centre of the chart at `∞` is not a bubbling point of `Lv`, and that the
points of `u k` toward `v k`, read through `g' k`, tend to a point `ζ` that is not a bubbling point
of `Lu` in a chart that holds it. Then the limit sphere of `v k` takes at `∞` the value of the limit
sphere of `u k` at `ζ`: the two limit spheres meet at the limit of the node.

These are the data that
`Floer.Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`
gives for a child `b` of a component `a`, with `ζ = ζ a b`; the case where `ζ a b` is a bubbling
point of the parent is left to a later step.

## Proof

The node is one point of the punctured domain, the point of `v k` at its flag point toward its
parent and the point of `u k` toward `v k`
(`SymplecticGeometry.Floer.TrajectoryDomain.spherePoint_flagPoint_parentDart`), so the two sphere
maps take the same value there. Along `v k`, read at `∞`, these values tend to the value of the
limit sphere of `v k` at `∞`
(`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.tendsto_sphereMap_infty`); along `u k`,
read at moving points that tend to `ζ`, they tend to the value of the limit sphere of `u k` at `ζ`
(`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_coe` and
`Floer.Trajectory.SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_invChart_symm`).
On a compact manifold with a continuous injective `e` into a normed space, the manifold is
Hausdorff, so the two limits agree.

## Main results

* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.w₀_infty_eq_of_parent_eq_some`: the
  limit sphere of a child takes at `∞` the value of the limit sphere of its parent at the limit of
  the point where it is attached, when that limit is not a bubbling point of the parent.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function OnePoint Set Topology TauCeti NodalGluing
open scoped Manifold

namespace SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {F : Type*} [NormedAddCommGroup F] {n : ℕ} {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)}

/-- **The limit sphere of a child meets that of its parent at the limit of the node.** Let `M` be
compact and `e : M → F` continuous and injective. Let `v k` and `u k` be components of the domain
of `x k` that are not cylinders, with `u k` the parent of `v k`, and `Lv`, `Lu` limits of them read
through diffeomorphisms `g k` and `g' k` of the Riemann sphere, where `g k ∞` is the point of `v k`
at its node toward `u k`. Suppose that the centre of the chart at `∞` is not a bubbling point of
`Lv`, and that the points of `u k` toward `v k`, read through `(g' k).symm`, tend to `ζ`, where
either `ζ = z` for a `z : ℂ` with `‖z‖ < 2` that is not a bubbling point of the affine chart of
`Lu`, or `ζ = invChart.symm z` for a `z : ℂ` with `‖z‖ < 2` that is not a bubbling point of the
chart at `∞` of `Lu`. Then `Lv.w₀ ∞ = Lu.w₀ ζ`. -/
theorem w₀_infty_eq_of_parent_eq_some [CompactSpace M] {δ η δ' η' : ℝ}
    {v u : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
    {g g' : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (Lv : SphereBubbleTreeLimit e δ η x v g) (Lu : SphereBubbleTreeLimit e δ' η' x u g')
    (he : Continuous e) (he_inj : Injective e)
    (hp : ∀ k, (x k).domain.parent (v k) = Option.some (u k))
    (hg : ∀ k, g k ∞ = (flagPoint (x k).domain.data ((x k).domain.parentDart (v k))).2)
    (h0 : (0 : ℝ × ℝ) ∉ Lv.atInfty.Z) {ζ : OnePoint ℂ}
    (hζ : Tendsto (fun k ↦ (g' k).symm ((x k).domain.flagPointToward (u k) (v k))) atTop (𝓝 ζ))
    (hζZ : (∃ z : ℂ, ζ = z ∧ ‖z‖ < 2 ∧ equivRealProdCLM z ∉ Lu.affine.Z) ∨
      ∃ z : ℂ, ζ = invChart.symm z ∧ ‖z‖ < 2 ∧ equivRealProdCLM z ∉ Lu.atInfty.Z) :
    Lv.w₀ ∞ = Lu.w₀ ζ := by
  have : T2Space M := .of_injective_continuous he_inj he
  have hind : IsInducing e := (he.isClosedEmbedding he_inj).isInducing
  -- Along `u k`, at the points toward `v k`, the maps tend to the limit sphere of `u k` at `ζ`.
  have hu : Tendsto (fun k ↦ (x k).sphereMap (u k).property
      (g' k ((g' k).symm ((x k).domain.flagPointToward (u k) (v k))))) atTop (𝓝 (Lu.w₀ ζ)) := by
    rcases hζZ with ⟨z, rfl, hz, hZ⟩ | ⟨z, rfl, hz, hZ⟩
    · exact Lu.tendsto_sphereMap_of_tendsto_coe hind hζ hz hZ
    · exact Lu.tendsto_sphereMap_of_tendsto_invChart_symm hind hζ hz hZ
  -- These are the values of the maps of `v k` at their node toward `u k`, read at `∞`.
  refine tendsto_nhds_unique ((Lv.tendsto_sphereMap_infty h0).congr fun k ↦ ?_) hu
  rw [PreTrajectory.sphereMap_apply, PreTrajectory.sphereMap_apply, hg,
    Diffeomorph.apply_symm_apply, (x k).domain.spherePoint_flagPoint_parentDart (hp k)]

end SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

end
