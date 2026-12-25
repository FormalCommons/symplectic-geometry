/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.NotBubbling
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates
import SymplecticGeometry.Topology.Instances.AddCircle.Lift
import SymplecticGeometry.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.MeasureTheory.Measure.BubblingSet

/-!
# The value at its node of the limit of a root component

Let `x ν` be Floer trajectories and `v ν` a sphere component of `x ν` that is a root of the forest
of sphere components: its parent is the cylinder `j ν` to which it is attached, at a point with
coordinates `(s_ν, t_ν)`. Suppose that the cylinders `j ν`, shifted by `τ ν` in `s`, converge off
the integer translates of a finite set `Z` of bubbling points to a map `w : ℝ × ℝ → M`, locally
uniformly after a continuous injective map `e`, as
`Floer.JHSimplex.exists_pos_forall_tendstoLocallyUniformlyOn_comp_cylinder_subseq_off_finset`
gives, and that the shifted attachment coordinates `(s_ν - τ ν, t_ν)` tend to a point `(s₀, t₀)`
of `ℝ × AddCircle 1`, with a lift `(s₀, t₁)` to `ℝ × ℝ` off those translates. Then the values of
the components at their node toward the cylinder can only tend to `w (s₀, t₁)`; in particular,
the limit sphere of the components, read through reparametrizations that take `∞` to that node and
when `∞` does not bubble, takes at `∞` the value `w (s₀, t₁)`: the limit sphere is attached to the
limit cylinder at the limit of the attachment points.

## Main results

* `SymplecticGeometry.Floer.Trajectory.eq_of_tendsto_sphereMap_parentDart_of_parent_eq_none`: a
  limit of the values of root components at their node toward the cylinder is the value of the
  limit of the shifted cylinders at the limit of the shifted attachment coordinates.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.w₀_infty_eq_of_parent_eq_none`: the
  limit sphere of root components, when `∞` does not bubble, takes at `∞` that value.

## Proof

By `SymplecticGeometry.Floer.TrajectoryDomain.spherePoint_flagPoint_parentDart_of_parent_eq_none`,
the node of a root is the point of its cylinder at the attachment coordinates, so the values at the
node are values of the shifted cylinders at the shifted attachment coordinates. These coordinates
converge, once `t` is lifted to `ℝ` by lifts that converge to `t₁`
(`AddCircle.exists_coe_eq_tendsto_of_tendsto`); so the values converge to `w (s₀, t₁)` after `e`
by `TendstoLocallyUniformlyOn.tendsto_comp_of_mem_nhds_of_frequently_continuousOn`, and limits
are unique in `F` and `e` is injective.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public section

open Filter Function OnePoint Set Topology TauCeti NodalGluing
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {F : Type*} [NormedAddCommGroup F]
  {n : ℕ} {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)} {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}

namespace Trajectory

/-- **The value at the node of root components, from the limit of the shifted cylinders.** Let
`v ν` be sphere components of trajectories `x ν` with no parent, attached to the cylinders `j ν`
at points whose coordinates `(s_ν, t_ν)` satisfy `s_ν - τ ν → s₀` and `t_ν → t₀`. Suppose that
the shifted cylinders `(s, t) ↦ (x ν).cylinderMap (j ν) (τ ν + s, t)` converge to `w`, locally
uniformly after the continuous injective map `e`, off the translates `Z + (0, k)` of a finite set
`Z`, and that `(s₀, t₁)` is not such a translate, for a lift `t₁ ∈ ℝ` of `t₀`. If the values of
`v ν` at their node toward the cylinder tend to `q`, then `q = w (s₀, t₁)`. -/
theorem eq_of_tendsto_sphereMap_parentDart_of_parent_eq_none
    (hv : ∀ ν, (x ν).domain.parent (v ν) = none) {j : ∀ ν, Fin ((x ν).domain.length + 1)}
    (hj : ∀ ν, (x ν).domain.attachedIndex (v ν) = j ν) {τ : ℕ → ℝ} {s₀ : ℝ}
    {t₀ : AddCircle (1 : ℝ)}
    (hs : Tendsto (fun ν ↦ (cylinderCoord ((x ν).domain.attachmentPoint (v ν))).1 - τ ν) atTop
      (𝓝 s₀))
    (ht : Tendsto (fun ν ↦ (cylinderCoord ((x ν).domain.attachmentPoint (v ν))).2) atTop
      (𝓝 t₀))
    {e : M → F} (he : Continuous e) (he_inj : Injective e) {Z : Finset (ℝ × ℝ)} {w : ℝ × ℝ → M}
    (hw : TendstoLocallyUniformlyOn
      (fun ν ↦ e ∘ fun y : ℝ × ℝ ↦ (x ν).cylinderMap (j ν) (τ ν + y.1, y.2)) (e ∘ w) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    {t₁ : ℝ} (ht₁ : (t₁ : AddCircle (1 : ℝ)) = t₀) (hZ : (s₀, Int.fract t₁) ∉ Z) {q : M}
    (hq : Tendsto (fun ν ↦ (x ν).sphereMap (v ν).property
      (flagPoint (x ν).domain.data ((x ν).domain.parentDart (v ν))).2) atTop (𝓝 q)) :
    q = w (s₀, t₁) := by
  -- Lift the coordinates `t_ν` to `ℝ` so that the lifts converge to `t₁`.
  obtain ⟨t', hcoe, ht'⟩ := AddCircle.exists_coe_eq_tendsto_of_tendsto (ht₁ ▸ ht)
  -- The values at the node are those of the shifted cylinders at the shifted coordinates.
  have hval (ν : ℕ) : (x ν).sphereMap (v ν).property
      (flagPoint (x ν).domain.data ((x ν).domain.parentDart (v ν))).2 =
      (x ν).cylinderMap (j ν)
        (τ ν + ((cylinderCoord ((x ν).domain.attachmentPoint (v ν))).1 - τ ν), t' ν) := by
    rw [PreTrajectory.sphereMap_apply, add_sub_cancel, PreTrajectory.cylinderMap_apply, ← hj ν,
      (x ν).domain.spherePoint_flagPoint_parentDart_of_parent_eq_none (hv ν) (p := (_, t' ν))
        (Prod.ext rfl (hcoe ν).symm)]
  -- They converge to `w (s₀, t₁)`, as `(s₀, t₁)` is not a bubbling point.
  have hlim := hw.tendsto_comp_of_mem_nhds_of_frequently_continuousOn
    (.of_forall fun ν ↦ (he.comp ((x ν).continuous_cylinderMap _ |>.comp
      ((continuous_const.add continuous_fst).prodMk continuous_snd))).continuousOn)
    ((isOpen_setOf_fract_snd_notMem Z).mem_nhds hZ) (hs.prodMk_nhds ht')
  exact he_inj (tendsto_nhds_unique ((he.tendsto q).comp (hq.congr hval)) hlim)

/-- **The limit sphere of root components takes at `∞` the value of the limit cylinder.** Let
`L` be a limit of sphere components `v ν` with no parent, read through reparametrizations `g ν`
that take `∞` to their node toward the cylinder, and suppose that `∞` does not bubble. Let the
components be attached to the cylinders `j ν` at coordinates `(s_ν, t_ν)` with `s_ν - τ ν → s₀`
and `t_ν → t₀`, and let the shifted cylinders converge to `w` off the translates of a finite set
`Z`, locally uniformly after a continuous injective map `e`, as in
`SymplecticGeometry.Floer.Trajectory.eq_of_tendsto_sphereMap_parentDart_of_parent_eq_none`. If
`(s₀, t₁)` is not such a translate, for a lift `t₁` of `t₀`, the limit sphere takes at `∞` the
value `w (s₀, t₁)`. -/
theorem SphereBubbleTreeLimit.w₀_infty_eq_of_parent_eq_none {e : M → F} {δ η : ℝ}
    {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (L : SphereBubbleTreeLimit e δ η x v g) (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z)
    (hg : ∀ ν, g ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (v ν))).2)
    (hv : ∀ ν, (x ν).domain.parent (v ν) = none) {j : ∀ ν, Fin ((x ν).domain.length + 1)}
    (hj : ∀ ν, (x ν).domain.attachedIndex (v ν) = j ν) {τ : ℕ → ℝ} {s₀ : ℝ}
    {t₀ : AddCircle (1 : ℝ)}
    (hs : Tendsto (fun ν ↦ (cylinderCoord ((x ν).domain.attachmentPoint (v ν))).1 - τ ν) atTop
      (𝓝 s₀))
    (ht : Tendsto (fun ν ↦ (cylinderCoord ((x ν).domain.attachmentPoint (v ν))).2) atTop
      (𝓝 t₀))
    (he : Continuous e) (he_inj : Injective e) {Z : Finset (ℝ × ℝ)} {w : ℝ × ℝ → M}
    (hw : TendstoLocallyUniformlyOn
      (fun ν ↦ e ∘ fun y : ℝ × ℝ ↦ (x ν).cylinderMap (j ν) (τ ν + y.1, y.2)) (e ∘ w) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    {t₁ : ℝ} (ht₁ : (t₁ : AddCircle (1 : ℝ)) = t₀) (hZ : (s₀, Int.fract t₁) ∉ Z) :
    L.w₀ ∞ = w (s₀, t₁) :=
  eq_of_tendsto_sphereMap_parentDart_of_parent_eq_none hv hj hs ht he he_inj hw ht₁ hZ
    ((L.tendsto_sphereMap_infty hL).congr fun ν ↦ by rw [hg ν])

end Trajectory

end SymplecticGeometry.Floer

end
