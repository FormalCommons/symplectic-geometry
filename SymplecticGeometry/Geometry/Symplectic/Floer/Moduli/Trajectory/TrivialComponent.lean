/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.PreTrajectory
import SymplecticGeometry.Dynamics.Flow.Translation
import TauCeti.Algebra.Order.Floor.Ring

/-!
# Trivial components of a pre-trajectory

A component of the domain of a pre-trajectory `SymplecticGeometry.Floer.PreTrajectory σ γx γy β` is
trivial when its data do not move: a sphere on which the map `u` is constant, or a cylinder whose
flow line is constant and whose map does not depend on `s`. The condition uses neither the Floer
equation nor the pseudoholomorphy of the spheres, so it serves Floer trajectories
(`SymplecticGeometry.Floer.Trajectory`) and thickened trajectories alike.

## Main definitions

* `SymplecticGeometry.Floer.PreTrajectory.IsTrivialComponent`: the trivial components of the
  domain of a pre-trajectory.

## Main results

* `SymplecticGeometry.Floer.PreTrajectory.isTrivialComponent_cylinders_iff` and
  `SymplecticGeometry.Floer.PreTrajectory.isTrivialComponent_iff_of_notMem_range`: the condition
  on a cylinder and on a sphere.
* `SymplecticGeometry.Floer.PreTrajectory.isTrivialComponent_cylinders_of_cylinderMap_add`: a
  cylinder whose map and flow line are preserved by a nonzero translation in `s` is trivial; on a
  trivial cylinder `w` is invariant under every such translation
  (`SymplecticGeometry.Floer.PreTrajectory.IsTrivialComponent.map_cylinderPoint_add`).
* `SymplecticGeometry.Floer.PreTrajectory.isTrivialComponent_of_injOn`: a component on which `w`
  takes values in a set where the coordinate `t` of the circle is injective is trivial.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public section

open Set TauCeti

namespace SymplecticGeometry.Floer

namespace PreTrajectory

open Filter
open scoped Manifold Topology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n} {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : PreTrajectory σ γx γy β)

/-- **A trivial component** of the domain of a pre-trajectory: a component `v` on which its data
do not move. On a cylinder `v = x.domain.cylinders i`, the flow line `ℓ i` is
constant and the map of the cylinder takes the same value at `(s, t)` and `(s', t)`
(`isTrivialComponent_cylinders_iff`); on a component that is not a cylinder, the map `u` is
constant (`isTrivialComponent_iff_of_notMem_range`). -/
def IsTrivialComponent (v : x.domain.V) : Prop :=
  (∀ i, x.domain.cylinders i = v → (∀ s s', x.flowLine i s = x.flowLine i s') ∧
    ∀ s s' t, x.cylinderMap i (s, t) = x.cylinderMap i (s', t)) ∧
  ∀ hv : v ∉ range x.domain.cylinders, ∀ z z', x.sphereMap hv z = x.sphereMap hv z'

theorem isTrivialComponent_def (v : x.domain.V) : x.IsTrivialComponent v ↔
    (∀ i, x.domain.cylinders i = v → (∀ s s', x.flowLine i s = x.flowLine i s') ∧
      ∀ s s' t, x.cylinderMap i (s, t) = x.cylinderMap i (s', t)) ∧
    ∀ hv : v ∉ range x.domain.cylinders, ∀ z z', x.sphereMap hv z = x.sphereMap hv z' :=
  .rfl

/-- **A trivial cylinder**: the cylinder `i` is trivial exactly when its flow line is constant and
its map is invariant under every change of `s` with `t` fixed. -/
theorem isTrivialComponent_cylinders_iff (i : Fin (x.domain.length + 1)) :
    x.IsTrivialComponent (x.domain.cylinders i) ↔
      (∀ s s', x.flowLine i s = x.flowLine i s') ∧
        ∀ s s' t, x.cylinderMap i (s, t) = x.cylinderMap i (s', t) := by
  rw [isTrivialComponent_def]
  refine ⟨fun h ↦ h.1 i rfl, fun h ↦ ⟨fun j hj ↦ ?_, fun hv ↦ (hv (mem_range_self i)).elim⟩⟩
  rwa [x.domain.cylinders_injective hj]

/-- **A trivial sphere**: a component that is not a cylinder is trivial exactly when the map `u` is
constant on it. -/
theorem isTrivialComponent_iff_of_notMem_range {v : x.domain.V}
    (hv : v ∉ range x.domain.cylinders) :
    x.IsTrivialComponent v ↔ ∀ z z', x.sphereMap hv z = x.sphereMap hv z' := by
  rw [isTrivialComponent_def]
  exact ⟨fun h ↦ h.2 hv, fun h ↦ ⟨fun i hi ↦ (hv ⟨i, hi⟩).elim, fun _ ↦ h⟩⟩

/-- **A component on which `t` determines `w` is trivial.** If `w` sends every punctured point of
the component `v` into a set `K` on which the coordinate `t` of the circle is injective, then `v`
is trivial: on a sphere `t` is constant, and on a cylinder `t` is the coordinate `t`, so `w` does
not depend on `s`. -/
theorem isTrivialComponent_of_injOn {v : x.domain.V}
    {K : Set (M × AddCircle (1 : ℝ) × orderPolytope (Fin n))}
    (hK : K.InjOn fun a ↦ a.2.1)
    (hv : ∀ y : x.domain.punctured,
      (∃ ζ, (y : NodalGluing.GluedCurve x.domain.data) = Quotient.mk _ ⟨v, ζ⟩) → x.map y ∈ K) :
    x.IsTrivialComponent v := by
  by_cases hcyl : v ∈ range x.domain.cylinders
  · obtain ⟨i, rfl⟩ := hcyl
    have hc (s s' t : ℝ) : x.map (x.domain.cylinderPoint i (s, t)) =
        x.map (x.domain.cylinderPoint i (s', t)) :=
      hK (hv _ ⟨_, TrajectoryDomain.coe_cylinderPoint _ i _⟩)
        (hv _ ⟨_, TrajectoryDomain.coe_cylinderPoint _ i _⟩)
        (by rw [PreTrajectory.map_cylinderPoint, PreTrajectory.map_cylinderPoint])
    rw [isTrivialComponent_cylinders_iff]
    refine ⟨fun s s' ↦ ?_, fun s s' t ↦ ?_⟩
    · simpa only [PreTrajectory.map_cylinderPoint, SimplexFlowLine.coe_curve_apply] using
        congrArg (fun y ↦ ((y.2.2 : orderPolytope (Fin n)) : Fin n → ℝ)) (hc s s' 0)
    · simpa only [PreTrajectory.map_cylinderPoint, PreTrajectory.cylinderMap_apply] using
        congrArg Prod.fst (hc s s' t)
  · rw [isTrivialComponent_iff_of_notMem_range _ hcyl]
    intro z z'
    simpa only [PreTrajectory.sphereMap_apply, PreTrajectory.fst_map] using congrArg Prod.fst
      (hK (hv _ ⟨z, TrajectoryDomain.coe_spherePoint _ hcyl z⟩)
        (hv _ ⟨z', TrajectoryDomain.coe_spherePoint _ hcyl z'⟩)
        (by rw [PreTrajectory.map_spherePoint, PreTrajectory.map_spherePoint]))

variable {x} in
/-- **On a trivial cylinder, `w` is invariant under the translations in `s`**: if the cylinder
`i` is trivial, the map `w` takes the same value at the points with coordinates `(s + c, t)` and
`(s, t)` of that cylinder, for every `c`. -/
theorem IsTrivialComponent.map_cylinderPoint_add {i : Fin (x.domain.length + 1)}
    (h : x.IsTrivialComponent (x.domain.cylinders i)) (c s t : ℝ) :
    x.map (x.domain.cylinderPoint i (s + c, t)) = x.map (x.domain.cylinderPoint i (s, t)) := by
  obtain ⟨hℓ, hu⟩ := (x.isTrivialComponent_cylinders_iff i).1 h
  simp only [PreTrajectory.map_cylinderPoint, ← PreTrajectory.cylinderMap_apply, hu (s + c) s t,
    Prod.mk.injEq, true_and]
  exact Subtype.ext (by rw [SimplexFlowLine.coe_curve_apply, SimplexFlowLine.coe_curve_apply, hℓ])

/-- **The cylinder lemma.** If a translation by `c ≠ 0` in `s` preserves the map of the cylinder
`i` and its flow line, then the cylinder is trivial. A function of `s` with a nonzero period that
converges as `s → ±∞` is constant, and a flow line fixed by a nonzero translation is constant
(`SimplexFlowLine.vadd_left_injective`). -/
theorem isTrivialComponent_cylinders_of_cylinderMap_add {i : Fin (x.domain.length + 1)} {c : ℝ}
    (hc : c ≠ 0) (hu : ∀ s t, x.cylinderMap i (s + c, t) = x.cylinderMap i (s, t))
    (hℓ : c +ᵥ x.flowLine i = x.flowLine i) : x.IsTrivialComponent (x.domain.cylinders i) := by
  rw [isTrivialComponent_cylinders_iff]
  refine ⟨fun s s' ↦ ?_, fun s s' t ↦ ?_⟩
  · -- A flow line that is not constant has no nonzero period.
    have hconst : (x.flowLine i).startVertex = (x.flowLine i).endVertex := by
      by_contra hne
      exact hc (SimplexFlowLine.vadd_left_injective hne (hℓ.trans (zero_vadd ℝ _).symm))
    have := (x.flowLine i).startVertex_eq_endVertex_iff_forall_apply_eq.1 hconst
    rw [this s, this s']
  · -- `M` is `T1` as a charted space over a Hausdorff model.
    have := I.t1Space M
    -- Reduce `t` to `Int.fract t ∈ [0, 1]`, where the limits at the ends are given.
    have hfract (s : ℝ) := (Function.Periodic.apply_fract
      (f := fun t ↦ x.cylinderMap i (s, t)) (x.cylinderMap_add_one i s) t).symm
    rw [hfract s, hfract s']
    set t₀ : unitInterval := ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    -- The map at height `t₀` has the period `c` and converges at both ends.
    have hper : Function.Periodic (fun s ↦ x.cylinderMap i (s, t₀)) c := (hu · t₀)
    have hlim {l : Filter ℝ} {y : M} (h : Tendsto (x.cylinderMap i) (l ×ˢ 𝓝 (t₀ : ℝ)) (𝓝 y)) :
        Tendsto (fun s ↦ x.cylinderMap i (s, t₀)) l (𝓝 y) :=
      h.comp (tendsto_id.prodMk tendsto_const_nhds)
    rcases hc.lt_or_gt with hc | hc
    · rw [hper.eq_of_tendsto_atBot_of_neg hc (hlim (x.tendsto_cylinderMap_atBot i t₀)) s,
        hper.eq_of_tendsto_atBot_of_neg hc (hlim (x.tendsto_cylinderMap_atBot i t₀)) s']
    · rw [hper.eq_of_tendsto_atTop_of_pos hc (hlim (x.tendsto_cylinderMap_atTop i t₀)) s,
        hper.eq_of_tendsto_atTop_of_pos hc (hlim (x.tendsto_cylinderMap_atTop i t₀)) s']

end PreTrajectory

end SymplecticGeometry.Floer

end
