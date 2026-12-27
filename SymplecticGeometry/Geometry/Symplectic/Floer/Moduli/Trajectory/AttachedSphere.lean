/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.PreTrajectory
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Sphere
import SymplecticGeometry.Topology.Connected.PathConnected

/-!
# The spheres attached to a cylinder of a pre-trajectory

The spheres of a pre-trajectory that are attached to its cylinder `i` lie in the path component
of the loop at the start of that cylinder, so the sum of their spherical classes is a torus class
of that loop, and acts on the classes of cylinders from it.

## Main results

* `SymplecticGeometry.Floer.PreTrajectory.joined_cylinderMap_loop` and
  `SymplecticGeometry.Floer.PreTrajectory.joined_sphereMap_loop`: every value of the map of the
  cylinder `i`, or of a sphere attached to it, is joined by a path to the base point of the loop at
  the puncture `i`.
* `SymplecticGeometry.Floer.PreTrajectory.coe_attachedSphereClass_mem_torusClasses`: the class of
  the spheres attached to the cylinder `i` is a torus class of the path component of the loop at
  the puncture `i`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public section

open Set Filter Topology TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint

namespace SymplecticGeometry.Floer

section PreTrajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

namespace PreTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : PreTrajectory σ γx γy β)

/-- Every value of the map of the cylinder `i` is joined by a path to the base point of the loop
at the puncture `i`, the limit of the cylinder at `s → -∞`. -/
theorem joined_cylinderMap_loop (i : Fin (x.domain.length + 1)) (p : ℝ × ℝ) :
    Joined (x.cylinderMap i p) (x.loop i.castSucc 0) := by
  -- Along the line `t = 0`, the cylinder converges to the base point of the loop.
  have h := (x.tendsto_cylinderMap_atBot i 0).comp
    (tendsto_id.prodMk tendsto_const_nhds :
      Tendsto (fun s : ℝ ↦ (s, ((0 : unitInterval) : ℝ))) atBot (atBot ×ˢ 𝓝 _))
  rw [ContinuousMap.toLoop_apply] at h
  have hj := joined_of_tendsto_atBot ((x.continuous_cylinderMap i).comp
    (continuous_id.prodMk continuous_const)) (by simpa using h) p.1
  exact ((PathConnectedSpace.joined p (p.1, 0)).map (x.continuous_cylinderMap i)).trans
    (by simpa using hj)

/-- Every value of the map of a sphere `v` is joined by a path to the base point of the loop at the
puncture `attachedIndex v`, at the start of the cylinder to which `v` is attached. -/
theorem joined_sphereMap_loop {v : x.domain.V} (hv : v ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    Joined (x.sphereMap hv z) (x.loop (x.domain.attachedIndex v).castSucc 0) := by
  rw [sphereMap_apply]
  refine ((x.domain.joined_spherePoint_cylinderPoint hv z 0).map x.continuous_u).trans ?_
  exact x.joined_cylinderMap_loop _ 0

/-- **The spheres attached to a cylinder give a torus class.** The class `attachedSphereClass i`
of the spheres attached to the cylinder `i` is a torus class of every path component `c` of loops
that contains the loop at the puncture `i`, the start of that cylinder, so it acts on the classes
of cylinders from the loops of `c`. -/
theorem coe_attachedSphereClass_mem_torusClasses (i : Fin (x.domain.length + 1))
    {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)} (hc : ZerothHomotopy.mk (x.loop i.castSucc) = c) :
    ↑(x.attachedSphereClass i) ∈ torusClasses c := by
  subst hc
  rw [attachedSphereClass_def]
  exact coe_finsum_mem_torusClasses fun v ↦ coe_finsum_mem_torusClasses fun hv ↦
    coe_finsum_sphericalClass_mem_torusClasses fun hi ↦ ⟨∞, hi ▸ x.joined_sphereMap_loop hv ∞⟩

end PreTrajectory

end PreTrajectory

end SymplecticGeometry.Floer

end
