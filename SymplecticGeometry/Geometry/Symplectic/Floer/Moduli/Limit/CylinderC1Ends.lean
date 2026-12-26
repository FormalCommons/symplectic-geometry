/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopC1Dist
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndConvergence
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.TrajectoryEnds

/-!
# `C¹` convergence at the ends of the cylinders of a Floer trajectory

Let `x` be a Floer trajectory over a family `σ` of Floer data on the simplex, on a closed manifold
`M` with a closed two-form `ω`, and `i` one of its cylinders, with map `u = x.cylinderMap i`. This
file shows that the loops `u (s, ·)` converge in `C¹`, in the extended charts at the points of the
limit orbit, to the loop of the orbit at the positive end of the cylinder as `s → ∞`
(`SymplecticGeometry.Floer.Trajectory.tendstoLoopC1_cylinderMap_atTop`) and to that of the orbit at
its negative end as `s → -∞`
(`SymplecticGeometry.Floer.Trajectory.tendstoLoopC1_cylinderMap_atBot`). These are the end
hypotheses `hconv₁` and `hconv₀` of the energy identity through classes of cylinders,
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_area_ofAsymptotic`
(`Limit/CylinderClassEnergy.lean`).

Near each end, `u` is a Floer half-cylinder for the data `(σ.vertexJ v, -σ.vertexH v)` of the
vertex `v` of the end (`Limit/TrajectoryEnds.lean`). Both theorems apply
`SymplecticGeometry.Floer.tendstoLoopC1_of_floer_of_tendsto_orbit_atTop` (and its counterpart at
`atBot`, `Limit/EndConvergence.lean`) to these data: the Hamiltonian of the vertex is smooth by
`SymplecticGeometry.Floer.JHSimplex.contMDiff_uncurry_vertexH`, and its structure is tamed by `ω`,
which is therefore nondegenerate (`SymplecticGeometry.Floer.JHSimplex.isNondegenerate`), and so
symplectic once it is closed.

The citation of Lecture 1 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1 (finite-energy Floer
  trajectories and their ends)
-/

public section

open Filter Function TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry.Floer

namespace Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n} {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : Trajectory σ γx γy β)

/-- **`C¹` convergence at the positive end of a cylinder of a trajectory.** On a closed manifold
with a closed two-form `ω`, the loops of the map of the cylinder `i` of a trajectory converge in
`C¹`, in the extended charts at the points of the limit, to the loop of the orbit at its positive
end, as `s → ∞`. -/
theorem tendstoLoopC1_cylinderMap_atTop [CompactSpace M] [T2Space M] [I.Boundaryless]
    (hω : ω.IsClosed) (i : Fin (x.domain.length + 1)) :
    TendstoLoopC1 I (x.cylinderMap i) (x.orbit i.succ).2.val atTop :=
  tendstoLoopC1_of_floer_of_tendsto_orbit_atTop (H := -σ.vertexH (x.orbit i.succ).1)
    ⟨hω, σ.isNondegenerate⟩
    (σ.contMDiff_uncurry_vertexH _).neg
    ((σ.periodic_vertexH _).comp Neg.neg) (σ.tames_vertexJ _) (x.contMDiff_cylinderMap i)
    (fun z ↦ x.cylinderMap_add_one i z.1 z.2)
    (x.eventually_isComplexLinearMap_perturbedMFDeriv_atTop i) (x.orbit i.succ).2
    (x.tendsto_cylinderMap_atTop_nhds i)

/-- **`C¹` convergence at the negative end of a cylinder of a trajectory.** On a closed manifold
with a closed two-form `ω`, the loops of the map of the cylinder `i` of a trajectory converge in
`C¹`, in the extended charts at the points of the limit, to the loop of the orbit at its negative
end, as `s → -∞`. -/
theorem tendstoLoopC1_cylinderMap_atBot [CompactSpace M] [T2Space M] [I.Boundaryless]
    (hω : ω.IsClosed) (i : Fin (x.domain.length + 1)) :
    TendstoLoopC1 I (x.cylinderMap i) (x.orbit i.castSucc).2.val atBot :=
  tendstoLoopC1_of_floer_of_tendsto_orbit_atBot (H := -σ.vertexH (x.orbit i.castSucc).1)
    ⟨hω, σ.isNondegenerate⟩
    (σ.contMDiff_uncurry_vertexH _).neg
    ((σ.periodic_vertexH _).comp Neg.neg) (σ.tames_vertexJ _) (x.contMDiff_cylinderMap i)
    (fun z ↦ x.cylinderMap_add_one i z.1 z.2)
    (x.eventually_isComplexLinearMap_perturbedMFDeriv_atBot i) (x.orbit i.castSucc).2
    (x.tendsto_cylinderMap_atBot_nhds i)

end Trajectory

end SymplecticGeometry.Floer

end
