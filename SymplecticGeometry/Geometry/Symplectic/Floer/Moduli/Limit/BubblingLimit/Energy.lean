/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Energy

/-!
# The energy of the trajectory of a bubbling limit

The data `L` of a bubbling limit of type `(σ, γx, γy, β)` assemble into a Floer trajectory
`SymplecticGeometry.Floer.BubblingLimit.toTrajectory`. This file computes its energy
`SymplecticGeometry.Floer.Trajectory.energy` from the data of `L` alone: it is the sum, over the
levels `i : Fin (k + 1)` of the chain, of the integral over `ℝ × [0, 1]` of the Floer energy
density of the map of the level along its flow line, and, over the trees and their levels, of
Tau Ceti's energy `TauCeti.SmoothTwoForm.energy` of the sphere of the level, for the almost
complex structure of `σ` at the point of the flow line of the cylinder to which the tree is
attached.

The cylinders of the domain are the levels up to `Fin.cast` along
`SymplecticGeometry.Floer.BubblingLimit.length_domain`, and the components that are not
cylinders are the levels of the trees, through
`SymplecticGeometry.Floer.BubblingLimit.componentEquiv`;
the sum over the latter is reindexed as in
`SymplecticGeometry.Floer.BubblingLimit.finsum_sphericalClass_map_spherePoint`.

## Main results

* `SymplecticGeometry.Floer.BubblingLimit.cylinderEnergy_toTrajectory`: the energy of the
  cylinder `i` of the trajectory is that of the level `Fin.cast _ i`.
* `SymplecticGeometry.Floer.BubblingLimit.sphereEnergy_toTrajectory`: the energy of the
  component of a level of a tree is the energy of its sphere.
* `SymplecticGeometry.Floer.BubblingLimit.energy_toTrajectory`: the energy of the trajectory of
  a bubbling limit through the levels of its chain and the spheres of its trees.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 5.3, for bubble trees, and Lemma 2.2.1, for the energy of a pseudoholomorphic sphere.
-/

public noncomputable section

open Set TauCeti
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer

namespace BubblingLimit

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (L : BubblingLimit σ γx γy β)

/-- **The energy of a cylinder of the trajectory of a bubbling limit** is that of the level
`Fin.cast _ i`: the integral over `ℝ × [0, 1]` of the Floer energy density of the map of the
level along its flow line. -/
theorem cylinderEnergy_toTrajectory (i : Fin (L.toTrajectory.domain.length + 1)) :
    L.toTrajectory.cylinderEnergy i =
      ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian (L.flowLine (Fin.cast (by simp) i)))
        (L.cylinderMap (Fin.cast (by simp) i)) z :=
  (Trajectory.cylinderEnergy_def _ i).trans <|
    congrArg₂ (fun ℓ u ↦ ∫ z in univ ×ˢ Icc (0 : ℝ) 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) u z)
      (L.flowLine_toPreTrajectory i) (L.cylinderMap_toPreTrajectory i)

/-- **The energy of a sphere of the trajectory of a bubbling limit**: on the component of the
level `a` of the tree at `x = ⟨i, (s, t)⟩`, it is Tau Ceti's energy of the sphere `L.sphere x a`,
for the almost complex structure `J_{ℓ i s}` of `σ` and the complex structure and orientation of
the Riemann sphere. -/
theorem sphereEnergy_toTrajectory (x : (i : Fin (L.k + 1)) × L.Z i) (a : (L.tree x).ι) :
    L.toTrajectory.sphereEnergy (L.componentEquiv_inr_notMem_range_cylinders x a) =
      ω.energy (σ.J ((L.flowLine x.1).curve x.2.val.1))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (L.sphere x a) := by
  have h : (L.toPreTrajectory.flowLine
      (L.toPreTrajectory.domain.attachedIndex (L.componentEquiv (.inr ⟨x, a⟩)))).curve
        (OnePoint.cylinderCoord (L.domain.attachmentPoint (L.componentEquiv (.inr ⟨x, a⟩)))).1 =
      (L.flowLine x.1).curve x.2.val.1 := by
    dsimp only [toPreTrajectory]
    simp_rw [TrajectoryDomain.attachedIndex_chainAttachTreesEquiv_inr, Fin.cast_cast,
      Fin.cast_eq_self, cylinderCoord_attachmentPoint_componentEquiv_inr]
  exact (Trajectory.sphereEnergy_def _ _).trans <|
    congrArg₂ (fun J (u : OnePoint ℂ → M) ↦ ω.energy (σ.J J)
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) u)
      h (L.coe_sphereMap_toPreTrajectory x a)

/-- **The energy of the trajectory of a bubbling limit** through the data of the limit: the sum,
over the levels `i` of the chain, of the integral over `ℝ × [0, 1]` of the Floer energy density
of the map of the level along its flow line, and, over the trees `x = ⟨i, (s, t)⟩` and their
levels `a`, of Tau Ceti's energy of the sphere `L.sphere x a` for the almost complex structure
`J_{ℓ i s}` of `σ` and the complex structure and orientation of the Riemann sphere. -/
theorem energy_toTrajectory :
    L.toTrajectory.energy =
      (∑ i, ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (L.flowLine i)) (L.cylinderMap i) z) +
        ∑ x, ∑ a, ω.energy (σ.J ((L.flowLine x.1).curve x.2.val.1))
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
            (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (L.sphere x a) := by
  classical
  rw [Trajectory.energy_def]
  congr 1
  · simp_rw [cylinderEnergy_toTrajectory]
    exact Fin.sum_congr' (fun i ↦ ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity
      (fun _ _ ↦ 0) (σ.flowLineHamiltonian (L.flowLine i)) (L.cylinderMap i) z) _
  · simp only [finsum_eq_sum_of_fintype, finsum_eq_dif]
    refine (L.componentEquiv.sum_comp _).symm.trans ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sigma,
      Finset.sum_eq_zero fun i _ ↦
        dite_eq_right (not_not.2 (L.componentEquiv_inl_mem_range_cylinders i)), zero_add]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    exact (dite_eq_left (L.componentEquiv_inr_notMem_range_cylinders x a)).trans
      (L.sphereEnergy_toTrajectory x a)

end BubblingLimit

end SymplecticGeometry.Floer

end
