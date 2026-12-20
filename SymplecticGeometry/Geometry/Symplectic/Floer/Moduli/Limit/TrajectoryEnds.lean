/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import TauCeti.Topology.Homotopy.CylinderLoops
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Topology.Homotopy.CylinderLoopHomotopy
import SymplecticGeometry.Topology.Algebra.Periodic

/-!
# The ends of the cylinders of a Floer trajectory

Let `x` be a Floer trajectory over a family `σ` of Floer data on the simplex, and `i` one of its
cylinders, with map `u = x.cylinderMap i` and flow line `ℓ = x.flowLine i`. Write `v₊` for the
vertex of the orbit at the positive end of the cylinder, `(x.orbit i.succ).1`, and `v₋` for that at
its negative end, `(x.orbit i.castSucc).1`; these are the end and start vertices of `ℓ`. Near
`s = ∞` (resp. `s = -∞`) the map `u` is a Floer half-cylinder for the data
`(σ.vertexJ v, -σ.vertexH v)` of the vertex `v = v₊` (resp. `v₋`), in the form that the end
theorems of `Limit/` take as hypotheses, such as
`SymplecticGeometry.Floer.integrableOn_floerEnergyDensity_Ici_prod_Icc`:

* the data: the Hamiltonian along `ℓ` is eventually `-σ.vertexH v` and the almost complex
  structure along `ℓ` is eventually `σ.vertexJ v`
  (`SymplecticGeometry.Floer.Trajectory.eventually_flowLineHamiltonian_eq_atTop`,
  `SymplecticGeometry.Floer.Trajectory.eventually_J_curve_eq_atTop`);
* Floer's equation for the data of the vertex, as complex linearity of the perturbed derivative
  (`SymplecticGeometry.Floer.Trajectory.eventually_isComplexLinearMap_perturbedMFDeriv_atTop`),
  and the equality of the Floer energy densities for the data along `ℓ` and for those of the
  vertex (`SymplecticGeometry.Floer.Trajectory.eventually_floerEnergyDensity_eq_atTop`);
* the limits: `u (s, t')` tends to the orbit of the vertex at `t` as `s → ∞` and `t' → t`, for
  every real `t` (`SymplecticGeometry.Floer.Trajectory.tendsto_cylinderMap_atTop_nhds`), and the
  loops of `u` tend to the loop of that orbit in `C(I, M)`
  (`SymplecticGeometry.Floer.Trajectory.tendsto_cylinderLoops_atTop`).

Each statement has a version at `-∞`, named with `atBot` in place of `atTop`. The statements are
made at the vertex `(x.orbit _).1` rather than at the start or end vertex of `ℓ`, so that the orbit
`(x.orbit _).2.1` is an orbit of the field of `-σ.vertexH v` with no cast.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry.Floer

namespace Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} (x : Trajectory σ p q)

/-! ### The data at the ends -/

/-- Near `s = ∞`, the Hamiltonian along the flow line of the cylinder `i` is minus the Hamiltonian
of the vertex of the orbit at its positive end. -/
theorem eventually_flowLineHamiltonian_eq_atTop (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atTop, ∀ t, σ.flowLineHamiltonian (x.flowLine i) (s, t) =
      -σ.vertexH (x.orbit i.succ).1 t := by
  rw [x.fst_orbit_succ]
  exact σ.eventually_flowLineHamiltonian_eq_atTop _

/-- Near `s = -∞`, the Hamiltonian along the flow line of the cylinder `i` is minus the
Hamiltonian of the vertex of the orbit at its negative end. -/
theorem eventually_flowLineHamiltonian_eq_atBot (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atBot, ∀ t, σ.flowLineHamiltonian (x.flowLine i) (s, t) =
      -σ.vertexH (x.orbit i.castSucc).1 t := by
  rw [x.fst_orbit_castSucc]
  exact σ.eventually_flowLineHamiltonian_eq_atBot _

/-- Near `s = ∞`, the almost complex structure along the flow line of the cylinder `i` is that of
the vertex of the orbit at its positive end. -/
theorem eventually_J_curve_eq_atTop (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atTop, σ.J ((x.flowLine i).curve s) = σ.vertexJ (x.orbit i.succ).1 := by
  rw [x.fst_orbit_succ, JHSimplex.vertexJ_def]
  exact (x.flowLine i).tendsto_curve_atTop.eventually (σ.eventually_J_eq _)

/-- Near `s = -∞`, the almost complex structure along the flow line of the cylinder `i` is that of
the vertex of the orbit at its negative end. -/
theorem eventually_J_curve_eq_atBot (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atBot, σ.J ((x.flowLine i).curve s) = σ.vertexJ (x.orbit i.castSucc).1 := by
  rw [x.fst_orbit_castSucc, JHSimplex.vertexJ_def]
  exact (x.flowLine i).tendsto_curve_atBot.eventually (σ.eventually_J_eq _)

/-! ### Floer's equation at the ends -/

/-- At a point `(s, t)` where the structure along the flow line of the cylinder `i` is that of a
vertex `v` and the Hamiltonian along it is `-σ.vertexH v`, the map of the cylinder solves Floer's
equation for the data `(σ.vertexJ v, -σ.vertexH v)` of the vertex, written as complex linearity of
its perturbed derivative. -/
theorem isComplexLinearMap_perturbedMFDeriv_of_eq (i : Fin (x.domain.length + 1))
    {v : Fin (n + 1)} {s t : ℝ} (hJ : σ.J ((x.flowLine i).curve s) = σ.vertexJ v)
    (hH : σ.flowLineHamiltonian (x.flowLine i) (s, t) = -σ.vertexH v t) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((σ.vertexJ v).almostComplexStructureAt (x.cylinderMap i (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ (-σ.vertexH v) w.2) (x.cylinderMap i)
        (s, t)).toLinearMap := by
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (x.cylinderMap i) (s, t) :=
    ((x.contMDiff_cylinderMap i).mdifferentiable (by simp)).mdifferentiableAt
  have h := (ω.floerOperator_toEndomorphism_eq_zero_iff (fun w ↦ σ.J ((x.flowLine i).curve w.1))
    _ _ hu).1 (x.floerOperator_cylinderMap i (s, t))
  rwa [hJ, ω.perturbedMFDeriv_congr_perturbation (Ks' := fun _ _ ↦ 0)
    (Kt' := fun w ↦ (-σ.vertexH v) w.2) _ rfl (hH.trans (Pi.neg_apply _ _).symm)] at h

/-- **Floer's equation at the positive end.** Near `s = ∞`, the map of the cylinder `i` solves
Floer's equation for the data `(σ.vertexJ v, -σ.vertexH v)` of the vertex `v` of the orbit at its
positive end, written as complex linearity of its perturbed derivative. -/
theorem eventually_isComplexLinearMap_perturbedMFDeriv_atTop (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atTop, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((σ.vertexJ (x.orbit i.succ).1).almostComplexStructureAt (x.cylinderMap i (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ (-σ.vertexH (x.orbit i.succ).1) w.2)
        (x.cylinderMap i) (s, t)).toLinearMap := by
  filter_upwards [x.eventually_J_curve_eq_atTop i,
    x.eventually_flowLineHamiltonian_eq_atTop i] with s hJ hH t
  exact x.isComplexLinearMap_perturbedMFDeriv_of_eq i hJ (hH t)

/-- **Floer's equation at the negative end.** Near `s = -∞`, the map of the cylinder `i` solves
Floer's equation for the data `(σ.vertexJ v, -σ.vertexH v)` of the vertex `v` of the orbit at its
negative end, written as complex linearity of its perturbed derivative. -/
theorem eventually_isComplexLinearMap_perturbedMFDeriv_atBot (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atBot, ∀ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((σ.vertexJ (x.orbit i.castSucc).1).almostComplexStructureAt (x.cylinderMap i (s, t)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ (-σ.vertexH (x.orbit i.castSucc).1) w.2)
        (x.cylinderMap i) (s, t)).toLinearMap := by
  filter_upwards [x.eventually_J_curve_eq_atBot i,
    x.eventually_flowLineHamiltonian_eq_atBot i] with s hJ hH t
  exact x.isComplexLinearMap_perturbedMFDeriv_of_eq i hJ (hH t)

/-- Near `s = ∞`, the Floer energy density of the map of the cylinder `i` for the Hamiltonian
along its flow line is that for the Hamiltonian of the vertex of the orbit at its positive end. -/
theorem eventually_floerEnergyDensity_eq_atTop (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atTop, ∀ t,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i)
          (s, t) =
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ (-σ.vertexH (x.orbit i.succ).1) w.2)
          (x.cylinderMap i) (s, t) := by
  filter_upwards [x.eventually_flowLineHamiltonian_eq_atTop i] with s hH t
  exact ω.floerEnergyDensity_congr_perturbation _ rfl ((hH t).trans (Pi.neg_apply _ _).symm)

/-- Near `s = -∞`, the Floer energy density of the map of the cylinder `i` for the Hamiltonian
along its flow line is that for the Hamiltonian of the vertex of the orbit at its negative end. -/
theorem eventually_floerEnergyDensity_eq_atBot (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atBot, ∀ t,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i)
          (s, t) =
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ (-σ.vertexH (x.orbit i.castSucc).1) w.2)
          (x.cylinderMap i) (s, t) := by
  filter_upwards [x.eventually_flowLineHamiltonian_eq_atBot i] with s hH t
  exact ω.floerEnergyDensity_congr_perturbation _ rfl ((hH t).trans (Pi.neg_apply _ _).symm)

/-! ### The limits at the ends -/

/-- At `s → ∞` the map of the cylinder `i` converges, jointly in `t`, to the orbit at its
positive end, at every real time `t`. -/
theorem tendsto_cylinderMap_atTop_nhds (i : Fin (x.domain.length + 1)) (t : ℝ) :
    Tendsto (x.cylinderMap i) (atTop ×ˢ 𝓝 t) (𝓝 ((x.orbit i.succ).2.1.val t)) :=
  Periodic.tendsto_prod_nhds_of_forall_mem_Ico
    (periodic_of_mem_periodicSolutions
      (contractiblePeriodicSolutions_subset (x.orbit i.succ).2.1.property))
    one_pos (fun z ↦ x.cylinderMap_add_one i z.1 z.2)
    (fun t ht ↦ by simpa using x.tendsto_cylinderMap_atTop i ⟨t, Ico_subset_Icc_self ht⟩) t

/-- At `s → -∞` the map of the cylinder `i` converges, jointly in `t`, to the orbit at its
negative end, at every real time `t`. -/
theorem tendsto_cylinderMap_atBot_nhds (i : Fin (x.domain.length + 1)) (t : ℝ) :
    Tendsto (x.cylinderMap i) (atBot ×ˢ 𝓝 t) (𝓝 ((x.orbit i.castSucc).2.1.val t)) :=
  Periodic.tendsto_prod_nhds_of_forall_mem_Ico
    (periodic_of_mem_periodicSolutions
      (contractiblePeriodicSolutions_subset (x.orbit i.castSucc).2.1.property))
    one_pos (fun z ↦ x.cylinderMap_add_one i z.1 z.2)
    (fun t ht ↦ by simpa using x.tendsto_cylinderMap_atBot i ⟨t, Ico_subset_Icc_self ht⟩) t

/-- At `s → ∞` the loops `t ↦ u (s, t)` of the map `u` of the cylinder `i` converge in `C(I, M)`
to the loop of the orbit at its positive end. -/
theorem tendsto_cylinderLoops_atTop (i : Fin (x.domain.length + 1)) :
    Tendsto (cylinderLoops (x.cylinderMap i) (x.continuous_cylinderMap i)) atTop
      (𝓝 (orbitLoop (x.orbit i.succ).2.1).toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto _ (x.tendsto_cylinderMap_atTop i)

/-- At `s → -∞` the loops `t ↦ u (s, t)` of the map `u` of the cylinder `i` converge in `C(I, M)`
to the loop of the orbit at its negative end. -/
theorem tendsto_cylinderLoops_atBot (i : Fin (x.domain.length + 1)) :
    Tendsto (cylinderLoops (x.cylinderMap i) (x.continuous_cylinderMap i)) atBot
      (𝓝 (orbitLoop (x.orbit i.castSucc).2.1).toContinuousMap) :=
  tendsto_cylinderLoops_of_forall_tendsto _ (x.tendsto_cylinderMap_atBot i)

end Trajectory

end SymplecticGeometry.Floer

end
