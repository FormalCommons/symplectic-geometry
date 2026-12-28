/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import SymplecticGeometry.Geometry.Manifold.SmoothSingular.CylinderClass
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
public import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Manifold.Orientation.ComplexStructure
import SymplecticGeometry.Geometry.Symplectic.JHolomorphic.Energy.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Curvature
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderC1Ends
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderClassEnergy
import SymplecticGeometry.Geometry.Manifold.SmoothSingular.Period
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderIntegrable
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.TrajectoryEnds

/-!
# The energy of a Floer trajectory

The energy `SymplecticGeometry.Floer.Trajectory.energy` of a Floer trajectory `x` of type
`(σ, γx, γy, β)` is the sum of the energies of its pieces:

* on the cylinder `i`, the integral over `ℝ × [0, 1]` of Tau Ceti's Floer energy density
  `TauCeti.SmoothTwoForm.floerEnergyDensity` of the map of the cylinder, for the data `Ks = 0` and
  `Kt = -H_{ℓ i s, t}` of its Floer equation
  (`SymplecticGeometry.Floer.Trajectory.floerOperator_cylinder`): this is
  `SymplecticGeometry.Floer.Trajectory.cylinderEnergy`;
* on a component that is not a cylinder, Tau Ceti's energy `TauCeti.SmoothTwoForm.energy` of the
  map of the sphere, for the almost complex structure at its point of attachment and the complex
  orientation of the Riemann sphere: this is `SymplecticGeometry.Floer.Trajectory.sphereEnergy`.

The integral over a cylinder is a Bochner integral, so that the energy is a real number and the
energy identity of a trajectory can be stated as an equality in `ℝ`; on a closed manifold with a
closed `ω` the density is integrable
(`SymplecticGeometry.Floer.Trajectory.integrableOn_floerEnergyDensity_cylinderMap`).

Every almost complex structure of `σ` is tamed by `ω`, so the energy density of each cylinder is
pointwise nonnegative
(`TauCeti.SmoothTwoForm.floerEnergyDensity_nonneg_of_floerOperator_eq_zero`), and so is the energy
of each sphere (`TauCeti.SmoothTwoForm.Tames.energy_nonneg`). Hence the energy of a trajectory is
nonnegative. On a closed manifold, the energy of a sphere is the area of its spherical class
`SymplecticGeometry.sphericalClass`, measured by any homomorphism `area` on `H₂(M; ℤ)` that
integrates `ω` over spheres, the hypothesis under which
`SymplecticGeometry.Floer.DiscCappedOrbit.action` is defined
(`TauCeti.SmoothTwoForm.energy_eq_area_sphericalClass`).

**The energy identity.** On a closed manifold with a closed `ω`, the energy of a trajectory of
type `(σ, γx, γy, β)` is `a(β) + ∫₀¹ H_n(γy) - ∫₀¹ H_0(γx) - ∑ i, ∫ R_i`, with `a(β)` the area
`SymplecticGeometry.CylinderClass.area` of `β`, `H_0` and `H_n` the Hamiltonians of the
vertices `0` and `n`, and `R_i` Tau Ceti's curvature
`TauCeti.SmoothTwoForm.hamiltonianCurvature` of the perturbation `-H_{ℓ i s} dt` of the cylinder
`i`, which is `-∂ₛ(H_{ℓ i s})`, integrated along its map. On each cylinder the identity through its
class of cylinders
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_area_ofAsymptotic`)
applies, with its analytic hypotheses from `Limit/CylinderIntegrable.lean`,
`Limit/CylinderC1Ends.lean` and `Limit/Curvature.lean`. The class `β` is the concatenation of
the classes of the cylinders translated by minus the spherical classes of the spheres
(`SymplecticGeometry.Floer.PreTrajectory.val_vsub_chain_cylinderClass`), so its area is the sum
of their areas (`SymplecticGeometry.CylinderClass.area_chain`) and of the periods of `ω` on
minus the spherical classes (`SymplecticGeometry.CylinderClass.area_vadd`). The period of `ω` on
minus the spherical class of a sphere is its energy
(`SymplecticGeometry.Floer.Trajectory.sphereEnergy_eq_neg_closedFormSingularHomologyPeriod`).
The Hamiltonian terms telescope along the chain.

The proof of `SymplecticGeometry.Floer.Trajectory.sphereEnergy_nonneg` follows that of Tau Ceti's
`TauCeti.SmoothTwoForm.Tames.sphereIntegral_nonneg`.

## Main definitions

* `SymplecticGeometry.Floer.Trajectory.cylinderEnergy`: the Floer energy of a cylinder.
* `SymplecticGeometry.Floer.Trajectory.sphereEnergy`: the energy of a sphere.
* `SymplecticGeometry.Floer.Trajectory.energy`: the energy of a trajectory, the sum of the
  energies of its cylinders and of its spheres.
* `SymplecticGeometry.Floer.Trajectory.energyOn`: the energy of a trajectory over a region of its
  cylinders, with the sphere components attached there; its further properties are in
  `Limit/EnergyOn.lean`.

## Main results

* `SymplecticGeometry.Floer.Trajectory.floerEnergyDensity_cylinderMap_nonneg`,
  `SymplecticGeometry.Floer.Trajectory.cylinderEnergy_nonneg`,
  `SymplecticGeometry.Floer.Trajectory.sphereEnergy_nonneg` and
  `SymplecticGeometry.Floer.Trajectory.energy_nonneg`: the energy density, the energies of the
  pieces and the energy of a trajectory are nonnegative.
* `SymplecticGeometry.Floer.Trajectory.energyOn_univ` and
  `SymplecticGeometry.Floer.Trajectory.sphereEnergy_le_energyOn`: over all of every cylinder the
  energy over a region is the energy, and a sphere counts toward a region where it is attached;
  so the energy of a sphere is at most the energy of the trajectory
  (`SymplecticGeometry.Floer.Trajectory.sphereEnergy_le_energy`).
* `SymplecticGeometry.Floer.Trajectory.sum_setIntegral_floerEnergyDensity_le_energyOn`: the
  cylinder part of the energy over a region is at most the energy over that region.
* `SymplecticGeometry.Floer.Trajectory.sphereEnergy_eq_area`: the energy of a sphere is the area
  of its spherical class.
* `SymplecticGeometry.Floer.Trajectory.sphereEnergy_eq_neg_closedFormSingularHomologyPeriod`: the
  energy of a sphere is minus the period of `ω` on its spherical class.
* `SymplecticGeometry.Floer.Trajectory.cylinderEnergy_eq_area_add_integral_sub_integral`: the
  energy identity of one cylinder of a trajectory.
* `SymplecticGeometry.Floer.Trajectory.energy_eq_area_add_integral_sub_integral_sub_sum_integral`:
  the energy identity of a trajectory.
* `SymplecticGeometry.Floer.Trajectory.energy_le_area_add_integral_sub_integral_add_variation`: the
  energy of a trajectory is bounded above by `a(β) + ∫₀¹ H_n(γy) - ∫₀¹ H_0(γx) + σ.variation`, a
  bound that depends only on `σ`, `γx`, `γy` and `β`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Lemma 2.2.1, for the energy of a pseudoholomorphic sphere.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 12.1, for the energy of Floer cylinders and capped orbits.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup MeasureTheory Module Set TauCeti

namespace SymplecticGeometry.Floer

namespace Trajectory

open scoped Manifold TauCeti.ComplexManifold

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n} {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : Trajectory σ γx γy β)

/-! ### The energy of a cylinder -/

/-- **The energy of the cylinder `i`** of a trajectory: the integral over `ℝ × [0, 1]` of the Floer
energy density `ω(∂ₛu, ∂ₜu - X_{H_{ℓ i s, t}}(u))` of its map `u`, for the data `Ks = 0` and
`Kt = -H_{ℓ i s, t}` of the Floer equation of the cylinder (`floerOperator_cylinder`). It is a
Bochner integral, so it is `0` if the density is not integrable. -/
def cylinderEnergy (i : Fin (x.domain.length + 1)) : ℝ :=
  ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
    (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i) z

theorem cylinderEnergy_def (i : Fin (x.domain.length + 1)) :
    x.cylinderEnergy i = ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i) z :=
  (rfl)

/-- **The energy density of a cylinder is nonnegative.** At every point the Floer energy density of
the map of a cylinder is nonnegative, since the map solves the Floer equation for an almost complex
structure tamed by `ω`. -/
theorem floerEnergyDensity_cylinderMap_nonneg (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
      (x.cylinderMap i) z :=
  ω.floerEnergyDensity_nonneg_of_floerOperator_eq_zero (σ.tames _)
    (x.mdifferentiableAt_cylinderMap i z) (x.floerOperator_cylinder i z)

/-- The energy of a cylinder is nonnegative. -/
theorem cylinderEnergy_nonneg (i : Fin (x.domain.length + 1)) : 0 ≤ x.cylinderEnergy i := by
  rw [cylinderEnergy_def]
  exact setIntegral_nonneg_of_ae_restrict (.of_forall (x.floerEnergyDensity_cylinderMap_nonneg i))

/-! ### The energy of a sphere -/

/-- **The energy of a sphere** of a trajectory: on a component `v` that is not a cylinder, Tau
Ceti's energy `TauCeti.SmoothTwoForm.energy` of the map of the sphere, for the almost complex
structure of `σ` at its point of attachment (`isPseudoholomorphic_sphereMap`) and the complex
structure and orientation of the Riemann sphere. -/
def sphereEnergy {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) : ℝ :=
  ω.energy (σ.J ((x.flowLine (x.domain.attachedIndex v)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1))
    OnePoint.almostComplexStructure
    (complexCurveOrientation ℂ (OnePoint ℂ)) (x.sphereMap hv)

theorem sphereEnergy_def {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) :
    x.sphereEnergy hv = ω.energy (σ.J ((x.flowLine (x.domain.attachedIndex v)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1))
      OnePoint.almostComplexStructure
      (complexCurveOrientation ℂ (OnePoint ℂ)) (x.sphereMap hv) :=
  (rfl)

/-- The energy of a sphere is nonnegative, since its almost complex structure is tamed by `ω`. -/
theorem sphereEnergy_nonneg {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) :
    0 ≤ x.sphereEnergy hv := by
  rw [sphereEnergy_def]
  exact (σ.tames _).energy_nonneg (orientation_eq_orientationAt_complexCurveOrientation _)

/-- **The energy of a sphere is the area of its class.** On a closed manifold, let `area` be a
homomorphism on `H₂(M; ℤ)` whose value on the Hurewicz class of every element of `π₂(M, y)` is the
integral of `ω` over it (`harea`), as in `DiscCappedOrbit.action`. Then the energy of a sphere of a
trajectory is the area of its spherical class `sphericalClass (x.sphereMap hv)`. -/
theorem sphereEnergy_eq_area [I.Boundaryless] [CompactSpace M] [T2Space M]
    (hσ : IsSmoothForm I 1 ω.val) (hdσ : mextDeriv ω.val = 0)
    {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℝ}
    (harea : ∀ y a, area (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) :
    x.sphereEnergy hv = area (sphericalClass (x.sphereMap hv)) := by
  rw [sphereEnergy_def]
  exact SmoothTwoForm.energy_eq_area_sphericalClass hσ hdσ harea (x.contMDiff_sphereMap hv)
    (x.isPseudoholomorphic_sphereMap hv)

/-! ### The energy of a trajectory -/

/-- **The energy of a Floer trajectory**: the sum of the energies of its cylinders
(`cylinderEnergy`) and of its spheres (`sphereEnergy`). -/
def energy : ℝ :=
  ∑ i, x.cylinderEnergy i + ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders), x.sphereEnergy hv

theorem energy_def :
    x.energy = ∑ i, x.cylinderEnergy i +
      ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders), x.sphereEnergy hv :=
  (rfl)

/-- **A sum over the components that are not cylinders, along an enumeration.** For an
equivalence `f` between a finite type and the components of the domain of a trajectory that are
not cylinders, the sum of `g v hv` over those components is the sum over `a` of `g` at `f a`. Such
is the sum of the sphere energies in `energy_def`. -/
theorem finsum_notMem_range_cylinders_eq_sum {A : Type*} [AddCommMonoid A]
    (g : ∀ v, v ∉ range x.domain.cylinders → A) {ι : Type*} [Fintype ι]
    (f : ι ≃ {v // v ∉ range x.domain.cylinders}) :
    ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders), g v hv = ∑ a, g _ (f a).property := by
  classical
  simp only [finsum_eq_sum_of_fintype, finsum_eq_dif]
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ range x.domain.cylinders),
    Finset.sum_eq_zero fun w _ ↦ dite_eq_right_iff.2 fun h ↦ (h w.property).elim, zero_add,
    ← f.sum_comp]
  exact Finset.sum_congr rfl fun a _ ↦ dite_eq_left (f a).property

/-- **The energy of a cylinder is at most the energy of the trajectory**, since the energies of
the other cylinders and of the spheres are nonnegative. -/
theorem cylinderEnergy_le_energy (i : Fin (x.domain.length + 1)) :
    x.cylinderEnergy i ≤ x.energy := by
  rw [energy_def]
  exact le_add_of_le_of_nonneg
    (Finset.single_le_sum (fun j _ ↦ x.cylinderEnergy_nonneg j) (Finset.mem_univ i))
    (finsum_nonneg fun v ↦ finsum_nonneg fun hv ↦ x.sphereEnergy_nonneg hv)

/-- **The energies of the spheres add up to at most the energy of the trajectory**, since the
energies of the cylinders are nonnegative. -/
theorem sum_sphereEnergy_le_energy :
    ∑ v, ∑ᶠ (hv : v ∉ range x.domain.cylinders), x.sphereEnergy hv ≤ x.energy := by
  rw [energy_def, finsum_eq_sum_of_fintype]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ x.cylinderEnergy_nonneg i)

/-- **The energy of a Floer trajectory is nonnegative.** -/
theorem energy_nonneg : 0 ≤ x.energy :=
  (x.cylinderEnergy_nonneg 0).trans (x.cylinderEnergy_le_energy 0)

/-! ### The energy over a region of the cylinders -/

/-- **The energy of a trajectory over a region of its cylinders.** For a set `S j` of values of
`s` on each cylinder `j`, the sum of the integrals over `S j × [0, 1]` of the Floer energy
densities of the cylinders (the integrands of `cylinderEnergy`) and of the energies
`sphereEnergy` of the components that are not cylinders whose point of attachment has its
coordinate `s` in `S` of the cylinder to which they are attached. The integrals are Bochner
integrals, so they are `0` where the density is not integrable. -/
def energyOn (S : Fin (x.domain.length + 1) → Set ℝ) : ℝ :=
  ∑ j, (∫ z in S j ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (σ.flowLineHamiltonian (x.flowLine j)) (x.cylinderMap j) z) +
    ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders)
      (_ : (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1 ∈
        S (x.domain.attachedIndex v)), x.sphereEnergy hv

theorem energyOn_def (S : Fin (x.domain.length + 1) → Set ℝ) :
    x.energyOn S = ∑ j, (∫ z in S j ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian (x.flowLine j)) (x.cylinderMap j) z) +
      ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders)
        (_ : (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1 ∈
          S (x.domain.attachedIndex v)), x.sphereEnergy hv :=
  (rfl)

/-- **Over all of every cylinder, the energy is that of the trajectory.** -/
@[simp]
theorem energyOn_univ : x.energyOn (fun _ ↦ univ) = x.energy := by
  simp only [energyOn_def, energy_def, cylinderEnergy_def, mem_univ, finsum_true]

/-- The energy of a trajectory over a region of its cylinders is nonnegative. -/
theorem energyOn_nonneg (S : Fin (x.domain.length + 1) → Set ℝ) : 0 ≤ x.energyOn S := by
  rw [energyOn_def]
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ setIntegral_nonneg_of_ae_restrict
      (.of_forall (x.floerEnergyDensity_cylinderMap_nonneg j)))
    (finsum_nonneg fun v ↦ finsum_nonneg fun hv ↦ finsum_nonneg fun _ ↦ x.sphereEnergy_nonneg hv)

/-- **The cylinder part of the energy over a region is at most that energy.** The sum over the
cylinders `i` of the integrals over `S i × [0, 1]` of their energy densities is at most
`x.energyOn S`, since the energies of the sphere components are nonnegative. -/
theorem sum_setIntegral_floerEnergyDensity_le_energyOn (S : Fin (x.domain.length + 1) → Set ℝ) :
    ∑ i, ∫ z in S i ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i) z ≤ x.energyOn S := by
  rw [energyOn_def]
  exact le_add_of_nonneg_right
    (finsum_nonneg fun v ↦ finsum_nonneg fun hv ↦ finsum_nonneg fun _ ↦ x.sphereEnergy_nonneg hv)

/-- **A sphere component counts toward a region where it is attached.** The energy of a sphere
component attached at a point of `S` is at most the energy of the trajectory over `S`. -/
theorem sphereEnergy_le_energyOn {S : Fin (x.domain.length + 1) → Set ℝ} {v : x.domain.V}
    (hv : v ∉ range x.domain.cylinders)
    (hS : (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1 ∈
      S (x.domain.attachedIndex v)) :
    x.sphereEnergy hv ≤ x.energyOn S := by
  classical
  have hnn (v' : x.domain.V) : 0 ≤ ∑ᶠ (hv' : v' ∉ range x.domain.cylinders)
      (_ : (OnePoint.cylinderCoord (x.domain.attachmentPoint v')).1 ∈
        S (x.domain.attachedIndex v')), x.sphereEnergy hv' :=
    finsum_nonneg fun hv' ↦ finsum_nonneg fun _ ↦ x.sphereEnergy_nonneg hv'
  rw [energyOn_def, finsum_eq_sum_of_fintype]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun j _ ↦ setIntegral_nonneg_of_ae_restrict
    (.of_forall (x.floerEnergyDensity_cylinderMap_nonneg j))) ?_
  calc x.sphereEnergy hv = ∑ᶠ (hv' : v ∉ range x.domain.cylinders)
        (_ : (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1 ∈
          S (x.domain.attachedIndex v)), x.sphereEnergy hv' := by
        simp only [finsum_eq_dif, hv, hS, not_false_eq_true, ↓reduceDIte]
    _ ≤ _ := Finset.single_le_sum (fun v' _ ↦ hnn v') (Finset.mem_univ v)

/-- **The energy of a sphere is at most the energy of the trajectory**, since the energies of the
cylinders and of the other spheres are nonnegative. -/
theorem sphereEnergy_le_energy {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) :
    x.sphereEnergy hv ≤ x.energy :=
  (x.sphereEnergy_le_energyOn hv (mem_univ _)).trans_eq x.energyOn_univ

/-! ### The energy identity -/

section Identity

variable [I.Boundaryless] [CompactSpace M] [T2Space M] (hωc : ω ∈ closedForms I M 2)

include hωc in
/-- **The energy of a sphere is the area of its class with the complex orientation.** On a closed
manifold with a closed two-form `ω`, the energy of a sphere of a trajectory is minus the period
`TauCeti.closedFormSingularHomologyPeriod` of `ω` on its spherical class: the spherical class is a
Hurewicz class, on which `ω` takes minus its integral over the sphere. -/
theorem sphereEnergy_eq_neg_closedFormSingularHomologyPeriod {v : x.domain.V}
    (hv : v ∉ range x.domain.cylinders) :
    x.sphereEnergy hv =
      -closedFormSingularHomologyPeriod ⟨ω, hωc⟩ (sphericalClass (x.sphereMap hv)).val := by
  have h := x.sphereEnergy_eq_area (SmoothForm.isSmoothForm_of_leInfty ω 1)
    ((mem_closedForms I _).mp hωc) (area := -closedFormSingularHomologyPeriod ⟨ω, hωc⟩)
    (neg_closedFormSingularHomologyPeriod_hurewiczIntHom ⟨ω, hωc⟩) hv
  exact h.trans (AddMonoidHom.neg_apply _ _)

include hωc in
/-- **The energy identity of one cylinder of a trajectory.** On a closed manifold with a closed
two-form `ω`, the energy of the cylinder `i` of a trajectory is

`a(β_i) + ∫₀¹ H_{v_i}(γ_i(t)) dt - ∫₀¹ H_{v_{i+1}}(γ_{i+1}(t)) dt - ∫ R(u)`,

where `γ i` and `γ (i + 1)` are the periodic solutions at its two ends, for the Hamiltonians of
the vertices `v_i` and `v_{i+1}`, `a(β_i)` is the area `CylinderClass.area` of the class
`cylinderClass i` of the cylinder, and `R` is Tau Ceti's curvature
`TauCeti.SmoothTwoForm.hamiltonianCurvature` of the perturbation `K = -H_{ℓ i s} dt`, that is
`-∂ₛ(H_{ℓ i s})`, integrated along the map `u` of the cylinder over `ℝ × [0, 1]`. -/
theorem cylinderEnergy_eq_area_add_integral_sub_integral (i : Fin (x.domain.length + 1)) :
    x.cylinderEnergy i =
      CylinderClass.area ⟨ω, hωc⟩ (x.cylinderClass i) +
        (∫ t in (0 : ℝ)..1, σ.vertexH (x.orbit i.castSucc).1 t ((x.orbit i.castSucc).2.val t)) -
        (∫ t in (0 : ℝ)..1, σ.vertexH (x.orbit i.succ).1 t ((x.orbit i.succ).2.val t)) -
        ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ω.hamiltonianCurvature (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (x.flowLine i)) z (x.cylinderMap i z) := by
  have hω : ω.IsClosed := (SmoothForm.isClosed_def ω).2 ((mem_closedForms I _).mp hωc)
  -- The Hamiltonian along the flow line is that of a vertex outside `[-c₀, c₀]`.
  obtain ⟨c₀, hK₀, hK₁⟩ := σ.exists_flowLineHamiltonian_eq_neg_vertexH (x.flowLine i)
  rw [← x.fst_orbit_castSucc] at hK₀
  rw [← x.fst_orbit_succ] at hK₁
  have key := σ.isNondegenerate.integral_floerEnergyDensity_eq_area_ofAsymptotic hωc
    (H₀ := -σ.vertexH (x.orbit i.castSucc).1) (H₁ := -σ.vertexH (x.orbit i.succ).1)
    (u := x.cylinderMap i) contMDiff_const ((σ.contMDiff_flowLineHamiltonian _).of_le (by simp))
    (fun z hz ↦ (hK₀ z hz).trans (Pi.neg_apply _ _).symm)
    (fun z hz ↦ (hK₁ z hz).trans (Pi.neg_apply _ _).symm)
    (x.contMDiff_cylinder i) (x.cylinderMap_add_one i) (fun _ ↦ rfl)
    (x.integrableOn_floerEnergyDensity_cylinderMap hω i)
    (σ.integrableOn_hamiltonianCurvature_flowLineHamiltonian _
      ((x.contMDiff_cylinder i).of_le (by simp)))
    (x.contMDiff_loop_coe i.castSucc) (x.contMDiff_loop_coe i.succ)
    (by simpa only [PreTrajectory.loop_coe] using x.tendstoLoopC1_cylinderMap_atBot hω i)
    (by simpa only [PreTrajectory.loop_coe] using x.tendstoLoopC1_cylinderMap_atTop hω i)
    (hw := x.continuous_cylinderMap i) (hloop := fun s ↦ (x.cylinderMap_one i s).symm)
    (h₀ := x.tendsto_cylinderMap_atBot i) (h₁ := x.tendsto_cylinderMap_atTop i)
  rw [cylinderEnergy_def, key, PreTrajectory.cylinderClass_def]
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, PreTrajectory.loop_coe]
  ring

include hωc in
/-- **The energy identity of a trajectory.** On a closed manifold with a closed two-form `ω`, the
energy of a trajectory `x` of type `(σ, γx, γy, β)` is

`E(x) = a(β) + ∫₀¹ H_n(γy(t)) dt - ∫₀¹ H_0(γx(t)) dt - ∑ i, ∫ R_i(u_i)`,

where `a(β)` is the area `CylinderClass.area` of `β` for `ω`, `H_0` and `H_n` are the Hamiltonians
of the vertices `0` and `n` of `σ`, and `R_i` is Tau Ceti's curvature
`TauCeti.SmoothTwoForm.hamiltonianCurvature` of the perturbation `K = -H_{ℓ i s} dt` of the cylinder
`i`, that is `-∂ₛ(H_{ℓ i s})`, integrated along the map `u_i` of the cylinder over `ℝ × [0, 1]`.
The area of `β` is the sum of the areas of the classes of the cylinders and of the energies of the
spheres, and the Hamiltonian terms telescope along the chain. -/
theorem energy_eq_area_add_integral_sub_integral_sub_sum_integral :
    x.energy =
      CylinderClass.area ⟨ω, hωc⟩ β + (∫ t in (0 : ℝ)..1, σ.vertexH (Fin.last n) t (γy.val t)) -
        (∫ t in (0 : ℝ)..1, σ.vertexH 0 t (γx.val t)) -
        ∑ i, ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ω.hamiltonianCurvature (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (x.flowLine i)) z (x.cylinderMap i z) := by
  set A : (Σ v : Fin (n + 1),
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH v t)) 1) → ℝ :=
    fun o ↦ ∫ t in (0 : ℝ)..1, σ.vertexH o.1 t (o.2.val t) with hA
  have hy : ∫ t in (0 : ℝ)..1, σ.vertexH (Fin.last n) t (γy.val t) = A (x.orbit 0) := by
    rw [x.orbit_zero]
  have hx : ∫ t in (0 : ℝ)..1, σ.vertexH 0 t (γx.val t) = A (x.orbit (Fin.last _)) := by
    rw [x.orbit_last]
  -- The Hamiltonian terms telescope along the chain.
  have htel : ∑ i : Fin (x.domain.length + 1), (A (x.orbit i.castSucc) - A (x.orbit i.succ)) =
      A (x.orbit 0) - A (x.orbit (Fin.last _)) :=
    Fin.sum_univ_castSucc_sub_succ fun j ↦ A (x.orbit j)
  -- The area of `β` is that of the concatenation of the classes of the cylinders, plus the
  -- energies of the spheres.
  set C := (CylinderClass.chain x.loop x.cylinderClass).cast x.loop_zero x.loop_last with hC
  have hy' := x.contMDiff_loop_coe 0
  have hx' := x.contMDiff_loop_coe (Fin.last _)
  rw [PreTrajectory.loop_zero] at hy'
  rw [PreTrajectory.loop_last] at hx'
  have hβ : CylinderClass.area ⟨ω, hωc⟩ β =
      ∑ i, CylinderClass.area ⟨ω, hωc⟩ (x.cylinderClass i) +
        ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders), x.sphereEnergy hv := by
    conv_lhs => rw [← CylinderClass.vsub_vadd β C]
    rw [CylinderClass.area_vadd _ hy' hx', hC,
      CylinderClass.area_cast, CylinderClass.area_chain _ _ (fun j ↦ x.contMDiff_loop_coe j),
      ← hC, x.val_vsub_chain_cylinderClass, x.sum_attachedSphereClass]
    simp only [finsum_eq_sum_of_fintype, finsum_eq_dif, AddSubmonoidClass.coe_finsetSum]
    rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · rw [ZeroMemClass.coe_zero, map_zero, neg_zero]
    · rw [x.sphereEnergy_eq_neg_closedFormSingularHomologyPeriod hωc hv]
  rw [Finset.sum_sub_distrib] at htel
  rw [hβ, hy, hx, energy_def,
    Finset.sum_congr rfl fun i _ ↦ x.cylinderEnergy_eq_area_add_integral_sub_integral hωc i]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hA] at htel ⊢
  linarith

include hωc in
/-- **The energy bound.** On a closed manifold with a closed two-form `ω`, the energy of a
trajectory `x` of type `(σ, γx, γy, β)` is at most

`a(β) + ∫₀¹ H_n(γy(t)) dt - ∫₀¹ H_0(γx(t)) dt + σ.variation`,

a bound that depends only on `σ`, `γx`, `γy` and `β`. -/
theorem energy_le_area_add_integral_sub_integral_add_variation :
    x.energy ≤
      CylinderClass.area ⟨ω, hωc⟩ β + (∫ t in (0 : ℝ)..1, σ.vertexH (Fin.last n) t (γy.val t)) -
        (∫ t in (0 : ℝ)..1, σ.vertexH 0 t (γx.val t)) + σ.variation := by
  rw [x.energy_eq_area_add_integral_sub_integral_sub_sum_integral hωc]
  linarith [neg_le_of_abs_le x.abs_sum_setIntegral_hamiltonianCurvature_le_variation]

end Identity

end Trajectory

end SymplecticGeometry.Floer

end
