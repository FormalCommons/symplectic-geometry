/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere

/-!
# The energy of a Floer trajectory

The energy `SymplecticGeometry.Floer.Trajectory.energy` of a Floer trajectory `x` of type
`(σ, p, q)` is the sum of the energies of its pieces:

* on the cylinder `i`, the integral over `ℝ × [0, 1]` of Tau Ceti's Floer energy density
  `TauCeti.SmoothTwoForm.floerEnergyDensity` of the map of the cylinder, for the data `Ks = 0` and
  `Kt = -H_{ℓ i s, t}` of its Floer equation
  (`SymplecticGeometry.Floer.Trajectory.floerOperator_cylinderMap`): this is
  `SymplecticGeometry.Floer.Trajectory.cylinderEnergy`;
* on a component that is not a cylinder, Tau Ceti's energy `TauCeti.SmoothTwoForm.energy` of the
  map of the sphere, for the almost complex structure at its point of attachment and the complex
  orientation of the Riemann sphere: this is `SymplecticGeometry.Floer.Trajectory.sphereEnergy`.

The integral over a cylinder is a Bochner integral, so that the energy is a real number and the
energy identity of a trajectory can be stated as an equality in `ℝ`; like every Bochner integral it
is `0` when the density is not integrable, and integrability is not proved here.

Every almost complex structure of `σ` is tamed by `ω`, so the energy density of each cylinder is
pointwise nonnegative (Tau Ceti's `TauCeti.SmoothTwoForm.floerEnergyDensity_nonneg`, through
`TauCeti.SmoothTwoForm.floerOperator_eq_zero_iff`), and so is the energy of each sphere
(`TauCeti.SmoothTwoForm.Tames.energy_nonneg`). Hence the energy of a trajectory is nonnegative.
On a closed manifold, the energy of a sphere is the area of its spherical class
`SymplecticGeometry.sphericalClass`, measured by any homomorphism `area` on `H₂(M; ℤ)` that
integrates `ω` over spheres, the hypothesis under which
`SymplecticGeometry.Floer.DiscCappedOrbit.action` is defined; this follows from Tau Ceti's
`TauCeti.SmoothTwoForm.energy_eq_sphereIntegral`.

The proof of `SymplecticGeometry.Floer.Trajectory.sphereEnergy_nonneg` follows that of Tau Ceti's
`TauCeti.SmoothTwoForm.Tames.sphereIntegral_nonneg`, and that of
`SymplecticGeometry.Floer.Trajectory.floerEnergyDensity_cylinderMap_nonneg` follows that of
`TauCeti.SmoothTwoForm.IsNondegenerate.floerEnergyDensity_zero_left_nonneg`, with the Floer
equation written through `TauCeti.SmoothTwoForm.floerOperator`.

## Main definitions

* `SymplecticGeometry.Floer.Trajectory.cylinderEnergy`: the Floer energy of a cylinder.
* `SymplecticGeometry.Floer.Trajectory.sphereEnergy`: the energy of a sphere.
* `SymplecticGeometry.Floer.Trajectory.energy`: the energy of a trajectory, the sum of the
  energies of its cylinders and of its spheres.

## Main results

* `SymplecticGeometry.Floer.Trajectory.floerEnergyDensity_cylinderMap_nonneg`,
  `SymplecticGeometry.Floer.Trajectory.cylinderEnergy_nonneg`,
  `SymplecticGeometry.Floer.Trajectory.sphereEnergy_nonneg` and
  `SymplecticGeometry.Floer.Trajectory.energy_nonneg`: the energy density, the energies of the
  pieces and the energy of a trajectory are nonnegative.
* `SymplecticGeometry.Floer.Trajectory.sphereEnergy_eq_area`: the energy of a sphere is the area
  of its spherical class.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Lemma 2.2.1, for the energy of a pseudoholomorphic sphere.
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
  {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} (x : Trajectory σ p q)

/-! ### The energy of a cylinder -/

/-- **The energy of the cylinder `i`** of a trajectory: the integral over `ℝ × [0, 1]` of the Floer
energy density `ω(∂ₛu, ∂ₜu - X_{H_{ℓ i s, t}}(u))` of its map `u`, for the data `Ks = 0` and
`Kt = -H_{ℓ i s, t}` of the Floer equation of the cylinder (`floerOperator_cylinderMap`). It is a
Bochner integral, so it is `0` if the density is not integrable. -/
def cylinderEnergy (i : Fin (x.domain.length + 1)) : ℝ :=
  ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
    (fun z ↦ -σ.H ((x.flowLine i).curve z.1) z.2) (x.cylinderMap i) z

theorem cylinderEnergy_def (i : Fin (x.domain.length + 1)) :
    x.cylinderEnergy i = ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun z ↦ -σ.H ((x.flowLine i).curve z.1) z.2) (x.cylinderMap i) z :=
  (rfl)

/-- **The energy density of a cylinder is nonnegative.** At every point the Floer energy density of
the map of a cylinder is nonnegative, since the map solves the Floer equation for an almost complex
structure tamed by `ω`. -/
theorem floerEnergyDensity_cylinderMap_nonneg (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ -σ.H ((x.flowLine i).curve z.1) z.2)
      (x.cylinderMap i) z := by
  have htame : ω.Tames (σ.J ((x.flowLine i).curve z.1)) := σ.tames _
  have hω := htame.isNondegenerate
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (x.cylinderMap i) z :=
    ((x.contMDiff_cylinderMap i).mdifferentiable (by simp)).mdifferentiableAt
  refine ω.floerEnergyDensity_nonneg hω (hω.tames_iff.1 htame (x.cylinderMap i z)) ?_
  refine (ω.floerOperator_eq_zero_iff
    (fun w y ↦ (σ.J ((x.flowLine i).curve w.1)).almostComplexStructureAt y) _ _ hu).1 ?_
  convert x.floerOperator_cylinderMap i z using 4 with w y
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap]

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
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
    ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
    (x.sphereMap hv)

theorem sphereEnergy_def {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) :
    x.sphereEnergy hv = ω.energy (σ.J ((x.flowLine (x.domain.attachedIndex v)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1))
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (x.sphereMap hv) :=
  (rfl)

/-- The energy of a sphere is nonnegative, since its almost complex structure is tamed by `ω`. -/
theorem sphereEnergy_nonneg {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) :
    0 ≤ x.sphereEnergy hv := by
  rw [sphereEnergy_def]
  exact (σ.tames _).energy_nonneg
    (SmoothAlmostComplexStructure.orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold _)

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
  rw [sphereEnergy_def, coe_sphericalClass, harea, sphereIntegralHom_apply, toMul_ofMul]
  exact ω.energy_eq_sphereIntegral ((SmoothForm.isClosed_def ω).2 hdσ)
    (x.contMDiff_sphereMap hv) (x.isPseudoholomorphic_sphereMap hv)

/-! ### The energy of a trajectory -/

/-- **The energy of a Floer trajectory**: the sum of the energies of its cylinders
(`cylinderEnergy`) and of its spheres (`sphereEnergy`). -/
def energy : ℝ :=
  ∑ i, x.cylinderEnergy i + ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders), x.sphereEnergy hv

theorem energy_def :
    x.energy = ∑ i, x.cylinderEnergy i +
      ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders), x.sphereEnergy hv :=
  (rfl)

/-- **The energy of a Floer trajectory is nonnegative.** -/
theorem energy_nonneg : 0 ≤ x.energy := by
  rw [energy_def]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ x.cylinderEnergy_nonneg i)
    (finsum_nonneg fun v ↦ finsum_nonneg fun hv ↦ x.sphereEnergy_nonneg hv)

end Trajectory

end SymplecticGeometry.Floer

end
