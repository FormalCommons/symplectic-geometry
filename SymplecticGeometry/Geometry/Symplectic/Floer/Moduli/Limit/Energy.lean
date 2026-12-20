/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Symplectic.JHolomorphic.Energy.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.Curvature
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderC1Ends
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderEnergy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderIntegrable
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.TrajectoryEnds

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
type `(σ, p, q)` is `a q - a p - ∑ i, ∫ R_i`, with `a` the action of the capped orbits and `R_i`
Tau Ceti's curvature `TauCeti.SmoothTwoForm.hamiltonianCurvature` of the perturbation
`-H_{ℓ i s} dt` of the cylinder `i`, which is `-∂ₛ(H_{ℓ i s})`, integrated along its map. On
each cylinder the one-cylinder identity at disc classes
(`DiscCappedOrbit.integral_floerEnergyDensity_eq_action_sub_action_of_loopC1Dist`)
applies, with its analytic hypotheses from `Limit/CylinderIntegrable.lean`,
`Limit/CylinderC1Ends.lean` and `Limit/Curvature.lean`. Along the chain
`q = γ 0, …, γ (k + 1) = p` of capped orbits, the disc class of `γ (i + 1)` is the transport of
that of `γ i` with the spheres attached to the cylinder `i` added
(`SymplecticGeometry.Floer.Trajectory.snd_snd_orbit_succ`), which lowers its action by their
areas (`SymplecticGeometry.Floer.DiscCappedOrbit.action_vadd`). These areas are the energies of
the spheres, and the actions telescope.

The proof of `SymplecticGeometry.Floer.Trajectory.sphereEnergy_nonneg` follows that of Tau Ceti's
`TauCeti.SmoothTwoForm.Tames.sphereIntegral_nonneg`.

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
* `SymplecticGeometry.Floer.Trajectory.cylinderEnergy_eq_action_sub_action_sub_area`: the energy
  identity of one cylinder of a trajectory.
* `SymplecticGeometry.Floer.Trajectory.energy_eq_action_sub_action_sub_sum_integral`: the energy
  identity of a trajectory.
* `SymplecticGeometry.Floer.Trajectory.energy_le_action_sub_action_add_variation`: the energy of a
  trajectory is at most `a q - a p + σ.variation`.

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
  {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} (x : Trajectory σ p q)

/-! ### The energy of a cylinder -/

/-- **The energy of the cylinder `i`** of a trajectory: the integral over `ℝ × [0, 1]` of the Floer
energy density `ω(∂ₛu, ∂ₜu - X_{H_{ℓ i s, t}}(u))` of its map `u`, for the data `Ks = 0` and
`Kt = -H_{ℓ i s, t}` of the Floer equation of the cylinder (`floerOperator_cylinderMap`). It is a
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
    ((x.contMDiff_cylinderMap i).mdifferentiable (by simp)).mdifferentiableAt
    (x.floerOperator_cylinderMap i z)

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

/-- **The energy of a Floer trajectory is nonnegative.** -/
theorem energy_nonneg : 0 ≤ x.energy := by
  rw [energy_def]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ x.cylinderEnergy_nonneg i)
    (finsum_nonneg fun v ↦ finsum_nonneg fun hv ↦ x.sphereEnergy_nonneg hv)

/-! ### The energy identity -/

section Identity

variable [I.Boundaryless] [CompactSpace M] [T2Space M] (hσ : IsSmoothForm I 1 ω.val)
  (hdσ : mextDeriv ω.val = 0)
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  (harea : ∀ y a, area (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)

/-- **The energy identity of one cylinder of a trajectory.** On a closed manifold with a closed
two-form `ω`, let `area` be a homomorphism on `H₂(M; ℤ)` which is the integral of `ω` on
spherical classes (`harea`), and `a` the action `DiscCappedOrbit.action` of the capped orbits of
the Hamiltonians of the vertices of `σ`. Then the energy of the cylinder `i` of a trajectory is

`a (γ i) - a (γ (i + 1)) - area (A i) - ∫ R(u)`,

where `γ i` and `γ (i + 1)` are the capped orbits at its two ends, `A i` is the sum of the
spherical classes of the spheres attached to the cylinder `i`, and `R` is Tau Ceti's curvature
`TauCeti.SmoothTwoForm.hamiltonianCurvature` of the perturbation `K = -H_{ℓ i s} dt`, that is
`-∂ₛ(H_{ℓ i s})`, integrated along the map `u` of the cylinder over `ℝ × [0, 1]`. -/
theorem cylinderEnergy_eq_action_sub_action_sub_area (i : Fin (x.domain.length + 1)) :
    x.cylinderEnergy i =
      DiscCappedOrbit.action
          (σ.contMDiff_hamiltonianVectorField_neg_vertexH _) hσ hdσ harea (x.orbit i.castSucc).2 -
        DiscCappedOrbit.action
          (σ.contMDiff_hamiltonianVectorField_neg_vertexH _) hσ hdσ harea (x.orbit i.succ).2 -
        area ↑(∑ᶠ (v) (hv : v ∉ range x.domain.cylinders) (_ : x.domain.attachedIndex v = i),
          sphericalClass (x.sphereMap hv)) -
        ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ω.hamiltonianCurvature (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (x.flowLine i)) z (x.cylinderMap i z) := by
  have hω : ω.IsSymplectic := ⟨(SmoothForm.isClosed_def ω).2 hdσ, σ.isNondegenerate⟩
  -- The Hamiltonian along the flow line is that of a vertex outside `[-c₀, c₀]`.
  obtain ⟨c₀, hK₀, hK₁⟩ : ∃ c₀ : ℝ,
      (∀ z : ℝ × ℝ, z.1 ≤ -c₀ → σ.flowLineHamiltonian (x.flowLine i) z =
        -σ.vertexH (x.orbit i.castSucc).1 z.2) ∧
      ∀ z : ℝ × ℝ, c₀ ≤ z.1 → σ.flowLineHamiltonian (x.flowLine i) z =
        -σ.vertexH (x.orbit i.succ).1 z.2 := by
    obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 (x.eventually_flowLineHamiltonian_eq_atBot i)
    obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 (x.eventually_flowLineHamiltonian_eq_atTop i)
    exact ⟨max (-a) b, fun z hz ↦ ha z.1 (by linarith [le_max_left (-a) b]) z.2,
      fun z hz ↦ hb z.1 ((le_max_right _ _).trans hz) z.2⟩
  have key := DiscCappedOrbit.integral_floerEnergyDensity_eq_action_sub_action_of_loopC1Dist
    (H₀ := σ.vertexH (x.orbit i.castSucc).1) (H₁ := σ.vertexH (x.orbit i.succ).1)
    σ.isNondegenerate harea (σ.contMDiff_hamiltonianVectorField_neg_vertexH _)
    (σ.contMDiff_hamiltonianVectorField_neg_vertexH _) contMDiff_const
    ((σ.contMDiff_flowLineHamiltonian _).of_le (by simp)) hK₀ hK₁ (x.contMDiff_cylinderMap i)
    (fun z ↦ x.cylinderMap_add_one i z.1 z.2) (fun _ ↦ rfl)
    (x.integrableOn_floerEnergyDensity_cylinderMap hω.isClosed i)
    (σ.integrableOn_hamiltonianCurvature_flowLineHamiltonian _
      ((x.contMDiff_cylinderMap i).of_le (by simp))) (x.tendsto_cylinderMap_atBot i)
    (x.tendsto_cylinderMap_atTop i) (x.tendstoLoopC1_cylinderMap_atBot hω i)
    (x.tendstoLoopC1_cylinderMap_atTop hω i) (x.orbit i.castSucc).2.2
  -- The disc class at the positive end is the transported one, with the spheres added.
  have hsucc := DiscCappedOrbit.action_vadd (σ.contMDiff_hamiltonianVectorField_neg_vertexH _) hσ
    hdσ harea (x.orbit i.succ).2.1
    (-∑ᶠ (v) (hv : v ∉ range x.domain.cylinders) (_ : x.domain.attachedIndex v = i),
      sphericalClass (x.sphereMap hv))
    (DiscClass.transportCylinder (x.continuous_cylinderMap i)
      (fun s ↦ (x.cylinderMap_one i s).symm) (x.tendsto_cylinderMap_atBot i)
      (x.tendsto_cylinderMap_atTop i) (x.orbit i.castSucc).2.2)
  rw [← x.snd_snd_orbit_succ, AddSubgroup.coe_neg, map_neg] at hsucc
  simp only [Sigma.eta] at key hsucc
  rw [cylinderEnergy_def, key]
  linarith

/-- **The energy identity of a trajectory.** On a closed manifold with a closed two-form `ω`, let
`area` be a homomorphism on `H₂(M; ℤ)` which is the integral of `ω` on spherical classes
(`harea`), and `a` the action `DiscCappedOrbit.action` of the capped orbits of the Hamiltonians of
the vertices of `σ`. Then the energy of a trajectory `x` of type `(σ, p, q)` is

`E(x) = a q - a p - ∑ i, ∫ R_i(u_i)`,

where `R_i` is Tau Ceti's curvature `TauCeti.SmoothTwoForm.hamiltonianCurvature` of the
perturbation `K = -H_{ℓ i s} dt` of the cylinder `i`, that is `-∂ₛ(H_{ℓ i s})`, integrated along
the map `u_i` of the cylinder over `ℝ × [0, 1]`; so the last term is `+ ∑ i, ∫ ∂ₛ(H_{ℓ i s})(u_i)`.
The energies of the spheres cancel the areas of the spheres in the disc classes along the
chain. -/
theorem energy_eq_action_sub_action_sub_sum_integral :
    x.energy =
      DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH _) hσ hdσ harea q -
        DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH _) hσ hdσ harea p -
        ∑ i, ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ω.hamiltonianCurvature (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (x.flowLine i)) z (x.cylinderMap i z) := by
  set A : (Σ v : Fin (n + 1), DiscCappedOrbit ω (σ.vertexH v)) → ℝ := fun o ↦
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH o.1) hσ hdσ harea o.2
    with hA
  have hq : DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH _) hσ hdσ
      harea q = A (x.orbit 0) := by
    rw [x.orbit_zero]
  have hp : DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH _) hσ hdσ
      harea p = A (x.orbit (Fin.last _)) := by
    rw [x.orbit_last]
  -- The actions telescope along the chain.
  have htel : ∑ i : Fin (x.domain.length + 1), (A (x.orbit i.castSucc) - A (x.orbit i.succ)) =
      A (x.orbit 0) - A (x.orbit (Fin.last _)) := by
    have h₁ := Fin.sum_univ_castSucc fun j ↦ A (x.orbit j)
    have h₂ := Fin.sum_univ_succ fun j ↦ A (x.orbit j)
    rw [Finset.sum_sub_distrib]
    linarith
  -- The areas of the spheres attached to the cylinders are the energies of the spheres.
  have hsph : ∑ i : Fin (x.domain.length + 1),
      area ↑(∑ᶠ (v) (hv : v ∉ range x.domain.cylinders) (_ : x.domain.attachedIndex v = i),
        sphericalClass (x.sphereMap hv)) =
      ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders), x.sphereEnergy hv := by
    simp only [finsum_eq_sum_of_fintype, finsum_eq_dif, x.sphereEnergy_eq_area hσ hdσ harea]
    simp only [← AddSubgroup.subtype_apply, ← AddMonoidHom.comp_apply, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∉ range x.domain.cylinders
    · simp only [hv, apply_dite, map_zero]
      simp
    · simp only [dite_eq_right hv, map_zero, Finset.sum_const_zero]
  rw [hq, hp, ← htel, energy_def,
    Finset.sum_congr rfl fun i _ ↦ x.cylinderEnergy_eq_action_sub_action_sub_area hσ hdσ harea i,
    ← hsph]
  simp only [Finset.sum_sub_distrib, hA]
  ring

/-- **The energy bound.** On a closed manifold with a closed two-form `ω`, the energy of a
trajectory `x` of type `(σ, p, q)` is at most `a q - a p + σ.variation`, where `a` is the action
`DiscCappedOrbit.action`, for a homomorphism `area` on `H₂(M; ℤ)` which is the integral of `ω` on
spherical classes. -/
theorem energy_le_action_sub_action_add_variation :
    x.energy ≤
      DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH _) hσ hdσ harea q -
        DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH _) hσ hdσ harea p +
        σ.variation := by
  rw [x.energy_eq_action_sub_action_sub_sum_integral hσ hdσ harea]
  linarith [neg_le_of_abs_le x.abs_sum_setIntegral_hamiltonianCurvature_le_variation]

end Identity

end Trajectory

end SymplecticGeometry.Floer

end
