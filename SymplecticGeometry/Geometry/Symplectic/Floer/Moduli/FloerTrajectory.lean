/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.PreTrajectory
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Isotropy
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import SymplecticGeometry.CategoryTheory.IsoClasses
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.LoopCappedOrbit
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Trans
import SymplecticGeometry.CategoryTheory.Conj
import SymplecticGeometry.CategoryTheory.InducedCategory

/-!
# Floer trajectories

A Floer trajectory `SymplecticGeometry.Floer.Trajectory σ γx γy β`, for a family `σ` of Floer data
over the `n`-simplex, periodic solutions `γx` at the vertex `0` and `γy` at the vertex `n`, of any
classes of loops, and a class of cylinders `β` from the loop of `γy` to the loop of `γx`, is a
domain `SymplecticGeometry.Floer.TrajectoryDomain` together with a flow line on the simplex for
each cylinder, periodic solutions `γy = γ 0, …, γ (k + 1) = γx` at the ends of the cylinders, and a
continuous map `u` on the punctured domain. On the cylinder `i`, read in the coordinates `(s, t)`
through `SymplecticGeometry.Floer.TrajectoryDomain.cylinderPoint`, the map `u` is smooth, solves
the Floer equation for the data of `σ` at the point `ℓ i s` of its flow line (Tau Ceti's
`TauCeti.SmoothTwoForm.floerOperator`), and converges to the loops of `γ i` and `γ (i + 1)` at its
two ends. On the other components it is a smooth pseudoholomorphic sphere (Tau Ceti's
`TauCeti.IsPseudoholomorphic`) for the almost complex structure at the point of attachment. The
classes of cylinders of the cylinders, concatenated along the chain, with the spherical classes
`SymplecticGeometry.sphericalClass` of the spheres added, give `β`.

A trajectory is a pre-trajectory `SymplecticGeometry.Floer.PreTrajectory σ γx γy β` that satisfies
the two equations, and `SymplecticGeometry.Floer.Trajectory` extends that structure. The maps of
the cylinders and spheres, the map `w`, the loops over the punctures and the isomorphisms, which
do not use the equations, are those of the underlying pre-trajectory, in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.PreTrajectory`, and so are its
trivial components (`SymplecticGeometry.Floer.PreTrajectory.IsTrivialComponent`), in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.TrivialComponent`. The extension
`SymplecticGeometry.Floer.PreTrajectory.normalizationMap` of `w` to the normalization of the domain,
whose isotropy group defines stability, and the symmetries of a trivial cylinder are in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Isotropy`.

## Main definitions

* `SymplecticGeometry.Floer.Trajectory`: the Floer trajectories of type `(σ, γx, γy, β)`.
* The groupoid of trajectories of type `(σ, γx, γy, β)`, the full subgroupoid of that of
  pre-trajectories, Mathlib's `CategoryTheory.InducedCategory` along `toPreTrajectory`: an
  arrow `e` wraps an isomorphism `e.hom` (a `SymplecticGeometry.Floer.PreTrajectory.Iso`) of the
  underlying pre-trajectories. Its identities, composites and inverses are those of
  pre-trajectories (`SymplecticGeometry.Floer.Trajectory.id_hom`, `comp_hom`, `inv_hom`), and
  an arrow is determined by its isomorphism of domains
  (`SymplecticGeometry.Floer.Trajectory.hom_ext`).
* `SymplecticGeometry.Floer.Trajectory.IsStable`: stability of a trajectory, the finiteness of Tau
  Ceti's isotropy group `TauCeti.NodalGluing.AuxiliaryAut.isotropy` of its map `w`.
* `SymplecticGeometry.Floer.Trajectory.autMulEquivIsotropy`: the automorphism group of a
  trajectory in the groupoid is that isotropy group, since it is the automorphism group of the
  underlying pre-trajectory (`SymplecticGeometry.Floer.PreTrajectory.autMulEquivIsotropy`).
* `SymplecticGeometry.Floer.trajectoryModuli`: the isomorphism classes of stable trajectories,
  an abbreviation for `CategoryTheory.ObjectProperty.IsoClasses`, whose API (`mk`, `ind`,
  `lift`, `mk_eq_mk_iff`) it uses.
* `SymplecticGeometry.Floer.cappedTrajectoryModuli`: the moduli space with capped ends `(σ, p, q)`,
  for solutions `p = (x, x̄)` and `q = (y, ȳ)` of one class `c` of loops capped from its reference
  loop (`SymplecticGeometry.Floer.LoopCappedOrbit`): the space `trajectoryModuli σ x y β` with
  `ȳ.trans β = x̄` (`SymplecticGeometry.Floer.cappedTrajectoryModuli_eq`). It depends only on
  `(σ, x, y, β)`, so it does not change when a torus class of `c` acts on both ends
  (`SymplecticGeometry.Floer.cappedTrajectoryModuli_vadd`), nor under a change of reference loops
  applied to both ends (`SymplecticGeometry.Floer.cappedTrajectoryModuli_changeReference`).

## Main results

* `SymplecticGeometry.Floer.Trajectory.floerOperator_cylinderMap` and
  `SymplecticGeometry.Floer.Trajectory.isPseudoholomorphic_sphereMap`: the Floer equation on the
  cylinders and the holomorphic spheres, through the maps `PreTrajectory.cylinderMap` and
  `PreTrajectory.sphereMap`.
  `SymplecticGeometry.Floer.Trajectory.isComplexLinearMap_perturbedMFDeriv_cylinderMap` writes
  the equation on a cylinder as complex linearity of the perturbed derivative.
* `SymplecticGeometry.Floer.PreTrajectory.isotropy_normalizationMap_eq` and
  `SymplecticGeometry.Floer.Trajectory.isStable_iff_finite_isotropy`: the isotropy group, and so
  stability, does not depend on the value at the punctures.
* `SymplecticGeometry.Floer.Trajectory.isStable_iff_finite_aut`: a trajectory is stable exactly
  when it has finitely many automorphisms, the definition of stability in [Pardon2016],
  Definition 10.2.2.
* `SymplecticGeometry.Floer.Trajectory.isStable_iff_of_hom`: stability is invariant under
  isomorphism.
* `SymplecticGeometry.Floer.Trajectory.IsStable.two_lt_encard_specialPoints`: on a stable
  trajectory every trivial component carries more than two special points. With at most two,
  `PreTrajectory.IsTrivialComponent.infinite_isotropy_of_encard_specialPoints_le_two` gives
  infinitely many symmetries: on a trivial sphere `w` is constant, and on a trivial cylinder the
  dilations `z ↦ e^{2πc} z` preserve `w`
  (`SymplecticGeometry.Floer.PreTrajectory.IsTrivialComponent.normalizationMap_exp_mul`).
* `SymplecticGeometry.Floer.Trajectory.isStable_iff_forall_trivial`: the stability criterion, a
  trajectory is stable exactly when each of its trivial components carries three or more special
  points. The converse of the previous result is
  `SymplecticGeometry.Floer.Trajectory.isStable_of_forall_two_lt_encard_specialPoints`. It bounds
  the symmetries of each component that is not trivial by the lemmas on pre-trajectories
  `SymplecticGeometry.Floer.PreTrajectory.eq_one_of_normalizationMap_eq` for a cylinder and
  `PreTrajectory.finite_setOf_normalizationMap_eq_of_not_isTrivialComponent`
  for a sphere, applied to the underlying pre-trajectory.

## Implementation notes

The moduli space is the quotient of the stable objects of the groupoid by isomorphism
(`CategoryTheory.ObjectProperty.IsoClasses`), as the
moduli space of stable maps is (`SymplecticGeometry.StableMap`), and conjugation of automorphisms
along an isomorphism is Mathlib's `CategoryTheory.Iso.conjAut`.
The proof of `Trajectory.isStable_of_forall_two_lt_encard_specialPoints` follows that of Tau Ceti's
`TauCeti.IsPrestableMap.finite_isotropy_iff`, with the cylinders as a third kind of component.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public noncomputable section

open CategoryTheory Set TauCeti

namespace SymplecticGeometry.Floer

/-! ### Floer trajectories -/

section Trajectory

open Filter
open scoped Manifold Topology TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

/-- **A Floer trajectory** of type `(σ, γx, γy, β)`, for a family `σ = (J, H)` of Floer data over
the `n`-simplex, periodic solutions `γx` of the Hamiltonian at the vertex `0` and `γy` of the
Hamiltonian at the vertex `n`, and a class of cylinders `β` from the loop of `γy` to that of
`γx`: a pre-trajectory (`PreTrajectory`), with domain `D`, flow
lines `ℓ i` and map `u`, such that

* on the cylinder `i`, the map `(s, t) ↦ u (D.cylinderPoint i (s, t))` solves the Floer equation
  `∂ₛu + J_{ℓ i s}(u) (∂ₜu - X_{H_{ℓ i s, t}}(u)) = 0`, written as the vanishing of Tau Ceti's
  `TauCeti.SmoothTwoForm.floerOperator` with `Ks = 0` and `Kt = -H_{ℓ i s, t}`
  (`σ.flowLineHamiltonian (ℓ i)`): the field `X_{H_t}` of the library is
  `ω.hamiltonianVectorField (-H_t)`, the convention of `JHSimplex` and `DiscCappedOrbit`;
* on every component `v` that is not a cylinder, the map `z ↦ u (D.spherePoint _ z)` from the
  Riemann sphere is pseudoholomorphic for `J_{ℓ i s}`, where `i = D.attachedIndex v` is the
  cylinder to which `v` is attached and `s` the first coordinate of its point of attachment. -/
@[ext]
structure Trajectory (σ : JHSimplex ω n)
    (γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1)
    (γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1)
    (β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)) : Type 1
    extends PreTrajectory σ γx γy β where
  floerOperator_cylinder : ∀ i z, ω.floerOperator
    (fun z x ↦ (σ.J ((flowLine i).curve z.1)).toEndomorphism x)
    (fun _ _ ↦ 0)
    (σ.flowLineHamiltonian (flowLine i))
    (fun z ↦ u (domain.cylinderPoint i z)) z = 0
  isPseudoholomorphic_sphere : ∀ v (hv : v ∉ range domain.cylinders),
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (σ.J ((flowLine (domain.attachedIndex v)).curve
        (OnePoint.cylinderCoord (domain.attachmentPoint v)).1))
      fun z ↦ u (domain.spherePoint hv z)

namespace Trajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : Trajectory σ γx γy β)

/-! #### The equations, through the maps of the cylinders and of the spheres -/

/-- **The Floer equation on a cylinder.** The map of the cylinder `i` solves
`∂ₛu + J_{ℓ i s}(u) (∂ₜu - X_{H_{ℓ i s, t}}(u)) = 0`, for the field
`X_{H_t} = ω.hamiltonianVectorField (-H_t)`; the term `-H_{ℓ i s, t}` is
`σ.flowLineHamiltonian (ℓ i) (s, t)`. -/
theorem floerOperator_cylinderMap (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    ω.floerOperator
      (fun z y ↦ (σ.J ((x.flowLine i).curve z.1)).toEndomorphism y)
      (fun _ _ ↦ 0)
      (σ.flowLineHamiltonian (x.flowLine i))
      (x.cylinderMap i) z = 0 := by
  rw [PreTrajectory.cylinderMap_def]
  exact x.floerOperator_cylinder i z

/-- **The Floer equation on a cylinder, in complex-linear form.** At every point `z = (s, t)` the
perturbed derivative of the map `u` of the cylinder `i`, for the perturbation
`σ.flowLineHamiltonian (ℓ i) dt`, is complex linear for the structure `J_{ℓ i s}` at `u z`. -/
theorem isComplexLinearMap_perturbedMFDeriv_cylinderMap (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((σ.J ((x.flowLine i).curve z.1)).almostComplexStructureAt (x.cylinderMap i z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
        (x.cylinderMap i) z).toLinearMap :=
  (ω.floerOperator_toEndomorphism_eq_zero_iff (fun w ↦ σ.J ((x.flowLine i).curve w.1)) _ _
    (x.mdifferentiableAt_cylinderMap i z)).1 (x.floerOperator_cylinderMap i z)

/-- **The spheres are pseudoholomorphic.** The map of a component `v` that is not a cylinder is
pseudoholomorphic for `J` at the point `ℓ i s`, for the cylinder `i` to which `v` is attached and
the first coordinate `s` of its point of attachment. -/
theorem isPseudoholomorphic_sphereMap {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (σ.J ((x.flowLine (x.domain.attachedIndex v)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1)) (x.sphereMap hv) := by
  rw [PreTrajectory.sphereMap_def, ContinuousMap.coe_mk]
  exact x.isPseudoholomorphic_sphere v hv

/-! #### The groupoid of trajectories -/

section Groupoid

/-- **The groupoid of Floer trajectories** of type `(σ, γx, γy, β)`, the full subgroupoid of the
groupoid of pre-trajectories, as Mathlib's `InducedCategory` along `toPreTrajectory`: an arrow
`e : x ⟶ y` is an isomorphism `e.hom : x.toPreTrajectory ⟶ y.toPreTrajectory` of the underlying
pre-trajectories, with their identities, composites and inverses (`id_hom`, `comp_hom` and
`inv_hom`); an arrow is determined by its isomorphism of domains (`hom_ext`). -/
instance : Groupoid.{0} (Trajectory σ γx γy β) :=
  inferInstanceAs (Groupoid (InducedCategory (PreTrajectory σ γx γy β) toPreTrajectory))

/-- The isomorphism of pre-trajectories of the identity of a trajectory is the identity. -/
@[simp]
theorem id_hom : InducedCategory.Hom.hom (𝟙 x) = 𝟙 x.toPreTrajectory :=
  (rfl)

variable {x} {y z : Trajectory σ γx γy β}

/-- The isomorphism of pre-trajectories of a composite of arrows of trajectories is the composite
of their isomorphisms. -/
@[simp]
theorem comp_hom (e : x ⟶ y) (e' : y ⟶ z) : (e ≫ e').hom = e.hom ≫ e'.hom :=
  (rfl)

/-- The isomorphism of pre-trajectories of the inverse of an arrow of trajectories is the inverse
of its isomorphism. -/
@[simp]
theorem inv_hom (e : x ⟶ y) : (inv e).hom = inv e.hom :=
  InducedCategory.hom_inv (F := toPreTrajectory) e

/-- Two arrows of trajectories are equal when they act in the same way on the domains. -/
@[ext]
theorem hom_ext {e e' : x ⟶ y}
    (h : PreTrajectory.Iso.domainIso e.hom = PreTrajectory.Iso.domainIso e'.hom) : e = e' :=
  InducedCategory.hom_ext (PreTrajectory.hom_ext h)

end Groupoid

/-! #### Stability -/

open scoped ContDiff

/-- **A stable trajectory**: the isotropy group of its map `w`, Tau Ceti's
`NodalGluing.AuxiliaryAut.isotropy` for the automorphisms of the domain that fix `x⁻` and `x⁺`, is
finite. The map `w` is defined on the punctured domain only; it is extended to the normalization of
the domain by an arbitrary value `y₀` at the other points (`PreTrajectory.normalizationMap`). The
isotropy group does not depend on `y₀` (`PreTrajectory.isotropy_normalizationMap_eq`), so one value
suffices (`isStable_iff_finite_isotropy`), and stability is the finiteness of the group of
automorphisms of the trajectory (`isStable_iff_finite_aut`). -/
def IsStable : Prop :=
  ∀ y₀, Finite (NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
    (x.normalizationMap y₀))

theorem isStable_def : x.IsStable ↔ ∀ y₀,
    Finite (NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.normalizationMap y₀)) :=
  .rfl

/-- A trajectory is stable exactly when the isotropy group of its map `w`, extended to the
normalization by any one value `y₀`, is finite. -/
theorem isStable_iff_finite_isotropy (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) :
    x.IsStable ↔
      Finite (NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
        (x.normalizationMap y₀)) := by
  rw [isStable_def]
  refine ⟨fun h ↦ h y₀, fun h y₁ ↦ ?_⟩
  rwa [x.isotropy_normalizationMap_eq y₁ y₀]

/-- **The automorphisms of a trajectory are its isotropy group**: an automorphism of a
trajectory is an automorphism of the underlying pre-trajectory, since the groupoid of trajectories
is a full subgroupoid of that of pre-trajectories, and so is its automorphism of the domain, which
lies in the isotropy group of the map `w` extended to the normalization by any value `y₀`
(`PreTrajectory.autMulEquivIsotropy`). -/
def autMulEquivIsotropy (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) :
    Aut x ≃* NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.normalizationMap y₀) :=
  ((fullyFaithfulInducedFunctor toPreTrajectory).autMulEquivOfFullyFaithful x).trans
    (x.toPreTrajectory.autMulEquivIsotropy y₀)

/-- The isotropy element of an automorphism of a trajectory is its automorphism of the domain. -/
@[simp]
theorem coe_autMulEquivIsotropy_apply (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (g : Aut x) :
    (x.autMulEquivIsotropy y₀ g : x.domain.toTreeCurve.Iso x.domain.toTreeCurve) =
      PreTrajectory.Iso.domainIso g.asIso.hom.hom := by
  rw [autMulEquivIsotropy, MulEquiv.trans_apply, PreTrajectory.coe_autMulEquivIsotropy_apply,
    Functor.FullyFaithful.autMulEquivOfFullyFaithful_apply_asIso_hom, inducedFunctor_map]

/-- The automorphism of a trajectory given by an isotropy element acts on the domain by that
element. -/
@[simp]
theorem domainIso_autMulEquivIsotropy_symm_apply_hom
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (g : NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.normalizationMap y₀)) :
    PreTrajectory.Iso.domainIso ((x.autMulEquivIsotropy y₀).symm g).asIso.hom.hom = g := by
  rw [← coe_autMulEquivIsotropy_apply, MulEquiv.apply_symm_apply]

/-- **Stability is finiteness of automorphisms.** A trajectory is stable exactly when it has
finitely many automorphisms. -/
theorem isStable_iff_finite_aut : x.IsStable ↔ Finite (Aut x) := by
  rw [x.isStable_iff_finite_isotropy
    (x.map ⟨_, x.domain.mk_coe_mem_punctured (x.domain.cylinders 0) one_ne_zero⟩)]
  exact (x.autMulEquivIsotropy _).toEquiv.finite_iff.symm

/-- **Stability is invariant under isomorphism.** -/
theorem isStable_iff_of_hom {y : Trajectory σ γx γy β} (e : x ⟶ y) : x.IsStable ↔ y.IsStable := by
  rw [isStable_iff_finite_aut, isStable_iff_finite_aut, (asIso e).finite_aut_iff]

/-- A trajectory isomorphic to a stable one is stable. -/
theorem IsStable.of_iso {y : Trajectory σ γx γy β} (hx : x.IsStable) (e : x ⟶ y) : y.IsStable :=
  (x.isStable_iff_of_hom e).1 hx

/-! #### Trivial components -/

/-- **On a stable trajectory, every trivial component carries three or more special points.** If
the trajectory is stable, each component of its domain on which its data are trivial
(`IsTrivialComponent`), sphere or cylinder, has more than two special points: with at most two,
`PreTrajectory.IsTrivialComponent.infinite_isotropy_of_encard_specialPoints_le_two` would give
infinitely many symmetries preserving `w`, whether the component is a sphere (where `w` is
constant) or a cylinder (where the dilations preserve `w`). -/
theorem IsStable.two_lt_encard_specialPoints (hx : x.IsStable) {v : x.domain.V}
    (hv : x.IsTrivialComponent v) :
    2 < (x.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard := by
  let y₀ := x.map ⟨_, x.domain.mk_coe_mem_punctured (x.domain.cylinders 0) one_ne_zero⟩
  have : Finite (NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.normalizationMap y₀)) := hx y₀
  exact lt_of_not_ge fun hs ↦
    not_finite_iff_infinite.2 (hv.infinite_isotropy_of_encard_specialPoints_le_two y₀ hs) this

/-- **A trajectory whose trivial components carry three or more special points is stable.** If
every component of the domain on which the data of the trajectory are trivial
(`IsTrivialComponent`) has more than two special points, the isotropy group of `w` is finite. On
each component only finitely many diffeomorphisms fixing the special points preserve `w`
(`PreTrajectory.finite_setOf_normalizationMap_eq`, since the map of each sphere is
pseudoholomorphic by `isPseudoholomorphic_sphereMap`), and Tau Ceti's
`NodalGluing.AuxiliaryAut.finite_isotropy_of_forall_finite_setOf` assembles them. -/
theorem isStable_of_forall_two_lt_encard_specialPoints [I.Boundaryless]
    (h : ∀ v, x.IsTrivialComponent v →
      2 < (x.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard) :
    x.IsStable := fun y₀ ↦
  NodalGluing.AuxiliaryAut.finite_isotropy_of_forall_finite_setOf fun v ↦
    x.toPreTrajectory.finite_setOf_normalizationMap_eq y₀ (h v) fun hv ↦
      ⟨_, x.isPseudoholomorphic_sphereMap hv⟩

/-- **The stability criterion for Floer trajectories.** A trajectory is stable exactly when every
component of its domain on which its data are trivial (`IsTrivialComponent`: a sphere on which
`u` is constant, or a cylinder whose flow line is constant and whose map does not depend on `s`)
carries three or more special points, the nodes on it and the marks `x⁻`, `x⁺` that lie on it.

Milestone: *Gromov topology on the space of Floer trajectories* (`96N76`, `4YYDM@2`), the
criterion for stability. -/
theorem isStable_iff_forall_trivial [I.Boundaryless] : x.IsStable ↔ ∀ v, x.IsTrivialComponent v →
    2 < (x.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard :=
  ⟨fun hx _ hv ↦ IsStable.two_lt_encard_specialPoints x hx hv,
    x.isStable_of_forall_two_lt_encard_specialPoints⟩

end Trajectory

/-! #### The moduli space of trajectories -/

/-- **The moduli space of Floer trajectories** of type `(σ, γx, γy, β)`: the isomorphism classes of
stable trajectories, the quotient of the stable trajectories by isomorphism in the groupoid of
trajectories (`CategoryTheory.ObjectProperty.IsoClasses` of `Trajectory.IsStable`), with the API
of that construction. It lives in `Type 1`, since a trajectory carries the types of components
and nodes of its domain.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the
stable trajectories of type `(σ, x, y, β)` up to isomorphism, as a set without its Gromov
topology. -/
abbrev trajectoryModuli (σ : JHSimplex ω n)
    (γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1)
    (γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1)
    (β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)) : Type 1 :=
  ObjectProperty.IsoClasses (Trajectory.IsStable : ObjectProperty (Trajectory σ γx γy β))

/-! #### The moduli space with capped ends -/

section Capped

variable {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

/-- **The moduli space of Floer trajectories with capped ends** `(σ, p, q)`, for reference loops
`R`, a class `c` of loops and solutions `p = (x, x̄)` at the vertex `0` and `q = (y, ȳ)` at the
vertex `n` of `σ`, both of the class `c` and capped from its reference loop `R.point c`: the
moduli space `trajectoryModuli σ x y β` of the one class of cylinders `β` from the loop of `y` to
that of `x` with `ȳ.trans β = x̄`, namely `β = ȳ.symm.trans x̄`
(`SymplecticGeometry.Floer.cappedTrajectoryModuli_eq`).

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the moduli
spaces of type `(σ, p, q)`, as sets without their Gromov topology. -/
abbrev cappedTrajectoryModuli (σ : JHSimplex ω n) (p : LoopCappedOrbit R (σ.vertexH 0) c)
    (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c) : Type 1 :=
  trajectoryModuli σ p.fst.val q.fst.val (q.snd.symm.trans p.snd)

/-- The moduli space with capped ends `(σ, p, q)` is the moduli space of type `(σ, x, y, β)` for
every class `β` of cylinders from the loop of `y` to that of `x` with `ȳ.trans β = x̄`, where
`p = (x, x̄)` and `q = (y, ȳ)`. -/
theorem cappedTrajectoryModuli_eq (σ : JHSimplex ω n) (p : LoopCappedOrbit R (σ.vertexH 0) c)
    (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c)
    {β : CylinderClass (periodicSolutionLoop q.fst.val) (periodicSolutionLoop p.fst.val)}
    (hβ : q.snd.trans β = p.snd) :
    cappedTrajectoryModuli σ p q = trajectoryModuli σ p.fst.val q.fst.val β := by
  rw [cappedTrajectoryModuli, ← hβ, CylinderClass.symm_trans_trans]

/-- **The moduli space with capped ends is invariant under the torus classes**: a torus class `h`
of `c`, acting on both ends, does not change it. -/
theorem cappedTrajectoryModuli_vadd (σ : JHSimplex ω n) (h : torusClasses c)
    (p : LoopCappedOrbit R (σ.vertexH 0) c) (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c) :
    cappedTrajectoryModuli σ (h +ᵥ p) (h +ᵥ q) = cappedTrajectoryModuli σ p q := by
  rw [cappedTrajectoryModuli, LoopCappedOrbit.vadd_snd, LoopCappedOrbit.vadd_snd,
    CylinderClass.vadd_symm_trans_vadd]

/-- **The moduli space with capped ends does not depend on the reference loops**: the change of
reference loops `LoopCappedOrbit.changeReference δ` from `R` to `R'`, applied to both ends, does
not change it. -/
theorem cappedTrajectoryModuli_changeReference {R' : ReferenceLoops I ω} (σ : JHSimplex ω n)
    (δ : CylinderClass (R'.point c) (R.point c)) (p : LoopCappedOrbit R (σ.vertexH 0) c)
    (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c) :
    cappedTrajectoryModuli σ (LoopCappedOrbit.changeReference δ p)
      (LoopCappedOrbit.changeReference δ q) = cappedTrajectoryModuli σ p q := by
  rw [cappedTrajectoryModuli, LoopCappedOrbit.changeReference_apply,
    LoopCappedOrbit.changeReference_apply, CylinderClass.trans_symm_trans_trans]

end Capped

end Trajectory

end SymplecticGeometry.Floer

end
