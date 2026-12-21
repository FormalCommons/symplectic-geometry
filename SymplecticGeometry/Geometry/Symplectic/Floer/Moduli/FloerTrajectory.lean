/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Orbit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Iso
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Dynamics.Flow.Translation
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Dilation
import SymplecticGeometry.Topology.MapClusterPt
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import Mathlib.CategoryTheory.IsomorphismClasses
import SymplecticGeometry.CategoryTheory.Conj
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid

/-!
# Floer trajectories

A Floer trajectory `SymplecticGeometry.Floer.Trajectory σ p q`, for a family `σ` of Floer data
over the `n`-simplex and capped orbits `p` at the vertex `0` and `q` at the vertex `n`, is a
domain `SymplecticGeometry.Floer.TrajectoryDomain` together with a flow line on the simplex for
each cylinder, capped orbits `q = γ 0, …, γ (k + 1) = p` at the ends of the cylinders, and a
continuous map `u` on the punctured domain. On the cylinder `i`, read in the coordinates `(s, t)`
through `SymplecticGeometry.Floer.TrajectoryDomain.cylinderPoint`, the map `u` is smooth, solves
the Floer equation for the data of `σ` at the point `ℓ i s` of its flow line (Tau Ceti's
`TauCeti.SmoothTwoForm.floerOperator`), and converges to the loops of `γ i` and `γ (i + 1)` at its
two ends. On the other components it is a smooth pseudoholomorphic sphere (Tau Ceti's
`TauCeti.IsPseudoholomorphic`) for the almost complex structure at the point of attachment. The
disc classes are glued along the chain by `SymplecticGeometry.Floer.DiscClass.transportCylinder`
and the spherical classes `SymplecticGeometry.sphericalClass` of the attached spheres.

## Main definitions

* `SymplecticGeometry.Floer.Trajectory`: the Floer trajectories of type `(σ, p, q)`.
* `SymplecticGeometry.Floer.Trajectory.cylinderMap` and
  `SymplecticGeometry.Floer.Trajectory.sphereMap`: the maps of a trajectory on its cylinders, in
  the coordinates `(s, t)`, and on its spheres.
* `SymplecticGeometry.Floer.Trajectory.attachedSphereClass`: the sum of the spherical classes of
  the spheres attached to a cylinder.
* `SymplecticGeometry.Floer.Trajectory.map`: the map `w = (u, t, ℓ(s))` of a trajectory, from its
  punctured domain to `M × S¹ × Δⁿ`.
* `SymplecticGeometry.Floer.Trajectory.punctureLoop`: the loop `t ↦ (γ_j(t), t, e_{v_j})` in
  `M × S¹ × Δⁿ` over the puncture `j`, from the orbit of `γ j` and the vertex of its Hamiltonian.
* `SymplecticGeometry.Floer.Trajectory.Iso`: the isomorphisms of trajectories, isomorphisms of
  their domains as trees of spheres with two marks (`SymplecticGeometry.StableCurve.TreeCurve.Iso`,
  Tau Ceti's `TauCeti.NodalGluing.AuxiliaryIso`) that intertwine their maps `w`. They are the
  arrows of a `CategoryTheory.Groupoid` instance on the trajectories of type `(σ, p, q)`, whose
  identities, composites and inverses act on the domains by those of the isomorphisms of domains
  (`SymplecticGeometry.Floer.Trajectory.domainIso_id`,
  `SymplecticGeometry.Floer.Trajectory.domainIso_comp` and
  `SymplecticGeometry.Floer.Trajectory.domainIso_inv`).
* `SymplecticGeometry.Floer.Trajectory.Iso.cylinderShift`: the translation in `s` by which an
  isomorphism of trajectories acts on a cylinder.
* `SymplecticGeometry.Floer.Trajectory.normalizationMap`: the map `w` of a trajectory extended to
  the normalization of its domain by a value `y₀` at the points outside the punctured domain.
* `SymplecticGeometry.Floer.Trajectory.IsStable`: stability of a trajectory, the finiteness of Tau
  Ceti's isotropy group `TauCeti.NodalGluing.AuxiliaryAut.isotropy` of its map `w`.
* `SymplecticGeometry.Floer.Trajectory.autMulEquivIsotropy`: the automorphism group of a
  trajectory in the groupoid is that isotropy group.
* `SymplecticGeometry.Floer.Trajectory.IsTrivialComponent`: the components of the domain on which
  the data of a trajectory do not move: spheres on which `u` is constant, and cylinders whose flow
  line is constant and whose map is invariant under the translations in `s`.
* `SymplecticGeometry.Floer.trajectoryModuli`: the isomorphism classes of stable trajectories,
  with `SymplecticGeometry.Floer.trajectoryModuli.mk`,
  `SymplecticGeometry.Floer.trajectoryModuli.ind` and
  `SymplecticGeometry.Floer.trajectoryModuli.lift`.

## Main results

* `SymplecticGeometry.Floer.Trajectory.startVertex_flowLine_zero`,
  `SymplecticGeometry.Floer.Trajectory.startVertex_flowLine_succ` and
  `SymplecticGeometry.Floer.Trajectory.endVertex_flowLine_last`: the flow lines of a trajectory
  run from the vertex `n` to the vertex `0`, each starting where the one before ends.
* `SymplecticGeometry.Floer.Trajectory.floerOperator_cylinderMap`,
  `SymplecticGeometry.Floer.Trajectory.isPseudoholomorphic_sphereMap` and
  `SymplecticGeometry.Floer.Trajectory.snd_snd_orbit_succ`: the Floer equation on the cylinders,
  the holomorphic spheres, and the disc classes along the chain, through these maps.
  `SymplecticGeometry.Floer.Trajectory.isComplexLinearMap_perturbedMFDeriv_cylinderMap` writes
  the equation on a cylinder as complex linearity of the perturbed derivative.
* `SymplecticGeometry.Floer.Trajectory.continuous_map`: the map `w` is continuous.
* `SymplecticGeometry.Floer.Trajectory.mapClusterPt_map_cylinderPoint_atBot_iff` and
  `SymplecticGeometry.Floer.Trajectory.mapClusterPt_map_cylinderPoint_atTop_iff`: for Hausdorff
  `M`, the cluster points of `w` at the negative and positive ends of the cylinder `i` are the
  points of the loops over the punctures `i` and `i + 1`. Along `atBot ×ˢ 𝓝 t` and
  `atTop ×ˢ 𝓝 t` the map `w` converges to the point at `t` of these loops
  (`SymplecticGeometry.Floer.Trajectory.tendsto_map_cylinderPoint_atBot` and
  `SymplecticGeometry.Floer.Trajectory.tendsto_map_cylinderPoint_atTop`).
* `SymplecticGeometry.Floer.Trajectory.Iso.puncturedHomeomorph_cylinderPoint`,
  `SymplecticGeometry.Floer.Trajectory.Iso.cylinderShift_vadd_flowLine` and
  `SymplecticGeometry.Floer.Trajectory.Iso.cylinderMap_add_cylinderShift`: on each cylinder an
  isomorphism of trajectories is a translation `(s, t) ↦ (s + a, t)`, without rotation in `t`
  (`SymplecticGeometry.Floer.Trajectory.Iso.snd_cylinderCoord_cylinderScaling`), and it carries
  the flow line and the map of the cylinder along. Identities, inverses and composites
  translate by `0`, by the negative and by the sum
  (`SymplecticGeometry.Floer.Trajectory.Iso.cylinderShift_id`,
  `SymplecticGeometry.Floer.Trajectory.Iso.cylinderShift_inv` and
  `SymplecticGeometry.Floer.Trajectory.Iso.cylinderShift_comp`).
* `SymplecticGeometry.Floer.Trajectory.isotropy_normalizationMap_eq` and
  `SymplecticGeometry.Floer.Trajectory.isStable_iff_finite_isotropy`: the isotropy group, and so
  stability, does not depend on the value at the punctures.
* `SymplecticGeometry.Floer.Trajectory.isStable_iff_finite_aut`: a trajectory is stable exactly
  when it has finitely many automorphisms, the definition of stability in [Pardon2016],
  Definition 10.2.2.
* `SymplecticGeometry.Floer.Trajectory.Iso.isStable_iff`: stability is invariant under
  isomorphism.
* `SymplecticGeometry.Floer.trajectoryModuli.mk_eq_mk_iff`: two stable trajectories have the same
  class exactly when they are isomorphic.
* `SymplecticGeometry.Floer.Trajectory.isTrivialComponent_cylinders_of_cylinderMap_add`: a
  cylinder whose map and flow line are preserved by a nonzero translation in `s` is trivial; on a
  trivial cylinder `w` is invariant under every such translation
  (`SymplecticGeometry.Floer.Trajectory.IsTrivialComponent.map_cylinderPoint_add`).
* `SymplecticGeometry.Floer.Trajectory.isTrivialComponent_of_injOn`: a component on which `w`
  takes values in a set where the coordinate `t` of the circle is injective is trivial.
* `SymplecticGeometry.Floer.Trajectory.exists_apply_coe_eq_exp_mul_of_normalizationMap_eq` and
  `SymplecticGeometry.Floer.Trajectory.eq_one_of_normalizationMap_eq`: a diffeomorphism of a
  cylinder that fixes its special points and preserves `w` is a translation in `s`, and it is the
  identity unless the cylinder is trivial.
* `SymplecticGeometry.Floer.Trajectory.IsStable.two_lt_encard_specialPoints`: on a stable
  trajectory every trivial component carries more than two special points. On a trivial cylinder
  the dilations `z ↦ e^{2πc} z` preserve `w`
  (`SymplecticGeometry.Floer.Trajectory.IsTrivialComponent.normalizationMap_exp_mul`), so with
  only the special points `0` and `∞` they would give infinitely many symmetries
  (`IsTrivialComponent.infinite_isotropy_of_encard_specialPoints_le_two`).
* `SymplecticGeometry.Floer.Trajectory.isStable_iff_forall_trivial`: the stability criterion, a
  trajectory is stable exactly when each of its trivial components carries three or more special
  points. The converse of the previous result is
  `SymplecticGeometry.Floer.Trajectory.isStable_of_forall_two_lt_encard_specialPoints`; on a sphere
  where `u` is not constant it uses
  `SymplecticGeometry.Floer.Trajectory.finite_setOf_normalizationMap_eq_of_not_isTrivialComponent`.

## Implementation notes

The moduli space is the quotient by `CategoryTheory.isIsomorphicSetoid` of the groupoid, as the
moduli space of stable maps is (`SymplecticGeometry.StableMap`), and conjugation of automorphisms
along an isomorphism is Mathlib's `CategoryTheory.Iso.conjAut`. The proof of
`SymplecticGeometry.Floer.Trajectory.autMulEquivIsotropy` follows that of Tau Ceti's
`TauCeti.NodalGluing.AuxiliaryMarkedCurve.autMulEquivIsotropy`. The proof of
`Trajectory.IsTrivialComponent.infinite_isotropy_of_encard_specialPoints_le_two`
adapts that of Tau Ceti's `Diffeomorph.infinite_fixingSubgroup_of_encard_le_two` to the dilations
fixing `0` and `∞`, and its injectivity step adapts Tau Ceti's private
`TauCeti.NodalGluing.AuxiliaryAut.injective_ofComponent_isotropy`, which proves
`TauCeti.NodalGluing.AuxiliaryAut.infinite_isotropy_of_infinite_fixingSubgroup`, to a map that is
not constant on the component.
The proof of `Trajectory.isStable_of_forall_two_lt_encard_specialPoints` follows that of Tau Ceti's
`TauCeti.IsPrestableMap.finite_isotropy_iff`, with the cylinders as a third kind of component, and
that of `Trajectory.finite_setOf_normalizationMap_eq_of_not_isTrivialComponent` is its step for a
component on which the map is not constant.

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

/-- **A Floer trajectory** of type `(σ, p, q)`, for a family `σ = (J, H)` of Floer data over the
`n`-simplex, a capped orbit `p` of the Hamiltonian at the vertex `0` and a capped orbit `q` of
the Hamiltonian at the vertex `n`. It consists of

* a domain `D = domain`, whose cylinders `D.cylinders i`, `i ≤ k := D.length`, carry the
  coordinates `(s, t)` of `TrajectoryDomain.cylinderPoint`;
* a flow line `ℓ i = flowLine i` on the simplex for each cylinder, possibly constant at a vertex;
* capped orbits `γ 0, …, γ (k + 1)`, `γ j = orbit j`, each recorded with the vertex of the
  Hamiltonian whose orbit it is: `γ 0` is `q` at the vertex `n`, `γ (k + 1)` is `p` at the vertex
  `0`, and the vertices of `γ i` and `γ (i + 1)` are the start and end vertices of `ℓ i`, so that
  the flow lines run from the vertex `n` to the vertex `0` (`startVertex_flowLine_zero`,
  `startVertex_flowLine_succ`, `endVertex_flowLine_last`);
* a continuous map `u` to `M` on the punctured domain `D.punctured`;

such that

* on the cylinder `i`, the map `(s, t) ↦ u (D.cylinderPoint i (s, t))` is smooth and solves the
  Floer equation `∂ₛu + J_{ℓ i s}(u) (∂ₜu - X_{H_{ℓ i s, t}}(u)) = 0`, written as the vanishing of
  Tau Ceti's `TauCeti.SmoothTwoForm.floerOperator` with `Ks = 0` and `Kt = -H_{ℓ i s, t}`
  (`σ.flowLineHamiltonian (ℓ i)`): the field `X_{H_t}` of the library is
  `ω.hamiltonianVectorField (-H_t)`, the convention of `JHSimplex` and `DiscCappedOrbit`;
* on every component `v` that is not a cylinder, the map `z ↦ u (D.spherePoint _ z)` from the
  Riemann sphere is smooth and pseudoholomorphic for `J_{ℓ i s}`, where `i = D.attachedIndex v` is
  the cylinder to which `v` is attached and `s` the first coordinate of its point of attachment;
* on the cylinder `i`, the loops `t ↦ u (D.cylinderPoint i (s, t))` converge, jointly in `t`, to
  the loop of the orbit of `γ i` as `s → -∞` and to that of `γ (i + 1)` as `s → +∞`;
* the disc class of `γ (i + 1)` is that of `γ i`, carried along the cylinder `i`
  (`DiscClass.transportCylinder`), with the spheres attached to the cylinder `i` added to the
  disc. A disc class `⟦(D, h)⟧` stands for `D - h`, and a spherical class `h` acts by
  `⟦(D, h')⟧ ↦ ⟦(D, h' + h)⟧`, so that adding spheres of total class `A` is the action of `-A`. -/
@[ext]
structure Trajectory (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
    (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))) : Type 1 where
  /-- The domain. -/
  domain : TrajectoryDomain
  /-- The flow line on the simplex of each cylinder. -/
  flowLine : Fin (domain.length + 1) → SimplexFlowLine n
  /-- The capped orbits at the ends of the cylinders, each with the vertex of its Hamiltonian. -/
  orbit : Fin (domain.length + 2) → Σ v : Fin (n + 1), DiscCappedOrbit ω (σ.vertexH v)
  orbit_zero : orbit 0 = ⟨Fin.last n, q⟩
  orbit_last : orbit (Fin.last _) = ⟨0, p⟩
  fst_orbit_castSucc : ∀ i, (orbit i.castSucc).1 = (flowLine i).startVertex
  fst_orbit_succ : ∀ i, (orbit i.succ).1 = (flowLine i).endVertex
  /-- The map on the punctured domain. -/
  u : domain.punctured → M
  continuous_u : Continuous u
  contMDiff_cylinder : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) fun z ↦ u (domain.cylinderPoint i z)
  floerOperator_cylinder : ∀ i z, ω.floerOperator
    (fun z x ↦ (σ.J ((flowLine i).curve z.1)).toEndomorphism x)
    (fun _ _ ↦ 0)
    (σ.flowLineHamiltonian (flowLine i))
    (fun z ↦ u (domain.cylinderPoint i z)) z = 0
  contMDiff_sphere : ∀ v (hv : v ∉ range domain.cylinders),
    ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) fun z ↦ u (domain.spherePoint hv z)
  isPseudoholomorphic_sphere : ∀ v (hv : v ∉ range domain.cylinders),
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (σ.J ((flowLine (domain.attachedIndex v)).curve
        (OnePoint.cylinderCoord (domain.attachmentPoint v)).1))
      fun z ↦ u (domain.spherePoint hv z)
  tendsto_atBot : ∀ i (t : unitInterval),
    Tendsto (fun z ↦ u (domain.cylinderPoint i z)) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (orbitLoop (orbit i.castSucc).2.1 t))
  tendsto_atTop : ∀ i (t : unitInterval),
    Tendsto (fun z ↦ u (domain.cylinderPoint i z)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (orbitLoop (orbit i.succ).2.1 t))
  discClass_succ : ∀ i, (orbit i.succ).2.2 =
    -(∑ᶠ (v) (hv : v ∉ range domain.cylinders) (_ : domain.attachedIndex v = i),
      sphericalClass ⟨fun z ↦ u (domain.spherePoint hv z),
        continuous_u.comp (domain.continuous_spherePoint hv)⟩) +ᵥ
      DiscClass.transportCylinder (continuous_u.comp (domain.continuous_cylinderPoint i))
        (fun s ↦ congrArg u (domain.cylinderPoint_one i s).symm)
        (tendsto_atBot i) (tendsto_atTop i) (orbit i.castSucc).2.2

namespace Trajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} (x : Trajectory σ p q)

/-! #### The flow lines run from the vertex `n` to the vertex `0` -/

/-- The flow line of the first cylinder starts at the vertex `n`. -/
theorem startVertex_flowLine_zero : (x.flowLine 0).startVertex = Fin.last n := by
  rw [← x.fst_orbit_castSucc, Fin.castSucc_zero, x.orbit_zero]

/-- The flow line of the last cylinder ends at the vertex `0`. -/
theorem endVertex_flowLine_last : (x.flowLine (Fin.last _)).endVertex = 0 := by
  rw [← x.fst_orbit_succ, Fin.succ_last, x.orbit_last]

/-- The flow line of each cylinder starts where the flow line of the cylinder before ends. -/
theorem startVertex_flowLine_succ (i : Fin x.domain.length) :
    (x.flowLine i.succ).startVertex = (x.flowLine i.castSucc).endVertex := by
  rw [← x.fst_orbit_castSucc, ← x.fst_orbit_succ, Fin.succ_castSucc]

/-! #### The maps of the cylinders -/

/-- **The map of the cylinder `i`** in its coordinates `(s, t)`: the value of `u` at the point
`TrajectoryDomain.cylinderPoint` of the cylinder with these coordinates. -/
def cylinderMap (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) : M :=
  x.u (x.domain.cylinderPoint i z)

theorem cylinderMap_def (i : Fin (x.domain.length + 1)) :
    x.cylinderMap i = fun z ↦ x.u (x.domain.cylinderPoint i z) :=
  (rfl)

theorem cylinderMap_apply (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    x.cylinderMap i z = x.u (x.domain.cylinderPoint i z) := by
  rw [cylinderMap_def]

/-- The map of a cylinder is `1`-periodic in `t`. -/
@[simp]
theorem cylinderMap_add_one (i : Fin (x.domain.length + 1)) (s t : ℝ) :
    x.cylinderMap i (s, t + 1) = x.cylinderMap i (s, t) := by
  rw [cylinderMap_apply, cylinderMap_apply, TrajectoryDomain.cylinderPoint_add_one]

/-- The map of a cylinder takes the same values at `(s, 1)` and `(s, 0)`. -/
@[simp]
theorem cylinderMap_one (i : Fin (x.domain.length + 1)) (s : ℝ) :
    x.cylinderMap i (s, 1) = x.cylinderMap i (s, 0) := by
  rw [cylinderMap_apply, cylinderMap_apply, TrajectoryDomain.cylinderPoint_one]

/-- The map of a cylinder is continuous. -/
@[fun_prop]
theorem continuous_cylinderMap (i : Fin (x.domain.length + 1)) :
    Continuous (x.cylinderMap i) := by
  rw [cylinderMap_def]
  exact x.continuous_u.comp (x.domain.continuous_cylinderPoint i)

/-- The map of a cylinder is smooth. -/
theorem contMDiff_cylinderMap (i : Fin (x.domain.length + 1)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (x.cylinderMap i) := by
  rw [cylinderMap_def]
  exact x.contMDiff_cylinder i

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
  rw [cylinderMap_def]
  exact x.floerOperator_cylinder i z

/-- The map of a cylinder is differentiable at every point. -/
theorem mdifferentiableAt_cylinderMap (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (x.cylinderMap i) z :=
  ((x.contMDiff_cylinderMap i).mdifferentiable (by simp)).mdifferentiableAt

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

/-- At `s → -∞` the map of the cylinder `i` converges, jointly in `t`, to the loop of the orbit
of `γ i`. -/
theorem tendsto_cylinderMap_atBot (i : Fin (x.domain.length + 1)) (t : unitInterval) :
    Tendsto (x.cylinderMap i) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x.orbit i.castSucc).2.1 t)) := by
  rw [cylinderMap_def]
  exact x.tendsto_atBot i t

/-- At `s → +∞` the map of the cylinder `i` converges, jointly in `t`, to the loop of the orbit
of `γ (i + 1)`. -/
theorem tendsto_cylinderMap_atTop (i : Fin (x.domain.length + 1)) (t : unitInterval) :
    Tendsto (x.cylinderMap i) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x.orbit i.succ).2.1 t)) := by
  rw [cylinderMap_def]
  exact x.tendsto_atTop i t

/-! #### The maps of the spheres -/

/-- **The map of a sphere**: on a component `v` that is not a cylinder, the continuous map
`z ↦ u (TrajectoryDomain.spherePoint _ z)` from the Riemann sphere. -/
def sphereMap {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) : C(OnePoint ℂ, M) :=
  ⟨fun z ↦ x.u (x.domain.spherePoint hv z),
    x.continuous_u.comp (x.domain.continuous_spherePoint hv)⟩

theorem sphereMap_def {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) :
    x.sphereMap hv = ⟨fun z ↦ x.u (x.domain.spherePoint hv z),
      x.continuous_u.comp (x.domain.continuous_spherePoint hv)⟩ :=
  (rfl)

@[simp]
theorem sphereMap_apply {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    x.sphereMap hv z = x.u (x.domain.spherePoint hv z) := by
  rw [sphereMap_def, ContinuousMap.coe_mk]

/-- The map of a sphere is smooth. -/
theorem contMDiff_sphereMap {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) :
    ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (x.sphereMap hv) := by
  rw [sphereMap_def, ContinuousMap.coe_mk]
  exact x.contMDiff_sphere v hv

/-- **The spheres are pseudoholomorphic.** The map of a component `v` that is not a cylinder is
pseudoholomorphic for `J` at the point `ℓ i s`, for the cylinder `i` to which `v` is attached and
the first coordinate `s` of its point of attachment. -/
theorem isPseudoholomorphic_sphereMap {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (σ.J ((x.flowLine (x.domain.attachedIndex v)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1)) (x.sphereMap hv) := by
  rw [sphereMap_def, ContinuousMap.coe_mk]
  exact x.isPseudoholomorphic_sphere v hv

/-- **The class of the spheres attached to the cylinder `i`**: the sum, in the spherical classes
of `M`, of the spherical classes `sphericalClass` of the maps of the components that are not
cylinders and are attached to the cylinder `i` (`TrajectoryDomain.attachedIndex`). -/
def attachedSphereClass (i : Fin (x.domain.length + 1)) : sphericalClasses M 1 :=
  ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders) (_ : x.domain.attachedIndex v = i),
    sphericalClass (x.sphereMap hv)

theorem attachedSphereClass_def (i : Fin (x.domain.length + 1)) :
    x.attachedSphereClass i =
      ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders) (_ : x.domain.attachedIndex v = i),
        sphericalClass (x.sphereMap hv) :=
  (rfl)

/-- Each sphere is attached to exactly one cylinder, so the classes of the spheres attached to the
cylinders add up to the sum of the spherical classes of all the spheres. -/
theorem sum_attachedSphereClass :
    ∑ i, x.attachedSphereClass i =
      ∑ᶠ (v) (hv : v ∉ range x.domain.cylinders), sphericalClass (x.sphereMap hv) := by
  simp only [attachedSphereClass_def, finsum_eq_sum_of_fintype, finsum_eq_dif]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ by simp

/-- **The disc classes along the chain**, through the maps of the cylinders and of the spheres:
the disc class of `γ (i + 1)` is that of `γ i` carried along the map of the cylinder `i`, translated
by minus the class `attachedSphereClass i` of the spheres attached to the cylinder `i`, that is
with these spheres added to the disc. -/
theorem snd_snd_orbit_succ (i : Fin (x.domain.length + 1)) : (x.orbit i.succ).2.2 =
    -x.attachedSphereClass i +ᵥ
      DiscClass.transportCylinder (x.continuous_cylinderMap i)
        (fun s ↦ (x.cylinderMap_one i s).symm)
        (x.tendsto_cylinderMap_atBot i) (x.tendsto_cylinderMap_atTop i)
        (x.orbit i.castSucc).2.2 := by
  rw [attachedSphereClass_def]
  exact x.discClass_succ i

/-! #### The map `w` of a trajectory -/

/-- **The map `w = (u, t, ℓ(s))` of a trajectory**, from the punctured domain to
`M × S¹ × Δⁿ`: its first component is `u`, its second the coordinate `t` of
`TrajectoryDomain.cylinderCoord`, and its third the flow lines `ℓ i` of the trajectory, as curves
in `orderPolytope (Fin n)` (`SimplexFlowLine.curve`), read along the cylinders
(`TrajectoryDomain.alongCylinders`). On the cylinder `i` it is `(u, t, ℓ i s)` in the
coordinates `(s, t)` (`map_cylinderPoint`); on a tree of spheres, `s` and `t` are those of its
point of attachment (`map_spherePoint`). It is continuous (`continuous_map`). -/
def map (z : x.domain.punctured) : M × AddCircle (1 : ℝ) × orderPolytope (Fin n) :=
  (x.u z, (x.domain.cylinderCoord z).2,
    x.domain.alongCylinders (fun i s ↦ (x.flowLine i).curve s) z)

theorem map_def : x.map = fun z ↦ (x.u z, (x.domain.cylinderCoord z).2,
    x.domain.alongCylinders (fun i s ↦ (x.flowLine i).curve s) z) :=
  (rfl)

theorem map_apply (z : x.domain.punctured) :
    x.map z = (x.u z, (x.domain.cylinderCoord z).2,
      x.domain.alongCylinders (fun i s ↦ (x.flowLine i).curve s) z) := by
  rw [map_def]

/-- The first component of the map `w` is `u`. -/
@[simp]
theorem fst_map (z : x.domain.punctured) : (x.map z).1 = x.u z := by
  rw [map_apply]

/-- The second component of the map `w` is the coordinate `t` of the punctured domain. -/
@[simp]
theorem fst_snd_map (z : x.domain.punctured) :
    (x.map z).2.1 = (x.domain.cylinderCoord z).2 := by
  rw [map_apply]

/-- The third component of the map `w` is given by the flow lines `ℓ i`, as curves in
`orderPolytope (Fin n)`, read along the cylinders. -/
@[simp]
theorem snd_snd_map (z : x.domain.punctured) :
    (x.map z).2.2 = x.domain.alongCylinders (fun i s ↦ (x.flowLine i).curve s) z := by
  rw [map_apply]

/-- **The map `w` on a cylinder.** At the class of a point `z ≠ 0` of the cylinder `i`, the map
`w` is `(u, t, ℓ i s)`, with `(s, t)` the cylindrical coordinates of `z`, given by
`z = e^{2π(s + i t)}`. -/
theorem map_mk_cylinders (i : Fin (x.domain.length + 1)) {z : ℂ} (hz : z ≠ 0) :
    x.map ⟨Quotient.mk _ ⟨x.domain.cylinders i, (z : OnePoint ℂ)⟩,
        x.domain.mk_coe_mem_punctured _ hz⟩ =
      (x.u ⟨Quotient.mk _ ⟨x.domain.cylinders i, (z : OnePoint ℂ)⟩,
          x.domain.mk_coe_mem_punctured _ hz⟩, (Complex.cylinderCoord z).2,
        (x.flowLine i).curve (Complex.cylinderCoord z).1) := by
  rw [map_apply, TrajectoryDomain.cylinderCoord_mk_cylinders,
    TrajectoryDomain.alongCylinders_mk_cylinders _ _ _ hz]

/-- **The map `w` in the coordinates of a cylinder.** At the point with coordinates `(s, t)` of
the cylinder `i`, the map `w` is `(u, t, ℓ i s)`. -/
@[simp]
theorem map_cylinderPoint (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    x.map (x.domain.cylinderPoint i z) =
      (x.u (x.domain.cylinderPoint i z), (z.2 : AddCircle (1 : ℝ)),
        (x.flowLine i).curve z.1) := by
  rw [map_apply, TrajectoryDomain.cylinderCoord_cylinderPoint,
    TrajectoryDomain.alongCylinders_cylinderPoint]

/-- **The map `w` on a tree of spheres.** At the point `z` of a component `v` that is not a
cylinder, the map `w` is `(u, t, ℓ i s)`, where `i` is the cylinder to which `v` is attached and
`(s, t)` are the cylindrical coordinates of its point of attachment. -/
@[simp]
theorem map_spherePoint {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    x.map (x.domain.spherePoint hv z) =
      (x.u (x.domain.spherePoint hv z), (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).2,
        (x.flowLine (x.domain.attachedIndex v)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1) := by
  rw [map_apply, TrajectoryDomain.cylinderCoord_spherePoint,
    TrajectoryDomain.alongCylinders_spherePoint]

/-- The map `w` of a trajectory is continuous on the punctured domain. -/
@[fun_prop]
theorem continuous_map : Continuous x.map := by
  rw [map_def]
  refine x.continuous_u.prodMk (Continuous.prodMk ?_ ?_)
  · exact continuous_snd.comp
      (continuousOn_iff_continuous_domRestrict.1 x.domain.continuousOn_cylinderCoord)
  · exact continuousOn_iff_continuous_domRestrict.1 (x.domain.continuousOn_alongCylinders
      fun i ↦ (x.flowLine i).curve.continuous)

/-! #### The map `w` at the ends of the cylinders -/

/-- **The loop over the puncture `j`**, for `j ≤ k + 1`: the loop
`t ↦ (γ_j(t), t, e_{v_j})` in `M × S¹ × Δⁿ`, with `γ_j` the loop of the orbit of `γ j`
(`orbitLoop`) and `e_{v_j}` the vertex of the simplex of its Hamiltonian
(`simplexVertexPt`). At the negative end of the cylinder `i` the map `w` accumulates exactly on
the loop over `i`, and at its positive end on the loop over `i + 1`
(`mapClusterPt_map_cylinderPoint_atBot_iff`, `mapClusterPt_map_cylinderPoint_atTop_iff`). -/
def punctureLoop (j : Fin (x.domain.length + 2)) :
    C(unitInterval, M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) where
  toFun t := (orbitLoop (x.orbit j).2.1 t, ((t : ℝ) : AddCircle (1 : ℝ)),
    simplexVertexPt n (x.orbit j).1)
  continuous_toFun := (orbitLoop (x.orbit j).2.1).continuous.prodMk
    (((AddCircle.continuous_mk' 1).comp continuous_subtypeVal).prodMk continuous_const)

theorem punctureLoop_apply (j : Fin (x.domain.length + 2)) (t : unitInterval) :
    x.punctureLoop j t = (orbitLoop (x.orbit j).2.1 t, ((t : ℝ) : AddCircle (1 : ℝ)),
      simplexVertexPt n (x.orbit j).1) :=
  (rfl)

/-- The first component of the loop over a puncture is the loop of its orbit. -/
@[simp]
theorem fst_punctureLoop (j : Fin (x.domain.length + 2)) (t : unitInterval) :
    (x.punctureLoop j t).1 = orbitLoop (x.orbit j).2.1 t := by
  rw [punctureLoop_apply]

/-- The second component of the loop over a puncture is the class of `t` in the circle. -/
@[simp]
theorem fst_snd_punctureLoop (j : Fin (x.domain.length + 2)) (t : unitInterval) :
    (x.punctureLoop j t).2.1 = ((t : ℝ) : AddCircle (1 : ℝ)) := by
  rw [punctureLoop_apply]

/-- The third component of the loop over a puncture is the vertex of the simplex of the
Hamiltonian of its orbit. -/
@[simp]
theorem snd_snd_punctureLoop (j : Fin (x.domain.length + 2)) (t : unitInterval) :
    (x.punctureLoop j t).2.2 = simplexVertexPt n (x.orbit j).1 := by
  rw [punctureLoop_apply]

/-- **A point of the loop over a puncture is determined by its coordinate `t`.** Two points of the
loop `x.punctureLoop j` with the same second component in the circle are equal: the loop of the
orbit is closed, so the values at `0` and `1` agree. -/
theorem punctureLoop_eq_of_fst_snd_eq (j : Fin (x.domain.length + 2)) {a b : unitInterval}
    (h : (x.punctureLoop j a).2.1 = (x.punctureLoop j b).2.1) :
    x.punctureLoop j a = x.punctureLoop j b := by
  have hp := periodic_of_mem_periodicSolutions
    (contractiblePeriodicSolutions_subset (x.orbit j).2.1.property)
  rw [fst_snd_punctureLoop, fst_snd_punctureLoop] at h
  rw [punctureLoop_apply, punctureLoop_apply, orbitLoop_apply, orbitLoop_apply,
    ← hp.lift_coe, ← hp.lift_coe, h]

/-- At `s → -∞` the map `w` on the cylinder `i`, in the coordinates `(s, t)`, converges, jointly
in `t`, to the loop over the puncture `i`. -/
theorem tendsto_map_cylinderPoint_atBot (i : Fin (x.domain.length + 1)) (t : unitInterval) :
    Tendsto (fun z ↦ x.map (x.domain.cylinderPoint i z)) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (x.punctureLoop i.castSucc t)) := by
  simp only [map_cylinderPoint, punctureLoop_apply]
  refine (x.tendsto_atBot i t).prodMk_nhds
    ((((AddCircle.continuous_mk' 1).tendsto _).comp tendsto_snd).prodMk_nhds ?_)
  rw [x.fst_orbit_castSucc]
  exact (x.flowLine i).tendsto_curve_atBot.comp tendsto_fst

/-- At `s → +∞` the map `w` on the cylinder `i`, in the coordinates `(s, t)`, converges, jointly
in `t`, to the loop over the puncture `i + 1`. -/
theorem tendsto_map_cylinderPoint_atTop (i : Fin (x.domain.length + 1)) (t : unitInterval) :
    Tendsto (fun z ↦ x.map (x.domain.cylinderPoint i z)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (x.punctureLoop i.succ t)) := by
  simp only [map_cylinderPoint, punctureLoop_apply]
  refine (x.tendsto_atTop i t).prodMk_nhds
    ((((AddCircle.continuous_mk' 1).tendsto _).comp tendsto_snd).prodMk_nhds ?_)
  rw [x.fst_orbit_succ]
  exact (x.flowLine i).tendsto_curve_atTop.comp tendsto_fst

/-- **Cluster points of `w` along a filter in `s`.** Let `l` be a nontrivial filter on the
coordinate `s` such that along `l ×ˢ 𝓝 t` the map `w` on the cylinder `i` converges to the point
of the loop over the puncture `j` at `t`, for every `t ∈ [0, 1]`. If `M` is Hausdorff, the cluster
points of `w` on the cylinder `i` along `l`, with `t` arbitrary, are exactly the points of that
loop. -/
theorem mapClusterPt_map_cylinderPoint_iff [T2Space M] {l : Filter ℝ} [l.NeBot]
    (i : Fin (x.domain.length + 1)) (j : Fin (x.domain.length + 2))
    (h : ∀ t : unitInterval, Tendsto (fun z ↦ x.map (x.domain.cylinderPoint i z))
      (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.punctureLoop j t)))
    (y : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) :
    MapClusterPt y (l ×ˢ ⊤) (fun z ↦ x.map (x.domain.cylinderPoint i z)) ↔
      y ∈ range (x.punctureLoop j) := by
  -- `w` is periodic in `t`, so its values along `l ×ˢ ⊤` are those along `l ×ˢ 𝓟 [0, 1]`
  have hfract : (fun z ↦ x.map (x.domain.cylinderPoint i z)) ∘
      (fun z : ℝ × ℝ ↦ (z.1, Int.fract z.2)) = fun z ↦ x.map (x.domain.cylinderPoint i z) := by
    ext1 z
    exact congrArg x.map (Function.Periodic.apply_fract
      (f := fun t ↦ x.domain.cylinderPoint i (z.1, t)) (x.domain.cylinderPoint_add_one i z.1) z.2)
  have hφ : Tendsto (fun z : ℝ × ℝ ↦ (z.1, Int.fract z.2)) (l ×ˢ ⊤) (l ×ˢ 𝓟 (Icc 0 1)) :=
    tendsto_fst.prodMk (tendsto_principal.2 (Eventually.of_forall fun z ↦
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩))
  have himage : x.punctureLoop j ∘ projIcc 0 1 zero_le_one '' Icc 0 1 =
      range (x.punctureLoop j) := by
    rw [image_comp, (projIcc_surjOn (h := zero_le_one)).image_eq_of_mapsTo (mapsTo_univ _ _),
      image_univ]
  rw [← himage, ← mapClusterPt_prod_principal_iff (l := l) isCompact_Icc
    (fun t ht ↦ by simpa only [Function.comp_apply, projIcc_of_mem _ ht] using h ⟨t, ht⟩)]
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy.mono (map_mono (prod_mono le_rfl le_top))⟩
  rw [← hfract] at hy
  exact hy.of_comp hφ

/-- **Cluster points of `w` at the negative end of a cylinder.** If `M` is Hausdorff, the cluster
points of the map `w` on the cylinder `i` as `s → -∞`, with `t` arbitrary, are exactly the points
of the loop over the puncture `i`. -/
theorem mapClusterPt_map_cylinderPoint_atBot_iff [T2Space M] (i : Fin (x.domain.length + 1))
    (y : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) :
    MapClusterPt y (atBot ×ˢ ⊤) (fun z ↦ x.map (x.domain.cylinderPoint i z)) ↔
      y ∈ range (x.punctureLoop i.castSucc) :=
  x.mapClusterPt_map_cylinderPoint_iff i _ (x.tendsto_map_cylinderPoint_atBot i) y

/-- **Cluster points of `w` at the positive end of a cylinder.** If `M` is Hausdorff, the cluster
points of the map `w` on the cylinder `i` as `s → +∞`, with `t` arbitrary, are exactly the points
of the loop over the puncture `i + 1`. -/
theorem mapClusterPt_map_cylinderPoint_atTop_iff [T2Space M] (i : Fin (x.domain.length + 1))
    (y : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) :
    MapClusterPt y (atTop ×ˢ ⊤) (fun z ↦ x.map (x.domain.cylinderPoint i z)) ↔
      y ∈ range (x.punctureLoop i.succ) :=
  x.mapClusterPt_map_cylinderPoint_iff i _ (x.tendsto_map_cylinderPoint_atTop i) y

/-! #### Isomorphisms of trajectories -/

/-- **An isomorphism of Floer trajectories** `x ⟶ y`, an arrow of the groupoid of trajectories: an
isomorphism `ι` of their domains, as trees of spheres with the marks `x⁻` and `x⁺` (so `ι` carries
`x⁻` to `x⁻` and `x⁺` to `x⁺`), such that `w_y ∘ ι = w_x` on the punctured domain, for the maps
`w = (u, t, ℓ(s))` of the two trajectories (`Trajectory.map`). On the punctured domains, `ι`
acts by the restriction of the homeomorphism of glued curves that it induces
(`TrajectoryDomain.puncturedHomeomorph`). The isomorphism of domains
is a `StableCurve.TreeCurve.Iso`, that is Tau Ceti's `NodalGluing.AuxiliaryIso` with no auxiliary
marks: the notion of isomorphism of *Stable curves*, and the one of Tau Ceti's isotropy groups
`NodalGluing.AuxiliaryAut.isotropy`. -/
@[ext]
structure Iso (x y : Trajectory σ p q) : Type where
  /-- The isomorphism of the domains. -/
  domainIso : x.domain.toTreeCurve.Iso y.domain.toTreeCurve
  /-- The isomorphism intertwines the maps `w` of the two trajectories. -/
  map_puncturedHomeomorph :
    ∀ z, y.map (TrajectoryDomain.puncturedHomeomorph domainIso z) = x.map z

attribute [simp] Iso.map_puncturedHomeomorph

namespace Iso

variable {x} {y z : Trajectory σ p q}

/-- An isomorphism of trajectories intertwines their maps `u`. -/
@[simp]
theorem u_puncturedHomeomorph (e : x.Iso y) (w : x.domain.punctured) :
    y.u (TrajectoryDomain.puncturedHomeomorph e.domainIso w) = x.u w := by
  rw [← fst_map, e.map_puncturedHomeomorph, fst_map]

end Iso

section Groupoid

variable {x} {y z : Trajectory σ p q}

/-- **The groupoid of Floer trajectories** of type `(σ, p, q)`: its arrows `x ⟶ y` are the
isomorphisms of trajectories `Trajectory.Iso x y`. The identities, composites and inverses act on
the domains by the identities, composites and inverses of the isomorphisms of domains
(`domainIso_id`, `domainIso_comp`, `domainIso_inv`). -/
instance : Groupoid.{0} (Trajectory σ p q) where
  Hom := Iso
  id x := ⟨NodalGluing.AuxiliaryIso.refl _ _ _, fun w ↦ by simp⟩
  comp e e' := ⟨e.domainIso.trans e'.domainIso, fun w ↦ by simp⟩
  inv e := ⟨e.domainIso.symm, fun w ↦ by simp [← e.map_puncturedHomeomorph]⟩
  id_comp _ := Iso.ext (by simp)
  comp_id _ := Iso.ext (by simp)
  assoc _ _ _ := Iso.ext (by simp [NodalGluing.AuxiliaryIso.trans_assoc])
  inv_comp _ := Iso.ext (by simp)
  comp_inv _ := Iso.ext (by simp)

/-- Two arrows of trajectories are equal when they act in the same way on the domains. -/
@[ext]
theorem hom_ext {e e' : x ⟶ y} (h : Iso.domainIso e = Iso.domainIso e') : e = e' :=
  Iso.ext h

variable (x) in
/-- The identity of a trajectory acts on its domain by the identity. -/
@[simp]
theorem domainIso_id : Iso.domainIso (𝟙 x) = NodalGluing.AuxiliaryIso.refl _ _ _ :=
  (rfl)

/-- A composite of arrows of trajectories acts on the domains by the composite. -/
@[simp]
theorem domainIso_comp (e : x ⟶ y) (e' : y ⟶ z) :
    Iso.domainIso (e ≫ e') = (Iso.domainIso e).trans (Iso.domainIso e') :=
  (rfl)

/-- The inverse of an arrow of trajectories acts on the domains by the inverse. -/
@[simp]
theorem domainIso_inv (e : x ⟶ y) : Iso.domainIso (inv e) = (Iso.domainIso e).symm := by
  rw [← Groupoid.inv_eq_inv]
  -- `Groupoid.inv e` is the field `inv` of the instance above, whose `domainIso` is the inverse.
  rfl

end Groupoid

namespace Iso

variable {x} {y z : Trajectory σ p q}

/-! #### On a cylinder, an isomorphism is a translation in `s` -/

/-- **An isomorphism of trajectories does not rotate the cylinders**: the second cylindrical
coordinate `arg a / (2π)` of the unit `a = TrajectoryDomain.cylinderScaling e.domainIso i` by which
it dilates the `i`-th cylinder is `0` in `ℝ / ℤ`. The isomorphism of domains alone may rotate a
cylinder; an isomorphism of trajectories also preserves the coordinate `t`, the second component
of the maps `w`. -/
theorem snd_cylinderCoord_cylinderScaling (e : x ⟶ y) (i : Fin (x.domain.length + 1)) :
    (Complex.cylinderCoord (TrajectoryDomain.cylinderScaling e.domainIso i : ℂ)).2 = 0 := by
  have h := congrArg (fun w ↦ w.2.1) (e.map_puncturedHomeomorph (x.domain.cylinderPoint i 0))
  simp only [fst_snd_map, TrajectoryDomain.coe_puncturedHomeomorph_apply,
    TrajectoryDomain.coe_cylinderPoint] at h
  rw [TrajectoryDomain.cylinderCoord_gluedCurveHomeomorph_mk _
      (x.domain.mk_coe_mem_punctured _ (Complex.cylinderExp_ne_zero _)),
    ← TrajectoryDomain.coe_cylinderPoint, TrajectoryDomain.cylinderCoord_cylinderPoint,
    TrajectoryDomain.attachedIndex_cylinders] at h
  simpa using h

/-- **The translation in `s`** by which an isomorphism of trajectories acts on the `i`-th
cylinder: the first cylindrical coordinate `log ‖a‖ / (2π)` of the unit `a` by which it dilates
that cylinder (`TrajectoryDomain.cylinderScaling`). In the coordinates `(s, t)` the isomorphism is
`(s, t) ↦ (s + cylinderShift e i, t)` (`puncturedHomeomorph_cylinderPoint`). -/
def cylinderShift (e : x ⟶ y) (i : Fin (x.domain.length + 1)) : ℝ :=
  (Complex.cylinderCoord (TrajectoryDomain.cylinderScaling e.domainIso i : ℂ)).1

theorem cylinderShift_def (e : x ⟶ y) (i : Fin (x.domain.length + 1)) :
    e.cylinderShift i =
      (Complex.cylinderCoord (TrajectoryDomain.cylinderScaling e.domainIso i : ℂ)).1 :=
  (rfl)

/-- The cylindrical coordinates of the unit by which an isomorphism of trajectories dilates the
`i`-th cylinder are `(cylinderShift e i, 0)`. -/
theorem cylinderCoord_cylinderScaling (e : x ⟶ y) (i : Fin (x.domain.length + 1)) :
    Complex.cylinderCoord (TrajectoryDomain.cylinderScaling e.domainIso i : ℂ) =
      (e.cylinderShift i, 0) :=
  Prod.ext (e.cylinderShift_def i).symm (e.snd_cylinderCoord_cylinderScaling i)

/-- **On a cylinder, an isomorphism of trajectories is a translation in `s`.** It carries the
point with coordinates `z = (s, t)` of the `i`-th cylinder of `x` to the point with coordinates
`(s + cylinderShift e i, t)` of the `i`-th cylinder of `y`. -/
theorem puncturedHomeomorph_cylinderPoint (e : x ⟶ y) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    TrajectoryDomain.puncturedHomeomorph e.domainIso (x.domain.cylinderPoint i z) =
      y.domain.cylinderPoint
        (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso e.domainIso)) i)
        (z.1 + e.cylinderShift i, z.2) := by
  have ha : (TrajectoryDomain.cylinderScaling e.domainIso i : ℂ) =
      Complex.cylinderExp (e.cylinderShift i, 0) := by
    rw [← cylinderCoord_cylinderScaling, Complex.cylinderExp_cylinderCoord (Units.ne_zero _)]
  ext1
  rw [TrajectoryDomain.puncturedHomeomorph_cylinderPoint, TrajectoryDomain.coe_cylinderPoint, ha,
    ← Complex.cylinderExp_add, Prod.mk_add_mk, zero_add, add_comm (e.cylinderShift i)]

/-- The translation in `s` by which an isomorphism of trajectories acts on the `i`-th cylinder is
the first coordinate of the image of the point with coordinates `(0, 0)` of that cylinder. -/
theorem cylinderShift_eq_fst_cylinderCoord (e : x ⟶ y)
    (i : Fin (x.domain.length + 1)) :
    e.cylinderShift i = (y.domain.cylinderCoord
      (TrajectoryDomain.puncturedHomeomorph e.domainIso (x.domain.cylinderPoint i (0, 0)))).1 := by
  rw [puncturedHomeomorph_cylinderPoint, TrajectoryDomain.cylinderCoord_cylinderPoint, zero_add]

variable (x) in
/-- The identity of a trajectory translates each cylinder by `0`. -/
@[simp]
theorem cylinderShift_id (i : Fin (x.domain.length + 1)) : cylinderShift (𝟙 x) i = 0 := by
  simp [cylinderShift_def, Complex.cylinderCoord_fst]

/-- A composite of isomorphisms of trajectories translates the `i`-th cylinder by the sum of the
translations of the two isomorphisms, the second one at the image of that cylinder. -/
@[simp]
theorem cylinderShift_comp (e : x ⟶ y) (e' : y ⟶ z) (i : Fin (x.domain.length + 1)) :
    cylinderShift (e ≫ e') i = e.cylinderShift i +
      e'.cylinderShift
        (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso e.domainIso)) i) := by
  simp [cylinderShift_def, Complex.cylinderCoord_mul]

/-- The inverse of an isomorphism of trajectories translates the `j`-th cylinder of `y` by the
negative of the translation of the isomorphism on the cylinder of `x` that it comes from. -/
@[simp]
theorem cylinderShift_inv (e : x ⟶ y) (j : Fin (y.domain.length + 1)) :
    cylinderShift (inv e) j = -e.cylinderShift
      (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso e.domainIso)).symm j) := by
  have h := cylinderShift_comp (inv e) e j
  rw [IsIso.inv_hom_id, cylinderShift_id] at h
  linarith

/-- **An isomorphism of trajectories carries the flow lines along the translation in `s`**: the
flow line of the `i`-th cylinder of `y`, translated by `cylinderShift e i`, is that of `x`. -/
@[simp]
theorem cylinderShift_vadd_flowLine (e : x ⟶ y) (i : Fin (x.domain.length + 1)) :
    e.cylinderShift i +ᵥ
      y.flowLine (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso e.domainIso)) i) =
      x.flowLine i := by
  ext1 s
  have h := congrArg (fun w ↦ w.2.2) (e.map_puncturedHomeomorph (x.domain.cylinderPoint i (s, 0)))
  simp only [puncturedHomeomorph_cylinderPoint, map_cylinderPoint] at h
  rw [SimplexFlowLine.vadd_apply, ← SimplexFlowLine.coe_curve_apply,
    ← SimplexFlowLine.coe_curve_apply, h]

/-- **An isomorphism of trajectories carries the maps of the cylinders along the translation in
`s`**: the map of the `i`-th cylinder of `y` at `(s + cylinderShift e i, t)` is the map of the
`i`-th cylinder of `x` at `(s, t)`. -/
@[simp]
theorem cylinderMap_add_cylinderShift (e : x ⟶ y) (i : Fin (x.domain.length + 1)) (s t : ℝ) :
    y.cylinderMap
        (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso e.domainIso)) i)
        (s + e.cylinderShift i, t) = x.cylinderMap i (s, t) := by
  rw [cylinderMap_apply, cylinderMap_apply, ← u_puncturedHomeomorph e,
    puncturedHomeomorph_cylinderPoint]

end Iso

/-! #### Stability -/

open scoped ContDiff

/-- **The map `w` of a trajectory on the normalization of its domain**, with the value `y₀` at
the points whose classes are not in the punctured domain: the marks `x⁻` and `x⁺` and the points
of the nodes between consecutive cylinders. At a point whose class lies in the punctured domain it
is the map `w` at that class (`normalizationMap_of_mem`), and elsewhere it is `y₀`
(`normalizationMap_of_notMem`). Tau Ceti's isotropy groups `NodalGluing.AuxiliaryAut.isotropy`
take maps on the normalization, and the isotropy group of this map does not depend on `y₀`
(`isotropy_normalizationMap_eq`). -/
def normalizationMap (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (z : Σ _ : x.domain.V, OnePoint ℂ) : M × AddCircle (1 : ℝ) × orderPolytope (Fin n) :=
  open Classical in
  if h : Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) z ∈ x.domain.punctured then
    x.map ⟨_, h⟩
  else y₀

theorem normalizationMap_def (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) :
    x.normalizationMap y₀ = fun z ↦
      open Classical in
      if h : Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) z ∈ x.domain.punctured then
        x.map ⟨_, h⟩
      else y₀ :=
  (rfl)

/-- At a point whose class lies in the punctured domain, `normalizationMap y₀` is the map `w` at
that class. -/
@[simp]
theorem normalizationMap_of_mem (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    {z : Σ _ : x.domain.V, OnePoint ℂ}
    (hz : Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) z ∈ x.domain.punctured) :
    x.normalizationMap y₀ z = x.map ⟨_, hz⟩ := by
  simp [normalizationMap_def, hz]

/-- At a point whose class is not in the punctured domain, `normalizationMap y₀` is `y₀`. -/
@[simp]
theorem normalizationMap_of_notMem (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    {z : Σ _ : x.domain.V, OnePoint ℂ}
    (hz : Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) z ∉ x.domain.punctured) :
    x.normalizationMap y₀ z = y₀ := by
  simp [normalizationMap_def, hz]

/-- **The isotropy group of a trajectory, on its punctured domain.** An automorphism `e` of the
domain, fixing `x⁻` and `x⁺`, lies in the isotropy group of `normalizationMap y₀` exactly when it
intertwines the map `w` on the punctured domain: `w ∘ e = w` there. -/
theorem mem_isotropy_normalizationMap_iff (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (e : x.domain.toTreeCurve.Iso x.domain.toTreeCurve) :
    e ∈ NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
        (x.normalizationMap y₀) ↔
      ∀ z, x.map (TrajectoryDomain.puncturedHomeomorph e z) = x.map z := by
  have key (w : Σ _ : x.domain.V, OnePoint ℂ) :
      Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) (e w) ∈ x.domain.punctured ↔
        Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) w ∈ x.domain.punctured := by
    simpa using TrajectoryDomain.gluedCurveHomeomorph_mem_punctured_iff e
      (x := Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) w)
  have hpt (w : Σ _ : x.domain.V, OnePoint ℂ)
      (hw : Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) w ∈ x.domain.punctured) :
      TrajectoryDomain.puncturedHomeomorph e ⟨_, hw⟩ = ⟨_, (key w).2 hw⟩ :=
    Subtype.ext (by simp)
  rw [NodalGluing.AuxiliaryAut.mem_isotropy_iff_forall]
  refine ⟨fun he ⟨z, hz⟩ ↦ ?_, fun he w ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep z
    rw [hpt w hz, ← x.normalizationMap_of_mem y₀, ← x.normalizationMap_of_mem y₀]
    exact he w
  · by_cases hw : Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) w ∈ x.domain.punctured
    · rw [x.normalizationMap_of_mem y₀ hw, x.normalizationMap_of_mem y₀ ((key w).2 hw),
        ← he ⟨_, hw⟩, hpt w hw]
    · rw [x.normalizationMap_of_notMem y₀ hw, x.normalizationMap_of_notMem y₀ (mt (key w).1 hw)]

/-- **The isotropy group of a trajectory does not depend on the value at the punctures.** -/
theorem isotropy_normalizationMap_eq (y₀ y₁ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) :
    NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
        (x.normalizationMap y₀) =
      NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
        (x.normalizationMap y₁) := by
  ext e
  rw [mem_isotropy_normalizationMap_iff, mem_isotropy_normalizationMap_iff]

/-- **A stable trajectory**: the isotropy group of its map `w`, Tau Ceti's
`NodalGluing.AuxiliaryAut.isotropy` for the automorphisms of the domain that fix `x⁻` and `x⁺`, is
finite. The map `w` is defined on the punctured domain only; it is extended to the normalization of
the domain by an arbitrary value `y₀` at the other points (`normalizationMap`). The isotropy group
does not depend on `y₀` (`isotropy_normalizationMap_eq`), so one value suffices
(`isStable_iff_finite_isotropy`), and stability is the finiteness of the group of automorphisms of
the trajectory (`isStable_iff_finite_aut`). -/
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
  rwa [isotropy_normalizationMap_eq x y₁ y₀]

/-- **The automorphisms of a trajectory are its isotropy group**: an automorphism of a
trajectory is its automorphism of the domain, which lies in the isotropy group of the map `w`
extended to the normalization by any value `y₀`. The product of automorphisms is the composite of
their automorphisms of the domain, as for Tau Ceti's
`NodalGluing.AuxiliaryMarkedCurve.autMulEquivIsotropy` on the map groupoid. -/
def autMulEquivIsotropy (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) :
    Aut x ≃* NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.normalizationMap y₀) where
  toFun g := ⟨Iso.domainIso g.asIso.hom,
    (x.mem_isotropy_normalizationMap_iff y₀ _).2 (Iso.map_puncturedHomeomorph g.asIso.hom)⟩
  invFun g := .of <| (Groupoid.isoEquivHom x x).symm
    ⟨g.val, (x.mem_isotropy_normalizationMap_iff y₀ _).1 g.property⟩
  left_inv _ := Aut.ext <| CategoryTheory.Iso.ext <| hom_ext rfl
  right_inv _ := rfl
  map_mul' g g' := Subtype.ext <| by
    simp [Aut.mul_asIso, NodalGluing.AuxiliaryAut.mul_def]

/-- The isotropy element of an automorphism of a trajectory is its automorphism of the domain. -/
@[simp]
theorem coe_autMulEquivIsotropy_apply (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (g : Aut x) :
    (x.autMulEquivIsotropy y₀ g : x.domain.toTreeCurve.Iso x.domain.toTreeCurve) =
      Iso.domainIso g.asIso.hom :=
  (rfl)

/-- The automorphism of a trajectory given by an isotropy element acts on the domain by that
element. -/
@[simp]
theorem domainIso_autMulEquivIsotropy_symm_apply_hom
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (g : NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.normalizationMap y₀)) :
    Iso.domainIso ((x.autMulEquivIsotropy y₀).symm g).asIso.hom = g :=
  (rfl)

/-- **Stability is finiteness of automorphisms.** A trajectory is stable exactly when it has
finitely many automorphisms. -/
theorem isStable_iff_finite_aut : x.IsStable ↔ Finite (Aut x) := by
  rw [x.isStable_iff_finite_isotropy
    (x.map ⟨_, x.domain.mk_coe_mem_punctured (x.domain.cylinders 0) one_ne_zero⟩)]
  exact (x.autMulEquivIsotropy _).toEquiv.finite_iff.symm

namespace Iso

variable {x} {y : Trajectory σ p q}

/-- **Stability is invariant under isomorphism.** -/
theorem isStable_iff (e : x ⟶ y) : x.IsStable ↔ y.IsStable := by
  rw [isStable_iff_finite_aut, isStable_iff_finite_aut, (asIso e).finite_aut_iff]

end Iso

/-- A trajectory isomorphic to a stable one is stable. -/
theorem IsStable.of_iso {y : Trajectory σ p q} (hx : x.IsStable) (e : x ⟶ y) : y.IsStable :=
  (Iso.isStable_iff e).1 hx

/-! #### Trivial components -/

/-- **A trivial component** of the domain of a trajectory: a component `v` on which the data of
the trajectory do not move. On a cylinder `v = x.domain.cylinders i`, the flow line `ℓ i` is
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
        (by rw [map_cylinderPoint, map_cylinderPoint])
    rw [isTrivialComponent_cylinders_iff]
    refine ⟨fun s s' ↦ ?_, fun s s' t ↦ ?_⟩
    · simpa only [map_cylinderPoint, SimplexFlowLine.coe_curve_apply] using
        congrArg (fun y ↦ ((y.2.2 : orderPolytope (Fin n)) : Fin n → ℝ)) (hc s s' 0)
    · simpa only [map_cylinderPoint, cylinderMap_apply] using congrArg Prod.fst (hc s s' t)
  · rw [isTrivialComponent_iff_of_notMem_range _ hcyl]
    intro z z'
    simpa only [sphereMap_apply, fst_map] using congrArg Prod.fst
      (hK (hv _ ⟨z, TrajectoryDomain.coe_spherePoint _ hcyl z⟩)
        (hv _ ⟨z', TrajectoryDomain.coe_spherePoint _ hcyl z'⟩)
        (by rw [map_spherePoint, map_spherePoint]))

/-- **On a trivial cylinder, `w` is invariant under the translations in `s`**: if the cylinder
`i` is trivial, the map `w` takes the same value at the points with coordinates `(s + c, t)` and
`(s, t)` of that cylinder, for every `c`. -/
theorem IsTrivialComponent.map_cylinderPoint_add {i : Fin (x.domain.length + 1)}
    (h : x.IsTrivialComponent (x.domain.cylinders i)) (c s t : ℝ) :
    x.map (x.domain.cylinderPoint i (s + c, t)) = x.map (x.domain.cylinderPoint i (s, t)) := by
  obtain ⟨hℓ, hu⟩ := (x.isTrivialComponent_cylinders_iff i).1 h
  simp only [map_cylinderPoint, ← cylinderMap_apply, hu (s + c) s t, Prod.mk.injEq, true_and]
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

/-- **The automorphisms of a cylinder that preserve `w` are translations in `s`.** Let `φ` be a
diffeomorphism of the component of the cylinder `i` that fixes the special points of that
component and preserves the map `w` there, extended to the normalization by any value `y₀`
(`normalizationMap`). Then `φ` is the dilation `z ↦ e^{2πc} z` for some real `c`, the translation
by `c` in `s`, and this translation preserves the map and the flow line of the cylinder. A
rotation in `t` is ruled out by the second component of `w`, the coordinate `t`. -/
theorem exists_apply_coe_eq_exp_mul_of_normalizationMap_eq
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) (i : Fin (x.domain.length + 1))
    (φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
      (x.domain.toTreeCurve.markingSumEmpty.specialPoints (x.domain.cylinders i)))
    (hφ : ∀ z, x.normalizationMap y₀
        ⟨x.domain.cylinders i, (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z⟩ =
      x.normalizationMap y₀ ⟨x.domain.cylinders i, z⟩) :
    ∃ c : ℝ, (∀ z : ℂ, (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z =
        ((Real.exp (2 * Real.pi * c) * z : ℂ) : OnePoint ℂ)) ∧
      (∀ s t, x.cylinderMap i (s + c, t) = x.cylinderMap i (s, t)) ∧
      c +ᵥ x.flowLine i = x.flowLine i := by
  have hfix {z} (hz : z ∈ x.domain.marking.specialPoints (x.domain.cylinders i)) :=
    Diffeomorph.apply_eq_of_mem_fixingSubgroup φ.property
      ((StableCurve.TreeCurve.specialPoints_markingSumEmpty _ _).symm ▸ hz)
  obtain ⟨a, ha⟩ := (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ).exists_apply_coe_eq_mul
    (by simp) (hfix (x.domain.zero_mem_specialPoints_cylinders i))
    (hfix (x.domain.infty_mem_specialPoints_cylinders i))
  set c := (Complex.cylinderCoord (a : ℂ)).1
  -- The equation `w ∘ φ = w` at the point with coordinates `(s, t)` of the cylinder.
  have hw (s t : ℝ) := hφ ((Complex.cylinderExp (s, (t : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
  have hmul (s t : ℝ) : (a : ℂ) * Complex.cylinderExp (s, (t : AddCircle (1 : ℝ))) =
      Complex.cylinderExp ((s, (t : AddCircle (1 : ℝ))) + Complex.cylinderCoord (a : ℂ)) := by
    rw [Complex.cylinderExp_add, Complex.cylinderExp_cylinderCoord a.ne_zero, mul_comm]
  simp only [ha, hmul, x.normalizationMap_of_mem y₀ (x.domain.mk_coe_mem_punctured _
      (Complex.cylinderExp_ne_zero _)), x.map_mk_cylinders i (Complex.cylinderExp_ne_zero _),
    Complex.cylinderCoord_cylinderExp, Prod.mk.injEq] at hw
  -- No rotation: the coordinate `t` is preserved.
  have hθ : (Complex.cylinderCoord (a : ℂ)).2 = 0 := by simpa using (hw 0 0).2.1
  have hsum (s t : ℝ) : (s, (t : AddCircle (1 : ℝ))) + Complex.cylinderCoord (a : ℂ) =
      (s + c, (t : AddCircle (1 : ℝ))) := Prod.ext rfl (by rw [Prod.snd_add, hθ, add_zero])
  simp only [hsum] at hw
  refine ⟨c, fun z ↦ ?_, fun s t ↦ ?_, SimplexFlowLine.ext fun s ↦ ?_⟩
  · rw [ha, ← Complex.cylinderExp_cylinderCoord a.ne_zero, Complex.cylinderExp_def, hθ,
      AddCircle.toCircle_zero, Circle.coe_one, mul_one]
  · have hpt (s : ℝ) : x.domain.cylinderPoint i (s, t) = ⟨_, x.domain.mk_coe_mem_punctured _
        (Complex.cylinderExp_ne_zero (s, (t : AddCircle (1 : ℝ))))⟩ :=
      Subtype.ext (x.domain.coe_cylinderPoint i _)
    rw [cylinderMap_apply, cylinderMap_apply, hpt, hpt]
    exact (hw s t).1
  · rw [SimplexFlowLine.vadd_apply, ← SimplexFlowLine.coe_curve_apply,
      ← SimplexFlowLine.coe_curve_apply, (hw s 0).2.2]

/-- **On a cylinder that is not trivial, only the identity preserves `w`.** A diffeomorphism of
the component of a cylinder that is not trivial, fixing the special points of that component and
preserving the map `w` there (extended to the normalization by any value `y₀`), is the identity.
-/
theorem eq_one_of_normalizationMap_eq (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    {i : Fin (x.domain.length + 1)} (hi : ¬x.IsTrivialComponent (x.domain.cylinders i))
    (φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
      (x.domain.toTreeCurve.markingSumEmpty.specialPoints (x.domain.cylinders i)))
    (hφ : ∀ z, x.normalizationMap y₀
        ⟨x.domain.cylinders i, (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z⟩ =
      x.normalizationMap y₀ ⟨x.domain.cylinders i, z⟩) :
    φ = 1 := by
  obtain ⟨c, hc, hu, hℓ⟩ := x.exists_apply_coe_eq_exp_mul_of_normalizationMap_eq y₀ i φ hφ
  obtain rfl : c = 0 := by
    by_contra hc0
    exact hi (x.isTrivialComponent_cylinders_of_cylinderMap_add hc0 hu hℓ)
  refine Subtype.ext (Diffeomorph.ext fun z ↦ ?_)
  induction z using OnePoint.rec with
  | infty =>
    rw [OneMemClass.coe_one, Diffeomorph.one_apply]
    refine Diffeomorph.apply_eq_of_mem_fixingSubgroup φ.property ?_
    rw [StableCurve.TreeCurve.specialPoints_markingSumEmpty]
    exact x.domain.infty_mem_specialPoints_cylinders i
  | coe z => simp [hc]

/-- At the point of the cylinder `i` with cylindrical coordinates `(s, t)`, given by
`z = e^{2π(s + i t)}`, the map `normalizationMap y₀` is the map `w` at the point
`TrajectoryDomain.cylinderPoint i (s, t)` of the punctured domain. -/
theorem normalizationMap_cylinderExp (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (i : Fin (x.domain.length + 1)) (s t : ℝ) :
    x.normalizationMap y₀ ⟨x.domain.cylinders i,
        ((Complex.cylinderExp (s, (t : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ =
      x.map (x.domain.cylinderPoint i (s, t)) := by
  rw [x.normalizationMap_of_mem y₀ (x.domain.mk_coe_mem_punctured _
    (Complex.cylinderExp_ne_zero _))]
  exact congrArg x.map (Subtype.ext (x.domain.coe_cylinderPoint i (s, t)).symm)

/-- At the point `z` of the sphere component `v`, the map `normalizationMap y₀` is the map `w` at
the point `TrajectoryDomain.spherePoint hv z` of the punctured domain. -/
theorem normalizationMap_spherePoint (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    x.normalizationMap y₀ ⟨v, z⟩ = x.map (x.domain.spherePoint hv z) := by
  rw [x.normalizationMap_of_mem y₀ (x.domain.mk_mem_punctured_of_notMem_range hv z)]
  exact congrArg x.map (Subtype.ext (x.domain.coe_spherePoint hv z).symm)

variable {x} in
/-- **On a trivial cylinder, the dilations preserve `w`.** If the cylinder `i` is trivial, the
dilation `z ↦ e^{2πc} z` of its component, the translation by `c` in `s`, preserves the map `w`
extended to the normalization by any value `y₀`. -/
theorem IsTrivialComponent.normalizationMap_exp_mul {i : Fin (x.domain.length + 1)}
    (h : x.IsTrivialComponent (x.domain.cylinders i))
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) (c : ℝ) (z : ℂ) :
    x.normalizationMap y₀
        ⟨x.domain.cylinders i, ((Real.exp (2 * Real.pi * c) * z : ℂ) : OnePoint ℂ)⟩ =
      x.normalizationMap y₀ ⟨x.domain.cylinders i, (z : OnePoint ℂ)⟩ := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mul_zero]
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (Complex.cylinderCoord z).2
  set s := (Complex.cylinderCoord z).1
  have hzst : z = Complex.cylinderExp (s, (t : AddCircle (1 : ℝ))) := by
    rw [← Complex.cylinderExp_cylinderCoord hz]
    exact congrArg Complex.cylinderExp (Prod.ext rfl ht.symm)
  have hc : Complex.cylinderExp (c, 0) = Real.exp (2 * Real.pi * c) := by
    rw [Complex.cylinderExp_def, AddCircle.toCircle_zero, Circle.coe_one, mul_one]
  have hmul : (Real.exp (2 * Real.pi * c) : ℂ) * z =
      Complex.cylinderExp (s + c, (t : AddCircle (1 : ℝ))) := by
    rw [hzst, ← hc, mul_comm, ← Complex.cylinderExp_add, Prod.mk_add_mk, add_zero]
  rw [hmul, hzst, normalizationMap_cylinderExp, normalizationMap_cylinderExp,
    IsTrivialComponent.map_cylinderPoint_add x h]

variable {x} in
/-- **A trivial cylinder with two special points has infinitely many symmetries.** If the cylinder
`i` is trivial and carries at most two special points, so that they are `0` and `∞`, the isotropy
group of its map `w`, extended to the normalization by any value `y₀`, is infinite: it contains
the dilations `z ↦ e^{2πc} z` of the cylinder, extended by the identity on the other components
(Tau Ceti's `NodalGluing.AuxiliaryAut.ofComponent`), one for each real `c`. -/
theorem IsTrivialComponent.infinite_isotropy_of_encard_specialPoints_le_two
    {i : Fin (x.domain.length + 1)}
    (h : x.IsTrivialComponent (x.domain.cylinders i))
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (hs : (x.domain.toTreeCurve.markingSumEmpty.specialPoints (x.domain.cylinders i)).encard ≤ 2) :
    Infinite (NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.normalizationMap y₀)) := by
  set S := x.domain.toTreeCurve.markingSumEmpty.specialPoints (x.domain.cylinders i)
  -- The special points of the cylinder are exactly `0` and `∞`.
  have hS : ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ)) = S := by
    have h0 := x.domain.zero_mem_specialPoints_cylinders i
    have hinf := x.domain.infty_mem_specialPoints_cylinders i
    rw [← StableCurve.TreeCurve.specialPoints_markingSumEmpty] at h0 hinf
    exact (Set.toFinite _).eq_of_subset_of_encard_le
      (Set.insert_subset h0 (Set.singleton_subset_iff.2 hinf))
      (hs.trans (Set.encard_pair (OnePoint.coe_ne_infty 0)).ge)
  -- The dilation by `e^{2πc}`, as a diffeomorphism fixing the special points.
  let a (c : ℝ) : ℂˣ := Units.mk0 (Real.exp (2 * Real.pi * c) : ℂ)
    (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  let φ (c : ℝ) : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞) S :=
    Subgroup.inclusion (Diffeomorph.fixingSubgroup_congr hS).le
      (OnePoint.dilationFixingZeroInfty ℂ ∞ (a c))
  have hmem (c : ℝ) : (NodalGluing.AuxiliaryAut.ofComponent
      (m := x.domain.toTreeCurve.markingSumEmpty) (x.domain.cylinders i) (φ c)).val ∈
        NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
          (x.normalizationMap y₀) := by
    refine (NodalGluing.AuxiliaryAut.ofComponent_mem_isotropy_iff _).2 fun z ↦ ?_
    induction z using OnePoint.rec with
    | infty => simp [φ]
    | coe z =>
      simp only [φ, a, Subgroup.coe_inclusion, OnePoint.dilationFixingZeroInfty_apply_coe,
        Units.val_mk0, h.normalizationMap_exp_mul]
  refine Infinite.of_injective (fun c ↦ ⟨_, hmem c⟩) fun c c' hcc' ↦ ?_
  have := OnePoint.dilationFixingZeroInfty_injective (Subgroup.inclusion_injective _
    (NodalGluing.AuxiliaryAut.ofComponent_injective _ (Subtype.ext (Subtype.mk.inj hcc'))))
  simp only [a, Units.ext_iff, Units.val_mk0, Complex.ofReal_inj, Real.exp_eq_exp] at this
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  simpa [mul_assoc, hπ] using this

/-- **On a stable trajectory, every trivial component carries three or more special points.** If
the trajectory is stable, each component of its domain on which its data are trivial
(`IsTrivialComponent`), sphere or cylinder, has more than two special points. On a sphere, `w` is
constant, and this is Tau Ceti's
`NodalGluing.AuxiliaryAut.two_lt_encard_specialPoints_of_finite_isotropy`; on a cylinder, the
dilations would otherwise give infinitely many symmetries
(`IsTrivialComponent.infinite_isotropy_of_encard_specialPoints_le_two`). -/
theorem IsStable.two_lt_encard_specialPoints (hx : x.IsStable) {v : x.domain.V}
    (hv : x.IsTrivialComponent v) :
    2 < (x.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard := by
  let y₀ := x.map ⟨_, x.domain.mk_coe_mem_punctured (x.domain.cylinders 0) one_ne_zero⟩
  have : Finite (NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
      (x.normalizationMap y₀)) := hx y₀
  by_cases hcyl : v ∈ range x.domain.cylinders
  · obtain ⟨i, rfl⟩ := hcyl
    exact lt_of_not_ge fun hs ↦
      not_finite_iff_infinite.2 (hv.infinite_isotropy_of_encard_specialPoints_le_two y₀ hs) this
  · refine NodalGluing.AuxiliaryAut.two_lt_encard_specialPoints_of_finite_isotropy
      (u := x.normalizationMap y₀) (fun z z' ↦ ?_) (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞)
    simp [normalizationMap_spherePoint x y₀ hcyl, ← sphereMap_apply,
      (x.isTrivialComponent_iff_of_notMem_range hcyl).1 hv z z']

/-- **On a sphere where `u` is not constant, finitely many symmetries preserve `w`.** On a
component `v` that is not a cylinder and on which `u` is not constant, only finitely many
diffeomorphisms fixing the special points of `v` preserve the map `w`, extended to the
normalization by any value `y₀`: they preserve the map of the sphere, which is pseudoholomorphic
(Tau Ceti's `finite_setOf_comp_eq_of_isPseudoholomorphic`). -/
theorem finite_setOf_normalizationMap_eq_of_not_isTrivialComponent [I.Boundaryless]
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) {v : x.domain.V}
    (hv : v ∉ range x.domain.cylinders) (hvt : ¬x.IsTrivialComponent v) :
    {φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
        (x.domain.toTreeCurve.markingSumEmpty.specialPoints v) |
      ∀ z, x.normalizationMap y₀ ⟨v, (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z⟩ =
        x.normalizationMap y₀ ⟨v, z⟩}.Finite := by
  rw [x.isTrivialComponent_iff_of_notMem_range hv] at hvt
  push Not at hvt
  refine ((finite_setOf_comp_eq_of_isPseudoholomorphic ((x.contMDiff_sphereMap hv).of_le
    (by simp)) (x.isPseudoholomorphic_sphereMap hv) hvt).preimage
      (f := fun φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
          (x.domain.toTreeCurve.markingSumEmpty.specialPoints v) ↦
        (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ).toHomeomorph)
      fun φ _ ψ _ hφψ ↦ ?_).subset fun φ hφ ↦ ?_
  · exact Subtype.ext <| Diffeomorph.ext fun z ↦ by simpa using DFunLike.congr_fun hφψ z
  · refine funext fun z ↦ ?_
    have := congrArg Prod.fst (hφ z)
    simpa [normalizationMap_spherePoint x y₀ hv] using this

/-- **A trajectory whose trivial components carry three or more special points is stable.** If
every component of the domain on which the data of the trajectory are trivial
(`IsTrivialComponent`) has more than two special points, the isotropy group of `w` is finite. On
each component only finitely many diffeomorphisms fixing the special points preserve `w`: on a
trivial component, sphere or cylinder, all of them form a finite group (Tau Ceti's
`Diffeomorph.finite_fixingSubgroup_iff_two_lt_encard`); on a sphere where `u` is not constant,
`finite_setOf_normalizationMap_eq_of_not_isTrivialComponent`; on a cylinder that is not trivial,
only the identity (`eq_one_of_normalizationMap_eq`). Tau Ceti's
`NodalGluing.AuxiliaryAut.finite_isotropy_of_forall_finite_setOf` assembles them. -/
theorem isStable_of_forall_two_lt_encard_specialPoints [I.Boundaryless]
    (h : ∀ v, x.IsTrivialComponent v →
      2 < (x.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard) :
    x.IsStable := fun y₀ ↦ by
  refine NodalGluing.AuxiliaryAut.finite_isotropy_of_forall_finite_setOf fun v ↦ ?_
  by_cases hvt : x.IsTrivialComponent v
  · have := (Diffeomorph.finite_fixingSubgroup_iff_two_lt_encard
      (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) (by simp)).2 (h v hvt)
    exact Set.toFinite _
  by_cases hcyl : v ∈ range x.domain.cylinders
  · obtain ⟨i, rfl⟩ := hcyl
    exact (Set.finite_singleton 1).subset fun φ hφ ↦ x.eq_one_of_normalizationMap_eq y₀ hvt φ hφ
  · exact x.finite_setOf_normalizationMap_eq_of_not_isTrivialComponent y₀ hcyl hvt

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

/-- **The moduli space of Floer trajectories** of type `(σ, p, q)`: the isomorphism classes of
stable trajectories, the quotient of the stable trajectories by isomorphism in the groupoid of
trajectories (`CategoryTheory.isIsomorphicSetoid`). It lives
in `Type 1`, since a trajectory carries the types of components and nodes of its domain.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the
stable trajectories up to isomorphism, as a set without its Gromov topology. -/
def trajectoryModuli (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
    (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))) : Type 1 :=
  Quotient ((isIsomorphicSetoid (Trajectory σ p q)).comap
    (Subtype.val : {x : Trajectory σ p q // x.IsStable} → Trajectory σ p q))

namespace trajectoryModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}

/-- The class of a stable trajectory in the moduli space. -/
def mk (x : Trajectory σ p q) (hx : x.IsStable) : trajectoryModuli σ p q :=
  Quotient.mk _ ⟨x, hx⟩

/-- **Equality of classes.** Two stable trajectories have the same class exactly when they are
isomorphic. -/
theorem mk_eq_mk_iff {x y : Trajectory σ p q} (hx : x.IsStable) (hy : y.IsStable) :
    mk x hx = mk y hy ↔ Nonempty (x ⟶ y) :=
  Quotient.eq.trans ((Setoid.comap_rel _ _ _ _).trans Groupoid.isIsomorphic_iff_nonempty_hom)

/-- Isomorphic stable trajectories have the same class. -/
theorem mk_eq_mk_of_iso {x y : Trajectory σ p q} (hx : x.IsStable) (hy : y.IsStable)
    (e : x ⟶ y) : mk x hx = mk y hy :=
  (mk_eq_mk_iff hx hy).2 ⟨e⟩

/-- **Induction on classes**: a property of all classes of stable trajectories holds once it
holds for the class of each stable trajectory. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : trajectoryModuli σ p q → Prop} (h : ∀ x hx, motive (mk x hx))
    (c : trajectoryModuli σ p q) : motive c :=
  Quotient.ind (fun x ↦ h x.val x.property) c

/-- Every class is the class of a stable trajectory. -/
theorem exists_mk_eq (c : trajectoryModuli σ p q) : ∃ x hx, mk x hx = c :=
  ind (fun x hx ↦ ⟨x, hx, rfl⟩) c

/-- **Functions on the moduli space**, from functions on stable trajectories that take the same
value at isomorphic ones. -/
def lift {β : Sort*} (f : ∀ x : Trajectory σ p q, x.IsStable → β)
    (hf : ∀ x y hx hy, (x ⟶ y) → f x hx = f y hy) : trajectoryModuli σ p q → β :=
  Quotient.lift (fun x ↦ f x.val x.property) fun x y ⟨e⟩ ↦
    hf x.val y.val x.property y.property e.hom

/-- The function `lift f hf` takes the value `f x hx` at the class of `x`. -/
@[simp]
theorem lift_mk {β : Sort*} (f : ∀ x : Trajectory σ p q, x.IsStable → β)
    (hf : ∀ x y hx hy, (x ⟶ y) → f x hx = f y hy) (x : Trajectory σ p q) (hx : x.IsStable) :
    lift f hf (mk x hx) = f x hx :=
  (rfl)

end trajectoryModuli

end Trajectory

end SymplecticGeometry.Floer

end
