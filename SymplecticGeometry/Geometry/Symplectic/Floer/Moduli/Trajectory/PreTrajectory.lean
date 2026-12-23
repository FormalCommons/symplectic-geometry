/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Orbit
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Chain
public import SymplecticGeometry.Topology.Homotopy.AsymptoticCylinderClass
public import SymplecticGeometry.Geometry.Manifold.Flow.Periodic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Iso
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.CylinderExp
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Topology.MapClusterPt
import TauCeti.Algebra.Order.Floor.Ring

/-!
# Pre-trajectories

A pre-trajectory `SymplecticGeometry.Floer.PreTrajectory σ γx γy β`, for a family `σ` of Floer
data over the `n`-simplex, periodic solutions `γx` at the vertex `0` and `γy` at the vertex `n`,
of any classes of loops, and a class of cylinders `β` from the loop of `γy` to the loop of `γx`,
has the data of a Floer trajectory (`SymplecticGeometry.Floer.Trajectory`) and every condition on
them except the two equations: a domain `SymplecticGeometry.Floer.TrajectoryDomain`, a flow line
on the simplex for each cylinder, periodic solutions `γy = γ 0, …, γ (k + 1) = γx` at the ends of
the cylinders, and a continuous map `u` on the punctured domain, smooth on each component, that
converges to the loops of `γ i` and `γ (i + 1)` at the two ends of the cylinder `i`. The classes
of cylinders of its cylinders (`SymplecticGeometry.CylinderClass.ofAsymptotic`), concatenated
along the chain (`SymplecticGeometry.CylinderClass.chain`), with the spherical classes
`SymplecticGeometry.sphericalClass` of the spheres added, give `β`. A Floer trajectory
is a pre-trajectory that solves the Floer equation on its cylinders and whose spheres are
pseudoholomorphic; thickened trajectories solve a perturbed equation instead. Everything here
that does not use the equations serves both.

## Main definitions

* `SymplecticGeometry.Floer.PreTrajectory`: the pre-trajectories of type `(σ, γx, γy, β)`.
* `SymplecticGeometry.Floer.PreTrajectory.loop` and
  `SymplecticGeometry.Floer.PreTrajectory.cylinderClass`: the loop of the periodic solution at a
  puncture, and the class of cylinders of the map of a cylinder.
* `SymplecticGeometry.Floer.PreTrajectory.cylinderMap` and
  `SymplecticGeometry.Floer.PreTrajectory.sphereMap`: the maps of a pre-trajectory on its
  cylinders, in the coordinates `(s, t)`, and on its spheres.
* `SymplecticGeometry.Floer.PreTrajectory.attachedSphereClass`: the sum of the spherical classes
  of the spheres attached to a cylinder.
* `SymplecticGeometry.Floer.PreTrajectory.map`: the map `w = (u, t, ℓ(s))` of a pre-trajectory,
  from its punctured domain to `M × S¹ × Δⁿ`.
* `SymplecticGeometry.Floer.TrajectoryDomain.simplexCoord`: the simplex coordinate on the punctured
  domain given by flow lines of the cylinders; for those of a pre-trajectory it is the third
  component of its map `w` (`SymplecticGeometry.Floer.PreTrajectory.snd_snd_map`).
* `SymplecticGeometry.Floer.PreTrajectory.punctureLoop`: the loop `t ↦ (γ_j(t), t, e_{v_j})` in
  `M × S¹ × Δⁿ` over the puncture `j`, from the loop of `γ j` and the vertex of its Hamiltonian.
* `SymplecticGeometry.Floer.PreTrajectory.Iso`: the isomorphisms of pre-trajectories,
  isomorphisms of their domains as trees of spheres with two marks
  (`SymplecticGeometry.StableCurve.TreeCurve.Iso`, Tau Ceti's `TauCeti.NodalGluing.AuxiliaryIso`)
  that intertwine their maps `w`. They are the arrows of a `CategoryTheory.Groupoid` instance on
  the pre-trajectories of type `(σ, γx, γy, β)`, whose identities, composites and inverses act on the
  domains by those of the isomorphisms of domains
  (`SymplecticGeometry.Floer.PreTrajectory.domainIso_id`,
  `SymplecticGeometry.Floer.PreTrajectory.domainIso_comp` and
  `SymplecticGeometry.Floer.PreTrajectory.domainIso_inv`).
* `SymplecticGeometry.Floer.PreTrajectory.Iso.cylinderShift`: the translation in `s` by which an
  isomorphism of pre-trajectories acts on a cylinder.

## Main results

* `SymplecticGeometry.Floer.PreTrajectory.startVertex_flowLine_zero`,
  `SymplecticGeometry.Floer.PreTrajectory.startVertex_flowLine_succ` and
  `SymplecticGeometry.Floer.PreTrajectory.endVertex_flowLine_last`: the flow lines run from the
  vertex `n` to the vertex `0`, each starting where the one before ends, so that the vertices
  of the orbits decrease along the punctures
  (`SymplecticGeometry.Floer.PreTrajectory.antitone_fst_orbit`).
* `SymplecticGeometry.Floer.PreTrajectory.val_vsub_chain_cylinderClass`: `β` is the concatenation
  of the classes of the cylinders, translated by the classes of the attached spheres.
* `SymplecticGeometry.Floer.PreTrajectory.continuous_map`: the map `w` is continuous.
* `SymplecticGeometry.Floer.TrajectoryDomain.continuous_prod_simplexCoord`: the simplex
  coordinate of flow lines that depend jointly continuously on a parameter of a locally compact
  space is jointly continuous in the parameter and the point.
* `SymplecticGeometry.Floer.PreTrajectory.mapClusterPt_map_cylinderPoint_atBot_iff` and
  `SymplecticGeometry.Floer.PreTrajectory.mapClusterPt_map_cylinderPoint_atTop_iff`: for
  Hausdorff `M`, the cluster points of `w` at the negative and positive ends of the cylinder `i`
  are the points of the loops over the punctures `i` and `i + 1`. Along `atBot ×ˢ 𝓝 t` and
  `atTop ×ˢ 𝓝 t` the map `w` converges to the point at `t` of these loops
  (`SymplecticGeometry.Floer.PreTrajectory.tendsto_map_cylinderPoint_atBot` and
  `SymplecticGeometry.Floer.PreTrajectory.tendsto_map_cylinderPoint_atTop`).
* `SymplecticGeometry.Floer.PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint`,
  `SymplecticGeometry.Floer.PreTrajectory.Iso.cylinderShift_vadd_flowLine` and
  `SymplecticGeometry.Floer.PreTrajectory.Iso.cylinderMap_add_cylinderShift`: on each cylinder an
  isomorphism is a translation `(s, t) ↦ (s + a, t)`, without rotation in `t`
  (`SymplecticGeometry.Floer.PreTrajectory.Iso.snd_cylinderCoord_cylinderScaling`), and it
  carries the flow line and the map of the cylinder along. Identities, inverses and composites
  translate by `0`, by the negative and by the sum
  (`SymplecticGeometry.Floer.PreTrajectory.Iso.cylinderShift_id`,
  `SymplecticGeometry.Floer.PreTrajectory.Iso.cylinderShift_inv` and
  `SymplecticGeometry.Floer.PreTrajectory.Iso.cylinderShift_comp`).
* `PreTrajectory.Iso.simplexCoord_puncturedHomeomorph_of_cylinderShift_vadd`:
  flow lines of the two domains that differ by these translations give simplex coordinates that
  correspond under the isomorphism; the case of the flow lines of `x` and `y` themselves is
  `SymplecticGeometry.Floer.PreTrajectory.Iso.simplexCoord_puncturedHomeomorph`.
* `SymplecticGeometry.Floer.PreTrajectory.Iso.componentDiffeomorph_cylinders_cylinderExp` and
  `SymplecticGeometry.Floer.PreTrajectory.Iso.mfderiv_componentDiffeomorph_cylinders_cylinderExp`:
  the same translation read on the cylinder as a component of the domain, and its differential
  in the coordinates `(s, t)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public noncomputable section

open CategoryTheory Set TauCeti

namespace SymplecticGeometry.Floer

/-! ### The simplex coordinate given by flow lines of the cylinders -/

namespace TrajectoryDomain

variable (D : TrajectoryDomain) {n : ℕ}

/-- The simplex coordinate on the punctured domain of `D` given by flow lines `ℓ` of its
cylinders: the curves `(ℓ i).curve` in `orderPolytope (Fin n)`, read along the cylinders
(`TrajectoryDomain.alongCylinders`), as functions to `Fin n → ℝ`. On the cylinder `i` at the
coordinate `s` it is `(ℓ i).curve s` (`simplexCoord_cylinderPoint`), and it is continuous
(`continuous_simplexCoord`). For the flow lines of a pre-trajectory it is the third component of
its map `w` (`PreTrajectory.snd_snd_map`). -/
def simplexCoord (ℓ : Fin (D.length + 1) → SimplexFlowLine n) (z : D.punctured) : Fin n → ℝ :=
  (D.alongCylinders (fun i s ↦ (ℓ i).curve s) z : orderPolytope (Fin n))

theorem simplexCoord_def (ℓ : Fin (D.length + 1) → SimplexFlowLine n) :
    D.simplexCoord ℓ = fun z : D.punctured ↦
      ((D.alongCylinders (fun i s ↦ (ℓ i).curve s) z : orderPolytope (Fin n)) : Fin n → ℝ) :=
  (rfl)

/-- The simplex coordinate given by flow lines lies in the simplex `orderPolytope (Fin n)`. -/
theorem simplexCoord_mem (ℓ : Fin (D.length + 1) → SimplexFlowLine n) (z : D.punctured) :
    D.simplexCoord ℓ z ∈ orderPolytope (Fin n) := by
  rw [simplexCoord_def]
  exact Subtype.property _

/-- The simplex coordinate given by flow lines, as a point of `orderPolytope (Fin n)`, is the
family of their curves read along the cylinders. -/
theorem mk_simplexCoord (ℓ : Fin (D.length + 1) → SimplexFlowLine n) (z : D.punctured) :
    (⟨D.simplexCoord ℓ z, D.simplexCoord_mem ℓ z⟩ : orderPolytope (Fin n)) =
      D.alongCylinders (fun i s ↦ (ℓ i).curve s) z := by
  ext1
  exact congrFun (D.simplexCoord_def ℓ) z

/-- **The simplex coordinate on a cylinder.** At the class of a point `z ≠ 0` of the cylinder
`i`, the simplex coordinate given by flow lines `ℓ` is `(ℓ i).curve s`, with `s` the first
cylindrical coordinate of `z`, given by `z = e^{2π(s + i t)}`. -/
theorem simplexCoord_mk_cylinders (ℓ : Fin (D.length + 1) → SimplexFlowLine n)
    (i : Fin (D.length + 1)) {z : ℂ} (hz : z ≠ 0) :
    D.simplexCoord ℓ ⟨Quotient.mk _ ⟨D.cylinders i, (z : OnePoint ℂ)⟩,
        D.mk_coe_mem_punctured _ hz⟩ =
      (ℓ i).curve (Complex.cylinderCoord z).1 := by
  rw [simplexCoord_def]
  dsimp only
  rw [alongCylinders_mk_cylinders _ _ _ hz]

/-- At the point with coordinates `(s, t)` of the cylinder `i`, the simplex coordinate given by
flow lines `ℓ` is `(ℓ i).curve s`. -/
@[simp]
theorem simplexCoord_cylinderPoint (ℓ : Fin (D.length + 1) → SimplexFlowLine n)
    (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    D.simplexCoord ℓ (D.cylinderPoint i p) = (ℓ i).curve p.1 := by
  rw [simplexCoord_def]
  dsimp only
  rw [alongCylinders_cylinderPoint]

/-- At the point `z` of a component `v` that is not a cylinder, the simplex coordinate given by
flow lines `ℓ` is the value of the flow line of the cylinder to which `v` is attached, at the
first cylindrical coordinate of the point of attachment of `v`. -/
@[simp]
theorem simplexCoord_spherePoint (ℓ : Fin (D.length + 1) → SimplexFlowLine n) {v : D.V}
    (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    D.simplexCoord ℓ (D.spherePoint hv z) =
      (ℓ (D.attachedIndex v)).curve (OnePoint.cylinderCoord (D.attachmentPoint v)).1 := by
  rw [simplexCoord_def]
  dsimp only
  rw [alongCylinders_spherePoint]

/-- **The simplex coordinate given by flow lines with a parameter.** For a locally compact space
`Y` and flow lines `ℓ y i` whose points `ℓ y i s` depend jointly continuously on `(y, s)`, the
simplex coordinate `(y, z) ↦ simplexCoord (ℓ y) z` is continuous on `Y × C°`. -/
theorem continuous_prod_simplexCoord {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    {ℓ : Y → Fin (D.length + 1) → SimplexFlowLine n}
    (hℓ : ∀ i, Continuous fun p : Y × ℝ ↦ ℓ p.1 i p.2) :
    Continuous fun p : Y × D.punctured ↦ D.simplexCoord (ℓ p.1) p.2 := by
  simp only [simplexCoord_def]
  refine continuous_subtypeVal.comp
    (D.continuous_prod_alongCylinders (c := fun y i s ↦ (ℓ y i).curve s) fun i ↦ ?_)
  exact continuous_induced_rng.2 (by simpa only [Function.comp_def,
    SimplexFlowLine.coe_curve_apply] using hℓ i)

/-- The simplex coordinate given by flow lines is continuous on the punctured domain. -/
@[fun_prop]
theorem continuous_simplexCoord (ℓ : Fin (D.length + 1) → SimplexFlowLine n) :
    Continuous (D.simplexCoord ℓ) :=
  (D.continuous_prod_simplexCoord (Y := Unit) (ℓ := fun _ ↦ ℓ)
    fun i ↦ (ℓ i).continuous.comp continuous_snd)
    |>.comp ((continuous_const (y := ())).prodMk continuous_id)

end TrajectoryDomain

/-! ### Pre-trajectories -/

section PreTrajectory

open Filter
open scoped Manifold Topology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

/-- **A pre-trajectory** of type `(σ, γx, γy, β)`, for a family `σ = (J, H)` of Floer data over
the `n`-simplex, a one-periodic solution `γx` of the Hamiltonian at the vertex `0`, a one-periodic
solution `γy` of the Hamiltonian at the vertex `n`, of any classes of loops, and a class of
cylinders `β` from the loop of `γy` to the loop of `γx`: the data of a Floer trajectory
(`Trajectory`) with every condition on them other than the Floer equation on the cylinders and the
pseudoholomorphy of the spheres. It consists of

* a domain `D = domain`, whose cylinders `D.cylinders i`, `i ≤ k := D.length`, carry the
  coordinates `(s, t)` of `TrajectoryDomain.cylinderPoint`;
* a flow line `ℓ i = flowLine i` on the simplex for each cylinder, possibly constant at a vertex;
* periodic solutions `γ 0, …, γ (k + 1)`, `γ j = orbit j`, each recorded with the vertex of the
  Hamiltonian whose solution it is: `γ 0` is `γy` at the vertex `n`, `γ (k + 1)` is `γx` at the
  vertex `0`, and the vertices of `γ i` and `γ (i + 1)` are the start and end vertices of `ℓ i`,
  so that the flow lines run from the vertex `n` to the vertex `0` (`startVertex_flowLine_zero`,
  `startVertex_flowLine_succ`, `endVertex_flowLine_last`);
* a continuous map `u` to `M` on the punctured domain `D.punctured`;

such that

* on the cylinder `i`, the map `(s, t) ↦ u (D.cylinderPoint i (s, t))` is smooth;
* on every component `v` that is not a cylinder, the map `z ↦ u (D.spherePoint _ z)` from the
  Riemann sphere is smooth;
* on the cylinder `i`, the loops `t ↦ u (D.cylinderPoint i (s, t))` converge, jointly in `t`, to
  the loop of `γ i` as `s → -∞` and to that of `γ (i + 1)` as `s → +∞`, so that the cylinder has
  a class `CylinderClass.ofAsymptotic` from the loop of `γ i` to that of `γ (i + 1)`;
* `β` is the concatenation of these classes (`CylinderClass.chain`) translated by the sum of the
  spherical classes `sphericalClass` of all the spheres: the difference of the two classes, read
  in `H₂(M; ℤ)`, is that sum. Since the translation by a torus class commutes with concatenation,
  this says that `β` is the concatenation of the classes of the cylinders, each with the classes
  of the spheres attached to it added. -/
@[ext]
structure PreTrajectory (σ : JHSimplex ω n)
    (γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1)
    (γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1)
    (β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)) : Type 1 where
  /-- The domain. -/
  domain : TrajectoryDomain
  /-- The flow line on the simplex of each cylinder. -/
  flowLine : Fin (domain.length + 1) → SimplexFlowLine n
  /-- The periodic solutions at the ends of the cylinders, each with the vertex of its
  Hamiltonian. -/
  orbit : Fin (domain.length + 2) →
    Σ v : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH v t)) 1
  orbit_zero : orbit 0 = ⟨Fin.last n, γy⟩
  orbit_last : orbit (Fin.last _) = ⟨0, γx⟩
  fst_orbit_castSucc : ∀ i, (orbit i.castSucc).1 = (flowLine i).startVertex
  fst_orbit_succ : ∀ i, (orbit i.succ).1 = (flowLine i).endVertex
  /-- The map on the punctured domain. -/
  u : domain.punctured → M
  continuous_u : Continuous u
  contMDiff_cylinder : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) fun z ↦ u (domain.cylinderPoint i z)
  contMDiff_sphere : ∀ v (hv : v ∉ range domain.cylinders),
    ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) fun z ↦ u (domain.spherePoint hv z)
  tendsto_atBot : ∀ i (t : unitInterval),
    Tendsto (fun z ↦ u (domain.cylinderPoint i z)) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((periodicSolutionLoop (orbit i.castSucc).2).toLoop t))
  tendsto_atTop : ∀ i (t : unitInterval),
    Tendsto (fun z ↦ u (domain.cylinderPoint i z)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((periodicSolutionLoop (orbit i.succ).2).toLoop t))
  vsub_chain_ofAsymptotic :
    (β -ᵥ (CylinderClass.chain (fun j ↦ periodicSolutionLoop (orbit j).2) fun i ↦
        CylinderClass.ofAsymptotic (continuous_u.comp (domain.continuous_cylinderPoint i))
          (fun s ↦ congrArg u (domain.cylinderPoint_one i s).symm)
          (tendsto_atBot i) (tendsto_atTop i)).cast
        (congrArg (fun o ↦ periodicSolutionLoop o.2) orbit_zero)
        (congrArg (fun o ↦ periodicSolutionLoop o.2) orbit_last)).val =
      (∑ᶠ (v) (hv : v ∉ range domain.cylinders),
        sphericalClass ⟨fun z ↦ u (domain.spherePoint hv z),
          continuous_u.comp (domain.continuous_spherePoint hv)⟩).val

namespace PreTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : PreTrajectory σ γx γy β)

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

/-- The vertices of the orbits decrease along the punctures, from the vertex `n` at the puncture
`0` to the vertex `0` at the last one: each flow line ends at a vertex no larger than its start
vertex. -/
theorem antitone_fst_orbit : Antitone fun j ↦ (x.orbit j).1 :=
  Fin.antitone_iff_succ_le.2 fun i ↦ by
    simpa only [x.fst_orbit_succ, x.fst_orbit_castSucc] using
      (x.flowLine i).endVertex_le_startVertex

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

/-- The map of a cylinder shifted by `c` in `s`, `(s, t) ↦ u_i(c + s, t)`, is smooth. -/
theorem contMDiff_cylinderMap_comp_add (i : Fin (x.domain.length + 1)) (c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) fun w : ℝ × ℝ ↦ x.cylinderMap i (c + w.1, w.2) :=
  (x.contMDiff_cylinderMap i).comp
    ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contMDiff

/-- The map of a cylinder is differentiable at every point. -/
theorem mdifferentiableAt_cylinderMap (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (x.cylinderMap i) z :=
  ((x.contMDiff_cylinderMap i).mdifferentiable (by simp)).mdifferentiableAt

/-! #### The loops at the punctures and the classes of the cylinders -/

/-- **The loop at the puncture `j`**: the loop of the periodic solution `γ j`, as a map from the
circle `AddCircle 1`. -/
def loop (j : Fin (x.domain.length + 2)) : C(AddCircle (1 : ℝ), M) :=
  periodicSolutionLoop (x.orbit j).2

theorem loop_def (j : Fin (x.domain.length + 2)) : x.loop j = periodicSolutionLoop (x.orbit j).2 :=
  (rfl)

/-- The loop at the first puncture is the loop of `γy`. -/
theorem loop_zero : x.loop 0 = periodicSolutionLoop γy := by
  rw [loop_def, x.orbit_zero]

/-- The loop at the last puncture is the loop of `γx`. -/
theorem loop_last : x.loop (Fin.last _) = periodicSolutionLoop γx := by
  rw [loop_def, x.orbit_last]

/-- At `s → -∞` the map of the cylinder `i` converges, jointly in `t`, to the loop of `γ i`. -/
theorem tendsto_cylinderMap_atBot (i : Fin (x.domain.length + 1)) (t : unitInterval) :
    Tendsto (x.cylinderMap i) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 ((x.loop i.castSucc).toLoop t)) := by
  rw [cylinderMap_def, loop_def]
  exact x.tendsto_atBot i t

/-- At `s → +∞` the map of the cylinder `i` converges, jointly in `t`, to the loop of
`γ (i + 1)`. -/
theorem tendsto_cylinderMap_atTop (i : Fin (x.domain.length + 1)) (t : unitInterval) :
    Tendsto (x.cylinderMap i) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ((x.loop i.succ).toLoop t)) := by
  rw [cylinderMap_def, loop_def]
  exact x.tendsto_atTop i t

/-- **The class of the cylinder `i`**: the class of cylinders `CylinderClass.ofAsymptotic` of its
map, from the loop of `γ i` to the loop of `γ (i + 1)`, without the spheres attached to it. -/
def cylinderClass (i : Fin (x.domain.length + 1)) :
    CylinderClass (x.loop i.castSucc) (x.loop i.succ) :=
  CylinderClass.ofAsymptotic (x.continuous_cylinderMap i) (fun s ↦ (x.cylinderMap_one i s).symm)
    (x.tendsto_cylinderMap_atBot i) (x.tendsto_cylinderMap_atTop i)

theorem cylinderClass_def (i : Fin (x.domain.length + 1)) :
    x.cylinderClass i =
      CylinderClass.ofAsymptotic (x.continuous_cylinderMap i)
        (fun s ↦ (x.cylinderMap_one i s).symm)
        (x.tendsto_cylinderMap_atBot i) (x.tendsto_cylinderMap_atTop i) :=
  (rfl)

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

/-- **The class of a pre-trajectory through its levels**: `β` differs from the concatenation of
the classes of the cylinders (`cylinderClass`), read from the loop of `γy` to the loop of `γx`, by
the sum of the classes `attachedSphereClass i` of the spheres attached to the cylinders, in
`H₂(M; ℤ)`. -/
theorem val_vsub_chain_cylinderClass :
    (β -ᵥ (CylinderClass.chain x.loop x.cylinderClass).cast x.loop_zero x.loop_last).val =
      (∑ i, x.attachedSphereClass i).val := by
  rw [sum_attachedSphereClass]
  exact x.vsub_chain_ofAsymptotic

/-! #### The map `w` of a pre-trajectory -/

/-- **The map `w = (u, t, ℓ(s))` of a pre-trajectory**, from the punctured domain to
`M × S¹ × Δⁿ`: its first component is `u`, its second the coordinate `t` of
`TrajectoryDomain.cylinderCoord`, and its third the simplex coordinate given by the flow lines
`ℓ i` of the pre-trajectory (`TrajectoryDomain.simplexCoord`), as a point of
`orderPolytope (Fin n)`. On the cylinder `i` it is `(u, t, ℓ i s)` in the
coordinates `(s, t)` (`map_cylinderPoint`); on a tree of spheres, `s` and `t` are those of its
point of attachment (`map_spherePoint`). It is continuous (`continuous_map`). -/
def map (z : x.domain.punctured) : M × AddCircle (1 : ℝ) × orderPolytope (Fin n) :=
  (x.u z, (x.domain.cylinderCoord z).2,
    ⟨x.domain.simplexCoord x.flowLine z, x.domain.simplexCoord_mem x.flowLine z⟩)

theorem map_def : x.map = fun z ↦ (x.u z, (x.domain.cylinderCoord z).2,
    ⟨x.domain.simplexCoord x.flowLine z, x.domain.simplexCoord_mem x.flowLine z⟩) :=
  (rfl)

theorem map_apply (z : x.domain.punctured) :
    x.map z = (x.u z, (x.domain.cylinderCoord z).2,
      ⟨x.domain.simplexCoord x.flowLine z, x.domain.simplexCoord_mem x.flowLine z⟩) := by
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

/-- The third component of the map `w`, as a function to `Fin n → ℝ`, is the simplex coordinate
given by the flow lines `ℓ i`. -/
@[simp]
theorem snd_snd_map (z : x.domain.punctured) :
    ((x.map z).2.2 : Fin n → ℝ) = x.domain.simplexCoord x.flowLine z := by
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
  rw [map_apply, TrajectoryDomain.cylinderCoord_mk_cylinders]
  exact congrArg _ (congrArg _
    (Subtype.ext (x.domain.simplexCoord_mk_cylinders x.flowLine i hz)))

/-- **The map `w` in the coordinates of a cylinder.** At the point with coordinates `(s, t)` of
the cylinder `i`, the map `w` is `(u, t, ℓ i s)`. -/
@[simp]
theorem map_cylinderPoint (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    x.map (x.domain.cylinderPoint i z) =
      (x.u (x.domain.cylinderPoint i z), (z.2 : AddCircle (1 : ℝ)),
        (x.flowLine i).curve z.1) := by
  rw [map_apply, TrajectoryDomain.cylinderCoord_cylinderPoint]
  exact congrArg _ (congrArg _
    (Subtype.ext (x.domain.simplexCoord_cylinderPoint x.flowLine i z)))

/-- **The map `w` on a tree of spheres.** At the point `z` of a component `v` that is not a
cylinder, the map `w` is `(u, t, ℓ i s)`, where `i` is the cylinder to which `v` is attached and
`(s, t)` are the cylindrical coordinates of its point of attachment. -/
@[simp]
theorem map_spherePoint {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    x.map (x.domain.spherePoint hv z) =
      (x.u (x.domain.spherePoint hv z), (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).2,
        (x.flowLine (x.domain.attachedIndex v)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1) := by
  rw [map_apply, TrajectoryDomain.cylinderCoord_spherePoint]
  exact congrArg _ (congrArg _
    (Subtype.ext (x.domain.simplexCoord_spherePoint x.flowLine hv z)))

/-- The map `w` of a pre-trajectory is continuous on the punctured domain. -/
@[fun_prop]
theorem continuous_map : Continuous x.map := by
  rw [map_def]
  refine x.continuous_u.prodMk (Continuous.prodMk ?_ ?_)
  · exact continuous_snd.comp x.domain.continuous_cylinderCoord
  · exact (x.domain.continuous_simplexCoord x.flowLine).subtype_mk _

/-! #### The map `w` at the ends of the cylinders -/

/-- **The loop over the puncture `j`**, for `j ≤ k + 1`: the loop
`t ↦ (γ_j(t), t, e_{v_j})` in `M × S¹ × Δⁿ`, with `γ_j` the loop of `γ j`
(`loop`) and `e_{v_j}` the vertex of the simplex of its Hamiltonian
(`simplexVertexPt`). At the negative end of the cylinder `i` the map `w` accumulates exactly on
the loop over `i`, and at its positive end on the loop over `i + 1`
(`mapClusterPt_map_cylinderPoint_atBot_iff`, `mapClusterPt_map_cylinderPoint_atTop_iff`). -/
def punctureLoop (j : Fin (x.domain.length + 2)) :
    C(unitInterval, M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) where
  toFun t := ((x.loop j).toLoop t, ((t : ℝ) : AddCircle (1 : ℝ)),
    simplexVertexPt n (x.orbit j).1)
  continuous_toFun := (x.loop j).toLoop.continuous.prodMk
    (((AddCircle.continuous_mk' 1).comp continuous_subtypeVal).prodMk continuous_const)

theorem punctureLoop_apply (j : Fin (x.domain.length + 2)) (t : unitInterval) :
    x.punctureLoop j t = ((x.loop j).toLoop t, ((t : ℝ) : AddCircle (1 : ℝ)),
      simplexVertexPt n (x.orbit j).1) :=
  (rfl)

/-- The first component of the loop over a puncture is the loop of its orbit. -/
@[simp]
theorem fst_punctureLoop (j : Fin (x.domain.length + 2)) (t : unitInterval) :
    (x.punctureLoop j t).1 = (x.loop j).toLoop t := by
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
  rw [fst_snd_punctureLoop, fst_snd_punctureLoop] at h
  rw [punctureLoop_apply, punctureLoop_apply, ContinuousMap.toLoop_apply,
    ContinuousMap.toLoop_apply, mul_one, mul_one, h]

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

/-! #### Isomorphisms of pre-trajectories -/

/-- **An isomorphism of pre-trajectories** `x ⟶ y`, an arrow of the groupoid of pre-trajectories: an
isomorphism `ι` of their domains, as trees of spheres with the marks `x⁻` and `x⁺` (so `ι` carries
`x⁻` to `x⁻` and `x⁺` to `x⁺`), such that `w_y ∘ ι = w_x` on the punctured domain, for the maps
`w = (u, t, ℓ(s))` of the two pre-trajectories (`PreTrajectory.map`). On the punctured domains, `ι`
acts by the restriction of the homeomorphism of glued curves that it induces
(`TrajectoryDomain.puncturedHomeomorph`). The isomorphism of domains
is a `StableCurve.TreeCurve.Iso`, that is Tau Ceti's `NodalGluing.AuxiliaryIso` with no auxiliary
marks: the notion of isomorphism of *Stable curves*, and the one of Tau Ceti's isotropy groups
`NodalGluing.AuxiliaryAut.isotropy`. -/
@[ext]
structure Iso (x y : PreTrajectory σ γx γy β) : Type where
  /-- The isomorphism of the domains. -/
  domainIso : x.domain.toTreeCurve.Iso y.domain.toTreeCurve
  /-- The isomorphism intertwines the maps `w` of the two pre-trajectories. -/
  map_puncturedHomeomorph :
    ∀ z, y.map (TrajectoryDomain.puncturedHomeomorph domainIso z) = x.map z

attribute [simp] Iso.map_puncturedHomeomorph

namespace Iso

variable {x} {y z : PreTrajectory σ γx γy β}

/-- An isomorphism of pre-trajectories intertwines their maps `u`. -/
@[simp]
theorem u_puncturedHomeomorph (e : x.Iso y) (w : x.domain.punctured) :
    y.u (TrajectoryDomain.puncturedHomeomorph e.domainIso w) = x.u w := by
  rw [← fst_map, e.map_puncturedHomeomorph, fst_map]

/-- An isomorphism of pre-trajectories intertwines their simplex coordinates
(`TrajectoryDomain.simplexCoord`). -/
@[simp]
theorem simplexCoord_puncturedHomeomorph (e : x.Iso y) (w : x.domain.punctured) :
    y.domain.simplexCoord y.flowLine (TrajectoryDomain.puncturedHomeomorph e.domainIso w) =
      x.domain.simplexCoord x.flowLine w := by
  rw [← snd_snd_map, e.map_puncturedHomeomorph, snd_snd_map]

end Iso

section Groupoid

variable {x} {y z : PreTrajectory σ γx γy β}

/-- **The groupoid of pre-trajectories** of type `(σ, γx, γy, β)`: its arrows `x ⟶ y` are the
isomorphisms of pre-trajectories `PreTrajectory.Iso x y`. The identities, composites and inverses
act on the domains by the identities, composites and inverses of the isomorphisms of domains
(`domainIso_id`, `domainIso_comp`, `domainIso_inv`). -/
instance : Groupoid.{0} (PreTrajectory σ γx γy β) where
  Hom := Iso
  id x := ⟨NodalGluing.AuxiliaryIso.refl _ _ _, fun w ↦ by simp⟩
  comp e e' := ⟨e.domainIso.trans e'.domainIso, fun w ↦ by simp⟩
  inv e := ⟨e.domainIso.symm, fun w ↦ by simp [← e.map_puncturedHomeomorph]⟩
  id_comp _ := Iso.ext (by simp)
  comp_id _ := Iso.ext (by simp)
  assoc _ _ _ := Iso.ext (by simp [NodalGluing.AuxiliaryIso.trans_assoc])
  inv_comp _ := Iso.ext (by simp)
  comp_inv _ := Iso.ext (by simp)

/-- Two arrows of pre-trajectories are equal when they act in the same way on the domains. -/
@[ext]
theorem hom_ext {e e' : x ⟶ y} (h : Iso.domainIso e = Iso.domainIso e') : e = e' :=
  Iso.ext h

variable (x) in
/-- The identity of a pre-trajectory acts on its domain by the identity. -/
@[simp]
theorem domainIso_id : Iso.domainIso (𝟙 x) = NodalGluing.AuxiliaryIso.refl _ _ _ :=
  (rfl)

/-- A composite of arrows of pre-trajectories acts on the domains by the composite. -/
@[simp]
theorem domainIso_comp (e : x ⟶ y) (e' : y ⟶ z) :
    Iso.domainIso (e ≫ e') = (Iso.domainIso e).trans (Iso.domainIso e') :=
  (rfl)

/-- The inverse of an arrow of pre-trajectories acts on the domains by the inverse. -/
@[simp]
theorem domainIso_inv (e : x ⟶ y) : Iso.domainIso (inv e) = (Iso.domainIso e).symm := by
  rw [← Groupoid.inv_eq_inv]
  -- `Groupoid.inv e` is the field `inv` of the instance above, whose `domainIso` is the inverse.
  rfl

end Groupoid

namespace Iso

variable {x} {y z : PreTrajectory σ γx γy β}

/-! #### On a cylinder, an isomorphism is a translation in `s` -/

/-- **An isomorphism of pre-trajectories does not rotate the cylinders**: the second cylindrical
coordinate `arg a / (2π)` of the unit `a = TrajectoryDomain.cylinderScaling e.domainIso i` by which
it dilates the `i`-th cylinder is `0` in `ℝ / ℤ`. The isomorphism of domains alone may rotate a
cylinder; an isomorphism of pre-trajectories also preserves the coordinate `t`, the second component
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

/-- **The translation in `s`** by which an isomorphism of pre-trajectories acts on the `i`-th
cylinder: the first cylindrical coordinate `log ‖a‖ / (2π)` of the unit `a` by which it dilates
that cylinder (`TrajectoryDomain.cylinderScaling`). In the coordinates `(s, t)` the isomorphism is
`(s, t) ↦ (s + cylinderShift e i, t)` (`puncturedHomeomorph_cylinderPoint`). -/
def cylinderShift (e : x ⟶ y) (i : Fin (x.domain.length + 1)) : ℝ :=
  (Complex.cylinderCoord (TrajectoryDomain.cylinderScaling e.domainIso i : ℂ)).1

theorem cylinderShift_def (e : x ⟶ y) (i : Fin (x.domain.length + 1)) :
    e.cylinderShift i =
      (Complex.cylinderCoord (TrajectoryDomain.cylinderScaling e.domainIso i : ℂ)).1 :=
  (rfl)

/-- The cylindrical coordinates of the unit by which an isomorphism of pre-trajectories dilates the
`i`-th cylinder are `(cylinderShift e i, 0)`. -/
theorem cylinderCoord_cylinderScaling (e : x ⟶ y) (i : Fin (x.domain.length + 1)) :
    Complex.cylinderCoord (TrajectoryDomain.cylinderScaling e.domainIso i : ℂ) =
      (e.cylinderShift i, 0) :=
  Prod.ext (e.cylinderShift_def i).symm (e.snd_cylinderCoord_cylinderScaling i)

/-- The unit by which an isomorphism of pre-trajectories dilates the `i`-th cylinder is
`cylinderExp (cylinderShift e i, 0)`. -/
theorem coe_cylinderScaling_eq_cylinderExp (e : x ⟶ y) (i : Fin (x.domain.length + 1)) :
    (TrajectoryDomain.cylinderScaling e.domainIso i : ℂ) =
      Complex.cylinderExp (e.cylinderShift i, 0) := by
  rw [← cylinderCoord_cylinderScaling, Complex.cylinderExp_cylinderCoord (Units.ne_zero _)]

/-- **On a cylinder, the isomorphism of domains is a translation in `s`.** The restriction of the
isomorphism of domains of `e` to the `i`-th cylinder carries the point with coordinates
`(s, t)` to the point with coordinates `(s + cylinderShift e i, t)`. -/
theorem componentDiffeomorph_cylinders_cylinderExp (e : x ⟶ y) (i : Fin (x.domain.length + 1))
    (q : ℝ × ℝ) :
    e.domainIso.toIso.componentDiffeomorph (x.domain.cylinders i)
        ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) =
      ((Complex.cylinderExp (q.1 + e.cylinderShift i, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
        OnePoint ℂ) := by
  rw [TrajectoryDomain.componentDiffeomorph_cylinders_coe, coe_cylinderScaling_eq_cylinderExp,
    ← Complex.cylinderExp_add, Prod.mk_add_mk, zero_add, add_comm (e.cylinderShift i)]

/-- **The differential on a cylinder of the isomorphism of domains.** At the point with
coordinates `p` of the `i`-th cylinder, the real differential of the restriction of the
isomorphism of domains of `e` to that cylinder, after the differential
`OnePoint.cylinderExpDeriv p` of the coordinates `(s, t) ↦ cylinderExp (s, t)` at `p`, is the
differential of the coordinates at `(p.1 + cylinderShift e i, p.2)`. -/
theorem mfderiv_componentDiffeomorph_cylinders_cylinderExp (e : x ⟶ y)
    (i : Fin (x.domain.length + 1)) (p V : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.domainIso.toIso.componentDiffeomorph (x.domain.cylinders i))
        ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
        (OnePoint.cylinderExpDeriv p V) =
      OnePoint.cylinderExpDeriv (p.1 + e.cylinderShift i, p.2) V := by
  set φ := e.domainIso.toIso.componentDiffeomorph (x.domain.cylinders i)
  set c := e.cylinderShift i
  have hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ
      ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) :=
    e.domainIso.toIso.mdifferentiableAt_componentDiffeomorph_real _ _
  have h1 := hφ.hasMFDerivAt.comp p (OnePoint.hasMFDerivAt_coe_cylinderExp_mk p)
  have hτ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ ↦ (q.1 + c, q.2)) p
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
    have h : (fun q : ℝ × ℝ ↦ (q.1 + c, q.2)) = fun q ↦ q + (c, 0) := by
      funext q
      exact Prod.ext rfl (add_zero _).symm
    rw [h]
    exact ((hasFDerivAt_id p).add_const (c, 0)).hasMFDerivAt
  have h2 := (OnePoint.hasMFDerivAt_coe_cylinderExp_mk (p.1 + c, p.2)).comp p hτ
  have hcomp : (⇑φ ∘ fun q : ℝ × ℝ ↦
      ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) =
      (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
        OnePoint ℂ)) ∘ fun q : ℝ × ℝ ↦ (q.1 + c, q.2) := by
    funext q
    simp only [Function.comp_apply, φ, c, componentDiffeomorph_cylinders_cylinderExp]
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1 (hcomp ▸ h2)) V

/-- **On a cylinder, an isomorphism of pre-trajectories is a translation in `s`.** It carries the
point with coordinates `z = (s, t)` of the `i`-th cylinder of `x` to the point with coordinates
`(s + cylinderShift e i, t)` of the `i`-th cylinder of `y`. -/
theorem puncturedHomeomorph_cylinderPoint (e : x ⟶ y) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    TrajectoryDomain.puncturedHomeomorph e.domainIso (x.domain.cylinderPoint i z) =
      y.domain.cylinderPoint
        (TrajectoryDomain.cylinderIndexEquiv e.domainIso i)
        (z.1 + e.cylinderShift i, z.2) := by
  ext1
  rw [TrajectoryDomain.puncturedHomeomorph_cylinderPoint,
    ← TrajectoryDomain.componentDiffeomorph_cylinders_coe,
    componentDiffeomorph_cylinders_cylinderExp, TrajectoryDomain.coe_cylinderPoint]

/-- **An isomorphism of pre-trajectories intertwines their maps `u` on the spheres**: on a component
`a` that is not a cylinder, the value of `y.u` at the image of `z` under
`e.domainIso.toIso.componentDiffeomorph a` is that of `x.u` at `z`. -/
theorem u_spherePoint (e : x ⟶ y) {a : x.domain.V} (ha : a ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    y.u (y.domain.spherePoint
        ((TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff e.domainIso).not.2 ha)
        (e.domainIso.toIso.componentDiffeomorph a z)) =
      x.u (x.domain.spherePoint ha z) := by
  rw [← TrajectoryDomain.puncturedHomeomorph_spherePoint, u_puncturedHomeomorph]

/-- The translation in `s` by which an isomorphism of pre-trajectories acts on the `i`-th cylinder
is the first coordinate of the image of the point with coordinates `(0, 0)` of that cylinder. -/
theorem cylinderShift_eq_fst_cylinderCoord (e : x ⟶ y)
    (i : Fin (x.domain.length + 1)) :
    e.cylinderShift i = (y.domain.cylinderCoord
      (TrajectoryDomain.puncturedHomeomorph e.domainIso (x.domain.cylinderPoint i (0, 0)))).1 := by
  rw [puncturedHomeomorph_cylinderPoint, TrajectoryDomain.cylinderCoord_cylinderPoint, zero_add]

variable (x) in
/-- The identity of a pre-trajectory translates each cylinder by `0`. -/
@[simp]
theorem cylinderShift_id (i : Fin (x.domain.length + 1)) : cylinderShift (𝟙 x) i = 0 := by
  simp [cylinderShift_def, Complex.cylinderCoord_fst]

/-- A composite of isomorphisms of pre-trajectories translates the `i`-th cylinder by the sum of the
translations of the two isomorphisms, the second one at the image of that cylinder. -/
@[simp]
theorem cylinderShift_comp (e : x ⟶ y) (e' : y ⟶ z) (i : Fin (x.domain.length + 1)) :
    cylinderShift (e ≫ e') i = e.cylinderShift i +
      e'.cylinderShift
        (TrajectoryDomain.cylinderIndexEquiv e.domainIso i) := by
  simp [cylinderShift_def, Complex.cylinderCoord_mul]

/-- The inverse of an isomorphism of pre-trajectories translates the `j`-th cylinder of `y` by the
negative of the translation of the isomorphism on the cylinder of `x` that it comes from. -/
@[simp]
theorem cylinderShift_inv (e : x ⟶ y) (j : Fin (y.domain.length + 1)) :
    cylinderShift (inv e) j = -e.cylinderShift
      ((TrajectoryDomain.cylinderIndexEquiv e.domainIso).symm j) := by
  have h := cylinderShift_comp (inv e) e j
  rw [IsIso.inv_hom_id, cylinderShift_id,
    TrajectoryDomain.cylinderIndexEquiv_congr (inv e).domainIso e.domainIso.symm,
    TrajectoryDomain.cylinderIndexEquiv_symm] at h
  linarith

/-- **An isomorphism of pre-trajectories carries the flow lines along the translation in `s`**: the
flow line of the `i`-th cylinder of `y`, translated by `cylinderShift e i`, is that of `x`. -/
@[simp]
theorem cylinderShift_vadd_flowLine (e : x ⟶ y) (i : Fin (x.domain.length + 1)) :
    e.cylinderShift i +ᵥ
      y.flowLine (TrajectoryDomain.cylinderIndexEquiv e.domainIso i) =
      x.flowLine i := by
  ext1 s
  have h := congrArg (fun w ↦ w.2.2) (e.map_puncturedHomeomorph (x.domain.cylinderPoint i (s, 0)))
  simp only [puncturedHomeomorph_cylinderPoint, map_cylinderPoint] at h
  rw [SimplexFlowLine.vadd_apply, ← SimplexFlowLine.coe_curve_apply,
    ← SimplexFlowLine.coe_curve_apply, h]

/-- **The flow line at a point of attachment under an isomorphism.** For an isomorphism
`e : x ⟶ y` of pre-trajectories, and flow lines `ℓ` of the cylinders of `x` and `ℓ'` of those of
`y` such that `ℓ' i` translated by `cylinderShift e i` is `ℓ i`, take a component `a` of `x` that is
not a cylinder. The curve of the flow line of `x` at the cylinder where `a` is attached, at the
first cylindrical coordinate of the point of attachment, is that of `y` at the corresponding point
for the component `e.domainIso.toIso.vertexEquiv a`. -/
theorem curve_attachmentPoint_vertexEquiv (e : x ⟶ y)
    {ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n}
    {ℓ' : Fin (y.domain.length + 1) → SimplexFlowLine n}
    (hℓ : ∀ i, e.cylinderShift i +ᵥ
      ℓ' (TrajectoryDomain.cylinderIndexEquiv e.domainIso i) = ℓ i)
    {a : x.domain.V} (ha : a ∉ range x.domain.cylinders) :
    (ℓ (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1 =
      (ℓ' (y.domain.attachedIndex (e.domainIso.toIso.vertexEquiv a))).curve
        (OnePoint.cylinderCoord
          (y.domain.attachmentPoint (e.domainIso.toIso.vertexEquiv a))).1 := by
  rw [TrajectoryDomain.cylinderCoord_attachmentPoint_vertexEquiv _ ha,
    cylinderCoord_cylinderScaling, Prod.fst_add,
    TrajectoryDomain.attachedIndex_vertexEquiv, ← SimplexFlowLine.curve_vadd, hℓ]

/-- **An isomorphism of pre-trajectories carries the maps of the cylinders along the translation in
`s`**: the map of the `i`-th cylinder of `y` at `(s + cylinderShift e i, t)` is the map of the
`i`-th cylinder of `x` at `(s, t)`. -/
@[simp]
theorem cylinderMap_add_cylinderShift (e : x ⟶ y) (i : Fin (x.domain.length + 1)) (s t : ℝ) :
    y.cylinderMap
        (TrajectoryDomain.cylinderIndexEquiv e.domainIso i)
        (s + e.cylinderShift i, t) = x.cylinderMap i (s, t) := by
  rw [cylinderMap_apply, cylinderMap_apply, ← u_puncturedHomeomorph e,
    puncturedHomeomorph_cylinderPoint]

/-- **Translated flow lines give the same simplex coordinate through an isomorphism.** For an
isomorphism `e : x ⟶ y` of pre-trajectories and flow lines `ℓ` of the cylinders of `x` and `ℓ'` of
those of `y` such that `ℓ' i`, translated by `cylinderShift e i`, is `ℓ i`, the simplex coordinate
of `ℓ'` at the image of a point of the punctured domain of `x` is that of `ℓ` at the point. -/
theorem simplexCoord_puncturedHomeomorph_of_cylinderShift_vadd (e : x ⟶ y)
    {ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n}
    {ℓ' : Fin (y.domain.length + 1) → SimplexFlowLine n}
    (hℓ : ∀ i, e.cylinderShift i +ᵥ
      ℓ' (TrajectoryDomain.cylinderIndexEquiv e.domainIso i) = ℓ i)
    (w : x.domain.punctured) :
    y.domain.simplexCoord ℓ' (TrajectoryDomain.puncturedHomeomorph e.domainIso w) =
      x.domain.simplexCoord ℓ w := by
  obtain ⟨w, hw⟩ := w
  induction w using Quotient.inductionOn with
  | h z =>
    have hw' := (TrajectoryDomain.puncturedHomeomorph e.domainIso ⟨_, hw⟩).property
    rw [TrajectoryDomain.coe_puncturedHomeomorph_apply,
      NodalGluing.Iso.gluedCurveHomeomorph_mk] at hw'
    rw [TrajectoryDomain.simplexCoord_def, TrajectoryDomain.simplexCoord_def]
    dsimp only
    rw [TrajectoryDomain.coe_puncturedHomeomorph_apply]
    dsimp only
    rw [TrajectoryDomain.alongCylinders_mk_eq _ _ hw, NodalGluing.Iso.gluedCurveHomeomorph_mk,
      TrajectoryDomain.alongCylinders_mk_eq _ _ hw', ← NodalGluing.Iso.gluedCurveHomeomorph_mk,
      TrajectoryDomain.cylinderCoord_gluedCurveHomeomorph_mk _ hw, ← hℓ,
      SimplexFlowLine.curve_vadd,
      ← TrajectoryDomain.attachedIndex_vertexEquiv, NodalGluing.Iso.fst_apply,
      cylinderCoord_cylinderScaling, Prod.fst_add]

end Iso

end PreTrajectory

end PreTrajectory

end SymplecticGeometry.Floer

endA pre-trajectory `SymplecticGeometry.Floer.PreTrajectory σ γx γy β`, for a family `σ` of Floer
data over the `n`-simplex, periodic solutions `γx` at the vertex `0` and `γy` at the vertex `n`,
of any classes of loops, and a class of cylinders `β` from the loop of `γy` to the loop of `γx`,
has the data of a Floer trajectory (`SymplecticGeometry.Floer.Trajectory`) and every condition on
them except the two equations: a domain `SymplecticGeometry.Floer.TrajectoryDomain`, a flow line
on the simplex for each cylinder, periodic solutions `γy = γ 0, …, γ (k + 1) = γx` at the ends of
the cylinders, and a continuous map `u` on the punctured domain, smooth on each component, that
converges to the loops of `γ i` and `γ (i + 1)` at the two ends of the cylinder `i`. The classes
of cylinders of its cylinders (`SymplecticGeometry.CylinderClass.ofAsymptotic`), concatenated
along the chain (`SymplecticGeometry.CylinderClass.chain`), with the spherical classes
`SymplecticGeometry.sphericalClass` of the spheres added, give `β`. A Floer trajectory
is a pre-trajectory that solves the Floer equation on its cylinders and whose spheres are
pseudoholomorphic; thickened trajectories solve a perturbed equation instead. Everything here
that does not use the equations serves both.

## Main definitions

* `SymplecticGeometry.Floer.PreTrajectory`: the pre-trajectories of type `(σ, γx, γy, β)`.
* `SymplecticGeometry.Floer.PreTrajectory.cylinderMap` and
  `SymplecticGeometry.Floer.PreTrajectory.sphereMap`: the maps of a pre-trajectory on its
  cylinders, in the coordinates `(s, t)`, and on its spheres.
* `SymplecticGeometry.Floer.PreTrajectory.attachedSphereClass`: the sum of the spherical classes
  of the spheres attached to a cylinder.
* `SymplecticGeometry.Floer.PreTrajectory.map`: the map `w = (u, t, ℓ(s))` of a pre-trajectory,
  from its punctured domain to `M × S¹ × Δⁿ`.
* `SymplecticGeometry.Floer.TrajectoryDomain.simplexCoord`: the simplex coordinate on the punctured
  domain given by flow lines of the cylinders; for those of a pre-trajectory it is the third
  component of its map `w` (`SymplecticGeometry.Floer.PreTrajectory.snd_snd_map`).
* `SymplecticGeometry.Floer.PreTrajectory.punctureLoop`: the loop `t ↦ (γ_j(t), t, e_{v_j})` in
  `M × S¹ × Δⁿ` over the puncture `j`, from the orbit of `γ j` and the vertex of its Hamiltonian.
* `SymplecticGeometry.Floer.PreTrajectory.Iso`: the isomorphisms of pre-trajectories,
  isomorphisms of their domains as trees of spheres with two marks
  (`SymplecticGeometry.StableCurve.TreeCurve.Iso`, Tau Ceti's `TauCeti.NodalGluing.AuxiliaryIso`)
  that intertwine their maps `w`. They are the arrows of a `CategoryTheory.Groupoid` instance on
  the pre-trajectories of type `(σ, γx, γy, β)`, whose identities, composites and inverses act on the
  domains by those of the isomorphisms of domains
  (`SymplecticGeometry.Floer.PreTrajectory.domainIso_id`,
  `SymplecticGeometry.Floer.PreTrajectory.domainIso_comp` and
  `SymplecticGeometry.Floer.PreTrajectory.domainIso_inv`).
* `SymplecticGeometry.Floer.PreTrajectory.Iso.cylinderShift`: the translation in `s` by which an
  isomorphism of pre-trajectories acts on a cylinder.

## Main results

* `SymplecticGeometry.Floer.PreTrajectory.startVertex_flowLine_zero`,
  `SymplecticGeometry.Floer.PreTrajectory.startVertex_flowLine_succ` and
  `SymplecticGeometry.Floer.PreTrajectory.endVertex_flowLine_last`: the flow lines run from the
  vertex `n` to the vertex `0`, each starting where the one before ends, so that the vertices
  of the orbits decrease along the punctures
  (`SymplecticGeometry.Floer.PreTrajectory.antitone_fst_orbit`).
* `SymplecticGeometry.Floer.PreTrajectory.snd_snd_orbit_succ`: the disc classes along the chain,
  through the maps of the cylinders and of the spheres.
* `SymplecticGeometry.Floer.PreTrajectory.continuous_map`: the map `w` is continuous.
* `SymplecticGeometry.Floer.TrajectoryDomain.continuous_prod_simplexCoord`: the simplex
  coordinate of flow lines that depend jointly continuously on a parameter of a locally compact
  space is jointly continuous in the parameter and the point.
* `SymplecticGeometry.Floer.PreTrajectory.mapClusterPt_map_cylinderPoint_atBot_iff` and
  `SymplecticGeometry.Floer.PreTrajectory.mapClusterPt_map_cylinderPoint_atTop_iff`: for
  Hausdorff `M`, the cluster points of `w` at the negative and positive ends of the cylinder `i`
  are the points of the loops over the punctures `i` and `i + 1`. Along `atBot ×ˢ 𝓝 t` and
  `atTop ×ˢ 𝓝 t` the map `w` converges to the point at `t` of these loops
  (`SymplecticGeometry.Floer.PreTrajectory.tendsto_map_cylinderPoint_atBot` and
  `SymplecticGeometry.Floer.PreTrajectory.tendsto_map_cylinderPoint_atTop`).
* `SymplecticGeometry.Floer.PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint`,
  `SymplecticGeometry.Floer.PreTrajectory.Iso.cylinderShift_vadd_flowLine` and
  `SymplecticGeometry.Floer.PreTrajectory.Iso.cylinderMap_add_cylinderShift`: on each cylinder an
  isomorphism is a translation `(s, t) ↦ (s + a, t)`, without rotation in `t`
  (`SymplecticGeometry.Floer.PreTrajectory.Iso.snd_cylinderCoord_cylinderScaling`), and it
  carries the flow line and the map of the cylinder along. Identities, inverses and composites
  translate by `0`, by the negative and by the sum
  (`SymplecticGeometry.Floer.PreTrajectory.Iso.cylinderShift_id`,
  `SymplecticGeometry.Floer.PreTrajectory.Iso.cylinderShift_inv` and
  `SymplecticGeometry.Floer.PreTrajectory.Iso.cylinderShift_comp`).
* `PreTrajectory.Iso.simplexCoord_puncturedHomeomorph_of_cylinderShift_vadd`:
  flow lines of the two domains that differ by these translations give simplex coordinates that
  correspond under the isomorphism; the case of the flow lines of `x` and `y` themselves is
  `SymplecticGeometry.Floer.PreTrajectory.Iso.simplexCoord_puncturedHomeomorph`.
* `SymplecticGeometry.Floer.PreTrajectory.Iso.componentDiffeomorph_cylinders_cylinderExp` and
  `SymplecticGeometry.Floer.PreTrajectory.Iso.mfderiv_componentDiffeomorph_cylinders_cylinderExp`:
  the same translation read on the cylinder as a component of the domain, and its differential
  in the coordinates `(s, t)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public noncomputable section

open CategoryTheory Set TauCeti

namespace SymplecticGeometry.Floer

/-! ### The simplex coordinate given by flow lines of the cylinders -/

namespace TrajectoryDomain

variable (D : TrajectoryDomain) {n : ℕ}

/-- The simplex coordinate on the punctured domain of `D` given by flow lines `ℓ` of its
cylinders: the curves `(ℓ i).curve` in `orderPolytope (Fin n)`, read along the cylinders
(`TrajectoryDomain.alongCylinders`), as functions to `Fin n → ℝ`. On the cylinder `i` at the
coordinate `s` it is `(ℓ i).curve s` (`simplexCoord_cylinderPoint`), and it is continuous
(`continuous_simplexCoord`). For the flow lines of a pre-trajectory it is the third component of
its map `w` (`PreTrajectory.snd_snd_map`). -/
def simplexCoord (ℓ : Fin (D.length + 1) → SimplexFlowLine n) (z : D.punctured) : Fin n → ℝ :=
  (D.alongCylinders (fun i s ↦ (ℓ i).curve s) z : orderPolytope (Fin n))

theorem simplexCoord_def (ℓ : Fin (D.length + 1) → SimplexFlowLine n) :
    D.simplexCoord ℓ = fun z : D.punctured ↦
      ((D.alongCylinders (fun i s ↦ (ℓ i).curve s) z : orderPolytope (Fin n)) : Fin n → ℝ) :=
  (rfl)

/-- The simplex coordinate given by flow lines lies in the simplex `orderPolytope (Fin n)`. -/
theorem simplexCoord_mem (ℓ : Fin (D.length + 1) → SimplexFlowLine n) (z : D.punctured) :
    D.simplexCoord ℓ z ∈ orderPolytope (Fin n) := by
  rw [simplexCoord_def]
  exact Subtype.property _

/-- The simplex coordinate given by flow lines, as a point of `orderPolytope (Fin n)`, is the
family of their curves read along the cylinders. -/
theorem mk_simplexCoord (ℓ : Fin (D.length + 1) → SimplexFlowLine n) (z : D.punctured) :
    (⟨D.simplexCoord ℓ z, D.simplexCoord_mem ℓ z⟩ : orderPolytope (Fin n)) =
      D.alongCylinders (fun i s ↦ (ℓ i).curve s) z := by
  ext1
  exact congrFun (D.simplexCoord_def ℓ) z

/-- **The simplex coordinate on a cylinder.** At the class of a point `z ≠ 0` of the cylinder
`i`, the simplex coordinate given by flow lines `ℓ` is `(ℓ i).curve s`, with `s` the first
cylindrical coordinate of `z`, given by `z = e^{2π(s + i t)}`. -/
theorem simplexCoord_mk_cylinders (ℓ : Fin (D.length + 1) → SimplexFlowLine n)
    (i : Fin (D.length + 1)) {z : ℂ} (hz : z ≠ 0) :
    D.simplexCoord ℓ ⟨Quotient.mk _ ⟨D.cylinders i, (z : OnePoint ℂ)⟩,
        D.mk_coe_mem_punctured _ hz⟩ =
      (ℓ i).curve (Complex.cylinderCoord z).1 := by
  rw [simplexCoord_def]
  dsimp only
  rw [alongCylinders_mk_cylinders _ _ _ hz]

/-- At the point with coordinates `(s, t)` of the cylinder `i`, the simplex coordinate given by
flow lines `ℓ` is `(ℓ i).curve s`. -/
@[simp]
theorem simplexCoord_cylinderPoint (ℓ : Fin (D.length + 1) → SimplexFlowLine n)
    (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    D.simplexCoord ℓ (D.cylinderPoint i p) = (ℓ i).curve p.1 := by
  rw [simplexCoord_def]
  dsimp only
  rw [alongCylinders_cylinderPoint]

/-- At the point `z` of a component `v` that is not a cylinder, the simplex coordinate given by
flow lines `ℓ` is the value of the flow line of the cylinder to which `v` is attached, at the
first cylindrical coordinate of the point of attachment of `v`. -/
@[simp]
theorem simplexCoord_spherePoint (ℓ : Fin (D.length + 1) → SimplexFlowLine n) {v : D.V}
    (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    D.simplexCoord ℓ (D.spherePoint hv z) =
      (ℓ (D.attachedIndex v)).curve (OnePoint.cylinderCoord (D.attachmentPoint v)).1 := by
  rw [simplexCoord_def]
  dsimp only
  rw [alongCylinders_spherePoint]

/-- **The simplex coordinate given by flow lines with a parameter.** For a locally compact space
`Y` and flow lines `ℓ y i` whose points `ℓ y i s` depend jointly continuously on `(y, s)`, the
simplex coordinate `(y, z) ↦ simplexCoord (ℓ y) z` is continuous on `Y × C°`. -/
theorem continuous_prod_simplexCoord {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    {ℓ : Y → Fin (D.length + 1) → SimplexFlowLine n}
    (hℓ : ∀ i, Continuous fun p : Y × ℝ ↦ ℓ p.1 i p.2) :
    Continuous fun p : Y × D.punctured ↦ D.simplexCoord (ℓ p.1) p.2 := by
  simp only [simplexCoord_def]
  refine continuous_subtypeVal.comp
    (D.continuous_prod_alongCylinders (c := fun y i s ↦ (ℓ y i).curve s) fun i ↦ ?_)
  exact continuous_induced_rng.2 (by simpa only [Function.comp_def,
    SimplexFlowLine.coe_curve_apply] using hℓ i)

/-- The simplex coordinate given by flow lines is continuous on the punctured domain. -/
@[fun_prop]
theorem continuous_simplexCoord (ℓ : Fin (D.length + 1) → SimplexFlowLine n) :
    Continuous (D.simplexCoord ℓ) :=
  (D.continuous_prod_simplexCoord (Y := Unit) (ℓ := fun _ ↦ ℓ)
    fun i ↦ (ℓ i).continuous.comp continuous_snd)
    |>.comp ((continuous_const (y := ())).prodMk continuous_id)

end TrajectoryDomain

/-! ### Pre-trajectories -/

section PreTrajectory

open Filter
open scoped Manifold Topology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

/-- **A pre-trajectory** of type `(σ, γx, γy, β)`, for a family `σ = (J, H)` of Floer data over
the `n`-simplex, a one-periodic solution `γx` of the Hamiltonian at the vertex `0`, a one-periodic
solution `γy` of the Hamiltonian at the vertex `n`, of any classes of loops, and a class of
cylinders `β` from the loop of `γy` to the loop of `γx`: the data of a Floer trajectory
(`Trajectory`) with every condition on them other than the Floer equation on the cylinders and the
pseudoholomorphy of the spheres. It consists of

* a domain `D = domain`, whose cylinders `D.cylinders i`, `i ≤ k := D.length`, carry the
  coordinates `(s, t)` of `TrajectoryDomain.cylinderPoint`;
* a flow line `ℓ i = flowLine i` on the simplex for each cylinder, possibly constant at a vertex;
* periodic solutions `γ 0, …, γ (k + 1)`, `γ j = orbit j`, each recorded with the vertex of the
  Hamiltonian whose solution it is: `γ 0` is `γy` at the vertex `n`, `γ (k + 1)` is `γx` at the
  vertex `0`, and the vertices of `γ i` and `γ (i + 1)` are the start and end vertices of `ℓ i`,
  so that the flow lines run from the vertex `n` to the vertex `0` (`startVertex_flowLine_zero`,
  `startVertex_flowLine_succ`, `endVertex_flowLine_last`);
* a continuous map `u` to `M` on the punctured domain `D.punctured`;

such that

* on the cylinder `i`, the map `(s, t) ↦ u (D.cylinderPoint i (s, t))` is smooth;
* on every component `v` that is not a cylinder, the map `z ↦ u (D.spherePoint _ z)` from the
  Riemann sphere is smooth;
* on the cylinder `i`, the loops `t ↦ u (D.cylinderPoint i (s, t))` converge, jointly in `t`, to
  the loop of `γ i` as `s → -∞` and to that of `γ (i + 1)` as `s → +∞`, so that the cylinder has
  a class `CylinderClass.ofAsymptotic` from the loop of `γ i` to that of `γ (i + 1)`;
* `β` is the concatenation of these classes (`CylinderClass.chain`) translated by the sum of the
  spherical classes `sphericalClass` of all the spheres: the difference of the two classes, read
  in `H₂(M; ℤ)`, is that sum. Since the translation by a torus class commutes with concatenation,
  this says that `β` is the concatenation of the classes of the cylinders, each with the classes
  of the spheres attached to it added. -/
@[ext]
structure PreTrajectory (σ : JHSimplex ω n)
    (γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1)
    (γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1)
    (β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)) : Type 1 where
  /-- The domain. -/
  domain : TrajectoryDomain
  /-- The flow line on the simplex of each cylinder. -/
  flowLine : Fin (domain.length + 1) → SimplexFlowLine n
  /-- The periodic solutions at the ends of the cylinders, each with the vertex of its
  Hamiltonian. -/
  orbit : Fin (domain.length + 2) →
    Σ v : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH v t)) 1
  orbit_zero : orbit 0 = ⟨Fin.last n, γy⟩
  orbit_last : orbit (Fin.last _) = ⟨0, γx⟩
  fst_orbit_castSucc : ∀ i, (orbit i.castSucc).1 = (flowLine i).startVertex
  fst_orbit_succ : ∀ i, (orbit i.succ).1 = (flowLine i).endVertex
  /-- The map on the punctured domain. -/
  u : domain.punctured → M
  continuous_u : Continuous u
  contMDiff_cylinder : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) fun z ↦ u (domain.cylinderPoint i z)
  contMDiff_sphere : ∀ v (hv : v ∉ range domain.cylinders),
    ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) fun z ↦ u (domain.spherePoint hv z)
  tendsto_atBot : ∀ i (t : unitInterval),
    Tendsto (fun z ↦ u (domain.cylinderPoint i z)) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((periodicSolutionLoop (orbit i.castSucc).2).toLoop t))
  tendsto_atTop : ∀ i (t : unitInterval),
    Tendsto (fun z ↦ u (domain.cylinderPoint i z)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((periodicSolutionLoop (orbit i.succ).2).toLoop t))
  vsub_chain_ofAsymptotic :
    (β -ᵥ (CylinderClass.chain (fun j ↦ periodicSolutionLoop (orbit j).2) fun i ↦
        CylinderClass.ofAsymptotic (continuous_u.comp (domain.continuous_cylinderPoint i))
          (fun s ↦ congrArg u (domain.cylinderPoint_one i s).symm)
          (tendsto_atBot i) (tendsto_atTop i)).cast
        (congrArg (fun o ↦ periodicSolutionLoop o.2) orbit_zero)
        (congrArg (fun o ↦ periodicSolutionLoop o.2) orbit_last)).val =
      (∑ᶠ (v) (hv : v ∉ range domain.cylinders),
        sphericalClass ⟨fun z ↦ u (domain.spherePoint hv z),
          continuous_u.comp (domain.continuous_spherePoint hv)⟩).val

namespace PreTrajectory

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : PreTrajectory σ γx γy β)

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

/-- The vertices of the orbits decrease along the punctures, from the vertex `n` at the puncture
`0` to the vertex `0` at the last one: each flow line ends at a vertex no larger than its start
vertex. -/
theorem antitone_fst_orbit : Antitone fun j ↦ (x.orbit j).1 :=
  Fin.antitone_iff_succ_le.2 fun i ↦ by
    simpa only [x.fst_orbit_succ, x.fst_orbit_castSucc] using
      (x.flowLine i).endVertex_le_startVertex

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

/-- The map of a cylinder shifted by `c` in `s`, `(s, t) ↦ u_i(c + s, t)`, is smooth. -/
theorem contMDiff_cylinderMap_comp_add (i : Fin (x.domain.length + 1)) (c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) fun w : ℝ × ℝ ↦ x.cylinderMap i (c + w.1, w.2) :=
  (x.contMDiff_cylinderMap i).comp
    ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contMDiff

/-- The map of a cylinder is differentiable at every point. -/
theorem mdifferentiableAt_cylinderMap (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (x.cylinderMap i) z :=
  ((x.contMDiff_cylinderMap i).mdifferentiable (by simp)).mdifferentiableAt

/-! #### The loops at the punctures and the classes of the cylinders -/

/-- **The loop at the puncture `j`**: the loop of the periodic solution `γ j`, as a map from the
circle `AddCircle 1`. -/
def loop (j : Fin (x.domain.length + 2)) : C(AddCircle (1 : ℝ), M) :=
  periodicSolutionLoop (x.orbit j).2

theorem loop_def (j : Fin (x.domain.length + 2)) : x.loop j = periodicSolutionLoop (x.orbit j).2 :=
  (rfl)

/-- The loop at the first puncture is the loop of `γy`. -/
theorem loop_zero : x.loop 0 = periodicSolutionLoop γy := by
  rw [loop_def, x.orbit_zero]

/-- The loop at the last puncture is the loop of `γx`. -/
theorem loop_last : x.loop (Fin.last _) = periodicSolutionLoop γx := by
  rw [loop_def, x.orbit_last]

/-- At `s → -∞` the map of the cylinder `i` converges, jointly in `t`, to the loop of `γ i`. -/
theorem tendsto_cylinderMap_atBot (i : Fin (x.domain.length + 1)) (t : unitInterval) :
    Tendsto (x.cylinderMap i) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 ((x.loop i.castSucc).toLoop t)) := by
  rw [cylinderMap_def, loop_def]
  exact x.tendsto_atBot i t

/-- At `s → +∞` the map of the cylinder `i` converges, jointly in `t`, to the loop of
`γ (i + 1)`. -/
theorem tendsto_cylinderMap_atTop (i : Fin (x.domain.length + 1)) (t : unitInterval) :
    Tendsto (x.cylinderMap i) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ((x.loop i.succ).toLoop t)) := by
  rw [cylinderMap_def, loop_def]
  exact x.tendsto_atTop i t

/-- **The class of the cylinder `i`**: the class of cylinders `CylinderClass.ofAsymptotic` of its
map, from the loop of `γ i` to the loop of `γ (i + 1)`, without the spheres attached to it. -/
def cylinderClass (i : Fin (x.domain.length + 1)) :
    CylinderClass (x.loop i.castSucc) (x.loop i.succ) :=
  CylinderClass.ofAsymptotic (x.continuous_cylinderMap i) (fun s ↦ (x.cylinderMap_one i s).symm)
    (x.tendsto_cylinderMap_atBot i) (x.tendsto_cylinderMap_atTop i)

theorem cylinderClass_def (i : Fin (x.domain.length + 1)) :
    x.cylinderClass i =
      CylinderClass.ofAsymptotic (x.continuous_cylinderMap i)
        (fun s ↦ (x.cylinderMap_one i s).symm)
        (x.tendsto_cylinderMap_atBot i) (x.tendsto_cylinderMap_atTop i) :=
  (rfl)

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

/-- **The class of a pre-trajectory through its levels**: `β` differs from the concatenation of
the classes of the cylinders (`cylinderClass`), read from the loop of `γy` to the loop of `γx`, by
the sum of the classes `attachedSphereClass i` of the spheres attached to the cylinders, in
`H₂(M; ℤ)`. -/
theorem val_vsub_chain_cylinderClass :
    (β -ᵥ (CylinderClass.chain x.loop x.cylinderClass).cast x.loop_zero x.loop_last).val =
      (∑ i, x.attachedSphereClass i).val := by
  rw [sum_attachedSphereClass]
  exact x.vsub_chain_ofAsymptotic

/-! #### The map `w` of a pre-trajectory -/

/-- **The map `w = (u, t, ℓ(s))` of a pre-trajectory**, from the punctured domain to
`M × S¹ × Δⁿ`: its first component is `u`, its second the coordinate `t` of
`TrajectoryDomain.cylinderCoord`, and its third the simplex coordinate given by the flow lines
`ℓ i` of the pre-trajectory (`TrajectoryDomain.simplexCoord`), as a point of
`orderPolytope (Fin n)`. On the cylinder `i` it is `(u, t, ℓ i s)` in the
coordinates `(s, t)` (`map_cylinderPoint`); on a tree of spheres, `s` and `t` are those of its
point of attachment (`map_spherePoint`). It is continuous (`continuous_map`). -/
def map (z : x.domain.punctured) : M × AddCircle (1 : ℝ) × orderPolytope (Fin n) :=
  (x.u z, (x.domain.cylinderCoord z).2,
    ⟨x.domain.simplexCoord x.flowLine z, x.domain.simplexCoord_mem x.flowLine z⟩)

theorem map_def : x.map = fun z ↦ (x.u z, (x.domain.cylinderCoord z).2,
    ⟨x.domain.simplexCoord x.flowLine z, x.domain.simplexCoord_mem x.flowLine z⟩) :=
  (rfl)

theorem map_apply (z : x.domain.punctured) :
    x.map z = (x.u z, (x.domain.cylinderCoord z).2,
      ⟨x.domain.simplexCoord x.flowLine z, x.domain.simplexCoord_mem x.flowLine z⟩) := by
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

/-- The third component of the map `w`, as a function to `Fin n → ℝ`, is the simplex coordinate
given by the flow lines `ℓ i`. -/
@[simp]
theorem snd_snd_map (z : x.domain.punctured) :
    ((x.map z).2.2 : Fin n → ℝ) = x.domain.simplexCoord x.flowLine z := by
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
  rw [map_apply, TrajectoryDomain.cylinderCoord_mk_cylinders]
  exact congrArg _ (congrArg _
    (Subtype.ext (x.domain.simplexCoord_mk_cylinders x.flowLine i hz)))

/-- **The map `w` in the coordinates of a cylinder.** At the point with coordinates `(s, t)` of
the cylinder `i`, the map `w` is `(u, t, ℓ i s)`. -/
@[simp]
theorem map_cylinderPoint (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    x.map (x.domain.cylinderPoint i z) =
      (x.u (x.domain.cylinderPoint i z), (z.2 : AddCircle (1 : ℝ)),
        (x.flowLine i).curve z.1) := by
  rw [map_apply, TrajectoryDomain.cylinderCoord_cylinderPoint]
  exact congrArg _ (congrArg _
    (Subtype.ext (x.domain.simplexCoord_cylinderPoint x.flowLine i z)))

/-- **The map `w` on a tree of spheres.** At the point `z` of a component `v` that is not a
cylinder, the map `w` is `(u, t, ℓ i s)`, where `i` is the cylinder to which `v` is attached and
`(s, t)` are the cylindrical coordinates of its point of attachment. -/
@[simp]
theorem map_spherePoint {v : x.domain.V} (hv : v ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    x.map (x.domain.spherePoint hv z) =
      (x.u (x.domain.spherePoint hv z), (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).2,
        (x.flowLine (x.domain.attachedIndex v)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint v)).1) := by
  rw [map_apply, TrajectoryDomain.cylinderCoord_spherePoint]
  exact congrArg _ (congrArg _
    (Subtype.ext (x.domain.simplexCoord_spherePoint x.flowLine hv z)))

/-- The map `w` of a pre-trajectory is continuous on the punctured domain. -/
@[fun_prop]
theorem continuous_map : Continuous x.map := by
  rw [map_def]
  refine x.continuous_u.prodMk (Continuous.prodMk ?_ ?_)
  · exact continuous_snd.comp x.domain.continuous_cylinderCoord
  · exact (x.domain.continuous_simplexCoord x.flowLine).subtype_mk _

/-! #### The map `w` at the ends of the cylinders -/

/-- **The loop over the puncture `j`**, for `j ≤ k + 1`: the loop
`t ↦ (γ_j(t), t, e_{v_j})` in `M × S¹ × Δⁿ`, with `γ_j` the loop of `γ j`
(`loop`) and `e_{v_j}` the vertex of the simplex of its Hamiltonian
(`simplexVertexPt`). At the negative end of the cylinder `i` the map `w` accumulates exactly on
the loop over `i`, and at its positive end on the loop over `i + 1`
(`mapClusterPt_map_cylinderPoint_atBot_iff`, `mapClusterPt_map_cylinderPoint_atTop_iff`). -/
def punctureLoop (j : Fin (x.domain.length + 2)) :
    C(unitInterval, M × AddCircle (1 : ℝ) × orderPolytope (Fin n)) where
  toFun t := ((x.loop j).toLoop t, ((t : ℝ) : AddCircle (1 : ℝ)),
    simplexVertexPt n (x.orbit j).1)
  continuous_toFun := (x.loop j).toLoop.continuous.prodMk
    (((AddCircle.continuous_mk' 1).comp continuous_subtypeVal).prodMk continuous_const)

theorem punctureLoop_apply (j : Fin (x.domain.length + 2)) (t : unitInterval) :
    x.punctureLoop j t = ((x.loop j).toLoop t, ((t : ℝ) : AddCircle (1 : ℝ)),
      simplexVertexPt n (x.orbit j).1) :=
  (rfl)

/-- The first component of the loop over a puncture is the loop of its orbit. -/
@[simp]
theorem fst_punctureLoop (j : Fin (x.domain.length + 2)) (t : unitInterval) :
    (x.punctureLoop j t).1 = (x.loop j).toLoop t := by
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
  rw [fst_snd_punctureLoop, fst_snd_punctureLoop] at h
  rw [punctureLoop_apply, punctureLoop_apply, ContinuousMap.toLoop_apply,
    ContinuousMap.toLoop_apply, mul_one, mul_one, h]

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

/-! #### Isomorphisms of pre-trajectories -/

/-- **An isomorphism of pre-trajectories** `x ⟶ y`, an arrow of the groupoid of pre-trajectories: an
isomorphism `ι` of their domains, as trees of spheres with the marks `x⁻` and `x⁺` (so `ι` carries
`x⁻` to `x⁻` and `x⁺` to `x⁺`), such that `w_y ∘ ι = w_x` on the punctured domain, for the maps
`w = (u, t, ℓ(s))` of the two pre-trajectories (`PreTrajectory.map`). On the punctured domains, `ι`
acts by the restriction of the homeomorphism of glued curves that it induces
(`TrajectoryDomain.puncturedHomeomorph`). The isomorphism of domains
is a `StableCurve.TreeCurve.Iso`, that is Tau Ceti's `NodalGluing.AuxiliaryIso` with no auxiliary
marks: the notion of isomorphism of *Stable curves*, and the one of Tau Ceti's isotropy groups
`NodalGluing.AuxiliaryAut.isotropy`. -/
@[ext]
structure Iso (x y : PreTrajectory σ γx γy β) : Type where
  /-- The isomorphism of the domains. -/
  domainIso : x.domain.toTreeCurve.Iso y.domain.toTreeCurve
  /-- The isomorphism intertwines the maps `w` of the two pre-trajectories. -/
  map_puncturedHomeomorph :
    ∀ z, y.map (TrajectoryDomain.puncturedHomeomorph domainIso z) = x.map z

attribute [simp] Iso.map_puncturedHomeomorph

namespace Iso

variable {x} {y z : PreTrajectory σ γx γy β}

/-- An isomorphism of pre-trajectories intertwines their maps `u`. -/
@[simp]
theorem u_puncturedHomeomorph (e : x.Iso y) (w : x.domain.punctured) :
    y.u (TrajectoryDomain.puncturedHomeomorph e.domainIso w) = x.u w := by
  rw [← fst_map, e.map_puncturedHomeomorph, fst_map]

/-- An isomorphism of pre-trajectories intertwines their simplex coordinates
(`TrajectoryDomain.simplexCoord`). -/
@[simp]
theorem simplexCoord_puncturedHomeomorph (e : x.Iso y) (w : x.domain.punctured) :
    y.domain.simplexCoord y.flowLine (TrajectoryDomain.puncturedHomeomorph e.domainIso w) =
      x.domain.simplexCoord x.flowLine w := by
  rw [← snd_snd_map, e.map_puncturedHomeomorph, snd_snd_map]

end Iso

section Groupoid

variable {x} {y z : PreTrajectory σ γx γy β}

/-- **The groupoid of pre-trajectories** of type `(σ, γx, γy, β)`: its arrows `x ⟶ y` are the
isomorphisms of pre-trajectories `PreTrajectory.Iso x y`. The identities, composites and inverses
act on the domains by the identities, composites and inverses of the isomorphisms of domains
(`domainIso_id`, `domainIso_comp`, `domainIso_inv`). -/
instance : Groupoid.{0} (PreTrajectory σ γx γy β) where
  Hom := Iso
  id x := ⟨NodalGluing.AuxiliaryIso.refl _ _ _, fun w ↦ by simp⟩
  comp e e' := ⟨e.domainIso.trans e'.domainIso, fun w ↦ by simp⟩
  inv e := ⟨e.domainIso.symm, fun w ↦ by simp [← e.map_puncturedHomeomorph]⟩
  id_comp _ := Iso.ext (by simp)
  comp_id _ := Iso.ext (by simp)
  assoc _ _ _ := Iso.ext (by simp [NodalGluing.AuxiliaryIso.trans_assoc])
  inv_comp _ := Iso.ext (by simp)
  comp_inv _ := Iso.ext (by simp)

/-- Two arrows of pre-trajectories are equal when they act in the same way on the domains. -/
@[ext]
theorem hom_ext {e e' : x ⟶ y} (h : Iso.domainIso e = Iso.domainIso e') : e = e' :=
  Iso.ext h

variable (x) in
/-- The identity of a pre-trajectory acts on its domain by the identity. -/
@[simp]
theorem domainIso_id : Iso.domainIso (𝟙 x) = NodalGluing.AuxiliaryIso.refl _ _ _ :=
  (rfl)

/-- A composite of arrows of pre-trajectories acts on the domains by the composite. -/
@[simp]
theorem domainIso_comp (e : x ⟶ y) (e' : y ⟶ z) :
    Iso.domainIso (e ≫ e') = (Iso.domainIso e).trans (Iso.domainIso e') :=
  (rfl)

/-- The inverse of an arrow of pre-trajectories acts on the domains by the inverse. -/
@[simp]
theorem domainIso_inv (e : x ⟶ y) : Iso.domainIso (inv e) = (Iso.domainIso e).symm := by
  rw [← Groupoid.inv_eq_inv]
  -- `Groupoid.inv e` is the field `inv` of the instance above, whose `domainIso` is the inverse.
  rfl

end Groupoid

namespace Iso

variable {x} {y z : PreTrajectory σ γx γy β}

/-! #### On a cylinder, an isomorphism is a translation in `s` -/

/-- **An isomorphism of pre-trajectories does not rotate the cylinders**: the second cylindrical
coordinate `arg a / (2π)` of the unit `a = TrajectoryDomain.cylinderScaling e.domainIso i` by which
it dilates the `i`-th cylinder is `0` in `ℝ / ℤ`. The isomorphism of domains alone may rotate a
cylinder; an isomorphism of pre-trajectories also preserves the coordinate `t`, the second component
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

/-- **The translation in `s`** by which an isomorphism of pre-trajectories acts on the `i`-th
cylinder: the first cylindrical coordinate `log ‖a‖ / (2π)` of the unit `a` by which it dilates
that cylinder (`TrajectoryDomain.cylinderScaling`). In the coordinates `(s, t)` the isomorphism is
`(s, t) ↦ (s + cylinderShift e i, t)` (`puncturedHomeomorph_cylinderPoint`). -/
def cylinderShift (e : x ⟶ y) (i : Fin (x.domain.length + 1)) : ℝ :=
  (Complex.cylinderCoord (TrajectoryDomain.cylinderScaling e.domainIso i : ℂ)).1

theorem cylinderShift_def (e : x ⟶ y) (i : Fin (x.domain.length + 1)) :
    e.cylinderShift i =
      (Complex.cylinderCoord (TrajectoryDomain.cylinderScaling e.domainIso i : ℂ)).1 :=
  (rfl)

/-- The cylindrical coordinates of the unit by which an isomorphism of pre-trajectories dilates the
`i`-th cylinder are `(cylinderShift e i, 0)`. -/
theorem cylinderCoord_cylinderScaling (e : x ⟶ y) (i : Fin (x.domain.length + 1)) :
    Complex.cylinderCoord (TrajectoryDomain.cylinderScaling e.domainIso i : ℂ) =
      (e.cylinderShift i, 0) :=
  Prod.ext (e.cylinderShift_def i).symm (e.snd_cylinderCoord_cylinderScaling i)

/-- The unit by which an isomorphism of pre-trajectories dilates the `i`-th cylinder is
`cylinderExp (cylinderShift e i, 0)`. -/
theorem coe_cylinderScaling_eq_cylinderExp (e : x ⟶ y) (i : Fin (x.domain.length + 1)) :
    (TrajectoryDomain.cylinderScaling e.domainIso i : ℂ) =
      Complex.cylinderExp (e.cylinderShift i, 0) := by
  rw [← cylinderCoord_cylinderScaling, Complex.cylinderExp_cylinderCoord (Units.ne_zero _)]

/-- **On a cylinder, the isomorphism of domains is a translation in `s`.** The restriction of the
isomorphism of domains of `e` to the `i`-th cylinder carries the point with coordinates
`(s, t)` to the point with coordinates `(s + cylinderShift e i, t)`. -/
theorem componentDiffeomorph_cylinders_cylinderExp (e : x ⟶ y) (i : Fin (x.domain.length + 1))
    (q : ℝ × ℝ) :
    e.domainIso.toIso.componentDiffeomorph (x.domain.cylinders i)
        ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) =
      ((Complex.cylinderExp (q.1 + e.cylinderShift i, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
        OnePoint ℂ) := by
  rw [TrajectoryDomain.componentDiffeomorph_cylinders_coe, coe_cylinderScaling_eq_cylinderExp,
    ← Complex.cylinderExp_add, Prod.mk_add_mk, zero_add, add_comm (e.cylinderShift i)]

/-- **The differential on a cylinder of the isomorphism of domains.** At the point with
coordinates `p` of the `i`-th cylinder, the real differential of the restriction of the
isomorphism of domains of `e` to that cylinder, after the differential
`OnePoint.cylinderExpDeriv p` of the coordinates `(s, t) ↦ cylinderExp (s, t)` at `p`, is the
differential of the coordinates at `(p.1 + cylinderShift e i, p.2)`. -/
theorem mfderiv_componentDiffeomorph_cylinders_cylinderExp (e : x ⟶ y)
    (i : Fin (x.domain.length + 1)) (p V : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.domainIso.toIso.componentDiffeomorph (x.domain.cylinders i))
        ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
        (OnePoint.cylinderExpDeriv p V) =
      OnePoint.cylinderExpDeriv (p.1 + e.cylinderShift i, p.2) V := by
  set φ := e.domainIso.toIso.componentDiffeomorph (x.domain.cylinders i)
  set c := e.cylinderShift i
  have hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ
      ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) :=
    e.domainIso.toIso.mdifferentiableAt_componentDiffeomorph_real _ _
  have h1 := hφ.hasMFDerivAt.comp p (OnePoint.hasMFDerivAt_coe_cylinderExp_mk p)
  have hτ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ ↦ (q.1 + c, q.2)) p
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
    have h : (fun q : ℝ × ℝ ↦ (q.1 + c, q.2)) = fun q ↦ q + (c, 0) := by
      funext q
      exact Prod.ext rfl (add_zero _).symm
    rw [h]
    exact ((hasFDerivAt_id p).add_const (c, 0)).hasMFDerivAt
  have h2 := (OnePoint.hasMFDerivAt_coe_cylinderExp_mk (p.1 + c, p.2)).comp p hτ
  have hcomp : (⇑φ ∘ fun q : ℝ × ℝ ↦
      ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)) =
      (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
        OnePoint ℂ)) ∘ fun q : ℝ × ℝ ↦ (q.1 + c, q.2) := by
    funext q
    simp only [Function.comp_apply, φ, c, componentDiffeomorph_cylinders_cylinderExp]
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1 (hcomp ▸ h2)) V

/-- **On a cylinder, an isomorphism of pre-trajectories is a translation in `s`.** It carries the
point with coordinates `z = (s, t)` of the `i`-th cylinder of `x` to the point with coordinates
`(s + cylinderShift e i, t)` of the `i`-th cylinder of `y`. -/
theorem puncturedHomeomorph_cylinderPoint (e : x ⟶ y) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    TrajectoryDomain.puncturedHomeomorph e.domainIso (x.domain.cylinderPoint i z) =
      y.domain.cylinderPoint
        (TrajectoryDomain.cylinderIndexEquiv e.domainIso i)
        (z.1 + e.cylinderShift i, z.2) := by
  ext1
  rw [TrajectoryDomain.puncturedHomeomorph_cylinderPoint,
    ← TrajectoryDomain.componentDiffeomorph_cylinders_coe,
    componentDiffeomorph_cylinders_cylinderExp, TrajectoryDomain.coe_cylinderPoint]

/-- **An isomorphism of pre-trajectories intertwines their maps `u` on the spheres**: on a component
`a` that is not a cylinder, the value of `y.u` at the image of `z` under
`e.domainIso.toIso.componentDiffeomorph a` is that of `x.u` at `z`. -/
theorem u_spherePoint (e : x ⟶ y) {a : x.domain.V} (ha : a ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    y.u (y.domain.spherePoint
        ((TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff e.domainIso).not.2 ha)
        (e.domainIso.toIso.componentDiffeomorph a z)) =
      x.u (x.domain.spherePoint ha z) := by
  rw [← TrajectoryDomain.puncturedHomeomorph_spherePoint, u_puncturedHomeomorph]

/-- The translation in `s` by which an isomorphism of pre-trajectories acts on the `i`-th cylinder
is the first coordinate of the image of the point with coordinates `(0, 0)` of that cylinder. -/
theorem cylinderShift_eq_fst_cylinderCoord (e : x ⟶ y)
    (i : Fin (x.domain.length + 1)) :
    e.cylinderShift i = (y.domain.cylinderCoord
      (TrajectoryDomain.puncturedHomeomorph e.domainIso (x.domain.cylinderPoint i (0, 0)))).1 := by
  rw [puncturedHomeomorph_cylinderPoint, TrajectoryDomain.cylinderCoord_cylinderPoint, zero_add]

variable (x) in
/-- The identity of a pre-trajectory translates each cylinder by `0`. -/
@[simp]
theorem cylinderShift_id (i : Fin (x.domain.length + 1)) : cylinderShift (𝟙 x) i = 0 := by
  simp [cylinderShift_def, Complex.cylinderCoord_fst]

/-- A composite of isomorphisms of pre-trajectories translates the `i`-th cylinder by the sum of the
translations of the two isomorphisms, the second one at the image of that cylinder. -/
@[simp]
theorem cylinderShift_comp (e : x ⟶ y) (e' : y ⟶ z) (i : Fin (x.domain.length + 1)) :
    cylinderShift (e ≫ e') i = e.cylinderShift i +
      e'.cylinderShift
        (TrajectoryDomain.cylinderIndexEquiv e.domainIso i) := by
  simp [cylinderShift_def, Complex.cylinderCoord_mul]

/-- The inverse of an isomorphism of pre-trajectories translates the `j`-th cylinder of `y` by the
negative of the translation of the isomorphism on the cylinder of `x` that it comes from. -/
@[simp]
theorem cylinderShift_inv (e : x ⟶ y) (j : Fin (y.domain.length + 1)) :
    cylinderShift (inv e) j = -e.cylinderShift
      ((TrajectoryDomain.cylinderIndexEquiv e.domainIso).symm j) := by
  have h := cylinderShift_comp (inv e) e j
  rw [IsIso.inv_hom_id, cylinderShift_id,
    TrajectoryDomain.cylinderIndexEquiv_congr (inv e).domainIso e.domainIso.symm,
    TrajectoryDomain.cylinderIndexEquiv_symm] at h
  linarith

/-- **An isomorphism of pre-trajectories carries the flow lines along the translation in `s`**: the
flow line of the `i`-th cylinder of `y`, translated by `cylinderShift e i`, is that of `x`. -/
@[simp]
theorem cylinderShift_vadd_flowLine (e : x ⟶ y) (i : Fin (x.domain.length + 1)) :
    e.cylinderShift i +ᵥ
      y.flowLine (TrajectoryDomain.cylinderIndexEquiv e.domainIso i) =
      x.flowLine i := by
  ext1 s
  have h := congrArg (fun w ↦ w.2.2) (e.map_puncturedHomeomorph (x.domain.cylinderPoint i (s, 0)))
  simp only [puncturedHomeomorph_cylinderPoint, map_cylinderPoint] at h
  rw [SimplexFlowLine.vadd_apply, ← SimplexFlowLine.coe_curve_apply,
    ← SimplexFlowLine.coe_curve_apply, h]

/-- **The flow line at a point of attachment under an isomorphism.** For an isomorphism
`e : x ⟶ y` of pre-trajectories, and flow lines `ℓ` of the cylinders of `x` and `ℓ'` of those of
`y` such that `ℓ' i` translated by `cylinderShift e i` is `ℓ i`, take a component `a` of `x` that is
not a cylinder. The curve of the flow line of `x` at the cylinder where `a` is attached, at the
first cylindrical coordinate of the point of attachment, is that of `y` at the corresponding point
for the component `e.domainIso.toIso.vertexEquiv a`. -/
theorem curve_attachmentPoint_vertexEquiv (e : x ⟶ y)
    {ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n}
    {ℓ' : Fin (y.domain.length + 1) → SimplexFlowLine n}
    (hℓ : ∀ i, e.cylinderShift i +ᵥ
      ℓ' (TrajectoryDomain.cylinderIndexEquiv e.domainIso i) = ℓ i)
    {a : x.domain.V} (ha : a ∉ range x.domain.cylinders) :
    (ℓ (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1 =
      (ℓ' (y.domain.attachedIndex (e.domainIso.toIso.vertexEquiv a))).curve
        (OnePoint.cylinderCoord
          (y.domain.attachmentPoint (e.domainIso.toIso.vertexEquiv a))).1 := by
  rw [TrajectoryDomain.cylinderCoord_attachmentPoint_vertexEquiv _ ha,
    cylinderCoord_cylinderScaling, Prod.fst_add,
    TrajectoryDomain.attachedIndex_vertexEquiv, ← SimplexFlowLine.curve_vadd, hℓ]

/-- **An isomorphism of pre-trajectories carries the maps of the cylinders along the translation in
`s`**: the map of the `i`-th cylinder of `y` at `(s + cylinderShift e i, t)` is the map of the
`i`-th cylinder of `x` at `(s, t)`. -/
@[simp]
theorem cylinderMap_add_cylinderShift (e : x ⟶ y) (i : Fin (x.domain.length + 1)) (s t : ℝ) :
    y.cylinderMap
        (TrajectoryDomain.cylinderIndexEquiv e.domainIso i)
        (s + e.cylinderShift i, t) = x.cylinderMap i (s, t) := by
  rw [cylinderMap_apply, cylinderMap_apply, ← u_puncturedHomeomorph e,
    puncturedHomeomorph_cylinderPoint]

/-- **Translated flow lines give the same simplex coordinate through an isomorphism.** For an
isomorphism `e : x ⟶ y` of pre-trajectories and flow lines `ℓ` of the cylinders of `x` and `ℓ'` of
those of `y` such that `ℓ' i`, translated by `cylinderShift e i`, is `ℓ i`, the simplex coordinate
of `ℓ'` at the image of a point of the punctured domain of `x` is that of `ℓ` at the point. -/
theorem simplexCoord_puncturedHomeomorph_of_cylinderShift_vadd (e : x ⟶ y)
    {ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n}
    {ℓ' : Fin (y.domain.length + 1) → SimplexFlowLine n}
    (hℓ : ∀ i, e.cylinderShift i +ᵥ
      ℓ' (TrajectoryDomain.cylinderIndexEquiv e.domainIso i) = ℓ i)
    (w : x.domain.punctured) :
    y.domain.simplexCoord ℓ' (TrajectoryDomain.puncturedHomeomorph e.domainIso w) =
      x.domain.simplexCoord ℓ w := by
  obtain ⟨w, hw⟩ := w
  induction w using Quotient.inductionOn with
  | h z =>
    have hw' := (TrajectoryDomain.puncturedHomeomorph e.domainIso ⟨_, hw⟩).property
    rw [TrajectoryDomain.coe_puncturedHomeomorph_apply,
      NodalGluing.Iso.gluedCurveHomeomorph_mk] at hw'
    rw [TrajectoryDomain.simplexCoord_def, TrajectoryDomain.simplexCoord_def]
    dsimp only
    rw [TrajectoryDomain.coe_puncturedHomeomorph_apply]
    dsimp only
    rw [TrajectoryDomain.alongCylinders_mk_eq _ _ hw, NodalGluing.Iso.gluedCurveHomeomorph_mk,
      TrajectoryDomain.alongCylinders_mk_eq _ _ hw', ← NodalGluing.Iso.gluedCurveHomeomorph_mk,
      TrajectoryDomain.cylinderCoord_gluedCurveHomeomorph_mk _ hw, ← hℓ,
      SimplexFlowLine.curve_vadd,
      ← TrajectoryDomain.attachedIndex_vertexEquiv, NodalGluing.Iso.fst_apply,
      cylinderCoord_cylinderScaling, Prod.fst_add]

end Iso

end PreTrajectory

end PreTrajectory

end SymplecticGeometry.Floer

end
