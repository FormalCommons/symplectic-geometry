/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Module
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Orbit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
import SymplecticGeometry.Algebra.Torsor.Sigma

/-!
# The generators over the simplices of Floer data and the triple of a trajectory

Pardon's thickened moduli spaces of Floer trajectories [Pardon2016, §10.1] form a flow category
diagram over the semisimplicial set of the simplices of Floer data, `Floer.jh ω` of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic`. Its generators over a vertex,
a family of Floer data `z` over the `0`-simplex, are the capped orbits
`Floer.DiscCappedOrbit ω (z.vertexH 0)` of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Orbit`, with their grading and their action
for the form `ω`. A trajectory of type `(σ, p, q)` starts from a family `σ` over the `n`-simplex,
a capped orbit `p` of the Hamiltonian at the vertex `0` and a capped orbit `q` of that at the vertex
`n`; this file reads such data as a triple of these generators.

## Main definitions

* `Floer.orbitGenerators hω harea hc`: the generators over `SSet.toSemiSSet.obj (jh ω)`. Of the
  arguments of `Floer.DiscCappedOrbit.action`, the closed two-form is fixed to `ω`, with its
  smoothness and closedness from the symplectic form `hω`; the area homomorphism `area` on
  `H₂(M; ℤ)` and its agreement `harea` with the integral of `ω` over spheres stay parameters. Of
  those of `Floer.DiscCappedOrbit.grading`, the first Chern number `chern` and its agreement `hc`
  with that of `ω` stay parameters. The smoothness in time and in `M` of the Hamiltonians at the
  vertex, and of their vector fields, that both ask for comes from the fields of `Floer.JHSimplex`
  (`Floer.JHSimplex.contMDiff_vertexH`,
  `Floer.JHSimplex.contMDiff_hamiltonianVectorField_neg_vertexH`). The spherical classes act on
  the generators over each vertex, freely, and raise the grading by `2 c₁(h)` and the action by
  the area of `h` (`Floer.gr_orbitGenerators_vadd`, `Floer.a_orbitGenerators_vadd`): a shift by
  an additive function of `h` added on the left, the form of the fields `gr_vadd` and `a_vadd` of
  `FlowCategoryDiagram.EquivariantStructure`.
* `Floer.trajectoryTriple hω harea hc σ p q h`: the triple with simplex `σ` and ends `p` and `q`.
  The vertex `i` of `σ` as a simplex of `jh ω` carries the Hamiltonian `σ.vertexH i`
  (`Floer.vertexH_jhObjEquiv_vertex`, from `Floer.JHSimplex.vertexH_pullback`), along which `p`
  and `q` are carried to generators over the first and the last vertex. Its hypothesis `h` is
  `Floer.TrajectoryActionLT hω harea σ p q`: when `σ` is a vertex, `p` has less action than `q`.
* `Floer.orbitGeneratorsEquiv hω harea hc σ p q h v`: the generators over the vertex `v` of the
  simplex of that triple are the capped orbits of `σ.vertexH v`, with the same action and
  grading (`Floer.action_orbitGeneratorsEquiv`, `Floer.grading_orbitGeneratorsEquiv`); it reads
  the two ends of the triple as `p` and `q`. Its sum over the vertices,
  `Floer.orbitGeneratorsSigmaEquiv`, reads a pair of a vertex and a generator over it, such as a
  cut pair of a stratum, as a pair of the type of the orbits of a pre-trajectory.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open AlgebraicTopology CategoryTheory HomotopyGroup Opposite Simplicial TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

open SemiSSet

variable {E H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

/-- The vertex `i` of a family `σ` of Floer data over the `n`-simplex, read as a simplex of the
semisimplicial set of `jh ω`, is the pullback of `σ` along the vertex `i` of `⦋n⦌`. -/
theorem jhObjEquiv_vertex (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    jhObjEquiv ω 0 (vertex (X := SSet.toSemiSSet.obj (jh ω)) ((jhObjEquiv ω n).symm σ) i) =
      σ.pullback (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) := by
  -- The vertex `i` of `SSet.toSemiSSet.obj (jh ω)` is the action of
  -- `SimplexCategory.const ⦋0⦌ ⦋n⦌ i` (`SSet.toSemiSSet_vertex`).
  simp [jhObjEquiv_map_apply]

/-- The vertex `i` of a family `σ` of Floer data, read as a simplex of the semisimplicial set of
`jh ω`, carries the Hamiltonian of `σ` at the vertex `i`. -/
theorem vertexH_jhObjEquiv_vertex (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    (jhObjEquiv ω 0
      (vertex (X := SSet.toSemiSSet.obj (jh ω)) ((jhObjEquiv ω n).symm σ) i)).vertexH 0 =
      σ.vertexH i := by
  rw [jhObjEquiv_vertex, JHSimplex.vertexH_pullback, SimplexCategory.const_apply]

variable [I.Boundaryless] [CompactSpace M] [T2Space M] (hω : ω.IsSymplectic)
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  (harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a)
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  (hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a)

include hω harea hc in
/-- The **generators over the simplices of Floer data**: over a vertex `z` of
`SSet.toSemiSSet.obj (jh ω)`, a family of Floer data over the `0`-simplex, the capped orbits of the
Hamiltonian at the vertex of `jhObjEquiv ω 0 z`, graded by `DiscCappedOrbit.grading` for
the first Chern number `chern` (`hc`), and with the action `DiscCappedOrbit.action` for the
closed form `ω` and the area `area` of spherical classes (`harea`).

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the capped orbits
with their grading and action as the generators over the vertices of the simplices of data. -/
@[expose] noncomputable def orbitGenerators : Generators.{0} (SSet.toSemiSSet.obj (jh ω)) where
  P z := DiscCappedOrbit ω ((jhObjEquiv ω 0 z).vertexH 0)
  gr {z} p := DiscCappedOrbit.grading
    ((jhObjEquiv ω 0 z).contMDiff_hamiltonianVectorField_neg_vertexH 0) hω
    (fun t ↦ ((jhObjEquiv ω 0 z).contMDiff_vertexH 0 t).of_le ENat.LEInfty.out) chern hc p
  a {z} p := DiscCappedOrbit.action
    ((jhObjEquiv ω 0 z).contMDiff_hamiltonianVectorField_neg_vertexH 0)
    (SmoothForm.isSmoothForm_of_leInfty ω 1) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
    harea p

variable {hω harea hc}

theorem P_orbitGenerators (z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)) :
    (orbitGenerators hω harea hc).P z = DiscCappedOrbit ω ((jhObjEquiv ω 0 z).vertexH 0) :=
  (rfl)

theorem gr_orbitGenerators {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    (p : (orbitGenerators hω harea hc).P z) :
    (orbitGenerators hω harea hc).gr p = DiscCappedOrbit.grading
      ((jhObjEquiv ω 0 z).contMDiff_hamiltonianVectorField_neg_vertexH 0) hω
      (fun t ↦ ((jhObjEquiv ω 0 z).contMDiff_vertexH 0 t).of_le ENat.LEInfty.out) chern hc p :=
  (rfl)

theorem a_orbitGenerators {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    (p : (orbitGenerators hω harea hc).P z) :
    (orbitGenerators hω harea hc).a p = DiscCappedOrbit.action
      ((jhObjEquiv ω 0 z).contMDiff_hamiltonianVectorField_neg_vertexH 0)
      (SmoothForm.isSmoothForm_of_leInfty ω 1) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea p :=
  (rfl)

/-- The spherical classes act on the generators over each vertex, as on the capped orbits. -/
noncomputable instance (z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)) :
    AddAction (sphericalClasses M 1) ((orbitGenerators hω harea hc).P z) :=
  inferInstanceAs (AddAction _ (DiscCappedOrbit ω ((jhObjEquiv ω 0 z).vertexH 0)))

/-- The spherical classes act freely on the generators over each vertex. -/
instance (z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)) :
    IsCancelVAdd (sphericalClasses M 1) ((orbitGenerators hω harea hc).P z) :=
  inferInstanceAs (IsCancelVAdd _ (DiscCappedOrbit ω ((jhObjEquiv ω 0 z).vertexH 0)))

/-- **The recapping law of the grading** on the generators: a spherical class `h` raises the
grading by `2 c₁(h)`. -/
@[simp]
theorem gr_orbitGenerators_vadd {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    (h : sphericalClasses M 1) (p : (orbitGenerators hω harea hc).P z) :
    (orbitGenerators hω harea hc).gr (h +ᵥ p) =
      2 * chern h + (orbitGenerators hω harea hc).gr p := by
  rw [gr_orbitGenerators, gr_orbitGenerators]
  -- The action of `h` on the generators is that on the sigma type `DiscCappedOrbit`, which acts
  -- on the disc class `p.2`.
  exact (DiscCappedOrbit.grading_vadd _ _ _ _ _ p.1 h p.2).trans (add_comm _ _)

/-- **The recapping law of the action** on the generators: a spherical class `h` raises the action
by the area of `h`. -/
@[simp]
theorem a_orbitGenerators_vadd {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    (h : sphericalClasses M 1) (p : (orbitGenerators hω harea hc).P z) :
    (orbitGenerators hω harea hc).a (h +ᵥ p) = area h + (orbitGenerators hω harea hc).a p := by
  rw [a_orbitGenerators, a_orbitGenerators]
  -- The action of `h` on the generators is that on the sigma type `DiscCappedOrbit`, which acts
  -- on the disc class `p.2`.
  exact (DiscCappedOrbit.action_vadd _ _ _ _ p.1 h p.2).trans (add_comm _ _)

/-- A generator over `z` that is heterogeneously equal to a capped orbit `p'` of a Hamiltonian
`H'` equal to that of `z` has the grading of `p'`. -/
theorem gr_orbitGenerators_eq_of_heq {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    {H' : ℝ → M → ℝ} (e : (jhObjEquiv ω 0 z).vertexH 0 = H')
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H' p.1) p.2⟩ : TangentBundle I M)))
    (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H' t)) {p : (orbitGenerators hω harea hc).P z}
    {p' : DiscCappedOrbit ω H'} (hp : p ≍ p') :
    (orbitGenerators hω harea hc).gr p = DiscCappedOrbit.grading hX hω hH chern hc p' :=
  DiscCappedOrbit.grading_congr_heq _ hω _ chern hc hX hH e hp

/-- A generator over `z` that is heterogeneously equal to a capped orbit `p'` of a Hamiltonian
`H'` equal to that of `z` has the action of `p'`. -/
theorem a_orbitGenerators_eq_of_heq {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    {H' : ℝ → M → ℝ} (e : (jhObjEquiv ω 0 z).vertexH 0 = H')
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H' p.1) p.2⟩ : TangentBundle I M)))
    {p : (orbitGenerators hω harea hc).P z} {p' : DiscCappedOrbit ω H'} (hp : p ≍ p') :
    (orbitGenerators hω harea hc).a p = DiscCappedOrbit.action hX
      (SmoothForm.isSmoothForm_of_leInfty ω 1) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea p' :=
  DiscCappedOrbit.action_congr_heq _ _ _ harea hX e hp

variable (hω harea hc)

/-- The **action condition** on the ends of a trajectory of type `(σ, p, q)`: when `σ` is a
vertex (`n = 0`), the capped orbit `p` has less action than `q`, for the closed form `ω` and
the area `area` of spherical classes (`harea`). It is the hypothesis `h` of `trajectoryTriple`. -/
def TrajectoryActionLT (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
    (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))) : Prop :=
  n = 0 →
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0)
      (SmoothForm.isSmoothForm_of_leInfty ω 1) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea p <
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n))
      (SmoothForm.isSmoothForm_of_leInfty ω 1) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea q

theorem trajectoryActionLT_def (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
    (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))) :
    TrajectoryActionLT hω harea σ p q ↔
      (n = 0 →
        DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0)
          (SmoothForm.isSmoothForm_of_leInfty ω 1) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
          harea p <
        DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n))
          (SmoothForm.isSmoothForm_of_leInfty ω 1) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
          harea q) :=
  (Iff.rfl)

/-- The **triple of a trajectory** of type `(σ, p, q)`: the triple of `orbitGenerators` with
simplex `σ`, a family of Floer data over the `n`-simplex, and ends the capped orbit `p` of the
Hamiltonian at the vertex `0` and the capped orbit `q` of that at the vertex `n`, carried to
generators over the first and the last vertex of `σ` along `vertexH_jhObjEquiv_vertex`. When `σ`
is a vertex, the action of `p` is less than that of `q` (`h`). -/
@[expose] noncomputable def trajectoryTriple (σ : JHSimplex ω n)
    (p : DiscCappedOrbit ω (σ.vertexH 0)) (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n)))
    (h : TrajectoryActionLT hω harea σ p q) :
    Triple (orbitGenerators hω harea hc) where
  n := n
  σ := (jhObjEquiv ω n).symm σ
  p := cast (congrArg (DiscCappedOrbit ω) (vertexH_jhObjEquiv_vertex σ 0).symm) p
  q := cast (congrArg (DiscCappedOrbit ω) (vertexH_jhObjEquiv_vertex σ (Fin.last n)).symm) q
  lt hn :=
    (a_orbitGenerators_eq_of_heq (vertexH_jhObjEquiv_vertex σ 0) _ (cast_heq _ p)).trans_lt
      (((trajectoryActionLT_def hω harea σ p q).1 h hn).trans_eq (a_orbitGenerators_eq_of_heq
        (vertexH_jhObjEquiv_vertex σ (Fin.last n)) _ (cast_heq _ q)).symm)

variable {hω harea hc} (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
  (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n)))
  (h : TrajectoryActionLT hω harea σ p q)

@[simp]
theorem n_trajectoryTriple : (trajectoryTriple hω harea hc σ p q h).n = n :=
  (rfl)

@[simp]
theorem σ_trajectoryTriple :
    (trajectoryTriple hω harea hc σ p q h).σ = (jhObjEquiv ω n).symm σ :=
  (rfl)

/-- The family of Floer data of the triple of a trajectory is `σ`. -/
theorem jhObjEquiv_σ_trajectoryTriple :
    jhObjEquiv ω n (trajectoryTriple hω harea hc σ p q h).σ = σ :=
  Equiv.apply_symm_apply _ σ

theorem p_trajectoryTriple_heq : (trajectoryTriple hω harea hc σ p q h).p ≍ p :=
  cast_heq _ p

theorem q_trajectoryTriple_heq : (trajectoryTriple hω harea hc σ p q h).q ≍ q :=
  cast_heq _ q

/-- The first end of the triple of a trajectory has the action of `p`. -/
@[simp]
theorem a_p_trajectoryTriple :
    (orbitGenerators hω harea hc).a (trajectoryTriple hω harea hc σ p q h).p =
      DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0)
        (SmoothForm.isSmoothForm_of_leInfty ω 1) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
        harea p :=
  a_orbitGenerators_eq_of_heq (vertexH_jhObjEquiv_vertex σ 0) _ (p_trajectoryTriple_heq σ p q h)

/-- The last end of the triple of a trajectory has the action of `q`. -/
@[simp]
theorem a_q_trajectoryTriple :
    (orbitGenerators hω harea hc).a (trajectoryTriple hω harea hc σ p q h).q =
      DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n))
        (SmoothForm.isSmoothForm_of_leInfty ω 1) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
        harea q :=
  a_orbitGenerators_eq_of_heq (vertexH_jhObjEquiv_vertex σ (Fin.last n)) _
    (q_trajectoryTriple_heq σ p q h)

/-- The first end of the triple of a trajectory has the grading of `p`. -/
@[simp]
theorem gr_p_trajectoryTriple :
    (orbitGenerators hω harea hc).gr (trajectoryTriple hω harea hc σ p q h).p =
      DiscCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0) hω
        (fun t ↦ (σ.contMDiff_vertexH 0 t).of_le ENat.LEInfty.out) chern hc p :=
  gr_orbitGenerators_eq_of_heq (vertexH_jhObjEquiv_vertex σ 0) _ _
    (p_trajectoryTriple_heq σ p q h)

/-- The last end of the triple of a trajectory has the grading of `q`. -/
@[simp]
theorem gr_q_trajectoryTriple :
    (orbitGenerators hω harea hc).gr (trajectoryTriple hω harea hc σ p q h).q =
      DiscCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n)) hω
        (fun t ↦ (σ.contMDiff_vertexH (Fin.last n) t).of_le ENat.LEInfty.out) chern hc q :=
  gr_orbitGenerators_eq_of_heq (vertexH_jhObjEquiv_vertex σ (Fin.last n)) _ _
    (q_trajectoryTriple_heq σ p q h)

variable (hω harea hc) in
/-- The generators over the vertex `v` of the simplex of the triple of a trajectory of type
`(σ, p, q)` are the capped orbits of the Hamiltonian of `σ` at the vertex `v`: the Hamiltonian
there is `σ.vertexH v` (`vertexH_jhObjEquiv_vertex`). -/
noncomputable def orbitGeneratorsEquiv (v : Fin (n + 1)) :
    (orbitGenerators hω harea hc).P (vertex (trajectoryTriple hω harea hc σ p q h).σ v) ≃
      DiscCappedOrbit ω (σ.vertexH v) :=
  Equiv.cast ((P_orbitGenerators _).trans
    (congrArg (DiscCappedOrbit ω) (vertexH_jhObjEquiv_vertex σ v)))

variable (hω harea hc) in
/-- The pairs of a vertex of the simplex of the triple of a trajectory of type `(σ, p, q)` and a
generator over it, such as the cut pairs of its strata, are the pairs of a vertex `v` and a capped
orbit of `σ.vertexH v`, the type of the orbits of a pre-trajectory, through
`orbitGeneratorsEquiv` at each vertex. -/
noncomputable def orbitGeneratorsSigmaEquiv :
    (Σ v : Fin ((trajectoryTriple hω harea hc σ p q h).n + 1),
        (orbitGenerators hω harea hc).P (vertex (trajectoryTriple hω harea hc σ p q h).σ v)) ≃
      Σ v : Fin (n + 1), DiscCappedOrbit ω (σ.vertexH v) :=
  Equiv.sigmaCongrRight (orbitGeneratorsEquiv hω harea hc σ p q h)

theorem orbitGeneratorsEquiv_apply_heq (v : Fin (n + 1))
    (x : (orbitGenerators hω harea hc).P (vertex (trajectoryTriple hω harea hc σ p q h).σ v)) :
    orbitGeneratorsEquiv hω harea hc σ p q h v x ≍ x := by
  rw [orbitGeneratorsEquiv, Equiv.cast_apply]
  exact cast_heq _ x

/-- `orbitGeneratorsEquiv` sends a generator to the capped orbit that it is heterogeneously equal
to. -/
theorem orbitGeneratorsEquiv_eq_iff_heq {v : Fin (n + 1)}
    {x : (orbitGenerators hω harea hc).P (vertex (trajectoryTriple hω harea hc σ p q h).σ v)}
    {y : DiscCappedOrbit ω (σ.vertexH v)} :
    orbitGeneratorsEquiv hω harea hc σ p q h v x = y ↔ x ≍ y := by
  rw [orbitGeneratorsEquiv, Equiv.cast_apply, cast_eq_iff_heq]

/-- `orbitGeneratorsEquiv` reads the first end of the triple of a trajectory as `p`. -/
@[simp]
theorem orbitGeneratorsEquiv_p_trajectoryTriple :
    orbitGeneratorsEquiv hω harea hc σ p q h 0 (trajectoryTriple hω harea hc σ p q h).p = p :=
  (orbitGeneratorsEquiv_eq_iff_heq σ p q h).2 (p_trajectoryTriple_heq σ p q h)

/-- `orbitGeneratorsEquiv` reads the last end of the triple of a trajectory as `q`. -/
@[simp]
theorem orbitGeneratorsEquiv_q_trajectoryTriple :
    orbitGeneratorsEquiv hω harea hc σ p q h (Fin.last n)
      (trajectoryTriple hω harea hc σ p q h).q = q :=
  (orbitGeneratorsEquiv_eq_iff_heq σ p q h).2 (q_trajectoryTriple_heq σ p q h)

/-- A generator over the vertex `v` of the simplex of the triple of a trajectory has the action of
the capped orbit of `σ.vertexH v` that `orbitGeneratorsEquiv` reads it as. -/
theorem action_orbitGeneratorsEquiv (v : Fin (n + 1))
    (x : (orbitGenerators hω harea hc).P (vertex (trajectoryTriple hω harea hc σ p q h).σ v)) :
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH v)
        (SmoothForm.isSmoothForm_of_leInfty ω 1) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
        harea (orbitGeneratorsEquiv hω harea hc σ p q h v x) =
      (orbitGenerators hω harea hc).a x :=
  (a_orbitGenerators_eq_of_heq (vertexH_jhObjEquiv_vertex σ v) _
    (orbitGeneratorsEquiv_apply_heq σ p q h v x).symm).symm

/-- A generator over the vertex `v` of the simplex of the triple of a trajectory has the grading
of the capped orbit of `σ.vertexH v` that `orbitGeneratorsEquiv` reads it as. -/
theorem grading_orbitGeneratorsEquiv (v : Fin (n + 1))
    (x : (orbitGenerators hω harea hc).P (vertex (trajectoryTriple hω harea hc σ p q h).σ v)) :
    DiscCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH v) hω
        (fun t ↦ (σ.contMDiff_vertexH v t).of_le ENat.LEInfty.out) chern hc
        (orbitGeneratorsEquiv hω harea hc σ p q h v x) =
      (orbitGenerators hω harea hc).gr x :=
  (gr_orbitGenerators_eq_of_heq (vertexH_jhObjEquiv_vertex σ v) _ _
    (orbitGeneratorsEquiv_apply_heq σ p q h v x).symm).symm

@[simp]
theorem orbitGeneratorsSigmaEquiv_apply
    (c : Σ v : Fin ((trajectoryTriple hω harea hc σ p q h).n + 1),
      (orbitGenerators hω harea hc).P (vertex (trajectoryTriple hω harea hc σ p q h).σ v)) :
    orbitGeneratorsSigmaEquiv hω harea hc σ p q h c =
      ⟨c.1, orbitGeneratorsEquiv hω harea hc σ p q h c.1 c.2⟩ :=
  (rfl)

/-- `orbitGeneratorsSigmaEquiv` reads the first end of the triple of a trajectory, at the first
vertex, as `p`. -/
theorem orbitGeneratorsSigmaEquiv_mk_p :
    orbitGeneratorsSigmaEquiv hω harea hc σ p q h ⟨0, (trajectoryTriple hω harea hc σ p q h).p⟩ =
      ⟨0, p⟩ :=
  congrArg (Sigma.mk 0) (orbitGeneratorsEquiv_p_trajectoryTriple σ p q h)

/-- `orbitGeneratorsSigmaEquiv` reads the last end of the triple of a trajectory, at the last
vertex, as `q`. -/
theorem orbitGeneratorsSigmaEquiv_mk_q :
    orbitGeneratorsSigmaEquiv hω harea hc σ p q h
        ⟨Fin.last _, (trajectoryTriple hω harea hc σ p q h).q⟩ = ⟨Fin.last n, q⟩ :=
  congrArg (Sigma.mk (Fin.last n)) (orbitGeneratorsEquiv_q_trajectoryTriple σ p q h)

end SymplecticGeometry.Floer

end
