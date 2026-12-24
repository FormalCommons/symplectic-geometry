/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Module
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.LoopCappedOrbit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
import SymplecticGeometry.Algebra.Torsor.Sigma

/-!
# The generators of a class of loops over the simplices of Floer data and the triple of a trajectory

Pardon's thickened moduli spaces of Floer trajectories [Pardon2016, §10.1] form a flow category
diagram over the semisimplicial set of the simplices of Floer data, `Floer.jh ω` of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic`. For reference loops
`R : Floer.ReferenceLoops I ω` and a free homotopy class `c` of loops there is one diagram of
generators: over a vertex, a family of Floer data `z` over the `0`-simplex, they are the periodic
solutions of `z.vertexH 0` in `c`, capped by classes of cylinders from the reference loop of `c`,
`Floer.LoopCappedOrbit R (z.vertexH 0) c` of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.LoopCappedOrbit`, with their grading and
their action for the form `ω`. Pardon works with contractible orbits capped by discs, the case of
the class of constant loops; the cappings by cylinders from reference loops follow Ginzburg and
Gürel [GinzburgGurel2016, §2.1, §3.2]. A trajectory of type `(σ, p, q)` starts from a family `σ`
over the `n`-simplex, a capped solution `p` of the Hamiltonian at the vertex `0` and a capped
solution `q` of that at the vertex `n`; this file reads such data as a triple of these generators.

## Main definitions

* `Floer.orbitGenerators hω R c`: the generators over `SSet.toSemiSSet.obj (jh ω)` for the class
  `c`, graded by `Floer.LoopCappedOrbit.grading` and with the action
  `Floer.LoopCappedOrbit.action`. The smoothness of the Hamiltonians at the vertex, and of their
  vector fields, that both ask for comes from the fields of `Floer.JHSimplex`
  (`Floer.JHSimplex.contMDiff_vertexH`,
  `Floer.JHSimplex.contMDiff_hamiltonianVectorField_neg_vertexH`). The torus classes
  `torusClasses c` act on the generators over each vertex, freely, and raise the grading by
  `2 c₁(h)`, for the Chern homomorphism `chernHomologyHom` of `ω`, and the action by the period
  of `ω` on `h` (`Floer.gr_orbitGenerators_vadd`, `Floer.a_orbitGenerators_vadd`): a shift by
  an additive function of `h` added on the left, the form of the fields `gr_vadd` and `a_vadd` of
  `FlowCategoryDiagram.EquivariantStructure`.
* `Floer.trajectoryTriple hω σ p q h`: the triple with simplex `σ` and ends `p` and `q`.
  The vertex `i` of `σ` as a simplex of `jh ω` carries the Hamiltonian `σ.vertexH i`
  (`Floer.vertexH_jhObjEquiv_vertex`, from `Floer.JHSimplex.vertexH_pullback`), along which `p`
  and `q` are carried to generators over the first and the last vertex. Its hypothesis `h` is
  `Floer.TrajectoryActionLT σ p q`: when `σ` is a vertex, `p` has less action than `q`.
* `Floer.orbitGeneratorsEquiv hω σ p q h v`: the generators over the vertex `v` of the
  simplex of that triple are the capped solutions of `σ.vertexH v` in `c`, with the same action
  and grading (`Floer.action_orbitGeneratorsEquiv`, `Floer.grading_orbitGeneratorsEquiv`); it
  reads the two ends of the triple as `p` and `q`. Its sum over the vertices,
  `Floer.orbitGeneratorsSigmaEquiv`, reads a pair of a vertex and a generator over it, such as a
  cut pair of a stratum, as a pair of a vertex `v` and a capped solution of `σ.vertexH v`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016]
-/

public section

open AlgebraicTopology CategoryTheory HomotopyGroup Opposite Simplicial TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

open SemiSSet

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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
  (R : ReferenceLoops I ω) (c : ZerothHomotopy C(AddCircle (1 : ℝ), M))

/-- The **generators over the simplices of Floer data** for the class `c` of loops: over a vertex
`z` of `SSet.toSemiSSet.obj (jh ω)`, a family of Floer data over the `0`-simplex, the periodic
solutions in `c` of the Hamiltonian at the vertex of `jhObjEquiv ω 0 z`, capped by classes of
cylinders from the reference loop `R.point c`, graded by `LoopCappedOrbit.grading` and with the
action `LoopCappedOrbit.action` of the form `ω`.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the capped
solutions of a class of loops with their grading and action as the generators over the vertices
of the simplices of data. -/
@[expose] noncomputable def orbitGenerators : Generators.{0} (SSet.toSemiSSet.obj (jh ω)) where
  P z := LoopCappedOrbit R ((jhObjEquiv ω 0 z).vertexH 0) c
  gr {z} p := LoopCappedOrbit.grading
    ((jhObjEquiv ω 0 z).contMDiff_hamiltonianVectorField_neg_vertexH 0) hω
    ((jhObjEquiv ω 0 z).contMDiff_vertexH 0) p
  a {z} p := LoopCappedOrbit.action
    ((jhObjEquiv ω 0 z).contMDiff_hamiltonianVectorField_neg_vertexH 0) p

variable {hω R c}

theorem P_orbitGenerators (z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)) :
    (orbitGenerators hω R c).P z = LoopCappedOrbit R ((jhObjEquiv ω 0 z).vertexH 0) c :=
  (rfl)

theorem gr_orbitGenerators {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    (p : (orbitGenerators hω R c).P z) :
    (orbitGenerators hω R c).gr p = LoopCappedOrbit.grading
      ((jhObjEquiv ω 0 z).contMDiff_hamiltonianVectorField_neg_vertexH 0) hω
      ((jhObjEquiv ω 0 z).contMDiff_vertexH 0) p :=
  (rfl)

theorem a_orbitGenerators {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    (p : (orbitGenerators hω R c).P z) :
    (orbitGenerators hω R c).a p = LoopCappedOrbit.action
      ((jhObjEquiv ω 0 z).contMDiff_hamiltonianVectorField_neg_vertexH 0) p :=
  (rfl)

/-- The torus classes of `c` act on the generators over each vertex, as on the capped
solutions. -/
noncomputable instance (z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)) :
    AddAction (torusClasses c) ((orbitGenerators hω R c).P z) :=
  inferInstanceAs (AddAction _ (LoopCappedOrbit R ((jhObjEquiv ω 0 z).vertexH 0) c))

/-- The torus classes of `c` act freely on the generators over each vertex. -/
instance (z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)) :
    IsCancelVAdd (torusClasses c) ((orbitGenerators hω R c).P z) :=
  inferInstanceAs (IsCancelVAdd _ (LoopCappedOrbit R ((jhObjEquiv ω 0 z).vertexH 0) c))

/-- **The recapping law of the grading** on the generators: a torus class `h` of `c` raises the
grading by `2 c₁(h)`, for the Chern homomorphism `chernHomologyHom` of `ω` with any complex
model `G`. -/
theorem gr_orbitGenerators_vadd (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
    {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    (h : torusClasses c) (p : (orbitGenerators hω R c).P z) :
    (orbitGenerators hω R c).gr (h +ᵥ p) =
      2 * hω.isNondegenerate.chernHomologyHom G h + (orbitGenerators hω R c).gr p := by
  rw [gr_orbitGenerators, gr_orbitGenerators]
  exact (LoopCappedOrbit.grading_vadd _ hω _ G h p).trans (add_comm _ _)

/-- **The recapping law of the action** on the generators: a torus class `h` of `c` raises the
action by the period `closedFormSingularHomologyPeriod` of `ω` on `h`. -/
theorem a_orbitGenerators_vadd {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    (h : torusClasses c) (p : (orbitGenerators hω R c).P z) :
    (orbitGenerators hω R c).a (h +ᵥ p) =
      closedFormSingularHomologyPeriod ⟨ω, hω.isClosed.mem_closedForms⟩ h +
        (orbitGenerators hω R c).a p := by
  rw [a_orbitGenerators, a_orbitGenerators]
  exact (LoopCappedOrbit.action_vadd _ hω.isClosed.mem_closedForms h p).trans (add_comm _ _)

/-- A generator over `z` that is heterogeneously equal to a capped solution `p'` of a Hamiltonian
`H'` equal to that of `z` has the grading of `p'`. -/
theorem gr_orbitGenerators_eq_of_heq {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    {H' : ℝ → M → ℝ} (e : (jhObjEquiv ω 0 z).vertexH 0 = H')
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H' p.1) p.2⟩ : TangentBundle I M)))
    (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H' t)) {p : (orbitGenerators hω R c).P z}
    {p' : LoopCappedOrbit R H' c} (hp : p ≍ p') :
    (orbitGenerators hω R c).gr p = LoopCappedOrbit.grading hX hω hH p' := by
  subst e
  rw [gr_orbitGenerators, eq_of_heq hp]

/-- A generator over `z` that is heterogeneously equal to a capped solution `p'` of a Hamiltonian
`H'` equal to that of `z` has the action of `p'`. -/
theorem a_orbitGenerators_eq_of_heq {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    {H' : ℝ → M → ℝ} (e : (jhObjEquiv ω 0 z).vertexH 0 = H')
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H' p.1) p.2⟩ : TangentBundle I M)))
    {p : (orbitGenerators hω R c).P z} {p' : LoopCappedOrbit R H' c} (hp : p ≍ p') :
    (orbitGenerators hω R c).a p = LoopCappedOrbit.action hX p' := by
  subst e
  rw [a_orbitGenerators, eq_of_heq hp]

variable (hω)

/-- The **action condition** on the ends of a trajectory of type `(σ, p, q)`: when `σ` is a
vertex (`n = 0`), the capped solution `p` has less action than `q`. It is the hypothesis `h` of
`trajectoryTriple`. -/
def TrajectoryActionLT (σ : JHSimplex ω n) (p : LoopCappedOrbit R (σ.vertexH 0) c)
    (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c) : Prop :=
  n = 0 →
    LoopCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0) p <
      LoopCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n)) q

omit [CompactSpace M] in
theorem trajectoryActionLT_def (σ : JHSimplex ω n) (p : LoopCappedOrbit R (σ.vertexH 0) c)
    (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c) :
    TrajectoryActionLT σ p q ↔
      (n = 0 →
        LoopCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0) p <
          LoopCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n))
            q) :=
  (Iff.rfl)

/-- The **triple of a trajectory** of type `(σ, p, q)`: the triple of `orbitGenerators hω R c`
with simplex `σ`, a family of Floer data over the `n`-simplex, and ends the capped solution `p` of
the Hamiltonian at the vertex `0` and the capped solution `q` of that at the vertex `n`, carried
to generators over the first and the last vertex of `σ` along `vertexH_jhObjEquiv_vertex`. When
`σ` is a vertex, the action of `p` is less than that of `q` (`h`). -/
@[expose] noncomputable def trajectoryTriple (σ : JHSimplex ω n)
    (p : LoopCappedOrbit R (σ.vertexH 0) c) (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c)
    (h : TrajectoryActionLT σ p q) :
    Triple (orbitGenerators hω R c) where
  n := n
  σ := (jhObjEquiv ω n).symm σ
  p := cast (congrArg (LoopCappedOrbit R · c) (vertexH_jhObjEquiv_vertex σ 0).symm) p
  q := cast (congrArg (LoopCappedOrbit R · c) (vertexH_jhObjEquiv_vertex σ (Fin.last n)).symm) q
  lt hn :=
    (a_orbitGenerators_eq_of_heq (vertexH_jhObjEquiv_vertex σ 0) _ (cast_heq _ p)).trans_lt
      (((trajectoryActionLT_def σ p q).1 h hn).trans_eq (a_orbitGenerators_eq_of_heq
        (vertexH_jhObjEquiv_vertex σ (Fin.last n)) _ (cast_heq _ q)).symm)

variable {hω} (σ : JHSimplex ω n) (p : LoopCappedOrbit R (σ.vertexH 0) c)
  (q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c)
  (h : TrajectoryActionLT σ p q)

@[simp]
theorem n_trajectoryTriple : (trajectoryTriple hω σ p q h).n = n :=
  (rfl)

@[simp]
theorem σ_trajectoryTriple :
    (trajectoryTriple hω σ p q h).σ = (jhObjEquiv ω n).symm σ :=
  (rfl)

/-- The family of Floer data of the triple of a trajectory is `σ`. -/
theorem jhObjEquiv_σ_trajectoryTriple :
    jhObjEquiv ω n (trajectoryTriple hω σ p q h).σ = σ :=
  Equiv.apply_symm_apply _ σ

theorem p_trajectoryTriple_heq : (trajectoryTriple hω σ p q h).p ≍ p :=
  cast_heq _ p

theorem q_trajectoryTriple_heq : (trajectoryTriple hω σ p q h).q ≍ q :=
  cast_heq _ q

/-- The first end of the triple of a trajectory has the action of `p`. -/
@[simp]
theorem a_p_trajectoryTriple :
    (orbitGenerators hω R c).a (trajectoryTriple hω σ p q h).p =
      LoopCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0) p :=
  a_orbitGenerators_eq_of_heq (vertexH_jhObjEquiv_vertex σ 0) _ (p_trajectoryTriple_heq σ p q h)

/-- The last end of the triple of a trajectory has the action of `q`. -/
@[simp]
theorem a_q_trajectoryTriple :
    (orbitGenerators hω R c).a (trajectoryTriple hω σ p q h).q =
      LoopCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n)) q :=
  a_orbitGenerators_eq_of_heq (vertexH_jhObjEquiv_vertex σ (Fin.last n)) _
    (q_trajectoryTriple_heq σ p q h)

/-- The first end of the triple of a trajectory has the grading of `p`. -/
@[simp]
theorem gr_p_trajectoryTriple :
    (orbitGenerators hω R c).gr (trajectoryTriple hω σ p q h).p =
      LoopCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0) hω
        (σ.contMDiff_vertexH 0) p :=
  gr_orbitGenerators_eq_of_heq (vertexH_jhObjEquiv_vertex σ 0) _ _
    (p_trajectoryTriple_heq σ p q h)

/-- The last end of the triple of a trajectory has the grading of `q`. -/
@[simp]
theorem gr_q_trajectoryTriple :
    (orbitGenerators hω R c).gr (trajectoryTriple hω σ p q h).q =
      LoopCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n)) hω
        (σ.contMDiff_vertexH (Fin.last n)) q :=
  gr_orbitGenerators_eq_of_heq (vertexH_jhObjEquiv_vertex σ (Fin.last n)) _ _
    (q_trajectoryTriple_heq σ p q h)

variable (hω) in
/-- The generators over the vertex `v` of the simplex of the triple of a trajectory of type
`(σ, p, q)` are the capped solutions of the Hamiltonian of `σ` at the vertex `v`: the Hamiltonian
there is `σ.vertexH v` (`vertexH_jhObjEquiv_vertex`). -/
noncomputable def orbitGeneratorsEquiv (v : Fin (n + 1)) :
    (orbitGenerators hω R c).P (vertex (trajectoryTriple hω σ p q h).σ v) ≃
      LoopCappedOrbit R (σ.vertexH v) c :=
  Equiv.cast ((P_orbitGenerators _).trans
    (congrArg (LoopCappedOrbit R · c) (vertexH_jhObjEquiv_vertex σ v)))

variable (hω) in
/-- The pairs of a vertex of the simplex of the triple of a trajectory of type `(σ, p, q)` and a
generator over it, such as the cut pairs of its strata, are the pairs of a vertex `v` and a capped
orbit of `σ.vertexH v`, the type of the orbits of a pre-trajectory, through
`orbitGeneratorsEquiv` at each vertex. -/
noncomputable def orbitGeneratorsSigmaEquiv :
    (Σ v : Fin ((trajectoryTriple hω σ p q h).n + 1),
        (orbitGenerators hω R c).P (vertex (trajectoryTriple hω σ p q h).σ v)) ≃
      Σ v : Fin (n + 1), LoopCappedOrbit R (σ.vertexH v) c :=
  Equiv.sigmaCongrRight (orbitGeneratorsEquiv hω σ p q h)

theorem orbitGeneratorsEquiv_apply_heq (v : Fin (n + 1))
    (x : (orbitGenerators hω R c).P (vertex (trajectoryTriple hω σ p q h).σ v)) :
    orbitGeneratorsEquiv hω σ p q h v x ≍ x := by
  rw [orbitGeneratorsEquiv, Equiv.cast_apply]
  exact cast_heq _ x

/-- `orbitGeneratorsEquiv` sends a generator to the capped solution that it is heterogeneously equal
to. -/
theorem orbitGeneratorsEquiv_eq_iff_heq {v : Fin (n + 1)}
    {x : (orbitGenerators hω R c).P (vertex (trajectoryTriple hω σ p q h).σ v)}
    {y : LoopCappedOrbit R (σ.vertexH v) c} :
    orbitGeneratorsEquiv hω σ p q h v x = y ↔ x ≍ y := by
  rw [orbitGeneratorsEquiv, Equiv.cast_apply, cast_eq_iff_heq]

/-- `orbitGeneratorsEquiv` reads the first end of the triple of a trajectory as `p`. -/
@[simp]
theorem orbitGeneratorsEquiv_p_trajectoryTriple :
    orbitGeneratorsEquiv hω σ p q h 0 (trajectoryTriple hω σ p q h).p = p :=
  (orbitGeneratorsEquiv_eq_iff_heq σ p q h).2 (p_trajectoryTriple_heq σ p q h)

/-- `orbitGeneratorsEquiv` reads the last end of the triple of a trajectory as `q`. -/
@[simp]
theorem orbitGeneratorsEquiv_q_trajectoryTriple :
    orbitGeneratorsEquiv hω σ p q h (Fin.last n)
      (trajectoryTriple hω σ p q h).q = q :=
  (orbitGeneratorsEquiv_eq_iff_heq σ p q h).2 (q_trajectoryTriple_heq σ p q h)

/-- A generator over the vertex `v` of the simplex of the triple of a trajectory has the action of
the capped solution of `σ.vertexH v` that `orbitGeneratorsEquiv` reads it as. -/
theorem action_orbitGeneratorsEquiv (v : Fin (n + 1))
    (x : (orbitGenerators hω R c).P (vertex (trajectoryTriple hω σ p q h).σ v)) :
    LoopCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH v)
        (orbitGeneratorsEquiv hω σ p q h v x) =
      (orbitGenerators hω R c).a x :=
  (a_orbitGenerators_eq_of_heq (vertexH_jhObjEquiv_vertex σ v) _
    (orbitGeneratorsEquiv_apply_heq σ p q h v x).symm).symm

/-- A generator over the vertex `v` of the simplex of the triple of a trajectory has the grading
of the capped solution of `σ.vertexH v` that `orbitGeneratorsEquiv` reads it as. -/
theorem grading_orbitGeneratorsEquiv (v : Fin (n + 1))
    (x : (orbitGenerators hω R c).P (vertex (trajectoryTriple hω σ p q h).σ v)) :
    LoopCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH v) hω
        (σ.contMDiff_vertexH v) (orbitGeneratorsEquiv hω σ p q h v x) =
      (orbitGenerators hω R c).gr x :=
  (gr_orbitGenerators_eq_of_heq (vertexH_jhObjEquiv_vertex σ v) _ _
    (orbitGeneratorsEquiv_apply_heq σ p q h v x).symm).symm

@[simp]
theorem orbitGeneratorsSigmaEquiv_apply
    (x : Σ v : Fin ((trajectoryTriple hω σ p q h).n + 1),
      (orbitGenerators hω R c).P (vertex (trajectoryTriple hω σ p q h).σ v)) :
    orbitGeneratorsSigmaEquiv hω σ p q h x =
      ⟨x.1, orbitGeneratorsEquiv hω σ p q h x.1 x.2⟩ :=
  (rfl)

/-- `orbitGeneratorsSigmaEquiv` reads the first end of the triple of a trajectory, at the first
vertex, as `p`. -/
theorem orbitGeneratorsSigmaEquiv_mk_p :
    orbitGeneratorsSigmaEquiv hω σ p q h ⟨0, (trajectoryTriple hω σ p q h).p⟩ =
      ⟨0, p⟩ :=
  congrArg (Sigma.mk 0) (orbitGeneratorsEquiv_p_trajectoryTriple σ p q h)

/-- `orbitGeneratorsSigmaEquiv` reads the last end of the triple of a trajectory, at the last
vertex, as `q`. -/
theorem orbitGeneratorsSigmaEquiv_mk_q :
    orbitGeneratorsSigmaEquiv hω σ p q h
        ⟨Fin.last _, (trajectoryTriple hω σ p q h).q⟩ = ⟨Fin.last n, q⟩ :=
  congrArg (Sigma.mk (Fin.last n)) (orbitGeneratorsEquiv_q_trajectoryTriple σ p q h)

end SymplecticGeometry.Floer

end
