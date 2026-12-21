/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Module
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

* `Floer.jhSemiObjEquiv ω n`: the `n`-simplices of `SSet.toSemiSSet.obj (jh ω)` are the families
  `Floer.JHSimplex ω n`, as in `Floer.jhObjEquiv`.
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
  (`Floer.vertexH_jhSemiObjEquiv_vertex`, from `Floer.JHSimplex.vertexH_pullback`), along which `p`
  and `q` are carried to generators over the first and the last vertex.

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

variable (ω) in
/-- The `n`-simplices of the semisimplicial set of `jh ω` are the families `JHSimplex ω n`. This
is `jhObjEquiv ω n`, read on the `n`-simplices of `SSet.toSemiSSet.obj (jh ω)`, whose type is
that of the `n`-simplices of `jh ω` only after unfolding `SSet.toSemiSSet`. -/
noncomputable def jhSemiObjEquiv (n : ℕ) :
    (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋n⦌ₛ) ≃ JHSimplex ω n :=
  jhObjEquiv ω n

variable (ω) in
theorem jhSemiObjEquiv_def (n : ℕ) : jhSemiObjEquiv ω n = jhObjEquiv ω n :=
  (rfl)

/-- The vertex `i` of a family `σ` of Floer data over the `n`-simplex, read as a simplex of the
semisimplicial set of `jh ω`, is the pullback of `σ` along the vertex `i` of `⦋n⦌`. -/
theorem jhSemiObjEquiv_vertex (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    jhSemiObjEquiv ω 0 (vertex ((jhSemiObjEquiv ω n).symm σ) i) =
      σ.pullback (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) := by
  -- `jhSemiObjEquiv` is `jhObjEquiv`, and the vertex `i` of `SSet.toSemiSSet.obj (jh ω)` is the
  -- action of `SimplexCategory.const ⦋0⦌ ⦋n⦌ i` (`SSet.toSemiSSet_vertex`).
  have hv := SSet.toSemiSSet_vertex (jh ω) ((jhObjEquiv ω n).symm σ) i
  exact (congrArg (jhObjEquiv ω 0) hv).trans ((jhObjEquiv_map_apply ω _ _).trans
    (congrArg (JHSimplex.pullback _) (Equiv.apply_symm_apply _ σ)))

/-- The vertex `i` of a family `σ` of Floer data, read as a simplex of the semisimplicial set of
`jh ω`, carries the Hamiltonian of `σ` at the vertex `i`. -/
@[simp]
theorem vertexH_jhSemiObjEquiv_vertex (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    (jhSemiObjEquiv ω 0 (vertex ((jhSemiObjEquiv ω n).symm σ) i)).vertexH 0 = σ.vertexH i := by
  rw [jhSemiObjEquiv_vertex, JHSimplex.vertexH_pullback, SimplexCategory.const_apply]

variable [I.Boundaryless] [CompactSpace M] [T2Space M] (hω : ω.IsSymplectic)
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  (harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y ((SmoothForm.isSmoothForm ω).of_le (by simp))
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a)
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  (hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a)

include hω harea hc in
/-- The **generators over the simplices of Floer data**: over a vertex `z` of
`SSet.toSemiSSet.obj (jh ω)`, a family of Floer data over the `0`-simplex, the capped orbits of the
Hamiltonian at the vertex of `jhSemiObjEquiv ω 0 z`, graded by `DiscCappedOrbit.grading` for
the first Chern number `chern` (`hc`), and with the action `DiscCappedOrbit.action` for the
closed form `ω` and the area `area` of spherical classes (`harea`).

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the capped orbits
with their grading and action as the generators over the vertices of the simplices of data. -/
@[expose] noncomputable def orbitGenerators : Generators.{0} (SSet.toSemiSSet.obj (jh ω)) where
  P z := DiscCappedOrbit ω ((jhSemiObjEquiv ω 0 z).vertexH 0)
  gr {z} p := DiscCappedOrbit.grading
    ((jhSemiObjEquiv ω 0 z).contMDiff_hamiltonianVectorField_neg_vertexH 0) hω
    (fun t ↦ ((jhSemiObjEquiv ω 0 z).contMDiff_vertexH 0 t).of_le (by simp)) chern hc p
  a {z} p := DiscCappedOrbit.action
    ((jhSemiObjEquiv ω 0 z).contMDiff_hamiltonianVectorField_neg_vertexH 0)
    ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
    harea p

variable {hω harea hc}

theorem P_orbitGenerators (z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)) :
    (orbitGenerators hω harea hc).P z = DiscCappedOrbit ω ((jhSemiObjEquiv ω 0 z).vertexH 0) :=
  (rfl)

theorem gr_orbitGenerators {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    (p : (orbitGenerators hω harea hc).P z) :
    (orbitGenerators hω harea hc).gr p = DiscCappedOrbit.grading
      ((jhSemiObjEquiv ω 0 z).contMDiff_hamiltonianVectorField_neg_vertexH 0) hω
      (fun t ↦ ((jhSemiObjEquiv ω 0 z).contMDiff_vertexH 0 t).of_le (by simp)) chern hc p :=
  (rfl)

theorem a_orbitGenerators {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    (p : (orbitGenerators hω harea hc).P z) :
    (orbitGenerators hω harea hc).a p = DiscCappedOrbit.action
      ((jhSemiObjEquiv ω 0 z).contMDiff_hamiltonianVectorField_neg_vertexH 0)
      ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea p :=
  (rfl)

/-- The spherical classes act on the generators over each vertex, as on the capped orbits. -/
noncomputable instance (z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)) :
    AddAction (sphericalClasses M 1) ((orbitGenerators hω harea hc).P z) :=
  inferInstanceAs (AddAction _ (DiscCappedOrbit ω ((jhSemiObjEquiv ω 0 z).vertexH 0)))

/-- The spherical classes act freely on the generators over each vertex. -/
instance (z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)) :
    IsCancelVAdd (sphericalClasses M 1) ((orbitGenerators hω harea hc).P z) :=
  inferInstanceAs (IsCancelVAdd _ (DiscCappedOrbit ω ((jhSemiObjEquiv ω 0 z).vertexH 0)))

/-- **The recapping law of the grading** on the generators: a spherical class `h` raises the
grading by `2 c₁(h)`. -/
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
    {H' : ℝ → M → ℝ} (e : (jhSemiObjEquiv ω 0 z).vertexH 0 = H')
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H' p.1) p.2⟩ : TangentBundle I M)))
    (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H' t)) {p : (orbitGenerators hω harea hc).P z}
    {p' : DiscCappedOrbit ω H'} (hp : p ≍ p') :
    (orbitGenerators hω harea hc).gr p = DiscCappedOrbit.grading hX hω hH chern hc p' := by
  subst e
  rw [← eq_of_heq hp, gr_orbitGenerators]

/-- A generator over `z` that is heterogeneously equal to a capped orbit `p'` of a Hamiltonian
`H'` equal to that of `z` has the action of `p'`. -/
theorem a_orbitGenerators_eq_of_heq {z : (SSet.toSemiSSet.obj (jh ω)).obj (op ⦋0⦌ₛ)}
    {H' : ℝ → M → ℝ} (e : (jhSemiObjEquiv ω 0 z).vertexH 0 = H')
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H' p.1) p.2⟩ : TangentBundle I M)))
    {p : (orbitGenerators hω harea hc).P z} {p' : DiscCappedOrbit ω H'} (hp : p ≍ p') :
    (orbitGenerators hω harea hc).a p = DiscCappedOrbit.action hX
      ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea p' := by
  subst e
  rw [← eq_of_heq hp, a_orbitGenerators]

variable (hω harea hc)

/-- The **triple of a trajectory** of type `(σ, p, q)`: the triple of `orbitGenerators` with
simplex `σ`, a family of Floer data over the `n`-simplex, and ends the capped orbit `p` of the
Hamiltonian at the vertex `0` and the capped orbit `q` of that at the vertex `n`, carried to
generators over the first and the last vertex of `σ` along `vertexH_jhSemiObjEquiv_vertex`. When `σ`
is a vertex, the action of `p` is less than that of `q` (`h`). -/
@[expose] noncomputable def trajectoryTriple (σ : JHSimplex ω n)
    (p : DiscCappedOrbit ω (σ.vertexH 0)) (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n)))
    (h : n = 0 →
      DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0)
        ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
        harea p <
      DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n))
        ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
        harea q) :
    Triple (orbitGenerators hω harea hc) where
  n := n
  σ := (jhSemiObjEquiv ω n).symm σ
  p := cast (congrArg (DiscCappedOrbit ω) (vertexH_jhSemiObjEquiv_vertex σ 0).symm) p
  q := cast (congrArg (DiscCappedOrbit ω) (vertexH_jhSemiObjEquiv_vertex σ (Fin.last n)).symm) q
  lt hn :=
    (a_orbitGenerators_eq_of_heq (vertexH_jhSemiObjEquiv_vertex σ 0) _ (cast_heq _ p)).trans_lt
      ((h hn).trans_eq (a_orbitGenerators_eq_of_heq
        (vertexH_jhSemiObjEquiv_vertex σ (Fin.last n)) _ (cast_heq _ q)).symm)

variable {hω harea hc} (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
  (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n)))
  (h : n = 0 →
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0)
      ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea p <
    DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n))
      ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
      harea q)

@[simp]
theorem n_trajectoryTriple : (trajectoryTriple hω harea hc σ p q h).n = n :=
  (rfl)

theorem σ_trajectoryTriple :
    (trajectoryTriple hω harea hc σ p q h).σ = (jhSemiObjEquiv ω n).symm σ :=
  (rfl)

/-- The family of Floer data of the triple of a trajectory is `σ`. -/
@[simp]
theorem jhSemiObjEquiv_σ_trajectoryTriple :
    jhSemiObjEquiv ω n (trajectoryTriple hω harea hc σ p q h).σ = σ :=
  Equiv.apply_symm_apply _ σ

theorem p_trajectoryTriple_heq : (trajectoryTriple hω harea hc σ p q h).p ≍ p :=
  cast_heq _ p

theorem q_trajectoryTriple_heq : (trajectoryTriple hω harea hc σ p q h).q ≍ q :=
  cast_heq _ q

/-- The first end of the triple of a trajectory has the action of `p`. -/
theorem a_p_trajectoryTriple :
    (orbitGenerators hω harea hc).a (trajectoryTriple hω harea hc σ p q h).p =
      DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0)
        ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
        harea p :=
  a_orbitGenerators_eq_of_heq (vertexH_jhSemiObjEquiv_vertex σ 0) _ (p_trajectoryTriple_heq σ p q h)

/-- The last end of the triple of a trajectory has the action of `q`. -/
theorem a_q_trajectoryTriple :
    (orbitGenerators hω harea hc).a (trajectoryTriple hω harea hc σ p q h).q =
      DiscCappedOrbit.action (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n))
        ((SmoothForm.isSmoothForm ω).of_le (by simp)) ((SmoothForm.isClosed_def ω).1 hω.isClosed)
        harea q :=
  a_orbitGenerators_eq_of_heq (vertexH_jhSemiObjEquiv_vertex σ (Fin.last n)) _
    (q_trajectoryTriple_heq σ p q h)

/-- The first end of the triple of a trajectory has the grading of `p`. -/
theorem gr_p_trajectoryTriple :
    (orbitGenerators hω harea hc).gr (trajectoryTriple hω harea hc σ p q h).p =
      DiscCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH 0) hω
        (fun t ↦ (σ.contMDiff_vertexH 0 t).of_le (by simp)) chern hc p :=
  gr_orbitGenerators_eq_of_heq (vertexH_jhSemiObjEquiv_vertex σ 0) _ _
    (p_trajectoryTriple_heq σ p q h)

/-- The last end of the triple of a trajectory has the grading of `q`. -/
theorem gr_q_trajectoryTriple :
    (orbitGenerators hω harea hc).gr (trajectoryTriple hω harea hc σ p q h).q =
      DiscCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH (Fin.last n)) hω
        (fun t ↦ (σ.contMDiff_vertexH (Fin.last n) t).of_le (by simp)) chern hc q :=
  gr_orbitGenerators_eq_of_heq (vertexH_jhSemiObjEquiv_vertex σ (Fin.last n)) _ _
    (q_trajectoryTriple_heq σ p q h)

end SymplecticGeometry.Floer

end
