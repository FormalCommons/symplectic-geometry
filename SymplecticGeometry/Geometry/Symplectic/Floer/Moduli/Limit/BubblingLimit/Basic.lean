/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreePseudoholomorphic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingDomain
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.PreTrajectory
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic

/-!
# The data of a bubbling limit of Floer trajectories

A limit of a sequence of Floer trajectories of type `(σ, γx, γy, β)`, after breaking and
bubbling, is made of a chain of `k + 1` Floer cylinders, each over its own flow line on the
simplex and running between two periodic solutions, with finitely many trees of
pseudoholomorphic spheres attached to each cylinder. `SymplecticGeometry.Floer.BubblingLimit`
records these data, each piece in the form in which the analysis of the folder `Limit/` produces
it, and the conditions that tie them together:

* for each level `i : Fin (k + 1)`, a flow line `flowLine i` on the simplex and a smooth map
  `cylinderMap i : ℝ × ℝ → M`, of period one in `t`, solving the Floer equation of `σ` along the
  flow line in the form of the field `Trajectory.floerOperator_cylinder`, and converging at its
  two ends to the periodic solutions `orbit i.castSucc` and `orbit i.succ`; the periodic solutions
  satisfy the vertex conditions of `PreTrajectory` (`orbit_zero`, `orbit_last`,
  `fst_orbit_castSucc`, `fst_orbit_succ`);
* for each level `i`, a finite set `Z i` of coordinates `(s, t) ∈ ℝ × ℝ/ℤ` of points of the
  cylinder, and at each `x = ⟨i, p⟩` with `p ∈ Z i` a rooted tree of levels `tree x`, a
  `SymplecticGeometry.Floer.BubbleLevelTree 0`: its levels, its parent map and the bubbling point
  of each level on the plane of its parent;
* one smooth sphere `sphere x a : OnePoint ℂ → M` for each level `a` of the tree at `x`,
  pseudoholomorphic for the almost complex structure of `σ` at the point of the flow line of the
  level `i` with the coordinate `s` of `p`. A child's sphere takes at `∞` the value of its
  parent's sphere at its bubbling point, the form in which
  `TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint_infty_eq`
  gives it, and the sphere of the root takes at `∞` the value of the cylinder map at `p`. These
  conditions on each tree, with its stability below, are one field, of the predicate
  `SymplecticGeometry.Floer.BubbleLevelTree.IsStablePseudoholomorphic`;
* the classes: `β` is the concatenation of the classes of cylinders of the levels
  (`SymplecticGeometry.CylinderClass.ofAsymptotic`) translated by minus the spherical classes of
  all the spheres, as in the field `PreTrajectory.vsub_chain_ofAsymptotic`;
* stability: a level of a tree whose sphere is constant has at least two children
  (`SymplecticGeometry.Floer.BubbleLevelTree.IsStable`), as
  `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsBalanced.isStable` gives for the
  ghost levels; and a level of the chain whose flow line is constant and whose cylinder map does
  not depend on `s` carries at least one tree. They are
  meant to give each component that `SymplecticGeometry.Floer.PreTrajectory.IsTrivialComponent`
  calls trivial the three special points that
  `SymplecticGeometry.Floer.Trajectory.isStable_iff_forall_trivial` asks for: such a sphere has a
  node at `∞`, to its parent or to the cylinder, and one node for each child, and such a cylinder
  has its two ends and one node for each tree.

The domain of the limit, `SymplecticGeometry.Floer.BubblingLimit.domain`, is
`SymplecticGeometry.Floer.TrajectoryDomain.chainAttachTrees` of the sets `Z i` and of the trees of
spheres `SymplecticGeometry.Floer.BubbleLevelTree.treeCurve` of the trees `tree x`. It has
`k + 1` cylinders (`length_domain`), and its components are the levels of the chain and the
levels of the trees (`componentEquiv`); the level `a` of the tree at `⟨i, p⟩` is attached to the
cylinder `i` at the point of coordinates `p`.

The map of the limit, `SymplecticGeometry.Floer.BubblingLimit.map`, is the map on the punctured
domain that is the map of the level `i` on the cylinder `i` and the sphere of the level `a` on the
component of `a` (`map_cylinderPoint`, `map_spherePoint`). On each tree, the spheres agree at the
nodes, so they define a map `treeMap x` on its glued curve (`BubbleLevelTree.lift`); at its mark it
agrees with the map of the level, and `TrajectoryDomain.chainAttachTreesLift` glues these maps
with the map `TrajectoryDomain.cylinderLift` of the levels on the chain into a continuous map
(`continuous_map`).

The data assemble into a Floer trajectory of type `(σ, γx, γy, β)`,
`SymplecticGeometry.Floer.BubblingLimit.toTrajectory`, on the domain of the limit with the map
`map`. Its cylinder `i` carries the flow line of the level `i`, and its punctures the periodic
solutions of the levels. Since the map reads as the maps of the levels and the spheres of the
trees, the conditions of `PreTrajectory` and `Trajectory` follow from the fields of the structure;
the class condition holds because the components of the domain that are not cylinders are the
levels of the trees (`finsum_sphericalClass_map_spherePoint`), and because a chain of classes does
not change when it is reindexed along `length_domain`
(`SymplecticGeometry.CylinderClass.cast_chain_eq_of_finCast`).

## Main definitions

* `SymplecticGeometry.Floer.BubblingLimit`: the data of a bubbling limit of type
  `(σ, γx, γy, β)`.
* `SymplecticGeometry.Floer.BubblingLimit.cylinderClass`: the class of cylinders of a level.
* `SymplecticGeometry.Floer.BubblingLimit.domain`: the domain of the limit.
* `SymplecticGeometry.Floer.BubblingLimit.componentEquiv`: its components, as the levels of the
  chain and of the trees.
* `SymplecticGeometry.Floer.BubblingLimit.treeMap`: the map of a tree of spheres on its glued
  curve.
* `SymplecticGeometry.Floer.BubblingLimit.map`: the map of the limit on its punctured domain.
* `SymplecticGeometry.Floer.BubblingLimit.toPreTrajectory`,
  `SymplecticGeometry.Floer.BubblingLimit.toTrajectory`: the pre-trajectory and the Floer
  trajectory of type `(σ, γx, γy, β)` of the limit.

## Main results

* `SymplecticGeometry.Floer.BubblingLimit.val_vsub_chain_cylinderClass`: `β` through the classes
  of the levels and of the spheres.
* `SymplecticGeometry.Floer.BubblingLimit.length_domain`: the domain has `k + 1` cylinders.
* `SymplecticGeometry.Floer.BubblingLimit.cylinders_domain`,
  `SymplecticGeometry.Floer.BubblingLimit.componentEquiv_inl_mem_range_cylinders`,
  `SymplecticGeometry.Floer.BubblingLimit.componentEquiv_inr_notMem_range_cylinders`: the
  cylinders of the domain are the levels of the chain. The `@[simp]` lemmas of
  `TrajectoryDomain.chainAttachTrees` on the cylinders and points of attachment of its
  components apply to `domain` and `componentEquiv` as they are.
* `SymplecticGeometry.Floer.BubblingLimit.cylinderCoord_attachmentPoint_componentEquiv_inr`: the
  level `a` of the tree at `⟨i, p⟩` is attached to its cylinder at the point of coordinates `p`.
* `SymplecticGeometry.Floer.BubblingLimit.continuous_map`: the map of the limit is continuous.
* `SymplecticGeometry.Floer.BubblingLimit.map_cylinderPoint`,
  `SymplecticGeometry.Floer.BubblingLimit.map_spherePoint`: it reads as the map of each level along
  `cylinderPoint` and as the sphere of each level of the trees along `spherePoint`.
* `SymplecticGeometry.Floer.BubblingLimit.domain_toPreTrajectory`,
  `SymplecticGeometry.Floer.BubblingLimit.flowLine_toPreTrajectory`,
  `SymplecticGeometry.Floer.BubblingLimit.orbit_toPreTrajectory`,
  `SymplecticGeometry.Floer.BubblingLimit.cylinderMap_toPreTrajectory`,
  `SymplecticGeometry.Floer.BubblingLimit.coe_sphereMap_toPreTrajectory`: the domain, flow lines,
  periodic solutions, cylinder maps and sphere maps of the trajectory are those of the limit.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 5.3 and Appendix D, for bubble trees and trees of spheres.
-/

public noncomputable section

open Filter Set TauCeti NodalGluing
open scoped Manifold Topology OnePoint TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

/-- **The data of a bubbling limit** of type `(σ, γx, γy, β)`, for a family `σ = (J, H)` of Floer
data over the `n`-simplex, periodic solutions `γx` of the Hamiltonian at the vertex `0` and `γy`
of the Hamiltonian at the vertex `n`, and a class of cylinders `β` from the loop of `γy` to that
of `γx`. It consists of

* `k + 1` levels `i`, each with a flow line `ℓ i = flowLine i` on the simplex, possibly constant
  at a vertex, and a map `u i = cylinderMap i : ℝ × ℝ → M`, smooth, of period one in `t`, solving
  the Floer equation `∂ₛu + J_{ℓ i s}(u) (∂ₜu - X_{H_{ℓ i s, t}}(u)) = 0` in the form of the field
  `Trajectory.floerOperator_cylinder`, and whose loops converge, jointly in `t`, to the loop of
  the periodic solution `γ i = orbit i.castSucc` as `s → -∞` and to that of
  `γ (i + 1) = orbit i.succ` as `s → +∞`;
* the periodic solutions `γ 0, …, γ (k + 1)`, each with the vertex of its Hamiltonian, with
  `γ 0 = γy` at the vertex `n`, `γ (k + 1) = γx` at the vertex `0`, and the vertices of `γ i` and
  `γ (i + 1)` the start and end vertices of `ℓ i`;
* for each level `i`, a finite set `Z i` of coordinates `p = (s, t)` of points of the cylinder, and
  at each `x = ⟨i, p⟩` a rooted tree of levels `tree x : BubbleLevelTree 0`: a finite type of
  levels with a root, a parent map whose only level without a parent is the root and under which
  "`a` is a child of `b`" is well founded, and the point `w a ∈ ℝ × ℝ` of the plane of its
  parent at which each level `a` is found, distinct for distinct children of one level, and
  set to `0` for the root;
* for each level `a` of the tree at `x = ⟨i, p⟩`, a smooth sphere `sphere x a : OnePoint ℂ → M`,
  pseudoholomorphic for the structure `J_{ℓ i s}` with `s` the first coordinate of `p`, such that
  the sphere of a child `a` of `b` takes at `∞` the value of the sphere of `b` at the point
  `w a`, read in `ℂ` through `Complex.equivRealProdCLM`, and the sphere of the root takes at `∞`
  the value of `u i` at `p`;

such that

* `β` is the concatenation of the classes `CylinderClass.ofAsymptotic` of the maps `u i`
  translated by minus the spherical classes of all the spheres: the difference of the two
  classes, in `H₂(M; ℤ)`, is minus the sum of the spherical classes `sphericalClass` of the
  spheres, as in the field `PreTrajectory.vsub_chain_ofAsymptotic`;
* a level of a tree whose sphere is constant has at least two children;
* a level `i` whose flow line is constant and whose map `u i` does not depend on `s` carries at
  least one tree: `Z i` is nonempty. -/
@[ext]
structure BubblingLimit (σ : JHSimplex ω n)
    (γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1)
    (γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1)
    (β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)) : Type 1 where
  /-- The index of the last level: the levels of the chain are `i : Fin (k + 1)`. -/
  k : ℕ
  /-- The flow line on the simplex of each level. -/
  flowLine : Fin (k + 1) → SimplexFlowLine n
  /-- The map of each level, in the coordinates `(s, t)` of the cylinder. -/
  cylinderMap : Fin (k + 1) → ℝ × ℝ → M
  cylinderMap_add_one : ∀ i s t, cylinderMap i (s, t + 1) = cylinderMap i (s, t)
  contMDiff_cylinderMap : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (cylinderMap i)
  floerOperator_cylinderMap : ∀ i z, ω.floerOperator
    (fun z x ↦ (σ.J ((flowLine i).curve z.1)).toEndomorphism x)
    (fun _ _ ↦ 0)
    (σ.flowLineHamiltonian (flowLine i))
    (cylinderMap i) z = 0
  /-- The periodic solutions at the ends of the levels, each with the vertex of its
  Hamiltonian. -/
  orbit : Fin (k + 2) →
    Σ v : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH v t)) 1
  orbit_zero : orbit 0 = ⟨Fin.last n, γy⟩
  orbit_last : orbit (Fin.last _) = ⟨0, γx⟩
  fst_orbit_castSucc : ∀ i, (orbit i.castSucc).1 = (flowLine i).startVertex
  fst_orbit_succ : ∀ i, (orbit i.succ).1 = (flowLine i).endVertex
  tendsto_atBot : ∀ i (t : unitInterval),
    Tendsto (cylinderMap i) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((periodicSolutionLoop (orbit i.castSucc).2).toLoop t))
  tendsto_atTop : ∀ i (t : unitInterval),
    Tendsto (cylinderMap i) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((periodicSolutionLoop (orbit i.succ).2).toLoop t))
  /-- The coordinates of the points of attachment of the trees on each level. -/
  Z : Fin (k + 1) → Finset (ℝ × AddCircle (1 : ℝ))
  /-- The rooted tree of levels at each point of attachment. -/
  tree (x : (i : Fin (k + 1)) × Z i) : BubbleLevelTree 0
  /-- The sphere of a level of a tree. -/
  sphere (x : (i : Fin (k + 1)) × Z i) : (tree x).ι → OnePoint ℂ → M
  /-- The spheres of each tree form a stable attached tree of `J_{ℓ i s}`-holomorphic spheres,
  with `s` the first coordinate of the point of attachment `x`, whose root takes at `∞` the value
  of the map of the level at `x`, read through `Function.Periodic.lift` in the coordinate `t`. -/
  isStablePseudoholomorphic (x : (i : Fin (k + 1)) × Z i) :
    (tree x).IsStablePseudoholomorphic (σ.J ((flowLine x.1).curve x.2.val.1)) (sphere x)
      (Function.Periodic.lift (f := fun t ↦ cylinderMap x.1 (x.2.val.1, t))
        (fun t ↦ cylinderMap_add_one x.1 x.2.val.1 t) x.2.val.2)
  vsub_chain_ofAsymptotic :
    (β -ᵥ (CylinderClass.chain (fun j ↦ periodicSolutionLoop (orbit j).2) fun i ↦
        CylinderClass.ofAsymptotic (contMDiff_cylinderMap i).continuous
          (fun s ↦ by simpa using (cylinderMap_add_one i s 0).symm)
          (tendsto_atBot i) (tendsto_atTop i)).cast
        (congrArg (fun o ↦ periodicSolutionLoop o.2) orbit_zero)
        (congrArg (fun o ↦ periodicSolutionLoop o.2) orbit_last)).val =
      -(∑ x, ∑ a, sphericalClass
        ⟨sphere x a, ((isStablePseudoholomorphic x).contMDiff a).continuous⟩).val
  nonempty_of_cylinderMap_eq (i : Fin (k + 1)) :
    (∀ s s', flowLine i s = flowLine i s') →
      (∀ s s' t, cylinderMap i (s, t) = cylinderMap i (s', t)) → (Z i).Nonempty

namespace BubblingLimit

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (L : BubblingLimit σ γx γy β)

/-! ### The classes of the levels -/

/-- The map of a level takes the same values at `t = 0` and `t = 1`. -/
theorem cylinderMap_zero (i : Fin (L.k + 1)) (s : ℝ) :
    L.cylinderMap i (s, 0) = L.cylinderMap i (s, 1) := by
  simpa using (L.cylinderMap_add_one i s 0).symm

/-- **The root sphere of a tree takes at `∞` the value of its level at the point of
attachment**: for the tree at `x = ⟨i, p⟩` and every real `t` whose class in `ℝ/ℤ` is the
second coordinate of `p`, the sphere of the root takes at `∞` the value of the map of the level
`i` at `(s, t)`, with `s` the first coordinate of `p`. -/
theorem sphere_root_infty (x : (i : Fin (L.k + 1)) × L.Z i) {t : ℝ}
    (ht : (t : AddCircle (1 : ℝ)) = x.2.val.2) :
    L.sphere x (L.tree x).root ∞ = L.cylinderMap x.1 (x.2.val.1, t) := by
  rw [(L.isStablePseudoholomorphic x).apply_root_infty, ← ht]
  exact Function.Periodic.lift_coe _ t

/-- **The class of the level `i`**: the class of cylinders `CylinderClass.ofAsymptotic` of its map,
from the loop of `γ i` to the loop of `γ (i + 1)`. -/
def cylinderClass (i : Fin (L.k + 1)) :
    CylinderClass (periodicSolutionLoop (L.orbit i.castSucc).2)
      (periodicSolutionLoop (L.orbit i.succ).2) :=
  CylinderClass.ofAsymptotic (L.contMDiff_cylinderMap i).continuous (L.cylinderMap_zero i)
    (L.tendsto_atBot i) (L.tendsto_atTop i)

theorem cylinderClass_def (i : Fin (L.k + 1)) :
    L.cylinderClass i =
      CylinderClass.ofAsymptotic (L.contMDiff_cylinderMap i).continuous (L.cylinderMap_zero i)
        (L.tendsto_atBot i) (L.tendsto_atTop i) :=
  (rfl)

/-- **The class of a bubbling limit through its levels**: `β` differs from the concatenation of
the classes of the levels, read from the loop of `γy` to the loop of `γx`, by minus the sum of the
spherical classes of all the spheres, in `H₂(M; ℤ)`. -/
theorem val_vsub_chain_cylinderClass :
    (β -ᵥ (CylinderClass.chain (fun j ↦ periodicSolutionLoop (L.orbit j).2) L.cylinderClass).cast
        (congrArg (fun o ↦ periodicSolutionLoop o.2) L.orbit_zero)
        (congrArg (fun o ↦ periodicSolutionLoop o.2) L.orbit_last)).val =
      -(∑ x, ∑ a, sphericalClass
        ⟨L.sphere x a, ((L.isStablePseudoholomorphic x).contMDiff a).continuous⟩).val := by
  rw [funext L.cylinderClass_def]
  exact L.vsub_chain_ofAsymptotic

/-! ### The domain -/

/-- **The domain of a bubbling limit**: the chain of `k + 1` cylinders with the tree of
spheres `(L.tree ⟨i, p⟩).treeCurve` glued by its mark to the point of coordinates `p ∈ Z i` of
the cylinder `i`. -/
abbrev domain : TrajectoryDomain :=
  TrajectoryDomain.chainAttachTrees L.Z fun x ↦ (L.tree x).treeCurve

/-- **The domain of a bubbling limit has `k + 1` cylinders.** -/
theorem length_domain : L.domain.length = L.k :=
  TrajectoryDomain.length_chainAttachTrees _ _

/-- **The components of the domain of a bubbling limit** are the levels `i : Fin (k + 1)` of the
chain and the levels of the trees: the components of the tree at `x` are its levels
`(L.tree x).ι`. -/
abbrev componentEquiv :
    Fin (L.k + 1) ⊕ (Σ x : (i : Fin (L.k + 1)) × L.Z i, (L.tree x).ι) ≃ L.domain.V :=
  TrajectoryDomain.chainAttachTreesEquiv L.Z (fun x ↦ (L.tree x).treeCurve)

/-- **The cylinders of the domain of a bubbling limit are the levels of the chain**: the
cylinder `i` of the domain is the level `i`. -/
theorem cylinders_domain (i : Fin (L.k + 1)) :
    L.domain.cylinders (Fin.cast (by rw [length_domain]) i) = L.componentEquiv (.inl i) :=
  TrajectoryDomain.cylinders_chainAttachTrees _ _ i

/-- A level of the chain is a cylinder of the domain of a bubbling limit. -/
theorem componentEquiv_inl_mem_range_cylinders (i : Fin (L.k + 1)) :
    L.componentEquiv (.inl i) ∈ range L.domain.cylinders :=
  TrajectoryDomain.chainAttachTreesEquiv_inl_mem_range_cylinders _ _ i

/-- **A level of a tree is not a cylinder** of the domain of a bubbling limit. -/
theorem componentEquiv_inr_notMem_range_cylinders (x : (i : Fin (L.k + 1)) × L.Z i)
    (a : (L.tree x).ι) : L.componentEquiv (.inr ⟨x, a⟩) ∉ range L.domain.cylinders :=
  TrajectoryDomain.chainAttachTreesEquiv_inr_notMem_range_cylinders _
    (fun x ↦ (L.tree x).treeCurve) x a

/-- **A level of the tree at `⟨i, p⟩` is attached at the point of coordinates `p`** of the
cylinder `i`: the cylindrical coordinates of its point of attachment are `p`. So the structure
`J_{ℓ i s}` of the field `isStablePseudoholomorphic`, with `s` the first coordinate of `p`, is
the one at which `Trajectory` asks the sphere of that component to be pseudoholomorphic. -/
theorem cylinderCoord_attachmentPoint_componentEquiv_inr (x : (i : Fin (L.k + 1)) × L.Z i)
    (a : (L.tree x).ι) :
    OnePoint.cylinderCoord (L.domain.attachmentPoint (L.componentEquiv (.inr ⟨x, a⟩))) =
      x.2.val := by
  rw [TrajectoryDomain.attachmentPoint_chainAttachTreesEquiv_inr, OnePoint.cylinderCoord_coe,
    Complex.cylinderCoord_cylinderExp]

/-! ### The map on the domain -/

/-- **The map of the tree of spheres at `x`** on its glued curve: the sphere `L.sphere x a` on
the component of the level `a`. It is `BubbleLevelTree.lift` of the spheres, which agree at the
nodes by the field `isStablePseudoholomorphic`. -/
def treeMap (x : (i : Fin (L.k + 1)) × L.Z i) : GluedCurve (L.tree x).nodeData → M :=
  (L.tree x).lift (L.sphere x) ((L.isStablePseudoholomorphic x).isAttached)

theorem treeMap_def (x : (i : Fin (L.k + 1)) × L.Z i) :
    L.treeMap x = (L.tree x).lift (L.sphere x) ((L.isStablePseudoholomorphic x).isAttached) :=
  (rfl)

/-- **The map of a tree of spheres reads as the sphere of each level.** -/
@[simp]
theorem treeMap_mk (x : (i : Fin (L.k + 1)) × L.Z i) (a : (L.tree x).ι) (z : OnePoint ℂ) :
    L.treeMap x (Quotient.mk _ ⟨a, z⟩) = L.sphere x a z := by
  rw [treeMap_def, BubbleLevelTree.lift_mk]

/-- **The map of a tree of spheres is continuous.** -/
theorem continuous_treeMap (x : (i : Fin (L.k + 1)) × L.Z i) : Continuous (L.treeMap x) := by
  rw [treeMap_def]
  exact BubbleLevelTree.continuous_lift _ _ fun a ↦
    ((L.isStablePseudoholomorphic x).contMDiff a).continuous

/-- The map of the tree at `x = ⟨i, (s, t)⟩` takes at its mark, the point `∞` of the root's
sphere, the value of the map of the level `i` at `(s, t)`. -/
theorem treeMap_mk_marking_point_none (x : (i : Fin (L.k + 1)) × L.Z i) {s t : ℝ}
    (hst : ((s, t) : ℝ × AddCircle (1 : ℝ)) = x.2.val) :
    L.treeMap x (Quotient.mk _ ((L.tree x).treeCurve.marking.point none)) =
      L.cylinderMap x.1 (s, t) := by
  rw [BubbleLevelTree.marking_point_treeCurve, treeMap_mk,
    show s = x.2.val.1 from congrArg Prod.fst hst]
  exact L.sphere_root_infty x (congrArg Prod.snd hst)

/-- At the mark of the tree at `x = ⟨i, (s, t)⟩`, the map of the tree takes the value at the point
`(s, t)` of the cylinder `i` of the map `TrajectoryDomain.cylinderLift` of the maps of the levels
on the chain. This is the agreement at the marks under which
`TrajectoryDomain.chainAttachTreesLift` glues these maps into `map`. -/
theorem treeMap_mk_marking_point_none_eq_cylinderLift (x : (i : Fin (L.k + 1)) × L.Z i)
    {s t : ℝ} (hst : ((s, t) : ℝ × AddCircle (1 : ℝ)) = x.2.val) :
    L.treeMap x (Quotient.mk _ ((L.tree x).treeCurve.marking.point none)) =
      (TrajectoryDomain.chain L.k).cylinderLift
        (fun i ↦ L.cylinderMap (Fin.cast (by rw [TrajectoryDomain.length_chain]) i))
        (fun _ ↦ L.cylinderMap_add_one _)
        ((TrajectoryDomain.chain L.k).cylinderPoint
          (Fin.cast (by rw [TrajectoryDomain.length_chain]) x.1) (s, t)) := by
  rw [L.treeMap_mk_marking_point_none x hst, TrajectoryDomain.cylinderLift_cylinderPoint,
    Fin.cast_cast, Fin.cast_eq_self]

/-- **The map of a bubbling limit** on the punctured domain of the limit: the map of the level `i`
on the cylinder `i` (`map_cylinderPoint`), and the sphere of the level `a` of the tree at `x` on
the component of that level (`map_spherePoint`). It is glued by
`TrajectoryDomain.chainAttachTreesLift` from the map `TrajectoryDomain.cylinderLift` of the maps
of the levels on the chain and the maps `treeMap x` of the trees, which agree at the marks of the
trees by `sphere_root_infty` (`treeMap_mk_marking_point_none_eq_cylinderLift`). -/
def map : L.domain.punctured → M :=
  TrajectoryDomain.chainAttachTreesLift L.Z (fun x ↦ (L.tree x).treeCurve)
    ((TrajectoryDomain.chain L.k).cylinderLift
      (fun i ↦ L.cylinderMap (Fin.cast (by rw [TrajectoryDomain.length_chain]) i))
      fun _ ↦ L.cylinderMap_add_one _)
    L.treeMap

theorem map_def : L.map = TrajectoryDomain.chainAttachTreesLift L.Z (fun x ↦ (L.tree x).treeCurve)
    ((TrajectoryDomain.chain L.k).cylinderLift
      (fun i ↦ L.cylinderMap (Fin.cast (by rw [TrajectoryDomain.length_chain]) i))
      fun _ ↦ L.cylinderMap_add_one _)
    L.treeMap :=
  (rfl)

/-- **The map of a bubbling limit is continuous.** -/
theorem continuous_map : Continuous L.map := by
  rw [map_def]
  exact TrajectoryDomain.continuous_chainAttachTreesLift
    L.treeMap_mk_marking_point_none_eq_cylinderLift
    (TrajectoryDomain.continuous_cylinderLift _ _
      fun i ↦ (L.contMDiff_cylinderMap _).continuous)
    L.continuous_treeMap

/-- The map of a bubbling limit reads as `treeMap x` on the glued curve of the tree at `x`. -/
@[simp]
theorem map_chainAttachTreesInrPunctured (x : (i : Fin (L.k + 1)) × L.Z i)
    (b : GluedCurve (L.tree x).treeCurve.data) :
    L.map (TrajectoryDomain.chainAttachTreesInrPunctured L.Z (fun x ↦ (L.tree x).treeCurve) x b) =
      L.treeMap x b := by
  rw [map_def, TrajectoryDomain.chainAttachTreesLift_chainAttachTreesInrPunctured
    L.treeMap_mk_marking_point_none_eq_cylinderLift]

/-- **The map of a bubbling limit reads as the map of the level `i` on the cylinder `i`**: at the
point of coordinates `(s, t)` of the cylinder `i`, it takes the value `L.cylinderMap i (s, t)`. -/
@[simp]
theorem map_cylinderPoint (i : Fin (L.k + 1)) (p : ℝ × ℝ) :
    L.map (L.domain.cylinderPoint (Fin.cast (by rw [length_domain]) i) p) =
      L.cylinderMap i p := by
  have h := (TrajectoryDomain.chain L.k).attachTreesInlPunctured_cylinderPoint
    (TrajectoryDomain.chainAttachPoints L.Z)
    (TrajectoryDomain.chainTrees L.Z fun x ↦ (L.tree x).treeCurve)
    (Fin.cast (by rw [TrajectoryDomain.length_chain]) i) p
  rw [Fin.cast_cast] at h
  rw [← h, map_def, TrajectoryDomain.chainAttachTreesLift_attachTreesInlPunctured
    L.treeMap_mk_marking_point_none_eq_cylinderLift]
  simp only [TrajectoryDomain.cylinderLift_cylinderPoint, Fin.cast_cast, Fin.cast_eq_self]

/-- **The map of a bubbling limit reads as the sphere of each level of the trees**: at the point
`z` of the component of the level `a` of the tree at `x`, it takes the value
`L.sphere x a z`. -/
@[simp]
theorem map_spherePoint (x : (i : Fin (L.k + 1)) × L.Z i) (a : (L.tree x).ι) (z : OnePoint ℂ) :
    L.map (L.domain.spherePoint (L.componentEquiv_inr_notMem_range_cylinders x a) z) =
      L.sphere x a z := by
  rw [← TrajectoryDomain.chainAttachTreesInrPunctured_mk, map_chainAttachTreesInrPunctured,
    treeMap_mk]

/-! ### The trajectory of a bubbling limit -/

/-- The map of a bubbling limit reads on the cylinder `i` of its domain as the map of the level
`Fin.cast _ i`: `map_cylinderPoint` with the cylinder indexed by the domain. -/
theorem map_cylinderPoint_cast (i : Fin (L.domain.length + 1)) (p : ℝ × ℝ) :
    L.map (L.domain.cylinderPoint i p) = L.cylinderMap (Fin.cast (by rw [length_domain]) i) p := by
  have h := L.map_cylinderPoint (Fin.cast (by rw [length_domain]) i) p
  rwa [Fin.cast_cast, Fin.cast_eq_self] at h

/-- **A component of the domain of a bubbling limit that is not a cylinder is a level of a
tree.** -/
theorem exists_componentEquiv_inr_eq {v : L.domain.V} (hv : v ∉ range L.domain.cylinders) :
    ∃ p, L.componentEquiv (.inr p) = v := by
  obtain ⟨i | p, rfl⟩ := L.componentEquiv.surjective v
  · exact absurd (L.componentEquiv_inl_mem_range_cylinders i) hv
  · exact ⟨p, rfl⟩

/-- **A sum over the components of the domain of a bubbling limit that are not cylinders** is
the sum over the trees and their levels, through `componentEquiv`. -/
theorem finsum_notMem_range_cylinders {A : Type*} [AddCommMonoid A]
    (f : ∀ v : L.domain.V, v ∉ range L.domain.cylinders → A) :
    ∑ᶠ (v) (hv : v ∉ range L.domain.cylinders), f v hv =
      ∑ x, ∑ a, f _ (L.componentEquiv_inr_notMem_range_cylinders x a) := by
  simp only [finsum_eq_sum_of_fintype, finsum_eq_dif]
  rw [← L.componentEquiv.sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma,
    Finset.sum_eq_zero fun i _ ↦
      dite_eq_right (not_not.2 (L.componentEquiv_inl_mem_range_cylinders i)), zero_add]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦
    dite_eq_left (L.componentEquiv_inr_notMem_range_cylinders x a)

/-- **The classes of the spheres of a bubbling limit, over its domain**: the sum, over the
components of the domain that are not cylinders, of the spherical classes of the map of the limit
on them is the sum, over the trees and their levels, of the spherical classes of the spheres. -/
theorem finsum_sphericalClass_map_spherePoint :
    (∑ᶠ (v) (hv : v ∉ range L.domain.cylinders),
        sphericalClass ⟨fun z ↦ L.map (L.domain.spherePoint hv z),
          L.continuous_map.comp (L.domain.continuous_spherePoint hv)⟩) =
      ∑ x, ∑ a, sphericalClass
        ⟨L.sphere x a, ((L.isStablePseudoholomorphic x).contMDiff a).continuous⟩ := by
  rw [finsum_notMem_range_cylinders]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  ext z
  exact L.map_spherePoint x a z

/-- **The pre-trajectory of a bubbling limit**: the map `L.map` on the domain of the limit, with
the flow line of the level `i` on the cylinder `i` and the periodic solutions `γ j` of the levels
at the punctures. -/
-- Exposed so that its domain is seen to be `L.domain`: without this, the statements of the
-- reading lemmas below do not typecheck, in this file or in others.
@[expose] def toPreTrajectory : PreTrajectory σ γx γy β where
  domain := L.domain
  flowLine i := L.flowLine (Fin.cast (by rw [length_domain]) i)
  orbit j := L.orbit (Fin.cast (by rw [length_domain]) j)
  orbit_zero := by simpa using L.orbit_zero
  orbit_last := by simpa using L.orbit_last
  fst_orbit_castSucc i := by
    simpa using L.fst_orbit_castSucc (Fin.cast (by rw [length_domain]) i)
  fst_orbit_succ i := by simpa using L.fst_orbit_succ (Fin.cast (by rw [length_domain]) i)
  u := L.map
  continuous_u := L.continuous_map
  contMDiff_cylinder i := by
    simp_rw [map_cylinderPoint_cast]
    exact L.contMDiff_cylinderMap _
  contMDiff_sphere v hv := by
    obtain ⟨⟨x, a⟩, rfl⟩ := L.exists_componentEquiv_inr_eq hv
    simp_rw [map_spherePoint]
    exact (L.isStablePseudoholomorphic x).contMDiff a
  tendsto_atBot i t := by
    simp_rw [map_cylinderPoint_cast]
    exact L.tendsto_atBot _ t
  tendsto_atTop i t := by
    simp_rw [map_cylinderPoint_cast]
    exact L.tendsto_atTop _ t
  vsub_chain_ofAsymptotic := by
    rw [finsum_sphericalClass_map_spherePoint, ← L.val_vsub_chain_cylinderClass]
    congr 2
    refine CylinderClass.cast_chain_eq_of_finCast (congrArg (· + 1) L.length_domain)
      (f := fun j ↦ periodicSolutionLoop (L.orbit j).2) (c := L.cylinderClass) (fun _ ↦ rfl)
      (fun i ↦ ?_) _ _ _ _
    rw [CylinderClass.cast_rfl, cylinderClass_def]
    exact CylinderClass.ofAsymptotic_congr _ _ _ _ (L.map_cylinderPoint_cast i)

/-- The domain of the pre-trajectory of a bubbling limit is the domain of the limit. -/
@[simp]
theorem domain_toPreTrajectory : L.toPreTrajectory.domain = L.domain :=
  (rfl)

/-- The flow line of the cylinder `i` of the pre-trajectory of a bubbling limit is that of the
level `Fin.cast _ i`. -/
@[simp]
theorem flowLine_toPreTrajectory (i : Fin (L.toPreTrajectory.domain.length + 1)) :
    L.toPreTrajectory.flowLine i =
      L.flowLine (Fin.cast (by rw [domain_toPreTrajectory, length_domain]) i) :=
  (rfl)

/-- The periodic solution at the puncture `j` of the pre-trajectory of a bubbling limit is the
periodic solution `γ (Fin.cast _ j)` of the limit. -/
@[simp]
theorem orbit_toPreTrajectory (j : Fin (L.toPreTrajectory.domain.length + 2)) :
    L.toPreTrajectory.orbit j =
      L.orbit (Fin.cast (by rw [domain_toPreTrajectory, length_domain]) j) :=
  (rfl)

/-- The map of the pre-trajectory of a bubbling limit is the map of the limit. -/
@[simp]
theorem u_toPreTrajectory : L.toPreTrajectory.u = L.map :=
  (rfl)

/-- **The cylinder maps of the pre-trajectory of a bubbling limit are the maps of the levels**:
the map of the cylinder `i` is the map of the level `Fin.cast _ i`. -/
@[simp]
theorem cylinderMap_toPreTrajectory (i : Fin (L.toPreTrajectory.domain.length + 1)) :
    L.toPreTrajectory.cylinderMap i =
      L.cylinderMap (Fin.cast (by rw [domain_toPreTrajectory, length_domain]) i) := by
  ext p
  exact L.map_cylinderPoint_cast i p

/-- **The sphere maps of the pre-trajectory of a bubbling limit are the spheres of the trees**:
the map of the component of the level `a` of the tree at `x` is the sphere `L.sphere x a`. -/
@[simp]
theorem coe_sphereMap_toPreTrajectory (x : (i : Fin (L.k + 1)) × L.Z i) (a : (L.tree x).ι) :
    ⇑(L.toPreTrajectory.sphereMap (L.componentEquiv_inr_notMem_range_cylinders x a)) =
      L.sphere x a :=
  -- `sphereMap_apply` is used as a term: `rw` cannot see through the domain of
  -- `L.toPreTrajectory`, which is `L.domain` only up to unfolding
  funext fun z ↦ (PreTrajectory.sphereMap_apply L.toPreTrajectory
    (L.componentEquiv_inr_notMem_range_cylinders x a) z).trans (L.map_spherePoint x a z)

/-- **The point of attachment of a sphere of the pre-trajectory of a bubbling limit**: for the
component of the level `a` of the tree at `x = ⟨i, (s, t)⟩`, the curve of the flow line of the
cylinder to which it is attached, at the first coordinate of its point of attachment, is
`(L.flowLine i).curve s`. -/
theorem curve_flowLine_attachedIndex_componentEquiv_inr (x : (i : Fin (L.k + 1)) × L.Z i)
    (a : (L.tree x).ι) :
    (L.toPreTrajectory.flowLine
        (L.toPreTrajectory.domain.attachedIndex (L.componentEquiv (.inr ⟨x, a⟩)))).curve
        (OnePoint.cylinderCoord
          (L.toPreTrajectory.domain.attachmentPoint (L.componentEquiv (.inr ⟨x, a⟩)))).1 =
      (L.flowLine x.1).curve x.2.val.1 := by
  dsimp only [toPreTrajectory]
  simp_rw [TrajectoryDomain.attachedIndex_chainAttachTreesEquiv_inr, Fin.cast_cast,
    Fin.cast_eq_self, cylinderCoord_attachmentPoint_componentEquiv_inr]

/-- **The Floer trajectory of a bubbling limit**, of type `(σ, γx, γy, β)`: the pre-trajectory
`toPreTrajectory`, whose cylinders solve the Floer equation since the maps of the levels do, and
whose spheres are pseudoholomorphic for the structure `J_{ℓ i s}` at their point of attachment
`(s, t) ∈ Z i` on the cylinder `i`, since the spheres of the trees are. -/
-- Exposed so that the domain of the trajectory is seen to be `L.domain`, as for
-- `toPreTrajectory`: without this, the statements on its components in other files do not
-- typecheck.
@[expose] def toTrajectory : Trajectory σ γx γy β where
  toPreTrajectory := L.toPreTrajectory
  floerOperator_cylinder i z := by
    have h := L.floerOperator_cylinderMap (Fin.cast (by simp) i) z
    rw [← cylinderMap_toPreTrajectory, ← flowLine_toPreTrajectory] at h
    exact h
  isPseudoholomorphic_sphere v hv := by
    obtain ⟨⟨x, a⟩, rfl⟩ := L.exists_componentEquiv_inr_eq hv
    rw [curve_flowLine_attachedIndex_componentEquiv_inr]
    convert (L.isStablePseudoholomorphic x).isPseudoholomorphic a using 1
    rw [← L.coe_sphereMap_toPreTrajectory x a]
    -- `sphereMap_apply` is used as a term, as in `coe_sphereMap_toPreTrajectory`
    exact funext fun z ↦ (PreTrajectory.sphereMap_apply L.toPreTrajectory hv z).symm

/-- The pre-trajectory underlying the trajectory of a bubbling limit is `toPreTrajectory`. -/
@[simp]
theorem toPreTrajectory_toTrajectory : L.toTrajectory.toPreTrajectory = L.toPreTrajectory :=
  (rfl)

end BubblingLimit

end SymplecticGeometry.Floer

end
