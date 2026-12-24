/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeCurve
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
  cylinder, and at each `x = ⟨i, p⟩` with `p ∈ Z i` a finite rooted tree of levels `ι x`, with a
  parent map and the bubbling point `w x a ∈ ℝ × ℝ` of each level `a` on the plane of its parent,
  as `SymplecticGeometry.Floer.bubbleTreeCurve` takes them;
* one smooth sphere `sphere x a : OnePoint ℂ → M` for each level `a` of the tree at `x`,
  pseudoholomorphic for the almost complex structure of `σ` at the point of the flow line of the
  level `i` with the coordinate `s` of `p`. A child's sphere takes at `∞` the value of its
  parent's sphere at its bubbling point, the form in which
  `TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint_infty_eq`
  gives it, and the sphere of the root takes at `∞` the value of the cylinder map at `p`;
* the classes: `β` is the concatenation of the classes of cylinders of the levels
  (`SymplecticGeometry.CylinderClass.ofAsymptotic`) translated by minus the spherical classes of
  all the spheres, as in the field `PreTrajectory.vsub_chain_ofAsymptotic`;
* stability: a level of a tree whose sphere is constant has at least two children, as
  `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsBalanced.two_le_card_of_forall_eq` gives for the
  ghost levels; and a level of the chain whose flow line is constant and whose cylinder map does
  not depend on `s` carries at least one tree. They are
  meant to give each component that `SymplecticGeometry.Floer.PreTrajectory.IsTrivialComponent`
  calls trivial the three special points that
  `SymplecticGeometry.Floer.Trajectory.isStable_iff_forall_trivial` asks for: such a sphere has a
  node at `∞`, to its parent or to the cylinder, and one node for each child, and such a cylinder
  has its two ends and one node for each tree.

The domain of the limit, `SymplecticGeometry.Floer.BubblingLimit.domain`, is
`SymplecticGeometry.Floer.TrajectoryDomain.chainAttachTrees` of the sets `Z i` and of the trees of
spheres `SymplecticGeometry.Floer.BubblingLimit.tree x` of the levels. It has `k + 1` cylinders
(`length_domain`), and its components are the levels of the chain and the levels of the trees
(`componentEquiv`); the level `a` of the tree at `⟨i, p⟩` is attached to the cylinder `i` at the
point of coordinates `p`.

The map of the limit, `SymplecticGeometry.Floer.BubblingLimit.map`, is the map on the punctured
domain that is the map of the level `i` on the cylinder `i` and the sphere of the level `a` on the
component of `a` (`map_cylinderPoint`, `map_spherePoint`). On each tree, the spheres agree at the
nodes, so they define a map `treeMap x` on its glued curve, through Tau Ceti's
`TauCeti.NodalGluing.GluedCurve.lift`; at its mark it agrees with the map of the level, and
`TrajectoryDomain.chainAttachTreesLift` glues these maps with the maps of the levels on the chain
into a continuous map (`continuous_map`).

## Main definitions

* `SymplecticGeometry.Floer.BubblingLimit`: the data of a bubbling limit of type
  `(σ, γx, γy, β)`.
* `SymplecticGeometry.Floer.BubblingLimit.cylinderClass`: the class of cylinders of a level.
* `SymplecticGeometry.Floer.BubblingLimit.tree`: the tree of spheres at a point of attachment.
* `SymplecticGeometry.Floer.BubblingLimit.domain`: the domain of the limit.
* `SymplecticGeometry.Floer.BubblingLimit.componentEquiv`: its components, as the levels of the
  chain and of the trees.
* `SymplecticGeometry.Floer.BubblingLimit.treeMap`: the map of a tree of spheres on its glued
  curve.
* `SymplecticGeometry.Floer.BubblingLimit.map`: the map of the limit on its punctured domain.

## Main results

* `SymplecticGeometry.Floer.BubblingLimit.val_vsub_chain_cylinderClass`: `β` through the classes
  of the levels and of the spheres.
* `SymplecticGeometry.Floer.BubblingLimit.length_domain`: the domain has `k + 1` cylinders.
* `SymplecticGeometry.Floer.BubblingLimit.cylinders_domain`,
  `SymplecticGeometry.Floer.BubblingLimit.attachedIndex_componentEquiv_inr`,
  `SymplecticGeometry.Floer.BubblingLimit.attachedCylinder_componentEquiv_inr`,
  `SymplecticGeometry.Floer.BubblingLimit.attachmentPoint_componentEquiv_inr` and their
  neighbours: the lemmas of `TrajectoryDomain.chainAttachTrees` on cylinders and points of
  attachment, restated for `domain` and `componentEquiv` so that `simp` finds them.
* `SymplecticGeometry.Floer.BubblingLimit.cylinderCoord_attachmentPoint_componentEquiv_inr`: the
  level `a` of the tree at `⟨i, p⟩` is attached to its cylinder at the point of coordinates `p`.
* `SymplecticGeometry.Floer.BubblingLimit.continuous_map`: the map of the limit is continuous.
* `SymplecticGeometry.Floer.BubblingLimit.map_cylinderPoint`,
  `SymplecticGeometry.Floer.BubblingLimit.map_spherePoint`: it reads as the map of each level along
  `cylinderPoint` and as the sphere of each level of the trees along `spherePoint`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 5.3 and Appendix D, for bubble trees and trees of spheres.
-/

public noncomputable section

open Filter Set TauCeti NodalGluing
open scoped Manifold Topology OnePoint TauCeti.ComplexManifold
open Complex (equivRealProdCLM)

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
  at each `x = ⟨i, p⟩` a finite type `ι x` of levels of a tree, with a root, a parent map whose
  only level without a parent is the root and under which "`a` is a child of `b`" is well
  founded, and the point `w x a ∈ ℝ × ℝ` of the plane of its parent at which each level `a` is
  found, distinct for distinct children of one level, and set to `0` for the root;
* for each level `a` of the tree at `x = ⟨i, p⟩`, a smooth sphere `sphere x a : OnePoint ℂ → M`,
  pseudoholomorphic for the structure `J_{ℓ i s}` with `s` the first coordinate of `p`, such that
  the sphere of a child `a` of `b` takes at `∞` the value of the sphere of `b` at the point
  `w x a`, read in `ℂ` through `Complex.equivRealProdCLM`, and the sphere of the root takes at `∞`
  the value of `u i` at `p`;

such that

* `β` is the concatenation of the classes `CylinderClass.ofAsymptotic` of the maps `u i`
  translated by the classes of all the spheres: the difference of the two classes, in `H₂(M; ℤ)`,
  is minus the sum of the spherical classes `sphericalClass` of the spheres, as in the field
  `PreTrajectory.vsub_chain_ofAsymptotic`;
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
  /-- The levels of the tree at each point of attachment. -/
  ι : ((i : Fin (k + 1)) × Z i) → Type
  [fintype (x : (i : Fin (k + 1)) × Z i) : Fintype (ι x)]
  /-- The root of each tree. -/
  root (x : (i : Fin (k + 1)) × Z i) : ι x
  /-- The parent of a level of a tree: `none` for the root. -/
  parent (x : (i : Fin (k + 1)) × Z i) : ι x → Option (ι x)
  parent_eq_none_iff (x : (i : Fin (k + 1)) × Z i) (a : ι x) : parent x a = none ↔ a = root x
  wellFounded_parent (x : (i : Fin (k + 1)) × Z i) : WellFounded fun a b ↦ parent x a = some b
  /-- The bubbling point of a level of a tree, on the plane of its parent. -/
  w (x : (i : Fin (k + 1)) × Z i) : ι x → ℝ × ℝ
  /-- The root has no parent, so no bubbling point; its value of `w` is fixed at `0`. -/
  w_root (x : (i : Fin (k + 1)) × Z i) : w x (root x) = 0
  injOn_w (x : (i : Fin (k + 1)) × Z i) (b : ι x) : InjOn (w x) {a | parent x a = some b}
  /-- The sphere of a level of a tree. -/
  sphere (x : (i : Fin (k + 1)) × Z i) : ι x → OnePoint ℂ → M
  contMDiff_sphere (x : (i : Fin (k + 1)) × Z i) (a : ι x) :
    ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (sphere x a)
  isPseudoholomorphic_sphere (x : (i : Fin (k + 1)) × Z i) (a : ι x) :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (σ.J ((flowLine x.1).curve x.2.val.1)) (sphere x a)
  sphere_infty_of_parent_eq_some (x : (i : Fin (k + 1)) × Z i) {a b : ι x} :
    parent x a = some b → sphere x a ∞ = sphere x b (equivRealProdCLM.symm (w x a) : ℂ)
  sphere_root_infty (x : (i : Fin (k + 1)) × Z i) (t : ℝ) :
    (t : AddCircle (1 : ℝ)) = x.2.val.2 → sphere x (root x) ∞ = cylinderMap x.1 (x.2.val.1, t)
  vsub_chain_ofAsymptotic :
    (β -ᵥ (CylinderClass.chain (fun j ↦ periodicSolutionLoop (orbit j).2) fun i ↦
        CylinderClass.ofAsymptotic (contMDiff_cylinderMap i).continuous
          (fun s ↦ by simpa using (cylinderMap_add_one i s 0).symm)
          (tendsto_atBot i) (tendsto_atTop i)).cast
        (congrArg (fun o ↦ periodicSolutionLoop o.2) orbit_zero)
        (congrArg (fun o ↦ periodicSolutionLoop o.2) orbit_last)).val =
      -(∑ x, ∑ a, sphericalClass ⟨sphere x a, (contMDiff_sphere x a).continuous⟩).val
  two_le_natCard_of_sphere_eq (x : (i : Fin (k + 1)) × Z i) (a : ι x) :
    (∀ z z', sphere x a z = sphere x a z') → 2 ≤ Nat.card {b // parent x b = some a}
  nonempty_of_cylinderMap_eq (i : Fin (k + 1)) :
    (∀ s s', flowLine i s = flowLine i s') →
      (∀ s s' t, cylinderMap i (s, t) = cylinderMap i (s', t)) → (Z i).Nonempty

namespace BubblingLimit

attribute [instance] fintype
attribute [simp] w_root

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
      -(∑ x, ∑ a, sphericalClass ⟨L.sphere x a, (L.contMDiff_sphere x a).continuous⟩).val := by
  rw [funext L.cylinderClass_def]
  exact L.vsub_chain_ofAsymptotic

/-! ### The domain -/

/-- **The tree of spheres at the point of attachment `x`**: the tree
`SymplecticGeometry.Floer.bubbleTreeCurve` of the root, the parent map and the bubbling points of
the levels `L.ι x`, with one sphere for each level and its mark at `∞` of the root's sphere. It
is reducible, as `bubbleTreeCurve` is, so that its components are seen to be the levels. -/
abbrev tree (x : (i : Fin (L.k + 1)) × L.Z i) : StableCurve.TreeCurve (Option Empty) :=
  letI := Classical.decEq (L.ι x)
  bubbleTreeCurve (L.root x) (L.parent x) (L.w x) (L.parent_eq_none_iff x) (L.injOn_w x)
    (L.wellFounded_parent x)

/-- **The domain of a bubbling limit**: the chain of `k + 1` cylinders with the tree of spheres
`L.tree ⟨i, p⟩` glued by its mark to the point of coordinates `p ∈ Z i` of the cylinder `i`. -/
abbrev domain : TrajectoryDomain :=
  TrajectoryDomain.chainAttachTrees L.Z L.tree

/-- **The domain of a bubbling limit has `k + 1` cylinders.** -/
theorem length_domain : L.domain.length = L.k :=
  TrajectoryDomain.length_chainAttachTrees L.Z L.tree

/-- **The components of the domain of a bubbling limit** are the levels `i : Fin (k + 1)` of the
chain and the levels of the trees: the components of the tree at `x` are its levels `L.ι x`. -/
abbrev componentEquiv : Fin (L.k + 1) ⊕ (Σ x : (i : Fin (L.k + 1)) × L.Z i, L.ι x) ≃ L.domain.V :=
  TrajectoryDomain.chainAttachTreesEquiv L.Z L.tree

/-- **The cylinders of the domain of a bubbling limit are the levels of the chain**: the
cylinder `i` of the domain is the level `i`. -/
theorem cylinders_domain (i : Fin (L.k + 1)) :
    L.domain.cylinders (Fin.cast (by rw [length_domain]) i) = L.componentEquiv (.inl i) :=
  TrajectoryDomain.cylinders_chainAttachTrees L.Z L.tree i

/-- A level of the chain is a cylinder of the domain of a bubbling limit. -/
theorem componentEquiv_inl_mem_range_cylinders (i : Fin (L.k + 1)) :
    L.componentEquiv (.inl i) ∈ range L.domain.cylinders :=
  TrajectoryDomain.chainAttachTreesEquiv_inl_mem_range_cylinders L.Z L.tree i

/-- **A level of a tree is not a cylinder** of the domain of a bubbling limit. -/
theorem componentEquiv_inr_notMem_range_cylinders (x : (i : Fin (L.k + 1)) × L.Z i)
    (a : L.ι x) : L.componentEquiv (.inr ⟨x, a⟩) ∉ range L.domain.cylinders :=
  TrajectoryDomain.chainAttachTreesEquiv_inr_notMem_range_cylinders L.Z L.tree x a

/-- The level `i` of the chain is the cylinder of index `i` of the domain. -/
@[simp]
theorem attachedIndex_componentEquiv_inl (i : Fin (L.k + 1)) :
    L.domain.attachedIndex (L.componentEquiv (.inl i)) = Fin.cast (by rw [length_domain]) i :=
  TrajectoryDomain.attachedIndex_chainAttachTreesEquiv_inl L.Z L.tree i

/-- **A level of the tree at `⟨i, p⟩` is attached to the cylinder of index `i`.** -/
@[simp]
theorem attachedIndex_componentEquiv_inr (x : (i : Fin (L.k + 1)) × L.Z i) (a : L.ι x) :
    L.domain.attachedIndex (L.componentEquiv (.inr ⟨x, a⟩)) =
      Fin.cast (by rw [length_domain]) x.1 :=
  TrajectoryDomain.attachedIndex_chainAttachTreesEquiv_inr L.Z L.tree x a

/-- The level `i` of the chain is its own cylinder in the domain. -/
@[simp]
theorem attachedCylinder_componentEquiv_inl (i : Fin (L.k + 1)) :
    L.domain.attachedCylinder (L.componentEquiv (.inl i)) = L.componentEquiv (.inl i) :=
  TrajectoryDomain.attachedCylinder_chainAttachTreesEquiv_inl L.Z L.tree i

/-- **A level of the tree at `⟨i, p⟩` is attached to the level `i` of the chain**, as a
component. -/
@[simp]
theorem attachedCylinder_componentEquiv_inr (x : (i : Fin (L.k + 1)) × L.Z i) (a : L.ι x) :
    L.domain.attachedCylinder (L.componentEquiv (.inr ⟨x, a⟩)) = L.componentEquiv (.inl x.1) :=
  TrajectoryDomain.attachedCylinder_chainAttachTreesEquiv_inr L.Z L.tree x a

/-- **A level of the tree at `⟨i, p⟩` is attached at the point `e^{2π(s + i t)}`** of the
cylinder `i`, for `p = (s, t)`. -/
@[simp]
theorem attachmentPoint_componentEquiv_inr (x : (i : Fin (L.k + 1)) × L.Z i) (a : L.ι x) :
    L.domain.attachmentPoint (L.componentEquiv (.inr ⟨x, a⟩)) =
      ((Complex.cylinderExp x.2.val : ℂ) : OnePoint ℂ) :=
  TrajectoryDomain.attachmentPoint_chainAttachTreesEquiv_inr L.Z L.tree x a

/-- **A level of the tree at `⟨i, p⟩` is attached at the point of coordinates `p`** of the
cylinder `i`: the cylindrical coordinates of its point of attachment are `p`. So the structure
`J_{ℓ i s}` of the field `isPseudoholomorphic_sphere`, with `s` the first coordinate of `p`, is
the one at which `Trajectory` asks the sphere of that component to be pseudoholomorphic. -/
theorem cylinderCoord_attachmentPoint_componentEquiv_inr (x : (i : Fin (L.k + 1)) × L.Z i)
    (a : L.ι x) :
    OnePoint.cylinderCoord (L.domain.attachmentPoint (L.componentEquiv (.inr ⟨x, a⟩))) =
      x.2.val := by
  rw [attachmentPoint_componentEquiv_inr, OnePoint.cylinderCoord_coe,
    Complex.cylinderCoord_cylinderExp]

/-! ### The map on the domain -/

/-- The spheres of the levels of the tree at `x` agree at the two points of every node: the
sphere of a child takes at `∞` the value of its parent's sphere at its bubbling point. -/
theorem sphere_fstPoint_eq_sphere_sndPoint (x : (i : Fin (L.k + 1)) × L.Z i)
    (f : (L.tree x).Flag) :
    L.sphere x (fstPoint (L.tree x).data f).1 (fstPoint (L.tree x).data f).2 =
      L.sphere x (sndPoint (L.tree x).data f).1 (sndPoint (L.tree x).data f).2 := by
  simp only [fstPoint_def, sndPoint_def, bubbleTreeData_fstPt, bubbleTreeData_snd,
    bubbleTreeData_sndPt]
  exact (L.sphere_infty_of_parent_eq_some x (bubbleTreeData_fst_eq_iff.1 rfl)).symm

/-- **The map of the tree of spheres at `x`** on its glued curve: the sphere `L.sphere x a` on
the component of the level `a`. It descends from the disjoint union of the spheres through
`TauCeti.NodalGluing.GluedCurve.lift`, since the spheres agree at the two points of every node
(`sphere_fstPoint_eq_sphere_sndPoint`). -/
def treeMap (x : (i : Fin (L.k + 1)) × L.Z i) : GluedCurve (L.tree x).data → M :=
  GluedCurve.lift _ (fun y ↦ L.sphere x y.1 y.2) (L.sphere_fstPoint_eq_sphere_sndPoint x)

/-- **The map of a tree of spheres reads as the sphere of each level.** -/
@[simp]
theorem treeMap_mk (x : (i : Fin (L.k + 1)) × L.Z i) (a : L.ι x) (z : OnePoint ℂ) :
    L.treeMap x (Quotient.mk _ ⟨a, z⟩) = L.sphere x a z :=
  GluedCurve.lift_mk _ _ _ _

/-- **The map of a tree of spheres is continuous.** -/
theorem continuous_treeMap (x : (i : Fin (L.k + 1)) × L.Z i) : Continuous (L.treeMap x) :=
  GluedCurve.continuous_lift _ _ _
    (continuous_sigma fun a ↦ (L.contMDiff_sphere x a).continuous)

/-- The map of the tree at `x = ⟨i, (s, t)⟩` takes at its mark, the point `∞` of the root's
sphere, the value of the map of the level `i` at `(s, t)`. -/
theorem treeMap_mk_marking_point_none (x : (i : Fin (L.k + 1)) × L.Z i) {s t : ℝ}
    (hst : ((s, t) : ℝ × AddCircle (1 : ℝ)) = x.2.val) :
    L.treeMap x (Quotient.mk _ ((L.tree x).marking.point none)) = L.cylinderMap x.1 (s, t) := by
  rw [marking_point_bubbleTreeCurve, treeMap_mk, show s = x.2.val.1 from congrArg Prod.fst hst]
  exact L.sphere_root_infty x t (congrArg Prod.snd hst)

/-- The maps of the trees agree at their marks with the map of the levels on the chain, as
`TrajectoryDomain.chainAttachTreesLift` asks. -/
theorem treeMap_mk_marking_point_none_eq_chainLift (x : (i : Fin (L.k + 1)) × L.Z i)
    {s t : ℝ} (hst : ((s, t) : ℝ × AddCircle (1 : ℝ)) = x.2.val) :
    L.treeMap x (Quotient.mk _ ((L.tree x).marking.point none)) =
      TrajectoryDomain.chainLift L.cylinderMap L.cylinderMap_add_one
        ((TrajectoryDomain.chain L.k).cylinderPoint
          (Fin.cast (by rw [TrajectoryDomain.length_chain]) x.1) (s, t)) := by
  rw [L.treeMap_mk_marking_point_none x hst, TrajectoryDomain.chainLift_cylinderPoint,
    Fin.cast_cast, Fin.cast_eq_self]

/-- **The map of a bubbling limit** on the punctured domain of the limit: the map of the level `i`
on the cylinder `i` (`map_cylinderPoint`), and the sphere of the level `a` of the tree at `x` on
the component of that level (`map_spherePoint`). It is glued by
`TrajectoryDomain.chainAttachTreesLift` from the map `TrajectoryDomain.chainLift` of the maps of
the levels on the chain and the maps `treeMap x` of the trees, which agree at the marks of the
trees by the field `sphere_root_infty`. -/
def map : L.domain.punctured → M :=
  TrajectoryDomain.chainAttachTreesLift L.Z L.tree
    (TrajectoryDomain.chainLift L.cylinderMap L.cylinderMap_add_one) L.treeMap
    fun x _ _ ↦ L.treeMap_mk_marking_point_none_eq_chainLift x

theorem map_def : L.map = TrajectoryDomain.chainAttachTreesLift L.Z L.tree
    (TrajectoryDomain.chainLift L.cylinderMap L.cylinderMap_add_one) L.treeMap
    fun x _ _ ↦ L.treeMap_mk_marking_point_none_eq_chainLift x :=
  (rfl)

/-- **The map of a bubbling limit is continuous.** -/
theorem continuous_map : Continuous L.map := by
  rw [map_def]
  exact TrajectoryDomain.continuous_chainAttachTreesLift _ _ _ _ _
    (TrajectoryDomain.continuous_chainLift _ _ fun i ↦ (L.contMDiff_cylinderMap i).continuous)
    L.continuous_treeMap

/-- The map of a bubbling limit reads as `treeMap x` on the glued curve of the tree at `x`. -/
@[simp]
theorem map_chainAttachTreesInrPunctured (x : (i : Fin (L.k + 1)) × L.Z i)
    (b : GluedCurve (L.tree x).data) :
    L.map (TrajectoryDomain.chainAttachTreesInrPunctured L.Z L.tree x b) = L.treeMap x b := by
  rw [map_def, TrajectoryDomain.chainAttachTreesLift_chainAttachTreesInrPunctured]

/-- **The map of a bubbling limit reads as the map of the level `i` on the cylinder `i`**: at the
point of coordinates `(s, t)` of the cylinder `i`, it takes the value `L.cylinderMap i (s, t)`. -/
@[simp]
theorem map_cylinderPoint (i : Fin (L.k + 1)) (p : ℝ × ℝ) :
    L.map (L.domain.cylinderPoint (Fin.cast (by rw [length_domain]) i) p) =
      L.cylinderMap i p := by
  have h := (TrajectoryDomain.chain L.k).attachTreesInlPunctured_cylinderPoint
    (TrajectoryDomain.chainAttachPoints L.Z) (TrajectoryDomain.chainTrees L.Z L.tree)
    (Fin.cast (by rw [TrajectoryDomain.length_chain]) i) p
  rw [Fin.cast_cast] at h
  rw [← h, map_def, TrajectoryDomain.chainAttachTreesLift_attachTreesInlPunctured,
    TrajectoryDomain.chainLift_cylinderPoint, Fin.cast_cast, Fin.cast_eq_self]

/-- **The map of a bubbling limit reads as the sphere of each level of the trees**: at the point
`z` of the component of the level `a` of the tree at `x`, it takes the value
`L.sphere x a z`. -/
@[simp]
theorem map_spherePoint (x : (i : Fin (L.k + 1)) × L.Z i) (a : L.ι x) (z : OnePoint ℂ) :
    L.map (L.domain.spherePoint (L.componentEquiv_inr_notMem_range_cylinders x a) z) =
      L.sphere x a z := by
  rw [← TrajectoryDomain.chainAttachTreesInrPunctured_mk, map_chainAttachTreesInrPunctured,
    treeMap_mk]

end BubblingLimit

end SymplecticGeometry.Floer

end
