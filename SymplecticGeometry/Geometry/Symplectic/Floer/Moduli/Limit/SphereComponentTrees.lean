/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingPointTree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Levels
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootComponentTrees
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Forest
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.ChildPlacement
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum
import SymplecticGeometry.Combinatorics.ParentForest
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentLimits
import TauCeti.Order.Filter.AtTopBot

/-!
# The trees of the sphere components of a sequence of trajectories, along one subsequence

Let `x ν` be stable Floer trajectories of bounded energy on a compact boundaryless manifold with
a closed `ω`, with a chain of levels `j : Fin N` between which no energy is lost: on the level `j`,
the cylinder `c ν j` of `x ν` with the shift `τ ν j`, under which the shifted cylinders converge
to a limit cylinder `v j` over a flow line `ℓ j`, off the translates of a finite set `Z j` of
bubbling points with positive masses `m j`. Let also `θ` be a positive function on the simplex,
and `θ' j` positive thresholds for the levels. This file gives, along one subsequence `ψ`, all of
the following at once, with a lower bound `δ > 0` for the masses of the component limits that
depends neither on the sequence nor on `θ` and `θ'`:

* a fixed combinatorial type of the sphere components of `x (ψ ν)`, a forest `Fin k` with parent
  map `p`, each component on a fixed level with converging attachment coordinates;
* for each component `a`, a limit `L a`
  (`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit`)
  with a gap `0 < η a < θ (L a).b₀`, that does not bubble at the node toward its parent, and a
  tree of spheres of that limit, with its trees at the bubbling points
  (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), in which the children of `a` have their places
  (`SphereBubbleTreeLimit.IsChildPlacement`, for the nodes of the children on `a`, read through
  the reparametrization of `a`, and the limits of the children at their nodes toward `a`);
* at every point `z` of every level `j`, the convergence of the energies of the root components
  that fall at `z`, with their descendants, to the sum of the total energies of their limits;
* at a bubbling point `z ∈ Z j`, a stable, attached tree `T` of spheres of the shifted cylinders
  at `z`, balanced for a gap of the level (`IsBalanced (η' j)`, with `0 < η' j < θ' j`), whose
  root sphere at `∞` is the limit of `v j` at `z`, and a `BubbleLevelTree 0` with
  attached, smooth, pseudoholomorphic spheres, stable at its constant levels, whose non-constant
  spheres are, one to one and with the same maps, those of that tree and of the trees of the
  components at `z` and of their descendants, with the energies adding up;
* at a point `z` that does not bubble, such a `BubbleLevelTree 0` holding the spheres of the trees
  of the components at `z`, with root sphere taking the value `v j z` at `∞`, or else the
  limit energy of every component at `z` and of its descendants is `0`, and their trees have only
  constant spheres;
* in both cases, lifts `y a` to the plane of the attachment points of the root components `a`
  at `z`, and an account of every level `X` of the `BubbleLevelTree 0`: it is the image of a
  level of `T` with the same sphere (at a bubbling point only), or it is the image, with the
  sphere `u d c`, of a level `c` of the tree `S d` of a root component at `z` or of a
  descendant `d` of one, under an embedding that keeps the spheres of `S d`, or
  it is a constant level of a tree of rescaled differences
  (`SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevel`), read in the indexing of
  `x ∘ ψ`, whose points are readings of the `y a` at a level, or in a neck, of `T`
  (`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckPoint`), or the `y a` themselves at a
  point that does not bubble, or points of the merged tree of a root component at `z`
  (`Trajectory.IsMergedTreePoint`). From readings at a level `c`, or in the neck above a level
  `n`, of `T`, its constant sphere takes the value of `T.sphere c` at the base point of the tree
  of rescaled differences, or of `T.sphere n` at `∞`; when its points are the `y a` themselves,
  it takes the value of `v j` at that base point, and its tree of rescaled differences has the
  lift `y a` of every root component `a` at `z` with a sphere below it that is not constant
  among its points. Such a level stays one along every further
  subsequence (`BubbleLevelTree.IsConstRescaledLevel.comp_strictMono`).

The bounds by `θ` and `θ'` let the class results be applied to these limits. With the threshold
of `Trajectory.exists_pos_forall_eventually_sphericalClass_sphereMap_eq_sum`
(`Limit/SphereBubbleTree/Class.lean`) as `θ`, that theorem applies to each `L a` and its tree;
with the threshold of
`Trajectory.exists_pos_forall_eventually_coe_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass`
(`Limit/ChainClass.lean`) as every `θ' j`, the trees `T` are balanced as that theorem asks.

The trees are pinned at `0` (`SymplecticGeometry.Floer.BubbleLevelTree.recenter`), the form in
which a `SymplecticGeometry.Floer.BubblingLimit` holds them at its points of attachment.

## How the limit holds the components

Where several components or bubbles meet, their trees are merged, as in the proof of Theorem
5.3.1 of McDuff and Salamon: on the levels and in the necks of the tree of a bubbling point, or
under a tree of constant levels, the tree of rescaled differences of their attachment points
(`Limit/RootTreeJoin.lean`). A component whose limit energy, with that of its descendants, is `0`
leaves no tree. This is done in `Limit/RootComponentTrees.lean`
(`Trajectory.exists_pos_forall_tendsto_sum_isAncestor_and_exists_bubbleLevelTree_or_eq_zero`);
see its module docstring.

## Proof

The subsequences are taken in this order.

1. `Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit` gives
   a subsequence `φ` along which the sphere components have a fixed type and limits `L a`, with
   gaps below half the threshold `δ₀` of `RootComponentTrees.lean` and half the threshold `δ₁` of
   `Trajectory.exists_pos_forall_exists_strictMono_isChildPlacement`
   (`SphereBubbleTree/ChildPlacement.lean`). (The gaps are also taken below half of `θ`.)
2. `RootComponentTrees.lean`, applied to `x ∘ φ`, gives a threshold `η₁ j` for the gaps of the
   trees at the bubbling points, which holds along every further subsequence.
3. `Trajectory.exists_strictMono_forall_exists_bubbleTreeSpheres_cylinderMap`
   (`CylinderBubbleTree/Levels.lean`), applied to `x ∘ φ` with the bound `min (η₁ j) (θ' j) / 2`,
   gives a further subsequence `χ` and the trees of the limit cylinders at their bubbling points,
   balanced for a gap `η' j` below that bound.
4. `RootComponentTrees.lean` along `χ`, with the limits `L a` carried to `χ`
   (`SphereBubbleTreeLimit.compStrictMono`), gives the tree `S a` of each `L a` alone, with its
   trees at the bubbling points, and the trees at the points of the levels, into which the trees
   of the sphere components and their descendants are merged; these last are pinned at `0`.
   It also gives a further subsequence `φR` along which every level of these last trees has
   one of the sources above, in the indexing of `x ∘ φ ∘ χ`.
5. With the trees `S a` known, `exists_pos_forall_exists_strictMono_isChildPlacement` gives, for
   each component, a further subsequence along which its children have their places in `S a`;
   these places persist along further subsequences (`SphereBubbleTreeLimit.IsChildPlacement.comp`),
   so that one subsequence `χ₂` serves all the components (`TauCeti.extraction_forall_of_finite`).
   It is taken as a refinement `φR ∘ χ₂'` of `φR`, by applying that lemma to the places read
   along `φR ∘ ·`, so that `ψ = φ ∘ χ ∘ φR ∘ χ₂'`. The rest of the data is read along `χ₂`: the
   limits by `SphereBubbleTreeLimit.compStrictMono`, their trees by
   `SphereBubbleTreeLimit.IsBubbleLevelTreeOf.compStrictMono`, the places of the children by
   `SphereBubbleTreeLimit.IsChildPlacement.compStrictMono`, and the trees of the levels
   by `TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`, whose spheres do not change.
   The accounts of the levels hold along `χ₂` as they hold along `φR`; they are read in the
   indexing of `x ∘ ψ`, with their sources read along `χ₂`
   (`Trajectory.isConstRescaledLevelWithPoints_reindex_sumElim_isMergedTreePoint`, with
   `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckPoint.compStrictMono` for the readings
   in `T` and `TauCeti.SmoothTwoForm.BubbleTreeLevels.HasPlacedLifts.compStrictMono` for the
   lifts placed at its sources). At every point, the lift of a root with a sphere below it that
   is not constant is among the points of a ghost level from the lifts or from a source of `T`
   where it is placed, since the roots for which the construction does not record this have
   only constant spheres below them.

## Main definitions

* `Trajectory.SphereComponentLimits`: the forest of the sphere components of a sequence of
  trajectories, their levels, attachment limits, limits and trees of spheres with the places of
  the children in them, and the gaps of the levels, with the convergence of the energies at each
  point of a level; the part of the data above that does not involve the subsequence, the limits
  of the levels or the bounds.
* `Trajectory.SphereComponentLimits.IsLevelSourceOfMem`,
  `Trajectory.SphereComponentLimits.IsLevelSourceOfNotMem`: where each level of a tree at a
  bubbling point, or at a point that does not bubble, comes from; they are carried along
  surjective full subtree embeddings (`map_isFullSubtreeEmbedding`) and along subsequences
  (`compStrictMono`).
* `Trajectory.SphereComponentLimits.ghostLevelPoint`: the point of a component named by a point of
  the plane of a ghost level read from a source of the points of a merged tree, with its unfolding
  lemmas and its reading along a subsequence (`ghostLevelPoint_compStrictMono`); the other
  results on it are in `SphereComponentGhostPoints.lean`.
* `Trajectory.SphereComponentLimits.GhostLevelPointsEventuallyNe`: the relation between the
  levels of trees from distinct sources on one component that their points on it are eventually
  distinct.
* `Trajectory.SphereComponentLimits.IsLevelSourcesOfMem`,
  `Trajectory.SphereComponentLimits.IsLevelSourcesOfNotMem`: the same, with the constant levels of
  trees of rescaled differences given through one choice of witnesses for all of them that relates
  trees from distinct sources on one component by `GhostLevelPointsEventuallyNe` and records the
  set of points of each tree (`BubbleLevelTree.IsConstRescaledLevelsAcrossWithPoints`): of a tree
  from a source `⟨a, s⟩` of points of a merged tree, it asks that the nodes of the children of the
  component read at the children of the level of `s` tend to infinity
  (`Trajectory.IsOutsideChildBubbles`); they are carried along the same maps.
  `IsLevelSourcesOfMem` also records the placed lifts among the points of the trees from a
  level or a neck, and `IsLevelSourcesOfNotMem` the lifts among the points of the trees from the
  lifts; both imply their one-witness forms (`IsLevelSourcesOfMem.isLevelSourceOfMem`,
  `IsLevelSourcesOfNotMem.isLevelSourceOfNotMem`).
* `Trajectory.SphereComponentTrees`: the data above along one subsequence, with its properties as
  named fields; its field `toLimits` is a `Trajectory.SphereComponentLimits`.

## Main results

* `Trajectory.SphereComponentLimits.le_sum_isAncestor_totalEnergy`: on stable trajectories, the
  total energies of the limits of a component and of its descendants add up to at least the
  energy quantum of spheres.
* `Trajectory.SphereComponentLimits.exists_isAncestor_ne_const`: on stable trajectories, the
  trees of a component and of its descendants have a sphere that is not constant.
* `Trajectory.SphereComponentLimits.IsLevelSourceOfNotMem.exists_forall_mem_of_isStable`: on
  stable trajectories, the tree of rescaled differences behind a constant level from the lifts at
  a point that does not bubble has every lift among its points, and at a bubbling point every
  lift placed at its source (`IsLevelSourceOfMem.exists_forall_mem_of_isStable`).
* `Trajectory.exists_pos_forall_nonempty_sphereComponentTrees`: a `Trajectory.SphereComponentTrees`
  exists.
* `Trajectory.SphereComponentTrees.exists_tendsto_nhdsNE`: the limit cylinders have limits at
  their bubbling points.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree), where subsequences are taken one after another.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function OnePoint Set Topology
open SymplecticGeometry (complexCurveOrientation IsConvergentRoot)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure IsAncestor)

namespace SymplecticGeometry.Floer.Trajectory

open MeasureTheory Metric TauCeti NodalGluing
open SmoothTwoForm.BubbleTreeSpheres (isLevelOrNeckValue_compStrictMono_iff)
open scoped Manifold TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
/-- **The limits of the sphere components of a sequence of trajectories.** Given trajectories
`y ν` with levels `j : Fin N`, the level `j` on the cylinder `c ν j` with the shift `τ ν j`, and a
lower bound `δ` for the masses of the limits of the components, this structure holds a forest
`Fin k` with parent map `p`, equivalences `f ν` between `Fin k` and the sphere components of
`y ν` carrying `p` to their parent map, levels `i a` and attachment limits `(s₀ a, t₀ a)` of the
components, pseudoholomorphic Möbius maps `g ν a` sending `∞` to the node of `f ν a` toward its
parent, gaps `0 < η a`, limits `L a` of the components `f ν a` read through `g ν a`, with masses
at least `δ`, that do not bubble at `∞` and whose values there are the limits of those of the
components, trees `S a` of the `L a` with spheres `u a`, in which the children of each `a` have
their places (`isChildPlacement`), and positive gaps `η' j` of the levels,
such that, for every level `j` and every `z`, the sum over the root components `a` with `i a = j`,
`s₀ a = z.1` and `t₀ a = z.2` (`rootComponentsAt p i s₀ t₀ j z`) of the energies of `f ν a` and
its descendants tends to the sum of the total energies of the limits of the same components
(`tendsto_sum`).

It is the part of `SphereComponentTrees` that does not involve the subsequence, the limits of the
levels or the bounds `θ`, `θ'`; `SymplecticGeometry.Floer.BubblingLimit.ChainLimit` holds one
too. -/
structure SphereComponentLimits {σ : JHSimplex ω n}
    {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
    {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
    (e : M → F) (δ : ℝ) (y : ℕ → Trajectory σ γx γy β) {N : ℕ}
    (c : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)) (τ : ℕ → Fin N → ℝ) where
  /-- The number of sphere components. -/
  k : ℕ
  /-- The parent map of the forest of the sphere components. -/
  p : Fin k → Option (Fin k)
  /-- The numbering of the sphere components of `y ν` by `Fin k`. -/
  f : ∀ ν, Fin k ≃ {v // v ∉ range (y ν).domain.cylinders}
  /-- The level of each component. -/
  i : Fin k → Fin N
  /-- The limit of the `s`-coordinate of the attachment point of each component, relative to the
  shift of its level. -/
  s₀ : Fin k → ℝ
  /-- The limit of the `t`-coordinate of the attachment point of each component. -/
  t₀ : Fin k → AddCircle (1 : ℝ)
  /-- The reparametrizations of the components. -/
  g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ
  /-- The gaps of the limits of the components. -/
  η : Fin k → ℝ
  /-- The limits of the components. -/
  L : ∀ a, SphereBubbleTreeLimit e δ (η a) y (fun ν ↦ f ν a) (fun ν ↦ g ν a)
  /-- The trees of spheres of the limits of the components. -/
  S : Fin k → BubbleLevelTree 0
  /-- The spheres of the trees `S`. -/
  u : ∀ d, (S d).ι → OnePoint ℂ → M
  /-- The gaps of the levels. -/
  η' : Fin N → ℝ
  /-- `f ν` carries `p` to the parent map of the components of `y ν`. -/
  parent_eq (ν : ℕ) (a : Fin k) : (y ν).domain.parent (f ν a) = (p a).map (f ν)
  /-- Each component is attached to the cylinder of its level. -/
  attachedIndex_eq (ν : ℕ) (a : Fin k) : (y ν).domain.attachedIndex (f ν a) = c ν (i a)
  /-- The shifted `s`-coordinates of the attachment points tend to `s₀`. -/
  tendsto_attachmentPoint_fst (a : Fin k) :
    Tendsto (fun ν ↦ (OnePoint.cylinderCoord
      ((y ν).domain.attachmentPoint (f ν a))).1 - τ ν (i a)) atTop (𝓝 (s₀ a))
  /-- The `t`-coordinates of the attachment points tend to `t₀`. -/
  tendsto_attachmentPoint_snd (a : Fin k) :
    Tendsto (fun ν ↦ (OnePoint.cylinderCoord
      ((y ν).domain.attachmentPoint (f ν a))).2) atTop (𝓝 (t₀ a))
  /-- `g ν a` sends `∞` to the node of `f ν a` toward its parent. -/
  g_apply_infty (ν : ℕ) (a : Fin k) :
    g ν a ∞ = (flagPoint (y ν).domain.data ((y ν).domain.parentDart (f ν a))).2
  /-- The reparametrizations are pseudoholomorphic. -/
  isPseudoholomorphic_g (ν : ℕ) (a : Fin k) :
    IsPseudoholomorphic OnePoint.almostComplexStructure OnePoint.almostComplexStructure (g ν a)
  /-- The gaps of the limits of the components are positive. -/
  η_pos (a : Fin k) : 0 < η a
  /-- The limits of the components do not bubble at `∞`. -/
  zero_notMem_atInfty_Z (a : Fin k) : (0 : ℝ × ℝ) ∉ (L a).atInfty.Z
  /-- The values of the components at `∞` tend to those of their limits. -/
  tendsto_sphereMap (a : Fin k) :
    Tendsto (fun ν ↦ (y ν).sphereMap (f ν a).property (g ν a ∞)) atTop (𝓝 ((L a).w₀ ∞))
  /-- `S d`, with the spheres `u d`, is a tree of spheres of `L d`. -/
  isBubbleLevelTreeOf (d : Fin k) : (L d).IsBubbleLevelTreeOf (S d) (u d)
  /-- The children of each component have their places in its tree `S a`
  (`SphereBubbleTreeLimit.IsChildPlacement`, along the whole sequence): a child `b`, with
  `p b = some a`, is given by its node on `f ν a`, read through `g ν a`, and by the value at `∞`
  of its own limit, the limit of its values at its node toward `a`. -/
  isChildPlacement (a : Fin k) : (L a).IsChildPlacement (S a) (u a)
    (fun (b : {b // p b = Option.some a}) ν ↦
      (g ν a).symm ((y ν).domain.flagPointToward (f ν a) (f ν b.val)))
    (fun b ↦ (L b.val).w₀ ∞) id
  /-- The gaps of the levels are positive. -/
  η'_pos (j : Fin N) : 0 < η' j
  /-- The energies of the root components at a point of a level, with their descendants,
  tend to the total energies of their limits. -/
  tendsto_sum (j : Fin N) (z : ℝ × ℝ) :
    Tendsto (fun ν ↦ ∑ a ∈ rootComponentsAt p i s₀ t₀ j z,
        ∑ d with IsAncestor p a d, (y ν).sphereEnergy (f ν d).property) atTop
      (𝓝 (∑ a ∈ rootComponentsAt p i s₀ t₀ j z, ∑ d with IsAncestor p a d, (L d).totalEnergy))

namespace SphereComponentLimits

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {e : M → F} {δ : ℝ}
  {y : ℕ → Trajectory σ γx γy β} {N : ℕ} {c : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)}
  {τ : ℕ → Fin N → ℝ}

/-- The forest of the limits of the sphere components has no cycles: the numbering `f 0` carries
it to the parent map of the sphere components of `y 0`, which has none. -/
theorem wellFounded_p (h : SphereComponentLimits e δ y c τ) :
    WellFounded fun a b ↦ h.p a = Option.some b :=
  wellFounded_parent_of_parent_eq_map (h.f 0) (h.parent_eq 0) (y 0).domain.wellFounded_parent

/-- A component that is no component's parent in the forest `p` numbers, in each `y ν`, a sphere
component that is no sphere component's parent. -/
theorem parent_ne_of_forall_p_ne (h : SphereComponentLimits e δ y c τ) {w : Fin h.k}
    (hw : ∀ b, h.p b ≠ Option.some w) (ν : ℕ) (u : {v // v ∉ range (y ν).domain.cylinders}) :
    (y ν).domain.parent u ≠ Option.some (h.f ν w) :=
  parent_ne_of_parent_eq_map_of_forall_parent_ne (h.f ν).bijective (h.parent_eq ν) hw u

/-- **The attachment points of a component, lifted to the plane.** For a component `a` whose
attachment limits `(s₀ a, t₀ a)` are the point `z` of the plane, read on the cylinder, there are
points `Y ν` of the plane that tend to `z` and give the attachment point of `f ν a` in cylinder
coordinates, shifted by `τ ν (i a)` (`TrajectoryDomain.IsAttachmentLift`). -/
theorem exists_lift_attachmentPoint (h : SphereComponentLimits e δ y c τ) (a : Fin h.k)
    {z : ℝ × ℝ} (hs : h.s₀ a = z.1) (ht : h.t₀ a = z.2) :
    ∃ Y : ℕ → ℝ × ℝ, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain)
      (fun ν ↦ h.f ν a) (fun ν ↦ τ ν (h.i a)) z Y :=
  TrajectoryDomain.exists_isAttachmentLift_of_tendsto
    (hs ▸ h.tendsto_attachmentPoint_fst a) (ht ▸ h.tendsto_attachmentPoint_snd a)

open Classical in
/-- **The limit energy below a component is at least the quantum.** Let every `y ν` be stable,
and let every nonconstant pseudoholomorphic sphere for the almost complex structures of `σ` have
energy at least `ħ`. For every component `a` of the forest `p`, the total energies of the limits
of `a` and of its descendants add up to at least `ħ`. The argument is that of
`Trajectory.IsStable.le_energyOn`, carried to the limit: a leaf below `a` numbers a leaf of each
`y ν`, which carries the quantum. -/
theorem le_sum_isAncestor_totalEnergy (h : SphereComponentLimits e δ y c τ)
    (hy : ∀ ν, (y ν).IsStable) {ħ : ℝ} (hħ : σ.IsSphereEnergyQuantum ħ) (a : Fin h.k) :
    ħ ≤ ∑ d with IsAncestor h.p a d, (h.L d).totalEnergy := by
  obtain ⟨w, haw, hw⟩ := exists_isAncestor_forall_parent_ne h.wellFounded_p a
  refine ge_of_tendsto' (tendsto_finsetSum _ fun d _ ↦ (h.L d).tendsto_sphereEnergy_totalEnergy)
    fun ν ↦ ?_
  calc ħ ≤ (y ν).sphereEnergy (h.f ν w).property :=
        (hy ν).le_sphereEnergy_of_forall_parent_ne hħ (h.parent_ne_of_forall_p_ne hw ν)
    _ ≤ _ :=
        Finset.single_le_sum (f := fun d ↦ (y ν).sphereEnergy (h.f ν d).property)
          (fun d _ ↦ (y ν).sphereEnergy_nonneg _)
          (by simpa using haw)

open Classical in
/-- **Below every component some limit sphere is not constant.** Let `ω` be closed, `M` be
compact and Hausdorff, and every `y ν` be stable. For every component `a` of the forest `p`,
some sphere `h.u d c` of the tree of `a` or of one of its descendants `d` is not constant: the
energies of the spheres of these trees add up to the total energies of the limits
(`sum_isAncestor_sum_energy_eq_sum_totalEnergy`), hence to at least a positive energy quantum
(`le_sum_isAncestor_totalEnergy`, `JHSimplex.exists_pos_isSphereEnergyQuantum`), while a
constant sphere has energy `0`. -/
theorem exists_isAncestor_ne_const [I.Boundaryless] [CompactSpace M] [T2Space M]
    (h : SphereComponentLimits e δ y c τ) (hω : ω.IsClosed) (hy : ∀ ν, (y ν).IsStable)
    (a : Fin h.k) : ∃ d, IsAncestor h.p a d ∧ ∃ c, ∀ m, h.u d c ≠ fun _ ↦ m := by
  obtain ⟨ħ, hħ0, hħ⟩ := σ.exists_pos_isSphereEnergyQuantum hω
  by_contra! hc
  have hle := h.le_sum_isAncestor_totalEnergy hy hħ a
  rw [← sum_isAncestor_sum_energy_eq_sum_totalEnergy σ h.parent_eq h.L h.isBubbleLevelTreeOf a,
    Finset.sum_eq_zero fun d hd ↦ Finset.sum_eq_zero fun c _ ↦ ?_] at hle
  · exact hle.not_gt hħ0
  obtain ⟨m, hm⟩ := hc d (Finset.mem_filter.1 hd).2 c
  rw [hm, SmoothTwoForm.energy_const]

/-- **The limits of the sphere components along a subsequence.** The same forest, levels,
attachment limits, gaps and trees of spheres, with the numberings `f`, the reparametrizations `g`
and the limits `L` read along a strictly monotone `χ` (`SphereBubbleTreeLimit.compStrictMono`). -/
@[expose] noncomputable def compStrictMono (h : SphereComponentLimits e δ y c τ) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) :
    SphereComponentLimits e δ (fun ν ↦ y (χ ν)) (fun ν ↦ c (χ ν)) (fun ν ↦ τ (χ ν)) where
  k := h.k
  p := h.p
  f ν := h.f (χ ν)
  i := h.i
  s₀ := h.s₀
  t₀ := h.t₀
  g ν := h.g (χ ν)
  η := h.η
  L a := (h.L a).compStrictMono hχ
  S := h.S
  u := h.u
  η' := h.η'
  parent_eq ν := h.parent_eq (χ ν)
  attachedIndex_eq ν := h.attachedIndex_eq (χ ν)
  tendsto_attachmentPoint_fst a := (h.tendsto_attachmentPoint_fst a).comp hχ.tendsto_atTop
  tendsto_attachmentPoint_snd a := (h.tendsto_attachmentPoint_snd a).comp hχ.tendsto_atTop
  g_apply_infty ν := h.g_apply_infty (χ ν)
  isPseudoholomorphic_g ν := h.isPseudoholomorphic_g (χ ν)
  η_pos := h.η_pos
  zero_notMem_atInfty_Z a := by simpa using h.zero_notMem_atInfty_Z a
  tendsto_sphereMap a := by
    rw [SphereBubbleTreeLimit.compStrictMono_w₀]
    exact (h.tendsto_sphereMap a).comp hχ.tendsto_atTop
  isBubbleLevelTreeOf d := (h.isBubbleLevelTreeOf d).compStrictMono hχ
  isChildPlacement a := by
    simpa only [SphereBubbleTreeLimit.compStrictMono_w₀] using
      ((h.isChildPlacement a).comp hχ.tendsto_atTop).compStrictMono hχ
  η'_pos := h.η'_pos
  tendsto_sum j z := by
    simpa only [SphereBubbleTreeLimit.compStrictMono_totalEnergy, Function.comp_def] using
      (h.tendsto_sum j z).comp hχ.tendsto_atTop

variable (h : SphereComponentLimits e δ y c τ) {χ : ℕ → ℕ} (hχ : StrictMono χ)

@[simp]
theorem compStrictMono_p : (h.compStrictMono hχ).p = h.p :=
  rfl

@[simp]
theorem compStrictMono_f : (h.compStrictMono hχ).f = fun ν ↦ h.f (χ ν) :=
  rfl

@[simp]
theorem compStrictMono_i : (h.compStrictMono hχ).i = h.i :=
  rfl

@[simp]
theorem compStrictMono_s₀ : (h.compStrictMono hχ).s₀ = h.s₀ :=
  rfl

@[simp]
theorem compStrictMono_t₀ : (h.compStrictMono hχ).t₀ = h.t₀ :=
  rfl

@[simp]
theorem compStrictMono_g : (h.compStrictMono hχ).g = fun ν ↦ h.g (χ ν) :=
  rfl

@[simp]
theorem compStrictMono_η : (h.compStrictMono hχ).η = h.η :=
  rfl

@[simp]
theorem compStrictMono_L (a : Fin (h.compStrictMono hχ).k) :
    (h.compStrictMono hχ).L a = (h.L a).compStrictMono hχ :=
  rfl

@[simp]
theorem compStrictMono_S : (h.compStrictMono hχ).S = h.S :=
  rfl

@[simp]
theorem compStrictMono_u : (h.compStrictMono hχ).u = h.u :=
  rfl

@[simp]
theorem compStrictMono_η' : (h.compStrictMono hχ).η' = h.η' :=
  rfl

/-! ### The points of the ghost levels -/

/-- **The point of a ghost level.** For a source `⟨d, s⟩` of the points of the merged trees of
the trees `h.S`, centres `c ν` and scales `ε ν` of a level, and a point `w` of the plane, the point
of the component `h.f ν d` at step `ν` named by the rescaled point `c ν + ε ν • w`: through
`h.g ν d`, the point of the Riemann sphere that the rescaled point is in the chart at `∞` if
`s = none`, and, if `s = some (c₀, Rd, q)`, a point of `ℂ` whose reading `Rd c₀ ν` is the
rescaled point when there is one, chosen by `Function.invFunOn` on the points of `ℂ`.

The choice for `s = some (c₀, Rd, q)` never takes `∞` when a point of `ℂ` has the same reading.
So for the readings of a `BubbleLevelTree.ReadingsAndCentres` at an image `fB z i` of a level of a
tree at a bubbling point of the chart at `∞`, where the reading sends `↑0` and `∞` to the same
point, at a step at which the rescaling at `i` of the rescaled point is `0` the point is `↑0`, not
the node `∞` (`ghostLevelPoint_some_fB`). -/
noncomputable def ghostLevelPoint (s : MergedTreeSource h.S) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ)
    (w : ℝ × ℝ) (ν : ℕ) : OnePoint ℂ :=
  h.g ν s.1 (s.2.elim (invChart.symm (Complex.equivRealProdCLM.symm (c ν + ε ν • w))) fun r ↦
    Function.invFunOn (r.2.1 r.1 ν) (Set.range ((↑) : ℂ → OnePoint ℂ)) (c ν + ε ν • w))

theorem ghostLevelPoint_def (s : MergedTreeSource h.S) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ)
    (w : ℝ × ℝ) (ν : ℕ) :
    h.ghostLevelPoint s c ε w ν =
      h.g ν s.1 (s.2.elim (invChart.symm (Complex.equivRealProdCLM.symm (c ν + ε ν • w))) fun r ↦
        Function.invFunOn (r.2.1 r.1 ν) (Set.range ((↑) : ℂ → OnePoint ℂ)) (c ν + ε ν • w)) :=
  (rfl)

/-- For the source `⟨d, none⟩`, the point of a ghost level is the rescaled point `c ν + ε ν • w`,
read in the chart at `∞` and carried to `h.f ν d` by `h.g ν d`. -/
@[simp]
theorem ghostLevelPoint_none (d : Fin h.k) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ) (ν : ℕ) :
    h.ghostLevelPoint ⟨d, none⟩ c ε w ν =
      h.g ν d (invChart.symm (Complex.equivRealProdCLM.symm (c ν + ε ν • w))) :=
  (rfl)

/-- For the source `⟨d, some (c₀, Rd, q)⟩`, the point of a ghost level is `h.g ν d` of the point
that `Function.invFunOn` picks on the points of `ℂ` for the reading `Rd c₀ ν` at the rescaled
point `c ν + ε ν • w`. -/
@[simp]
theorem ghostLevelPoint_some (d : Fin h.k) (c₀ : (h.S d).ι)
    (Rd : (h.S d).ι → ℕ → OnePoint ℂ → ℝ × ℝ) (q : (h.S d).ι → ℕ → ℝ × ℝ) (c : ℕ → ℝ × ℝ)
    (ε : ℕ → ℝ) (w : ℝ × ℝ) (ν : ℕ) :
    h.ghostLevelPoint ⟨d, Option.some (c₀, Rd, q)⟩ c ε w ν =
      h.g ν d (Function.invFunOn (Rd c₀ ν) (Set.range ((↑) : ℂ → OnePoint ℂ)) (c ν + ε ν • w)) :=
  (rfl)

/-- **The point of a ghost level along a subsequence.** For the data read along `χ`, the point
of a ghost level from the source `s` read along `χ`, with centres and scales read along `χ`, is at
step `ν` the point of the ghost level of the data from `s` at step `χ ν`. -/
theorem ghostLevelPoint_compStrictMono (s : MergedTreeSource h.S) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ)
    (w : ℝ × ℝ) (ν : ℕ) :
    (h.compStrictMono hχ).ghostLevelPoint (s.comp χ) (c ∘ χ) (ε ∘ χ) w ν =
      h.ghostLevelPoint s c ε w (χ ν) := by
  -- `erw`: `s.comp χ` is taken as a source of `(h.compStrictMono hχ).S`, which is `h.S` only
  -- after unfolding `compStrictMono`.
  erw [ghostLevelPoint_def, ghostLevelPoint_def, MergedTreeSource.comp_def]
  obtain ⟨d, _ | _⟩ := s <;> rfl

/-! ### Where the levels of a tree at a point of a level come from -/

section LevelSource

variable {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {u : ℕ → ℝ × ℝ → M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ}
  {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ}

/-- **Where the levels of a tree at a bubbling point come from.** Let `T` be a tree of spheres of
the shifted cylinders of the level `j` at a bubbling point `z`, and `R` a tree with spheres `U`.
The predicate says that there are lifts `Y a` to the plane, tending to `z`, of the shifted points
of attachment of the root components `a` attached at `z` on the level `j` (`rootComponentsAt`,
`TrajectoryDomain.IsAttachmentLift`); an embedding `ιT` of the levels of `T` into those of `R`
that keeps the spheres; and embeddings `ιE a d` of sets of levels of the trees `S d` into those of
`R` that keep the spheres `u d` for `d` a descendant of `a`; such that every level of `R` is a
level `ιT c`, a level `ιE a d c` with `d` a descendant of `a`, or a constant level of a tree of
rescaled differences along the whole sequence, with the set of its points recorded
(`BubbleLevelTree.IsConstRescaledLevelWithPoints`), whose points all come from one source: the
readings of the `Y a` at a level or in a neck of `T`
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckPoint`, whose readings of a `Y a` in the neck
above a level `n` tend to infinity in norm at `n`), or the points of the merged tree
of one of the `a` (`Trajectory.IsMergedTreePoint`), all read through one pair of readings and
centres when the source carries a level of a tree `S d` (`Trajectory.MergedTreeSource`). For the
readings at a level `c` of `T`, the constant sphere takes the value
`T.sphere c (equivRealProdCLM.symm wQ)` at the base point `wQ` of the tree of rescaled
differences, and `wQ` is not a bubbling point of `c` (`wQ ∉ T.Z c`); for the readings in the
neck above a level `n`, the value `T.sphere n ∞`, the base point being `T.w n`
(`TauCeti.SmoothTwoForm.BubbleTreeSpheres.IsLevelOrNeckValue`). The tree of rescaled differences
has among its points the centre `T.s' n` of a neck and the lifts placed at the source
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.HasPlacedLifts`) of the roots `a` below which some
sphere `h.u d c` is not constant; nothing is recorded of the set of points for the other
sources. On stable trajectories every root has such a sphere
(`IsLevelSourceOfMem.exists_forall_mem_of_isStable`).

The field `Trajectory.SphereComponentTrees.exists_of_mem` is stated with this predicate. -/
def IsLevelSourceOfMem (j : Fin N) (z : ℝ × ℝ)
    (T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (R : BubbleLevelTree 0)
    (U : R.ι → OnePoint ℂ → M) : Prop :=
  ∃ Y : rootComponentsAt h.p h.i h.s₀ h.t₀ j z → ℕ → ℝ × ℝ,
      (∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain) (fun ν ↦ h.f ν a.val)
        (fun ν ↦ τ ν j) z (Y a)) ∧
    ∃ ιT : T.ι ↪ R.ι, (∀ c, U (ιT c) = T.sphere c) ∧
    ∃ (E : rootComponentsAt h.p h.i h.s₀ h.t₀ j z →
        ∀ d, Set (h.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
      (∀ a d, IsAncestor h.p a.val d → ∀ c, U (ιE a d c) = h.u d c) ∧
    ∀ X, (∃ c, ιT c = X) ∨
      (∃ (a : rootComponentsAt h.p h.i h.s₀ h.t₀ j z) (d : Fin h.k),
        IsAncestor h.p a.val d ∧ ∃ c, ιE a d c = X) ∨
      R.IsConstRescaledLevelWithPoints U id (Sum.elim (T.IsLevelOrNeckPoint Y id)
        fun s : Σ _ : rootComponentsAt h.p h.i h.s₀ h.t₀ j z, MergedTreeSource h.S ↦
          IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val s.2)
          (Sum.elim T.IsLevelOrNeckValue fun _ _ _ ↦ True)
          (Sum.elim (T.HasPlacedLifts Y (fun a ↦ ∃ d, IsAncestor h.p a.val d ∧
            ∃ c, ∀ m, h.u d c ≠ fun _ ↦ m) id) fun _ _ ↦ True) X

theorem isLevelSourceOfMem_def (j : Fin N) (z : ℝ × ℝ)
    (T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (R : BubbleLevelTree 0)
    (U : R.ι → OnePoint ℂ → M) :
    h.IsLevelSourceOfMem j z T R U ↔
    ∃ Y : rootComponentsAt h.p h.i h.s₀ h.t₀ j z → ℕ → ℝ × ℝ,
        (∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain) (fun ν ↦ h.f ν a.val)
          (fun ν ↦ τ ν j) z (Y a)) ∧
      ∃ ιT : T.ι ↪ R.ι, (∀ c, U (ιT c) = T.sphere c) ∧
      ∃ (E : rootComponentsAt h.p h.i h.s₀ h.t₀ j z →
          ∀ d, Set (h.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
        (∀ a d, IsAncestor h.p a.val d → ∀ c, U (ιE a d c) = h.u d c) ∧
      ∀ X, (∃ c, ιT c = X) ∨
        (∃ (a : rootComponentsAt h.p h.i h.s₀ h.t₀ j z) (d : Fin h.k),
          IsAncestor h.p a.val d ∧ ∃ c, ιE a d c = X) ∨
        R.IsConstRescaledLevelWithPoints U id (Sum.elim (T.IsLevelOrNeckPoint Y id)
          fun s : Σ _ : rootComponentsAt h.p h.i h.s₀ h.t₀ j z, MergedTreeSource h.S ↦
            IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val s.2)
            (Sum.elim T.IsLevelOrNeckValue fun _ _ _ ↦ True)
            (Sum.elim (T.HasPlacedLifts Y (fun a ↦ ∃ d, IsAncestor h.p a.val d ∧
              ∃ c, ∀ m, h.u d c ≠ fun _ ↦ m) id) fun _ _ ↦ True) X :=
  Iff.rfl

/-- **Where the levels of a tree at a point that does not bubble come from.** Let `R` be a tree
with spheres `U`, and `v` a map on the plane (the limit cylinder of the level). The predicate says
that there are lifts `Y a` to the plane, tending to `z`, of the shifted points of attachment of the
root components `a` attached at `z` on the level `j` (`rootComponentsAt`,
`TrajectoryDomain.IsAttachmentLift`), and embeddings `ιE a d` of sets of levels of the trees `S d`
into those of `R` that keep the spheres `u d` for `d` a descendant of `a`, such that every level of
`R` is a level `ιE a d c` with `d` a descendant of `a`, or a constant level of a tree of rescaled
differences along the whole sequence, with the set of its points recorded
(`BubbleLevelTree.IsConstRescaledLevelWithPoints`), whose points all come from one source: the
`Y a` themselves, or the points of the merged tree of one of the `a`
(`Trajectory.IsMergedTreePoint`), all read through one pair of readings and centres when the source
carries a level of a tree `S d` (`Trajectory.MergedTreeSource`). When the source is the `Y a`, the
constant sphere takes the value `v wQ` at the base point `wQ` of the tree of rescaled differences,
and that tree has among its points every `Y a` for which some sphere `h.u d c` of the tree of a
descendant `d` of `a` (or of `a` itself) is not constant; a root `a` below which every sphere is
constant need not have its lift among them. Nothing is recorded of the set of points for the
other sources. On stable trajectories every root has such a sphere
(`IsLevelSourceOfNotMem.exists_forall_mem_of_isStable`).

The field `Trajectory.SphereComponentTrees.of_notMem` is stated with this predicate. -/
def IsLevelSourceOfNotMem (j : Fin N) (z : ℝ × ℝ) (v : ℝ × ℝ → M) (R : BubbleLevelTree 0)
    (U : R.ι → OnePoint ℂ → M) : Prop :=
  ∃ Y : rootComponentsAt h.p h.i h.s₀ h.t₀ j z → ℕ → ℝ × ℝ,
      (∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain) (fun ν ↦ h.f ν a.val)
        (fun ν ↦ τ ν j) z (Y a)) ∧
    ∃ (E : rootComponentsAt h.p h.i h.s₀ h.t₀ j z →
        ∀ d, Set (h.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
      (∀ a d, IsAncestor h.p a.val d → ∀ c, U (ιE a d c) = h.u d c) ∧
    ∀ X, (∃ (a : rootComponentsAt h.p h.i h.s₀ h.t₀ j z) (d : Fin h.k),
        IsAncestor h.p a.val d ∧ ∃ c, ιE a d c = X) ∨
      R.IsConstRescaledLevelWithPoints U id (Sum.elim (fun (_ : Unit) w ↦ ∃ a, w = Y a)
        fun s : Σ _ : rootComponentsAt h.p h.i h.s₀ h.t₀ j z, MergedTreeSource h.S ↦
          IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val s.2)
          (Sum.elim (fun _ wQ m ↦ m = v wQ) fun _ _ _ ↦ True)
          (Sum.elim (fun (_ : Unit) W ↦ ∀ a, (∃ d, IsAncestor h.p a.val d ∧
            ∃ c, ∀ m, h.u d c ≠ fun _ ↦ m) → Y a ∈ W) fun _ _ ↦ True) X

theorem isLevelSourceOfNotMem_def (j : Fin N) (z : ℝ × ℝ) (v : ℝ × ℝ → M)
    (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M) :
    h.IsLevelSourceOfNotMem j z v R U ↔
    ∃ Y : rootComponentsAt h.p h.i h.s₀ h.t₀ j z → ℕ → ℝ × ℝ,
        (∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain) (fun ν ↦ h.f ν a.val)
          (fun ν ↦ τ ν j) z (Y a)) ∧
      ∃ (E : rootComponentsAt h.p h.i h.s₀ h.t₀ j z →
          ∀ d, Set (h.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
        (∀ a d, IsAncestor h.p a.val d → ∀ c, U (ιE a d c) = h.u d c) ∧
      ∀ X, (∃ (a : rootComponentsAt h.p h.i h.s₀ h.t₀ j z) (d : Fin h.k),
          IsAncestor h.p a.val d ∧ ∃ c, ιE a d c = X) ∨
        R.IsConstRescaledLevelWithPoints U id (Sum.elim (fun (_ : Unit) w ↦ ∃ a, w = Y a)
          fun s : Σ _ : rootComponentsAt h.p h.i h.s₀ h.t₀ j z, MergedTreeSource h.S ↦
            IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val s.2)
            (Sum.elim (fun _ wQ m ↦ m = v wQ) fun _ _ _ ↦ True)
            (Sum.elim (fun (_ : Unit) W ↦ ∀ a, (∃ d, IsAncestor h.p a.val d ∧
              ∃ c, ∀ m, h.u d c ≠ fun _ ↦ m) → Y a ∈ W) fun _ _ ↦ True) X :=
  Iff.rfl

variable {h} {j : Fin N} {z : ℝ × ℝ} {v : ℝ × ℝ → M}

/-- **Along a subsequence.** Where the levels of a tree at a bubbling point come from holds for
the data and the tree of the shifted cylinders read along a strictly increasing `χ`. -/
theorem IsLevelSourceOfMem.compStrictMono
    {T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m} {R : BubbleLevelTree 0}
    {U : R.ι → OnePoint ℂ → M} (hR : h.IsLevelSourceOfMem j z T R U)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w) :
    (h.compStrictMono hχ).IsLevelSourceOfMem j z (T.compStrictMono hχ hP) R U := by
  obtain ⟨Y, hY, ιT, hιT, E, ιE, hιE, hX⟩ := (isLevelSourceOfMem_def ..).1 hR
  refine (isLevelSourceOfMem_def ..).2
    ⟨fun a ν ↦ Y a (χ ν), fun a ↦ (hY a).comp_strictMono hχ, ιT, hιT, E, ιE, hιE, fun X ↦ ?_⟩
  rcases hX X with h₁ | h₂ | h₃
  · exact .inl h₁
  · exact .inr (.inl h₂)
  · exact .inr (.inr (isConstRescaledLevelWithPoints_reindex_sumElim_isMergedTreePoint h₃ hχ hχ
      (id_comp χ) (fun _ _ hw ↦ (hw.comp_tendsto hχ.tendsto_atTop).compStrictMono hχ hP) id
      (fun _ ↦ rfl) (Sum.forall.2
        ⟨fun _ _ _ ↦ (isLevelOrNeckValue_compStrictMono_iff ..).2,
          fun _ _ _ _ ↦ trivial⟩)
      (Sum.forall.2 ⟨fun _ _ hZ ↦ (hZ.comp_strictMono hχ).compStrictMono hχ hP,
        fun _ _ _ ↦ trivial⟩)))

/-- **Along a subsequence.** Where the levels of a tree at a point that does not bubble come from
holds for the data read along a strictly increasing `χ`. -/
theorem IsLevelSourceOfNotMem.compStrictMono {R : BubbleLevelTree 0} {U : R.ι → OnePoint ℂ → M}
    (hR : h.IsLevelSourceOfNotMem j z v R U) :
    (h.compStrictMono hχ).IsLevelSourceOfNotMem j z v R U := by
  obtain ⟨Y, hY, E, ιE, hιE, hX⟩ := (isLevelSourceOfNotMem_def ..).1 hR
  refine (isLevelSourceOfNotMem_def ..).2
    ⟨fun a ν ↦ Y a (χ ν), fun a ↦ (hY a).comp_strictMono hχ, E, ιE, hιE,
      fun X ↦ (hX X).imp id fun h₂ ↦
        isConstRescaledLevelWithPoints_reindex_sumElim_isMergedTreePoint h₂ hχ hχ (id_comp χ) ?_
          id (fun _ ↦ rfl) (Sum.forall.2 ⟨fun _ _ _ hV ↦ hV, fun _ _ _ _ ↦ trivial⟩)
          (Sum.forall.2 ⟨fun _ _ hZ a ha ↦ ⟨_, hZ a ha, rfl⟩, fun _ _ _ ↦ trivial⟩)⟩
  rintro _ _ ⟨a, rfl⟩
  exact ⟨a, rfl⟩

/-- **Along a full subtree that covers the tree.** Where the levels of a tree `R` at a bubbling
point come from holds for a tree `R'` whose levels a surjective embedding `ι` of `R` into `R'` as
a full subtree (`BubbleLevelTree.IsFullSubtreeEmbedding`) matches with those of `R`. -/
theorem IsLevelSourceOfMem.map_isFullSubtreeEmbedding
    {T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m} {R R' : BubbleLevelTree 0}
    {U : R.ι → OnePoint ℂ → M} {U' : R'.ι → OnePoint ℂ → M} (hR : h.IsLevelSourceOfMem j z T R U)
    {ι : R.ι ↪ R'.ι} (hι : R'.IsFullSubtreeEmbedding U' R U ι) (hιs : Surjective ι) :
    h.IsLevelSourceOfMem j z T R' U' := by
  obtain ⟨Y, hY, ιT, hιT, E, ιE, hιE, hX⟩ := (isLevelSourceOfMem_def ..).1 hR
  refine (isLevelSourceOfMem_def ..).2 ⟨Y, hY, ιT.trans ι, fun c ↦ (hι.sphere_eq _).trans (hιT c),
    E, fun a d ↦ (ιE a d).trans ι, fun a d had c ↦ (hι.sphere_eq _).trans (hιE a d had c),
    fun X ↦ ?_⟩
  obtain ⟨X, rfl⟩ := hιs X
  rcases hX X with ⟨c, rfl⟩ | ⟨a, d, had, c, rfl⟩ | h₃
  · exact .inl ⟨c, rfl⟩
  · exact .inr (.inl ⟨a, d, had, c, rfl⟩)
  · exact .inr (.inr (h₃.map_isFullSubtreeEmbedding hι))

/-- **Along a full subtree that covers the tree.** Where the levels of a tree `R` at a point that
does not bubble come from holds for a tree `R'` whose levels a surjective embedding `ι` of `R`
into `R'` as a full subtree (`BubbleLevelTree.IsFullSubtreeEmbedding`) matches with those of
`R`. -/
theorem IsLevelSourceOfNotMem.map_isFullSubtreeEmbedding {R R' : BubbleLevelTree 0}
    {U : R.ι → OnePoint ℂ → M} {U' : R'.ι → OnePoint ℂ → M}
    (hR : h.IsLevelSourceOfNotMem j z v R U)
    {ι : R.ι ↪ R'.ι} (hι : R'.IsFullSubtreeEmbedding U' R U ι) (hιs : Surjective ι) :
    h.IsLevelSourceOfNotMem j z v R' U' := by
  obtain ⟨Y, hY, E, ιE, hιE, hX⟩ := (isLevelSourceOfNotMem_def ..).1 hR
  refine (isLevelSourceOfNotMem_def ..).2 ⟨Y, hY, E, fun a d ↦ (ιE a d).trans ι,
    fun a d had c ↦ (hι.sphere_eq _).trans (hιE a d had c), fun X ↦ ?_⟩
  obtain ⟨X, rfl⟩ := hιs X
  rcases hX X with ⟨a, d, had, c, rfl⟩ | h₂
  · exact .inl ⟨a, d, had, c, rfl⟩
  · exact .inr (h₂.map_isFullSubtreeEmbedding hι)

/-- **On stable trajectories, every lift placed at a source is a point of the tree behind a ghost
level.** Let `ω` be closed, `M` be compact and Hausdorff, and every `y ν` be stable. If the levels
of a tree `R` at a bubbling point come from where `IsLevelSourceOfMem` says, then, with the same
lifts and embeddings, the tree behind each constant level from a level or a neck of `T` has among
its points every lift placed there, not only those of roots below which a sphere is not constant:
on stable trajectories every root is such a root (`exists_isAncestor_ne_const`). -/
theorem IsLevelSourceOfMem.exists_forall_mem_of_isStable [I.Boundaryless] [CompactSpace M]
    [T2Space M] {T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m}
    {R : BubbleLevelTree 0} {U : R.ι → OnePoint ℂ → M} (hR : h.IsLevelSourceOfMem j z T R U)
    (hω : ω.IsClosed) (hy : ∀ ν, (y ν).IsStable) :
    ∃ Y : rootComponentsAt h.p h.i h.s₀ h.t₀ j z → ℕ → ℝ × ℝ,
        (∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain) (fun ν ↦ h.f ν a.val)
          (fun ν ↦ τ ν j) z (Y a)) ∧
      ∃ ιT : T.ι ↪ R.ι, (∀ c, U (ιT c) = T.sphere c) ∧
      ∃ (E : rootComponentsAt h.p h.i h.s₀ h.t₀ j z →
          ∀ d, Set (h.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
        (∀ a d, IsAncestor h.p a.val d → ∀ c, U (ιE a d c) = h.u d c) ∧
      ∀ X, (∃ c, ιT c = X) ∨
        (∃ (a : rootComponentsAt h.p h.i h.s₀ h.t₀ j z) (d : Fin h.k),
          IsAncestor h.p a.val d ∧ ∃ c, ιE a d c = X) ∨
        R.IsConstRescaledLevelWithPoints U id (Sum.elim (T.IsLevelOrNeckPoint Y id)
          fun s : Σ _ : rootComponentsAt h.p h.i h.s₀ h.t₀ j z, MergedTreeSource h.S ↦
            IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val s.2)
            (Sum.elim T.IsLevelOrNeckValue fun _ _ _ ↦ True)
            (Sum.elim (T.HasPlacedLifts Y (fun _ ↦ True) id) fun _ _ ↦ True) X := by
  obtain ⟨Y, hY, ιT, hιT, E, ιE, hιE, hX⟩ := (isLevelSourceOfMem_def ..).1 hR
  exact ⟨Y, hY, ιT, hιT, E, ιE, hιE, fun X ↦ (hX X).imp_right <| Or.imp_right fun h₃ ↦
    h₃.mono id (fun _ _ hw ↦ hw) (fun _ _ _ hV ↦ hV) (Sum.forall.2 ⟨fun _ _ hZ ↦
      hZ.mono fun a _ ↦ h.exists_isAncestor_ne_const hω hy a.val, fun _ _ _ ↦ trivial⟩)⟩

/-- **On stable trajectories, every lift is a point of the tree behind a ghost level.** Let `ω`
be closed, `M` be compact and Hausdorff, and every `y ν` be stable. If the levels of a tree `R`
at a point that does not bubble come from where `IsLevelSourceOfNotMem` says, then, with the
same lifts `Y a` and embeddings `ιE a d`, the tree of rescaled differences behind each constant
level whose source is the `Y a` has every `Y a` among its points, and not only those of the
roots `a` below which some sphere is not constant: on stable trajectories every root is such a
root (`exists_isAncestor_ne_const`). -/
theorem IsLevelSourceOfNotMem.exists_forall_mem_of_isStable [I.Boundaryless] [CompactSpace M]
    [T2Space M] {R : BubbleLevelTree 0} {U : R.ι → OnePoint ℂ → M}
    (hR : h.IsLevelSourceOfNotMem j z v R U) (hω : ω.IsClosed) (hy : ∀ ν, (y ν).IsStable) :
    ∃ Y : rootComponentsAt h.p h.i h.s₀ h.t₀ j z → ℕ → ℝ × ℝ,
        (∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain) (fun ν ↦ h.f ν a.val)
          (fun ν ↦ τ ν j) z (Y a)) ∧
      ∃ (E : rootComponentsAt h.p h.i h.s₀ h.t₀ j z →
          ∀ d, Set (h.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
        (∀ a d, IsAncestor h.p a.val d → ∀ c, U (ιE a d c) = h.u d c) ∧
      ∀ X, (∃ (a : rootComponentsAt h.p h.i h.s₀ h.t₀ j z) (d : Fin h.k),
          IsAncestor h.p a.val d ∧ ∃ c, ιE a d c = X) ∨
        R.IsConstRescaledLevelWithPoints U id (Sum.elim (fun (_ : Unit) w ↦ ∃ a, w = Y a)
          fun s : Σ _ : rootComponentsAt h.p h.i h.s₀ h.t₀ j z, MergedTreeSource h.S ↦
            IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val s.2)
            (Sum.elim (fun _ wQ m ↦ m = v wQ) fun _ _ _ ↦ True)
            (Sum.elim (fun (_ : Unit) W ↦ ∀ a, Y a ∈ W) fun _ _ ↦ True) X := by
  obtain ⟨Y, hY, E, ιE, hιE, hX⟩ := (isLevelSourceOfNotMem_def ..).1 hR
  exact ⟨Y, hY, E, ιE, hιE, fun X ↦ (hX X).imp_right fun h₂ ↦ h₂.mono id (fun _ _ hw ↦ hw)
    (fun _ _ _ hV ↦ hV) (Sum.forall.2 ⟨fun _ W hW a ↦
      hW a (h.exists_isAncestor_ne_const hω hy a.val), fun _ _ _ ↦ trivial⟩)⟩

/-! ### The same, with one choice of witnesses for the constant rescaled levels -/

variable (h)

/-- **Ghost levels from distinct sources on one component are eventually apart.** For sources of
the points of trees of rescaled differences, centres `c`, `c'` and scales `ε`, `ε'` of two levels,
and points `w`, `w'` of the plane, the relation says: if both sources are sources `⟨a, t⟩` and
`⟨a', t'⟩` of points of merged trees, with `t ≠ t'` on one component `t.1 = t'.1`, then the points
of the two ghost levels (`ghostLevelPoint`) from the sources read along `χ₀` are eventually
distinct. It says nothing of any other pair of sources.

The comparison is made on the component `h.f ν t.1` itself, where `h.g ν t.1` carries both points,
and not in the plane of a chart: the readings of distinct levels of a tree `h.S d` are affine in
the affine chart at some levels and in the chart at `∞` at others (`levelRescale`,
`BubbleLevelTree.ReadingsAndCentres`), so that a rescaling read through one level is in general
not a rescaling in the frame of another, and `NonequivRescalings` does not compare them. Distinct
sources with one `t`, such as `⟨a, t⟩` and `⟨a', t⟩`, give the same points, hence the hypothesis
`t ≠ t'`. No restriction is put on `w` and `w'`: for a source `⟨d, some (c₀, Rd, q)⟩` the point is
a mere choice only where the rescaled point is not the reading of a point of `ℂ`, and the
readings of a `BubbleLevelTree.ReadingsAndCentres` are onto the plane at the root and, where the
scales are nonzero, at the other levels (`BubbleLevelTree.ReadingsAndCentres.surjective_R_root`,
`surjective_R_fA`, `surjective_R_fB`). -/
def GhostLevelPointsEventuallyNe (χ₀ : ℕ → ℕ) {σ' κ : Type*}
    (s : σ' ⊕ (Σ _ : κ, MergedTreeSource h.S)) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ)
    (s' : σ' ⊕ (Σ _ : κ, MergedTreeSource h.S)) (c' : ℕ → ℝ × ℝ) (ε' : ℕ → ℝ) (w' : ℝ × ℝ) :
    Prop :=
  ∀ ⦃a t a' t'⦄, s = .inr ⟨a, t⟩ → s' = .inr ⟨a', t'⟩ → t.1 = t'.1 → t ≠ t' →
    ∀ᶠ ν in atTop,
      h.ghostLevelPoint (t.comp χ₀) c ε w ν ≠ h.ghostLevelPoint (t'.comp χ₀) c' ε' w' ν

theorem ghostLevelPointsEventuallyNe_def (χ₀ : ℕ → ℕ) {σ' κ : Type*}
    (s : σ' ⊕ (Σ _ : κ, MergedTreeSource h.S)) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ)
    (s' : σ' ⊕ (Σ _ : κ, MergedTreeSource h.S)) (c' : ℕ → ℝ × ℝ) (ε' : ℕ → ℝ) (w' : ℝ × ℝ) :
    h.GhostLevelPointsEventuallyNe χ₀ s c ε w s' c' ε' w' ↔
      ∀ ⦃a t a' t'⦄, s = .inr ⟨a, t⟩ → s' = .inr ⟨a', t'⟩ → t.1 = t'.1 → t ≠ t' →
        ∀ᶠ ν in atTop,
          h.ghostLevelPoint (t.comp χ₀) c ε w ν ≠ h.ghostLevelPoint (t'.comp χ₀) c' ε' w' ν :=
  Iff.rfl

variable {h} in
/-- **Along a subsequence.** Ghost levels from distinct sources on one component that are
eventually apart stay so for the data read along a strictly increasing `χ`, with the sources read
along `χ₀ ∘ χ` and the centres and scales along `χ` (`ghostLevelPoint_compStrictMono`). -/
theorem GhostLevelPointsEventuallyNe.compStrictMono {χ₀ : ℕ → ℕ} {σ' κ : Type*}
    {s s' : σ' ⊕ (Σ _ : κ, MergedTreeSource h.S)} {c c' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ}
    {w w' : ℝ × ℝ} (hD : h.GhostLevelPointsEventuallyNe χ₀ s c ε w s' c' ε' w') :
    (h.compStrictMono hχ).GhostLevelPointsEventuallyNe (χ₀ ∘ χ) s (c ∘ χ) (ε ∘ χ) w s'
      (c' ∘ χ) (ε' ∘ χ) w' := by
  intro a t a' t' hs hs' ht hne
  filter_upwards [hχ.tendsto_atTop.eventually (hD hs hs' ht hne)] with ν hν
  rw [← MergedTreeSource.comp_comp, ← MergedTreeSource.comp_comp]
  exact (ghostLevelPoint_compStrictMono h hχ _ c ε w ν).trans_ne
    (hν.trans_eq (ghostLevelPoint_compStrictMono h hχ _ c' ε' w' ν).symm)

/-- **Where the levels of a tree at a bubbling point come from, with one choice of witnesses.**
This is `IsLevelSourceOfMem`, with the same lifts `Y a` and embeddings `ιT` and `ιE a d`, in which
the levels of `R` that are neither a level `ιT c` nor a level `ιE a d c` with `d` a descendant of
`a` lie in one set `G` of constant levels of trees of rescaled differences along the whole sequence
whose witnesses are chosen once for all of `G`, with the set of the points of each witnessing tree
recorded (`BubbleLevelTree.IsConstRescaledLevelsAcrossWithPoints`): two distinct levels of `G`
read from trees with the same source have rescalings that are not equivalent. The sources, the
relation of the value of a constant sphere to its source and base point, and the relation of the
set of points of a tree to its source (the placed lifts,
`TauCeti.SmoothTwoForm.BubbleTreeLevels.HasPlacedLifts`), are
those of `IsLevelSourceOfMem` (`IsLevelSourcesOfMem.isLevelSourceOfMem`), except that a source
`⟨a, s⟩` of points of the merged tree of `a` gives the points from `s` read along one map `χ₀` of
the sequence index (`Trajectory.MergedTreeSource.comp`). A source is kept as it is, and not
replaced by its reading, when the data are read along a subsequence
(`IsLevelSourcesOfMem.compStrictMono`): two distinct sources can have the same reading, and the
trees from them need not have rescalings that are not equivalent.

The witnesses also relate trees with distinct sources
(`BubbleLevelTree.IsConstRescaledLevelsAcrossWithPoints`) by `GhostLevelPointsEventuallyNe χ₀`:
for trees from sources `⟨a, t⟩` and `⟨a', t'⟩` of points of merged trees with `t ≠ t'` on one
component `t.1 = t'.1`, the points on that component of two distinct levels of `G` read from them
(`ghostLevelPoint`, with the sources read along `χ₀`), at points of their planes other than the
places of their children, are eventually distinct. This is stated on the component and not in a
chart, since the readings of distinct levels of a tree `h.S d` need not be rescalings of one
another in any one chart; it is the form in which the points of the ghost levels are compared on
the components. The sources `T.IsLevelOrNeckPoint Y id` do not lie on a component, and nothing
is asked of them here.

For a tree from a source `⟨a, s⟩` of points of a merged tree, the recorded set of points
satisfies `Trajectory.IsOutsideChildBubbles` for `s` read along `χ₀`.
Where `s` carries a level `c₀` of a tree `S d`, this says that, for each child `c'` of `c₀`
and each child `b` of the component `d`, the reading at `c'` of the node of `b` on `d` tends to
infinity in norm along the steps at which one point of the tree is the centre of `c'` and another
is the reading at `c₀` of that node. -/
def IsLevelSourcesOfMem (j : Fin N) (z : ℝ × ℝ)
    (T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (R : BubbleLevelTree 0)
    (U : R.ι → OnePoint ℂ → M) : Prop :=
  ∃ Y : rootComponentsAt h.p h.i h.s₀ h.t₀ j z → ℕ → ℝ × ℝ,
      (∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain) (fun ν ↦ h.f ν a.val)
        (fun ν ↦ τ ν j) z (Y a)) ∧
    ∃ ιT : T.ι ↪ R.ι, (∀ c, U (ιT c) = T.sphere c) ∧
    ∃ (E : rootComponentsAt h.p h.i h.s₀ h.t₀ j z →
        ∀ d, Set (h.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
      (∀ a d, IsAncestor h.p a.val d → ∀ c, U (ιE a d c) = h.u d c) ∧
    ∃ (χ₀ : ℕ → ℕ) (G : Set R.ι),
      R.IsConstRescaledLevelsAcrossWithPoints U id (Sum.elim (T.IsLevelOrNeckPoint Y id)
        fun s : Σ _ : rootComponentsAt h.p h.i h.s₀ h.t₀ j z, MergedTreeSource h.S ↦
          IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val (s.2.comp χ₀))
          (Sum.elim T.IsLevelOrNeckValue fun _ _ _ ↦ True)
            (h.GhostLevelPointsEventuallyNe χ₀) (Sum.elim (T.HasPlacedLifts Y
              (fun a ↦ ∃ d, IsAncestor h.p a.val d ∧ ∃ c, ∀ m, h.u d c ≠ fun _ ↦ m) id) fun s ↦
              IsOutsideChildBubbles y h.p (fun ν ↦ h.f ν) h.g h.S (s.2.comp χ₀)) G ∧
      ∀ X, (∃ c, ιT c = X) ∨
        (∃ (a : rootComponentsAt h.p h.i h.s₀ h.t₀ j z) (d : Fin h.k),
          IsAncestor h.p a.val d ∧ ∃ c, ιE a d c = X) ∨ X ∈ G

theorem isLevelSourcesOfMem_def (j : Fin N) (z : ℝ × ℝ)
    (T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (R : BubbleLevelTree 0)
    (U : R.ι → OnePoint ℂ → M) :
    h.IsLevelSourcesOfMem j z T R U ↔
    ∃ Y : rootComponentsAt h.p h.i h.s₀ h.t₀ j z → ℕ → ℝ × ℝ,
        (∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain) (fun ν ↦ h.f ν a.val)
          (fun ν ↦ τ ν j) z (Y a)) ∧
      ∃ ιT : T.ι ↪ R.ι, (∀ c, U (ιT c) = T.sphere c) ∧
      ∃ (E : rootComponentsAt h.p h.i h.s₀ h.t₀ j z →
          ∀ d, Set (h.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
        (∀ a d, IsAncestor h.p a.val d → ∀ c, U (ιE a d c) = h.u d c) ∧
      ∃ (χ₀ : ℕ → ℕ) (G : Set R.ι),
        R.IsConstRescaledLevelsAcrossWithPoints U id (Sum.elim (T.IsLevelOrNeckPoint Y id)
          fun s : Σ _ : rootComponentsAt h.p h.i h.s₀ h.t₀ j z, MergedTreeSource h.S ↦
            IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val (s.2.comp χ₀))
            (Sum.elim T.IsLevelOrNeckValue fun _ _ _ ↦ True)
              (h.GhostLevelPointsEventuallyNe χ₀) (Sum.elim (T.HasPlacedLifts Y
                (fun a ↦ ∃ d, IsAncestor h.p a.val d ∧ ∃ c, ∀ m, h.u d c ≠ fun _ ↦ m) id) fun s ↦
                IsOutsideChildBubbles y h.p (fun ν ↦ h.f ν) h.g h.S (s.2.comp χ₀)) G ∧
        ∀ X, (∃ c, ιT c = X) ∨
          (∃ (a : rootComponentsAt h.p h.i h.s₀ h.t₀ j z) (d : Fin h.k),
            IsAncestor h.p a.val d ∧ ∃ c, ιE a d c = X) ∨ X ∈ G :=
  Iff.rfl

/-- **Where the levels of a tree at a point that does not bubble come from, with one choice of
witnesses.** This is `IsLevelSourceOfNotMem`, with the same lifts `Y a` and embeddings `ιE a d`,
in which the levels of `R` that are not a level `ιE a d c` with `d` a descendant of `a` lie in one
set `G` of constant levels of trees of rescaled differences along the whole sequence whose
witnesses are chosen once for all of `G` (`BubbleLevelTree.IsConstRescaledLevelsAcrossWithPoints`):
two distinct levels of `G` read from trees with the same source have rescalings that are not
equivalent. The sources, the relation of the value of a constant sphere to its source and base
point, and the relation of the set of points of each witnessing tree to its source are those of
`IsLevelSourceOfNotMem`: a tree whose source is the lifts has among its points every `Y a` for
which some sphere `h.u d c` of a descendant `d` of `a` is not constant. The differences are
that, as in `IsLevelSourcesOfMem`, a source `⟨a, s⟩` of points of the merged tree of `a` gives
the points from `s` read along one map `χ₀` of the sequence index
(`Trajectory.MergedTreeSource.comp`), and that, as there, the witnesses relate trees from sources
`⟨a, t⟩` and `⟨a', t'⟩` with `t ≠ t'` on one component by `GhostLevelPointsEventuallyNe χ₀`: the
points of their levels on that component are eventually distinct. The sources `Y a` do not lie on
a component, and nothing of that kind is asked of them here. As there, the set of the points of
each tree from a source `⟨a, s⟩` of points of a merged tree satisfies
`Trajectory.IsOutsideChildBubbles` for `s` read along `χ₀`. This predicate implies
`IsLevelSourceOfNotMem` (`IsLevelSourcesOfNotMem.isLevelSourceOfNotMem`). -/
def IsLevelSourcesOfNotMem (j : Fin N) (z : ℝ × ℝ) (v : ℝ × ℝ → M) (R : BubbleLevelTree 0)
    (U : R.ι → OnePoint ℂ → M) : Prop :=
  ∃ Y : rootComponentsAt h.p h.i h.s₀ h.t₀ j z → ℕ → ℝ × ℝ,
      (∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain) (fun ν ↦ h.f ν a.val)
        (fun ν ↦ τ ν j) z (Y a)) ∧
    ∃ (E : rootComponentsAt h.p h.i h.s₀ h.t₀ j z →
        ∀ d, Set (h.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
      (∀ a d, IsAncestor h.p a.val d → ∀ c, U (ιE a d c) = h.u d c) ∧
    ∃ (χ₀ : ℕ → ℕ) (G : Set R.ι),
      R.IsConstRescaledLevelsAcrossWithPoints U id (Sum.elim (fun (_ : Unit) w ↦ ∃ a, w = Y a)
        fun s : Σ _ : rootComponentsAt h.p h.i h.s₀ h.t₀ j z, MergedTreeSource h.S ↦
          IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val (s.2.comp χ₀))
          (Sum.elim (fun _ wQ m ↦ m = v wQ) fun _ _ _ ↦ True)
          (h.GhostLevelPointsEventuallyNe χ₀)
          (Sum.elim (fun (_ : Unit) W ↦ ∀ a, (∃ d, IsAncestor h.p a.val d ∧
            ∃ c, ∀ m, h.u d c ≠ fun _ ↦ m) → Y a ∈ W) fun s ↦
              IsOutsideChildBubbles y h.p (fun ν ↦ h.f ν) h.g h.S (s.2.comp χ₀)) G ∧
      ∀ X, (∃ (a : rootComponentsAt h.p h.i h.s₀ h.t₀ j z) (d : Fin h.k),
        IsAncestor h.p a.val d ∧ ∃ c, ιE a d c = X) ∨ X ∈ G

theorem isLevelSourcesOfNotMem_def (j : Fin N) (z : ℝ × ℝ) (v : ℝ × ℝ → M)
    (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M) :
    h.IsLevelSourcesOfNotMem j z v R U ↔
    ∃ Y : rootComponentsAt h.p h.i h.s₀ h.t₀ j z → ℕ → ℝ × ℝ,
        (∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain) (fun ν ↦ h.f ν a.val)
          (fun ν ↦ τ ν j) z (Y a)) ∧
      ∃ (E : rootComponentsAt h.p h.i h.s₀ h.t₀ j z →
          ∀ d, Set (h.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
        (∀ a d, IsAncestor h.p a.val d → ∀ c, U (ιE a d c) = h.u d c) ∧
      ∃ (χ₀ : ℕ → ℕ) (G : Set R.ι),
        R.IsConstRescaledLevelsAcrossWithPoints U id
          (Sum.elim (fun (_ : Unit) w ↦ ∃ a, w = Y a)
            fun s : Σ _ : rootComponentsAt h.p h.i h.s₀ h.t₀ j z, MergedTreeSource h.S ↦
              IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val (s.2.comp χ₀))
          (Sum.elim (fun _ wQ m ↦ m = v wQ) fun _ _ _ ↦ True)
          (h.GhostLevelPointsEventuallyNe χ₀)
          (Sum.elim (fun (_ : Unit) W ↦ ∀ a, (∃ d, IsAncestor h.p a.val d ∧
            ∃ c, ∀ m, h.u d c ≠ fun _ ↦ m) → Y a ∈ W) fun s ↦
              IsOutsideChildBubbles y h.p (fun ν ↦ h.f ν) h.g h.S (s.2.comp χ₀)) G ∧
        ∀ X, (∃ (a : rootComponentsAt h.p h.i h.s₀ h.t₀ j z) (d : Fin h.k),
          IsAncestor h.p a.val d ∧ ∃ c, ιE a d c = X) ∨ X ∈ G :=
  Iff.rfl

variable {h}

/-- With one choice of witnesses, the levels of a tree at a bubbling point come from where
`IsLevelSourceOfMem` says: each level of the set `G` is a constant level on its own with its
points recorded
(`BubbleLevelTree.IsConstRescaledLevelsWithPoints.isConstRescaledLevelWithPoints`), with the
source `⟨a, s⟩` of points of a merged tree read as the source `⟨a, s.comp χ₀⟩`, and the placed
lifts at a source still among the points of the ghost levels from it. -/
theorem IsLevelSourcesOfMem.isLevelSourceOfMem
    {T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m} {R : BubbleLevelTree 0}
    {U : R.ι → OnePoint ℂ → M} (hR : h.IsLevelSourcesOfMem j z T R U) :
    h.IsLevelSourceOfMem j z T R U := by
  obtain ⟨Y, hY, ιT, hιT, E, ιE, hιE, χ₀, G, hG, hX⟩ := (isLevelSourcesOfMem_def ..).1 hR
  refine (isLevelSourceOfMem_def ..).2 ⟨Y, hY, ιT, hιT, E, ιE, hιE,
    fun X ↦ (hX X).imp_right (Or.imp_right fun hXG ↦ ?_)⟩
  exact (hG.isConstRescaledLevelsWithPoints.isConstRescaledLevelWithPoints hXG).mono
    (Sum.map id fun s ↦ ⟨s.1, s.2.comp χ₀⟩) (Sum.forall.2 ⟨fun _ _ hw ↦ hw, fun _ _ hw ↦ hw⟩)
    (Sum.forall.2 ⟨fun _ _ _ hV ↦ hV, fun _ _ _ _ ↦ trivial⟩)
    (Sum.forall.2 ⟨fun _ _ hZ ↦ hZ, fun _ _ _ ↦ trivial⟩)

/-- **Along a subsequence.** Where the levels of a tree at a bubbling point come from, with one
choice of witnesses, holds for the data and the tree of the shifted cylinders read along a
strictly increasing `χ`, with the same witnesses read along `χ`
(`Trajectory.isConstRescaledLevelsAcrossWithPoints_reindex_sumElim_isMergedTreePoint`): the
sources are kept, the points of a merged tree from a source `⟨a, s⟩` are read along `χ₀ ∘ χ` in
place of `χ₀`, the points on a component of levels from distinct sources stay eventually distinct
(`GhostLevelPointsEventuallyNe.compStrictMono`), the placed lifts at a source of the tree read
along `χ` are among the points of the ghost levels from it
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.HasPlacedLifts.compStrictMono`), and the relation
`IsOutsideChildBubbles` on the trees from the sources `⟨a, s⟩` is kept
(`IsOutsideChildBubbles.comp`, in the form `sumElim_isOutsideChildBubbles_comp_comp`). -/
theorem IsLevelSourcesOfMem.compStrictMono
    {T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m} {R : BubbleLevelTree 0}
    {U : R.ι → OnePoint ℂ → M} (hR : h.IsLevelSourcesOfMem j z T R U)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w) :
    (h.compStrictMono hχ).IsLevelSourcesOfMem j z (T.compStrictMono hχ hP) R U := by
  obtain ⟨Y, hY, ιT, hιT, E, ιE, hιE, χ₀, G, hG, hX⟩ := (isLevelSourcesOfMem_def ..).1 hR
  refine (isLevelSourcesOfMem_def ..).2 ⟨fun a ν ↦ Y a (χ ν), fun a ↦ (hY a).comp_strictMono hχ,
    ιT, hιT, E, ιE, hιE, χ₀ ∘ χ, G,
    isConstRescaledLevelsAcrossWithPoints_reindex_sumElim_isMergedTreePoint (ψ := id) hG hχ hχ
      (id_comp χ) (fun _ _ hw ↦ (hw.comp_tendsto hχ.tendsto_atTop).compStrictMono hχ hP)
      injective_id (fun _ ↦ rfl)
      (Sum.forall.2 ⟨fun _ _ _ ↦ (isLevelOrNeckValue_compStrictMono_iff ..).2,
        fun _ _ _ _ ↦ trivial⟩) (fun s _ _ _ s₁ _ _ _ hD ↦ by
        obtain _ | _ := s <;> obtain _ | _ := s₁ <;> exact hD.compStrictMono hχ)
      (sumElim_isOutsideChildBubbles_comp_comp hχ.tendsto_atTop
        (fun _ _ hZ ↦ (hZ.comp_strictMono hχ).compStrictMono hχ hP) id), hX⟩

/-- **Along a subsequence.** Where the levels of a tree at a point that does not bubble come from,
with one choice of witnesses, holds for the data read along a strictly increasing `χ`, with the
same witnesses read along `χ`
(`Trajectory.isConstRescaledLevelsAcrossWithPoints_reindex_sumElim_isMergedTreePoint`): the
sources are kept, the points of a merged tree from a source `⟨a, s⟩` are read along `χ₀ ∘ χ` in
place of `χ₀`, the points on a component of levels from distinct sources stay eventually distinct
(`GhostLevelPointsEventuallyNe.compStrictMono`), a tree from the lifts keeps, read along `χ`,
the lifts that it had among its points, and the relation `IsOutsideChildBubbles` on the trees from
the sources `⟨a, s⟩` is kept (`IsOutsideChildBubbles.comp`, in the form
`sumElim_isOutsideChildBubbles_comp_comp`). -/
theorem IsLevelSourcesOfNotMem.compStrictMono {R : BubbleLevelTree 0}
    {U : R.ι → OnePoint ℂ → M} (hR : h.IsLevelSourcesOfNotMem j z v R U) :
    (h.compStrictMono hχ).IsLevelSourcesOfNotMem j z v R U := by
  obtain ⟨Y, hY, E, ιE, hιE, χ₀, G, hG, hX⟩ := (isLevelSourcesOfNotMem_def ..).1 hR
  refine (isLevelSourcesOfNotMem_def ..).2 ⟨fun a ν ↦ Y a (χ ν),
    fun a ↦ (hY a).comp_strictMono hχ, E, ιE, hιE, χ₀ ∘ χ, G,
    isConstRescaledLevelsAcrossWithPoints_reindex_sumElim_isMergedTreePoint (ψ := id) hG hχ hχ
      (id_comp χ) (fun _ _ ⟨a, hw⟩ ↦ ⟨a, by subst hw; rfl⟩) injective_id (fun _ ↦ rfl)
      (Sum.forall.2 ⟨fun _ _ _ hV ↦ hV, fun _ _ _ _ ↦ trivial⟩)
      (fun s _ _ _ s₁ _ _ _ hD ↦ by
        obtain _ | _ := s <;> obtain _ | _ := s₁ <;> exact hD.compStrictMono hχ)
      (sumElim_isOutsideChildBubbles_comp_comp hχ.tendsto_atTop
        (fun _ _ hZ a ha ↦ ⟨_, hZ a ha, rfl⟩) id), hX⟩

/-- **Along a full subtree that covers the tree.** Where the levels of a tree `R` at a bubbling
point come from, with one choice of witnesses, holds for a tree `R'` whose levels a surjective
embedding `ι` of `R` into `R'` as a full subtree (`BubbleLevelTree.IsFullSubtreeEmbedding`)
matches with those of `R`, with the set of constant levels carried by `ι`
(`BubbleLevelTree.IsConstRescaledLevelsAcrossWithPoints.map_isFullSubtreeEmbedding`). -/
theorem IsLevelSourcesOfMem.map_isFullSubtreeEmbedding
    {T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m} {R R' : BubbleLevelTree 0}
    {U : R.ι → OnePoint ℂ → M} {U' : R'.ι → OnePoint ℂ → M}
    (hR : h.IsLevelSourcesOfMem j z T R U)
    {ι : R.ι ↪ R'.ι} (hι : R'.IsFullSubtreeEmbedding U' R U ι) (hιs : Surjective ι) :
    h.IsLevelSourcesOfMem j z T R' U' := by
  obtain ⟨Y, hY, ιT, hιT, E, ιE, hιE, χ₀, G, hG, hX⟩ := (isLevelSourcesOfMem_def ..).1 hR
  refine (isLevelSourcesOfMem_def ..).2 ⟨Y, hY, ιT.trans ι,
    fun c ↦ (hι.sphere_eq _).trans (hιT c), E, fun a d ↦ (ιE a d).trans ι,
    fun a d had c ↦ (hι.sphere_eq _).trans (hιE a d had c), χ₀, ι '' G,
    hG.map_isFullSubtreeEmbedding hι, fun X ↦ ?_⟩
  obtain ⟨X, rfl⟩ := hιs X
  rcases hX X with ⟨c, rfl⟩ | ⟨a, d, had, c, rfl⟩ | hXG
  · exact .inl ⟨c, rfl⟩
  · exact .inr (.inl ⟨a, d, had, c, rfl⟩)
  · exact .inr (.inr (mem_image_of_mem ι hXG))

/-- **Along a full subtree that covers the tree.** Where the levels of a tree `R` at a point that
does not bubble come from, with one choice of witnesses, holds for a tree `R'` whose levels a
surjective embedding `ι` of `R` into `R'` as a full subtree
(`BubbleLevelTree.IsFullSubtreeEmbedding`) matches with those of `R`, with the set of constant
levels carried by `ι`
(`BubbleLevelTree.IsConstRescaledLevelsAcrossWithPoints.map_isFullSubtreeEmbedding`). -/
theorem IsLevelSourcesOfNotMem.map_isFullSubtreeEmbedding {R R' : BubbleLevelTree 0}
    {U : R.ι → OnePoint ℂ → M} {U' : R'.ι → OnePoint ℂ → M}
    (hR : h.IsLevelSourcesOfNotMem j z v R U)
    {ι : R.ι ↪ R'.ι} (hι : R'.IsFullSubtreeEmbedding U' R U ι) (hιs : Surjective ι) :
    h.IsLevelSourcesOfNotMem j z v R' U' := by
  obtain ⟨Y, hY, E, ιE, hιE, χ₀, G, hG, hX⟩ := (isLevelSourcesOfNotMem_def ..).1 hR
  refine (isLevelSourcesOfNotMem_def ..).2 ⟨Y, hY, E, fun a d ↦ (ιE a d).trans ι,
    fun a d had c ↦ (hι.sphere_eq _).trans (hιE a d had c), χ₀, ι '' G,
    hG.map_isFullSubtreeEmbedding hι, fun X ↦ ?_⟩
  obtain ⟨X, rfl⟩ := hιs X
  rcases hX X with ⟨a, d, had, c, rfl⟩ | hXG
  · exact .inl ⟨a, d, had, c, rfl⟩
  · exact .inr (mem_image_of_mem ι hXG)

/-- **Forgetting the choice of witnesses.** With one choice of witnesses, the levels of a tree at
a point that does not bubble come from where `IsLevelSourceOfNotMem` says, with the same lifts
`Y a` and embeddings `ιE a d`: each level of `G` is a constant level with its points recorded
(`BubbleLevelTree.IsConstRescaledLevelsWithPoints.isConstRescaledLevelWithPoints`), the source
`⟨a, s⟩` of points of a merged tree being read as the source `⟨a, s.comp χ₀⟩`. -/
theorem IsLevelSourcesOfNotMem.isLevelSourceOfNotMem {R : BubbleLevelTree 0}
    {U : R.ι → OnePoint ℂ → M} (hR : h.IsLevelSourcesOfNotMem j z v R U) :
    h.IsLevelSourceOfNotMem j z v R U := by
  obtain ⟨Y, hY, E, ιE, hιE, χ₀, G, hG, hX⟩ := (isLevelSourcesOfNotMem_def ..).1 hR
  refine (isLevelSourceOfNotMem_def ..).2 ⟨Y, hY, E, ιE, hιE,
    fun X ↦ (hX X).imp_right fun hXG ↦ ?_⟩
  exact (hG.isConstRescaledLevelsWithPoints.isConstRescaledLevelWithPoints hXG).mono
    (Sum.map id fun s ↦ ⟨s.1, s.2.comp χ₀⟩)
    (Sum.forall.2 ⟨fun _ _ hw ↦ hw, fun _ _ hw ↦ hw⟩)
    (Sum.forall.2 ⟨fun _ _ _ hV ↦ hV, fun _ _ _ _ ↦ trivial⟩)
    (Sum.forall.2 ⟨fun _ _ hW ↦ hW, fun _ _ _ ↦ trivial⟩)

end LevelSource

end SphereComponentLimits

open Classical in
/-- **The trees of the sphere components of a sequence of trajectories, along one
subsequence.** Given trajectories `x ν` with levels `j : Fin N`, the level `j` on the cylinder
`c ν j` with the shift `τ ν j`, limit flow lines `ℓ j`, limit cylinders `v j` with bubbling points
`Z j` and masses `m j`, a lower bound `δ` for the masses of the limits of the components, a
function `θ` on the simplex and thresholds `θ' j` for the levels (the structure does not ask
them to be positive; the theorem below does), this structure holds a strictly monotone `ψ` and
the limits of the sphere components of `x (ψ ν)` (`toLimits`, a `SphereComponentLimits`, which
also records where the children of each component fall in its tree `S a`, and whose fields `k`,
`p`, `f`, `i`, `s₀`, `t₀`, `g`, `η`, `L`, `S`, `u` and `η'` are used below), with
`η a < θ (L a).b₀` and `η' j < θ' j`, such that, for every level `j` and every `z`, writing `A`
for the set of root components `a` with `i a = j`, `s₀ a = z.1` and `t₀ a` the class of `z.2`
(`rootComponentsAt`), and `D a` for the sum, over `a` and its descendants `d`, of the total
energies of the `L d`:

* if `z ∈ Z j`, there is an `η' j`-balanced, stable, attached tree `T` of spheres of the
  shifted cylinders of the level `j` at `z`, with mass `m j z`, such that `v j w` tends to the
  root sphere of `T` at `∞` as `w → z` (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.IsBubblingTree`),
  and a `BubbleLevelTree 0` of attached, smooth, `σ.J ((ℓ j).curve z.1)`-holomorphic spheres,
  whose root sphere takes that value at `∞`, on which every level with a constant sphere has at
  least two children
  (`BubbleLevelTree.IsStablePseudoholomorphic`), whose energies add up to `m j z + ∑ a ∈ A, D a`,
  whose non-constant spheres correspond one to one, maps included, to those of `T` together with
  those of the spheres `u d` of the `a ∈ A` and their descendants `d` (`HasSameSpheres`)
  (`exists_of_mem`);
* if `(z.1, fract z.2) ∉ Z j`, either there is such a `BubbleLevelTree 0`, whose root sphere
  takes the value `v j z` at `∞`, whose energies add up to `∑ a ∈ A, D a`, and whose
  non-constant spheres correspond one to one, maps included, to those of the spheres `u d` of the
  `a ∈ A` and their descendants `d`; or, for every `a ∈ A`, `D a = 0` and every sphere `u d` of
  `a` and its descendants `d` is constant (`of_notMem`).

In both cases, the fields state where the levels of `R` come from through
`SphereComponentLimits.IsLevelSourceOfMem` and `SphereComponentLimits.IsLevelSourceOfNotMem`
of `toLimits`: the tree `R` comes with points `y a` of the plane, for `a ∈ A`, that tend to `z`
and give the attachment point of `f ν a` in cylinder coordinates, shifted by `τ (ψ ν) j`
(`TrajectoryDomain.IsAttachmentLift`); with
sets `E a d` of levels of `S d` and embeddings `ιE a d : E a d ↪ R.ι` that keep the spheres
`u d` for `d` an `a ∈ A` or a descendant of one; and every level `X` of `R` is

* the image `ιT c` of a level `c` of `T`, under an embedding `ιT` that keeps the spheres
  (only if `z ∈ Z j`), or
* the image `ιE a d c` of a level `c` of `S d`, with `d` an `a ∈ A` or a descendant of one,
  or
* a constant level of a tree of rescaled differences along `id`
  (`BubbleLevelTree.IsConstRescaledLevelWithPoints`), whose points all come from one source: for
  `z ∈ Z j`, the readings of the `y a` at a level, or in a neck, of `T`
  (`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckPoint`), and otherwise the `y a`
  themselves; or, in both cases, the points of the merged tree of an `a ∈ A` from a source
  `⟨d, s⟩` (`IsMergedTreePoint`, for the trajectories `x (ψ ν)`). For readings at a level `c`
  of `T`, the constant sphere takes the value `T.sphere c (equivRealProdCLM.symm wQ)` at the
  base point `wQ` of the tree of rescaled differences, which is not a bubbling point of `c`;
  for readings in the neck above a level `n`, the value `T.sphere n ∞` and the base point
  `T.w n`, the tree of rescaled differences having among its points the centre `T.s' n` of `n`;
  in both, the placed lifts of the `y a` below which some sphere `u d` is not constant are among
  these points; when the points are the `y a` themselves, the value `v j wQ`, and the tree of
  rescaled differences then has among its points every `y a` below which some sphere `u d` is
  not constant.

The last alternative is stated in the indexing of `x ∘ ψ`; it holds along every further
subsequence too (`BubbleLevelTree.IsConstRescaledLevelWithPoints.comp_strictMono`).

The sums over these spheres of a function that vanishes on constant maps follow by
`HasSameSpheres.hasSphereSum`.

`exists_pos_forall_nonempty_sphereComponentTrees` gives one. -/
structure SphereComponentTrees {σ : JHSimplex ω n}
    {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
    {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
    (e : M → F) (δ : ℝ) (x : ℕ → Trajectory σ γx γy β) {N : ℕ}
    (c : ∀ ν, Fin N → Fin ((x ν).domain.length + 1)) (τ : ℕ → Fin N → ℝ)
    (ℓ : Fin N → SimplexFlowLine n) (Z : Fin N → Finset (ℝ × ℝ)) (v : Fin N → ℝ × ℝ → M)
    (m : Fin N → ℝ × ℝ → ℝ) (θ : orderPolytope (Fin n) → ℝ) (θ' : Fin N → ℝ) where
  /-- The subsequence. -/
  ψ : ℕ → ℕ
  /-- The limits of the sphere components along the subsequence. -/
  toLimits : SphereComponentLimits e δ (fun ν ↦ x (ψ ν)) (fun ν ↦ c (ψ ν)) (fun ν ↦ τ (ψ ν))
  /-- `ψ` is a subsequence. -/
  strictMono : StrictMono ψ
  /-- The gap of the limit of each component lies below `θ` at its point of the simplex. -/
  η_lt (a : Fin toLimits.k) : toLimits.η a < θ (toLimits.L a).b₀
  /-- The gaps of the levels lie below `θ'`. -/
  η'_lt (j : Fin N) : toLimits.η' j < θ' j
  /-- At a bubbling point of a level: the tree of the shifted cylinders there, and the tree that
  holds it with the trees of the components there, with lifts of the attachment points of the
  root components there and the source of each level of that tree. -/
  exists_of_mem (j : Fin N) (z : ℝ × ℝ) (hz : z ∈ Z j) :
    ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
        (fun ν w ↦ σ.flowLineHamiltonian ((x (ψ ν)).flowLine (c (ψ ν) j))
          (τ (ψ ν) j + w.1, w.2))
        (σ.J ((ℓ j).curve z.1)) e
        (fun ν w ↦ (x (ψ ν)).cylinderMap (c (ψ ν) j) (τ (ψ ν) j + w.1, w.2))
        (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m j z),
      T.IsBubblingTree (toLimits.η' j) (v j) ∧
      ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
      R.IsStablePseudoholomorphic (σ.J ((ℓ j).curve z.1)) U (T.sphere T.root ∞) ∧
      ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
          OnePoint.almostComplexStructure
          (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
        m j z + ∑ a ∈ rootComponentsAt toLimits.p toLimits.i toLimits.s₀ toLimits.t₀ j z,
          ∑ d with IsAncestor toLimits.p a d, (toLimits.L d).totalEnergy ∧
      HasSameSpheres U (Sum.elim T.sphere (Sigma.uncurry fun a :
          rootComponentsAt toLimits.p toLimits.i toLimits.s₀ toLimits.t₀ j z ↦
            Sigma.uncurry fun d : {d // IsAncestor toLimits.p a.val d} ↦ toLimits.u d)) ∧
      toLimits.IsLevelSourceOfMem j z T R U
  /-- At a point of a level that does not bubble: a tree that holds the trees of the components
  there, with lifts of their attachment points and the source of each of its levels, or else the
  components there leave no energy and no spheres. -/
  of_notMem (j : Fin N) (z : ℝ × ℝ) (hz : (z.1, Int.fract z.2) ∉ Z j) :
    (∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
      R.IsStablePseudoholomorphic (σ.J ((ℓ j).curve z.1)) U (v j z) ∧
      ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
          OnePoint.almostComplexStructure
          (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
        ∑ a ∈ rootComponentsAt toLimits.p toLimits.i toLimits.s₀ toLimits.t₀ j z,
          ∑ d with IsAncestor toLimits.p a d, (toLimits.L d).totalEnergy ∧
      HasSameSpheres U (Sigma.uncurry fun a :
          rootComponentsAt toLimits.p toLimits.i toLimits.s₀ toLimits.t₀ j z ↦
            Sigma.uncurry fun d : {d // IsAncestor toLimits.p a.val d} ↦ toLimits.u d) ∧
      toLimits.IsLevelSourceOfNotMem j z (v j) R U) ∨
    ∀ a ∈ rootComponentsAt toLimits.p toLimits.i toLimits.s₀ toLimits.t₀ j z,
      ∑ d with IsAncestor toLimits.p a d, (toLimits.L d).totalEnergy = 0 ∧
      ∀ d, IsAncestor toLimits.p a d → ∀ X, ∃ m, toLimits.u d X = fun _ ↦ m

namespace SphereComponentTrees

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {e : M → F} {δ : ℝ}
  {x : ℕ → Trajectory σ γx γy β} {N : ℕ} {c : ∀ ν, Fin N → Fin ((x ν).domain.length + 1)}
  {τ : ℕ → Fin N → ℝ} {ℓ : Fin N → SimplexFlowLine n} {Z : Fin N → Finset (ℝ × ℝ)}
  {v : Fin N → ℝ × ℝ → M} {m : Fin N → ℝ × ℝ → ℝ} {θ : orderPolytope (Fin n) → ℝ}
  {θ' : Fin N → ℝ}

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- The limit cylinder of a level has a limit at each of its bubbling points: the value at `∞`
of the root sphere of the tree there. -/
theorem exists_tendsto_nhdsNE (T : SphereComponentTrees e δ x c τ ℓ Z v m θ θ') {j : Fin N}
    {z : ℝ × ℝ} (hz : z ∈ Z j) : ∃ q, Tendsto (v j) (𝓝[≠] z) (𝓝 q) :=
  let ⟨S, hS, _⟩ := T.exists_of_mem j z hz
  ⟨S.sphere S.root ∞, hS.tendsto⟩

end SphereComponentTrees

/-- **The trees of the sphere components of a sequence of trajectories, along one
subsequence.** Let `σ` be a family of Floer data over the `n`-simplex for a closed two-form `ω` on
a compact boundaryless manifold, and `e : M → F` an injective `C¹` map into a normed space. There
is `δ > 0` with the following property.

Let `x ν` be stable trajectories of type `(σ, γx, γy, β)` of energy at most `E₀`, with levels
`j : Fin N`, the level `j` on the cylinder `c ν j` with the shift `τ ν j`, such that no energy is
lost between the levels (as in `exists_strictMono_parent_eq_optionMap_attachedIndex_eq`), the
points `(x ν).flowLine (c ν j) (τ ν j)` tend to `ℓ j 0`, and the shifted cylinders converge to
`v j`, locally uniformly after `e`, off the translates of a finite set `Z j ⊆ ℝ × [0, 1)`, with
masses `m j z > 0` at its points, as in
`exists_pos_forall_tendsto_sum_isAncestor_and_exists_bubbleLevelTree_or_eq_zero`. Let `θ` be a
positive function on the simplex and `θ' j` positive thresholds for the levels; `δ` does not
depend on them, nor on the sequence. Then there are a subsequence, the trees of the sphere
components along it and the trees of the levels at their points, as `SphereComponentTrees`
describes them. -/
theorem exists_pos_forall_nonempty_sphereComponentTrees
    (σ : JHSimplex ω n) (hω : ω.IsClosed) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1⦄
      ⦃γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
      ⦃β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)⦄
      ⦃E₀ : ℝ⦄ (x : ℕ → Trajectory σ γx γy β), (∀ ν, (x ν).IsStable) →
      (∀ ν, (x ν).energy ≤ E₀) → ∀ ⦃N : ℕ⦄ (c : ∀ ν, Fin N → Fin ((x ν).domain.length + 1))
      (τ : ℕ → Fin N → ℝ), (∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀,
        (x ν).energyOn (fun j ↦ {s | ∀ l, c ν l = j → R < |s - τ ν l|}) < ε) →
      ∀ ⦃ℓ : Fin N → SimplexFlowLine n⦄ ⦃Z : Fin N → Finset (ℝ × ℝ)⦄ ⦃v : Fin N → ℝ × ℝ → M⦄
        ⦃m : Fin N → ℝ × ℝ → ℝ⦄,
      (∀ j, Tendsto (fun ν ↦ (x ν).flowLine (c ν j) (τ ν j)) atTop (𝓝 (ℓ j 0))) →
      (∀ j, (Z j : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) → (∀ j s t, v j (s, t + 1) = v j (s, t)) →
      (∀ j, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j))
        (univ ×ˢ Ico 0 1)) →
      (∀ j, ∀ z ∈ Z j, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun ν ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ σ.flowLineHamiltonian ((x ν).flowLine (c ν j)) (τ ν j + w.1, w.2))
            (fun w ↦ (x ν).cylinderMap (c ν j) (τ ν j + w.1, w.2)) y) atTop
        (𝓝 (m j z + ∫ y in ball z ε \ {z},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y))) →
      (∀ j, ∀ z ∈ Z j, 0 < m j z) →
      (∀ j, TendstoLocallyUniformlyOn
        (fun ν ↦ e ∘ fun y : ℝ × ℝ ↦ (x ν).cylinderMap (c ν j) (τ ν j + y.1, y.2)) (e ∘ v j)
        atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j}) →
      ∀ ⦃θ : orderPolytope (Fin n) → ℝ⦄, (∀ b, 0 < θ b) → ∀ ⦃θ' : Fin N → ℝ⦄, (∀ j, 0 < θ' j) →
      Nonempty (SphereComponentTrees e δ x c τ ℓ Z v m θ θ') := by
  obtain ⟨δ, hδ, HL⟩ :=
    exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit σ hω he he_inj
  refine ⟨δ, hδ, fun γx γy β E₀ x hx hE N c τ hlost ℓ Z v m hℓ hZ hvper hvint hm hm₀ hw θ hθ θ'
    hθ' ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, HR⟩ :=
    exists_pos_forall_tendsto_sum_isAncestor_and_exists_bubbleLevelTree_or_eq_zero σ
      (γx := γx) (γy := γy) (β := β) he he_inj
  obtain ⟨δ₁, hδ₁, HC⟩ := exists_pos_forall_exists_strictMono_isChildPlacement σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  -- 1. The type of the components and their limits along `φ`, with gaps below half of `δ₀`, of
  -- `δ₁` and of `θ`.
  have hδθ (b) : 0 < min (min (δ₀ b) (δ₁ b)) (θ b) := lt_min (lt_min (hδ₀ b) (hδ₁ b)) (hθ b)
  obtain ⟨φ, k, p, f, i, s₀, t₀, g, -, η, hφ, hp, hlev, hg, -, hdisc, -, hL⟩ :=
    HL x hx hE c τ hlost one_pos (θ := fun b ↦ min (min (δ₀ b) (δ₁ b)) (θ b) / 2)
      fun b ↦ half_pos (hδθ b)
  choose hη _ L hLθ hL0 hL using hL
  have hLθ' (a : Fin k) (b) (h : η a ≤ min (min (δ₀ b) (δ₁ b)) (θ b) / 2) :
      η a < δ₀ b ∧ η a < δ₁ b ∧ η a < θ b := by
    have h' := h.trans_lt (half_lt_self (hδθ b))
    simp only [lt_min_iff] at h'
    exact ⟨h'.1.1, h'.1.2, h'.2⟩
  have hφ' : Tendsto φ atTop atTop := hφ.tendsto_atTop
  -- The hypotheses on the levels along `φ`.
  have hℓ' (j : Fin N) := (hℓ j).comp hφ'
  have hm' (j : Fin N) (z : ℝ × ℝ) (hz : z ∈ Z j) := (hm j z hz).mono fun _ h ↦ h.comp hφ'
  have hw' (j : Fin N) := (hw j).comp_tendsto hφ'
  -- 2. The threshold of the gaps of the trees of the limit cylinders, for `x ∘ φ`.
  obtain ⟨η₁, hη₁, HR⟩ := HR (x := fun ν ↦ x (φ ν)) (c := fun ν ↦ c (φ ν))
    (τ := fun ν ↦ τ (φ ν)) hℓ' hZ hvper hvint hm' hw'
  -- 3. The trees of the limit cylinders along `χ`, with gaps below half of `η₁` and of `θ'`.
  have hind : Topology.IsInducing e := (he.continuous.isClosedEmbedding he_inj).isInducing
  obtain ⟨χ, hχ, η', hη', hT⟩ := exists_strictMono_forall_exists_bubbleTreeSpheres_cylinderMap
    (x := fun ν ↦ x (φ ν)) (c := fun ν ↦ c (φ ν)) (τ := fun ν ↦ τ (φ ν)) he he_inj hℓ' hZ hvper
    hvint hm' hm₀ (fun j y hy ↦ hind.tendsto_nhds_iff.2 ((hw' j).tendsto_at hy))
    (θ := fun j ↦ min (η₁ j) (θ' j) / 2) fun j ↦ half_pos (lt_min (hη₁ j) (hθ' j))
  have hη'θ (j : Fin N) : η' j < η₁ j ∧ η' j < θ' j :=
    lt_min_iff.1 ((hη' j).2.trans_lt (half_lt_self (lt_min (hη₁ j) (hθ' j))))
  choose T hT using hT
  have hχ' : Tendsto χ atTop atTop := hχ.tendsto_atTop
  -- 4. Along `χ`: the tree `S a` of each limit `L a` alone, and the trees at the points of the
  -- levels, into which the trees of the components are merged.
  obtain ⟨S, u, hSu, φR, hφR, H⟩ := HR (η := η') (fun j ↦ (hη'θ j).1) hχ
    T (fun j z hz ↦ (hT j z hz).toIsBalancedStableAttached) hp
    hlev (g := fun ν a ↦ g (χ ν) a)
    (fun ν a ↦ hg (χ ν) a) (fun a ↦ (L a).compStrictMono hχ)
    (fun a ↦ by
      rw [SphereBubbleTreeLimit.compStrictMono_b₀]
      exact (hLθ' a _ (hLθ a)).1)
    (fun a ↦ by simpa using hL0 a) (fun ν a b h ↦ hdisc (χ ν) a b h)
    (fun a ↦ by
      rw [SphereBubbleTreeLimit.compStrictMono_w₀]
      exact (hL a).congr fun ν ↦ by rw [(hg ν a).1])
  -- 5. The places of the children of every component in its tree, along one further
  -- subsequence `χ₂ = φR ∘ χ₂'` of the subsequence `φR` along which the claims of
  -- `RootComponentTrees.lean` on the levels of the trees at the points hold.
  have hpb (a : Fin k) (b : {b // p b = Option.some a}) (ν : ℕ) :
      (x (φ (χ ν))).domain.parent (f (χ ν) b.val) = Option.some (f (χ ν) a) := by
    rw [hp, b.property, Option.map_some]
  obtain ⟨χ₂', hχ₂', hC⟩ := TauCeti.extraction_forall_of_finite
    (P := fun a ψ ↦ ((L a).compStrictMono hχ).IsChildPlacement (S a) (u a)
      (fun (b : {b // p b = Option.some a}) ν ↦
        (g (χ ν) a).symm ((x (φ (χ ν))).domain.flagPointToward (f (χ ν) a) (f (χ ν) b.val)))
      (fun b ↦ (L b.val).w₀ ∞) fun ν ↦ φR (ψ ν))
    (fun a ψ hψ ↦ HC (x := fun ν ↦ x (φ (χ ν))) (a := fun ν ↦ f (χ ν) a)
      (b := fun b ν ↦ f (χ ν) b.val) (fun b ν ↦ hpb a b ν) (fun ν ↦ (hg (χ ν) a).2)
      (g' := fun b ν ↦ g (χ ν) b.val) (fun b ν ↦ (hg (χ ν) b.val).1)
      (v := fun b ↦ (L b.val).w₀ ∞) (fun b ↦ by exact (hL b.val).comp hχ')
      ((L a).compStrictMono hχ)
      (by rw [SphereBubbleTreeLimit.compStrictMono_b₀]; exact (hLθ' a _ (hLθ a)).2.1)
      (by simpa using hL0 a) (hSu a)
      (fun b ↦ Eventually.of_forall fun ν ↦ (g (χ ν) a).apply_symm_apply _) (hφR.comp hψ))
    fun _ _ _ hψ' h ↦ h.comp hψ'.tendsto_atTop
  set χ₂ : ℕ → ℕ := fun ν ↦ φR (χ₂' ν)
  have hχ₂ : StrictMono χ₂ := hφR.comp hχ₂'
  have hχχ₂ : Tendsto (fun ν ↦ χ (χ₂ ν)) atTop atTop := (hχ.comp hχ₂).tendsto_atTop
  have hP (z : ℝ × ℝ) := IsConvergentRoot.comp_strictMono (c₀ := z) hχ₂
  -- The levels of the trees `S d` in a tree into which the merged trees `K a` of the root
  -- components `a` with `P a` embed, by `ιS a`: the images by `ιS a ∘ ι a d` of the levels in
  -- `E a d`, and none for the root components without `P a`.
  have hιE {B : Type} {P : B → Prop} {K : {a // P a} → Type} {Rι : Type}
      (E : {a // P a} → ∀ d, Set (S d).ι) (ι : ∀ a d, E a d ↪ K a) (ιS : ∀ a, K a ↪ Rι) :
      ∃ (E' : B → ∀ d, Set (S d).ι) (ιE : ∀ a d, E' a d ↪ Rι),
        (∀ a d (c : E' a d), ∃ (h : P a) (hc : c.val ∈ E ⟨a, h⟩ d),
          ιE a d c = ιS ⟨a, h⟩ (ι ⟨a, h⟩ d ⟨c, hc⟩)) ∧
        ∀ (a : {a // P a}) d (c : E a d), ∃ c' : E' a.val d, ιE a.val d c' = ιS a (ι a d c) :=
    ⟨fun a d ↦ {c | ∃ h : P a, c ∈ E ⟨a, h⟩ d},
      fun a d ↦ ⟨fun c ↦ ιS ⟨a, c.property.fst⟩ (ι ⟨a, c.property.fst⟩ d
        ⟨c.val, c.property.snd⟩), fun c c' hcc ↦
          Subtype.ext (Subtype.mk.inj ((ι _ d).injective ((ιS _).injective hcc)))⟩,
      fun _ _ c ↦ ⟨c.property.fst, c.property.snd, rfl⟩,
      fun a _ c ↦ ⟨⟨c.val, a.property, c.property⟩, rfl⟩⟩
  -- Everything is read along `χ₂`; the trees are pinned at `0`, which changes neither their
  -- levels nor their attachment.
  exact ⟨{
    ψ := fun ν ↦ φ (χ (χ₂ ν))
    toLimits := {
      k := k
      p := p
      f := fun ν ↦ f (χ (χ₂ ν))
      i := i
      s₀ := s₀
      t₀ := t₀
      g := fun ν a ↦ g (χ (χ₂ ν)) a
      η := η
      L := fun a ↦ ((L a).compStrictMono hχ).compStrictMono hχ₂
      S := S
      u := u
      η' := η'
      parent_eq := fun ν ↦ hp (χ (χ₂ ν))
      attachedIndex_eq := fun _ a ↦ (hlev a).1 _
      tendsto_attachmentPoint_fst := fun a ↦ (hlev a).2.1.comp hχχ₂
      tendsto_attachmentPoint_snd := fun a ↦ (hlev a).2.2.comp hχχ₂
      g_apply_infty := fun ν a ↦ (hg (χ (χ₂ ν)) a).1
      isPseudoholomorphic_g := fun ν a ↦ (hg (χ (χ₂ ν)) a).2
      η_pos := hη
      zero_notMem_atInfty_Z := fun a ↦ by simpa using hL0 a
      tendsto_sphereMap := fun a ↦ by
        rw [SphereBubbleTreeLimit.compStrictMono_w₀, SphereBubbleTreeLimit.compStrictMono_w₀]
        exact (hL a).comp hχχ₂
      isBubbleLevelTreeOf := fun a ↦ (hSu a).compStrictMono hχ₂
      isChildPlacement := fun a ↦ by
        simpa only [SphereBubbleTreeLimit.compStrictMono_w₀] using (hC a).compStrictMono hχ₂
      η'_pos := fun j ↦ (hη' j).1
      tendsto_sum := fun j z ↦ by
        simpa only [SphereBubbleTreeLimit.compStrictMono_totalEnergy, Function.comp_def]
          using (H j z).1.comp hχ₂.tendsto_atTop }
    strictMono := hφ.comp (hχ.comp hχ₂)
    η_lt := fun a ↦ by
      rw [SphereBubbleTreeLimit.compStrictMono_b₀, SphereBubbleTreeLimit.compStrictMono_b₀]
      exact (hLθ' a _ (hLθ a)).2.2
    η'_lt := fun j ↦ (hη'θ j).2
    -- The trees read along `χ₂` have the same levels and spheres, by definition: their types of
    -- levels are those of the `T j z hz`, which no rewriting can change, so `hUW` and `hιT` are
    -- used as they are. The claims on the levels hold along `φR`, so along `χ₂ = φR ∘ χ₂'`; they
    -- are read in the indexing of `χ₂`, with the sources read along `χ₂`
    -- (`isConstRescaledLevelWithPoints_reindex_sumElim_isMergedTreePoint`).
    exists_of_mem := fun j z hz ↦ by
      obtain ⟨R, U, hU, hUE, hUW, y, hy, ιT, hιT, _, _, _, E, ι, ιS, -, hPc, hι, hX⟩ :=
        (H j z).2.1 hz
      obtain ⟨E', ιE, hιE₁, hιE₂⟩ := hιE E ι ιS
      refine ⟨(T j z hz).compStrictMono hχ₂ (hP z),
        ((T j z hz).isBubblingTree_compStrictMono_iff hχ₂ (hP z)).2 (hT j z hz), R.recenter 0, U,
        by simpa only [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_sphere,
            SmoothTwoForm.BubbleTreeSpheres.compStrictMono_toBubbleTreeLevels,
            SmoothTwoForm.BubbleTreeLevels.compStrictMono_toBubbleLevelTree]
          using (BubbleLevelTree.isStablePseudoholomorphic_recenter_iff 0).2 hU,
        by simpa only [SphereBubbleTreeLimit.compStrictMono_totalEnergy] using hUE, hUW,
        (SphereComponentLimits.isLevelSourceOfMem_def ..).2
          ⟨fun a ν ↦ y a (χ (χ₂ ν)), fun a ↦ (hy a).comp_strictMono (hχ.comp hχ₂),
            ιT, hιT, E', ιE, fun a d had c ↦ ?_, fun X ↦ ?_⟩⟩
      · obtain ⟨h, hc, hcE⟩ := hιE₁ a d c
        rw [hcE]
        exact hι ⟨a, h⟩ d had ⟨c, hc⟩
      rcases hX X with h | ⟨a, d, had, c, rfl⟩ | h
      · exact .inl h
      · obtain ⟨c', hc'⟩ := hιE₂ a d c
        exact .inr (.inl ⟨a.val, d, had, c', hc'⟩)
      · exact .inr (.inr ((BubbleLevelTree.isConstRescaledLevelWithPoints_recenter_iff 0).2
          (isConstRescaledLevelWithPoints_reindex_sumElim_isMergedTreePoint h hχ₂' hχ₂ rfl
            (fun _ _ hw ↦ (hw.comp_tendsto hχ₂'.tendsto_atTop).compStrictMono hχ₂ (hP z))
            Subtype.val (fun _ ↦ rfl) (Sum.forall.2
              ⟨fun _ _ _ ↦ (isLevelOrNeckValue_compStrictMono_iff ..).2, fun _ _ _ _ ↦ trivial⟩)
            (Sum.forall.2 ⟨fun _ _ hZ ↦ ((hZ.comp_strictMono hχ₂').mono fun a ha ↦ by
              obtain ⟨d, had, c, hc⟩ := ha; exact by_contra fun hPa ↦ (hPc a hPa d had c).elim hc)
              |>.compStrictMono hχ₂ (hP z), fun _ _ _ ↦ trivial⟩))))
    of_notMem := fun j z hz ↦ ((H j z).2.2 hz).imp
      (fun ⟨R, U, hU, hUE, hUW, y, hy, _, _, _, E, ι, ιS, _, hPc, hι, hX⟩ ↦
        let ⟨E', ιE, hιE₁, hιE₂⟩ := hιE E ι ιS
        ⟨R.recenter 0, U,
        (BubbleLevelTree.isStablePseudoholomorphic_recenter_iff 0).2 hU,
        by simpa only [SphereBubbleTreeLimit.compStrictMono_totalEnergy] using hUE, hUW,
        (SphereComponentLimits.isLevelSourceOfNotMem_def ..).2
          ⟨fun a ν ↦ y a (χ (χ₂ ν)), fun a ↦ (hy a).comp_strictMono (hχ.comp hχ₂),
          E', ιE, fun a d had c ↦ by
            obtain ⟨h, hc, hcE⟩ := hιE₁ a d c
            rw [hcE]
            exact hι ⟨a, h⟩ d had ⟨c, hc⟩,
          fun X ↦ by
            rcases hX X with ⟨a, d, had, c, rfl⟩ | h
            · obtain ⟨c', hc'⟩ := hιE₂ a d c
              exact .inl ⟨a.val, d, had, c', hc'⟩
            · refine .inr ((BubbleLevelTree.isConstRescaledLevelWithPoints_recenter_iff 0).2
                (isConstRescaledLevelWithPoints_reindex_sumElim_isMergedTreePoint h hχ₂' hχ₂ rfl
                  ?_ Subtype.val (fun _ ↦ rfl)
                  (Sum.forall.2 ⟨fun _ _ _ hV ↦ hV, fun _ _ _ _ ↦ trivial⟩)
                  (Sum.forall.2 ⟨fun _ W hW a ha ↦ ?_, fun _ _ _ ↦ trivial⟩)))
              · rintro _ _ ⟨a, -, rfl⟩
                exact ⟨a, rfl⟩
              -- `P a` holds, as the spheres below a root without `P` are constant.
              obtain ⟨d, had, c, hc⟩ := ha
              exact ⟨_, hW a (by_contra fun hPa ↦ (hPc a hPa d had c).elim hc), rfl⟩⟩⟩)
      fun h ↦ by
        simpa only [SphereBubbleTreeLimit.compStrictMono_totalEnergy] using h }⟩

end SymplecticGeometry.Floer.Trajectory

end
