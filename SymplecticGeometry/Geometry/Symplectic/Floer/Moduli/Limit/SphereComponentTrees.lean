/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingPointTree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Levels
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Forest
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.ChildPlacement
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum
import SymplecticGeometry.Combinatorics.ParentForest
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootComponentTrees
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentLimits
import SymplecticGeometry.Topology.Instances.AddCircle.Lift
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
  (`Trajectory.IsMergedTreePoint`). Such a level stays one along every further subsequence
  (`BubbleLevelTree.IsConstRescaledLevel.comp_strictMono`).

The bounds by `θ` and `θ'` let the class results be applied to these limits. With the threshold
of `Trajectory.exists_pos_forall_eventually_sphericalClass_sphereMap_eq_sum`
(`Limit/SphereBubbleTree/Class.lean`) as `θ`, that theorem applies to each `L a` and its tree;
with the threshold of
`Trajectory.exists_pos_forall_eventually_coe_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass`
(`Limit/ChainClass.lean`) as every `θ' j`, the trees `T` are balanced as that theorem asks.

The trees are pinned at `0` (`SymplecticGeometry.Floer.BubbleLevelTree.recenter`), the form in
which a `SymplecticGeometry.Floer.BubblingLimit` holds them at its points of attachment.

## How the limit holds the components

Nothing is attached to the limit cylinder, or to a limit sphere, at a point where several
components or bubbles meet: the trees meeting there are merged, as in the proof of Theorem 5.3.1
of McDuff and Salamon. A child whose attachment point tends to a bubbling point of its parent
becomes a level, or lies in a neck, of the tree at that bubbling point; several children whose
attachment points tend to one point that does not bubble hang under a tree of constant levels,
the tree of rescaled differences of their attachment points. At a bubbling point of a limit
cylinder, the trees of the root components that fall there are hung on the levels and in the
necks of the tree of the cylinder there; at a point that does not bubble, if there are several of
them, they are put in place of the leaves of the tree of rescaled differences of their attachment
points (`Limit/RootTreeJoin.lean`). A component
whose limit energy, with that of its descendants, is `0` leaves no tree. All this is done in
`Limit/RootComponentTrees.lean`
(`Trajectory.exists_pos_forall_tendsto_sum_isAncestor_and_exists_bubbleLevelTree_or_eq_zero`)
and the files it builds on; see its module docstring.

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
   indexing of `x ∘ ψ` by `BubbleLevelTree.IsConstRescaledLevel.reindex`, with their sources
   read along `χ₂` by `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckPoint.compStrictMono`
   and `Trajectory.IsMergedTreePoint.compStrictMono`.

## Main definitions

* `Trajectory.SphereComponentLimits`: the forest of the sphere components of a sequence of
  trajectories, their levels, attachment limits, limits and trees of spheres with the places of
  the children in them, and the gaps of the levels, with the convergence of the energies at each
  point of a level; the part of the data above that does not involve the subsequence, the limits
  of the levels or the bounds.
* `Trajectory.SphereComponentLimits.IsLevelSourceOfMem`,
  `Trajectory.SphereComponentLimits.IsLevelSourceOfNotMem`: where each level of a tree at a
  bubbling point, or at a point that does not bubble, comes from; they are carried along
  bijective maps of levels (`map_isLevelMap`) and along subsequences (`compStrictMono`).
* `Trajectory.SphereComponentTrees`: the data above along one subsequence, with its properties as
  named fields; its field `toLimits` is a `Trajectory.SphereComponentLimits`.

## Main results

* `Trajectory.SphereComponentLimits.le_sum_totalEnergy`: on stable trajectories, the total
  energies of the limits of the root components at the point of a root, with their descendants,
  add up to at least the energy quantum of spheres.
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
`s₀ a = z.1` and `t₀ a = z.2` of the energies of `f ν a` and its descendants tends to the sum of
the total energies of the limits of the same components (`tendsto_sum`).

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
    Tendsto (fun ν ↦ ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
        ∑ d with IsAncestor p a d, (y ν).sphereEnergy (f ν d).property) atTop
      (𝓝 (∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
        ∑ d with IsAncestor p a d, (L d).totalEnergy))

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
coordinates, shifted by `τ ν (i a)`. -/
theorem exists_lift_attachmentPoint (h : SphereComponentLimits e δ y c τ) (a : Fin h.k)
    {z : ℝ × ℝ} (hs : h.s₀ a = z.1) (ht : h.t₀ a = z.2) :
    ∃ Y : ℕ → ℝ × ℝ, (∀ ν, OnePoint.cylinderCoord ((y ν).domain.attachmentPoint (h.f ν a)) =
      (τ ν (h.i a) + (Y ν).1, ((Y ν).2 : AddCircle (1 : ℝ)))) ∧ Tendsto Y atTop (𝓝 z) :=
  AddCircle.exists_eq_add_coe_tendsto_of_tendsto (hs ▸ h.tendsto_attachmentPoint_fst a)
    (ht ▸ h.tendsto_attachmentPoint_snd a)

open Classical in
/-- **The limit energy at the point of a root is at least the quantum.** Let every `y ν` be
stable, and let every nonconstant pseudoholomorphic sphere for the almost complex structures of
`σ` have energy at least `ħ`. For a root `a` of the forest `p` and a representative `t` of its
limit coordinate `t₀ a`, the total energies of the limits of the root components on the level of
`a` at `(s₀ a, t)`, with their descendants, add up to at least `ħ`. The argument is that of
`Trajectory.IsStable.le_energyOn`, carried to the limit. -/
theorem le_sum_totalEnergy (h : SphereComponentLimits e δ y c τ) (hy : ∀ ν, (y ν).IsStable)
    {ħ : ℝ} (hħ : σ.IsSphereEnergyQuantum ħ) {a : Fin h.k} (ha : h.p a = none) {t : ℝ}
    (ht : (t : AddCircle (1 : ℝ)) = h.t₀ a) :
    ħ ≤ ∑ a' with h.p a' = none ∧ h.i a' = h.i a ∧ h.s₀ a' = h.s₀ a ∧ h.t₀ a' = t,
      ∑ d with IsAncestor h.p a' d, (h.L d).totalEnergy := by
  obtain ⟨w, haw, hw⟩ := exists_isAncestor_forall_parent_ne h.wellFounded_p a
  refine ge_of_tendsto' (h.tendsto_sum (h.i a) (h.s₀ a, t)) fun ν ↦ ?_
  have hnn (d : Fin h.k) : 0 ≤ (y ν).sphereEnergy (h.f ν d).property :=
    (y ν).sphereEnergy_nonneg _
  -- The leaf `w` below `a` numbers a leaf of `y ν`, which carries the quantum.
  calc ħ ≤ (y ν).sphereEnergy (h.f ν w).property :=
        (hy ν).le_sphereEnergy_of_forall_parent_ne hħ (h.parent_ne_of_forall_p_ne hw ν)
    _ ≤ ∑ d with IsAncestor h.p a d, (y ν).sphereEnergy (h.f ν d).property :=
        Finset.single_le_sum (fun d _ ↦ hnn d) (by simpa using haw)
    _ ≤ _ := Finset.single_le_sum (f := fun a' ↦ ∑ d with IsAncestor h.p a' d,
          (y ν).sphereEnergy (h.f ν d).property) (fun _ _ ↦ Finset.sum_nonneg fun d _ ↦ hnn d)
        (by simpa using ⟨ha, ht.symm⟩)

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

/-! ### Where the levels of a tree at a point of a level come from -/

section LevelSource

variable {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {u : ℕ → ℝ × ℝ → M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ}
  {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ}

/-- **Where the levels of a tree at a bubbling point come from.** Let `T` be a tree of spheres of
the shifted cylinders of the level `j` at a bubbling point `z`, and `R` a tree with spheres `U`.
The predicate says that there are lifts `Y a` to the plane, tending to `z`, of the shifted points
of attachment of the root components `a` attached at `z` on the level `j`; an embedding `ιT` of
the levels of `T` into those of `R` that keeps the spheres; and embeddings `ιE a d` of sets of
levels of the trees `S d` into those of `R` that keep the spheres `u d` for `d` a descendant of
`a`; such that every level of `R` is a level `ιT c`, a level `ιE a d c` with `d` a descendant of
`a`, or a constant level of a tree of rescaled differences along the whole sequence
(`BubbleLevelTree.IsConstRescaledLevel`) whose points all come from one source: the readings of
the `Y a` at a level or in a neck of `T`
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckPoint`), or the points of the merged tree
of one of the `a` (`Trajectory.IsMergedTreePoint`).

`Trajectory.SphereComponentTrees.exists_of_mem` states this property in full. -/
def IsLevelSourceOfMem (j : Fin N) (z : ℝ × ℝ)
    (T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (R : BubbleLevelTree 0)
    (U : R.ι → OnePoint ℂ → M) : Prop :=
  ∃ Y : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2} → ℕ → ℝ × ℝ,
      (∀ a, Tendsto (Y a) atTop (𝓝 z) ∧ ∀ ν, OnePoint.cylinderCoord
        ((y ν).domain.attachmentPoint (h.f ν a)) =
          (τ ν j + (Y a ν).1, ((Y a ν).2 : AddCircle (1 : ℝ)))) ∧
    ∃ ιT : T.ι ↪ R.ι, (∀ c, U (ιT c) = T.sphere c) ∧
    ∃ (E : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2} →
        ∀ d, Set (h.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
      (∀ a d, IsAncestor h.p a.val d → ∀ c, U (ιE a d c) = h.u d c) ∧
    ∀ X, (∃ c, ιT c = X) ∨
      (∃ (a : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2}) (d : Fin h.k),
        IsAncestor h.p a.val d ∧ ∃ c, ιE a d c = X) ∨
      R.IsConstRescaledLevel U id (Sum.elim (T.IsLevelOrNeckPoint Y)
        fun s : Σ _ : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2},
            Σ d, Option (h.S d).ι ↦
          IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val s.2) X

theorem isLevelSourceOfMem_def (j : Fin N) (z : ℝ × ℝ)
    (T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (R : BubbleLevelTree 0)
    (U : R.ι → OnePoint ℂ → M) :
    h.IsLevelSourceOfMem j z T R U ↔
    ∃ Y : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2} → ℕ → ℝ × ℝ,
        (∀ a, Tendsto (Y a) atTop (𝓝 z) ∧ ∀ ν, OnePoint.cylinderCoord
          ((y ν).domain.attachmentPoint (h.f ν a)) =
            (τ ν j + (Y a ν).1, ((Y a ν).2 : AddCircle (1 : ℝ)))) ∧
      ∃ ιT : T.ι ↪ R.ι, (∀ c, U (ιT c) = T.sphere c) ∧
      ∃ (E : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2} →
          ∀ d, Set (h.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
        (∀ a d, IsAncestor h.p a.val d → ∀ c, U (ιE a d c) = h.u d c) ∧
      ∀ X, (∃ c, ιT c = X) ∨
        (∃ (a : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2}) (d : Fin h.k),
          IsAncestor h.p a.val d ∧ ∃ c, ιE a d c = X) ∨
        R.IsConstRescaledLevel U id (Sum.elim (T.IsLevelOrNeckPoint Y)
          fun s : Σ _ : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2},
              Σ d, Option (h.S d).ι ↦
            IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val s.2) X :=
  Iff.rfl

/-- **Where the levels of a tree at a point that does not bubble come from.** Let `R` be a tree
with spheres `U`. The predicate says that there are lifts `Y a` to the plane, tending to `z`, of
the shifted points of attachment of the root components `a` attached at `z` on the level `j`, and
embeddings `ιE a d` of sets of levels of the trees `S d` into those of `R` that keep the spheres
`u d` for `d` a descendant of `a`, such that every level of `R` is a level `ιE a d c` with `d` a
descendant of `a`, or a constant level of a tree of rescaled differences along the whole sequence
(`BubbleLevelTree.IsConstRescaledLevel`) whose points all come from one source: the `Y a`
themselves, or the points of the merged tree of one of the `a` (`Trajectory.IsMergedTreePoint`).

`Trajectory.SphereComponentTrees.of_notMem` states this property in full. -/
def IsLevelSourceOfNotMem (j : Fin N) (z : ℝ × ℝ) (R : BubbleLevelTree 0)
    (U : R.ι → OnePoint ℂ → M) : Prop :=
  ∃ Y : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2} → ℕ → ℝ × ℝ,
      (∀ a, Tendsto (Y a) atTop (𝓝 z) ∧ ∀ ν, OnePoint.cylinderCoord
        ((y ν).domain.attachmentPoint (h.f ν a)) =
          (τ ν j + (Y a ν).1, ((Y a ν).2 : AddCircle (1 : ℝ)))) ∧
    ∃ (E : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2} →
        ∀ d, Set (h.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
      (∀ a d, IsAncestor h.p a.val d → ∀ c, U (ιE a d c) = h.u d c) ∧
    ∀ X, (∃ (a : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2}) (d : Fin h.k),
        IsAncestor h.p a.val d ∧ ∃ c, ιE a d c = X) ∨
      R.IsConstRescaledLevel U id (Sum.elim (fun (_ : Unit) w ↦ ∃ a, w = Y a)
        fun s : Σ _ : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2},
            Σ d, Option (h.S d).ι ↦
          IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val s.2) X

theorem isLevelSourceOfNotMem_def (j : Fin N) (z : ℝ × ℝ) (R : BubbleLevelTree 0)
    (U : R.ι → OnePoint ℂ → M) :
    h.IsLevelSourceOfNotMem j z R U ↔
    ∃ Y : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2} → ℕ → ℝ × ℝ,
        (∀ a, Tendsto (Y a) atTop (𝓝 z) ∧ ∀ ν, OnePoint.cylinderCoord
          ((y ν).domain.attachmentPoint (h.f ν a)) =
            (τ ν j + (Y a ν).1, ((Y a ν).2 : AddCircle (1 : ℝ)))) ∧
      ∃ (E : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2} →
          ∀ d, Set (h.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
        (∀ a d, IsAncestor h.p a.val d → ∀ c, U (ιE a d c) = h.u d c) ∧
      ∀ X, (∃ (a : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2}) (d : Fin h.k),
          IsAncestor h.p a.val d ∧ ∃ c, ιE a d c = X) ∨
        R.IsConstRescaledLevel U id (Sum.elim (fun (_ : Unit) w ↦ ∃ a, w = Y a)
          fun s : Σ _ : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2},
              Σ d, Option (h.S d).ι ↦
            IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val s.2) X :=
  Iff.rfl

variable {h} {j : Fin N} {z : ℝ × ℝ}

/-- **A constant level with points of merged trees, along a subsequence.** Let a level `X` of a
tree `R` be a constant level of a tree of rescaled differences along the whole sequence whose
points come from sources `A`, or from the merged tree of a root component attached at `z` on the
level `j`. If the source `A' s` allows the points `w ∘ χ` for the points `w` that `A s` allows,
then `X` is such a level for the sources `A'` and the merged trees of the data read along the
strictly increasing `χ`. -/
theorem isConstRescaledLevel_compStrictMono {σ' : Type*} {A A' : σ' → (ℕ → ℝ × ℝ) → Prop}
    (hA : ∀ s w, A s w → A' s fun ν ↦ w (χ ν)) {R : BubbleLevelTree 0}
    {U : R.ι → OnePoint ℂ → M} {X : R.ι}
    (hX : R.IsConstRescaledLevel U id (Sum.elim A
      fun s : Σ _ : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2},
          Σ d, Option (h.S d).ι ↦
        IsMergedTreePoint y h.p (fun ν ↦ h.f ν) h.g h.L h.S h.u s.1.val s.2) X) :
    R.IsConstRescaledLevel U id (Sum.elim A'
      fun s : Σ _ : {a // h.p a = none ∧ h.i a = j ∧ h.s₀ a = z.1 ∧ h.t₀ a = z.2},
          Σ d, Option (h.S d).ι ↦
        IsMergedTreePoint (fun ν ↦ y (χ ν)) h.p (fun ν ↦ h.f (χ ν)) (fun ν ↦ h.g (χ ν))
          (fun a ↦ (h.L a).compStrictMono hχ) h.S h.u s.1.val s.2) X := by
  -- The level holds along `χ`; it is read in the indexing of `χ`, with the sources read along
  -- `χ`.
  refine (hX.comp_strictMono hχ).reindex (χ := χ) (φ := id) id fun s w hw ↦ ?_
  rcases s with s | s
  · exact hA s w hw
  · exact hw.compStrictMono hχ

/-- **Along a subsequence.** Where the levels of a tree at a bubbling point come from holds for
the data and the tree of the shifted cylinders read along a strictly increasing `χ`. -/
theorem IsLevelSourceOfMem.compStrictMono
    {T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m} {R : BubbleLevelTree 0}
    {U : R.ι → OnePoint ℂ → M} (hR : h.IsLevelSourceOfMem j z T R U)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w) :
    (h.compStrictMono hχ).IsLevelSourceOfMem j z (T.compStrictMono hχ hP) R U := by
  obtain ⟨Y, hY, ιT, hιT, E, ιE, hιE, hX⟩ := (isLevelSourceOfMem_def ..).1 hR
  refine (isLevelSourceOfMem_def ..).2
    ⟨fun a ν ↦ Y a (χ ν), fun a ↦ ⟨(hY a).1.comp hχ.tendsto_atTop, fun ν ↦ (hY a).2 _⟩, ιT, hιT,
      E, ιE, hιE, fun X ↦ ?_⟩
  rcases hX X with h₁ | h₂ | h₃
  · exact .inl h₁
  · exact .inr (.inl h₂)
  · exact .inr (.inr (isConstRescaledLevel_compStrictMono hχ
      (fun _ _ hw ↦ hw.compStrictMono hχ hP) h₃))

/-- **Along a subsequence.** Where the levels of a tree at a point that does not bubble come from
holds for the data read along a strictly increasing `χ`. -/
theorem IsLevelSourceOfNotMem.compStrictMono {R : BubbleLevelTree 0} {U : R.ι → OnePoint ℂ → M}
    (hR : h.IsLevelSourceOfNotMem j z R U) :
    (h.compStrictMono hχ).IsLevelSourceOfNotMem j z R U := by
  obtain ⟨Y, hY, E, ιE, hιE, hX⟩ := (isLevelSourceOfNotMem_def ..).1 hR
  refine (isLevelSourceOfNotMem_def ..).2
    ⟨fun a ν ↦ Y a (χ ν), fun a ↦ ⟨(hY a).1.comp hχ.tendsto_atTop, fun ν ↦ (hY a).2 _⟩, E, ιE,
      hιE, fun X ↦ (hX X).imp id fun h₂ ↦ isConstRescaledLevel_compStrictMono hχ ?_ h₂⟩
  rintro _ _ ⟨a, rfl⟩
  exact ⟨a, rfl⟩

/-- **Along a bijective map of levels.** Where the levels of a tree `R` at a bubbling point come
from holds for a tree `R'` whose levels a bijective map `φ` that keeps bubbling points, parents and
spheres (`BubbleLevelTree.IsLevelMap`) matches with those of `R`. -/
theorem IsLevelSourceOfMem.map_isLevelMap
    {T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m} {R R' : BubbleLevelTree 0}
    {U : R.ι → OnePoint ℂ → M} {U' : R'.ι → OnePoint ℂ → M} (hR : h.IsLevelSourceOfMem j z T R U)
    {φ : R.ι → R'.ι} (hφ : R'.IsLevelMap U' R U φ) (hφb : Bijective φ) :
    h.IsLevelSourceOfMem j z T R' U' := by
  obtain ⟨Y, hY, ιT, hιT, E, ιE, hιE, hX⟩ := (isLevelSourceOfMem_def ..).1 hR
  let ι : R.ι ↪ R'.ι := ⟨φ, hφb.1⟩
  refine (isLevelSourceOfMem_def ..).2 ⟨Y, hY, ιT.trans ι, fun c ↦ (hφ.sphere_eq _).trans (hιT c),
    E, fun a d ↦ (ιE a d).trans ι, fun a d had c ↦ (hφ.sphere_eq _).trans (hιE a d had c),
    fun X ↦ ?_⟩
  obtain ⟨X, rfl⟩ := hφb.2 X
  rcases hX X with ⟨c, rfl⟩ | ⟨a, d, had, c, rfl⟩ | h₃
  · exact .inl ⟨c, rfl⟩
  · exact .inr (.inl ⟨a, d, had, c, rfl⟩)
  · exact .inr (.inr (BubbleLevelTree.IsConstRescaledLevel.map_isLevelMap (ι := ι) hφ h₃))

/-- **Along a bijective map of levels.** Where the levels of a tree `R` at a point that does not
bubble come from holds for a tree `R'` whose levels a bijective map `φ` that keeps bubbling points,
parents and spheres (`BubbleLevelTree.IsLevelMap`) matches with those of `R`. -/
theorem IsLevelSourceOfNotMem.map_isLevelMap {R R' : BubbleLevelTree 0}
    {U : R.ι → OnePoint ℂ → M} {U' : R'.ι → OnePoint ℂ → M} (hR : h.IsLevelSourceOfNotMem j z R U)
    {φ : R.ι → R'.ι} (hφ : R'.IsLevelMap U' R U φ) (hφb : Bijective φ) :
    h.IsLevelSourceOfNotMem j z R' U' := by
  obtain ⟨Y, hY, E, ιE, hιE, hX⟩ := (isLevelSourceOfNotMem_def ..).1 hR
  let ι : R.ι ↪ R'.ι := ⟨φ, hφb.1⟩
  refine (isLevelSourceOfNotMem_def ..).2 ⟨Y, hY, E, fun a d ↦ (ιE a d).trans ι,
    fun a d had c ↦ (hφ.sphere_eq _).trans (hιE a d had c), fun X ↦ ?_⟩
  obtain ⟨X, rfl⟩ := hφb.2 X
  rcases hX X with ⟨a, d, had, c, rfl⟩ | h₂
  · exact .inl ⟨a, d, had, c, rfl⟩
  · exact .inr (BubbleLevelTree.IsConstRescaledLevel.map_isLevelMap (ι := ι) hφ h₂)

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
for the set of root components `a` with `i a = j`, `s₀ a = z.1` and `t₀ a` the class of `z.2`,
and `D a` for the sum, over `a` and its descendants `d`, of the total energies of the `L d`:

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

In both cases, the tree `R` comes with points `y a` of the plane, for `a ∈ A`, that tend to `z`
and give the attachment point of `f ν a` in cylinder coordinates, shifted by `τ (ψ ν) j`; with
sets `E a d` of levels of `S d` and embeddings `ιE a d : E a d ↪ R.ι` that keep the spheres
`u d` for `d` an `a ∈ A` or a descendant of one; and every level `X` of `R` is

* the image `ιT c` of a level `c` of `T`, under an embedding `ιT` that keeps the spheres
  (only if `z ∈ Z j`), or
* the image `ιE a d c` of a level `c` of `S d`, with `d` an `a ∈ A` or a descendant of one,
  or
* a constant level of a tree of rescaled differences along `id`
  (`BubbleLevelTree.IsConstRescaledLevel`), whose points all come from one source: for
  `z ∈ Z j`, the readings of the `y a` at a level, or in a neck, of `T`
  (`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckPoint`), and otherwise the `y a`
  themselves; or, in both cases, the points of the merged tree of an `a ∈ A` from a source
  `⟨d, s⟩` (`IsMergedTreePoint`, for the trajectories `x (ψ ν)`).

The last alternative is stated in the indexing of `x ∘ ψ`; it holds along every further
subsequence too (`BubbleLevelTree.IsConstRescaledLevel.comp_strictMono`).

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
        m j z + ∑ a with toLimits.p a = none ∧ toLimits.i a = j ∧ toLimits.s₀ a = z.1 ∧
            toLimits.t₀ a = z.2, ∑ d with IsAncestor toLimits.p a d, (toLimits.L d).totalEnergy ∧
      HasSameSpheres U (Sum.elim T.sphere (Sigma.uncurry fun a : {a // toLimits.p a = none ∧
          toLimits.i a = j ∧ toLimits.s₀ a = z.1 ∧ toLimits.t₀ a = z.2} ↦
            Sigma.uncurry fun d : {d // IsAncestor toLimits.p a.val d} ↦ toLimits.u d)) ∧
      ∃ y : {a // toLimits.p a = none ∧ toLimits.i a = j ∧ toLimits.s₀ a = z.1 ∧
          toLimits.t₀ a = z.2} → ℕ → ℝ × ℝ,
        (∀ a, Tendsto (y a) atTop (𝓝 z) ∧ ∀ ν, OnePoint.cylinderCoord
          ((x (ψ ν)).domain.attachmentPoint (toLimits.f ν a)) =
            (τ (ψ ν) j + (y a ν).1, ((y a ν).2 : AddCircle (1 : ℝ)))) ∧
      ∃ ιT : T.ι ↪ R.ι, (∀ c, U (ιT c) = T.sphere c) ∧
      ∃ (E : {a // toLimits.p a = none ∧ toLimits.i a = j ∧ toLimits.s₀ a = z.1 ∧
          toLimits.t₀ a = z.2} → ∀ d, Set (toLimits.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
        (∀ a d, IsAncestor toLimits.p a.val d → ∀ c, U (ιE a d c) = toLimits.u d c) ∧
      ∀ X, (∃ c, ιT c = X) ∨
        (∃ (a : {a // toLimits.p a = none ∧ toLimits.i a = j ∧ toLimits.s₀ a = z.1 ∧
            toLimits.t₀ a = z.2}) (d : Fin toLimits.k), IsAncestor toLimits.p a.val d ∧
          ∃ c, ιE a d c = X) ∨
        R.IsConstRescaledLevel U id (Sum.elim (T.IsLevelOrNeckPoint y)
          fun s : Σ _ : {a // toLimits.p a = none ∧ toLimits.i a = j ∧ toLimits.s₀ a = z.1 ∧
              toLimits.t₀ a = z.2}, Σ d, Option (toLimits.S d).ι ↦
            IsMergedTreePoint (fun ν ↦ x (ψ ν)) toLimits.p (fun ν ↦ toLimits.f ν) toLimits.g
              toLimits.L toLimits.S toLimits.u s.1.val s.2) X
  /-- At a point of a level that does not bubble: a tree that holds the trees of the components
  there, with lifts of their attachment points and the source of each of its levels, or else the
  components there leave no energy and no spheres. -/
  of_notMem (j : Fin N) (z : ℝ × ℝ) (hz : (z.1, Int.fract z.2) ∉ Z j) :
    (∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
      R.IsStablePseudoholomorphic (σ.J ((ℓ j).curve z.1)) U (v j z) ∧
      ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
          OnePoint.almostComplexStructure
          (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
        ∑ a with toLimits.p a = none ∧ toLimits.i a = j ∧ toLimits.s₀ a = z.1 ∧
          toLimits.t₀ a = z.2, ∑ d with IsAncestor toLimits.p a d, (toLimits.L d).totalEnergy ∧
      HasSameSpheres U (Sigma.uncurry fun a : {a // toLimits.p a = none ∧
          toLimits.i a = j ∧ toLimits.s₀ a = z.1 ∧ toLimits.t₀ a = z.2} ↦
            Sigma.uncurry fun d : {d // IsAncestor toLimits.p a.val d} ↦ toLimits.u d) ∧
      ∃ y : {a // toLimits.p a = none ∧ toLimits.i a = j ∧ toLimits.s₀ a = z.1 ∧
          toLimits.t₀ a = z.2} → ℕ → ℝ × ℝ,
        (∀ a, Tendsto (y a) atTop (𝓝 z) ∧ ∀ ν, OnePoint.cylinderCoord
          ((x (ψ ν)).domain.attachmentPoint (toLimits.f ν a)) =
            (τ (ψ ν) j + (y a ν).1, ((y a ν).2 : AddCircle (1 : ℝ)))) ∧
      ∃ (E : {a // toLimits.p a = none ∧ toLimits.i a = j ∧ toLimits.s₀ a = z.1 ∧
          toLimits.t₀ a = z.2} → ∀ d, Set (toLimits.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
        (∀ a d, IsAncestor toLimits.p a.val d → ∀ c, U (ιE a d c) = toLimits.u d c) ∧
      ∀ X, (∃ (a : {a // toLimits.p a = none ∧ toLimits.i a = j ∧ toLimits.s₀ a = z.1 ∧
            toLimits.t₀ a = z.2}) (d : Fin toLimits.k), IsAncestor toLimits.p a.val d ∧
          ∃ c, ιE a d c = X) ∨
        R.IsConstRescaledLevel U id (Sum.elim (fun (_ : Unit) w ↦ ∃ a, w = y a)
          fun s : Σ _ : {a // toLimits.p a = none ∧ toLimits.i a = j ∧ toLimits.s₀ a = z.1 ∧
              toLimits.t₀ a = z.2}, Σ d, Option (toLimits.S d).ι ↦
            IsMergedTreePoint (fun ν ↦ x (ψ ν)) toLimits.p (fun ν ↦ toLimits.f ν) toLimits.g
              toLimits.L toLimits.S toLimits.u s.1.val s.2) X) ∨
    ∀ a, toLimits.p a = none → toLimits.i a = j → toLimits.s₀ a = z.1 →
      toLimits.t₀ a = z.2 →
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
  obtain ⟨φ, k, p, f, i, s₀, t₀, g, -, η, hφ, hp, hlev, hg, -, hL⟩ :=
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
    (fun a ↦ by simpa using hL0 a)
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
  -- The root components at a point, as the subtypes of the structure.
  replace H (j z) :=
    Eq.mp (by rw [funext fun a ↦ propext (mem_rootComponentsAt (a := a) (j := j) (z := z))]) (H j z)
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
        simpa only [SphereBubbleTreeLimit.compStrictMono_totalEnergy, Function.comp_def,
          rootComponentsAt_def] using (H j z).1.comp hχ₂.tendsto_atTop }
    strictMono := hφ.comp (hχ.comp hχ₂)
    η_lt := fun a ↦ by
      rw [SphereBubbleTreeLimit.compStrictMono_b₀, SphereBubbleTreeLimit.compStrictMono_b₀]
      exact (hLθ' a _ (hLθ a)).2.2
    η'_lt := fun j ↦ (hη'θ j).2
    -- The trees read along `χ₂` have the same levels and spheres, by definition: their types of
    -- levels are those of the `T j z hz`, which no rewriting can change, so `hUW` and `hιT` are
    -- used as they are. The claims on the levels hold along `φR`, so along `χ₂ = φR ∘ χ₂'`; they
    -- are read in the indexing of `χ₂` (`BubbleLevelTree.IsConstRescaledLevel.reindex`), with the
    -- sources read along `χ₂` (`IsLevelOrNeckPoint.compStrictMono`,
    -- `IsMergedTreePoint.compStrictMono`).
    exists_of_mem := fun j z hz ↦ by
      obtain ⟨R, U, hU, hUE, hUW, y, hy, ιT, hιT, _, _, _, E, ι, ιS, -, -, hι, hX⟩ :=
        (H j z).2.1 hz
      obtain ⟨E', ιE, hιE₁, hιE₂⟩ := hιE E ι ιS
      refine ⟨(T j z hz).compStrictMono hχ₂ (hP z),
        ((T j z hz).isBubblingTree_compStrictMono_iff hχ₂ (hP z)).2 (hT j z hz), R.recenter 0, U,
        by simpa only [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_sphere,
            SmoothTwoForm.BubbleTreeSpheres.compStrictMono_toBubbleTreeLevels,
            SmoothTwoForm.BubbleTreeLevels.compStrictMono_toBubbleLevelTree]
          using (BubbleLevelTree.isStablePseudoholomorphic_recenter_iff 0).2 hU,
        by simpa only [SphereBubbleTreeLimit.compStrictMono_totalEnergy, rootComponentsAt_def]
          using hUE, hUW, fun a ν ↦ y a (χ (χ₂ ν)),
        fun a ↦ let h := (hy a).comp_strictMono (hχ.comp hχ₂); ⟨h.tendsto, h.cylinderCoord_eq⟩,
        ιT, hιT, E', ιE, fun a d had c ↦ ?_, fun X ↦ ?_⟩
      · obtain ⟨h, hc, hcE⟩ := hιE₁ a d c
        rw [hcE]
        exact hι ⟨a, h⟩ d had ⟨c, hc⟩
      rcases hX X with h | ⟨a, d, had, c, rfl⟩ | h
      · exact .inl h
      · obtain ⟨c', hc'⟩ := hιE₂ a d c
        exact .inr (.inl ⟨a.val, d, had, c', hc'⟩)
      · refine .inr (.inr ((BubbleLevelTree.isConstRescaledLevel_recenter_iff 0).2
          ((h.comp_strictMono hχ₂').reindex (χ := χ₂) (φ := id)
            (Sum.map id fun s ↦ ⟨s.1.val, s.2⟩) fun s w hw ↦ ?_)))
        rcases s with s | s
        · exact hw.compStrictMono hχ₂ (hP z)
        · exact hw.compStrictMono hχ₂
    of_notMem := fun j z hz ↦ ((H j z).2.2 hz).imp
      (fun ⟨R, U, hU, hUE, hUW, y, hy, _, _, _, E, ι, ιS, _, _, hι, hX⟩ ↦
        let ⟨E', ιE, hιE₁, hιE₂⟩ := hιE E ι ιS
        ⟨R.recenter 0, U,
        (BubbleLevelTree.isStablePseudoholomorphic_recenter_iff 0).2 hU,
        by simpa only [SphereBubbleTreeLimit.compStrictMono_totalEnergy, rootComponentsAt_def]
          using hUE, hUW, fun a ν ↦ y a (χ (χ₂ ν)),
        fun a ↦ let h := (hy a).comp_strictMono (hχ.comp hχ₂); ⟨h.tendsto, h.cylinderCoord_eq⟩,
        E', ιE, fun a d had c ↦ by
          obtain ⟨h, hc, hcE⟩ := hιE₁ a d c
          rw [hcE]
          exact hι ⟨a, h⟩ d had ⟨c, hc⟩,
        fun X ↦ by
          rcases hX X with ⟨a, d, had, c, rfl⟩ | h
          · obtain ⟨c', hc'⟩ := hιE₂ a d c
            exact .inl ⟨a.val, d, had, c', hc'⟩
          · refine .inr ((BubbleLevelTree.isConstRescaledLevel_recenter_iff 0).2
              ((h.comp_strictMono hχ₂').reindex (χ := χ₂) (φ := id)
                (Sum.map id fun s ↦ ⟨s.1.val, s.2⟩) fun s w hw ↦ ?_))
            rcases s with _ | s
            · obtain ⟨a, -, rfl⟩ := hw
              exact ⟨a, rfl⟩
            · exact hw.compStrictMono hχ₂⟩)
      fun h ↦ by
        simpa only [SphereBubbleTreeLimit.compStrictMono_totalEnergy, mem_rootComponentsAt,
          and_imp] using h }⟩

end SymplecticGeometry.Floer.Trajectory

end
