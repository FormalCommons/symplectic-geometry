/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Levels
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootComponentTrees
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentLimits.LevelSources
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentLimits.Exists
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
   only constant spheres below them (`SphereComponentLimits.HasNonconstSphereBelow.of_not_imp`).

## Main definitions

* `Trajectory.SphereComponentTrees`: the data above along one subsequence, with its properties as
  named fields; its field `toLimits` is a `Trajectory.SphereComponentLimits`
  (`Limit/SphereComponentLimits/Basic.lean`), and the fields on the levels of the trees at the
  points are stated with `SphereComponentLimits.IsLevelSourceOfMem` and
  `SphereComponentLimits.IsLevelSourceOfNotMem` (`Limit/SphereComponentLimits/LevelSources.lean`).

## Main results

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
            (Sum.forall.2 ⟨fun _ _ hZ ↦ ((hZ.comp_strictMono hχ₂').mono fun a ha ↦
              ha.of_not_imp (hPc a)).compStrictMono hχ₂ (hP z), fun _ _ _ ↦ trivial⟩))))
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
              exact ⟨_, hW a (ha.of_not_imp (hPc a)), rfl⟩⟩⟩)
      fun h ↦ by
        simpa only [SphereBubbleTreeLimit.compStrictMono_totalEnergy,
          not_hasNonconstSphereBelow_iff] using h }⟩

end SymplecticGeometry.Floer.Trajectory

end
