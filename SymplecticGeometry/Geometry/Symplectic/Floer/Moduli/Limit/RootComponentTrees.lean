/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Forest
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingPointTree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootComponentsAt
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootTreeJoin
import SymplecticGeometry.Geometry.Symplectic.JHolomorphic.Energy.Surface
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The trees of the sphere components at every point of every level of the chain

Let `x ν` be Floer trajectories with a chain of levels `j`: the cylinder `c ν j` of `x ν` with the
shift `τ ν j`, under which the shifted cylinders converge to a limit cylinder `v j` over a flow
line `ℓ j` off the translates of a finite set `Z j` of bubbling points with masses `m j`, and at
every bubbling point a stable, balanced, attached tree of spheres of the shifted cylinders, as
`CylinderBubbleTree/Sphere.lean` gives it. Let the sphere components of `x ν` form one forest
`Fin k`, each component on a level `i a` with shifted attachment coordinates tending to
`(s₀ a, t₀ a)`, with limits `L a` as `SphereComponentLimits.lean` gives them. At every point `z`
of every level `j`, this file gives the limit of the energies of the root components of the forest
that fall at `z` and of their descendants, and a tree of attached, smooth, pseudoholomorphic spheres
whose energies add up to that limit, plus the mass of `z` if `z` bubbles. If `z` bubbles, the root
sphere of the tree takes at `∞` the value of the root sphere of the tree of the limit cylinder at
`z`; otherwise it takes the value of the limit cylinder at `z`, and the tree may be missing, when
the limit energy of every component at `z` is `0`.

The statement also says which spheres the tree holds. It fixes, for every component `a`, a tree
`S a` of the limit `L a` with spheres `u a` (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), and
says that the spheres of the tree at `z`, apart from constant ones, are those of the trees `S d`
of the root components at `z` and their descendants `d`, together with those of the tree of the
limit cylinder at `z` if `z` bubbles, one to one and with the same maps. So for every function on
maps `OnePoint ℂ → M` that vanishes on constant maps, its sum over the spheres of the tree is the
sum of its sums over those trees (`SymplecticGeometry.Floer.HasSameSpheres.hasSphereSum`).

At every point where there is a tree, the statement also says where each level of the tree comes
from, along one strictly increasing sequence for all the points: from the tree of the limit
cylinder at a bubbling point, from a fixed tree `S d`, with its sphere, or from a tree of rescaled
differences, with a constant sphere, whose points are named, as
`BubbleLevelTree.IsConstRescaledLevel` says. At a bubbling point, the set of the points of such a
tree from a level or a neck of the tree of the limit cylinder holds the lift of every root
component with a tree that is placed there, and for a neck above a level `n` also the centre of
`n` (`BubbleLevelTree.IsConstRescaledLevelWithPoints`,
`TauCeti.SmoothTwoForm.BubbleTreeLevels.HasPlacedLifts`).

The trees of the limit cylinders and the limits of the components are produced only along a
subsequence, while the gap for which the trees are balanced has to be fixed before that
subsequence is taken. So the threshold `η₁` of the theorem depends only on the sequence `x` and
its levels, and works for every strictly monotone `χ`: the trees of the limit cylinders, the
reparametrizations and the limits of the components are taken along `x ∘ χ`, while the forest,
the attachment limits and the values at the nodes are given along `x`, as in
`Trajectory.exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none`. The limit of the
energies of the components, their total energies
`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.totalEnergy`, comes from
`SphereBubbleTreeLimit.tendsto_sphereEnergy_totalEnergy`.

## How the limit holds the components

As in the proof of Theorem 5.3.1 of McDuff and Salamon, nothing is attached to the limit cylinder
or to a limit sphere at a point where several components or bubbles meet: the trees are merged
there.

* A component and its descendants first become one tree, by induction down the forest
  (`SphereBubbleTree/Forest.lean`,
  `exists_pos_forall_exists_strictMono_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`),
  along one subsequence along which each level of the merged tree is a level of a fixed tree or a
  constant level of a tree of rescaled differences. A child whose attachment point tends to a
  bubbling point of its parent becomes a level, or lies in a neck, of the tree of that bubbling
  point; children whose attachment points tend to one point that does not bubble hang under a
  tree of constant levels, the tree of rescaled differences of their attachment points, in which
  every constant level has at least two children. A tree with a constant level of fewer than two
  children is contracted, so a component whose limit is constant does not break the stability of
  the tree.
* At a bubbling point `z` of the limit cylinder, the trees of the root components that fall at `z`
  are hung on the levels and in the necks of the tree of the cylinder at `z`
  (`Trajectory.exists_pos_forall_exists_bubbleLevelTree_isConstRescaledLevel_of_parent_eq_none`,
  `BubblingPointTree.lean`). The tree of the cylinder and the limits of the components are first
  read along the subsequence of the merged trees, so that the account of the levels of the merged
  trees carries over to the tree at `z`
  (`exists_pos_forall_exists_bubbleLevelTree_isConstRescaledLevel_comp_of_parent_eq_none`).
  That sequence depends on the point at first; as there are finitely many bubbling points, one
  further subsequence serves them all (`TauCeti.extraction_forall_of_finite`), since the tree at
  each point stays the same and the account of its levels holds along every further subsequence
  (`BubbleLevelTree.IsConstRescaledLevelWithPoints.comp_strictMono`).
* At a point `z` where the limit cylinder does not bubble, the merged trees of the root components
  that fall at `z` are joined, if there are several of them, by putting them in place of the
  leaves of the tree of rescaled differences of their attachment points
  (`Trajectory.exists_bubbleLevelTree_isConstRescaledLevel_of_parent_eq_none`,
  `RootTreeJoin.lean`), again along a refinement of the subsequence of the merged trees. There
  are infinitely many such points, but they are the lifts `z + (0, m)` of finitely many points
  `(s₀ a, t)` with `t` a lift of `t₀ a`: the trees are joined once at one lift, and carried to
  every other lift by a translation of the attachment points and of the trees of rescaled
  differences (`BubbleLevelTree.IsConstRescaledLevel.add_const`, `BubbleLevelTree.recenter`,
  `Trajectory.exists_strictMono_forall_bubbleLevelTree_isConstRescaledLevel_add_of_parent_eq_none`,
  `Trajectory.exists_strictMono_forall_bubbleLevelTree_or_eq_zero_of_notMem`). The finitely many
  bubbling points and these finitely many points go into one
  `TauCeti.extraction_forall_of_finite`. A constant level of the joined tree whose points are
  readings of the lifts keeps, through every translation and refinement, a tree of rescaled
  differences that has the reading of every lift of a root component with a merged tree among its
  points (`BubbleLevelTree.IsConstRescaledLevelWithPoints`).

A component whose energy, with that of all its descendants, is `0` in the limit leaves no tree and
is left out. At a point that does not bubble, all the components there may be such, and then there
is no stable tree at that point: the theorem says so as a second alternative.

The coordinate `t` of an attachment point lies on the circle; the shifted attachment points are
lifted to the plane with `TrajectoryDomain.exists_injective_tendsto_lift_of_parent_eq_none`,
whose conclusion is stated with `TrajectoryDomain.IsAttachmentLift`: points of the plane that are
such lifts. Both are in `Trajectory/Coordinates.lean`. The root components at a point `z` of a
level `j` form the finset `rootComponentsAt` (`RootComponentsAt.lean`). The trees of the
components are pseudoholomorphic for the structure of `σ` at the limit point of the simplex of
the component, which is that of the limit cylinder at `z`
(`Trajectory.SphereBubbleTreeLimit.b₀_eq_curve_of_tendsto_sub`).

The identification of the non-constant spheres is `SymplecticGeometry.Floer.HasSameSpheres`
(`SphereSum.lean`). The proof reads the energies off the sums that it implies
(`SymplecticGeometry.Floer.HasSphereSum`), by `SymplecticGeometry.Floer.HasSphereSum.sum_energy`.

## Main results

* `Trajectory.exists_pos_forall_exists_bubbleLevelTree_isConstRescaledLevel_comp_of_parent_eq_none`:
  the tree at a bubbling point of the limit cylinder, with the trees of the root components that
  fall there, when these trees come with an account of their levels along a strictly increasing
  `Ψ`; every level of the tree is then accounted for along a refinement of `Ψ`.
* `Trajectory.exists_strictMono_forall_bubbleLevelTree_or_eq_zero_of_notMem`: at all the lifts of
  a point of a level that do not bubble, the joined trees of the root components there, or energies
  `0`, with the account of the levels of these trees along one refinement.
* `Trajectory.exists_pos_forall_tendsto_sum_isAncestor_and_exists_bubbleLevelTree_or_eq_zero`:
  along every subsequence `x ∘ χ`, with a gap threshold chosen before `χ`: at every point of every
  level, the energies of the components that fall there and of their descendants converge. At a
  bubbling point of the limit cylinder there is a stable tree of attached, smooth, pseudoholomorphic
  spheres whose energies add up to that limit plus the mass of the point. At any other point there
  is such a tree whose energies add up to that limit, or the
  limit energy of every component there, with its descendants, is `0` and their fixed trees have
  only constant spheres. The non-constant spheres of such a tree are those of the fixed trees of
  the limits of the root components there and their descendants, and of the tree of the limit
  cylinder at a bubbling point, with the same maps. Along one strictly increasing sequence for all
  the points, every level of such a tree is a level of the tree of the limit cylinder at a
  bubbling point, has the sphere of a level of a fixed tree, or is a constant level of a tree of
  rescaled differences.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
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
  (σ : JHSimplex ω n)
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- **The tree of a bubbling point, with the source of each level, along a refinement.** Take the
setting of `exists_pos_forall_exists_bubbleLevelTree_isConstRescaledLevel_of_parent_eq_none`, with
the trees `T` and the limits `L` of the components given along `χ`. There is `η₁ > 0` with the
following property, for every strictly increasing `Ψ`.

Let each component `l` with `P l` have a tree `S l` of attached, smooth,
`σ.J (L l).b₀`-holomorphic spheres `V l` as there, every level `X` of which satisfies `Q l X` or
is a constant level of a tree of rescaled differences along `Ψ` whose points come from the
sources `Y l`; and let each component `l` without `P l` have only constant spheres in `W l`, with
`Φ l f = 0` for every `f` that vanishes on constant maps. Then there is a tree rooted at `z` as in
that theorem, with the same energies and the same non-constant spheres, in which the trees `S l`
are full subtrees through embeddings `ιS l` (`BubbleLevelTree.IsFullSubtreeEmbedding`), and along
`Ψ ∘ φ`, for a strictly increasing `φ`, every level `X` of it is

* `ιT c` for a level `c` of `T`, with the sphere `T.sphere c`;
* `ιS l c` for a level `c` of a tree `S l` with `Q l c`;
* or a constant level of a tree of rescaled differences along `Ψ ∘ φ`, whose points come from a
  level or a neck of `T`, read along `χ` as in that theorem, those in a neck diverging at the
  level below it along `Ψ ∘ φ`, or from the sources `Y l` of a
  component `l` with `P l`. For a source at a level `c` or in the neck above a level `n` of `T`,
  its constant sphere has the value that theorem gives: `T.sphere c` at its base point, which is
  not a bubbling point of `c`, or `T.sphere n ∞` with base point `T.w n`. For such a source
  of `T`, the set of the points of the witnessing tree has the placed lifts of that source along
  `Ψ ∘ φ` (`BubbleLevelTree.IsConstRescaledLevelWithPoints` with the relation
  `SmoothTwoForm.BubbleTreeLevels.HasPlacedLifts`): the reading `y l ∘ χ` at a level `c` of
  every component `l` with `P l` whose readings share, along a further subsequence, the limit of
  a point of the tree, and in the neck above `n` the centre `T.s' n` and every such `y l ∘ χ`
  read at the parent of `n` that tends to `T.w n` while its readings at `n` diverge; nothing
  is recorded of the points for the other sources.

The trees `T` and `L` are read along `Ψ` (`SmoothTwoForm.BubbleTreeSpheres.compStrictMono`,
`SphereBubbleTreeLimit.compStrictMono`) before that theorem is applied; the levels of the trees of
the components are carried into the tree by
`BubbleLevelTree.IsConstRescaledLevel.map_isFullSubtreeEmbedding`, and those of the trees of
rescaled differences at `z` back to the indexing of `x ∘ χ` by
`BubbleLevelTree.IsConstRescaledLevelWithPoints.of_comp`, through a lift of the points that sends
the readings of the centres of `T` back to these centres, and the readings of the lifts of the
components back to these lifts
(`SmoothTwoForm.BubbleTreeLevels.exists_lift_isLevelOrNeckPoint_compStrictMono`,
`SmoothTwoForm.BubbleTreeLevels.HasPlacedLifts.of_compStrictMono`). This needs distinct
components to have distinct readings: their points of attachment are distinct
(`TrajectoryDomain.injective_of_cylinderCoord_attachmentPoint_eq`), and the readings at a level
are eventually injective. -/
theorem exists_pos_forall_exists_bubbleLevelTree_isConstRescaledLevel_comp_of_parent_eq_none
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {x : ℕ → Trajectory σ γx γy β} {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ}
    {ℓ : SimplexFlowLine n} {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hℓ : Tendsto (fun k ↦ (x k).flowLine (i k) (c k)) atTop (𝓝 (ℓ 0)))
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y)))
    (hv : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      Tendsto (fun k ↦ (x k).cylinderMap (i k) (c k + y.1, y.2)) atTop (𝓝 (v y))) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
      T.IsBalancedStableAttached η →
      ∀ ⦃κ : Type⦄ [Fintype κ] ⦃a : κ → ∀ k, {v // v ∉ range (x k).domain.cylinders}⦄,
      (∀ k, Injective (a · k)) →
      (∀ l k, (x k).domain.parent (a l k) = none) →
      (∀ l k, (x k).domain.attachedIndex (a l k) = i k) →
      ∀ ⦃y : κ → ℕ → ℝ × ℝ⦄,
      (∀ l, TrajectoryDomain.IsAttachmentLift (fun k ↦ (x k).domain) (a l) c z (y l)) →
      ∀ ⦃q : κ → M⦄, (∀ l, Tendsto (fun k ↦ (x k).sphereMap (a l k).property
        (flagPoint (x k).domain.data ((x k).domain.parentDart (a l k))).2) atTop (𝓝 (q l))) →
      ∀ ⦃Ψ : ℕ → ℕ⦄, StrictMono Ψ →
      ∀ ⦃δ : ℝ⦄ ⦃η' : κ → ℝ⦄ ⦃g : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄
        (L : ∀ l, SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy)
          (β := fun _ ↦ β) e δ (η' l) (fun k ↦ x (χ k)) (fun k ↦ a l (χ k)) (g l))
        ⦃Φ : κ → ∀ {γ : Type} [AddCommMonoid γ], ((OnePoint ℂ → M) → γ) → γ⦄
        ⦃α : κ → Type*⦄ ⦃W : (l : κ) → α l → OnePoint ℂ → M⦄ ⦃P : κ → Prop⦄
        ⦃S : {l // P l} → BubbleLevelTree 0⦄ ⦃V : ∀ l, (S l).ι → OnePoint ℂ → M⦄
        ⦃Q : ∀ l, (S l).ι → Prop⦄ ⦃τ : {l // P l} → Type*⦄ ⦃Y : ∀ l, τ l → (ℕ → ℝ × ℝ) → Prop⦄,
      (∀ l, (S l).IsStablePseudoholomorphic (σ.J (L l).b₀) (V l) (q l) ∧
        HasSameSpheres (V l) (W l) ∧ HasSphereSum (V l) (Φ l) ∧
        ∀ X, Q l X ∨ (S l).IsConstRescaledLevel (V l) Ψ (Y l) (fun _ _ _ ↦ True) X) →
      (∀ l, ¬P l → (∀ w, ∃ m, W l w = fun _ ↦ m) ∧
        HasSphereSum (Empty.elim : Empty → OnePoint ℂ → M) (Φ l)) →
      ∃ (R : BubbleLevelTree z) (U : R.ι → OnePoint ℂ → M),
        R.IsStablePseudoholomorphic (σ.J (ℓ.curve z.1)) U (T.sphere T.root ∞) ∧
        ∑ X, ω.energy (σ.J (ℓ.curve z.1))
            OnePoint.almostComplexStructure
            (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
          m z + ∑ l, Φ l (ω.energy (σ.J (ℓ.curve z.1))
            OnePoint.almostComplexStructure
            (complexCurveOrientation ℂ (OnePoint ℂ))) ∧
        HasSameSpheres U (Sum.elim T.sphere (Sigma.uncurry W)) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (ιT : T.ι ↪ R.ι) (ιS : ∀ l, (S l).ι ↪ R.ι),
          (∀ c, U (ιT c) = T.sphere c) ∧
          (∀ l, R.IsFullSubtreeEmbedding U (S l) (V l) (ιS l)) ∧
          ∀ X, (∃ c, ιT c = X) ∨ (∃ l c, Q l c ∧ ιS l c = X) ∨
            R.IsConstRescaledLevelWithPoints U (Ψ ∘ φ)
              (Sum.elim (T.IsLevelOrNeckPoint (fun l ν ↦ y l (χ ν)) (Ψ ∘ φ))
                fun s : Σ l, τ l ↦ Y s.1 s.2)
              (Sum.elim T.IsLevelOrNeckValue fun _ _ _ ↦ True)
              (Sum.elim (T.HasPlacedLifts (fun l ν ↦ y l (χ ν)) P (Ψ ∘ φ)) fun _ _ ↦ True) X := by
  obtain ⟨η₁, hη₁, H⟩ :=
    exists_pos_forall_exists_bubbleLevelTree_isConstRescaledLevel_of_parent_eq_none
      (γy := fun _ ↦ γy) (β := fun _ ↦ β) he he_inj hℓ hZ hvper hvint hm hv
  refine ⟨η₁, hη₁, fun η hη χ hχ z hz T hT κ _ a ha hpar hidx y hy q hq Ψ hΨ δ η' g L Φ
    α W P S V Q τ Y hS hS0 ↦ ?_⟩
  -- The tree `T` and the limits read along `Ψ`.
  have hPΨ (w : ℝ × ℝ) := IsConvergentRoot.comp_strictMono (c₀ := w) hΨ
  obtain ⟨R, U, hU, hUsum, hUW, -, φ, hφ, ιT, ιS, hιT, hιS, hcov⟩ :=
    H hη (hχ.comp hΨ) hz (T.compStrictMono hΨ (hPΨ z))
      ((T.isBalancedStableAttached_compStrictMono_iff hΨ (hPΨ z)).2 hT) ha hpar hidx
      hy hq
      (g := fun l ν ↦ g l (Ψ ν)) (fun l ↦ (L l).compStrictMono hΨ) (Φ := Φ) (W := W) (P := P)
      (S := S) (V := V) (fun l ↦ ⟨(hS l).1, (hS l).2.1, (hS l).2.2.1⟩) hS0
  refine ⟨R, U, hU, hUsum, hUW, φ, hφ, ιT, ιS, hιT, hιS, fun X ↦ ?_⟩
  rcases hcov X with ⟨c, rfl⟩ | ⟨l, c, rfl⟩ | hX
  · exact .inl ⟨c, rfl⟩
  · -- A level of the tree of a component: one that the component accounts for itself, or a
    -- constant level of a tree of rescaled differences of that component, carried into `R`.
    rcases (hS l).2.2.2 c with hc | hc
    · exact .inr (.inl ⟨l, c, hc, rfl⟩)
    · exact .inr (.inr ((BubbleLevelTree.isConstRescaledLevelWithPoints_true_iff.2
        ((hc.map_isFullSubtreeEmbedding (hιS l)).comp_strictMono hφ)).mono
        (fun s ↦ Sum.inr ⟨l, s⟩) (fun _ _ h ↦ h) (fun _ _ _ _ ↦ trivial) fun _ _ _ ↦ trivial))
  · -- A constant level of a tree of rescaled differences at `z`, its points read along `x ∘ χ`:
    -- the readings and centres of `T` read along `Ψ` are those of `T` along `Ψ`, and its parents
    -- are those of `T`; the spheres of `T.compStrictMono hΨ _` are those of `T`. The lift of the
    -- points sends the reading of a centre back to the centre, and the reading of the lift of a
    -- component back to that lift, since distinct components have distinct readings.
    obtain ⟨Lw, hLw, hLc, hLl, hLn⟩ :=
      SmoothTwoForm.BubbleTreeLevels.exists_lift_isLevelOrNeckPoint_compStrictMono
      (T := T.toBubbleTreeLevels) hΨ (hPΨ z) (fun l ν ↦ y l (χ ν)) φ
    have hyinj (ν : ℕ) : Injective fun l ↦ y l (χ ν) :=
      (x (χ ν)).domain.injective_of_cylinderCoord_attachmentPoint_eq (ha (χ ν))
        (fun l ↦ hpar l (χ ν)) (fun l ↦ hidx l (χ ν)) fun l ↦ (hy l).cylinderCoord_eq (χ ν)
    have hε := SmoothTwoForm.BubbleTreeLevels.eventually_ε_ne_zero_of_isConvergentRoot
      T.toBubbleTreeLevels
    -- The centre of the root reads `0` at the root, the tree being rooted at `0` with scale `1`.
    have hroot (n : T.ι) (hn : T.parent n = none) (k : ℕ) : T.levelCoord n k (T.s' n k) = 0 := by
      obtain rfl := (T.parent_eq_none_iff n).1 hn
      simp [SmoothTwoForm.BubbleTreeLevels.levelCoord_root]
    exact .inr (.inr (hX.and_forall_mem.of_comp hΨ.injective Sum.inl Lw hLw
      (fun _ _ _ ↦ (isLevelOrNeckValue_compStrictMono_iff ..).1)
      fun s _ ⟨hs, hZ⟩ ↦ SmoothTwoForm.BubbleTreeLevels.HasPlacedLifts.of_compStrictMono
        (T := T.toBubbleTreeLevels) (y := fun l ν ↦ y l (χ ν)) (p := P) (φ := φ) hΨ (hPΨ z) hs
        hroot
        (fun w hw ↦ (hLw s w (hZ w hw)).1) (fun n hn ↦ by subst hn; exact hLc n)
        (fun c hc l _ ↦ by
          subst hc
          exact hLl c (SmoothTwoForm.BubbleTreeLevels.injective_levelCoord_comp (hε c)
            hΨ.tendsto_atTop hyinj) l)
        fun n hn l _ hne ↦ by
          subst hn
          exact hLn n (SmoothTwoForm.BubbleTreeLevels.injective_sourceCoord_comp
            (fun c _ ↦ hε c) hΨ.tendsto_atTop hyinj) l hne))

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- **The root components at a point of a level.** In the setting of
`exists_pos_forall_tendsto_sum_isAncestor_and_exists_bubbleLevelTree_or_eq_zero`, let `a` be a root
component of the forest with `i a = j`, `s₀ a = z.1` and `t₀ a = z.2`. Then the vertices of `a` are
roots attached to the cylinder `c ν j`, the coordinates of their attachment points, shifted by
`τ ν j`, tend to `z`, and the limit point of the simplex of the limit `L a` is the point of the
flow line `ℓ j` at `z.1`. -/
private theorem rootComponent_parent_eq_none_and_tendsto {e : M → F} {x : ℕ → Trajectory σ γx γy β}
    {N : ℕ} {c : ∀ ν, Fin N → Fin ((x ν).domain.length + 1)} {τ : ℕ → Fin N → ℝ}
    {ℓ : Fin N → SimplexFlowLine n}
    (hℓ : ∀ j, Tendsto (fun ν ↦ (x ν).flowLine (c ν j) (τ ν j)) atTop (𝓝 (ℓ j 0)))
    {k : ℕ} {p : Fin k → Option (Fin k)} {f : ∀ ν, Fin k ≃ {v // v ∉ range (x ν).domain.cylinders}}
    (hp : ∀ ν a, (x ν).domain.parent (f ν a) = (p a).map (f ν))
    {i : Fin k → Fin N} {s₀ : Fin k → ℝ} {t₀ : Fin k → AddCircle (1 : ℝ)}
    (hlev : ∀ a, (∀ ν, (x ν).domain.attachedIndex (f ν a) = c ν (i a)) ∧
      Tendsto (fun ν ↦ (OnePoint.cylinderCoord
        ((x ν).domain.attachmentPoint (f ν a))).1 - τ ν (i a)) atTop (𝓝 (s₀ a)) ∧
      Tendsto (fun ν ↦ (OnePoint.cylinderCoord
        ((x ν).domain.attachmentPoint (f ν a))).2) atTop (𝓝 (t₀ a)))
    {χ : ℕ → ℕ} (hχ : StrictMono χ)
    {g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ} {δ : ℝ} {η' : Fin k → ℝ}
    (L : ∀ a, SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy) (β := fun _ ↦ β) e δ
      (η' a) (fun ν ↦ x (χ ν)) (fun ν ↦ f (χ ν) a) (fun ν ↦ g ν a))
    (j : Fin N) (z : ℝ × ℝ) (a : rootComponentsAt p i s₀ t₀ j z) :
    (∀ ν, (x ν).domain.parent (f ν a) = none) ∧
      (∀ ν, (x ν).domain.attachedIndex (f ν a) = c ν j) ∧
      Tendsto (fun ν ↦ (OnePoint.cylinderCoord
        ((x ν).domain.attachmentPoint (f ν a))).1 - τ ν j) atTop (𝓝 z.1) ∧
      Tendsto (fun ν ↦ (OnePoint.cylinderCoord
        ((x ν).domain.attachmentPoint (f ν a))).2) atTop (𝓝 (z.2 : AddCircle (1 : ℝ))) ∧
      (L a).b₀ = (ℓ j).curve z.1 := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨hpa, rfl, hs₀, ht₀⟩ := mem_rootComponentsAt.1 ha
  simp only [← hs₀, ← ht₀]
  have hs := (hlev a).2.1
  exact ⟨fun ν ↦ by rw [hp, hpa, Option.map_none], (hlev a).1, hs, (hlev a).2.2,
    (L a).b₀_eq_curve_of_tendsto_sub (fun ν ↦ (hlev a).1 (χ ν)) ((hℓ (i a)).comp hχ.tendsto_atTop)
      (hs.comp hχ.tendsto_atTop)⟩

omit [I.Boundaryless] [CompactSpace M] in
open Classical in
/-- **The trees at the lifts of a point that does not bubble, along a refinement.** Take the
setting of `exists_pos_forall_tendsto_sum_isAncestor_and_exists_bubbleLevelTree_or_eq_zero`, with
fixed trees `S d` of the limits `L d` with spheres `u d`, and let every component have, along a
strictly increasing `φF`, a merged tree with its descendants whose levels are accounted for, or
only constant spheres below it, as
`exists_pos_forall_exists_strictMono_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero` gives
them. Fix a level `j`, a coordinate `s` and a point `t` of the circle. For every strictly
increasing `ψ` there is a strictly increasing `ψ'` such that at every point `z` with `z.1 = s` and
`z.2` a lift of `t` at which the limit cylinder of the level `j` does not bubble, the alternative
of that theorem holds along `φF ∘ (ψ ∘ ψ')`: a tree at `z` with the lifts, the merged trees and
the account of its levels, or energies `0` and constant spheres. A constant level whose points
are readings of the lifts carries the constant sphere at the value of `v j` at the base point of
its tree of rescaled differences, and that tree has the reading `fun ν ↦ y a (χ ν)` of the lift
of every root component `a` with `P a` among its points
(`BubbleLevelTree.IsConstRescaledLevelWithPoints`).

The merged trees of the root components there are joined once, at one such lift `z₀`, and the
joined tree is carried to every other lift, the lifts of the attachment points translated by
`z - z₀`
(`Trajectory.exists_strictMono_forall_bubbleLevelTree_isConstRescaledLevel_add_of_parent_eq_none`,
`RootTreeJoin.lean`). -/
theorem exists_strictMono_forall_bubbleLevelTree_or_eq_zero_of_notMem {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {x : ℕ → Trajectory σ γx γy β}
    {N : ℕ} {c : ∀ ν, Fin N → Fin ((x ν).domain.length + 1)} {τ : ℕ → Fin N → ℝ}
    {ℓ : Fin N → SimplexFlowLine n} {Z : Fin N → Finset (ℝ × ℝ)} {v : Fin N → ℝ × ℝ → M}
    (hℓ : ∀ j, Tendsto (fun ν ↦ (x ν).flowLine (c ν j) (τ ν j)) atTop (𝓝 (ℓ j 0)))
    (hvper : ∀ j s t, v j (s, t + 1) = v j (s, t))
    (hw : ∀ j, TendstoLocallyUniformlyOn
      (fun ν ↦ e ∘ fun y : ℝ × ℝ ↦ (x ν).cylinderMap (c ν j) (τ ν j + y.1, y.2)) (e ∘ v j)
      atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j})
    {χ : ℕ → ℕ} (hχ : StrictMono χ) {k : ℕ} {p : Fin k → Option (Fin k)}
    {f : ∀ ν, Fin k ≃ {v // v ∉ range (x ν).domain.cylinders}}
    (hp : ∀ ν a, (x ν).domain.parent (f ν a) = (p a).map (f ν))
    {i : Fin k → Fin N} {s₀ : Fin k → ℝ} {t₀ : Fin k → AddCircle (1 : ℝ)}
    (hlev : ∀ a, (∀ ν, (x ν).domain.attachedIndex (f ν a) = c ν (i a)) ∧
      Tendsto (fun ν ↦ (OnePoint.cylinderCoord
        ((x ν).domain.attachmentPoint (f ν a))).1 - τ ν (i a)) atTop (𝓝 (s₀ a)) ∧
      Tendsto (fun ν ↦ (OnePoint.cylinderCoord
        ((x ν).domain.attachmentPoint (f ν a))).2) atTop (𝓝 (t₀ a)))
    {g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (hg : ∀ ν a, g ν a ∞ =
      (flagPoint (x (χ ν)).domain.data ((x (χ ν)).domain.parentDart (f (χ ν) a))).2)
    {δ : ℝ} {η' : Fin k → ℝ} (L : ∀ a, SphereBubbleTreeLimit (γx := fun _ ↦ γx)
      (γy := fun _ ↦ γy) (β := fun _ ↦ β) e δ (η' a) (fun ν ↦ x (χ ν)) (fun ν ↦ f (χ ν) a)
      (fun ν ↦ g ν a))
    (hL0 : ∀ a, (0 : ℝ × ℝ) ∉ (L a).atInfty.Z) {S : Fin k → BubbleLevelTree 0}
    {u : ∀ d, (S d).ι → OnePoint ℂ → M} (hSu : ∀ d, (L d).IsBubbleLevelTreeOf (S d) (u d))
    {φF : ℕ → ℕ} (hφF : StrictMono φF)
    (hF : ∀ a, (∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M) (D : ∀ d, Set (S d).ι)
        (ι : ∀ d, D d ↪ R.ι),
        R.IsMergedTree (σ.J (L a).b₀) U ((L a).w₀ ∞) p a u (fun d ↦ (L d).w₀) D ι ∧
        ∀ X, (∃ d, IsAncestor p a d ∧ ∃ c, ι d c = X) ∨
          R.IsConstRescaledLevel U φF
            (IsMergedTreePoint (fun ν ↦ x (χ ν)) p (fun ν ↦ f (χ ν)) g L S u a)
            (fun _ _ _ ↦ True) X) ∨
      (∀ d, IsAncestor p a d → ∀ c, ∃ m, u d c = fun _ ↦ m) ∧
      HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M)
        fun φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c))
    (j : Fin N) (s : ℝ) (t : AddCircle (1 : ℝ)) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∀ z : ℝ × ℝ, s = z.1 → t = z.2 →
      ((z.1, Int.fract z.2) ∉ Z j →
        (∃ (R : BubbleLevelTree z) (U : R.ι → OnePoint ℂ → M),
          R.IsStablePseudoholomorphic (σ.J ((ℓ j).curve z.1)) U (v j z) ∧
          ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
              OnePoint.almostComplexStructure
              (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
            ∑ a ∈ rootComponentsAt p i s₀ t₀ j z,
              ∑ d with IsAncestor p a d, (L d).totalEnergy ∧
          HasSameSpheres U (Sigma.uncurry
            fun a : rootComponentsAt p i s₀ t₀ j z ↦
              Sigma.uncurry fun d : {d // IsAncestor p a.val d} ↦ u d) ∧
          ∃ y : rootComponentsAt p i s₀ t₀ j z → ℕ → ℝ × ℝ,
            (∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (x ν).domain) (fun ν ↦ f ν a.val)
                (fun ν ↦ τ ν j) z (y a)) ∧
          ∃ (P : rootComponentsAt p i s₀ t₀ j z → Prop)
            (K : {a // P a} → BubbleLevelTree 0) (V : ∀ a, (K a).ι → OnePoint ℂ → M)
            (E : {a // P a} → ∀ d, Set (S d).ι) (ι : ∀ a d, E a d ↪ (K a).ι)
            (ιS : ∀ a, (K a).ι ↪ R.ι),
            (∀ a, (K a).IsMergedTree (σ.J (L a.val.val).b₀) (V a) ((L a.val.val).w₀ ∞) p
                a.val.val u (fun d ↦ (L d).w₀) (E a) (ι a) ∧
              R.IsFullSubtreeEmbedding U (K a) (V a) (ιS a)) ∧
            (∀ a, ¬P a → ∀ d, IsAncestor p a.val d → ∀ c, ∃ m, u d c = fun _ ↦ m) ∧
            (∀ a d, IsAncestor p a.val.val d → ∀ c, U (ιS a (ι a d c)) = u d c) ∧
            ∀ X, (∃ (a : {a // P a}) (d : Fin k), IsAncestor p a.val.val d ∧
                ∃ c, ιS a (ι a d c) = X) ∨
              R.IsConstRescaledLevelWithPoints U (φF ∘ (ψ ∘ ψ')) (Sum.elim
                (fun (_ : Unit) w ↦ ∃ a, P a ∧ (fun ν ↦ y a (χ ν)) = w)
                fun s : Σ _ : {a // P a}, MergedTreeSource S ↦
                  IsMergedTreePoint (fun ν ↦ x (χ ν)) p (fun ν ↦ f (χ ν)) g L S u s.1.val.val
                    s.2) (Sum.elim (fun (_ : Unit) wQ m ↦ m = v j wQ) fun _ _ _ ↦ True)
                (Sum.elim (fun _ W ↦ ∀ a, P a → (fun ν ↦ y a (χ ν)) ∈ W) fun _ _ ↦ True) X) ∨
        ∀ a ∈ rootComponentsAt p i s₀ t₀ j z,
          ∑ d with IsAncestor p a d, (L d).totalEnergy = 0 ∧
          ∀ d, IsAncestor p a d → ∀ c, ∃ m, u d c = fun _ ↦ m) := by
  have hχ' : Tendsto χ atTop atTop := hχ.tendsto_atTop
  set B : Fin N → ℝ × ℝ → Type := fun j z ↦ rootComponentsAt p i s₀ t₀ j z
  choose hroot hidx hs ht hb₀ using
    rootComponent_parent_eq_none_and_tendsto σ hℓ hp hlev hχ L (g := g)
  -- The energy summed over the fixed trees of a component and its descendants.
  have hD (z : ℝ × ℝ) (a : B j z) : ∑ d with IsAncestor p a d, ∑ c, ω.energy
      (σ.J ((ℓ j).curve z.1)) OnePoint.almostComplexStructure
      (complexCurveOrientation ℂ (OnePoint ℂ)) (u d c) =
        ∑ d with IsAncestor p a d, (L d).totalEnergy := by
    rw [← hb₀ j z a]
    exact sum_isAncestor_sum_energy_eq_sum_totalEnergy σ (fun ν ↦ hp (χ ν)) L hSu a
  by_cases h₀ : ∃ z₀ : ℝ × ℝ, z₀.1 = s ∧ (z₀.2 : AddCircle (1 : ℝ)) = t ∧
      (z₀.1, Int.fract z₀.2) ∉ Z j
  swap
  · exact ⟨id, strictMono_id, fun z hs' ht' hZ ↦ (h₀ ⟨z, hs'.symm, ht'.symm, hZ⟩).elim⟩
  obtain ⟨z₀, hzs, hzt, hZ₀⟩ := h₀
  obtain ⟨y, hy, -⟩ := TrajectoryDomain.exists_injective_tendsto_lift_of_parent_eq_none
    (v := fun (a : B j z₀) ν ↦ f ν a)
    (fun ν ↦ (f ν).injective.comp Subtype.val_injective) (fun a ↦ hroot j z₀ a)
    (fun a ↦ hidx j z₀ a) (fun a ↦ hs j z₀ a) (fun a ↦ ht j z₀ a) rfl
  -- The root components there with a merged tree, and their trees.
  set P : B j z₀ → Prop := fun a ↦
    ¬ ((∀ d, IsAncestor p a d → ∀ c, ∃ m, u d c = fun _ ↦ m) ∧
      HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M)
        fun φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c))
  choose K V Dl ι hK hKcov using fun a : {a // P a} ↦ (hF a.val.val).resolve_right a.property
  by_cases hP : ∃ a, P a
  swap
  · -- No root component there has a merged tree: every sphere of their fixed trees is constant,
    -- and their energies add up to `0`.
    refine ⟨id, strictMono_id, fun z hs' ht' _ ↦ ?_⟩
    subst hs' ht'
    refine .inr fun a ha ↦ ?_
    have h0 := not_not.1 fun h ↦ hP ⟨⟨a, by rwa [rootComponentsAt_congr hzs hzt]⟩, h⟩
    exact ⟨(hD z ⟨a, ha⟩).symm.trans
      (h0.2.eq_zero_of_isEmpty _ SmoothTwoForm.energy_const), h0.1⟩
  -- Smoothness and pseudoholomorphy for the structure of the level at the lifts of `(s, t)`.
  set Q : (OnePoint ℂ → M) → Prop := fun u ↦ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u ∧
    IsPseudoholomorphic OnePoint.almostComplexStructure (σ.J ((ℓ j).curve s)) u
  have hQ (w : M) : Q fun _ ↦ w := ⟨contMDiff_const, isPseudoholomorphic_const _ _ w⟩
  have hb (a : {a // P a}) : (L a.val.val).b₀ = (ℓ j).curve s := hzs ▸ hb₀ j z₀ a.val
  -- The trees joined at every lift, along one refinement of `φF ∘ ψ`.
  obtain ⟨ψ', hψ', H⟩ :=
    exists_strictMono_forall_bubbleLevelTree_isConstRescaledLevel_add_of_parent_eq_none
      (γx := fun _ ↦ γx) (γy := fun _ ↦ γy) (β := fun _ ↦ β) (x := fun ν ↦ x (χ ν))
      (s := B j z₀) (v := fun a ν ↦ f (χ ν) a)
      (g := fun a ν ↦ g ν a) (fun a ↦ L a) (fun a ↦ hL0 a) (fun a ν ↦ hg ν a)
      (fun ν ↦ (f (χ ν)).injective.comp Subtype.val_injective)
      (fun a ν ↦ hroot j z₀ a (χ ν)) (fun a ν ↦ hidx j z₀ a (χ ν))
      (y := fun a ν ↦ y a (χ ν)) (fun a ↦ (hy a).comp_strictMono hχ)
      he.continuous he_inj ((hw j).comp_tendsto hχ') hZ₀ (hvper j) (Q := Q) hQ hP (S := K)
      (V := V) (hφF.comp hψ) (W := fun a ↦ Sigma.uncurry fun d : {d // IsAncestor p a d} ↦ u d)
      (Q' := fun a X ↦ ∃ d, IsAncestor p a.val.val d ∧ ∃ c, ι a d c = X)
      (Y := fun a ↦ IsMergedTreePoint (fun ν ↦ x (χ ν)) p (fun ν ↦ f (χ ν)) g L S u a.val.val)
      (fun a ↦ ⟨(hK a).toIsStableAttached, fun X ↦ ⟨(hK a).contMDiff X,
        hb a ▸ (hK a).isPseudoholomorphic X⟩, (hK a).hasSameSpheres,
        fun X ↦ (hKcov a X).imp_right (·.comp_strictMono hψ)⟩)
      fun a ha ⟨⟨d, hd⟩, c⟩ ↦ (not_not.1 ha).1 d hd c
  refine ⟨ψ', hψ', fun z hs' ht' _ ↦ ?_⟩
  subst hs' ht'
  obtain ⟨R, U, ιS, hR, hUQ, hUW, hfull, hcov⟩ := H z hzs.symm hzt.symm
  -- The root components at `z` are those at `z₀`.
  rw [← rootComponentsAt_congr hzs hzt]
  refine .inl ⟨R, U, ⟨hR, fun X ↦ (hUQ X).1, fun X ↦ (hUQ X).2⟩, ?_, hUW,
    fun a ν ↦ y a ν + (z - (z₀.1, z₀.2)),
    fun a ↦ (hy a).add_sub hzs.symm hzt.symm, P, K, V, Dl, ι, ιS,
    fun a ↦ ⟨hK a, hfull a⟩, fun a ha ↦ (not_not.1 ha).1,
    fun a d hd c ↦ by rw [(hfull a).sphere_eq, (hK a).sphere_eq d hd c],
    fun X ↦ (hcov X).imp_left fun ⟨a, _, ⟨d, hd, c, hc⟩, h⟩ ↦ ⟨a, d, hd, c, hc ▸ h⟩⟩
  · -- The energies over the joined tree, regrouped over the components and their descendants.
    rw [(hUW.hasSphereSum_sigma_finset_sigma_subtype (V := fun _ d ↦ u d)).sum_energy]
    refine Finset.sum_congr rfl fun a ha ↦ hD z ⟨a, ?_⟩
    simpa [rootComponentsAt_congr hzs hzt] using ha

open Classical in
/-- **The energies of the sphere components and a tree of spheres at every point of every
level.** There is a positive function `δ₀` on the simplex with the following property.

Let `x ν` be trajectories with levels `j : Fin N`, the level `j` on the cylinder `c ν j` with the
shift `τ ν j`, such that the points `(x ν).flowLine (c ν j) (τ ν j)` tend to the point `ℓ j 0` of
a flow line, and the shifted cylinders `(s, t) ↦ (x ν).cylinderMap (c ν j) (τ ν j + s, t)`
converge to `v j`, locally uniformly after `e`, off the translates of a finite set `Z j` of points
of `ℝ × [0, 1)`, with masses `m j` at these points as in `Limit/CylinderBubbling.lean`. Then there
are positive `η₁ j` with the following property, for every strictly monotone `χ : ℕ → ℕ`.

Let `T j z`, for `z ∈ Z j`, be trees of spheres of the shifted cylinders of the level `j` of
`x (χ ν)` at `z`, balanced for some `η j < η₁ j`, stable and attached. Let the sphere components
of `x ν` form the forest `Fin k` with parent map `p` through `f ν`, let `g ν a` be
pseudoholomorphic Möbius maps sending `∞` to the node of `f (χ ν) a` toward its parent, and let
`L a` be a limit of the components `f (χ ν) a` read through `g ν a`, for gaps below
`δ₀ (L a).b₀`, that does not bubble at `∞`, and such that the values of `f ν a` at that node
tend to `(L a).w₀ ∞` along the whole sequence. Let the point of every child of `f (χ ν) a` on
`f (χ ν) a`, read through `g ν a`, lie in the open unit disc of the affine chart. Let the
component `a` be attached
to the cylinder `c ν (i a)` at points whose coordinates `(s, t)` satisfy `s - τ ν (i a) → s₀ a`
and `t → t₀ a`. Write `D a` for the sum, over `a` and its descendants `d`, of the energy of the
limit sphere `(L d).w₀` plus the masses of the bubbling points of `L d`; and, for a level `j` and
a point `z`, write `A` for the set `rootComponentsAt p i s₀ t₀ j z` of root components `a` of the
forest with `i a = j`, `s₀ a = z.1` and `t₀ a` the class of `z.2`.

Then there are, for every component `d`, a tree `S d` of `L d` with spheres `u d`, with its
trees at the bubbling points (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), and one strictly
increasing `φ`, the same for every point of every level, such that, for every level `j`
and point `z`:

* the sum over `a ∈ A` of the energies of `f (χ ν) a` and of its descendants tends to
  `∑ a ∈ A, D a`;
* if `z ∈ Z j`, there is a tree rooted at `z` of attached, smooth,
  `σ.J ((ℓ j).curve z.1)`-holomorphic spheres, whose root sphere takes at `∞` the value of the root
  sphere of `T j z` there, on which every level with a constant sphere has at least two children
  (`BubbleLevelTree.IsStablePseudoholomorphic`),
  whose energies add up to `m j z + ∑ a ∈ A, D a`, whose non-constant spheres correspond one to
  one, maps included, to those of `T j z` together with those of the `u d`, for `a ∈ A` and its
  descendants `d` (`HasSameSpheres`); and there are lifts `y a` of the attachment points of the
  `a ∈ A`, shifted by `τ ν j`, tending to `z` (`TrajectoryDomain.IsAttachmentLift`), such that the
  following holds. The root components
  `a ∈ A` with `P a` have merged trees `K a` with embeddings `ι a d` of the levels of a set
  `E a d` of levels of `S d`, for `d` equal to `a` or a descendant of it
  (`BubbleLevelTree.IsMergedTree`), and the trees `K a` are full subtrees of the tree at `z`
  through embeddings `ιS a` (`BubbleLevelTree.IsFullSubtreeEmbedding`); for the others, every
  sphere `u d` of `a` and its descendants `d` is constant. Every level of the tree at `z` is
  `ιT c` for a level `c` of `T j z`, with its sphere, or is `ιS a (ι a d c)`, with the sphere
  `u d c`, for a level `c` of `S d`, `a ∈ A` with `P a` and `d` equal to `a` or a descendant of
  it, or is a constant level of a tree of rescaled differences along `φ`
  (`BubbleLevelTree.IsConstRescaledLevel`), in the indexing of `x ∘ χ`, whose points are readings
  of the `y a` at a level or in a neck of `T j z`, or centres of `T j z`
  (`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckPoint`), as in
  `exists_pos_forall_exists_bubbleLevelTree_isConstRescaledLevel_of_parent_eq_none` (with the
  divergence in a neck along `φ`), or points
  of the children of some `a ∈ A` with `P a` or of a descendant (`Trajectory.IsMergedTreePoint`),
  as in `exists_pos_forall_exists_strictMono_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`;
  such a level from a source at a level `c` or in the neck above a level `n` of `T j z` has the
  constant value `(T j z).sphere c` at the base point of its tree of rescaled differences, a
  point that is not a bubbling point of `c`, or `(T j z).sphere n ∞` with base point
  `(T j z).w n`; the set of the points of its tree of rescaled differences has the placed lifts
  of its source along `φ` (`TauCeti.SmoothTwoForm.BubbleTreeLevels.HasPlacedLifts`): the reading
  at `c` of the lift `y a ∘ χ` of every `a` with `P a` whose readings share, along a further
  subsequence, the limit of a point of the tree, and, from the neck above `n`, the centre
  `(T j z).s' n` and every such lift placed in that neck;
* if `(z.1, fract z.2) ∉ Z j`, either there is such a tree whose root sphere takes the value
  `v j z` at `∞`, whose energies add up to `∑ a ∈ A, D a`, and whose non-constant spheres
  correspond one to one, maps included, to those of the `u d`, for `a ∈ A` and its descendants
  `d`, with lifts `y a`, merged trees `K a` and embeddings `ιS a` as at a bubbling point, such
  that every level of the tree is `ιS a (ι a d c)`, with the sphere `u d c`, as there, or is a
  constant level of a tree of rescaled differences along the same `φ`, in the indexing of
  `x ∘ χ`, whose points are readings `fun ν ↦ y a (χ ν)` of the lifts of the `a ∈ A` with
  `P a`, its constant sphere then taking the value of `v j` at the base point of its tree of
  rescaled differences, and that tree having the reading of the lift of every `a ∈ A` with `P a`
  among its points (`BubbleLevelTree.IsConstRescaledLevelWithPoints`), or points of the
  children of some `a ∈ A` with `P a` or of a descendant
  (`Trajectory.IsMergedTreePoint`); or, for every `a ∈ A`, `D a = 0` and every sphere `u d` of
  `a` and its descendants `d` is constant. -/
theorem exists_pos_forall_tendsto_sum_isAncestor_and_exists_bubbleLevelTree_or_eq_zero {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃N : ℕ⦄
        ⦃c : ∀ ν, Fin N → Fin ((x ν).domain.length + 1)⦄ ⦃τ : ℕ → Fin N → ℝ⦄
        ⦃ℓ : Fin N → SimplexFlowLine n⦄ ⦃Z : Fin N → Finset (ℝ × ℝ)⦄ ⦃v : Fin N → ℝ × ℝ → M⦄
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
      (∀ j, TendstoLocallyUniformlyOn
        (fun ν ↦ e ∘ fun y : ℝ × ℝ ↦ (x ν).cylinderMap (c ν j) (τ ν j + y.1, y.2)) (e ∘ v j)
        atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j}) →
      ∃ η₁ : Fin N → ℝ, (∀ j, 0 < η₁ j) ∧ ∀ ⦃η : Fin N → ℝ⦄, (∀ j, η j < η₁ j) →
      ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
      ∀ (T : ∀ j, ∀ z ∈ Z j, SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun ν w ↦ σ.flowLineHamiltonian ((x (χ ν)).flowLine (c (χ ν) j))
            (τ (χ ν) j + w.1, w.2))
          (σ.J ((ℓ j).curve z.1)) e
          (fun ν w ↦ (x (χ ν)).cylinderMap (c (χ ν) j) (τ (χ ν) j + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m j z)),
      (∀ j z hz, (T j z hz).IsBalancedStableAttached (η j)) →
      ∀ ⦃k : ℕ⦄ ⦃p : Fin k → Option (Fin k)⦄
        ⦃f : ∀ ν, Fin k ≃ {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ ν a, (x ν).domain.parent (f ν a) = (p a).map (f ν)) →
      ∀ ⦃i : Fin k → Fin N⦄ ⦃s₀ : Fin k → ℝ⦄ ⦃t₀ : Fin k → AddCircle (1 : ℝ)⦄,
      (∀ a, (∀ ν, (x ν).domain.attachedIndex (f ν a) = c ν (i a)) ∧
        Tendsto (fun ν ↦ (OnePoint.cylinderCoord
          ((x ν).domain.attachmentPoint (f ν a))).1 - τ ν (i a)) atTop (𝓝 (s₀ a)) ∧
        Tendsto (fun ν ↦ (OnePoint.cylinderCoord
          ((x ν).domain.attachmentPoint (f ν a))).2) atTop (𝓝 (t₀ a))) →
      ∀ ⦃g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν a, g ν a ∞ =
          (flagPoint (x (χ ν)).domain.data ((x (χ ν)).domain.parentDart (f (χ ν) a))).2 ∧
        IsPseudoholomorphic OnePoint.almostComplexStructure
          OnePoint.almostComplexStructure (g ν a)) →
      ∀ ⦃δ : ℝ⦄ ⦃η' : Fin k → ℝ⦄ (L : ∀ a, SphereBubbleTreeLimit (γx := fun _ ↦ γx)
        (γy := fun _ ↦ γy) (β := fun _ ↦ β) e δ (η' a) (fun ν ↦ x (χ ν)) (fun ν ↦ f (χ ν) a)
        (fun ν ↦ g ν a)),
      (∀ a, η' a < δ₀ (L a).b₀) → (∀ a, (0 : ℝ × ℝ) ∉ (L a).atInfty.Z) →
      (∀ ν a b, p b = Option.some a → ∃ z : ℂ, ‖z‖ < 1 ∧
        (g ν a).symm ((x (χ ν)).domain.flagPointToward (f (χ ν) a) (f (χ ν) b)) = z) →
      (∀ a, Tendsto (fun ν ↦ (x ν).sphereMap (f ν a).property
        (flagPoint (x ν).domain.data ((x ν).domain.parentDart (f ν a))).2) atTop
        (𝓝 ((L a).w₀ ∞))) →
      ∃ (S : Fin k → BubbleLevelTree 0) (u : ∀ d, (S d).ι → OnePoint ℂ → M),
      (∀ d, (L d).IsBubbleLevelTreeOf (S d) (u d)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j (z : ℝ × ℝ),
      Tendsto (fun ν ↦ ∑ a ∈ rootComponentsAt p i s₀ t₀ j z,
          ∑ d with IsAncestor p a d, (x (χ ν)).sphereEnergy (f (χ ν) d).property) atTop
        (𝓝 (∑ a ∈ rootComponentsAt p i s₀ t₀ j z,
          ∑ d with IsAncestor p a d, (L d).totalEnergy)) ∧
      (∀ hz : z ∈ Z j, ∃ (R : BubbleLevelTree z) (U : R.ι → OnePoint ℂ → M),
        R.IsStablePseudoholomorphic (σ.J ((ℓ j).curve z.1)) U
          ((T j z hz).sphere (T j z hz).root ∞) ∧
        ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
            OnePoint.almostComplexStructure
            (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
          m j z + ∑ a ∈ rootComponentsAt p i s₀ t₀ j z,
            ∑ d with IsAncestor p a d, (L d).totalEnergy ∧
        HasSameSpheres U (Sum.elim (T j z hz).sphere (Sigma.uncurry
          fun a : rootComponentsAt p i s₀ t₀ j z ↦
            Sigma.uncurry fun d : {d // IsAncestor p a.val d} ↦ u d)) ∧
        ∃ y : rootComponentsAt p i s₀ t₀ j z → ℕ → ℝ × ℝ,
          (∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (x ν).domain) (fun ν ↦ f ν a.val)
              (fun ν ↦ τ ν j) z (y a)) ∧
        ∃ ιT : (T j z hz).ι ↪ R.ι, (∀ c, U (ιT c) = (T j z hz).sphere c) ∧
        ∃ (P : rootComponentsAt p i s₀ t₀ j z → Prop)
          (K : {a // P a} → BubbleLevelTree 0) (V : ∀ a, (K a).ι → OnePoint ℂ → M)
          (E : {a // P a} → ∀ d, Set (S d).ι) (ι : ∀ a d, E a d ↪ (K a).ι)
          (ιS : ∀ a, (K a).ι ↪ R.ι),
          (∀ a, (K a).IsMergedTree (σ.J (L a.val.val).b₀) (V a) ((L a.val.val).w₀ ∞) p a.val.val u
              (fun d ↦ (L d).w₀) (E a) (ι a) ∧
            R.IsFullSubtreeEmbedding U (K a) (V a) (ιS a)) ∧
          (∀ a, ¬P a → ∀ d, IsAncestor p a.val d → ∀ c, ∃ m, u d c = fun _ ↦ m) ∧
          (∀ a d, IsAncestor p a.val.val d → ∀ c, U (ιS a (ι a d c)) = u d c) ∧
          ∀ X, (∃ c, ιT c = X) ∨
          (∃ (a : {a // P a}) (d : Fin k), IsAncestor p a.val.val d ∧ ∃ c, ιS a (ι a d c) = X) ∨
          R.IsConstRescaledLevelWithPoints U φ (Sum.elim
            ((T j z hz).IsLevelOrNeckPoint (fun a ν ↦ y a (χ ν)) φ)
            fun s : Σ _ : {a // P a}, MergedTreeSource S ↦
              IsMergedTreePoint (fun ν ↦ x (χ ν)) p (fun ν ↦ f (χ ν)) g L S u s.1.val.val s.2)
            (Sum.elim (T j z hz).IsLevelOrNeckValue fun _ _ _ ↦ True)
            (Sum.elim ((T j z hz).HasPlacedLifts (fun a ν ↦ y a (χ ν)) P φ) fun _ _ ↦ True) X) ∧
      ((z.1, Int.fract z.2) ∉ Z j →
        (∃ (R : BubbleLevelTree z) (U : R.ι → OnePoint ℂ → M),
          R.IsStablePseudoholomorphic (σ.J ((ℓ j).curve z.1)) U (v j z) ∧
          ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
              OnePoint.almostComplexStructure
              (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
            ∑ a ∈ rootComponentsAt p i s₀ t₀ j z,
              ∑ d with IsAncestor p a d, (L d).totalEnergy ∧
          HasSameSpheres U (Sigma.uncurry
            fun a : rootComponentsAt p i s₀ t₀ j z ↦
              Sigma.uncurry fun d : {d // IsAncestor p a.val d} ↦ u d) ∧
          ∃ y : rootComponentsAt p i s₀ t₀ j z → ℕ → ℝ × ℝ,
            (∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (x ν).domain) (fun ν ↦ f ν a.val)
                (fun ν ↦ τ ν j) z (y a)) ∧
          ∃ (P : rootComponentsAt p i s₀ t₀ j z → Prop)
            (K : {a // P a} → BubbleLevelTree 0) (V : ∀ a, (K a).ι → OnePoint ℂ → M)
            (E : {a // P a} → ∀ d, Set (S d).ι) (ι : ∀ a d, E a d ↪ (K a).ι)
            (ιS : ∀ a, (K a).ι ↪ R.ι),
            (∀ a, (K a).IsMergedTree (σ.J (L a.val.val).b₀) (V a) ((L a.val.val).w₀ ∞) p
                a.val.val u (fun d ↦ (L d).w₀) (E a) (ι a) ∧
              R.IsFullSubtreeEmbedding U (K a) (V a) (ιS a)) ∧
            (∀ a, ¬P a → ∀ d, IsAncestor p a.val d → ∀ c, ∃ m, u d c = fun _ ↦ m) ∧
            (∀ a d, IsAncestor p a.val.val d → ∀ c, U (ιS a (ι a d c)) = u d c) ∧
            ∀ X, (∃ (a : {a // P a}) (d : Fin k), IsAncestor p a.val.val d ∧
                ∃ c, ιS a (ι a d c) = X) ∨
              R.IsConstRescaledLevelWithPoints U φ (Sum.elim
                (fun (_ : Unit) w ↦ ∃ a, P a ∧ (fun ν ↦ y a (χ ν)) = w)
                fun s : Σ _ : {a // P a}, MergedTreeSource S ↦
                  IsMergedTreePoint (fun ν ↦ x (χ ν)) p (fun ν ↦ f (χ ν)) g L S u s.1.val.val
                    s.2) (Sum.elim (fun (_ : Unit) wQ m ↦ m = v j wQ) fun _ _ _ ↦ True)
                (Sum.elim (fun _ W ↦ ∀ a, P a → (fun ν ↦ y a (χ ν)) ∈ W) fun _ _ ↦ True) X) ∨
        ∀ a ∈ rootComponentsAt p i s₀ t₀ j z,
          ∑ d with IsAncestor p a d, (L d).totalEnergy = 0 ∧
          ∀ d, IsAncestor p a d → ∀ c, ∃ m, u d c = fun _ ↦ m) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨δ₀, hδ₀, HF⟩ :=
    exists_pos_forall_exists_strictMono_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero σ
      (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x N c τ ℓ Z v m hℓ hZ hvper hvint hm hw ↦ ?_⟩
  -- The thresholds of the trees of the bubbling points, level by level. The shifted cylinders
  -- converge pointwise off the translates of `Z j`, as `e` is an embedding.
  have hind : Topology.IsInducing e := (he.continuous.isClosedEmbedding he_inj).isInducing
  choose η₁ hη₁ HB using fun j : Fin N ↦
    exists_pos_forall_exists_bubbleLevelTree_isConstRescaledLevel_comp_of_parent_eq_none σ
    (x := x) (i := fun ν ↦ c ν j) (c := fun ν ↦ τ ν j) he he_inj (hℓ j) (hZ j) (hvper j)
    (hvint j) (hm j) fun y hy ↦ hind.tendsto_nhds_iff.2 ((hw j).tendsto_at hy)
  refine ⟨η₁, hη₁, fun η hη χ hχ T hT k p f hp i s₀ t₀ hlev g hg δ η' L hη' hL0 hdisc hL ↦ ?_⟩
  -- The merged tree of every component and its descendants along `x ∘ χ`, or sums `0`.
  obtain ⟨S, u, hSu, φF, hφF, hF⟩ := HF (x := fun ν ↦ x (χ ν)) (f := fun ν ↦ f (χ ν))
    (fun ν ↦ hp (χ ν)) hg L hη' hL0 hdisc
    fun a ↦ ((hL a).comp hχ.tendsto_atTop).congr fun ν ↦ by rw [comp_apply, (hg ν a).1]
  refine ⟨S, u, hSu, ?_⟩
  -- The root components at a point `z` of a level `j`.
  set B : Fin N → ℝ × ℝ → Type := fun j z ↦ rootComponentsAt p i s₀ t₀ j z
  choose hroot hidx hs ht hb₀ using
    rootComponent_parent_eq_none_and_tendsto σ hℓ hp hlev hχ L (g := g)
  set D : Fin k → ℝ := fun a ↦ ∑ d with IsAncestor p a d, (L d).totalEnergy
  -- The energy summed over the fixed trees of a component and its descendants is `D a`.
  have hD (j z) (a : B j z) : ∑ d with IsAncestor p a d, ∑ c, ω.energy (σ.J ((ℓ j).curve z.1))
      OnePoint.almostComplexStructure (complexCurveOrientation ℂ (OnePoint ℂ)) (u d c) = D a :=
    hb₀ j z a ▸ sum_isAncestor_sum_energy_eq_sum_totalEnergy σ (fun ν ↦ hp (χ ν)) L hSu a
  -- The root components at a bubbling point with a merged tree, their trees and embeddings.
  set P : ∀ j z, B j z → Prop := fun j z a ↦
    ¬ ((∀ d, IsAncestor p a d → ∀ c, ∃ m, u d c = fun _ ↦ m) ∧
      HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M)
        fun φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c))
  choose K V Dl ι hK hKcov using fun j z (a : {a // P j z a}) ↦ (hF _).resolve_right a.property
  -- One refinement `ψ₀` of `φF` for the finitely many bubbling points and for the lifts of the
  -- points `(s₀ a, t₀ a)` of the levels `i a`. Along further refinements only the subsequence of
  -- the account of the levels moves. `G` and `G'` are found by unification with the goal.
  refine (extraction_forall_of_finite (ι := (Σ j, Z j) ⊕ Fin k)
      (P := (fun (G : ∀ j, ∀ z ∈ Z j, (ℕ → ℕ) → Prop) (G' : Fin N → ℝ × ℝ → (ℕ → ℕ) → Prop)
          w ψ ↦ match w with
        | .inl ⟨j, z, hz⟩ => G j z hz ψ
        | .inr a => ∀ j (z : ℝ × ℝ), i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2 → G' j z ψ) _ _)
      ?_ ?_).elim fun ψ₀ ⟨hψ₀, hP⟩ ↦
    ⟨φF ∘ ψ₀, hφF.comp hψ₀, fun j z ↦ ⟨tendsto_finsetSum _ fun a _ ↦
      tendsto_finsetSum _ fun d _ ↦ (L d).tendsto_sphereEnergy_totalEnergy,
      fun hz ↦ hP (.inl ⟨j, z, hz⟩),
      if hA : ∃ a, i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2 then hA.elim fun a ↦ hP (.inr a) j z
      else fun _ ↦ .inr fun a ha ↦ (hA ⟨a, (mem_rootComponentsAt.1 ha).2⟩).elim⟩⟩
  · rintro (⟨j, z, hz⟩ | a) ψ hψ
    · -- At one bubbling point: hang the merged trees on the tree of the limit cylinder at `z`,
      -- along the refinement `φF ∘ ψ`.
      obtain ⟨y, hy, -⟩ := TrajectoryDomain.exists_injective_tendsto_lift_of_parent_eq_none
        (v := fun (a : B j z) ν ↦ f ν a) (fun ν ↦ (f ν).injective.comp Subtype.val_injective)
        (hroot j z) (hidx j z) (hs j z) (ht j z) rfl
      obtain ⟨R, U, hU, hUsum, hUW, φ, hφ, ιT, ιS, hιT, hιS, hcov⟩ := HB j (hη j) hχ hz
        (T j z hz) (hT j z hz) (fun ν ↦ (f ν).injective.comp Subtype.val_injective) (hroot j z)
        (hidx j z) hy (fun a ↦ hL a) (hφF.comp hψ) (fun a ↦ L a) (P := P j z) (S := K j z)
        (V := V j z) (W := fun a ↦ Sigma.uncurry fun d : {d // IsAncestor p a.val d} ↦ u d)
        (Q := fun a X ↦ ∃ d, IsAncestor p a.val.val d ∧ ∃ c, ι j z a d c = X)
        (fun a ↦ ⟨(hK j z a).toIsStablePseudoholomorphic, (hK j z a).hasSameSpheres,
          (hK j z a).hasSameSpheres.hasSphereSum_sigma_subtype,
          fun X ↦ (hKcov j z a X).imp_right (·.comp_strictMono hψ)⟩)
        fun a ha ↦ ⟨fun ⟨⟨d, hd⟩, c⟩ ↦ (not_not.1 ha).1 d hd c, (not_not.1 ha).2⟩
      refine ⟨φ, hφ, R, U, hU, ?_, hUW, y, hy, ιT, hιT, P j z, K j z, V j z,
        Dl j z, ι j z, ιS, fun a ↦ ⟨hK j z a, hιS a⟩, fun a ha ↦ (not_not.1 ha).1,
        fun a d hd c ↦ by rw [(hιS a).sphere_eq, (hK j z a).sphere_eq d hd c],
        fun X ↦ (hcov X).imp id
          (Or.imp_left fun ⟨a, _, ⟨d, hd, c, hc⟩, h⟩ ↦ ⟨a, d, hd, c, hc ▸ h⟩)⟩
      simpa only [hUsum, hD] using congrArg (m j z + ·) (Finset.sum_coe_sort _ D)
    · -- At the lifts of the point `(s₀ a, t₀ a)` of the level `i a` that do not bubble.
      exact (exists_strictMono_forall_bubbleLevelTree_or_eq_zero_of_notMem σ he he_inj hℓ hvper hw
        hχ hp hlev (fun ν a ↦ (hg ν a).1) L hL0 hSu hφF hF (i a) (s₀ a) (t₀ a) hψ).imp
        fun _ h ↦ ⟨h.1, fun j z ⟨hj, hs', ht'⟩ ↦ hj ▸ h.2 z hs' ht'⟩
  · rintro (⟨j, z, hz⟩ | a) ψ ψ' hψ' h
    · -- Along a further refinement, only the account of the levels changes, and it carries over.
      obtain ⟨R, U, hU, hUsum, hUW, y, hy, ιT, hιT, P, K, V, E, ι, ιS, hK, hP0, hιS, hcov⟩ := h
      exact ⟨R, U, hU, hUsum, hUW, y, hy, ιT, hιT, P, K, V, E, ι, ιS, hK, hP0, hιS,
        fun X ↦ (hcov X).imp_right (Or.imp_right fun hX ↦ (hX.comp_strictMono hψ').mono id
          (Sum.forall.2 ⟨fun _ _ hw ↦ hw.comp_tendsto hψ'.tendsto_atTop, fun _ _ ↦ id⟩)
          (fun _ _ _ ↦ id) (Sum.forall.2 ⟨fun _ _ hZ ↦ hZ.comp_strictMono hψ', fun _ _ ↦ id⟩))⟩
    · -- The same at the lifts of a point that does not bubble.
      exact fun j z hz hZ ↦ (h j z hz hZ).imp
        (fun ⟨R, U, hU, hUs, hUW, y, hy, P, K, V, E, ι, ιS, hK, hP0, hιS, hcov⟩ ↦
          ⟨R, U, hU, hUs, hUW, y, hy, P, K, V, E, ι, ιS, hK, hP0, hιS,
            fun X ↦ (hcov X).imp_right (·.comp_strictMono (φ := φF ∘ ψ) hψ')⟩) id

end SymplecticGeometry.Floer.Trajectory

end
