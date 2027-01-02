/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingPointTree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentLimits.Basic

/-!
# Where the levels of the trees at the points of a level come from

For the limits `h : Trajectory.SphereComponentLimits` of the sphere components of a sequence of
trajectories (`Limit/SphereComponentLimits/Basic.lean`), this file defines the predicates that
say, for a tree `R` of spheres at a point `z` of a level `j`, which trees each level of `R` comes
from. Such a tree comes with lifts to the plane of the attachment points of the root components at
`z`, and with embeddings of levels of the trees `h.S d` of those roots and of their descendants;
at a bubbling point, also with an embedding of the levels of the tree `T` of the shifted cylinders
there. Every level of `R` is then an image under one of these embeddings, or a constant level of a
tree of rescaled differences whose points all come from one source: readings of the lifts at a
level or in a neck of `T`, the lifts themselves, or points of the merged tree of a root. The
predicates also record which lifts are among the points of such a tree: those of the roots with a
non-constant sphere below them (`Floer.HasNonconstSphereBelow`), which on stable
trajectories are all the roots.

The predicates are those of the fields `exists_of_mem` and `of_notMem` of
`Trajectory.SphereComponentTrees` (`Limit/SphereComponentTrees/Basic.lean`).

## Main definitions

* `Trajectory.SphereComponentLimits.IsLevelSourceOfMem`,
  `Trajectory.SphereComponentLimits.IsLevelSourceOfNotMem`: where each level of a tree at a
  bubbling point, or at a point that does not bubble, comes from; they are carried along
  surjective full subtree embeddings (`map_isFullSubtreeEmbedding`) and along subsequences
  (`compStrictMono`).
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

## Main results

* `Trajectory.SphereComponentLimits.IsLevelSourceOfNotMem.exists_forall_mem_of_isStable`: on
  stable trajectories, the tree of rescaled differences behind a constant level from the lifts at
  a point that does not bubble has every lift among its points, and at a bubbling point every
  lift placed at its source (`IsLevelSourceOfMem.exists_forall_mem_of_isStable`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree), where trees at one point are merged.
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

namespace SphereComponentLimits

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]

variable {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {e : M → F} {δ : ℝ}
  {y : ℕ → Trajectory σ γx γy β} {N : ℕ} {c : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)}
  {τ : ℕ → Fin N → ℝ}

variable (h : SphereComponentLimits e δ y c τ) {χ : ℕ → ℕ} (hχ : StrictMono χ)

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
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.HasPlacedLifts`) of the roots `a` with a non-constant
sphere below them (`HasNonconstSphereBelow`); nothing is recorded of the set of points for the other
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
          (Sum.elim (T.HasPlacedLifts Y (fun a ↦ Floer.HasNonconstSphereBelow h.p h.u a.val) id)
            fun _ _ ↦ True) X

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
            (Sum.elim (T.HasPlacedLifts Y (fun a ↦ Floer.HasNonconstSphereBelow h.p h.u a.val) id)
              fun _ _ ↦ True) X :=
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
and that tree has among its points every `Y a` for which `a` has a non-constant sphere below it
(`HasNonconstSphereBelow`); a root `a` below which every sphere is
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
          (Sum.elim (fun (_ : Unit) W ↦ ∀ a, Floer.HasNonconstSphereBelow h.p h.u a.val → Y a ∈ W)
            fun _ _ ↦ True) X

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
            (Sum.elim (fun (_ : Unit) W ↦ ∀ a, Floer.HasNonconstSphereBelow h.p h.u a.val → Y a ∈ W)
              fun _ _ ↦ True) X :=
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
      (Sum.forall.2 ⟨fun _ _ hZ ↦ ((hZ.comp_strictMono hχ).compStrictMono hχ hP).mono
        fun _ ↦ (hasNonconstSphereBelow_compStrictMono h hχ).1, fun _ _ _ ↦ trivial⟩)))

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
          (Sum.forall.2 ⟨fun _ _ hZ a ha ↦
            ⟨_, hZ a ((hasNonconstSphereBelow_compStrictMono h hχ).1 ha), rfl⟩,
            fun _ _ _ ↦ trivial⟩)⟩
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
on stable trajectories every root is such a root (`hasNonconstSphereBelow_of_isStable`). -/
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
      hZ.mono fun a _ ↦ h.hasNonconstSphereBelow_of_isStable hω hy a.val, fun _ _ _ ↦ trivial⟩)⟩

/-- **On stable trajectories, every lift is a point of the tree behind a ghost level.** Let `ω`
be closed, `M` be compact and Hausdorff, and every `y ν` be stable. If the levels of a tree `R`
at a point that does not bubble come from where `IsLevelSourceOfNotMem` says, then, with the
same lifts `Y a` and embeddings `ιE a d`, the tree of rescaled differences behind each constant
level whose source is the `Y a` has every `Y a` among its points, and not only those of the
roots `a` below which some sphere is not constant: on stable trajectories every root is such a
root (`hasNonconstSphereBelow_of_isStable`). -/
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
      hW a (h.hasNonconstSphereBelow_of_isStable hω hy a.val), fun _ _ _ ↦ trivial⟩)⟩

/-! ### The same, with one choice of witnesses for the constant rescaled levels -/

variable (h)

/-- **Ghost levels from distinct sources on one component are eventually apart.** For sources of
the points of trees of rescaled differences, centres `c`, `c'` and scales `ε`, `ε'` of two levels,
and points `w`, `w'` of the plane, the relation says: if both sources are sources `⟨a, t⟩` and
`⟨a', t'⟩` of points of merged trees, with `t ≠ t'` on one component
`t.component = t'.component`, then the points of the two ghost levels (`ghostLevelPoint`) from the
sources read along `χ₀` are eventually distinct. It says nothing of any other pair of sources.

The comparison is made on the component `h.f ν t.component` itself, where `h.g ν t.component`
carries both points, and not in the plane of a chart: the readings of distinct levels of a tree
`h.S d` are affine in the affine chart at some levels and in the chart at `∞` at others
(`levelRescale`, `BubbleLevelTree.ReadingsAndCentres`), so that a rescaling read through one level
is in general not a rescaling in the frame of another, and `NonequivRescalings` does not compare
them. Distinct sources with one `t`, such as `⟨a, t⟩` and `⟨a', t⟩`, give the same points, hence
the hypothesis `t ≠ t'`. No restriction is put on `w` and `w'`: for a source `⟨d, c₀, Rd, q⟩`
the point is a mere choice only where the rescaled point is not the reading of a point of `ℂ`,
and the readings of a `BubbleLevelTree.ReadingsAndCentres` are onto the plane at the root and,
where the scales are nonzero, at the other levels
(`BubbleLevelTree.ReadingsAndCentres.surjective_R_root`, `surjective_R_fA`, `surjective_R_fB`). -/
def GhostLevelPointsEventuallyNe (χ₀ : ℕ → ℕ) {σ' κ : Type*}
    (s : σ' ⊕ (Σ _ : κ, MergedTreeSource h.S)) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ)
    (s' : σ' ⊕ (Σ _ : κ, MergedTreeSource h.S)) (c' : ℕ → ℝ × ℝ) (ε' : ℕ → ℝ) (w' : ℝ × ℝ) :
    Prop :=
  ∀ ⦃a t a' t'⦄, s = .inr ⟨a, t⟩ → s' = .inr ⟨a', t'⟩ → t.component = t'.component → t ≠ t' →
    ∀ᶠ ν in atTop,
      h.ghostLevelPoint (t.comp χ₀) c ε w ν ≠ h.ghostLevelPoint (t'.comp χ₀) c' ε' w' ν

theorem ghostLevelPointsEventuallyNe_def (χ₀ : ℕ → ℕ) {σ' κ : Type*}
    (s : σ' ⊕ (Σ _ : κ, MergedTreeSource h.S)) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ)
    (s' : σ' ⊕ (Σ _ : κ, MergedTreeSource h.S)) (c' : ℕ → ℝ × ℝ) (ε' : ℕ → ℝ) (w' : ℝ × ℝ) :
    h.GhostLevelPointsEventuallyNe χ₀ s c ε w s' c' ε' w' ↔
      ∀ ⦃a t a' t'⦄, s = .inr ⟨a, t⟩ → s' = .inr ⟨a', t'⟩ → t.component = t'.component → t ≠ t' →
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
component `t.component = t'.component`, the points on that component of two distinct levels of `G`
read from them (`ghostLevelPoint`, with the sources read along `χ₀`), at points of their planes
other than the places of their children, are eventually distinct. This is stated on the component
and not in a chart, since the readings of distinct levels of a tree `h.S d` need not be
rescalings of one another in any one chart; it is the form in which the points of the ghost levels
are compared on the components. The sources `T.IsLevelOrNeckPoint Y id` do not lie on a
component, and nothing is asked of them here.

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
              (fun a ↦ Floer.HasNonconstSphereBelow h.p h.u a.val) id) fun s ↦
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
                (fun a ↦ Floer.HasNonconstSphereBelow h.p h.u a.val) id) fun s ↦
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
which `a` has a non-constant sphere below it (`HasNonconstSphereBelow`). The differences are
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
          (Sum.elim (fun (_ : Unit) W ↦ ∀ a, Floer.HasNonconstSphereBelow h.p h.u a.val → Y a ∈ W)
            fun s ↦ IsOutsideChildBubbles y h.p (fun ν ↦ h.f ν) h.g h.S (s.2.comp χ₀)) G ∧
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
          (Sum.elim (fun (_ : Unit) W ↦ ∀ a, Floer.HasNonconstSphereBelow h.p h.u a.val → Y a ∈ W)
            fun s ↦ IsOutsideChildBubbles y h.p (fun ν ↦ h.f ν) h.g h.S (s.2.comp χ₀)) G ∧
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
        (fun _ _ hZ ↦ ((hZ.comp_strictMono hχ).compStrictMono hχ hP).mono
          fun _ ↦ (hasNonconstSphereBelow_compStrictMono h hχ).1) id), hX⟩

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
        (fun _ _ hZ a ha ↦ ⟨_, hZ a ((hasNonconstSphereBelow_compStrictMono h hχ).1 ha), rfl⟩)
        id), hX⟩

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

end SymplecticGeometry.Floer.Trajectory

end
