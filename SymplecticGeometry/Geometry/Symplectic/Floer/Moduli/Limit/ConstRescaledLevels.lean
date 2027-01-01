/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeLevelSources
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.NonequivRescalings

/-!
# One choice of witnesses for a set of constant rescaled levels

A level of a tree `R` of bubble levels is a constant level of a tree of rescaled differences
(`SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevel`, in
`Limit/BubbleTreeLevelSources.lean`) when it is the image of a level of such a tree. This file
chooses these witnesses once for a whole set `G` of levels, so that conditions relating the
levels of distinct trees can be stated, and carries such a choice along subsequences, reindexings,
weaker sources and embeddings as full subtrees.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.ConstRescaledLevels`,
  `SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevels`: the witnesses of
  `IsConstRescaledLevel` chosen once for a whole set `G` of levels, with rescalings related by
  `SymplecticGeometry.Floer.NonequivRescalings` for any two distinct levels that come from trees
  with the same source.
* `SymplecticGeometry.Floer.BubbleLevelTree.ConstRescaledLevelsAcross`,
  `SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevelsAcross`: one choice of witnesses
  as in `ConstRescaledLevels` that moreover relates, by a relation `D` given as a parameter, any
  two distinct levels of trees with distinct sources, with their centres and scales, at points
  of their planes away from the bubbling points of their children.
* `SymplecticGeometry.Floer.BubbleLevelTree.ConstRescaledLevelsWithPoints`,
  `SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevelsWithPoints`: one choice of
  witnesses as in `ConstRescaledLevels` whose trees moreover have their sets of points related to
  their sources by a given relation `A`, as `IsConstRescaledLevelWithPoints` says for one level.
* `SymplecticGeometry.Floer.BubbleLevelTree.ConstRescaledLevelsAcrossWithPoints`,
  `SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevelsAcrossWithPoints`: both at once,
  one choice of witnesses that relates distinct sources by `D` and records the points by `A`.

## Main results

* `IsPlacedConstLevelsMap.isConstRescaledLevelsAcrossWithPoints`: the images of the levels of
  one tree of rescaled differences have one choice of witnesses that relates distinct sources by
  any `D` and records its points. Such a choice has the transport lemmas `subset`,
  `comp_strictMono`, `of_comp`, `reindex`, `mono` and `map_isFullSubtreeEmbedding` in the
  namespace `IsConstRescaledLevelsAcrossWithPoints`, with the hypothesis on `D` that each needs
  and the relation on the set of points carried along the map on points as for
  `IsConstRescaledLevelWithPoints`.
* The other three forms are the cases of the relation that always holds for `D`, for `A`, or for
  both (`isConstRescaledLevelsAcrossWithPoints_true_iff_across`,
  `isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints`,
  `isConstRescaledLevelsAcross_true_iff`, `isConstRescaledLevelsWithPoints_true_iff`). Their
  one-tree lemmas (`IsPlacedConstLevelsMap.isConstRescaledLevelsAcross`,
  `IsPlacedConstLevelsMap.isConstRescaledLevelsWithPoints`,
  `IsPlacedConstLevelsMap.isConstRescaledLevels`) and their transport lemmas, in the namespaces
  `IsConstRescaledLevelsAcross`, `IsConstRescaledLevelsWithPoints` and `IsConstRescaledLevels`,
  are derived from those of the joint form.
* Each level of a set with one choice of witnesses is a constant level
  (`IsConstRescaledLevels.isConstRescaledLevel`,
  `IsConstRescaledLevelsWithPoints.isConstRescaledLevelWithPoints`); a single level has one
  choice of witnesses exactly when it is a constant level (`isConstRescaledLevels_singleton_iff`);
  and a set of levels has one in `R` with its root pinned at another point exactly when it has one
  in `R` (`isConstRescaledLevels_recenter_iff`). The maps of sources are injective, since two
  trees whose sources become equal must already have had rescalings that are not equivalent.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Section 10, on the rescalings at a point where the
  energy concentrates.
-/

public section

open Function Set

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ w₁ : ℝ × ℝ} {M : Type*}

variable {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {φ : ℕ → ℕ} {σ : Type*}
  {Y : σ → (ℕ → ℝ × ℝ) → Prop} {V : σ → ℝ × ℝ → M → Prop} {A : σ → Set (ℕ → ℝ × ℝ) → Prop}

/-! ### One choice of witnesses for a set of constant levels -/

/-- **One choice of witnesses for a set of constant levels of trees of rescaled differences.**
For a set `G` of levels of a tree `R` with spheres `U`, the data of trees `Q k` of rescaled
differences along `φ` (`IsRescalingTree`), indexed by `k : κ`, each with its points `zQ k i`
satisfying `Y (s k)` for one source `s k`, its levels other than its leaves mapped into `R` by
`ιQ k` as `IsPlacedConstLevelsMap` says with the constant value `m k`, where `V (s k) (wQ k) (m k)`,
such that every level of `G` is some `ιQ k x`.

Two images `ιQ k x ≠ ιQ k' x'` of trees with the same source have points read in the same
coordinates, and their rescalings `(cQ k x ∘ φ, εQ k x ∘ φ)` and `(cQ k' x' ∘ φ, εQ k' x' ∘ φ)` are
related by `NonequivRescalings`. Within one tree this is what
`BubbleLevelTree.IsRescalingTree.nonequivRescalings` gives. Choosing the witnesses of
`IsConstRescaledLevel` separately for each level does not give it: there, two distinct levels of
`R` may both be witnessed by one constant level of one tree, placed twice in `R`, so that their
rescalings are the same. Nothing is asked of trees with distinct sources. -/
structure ConstRescaledLevels (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M) (φ : ℕ → ℕ)
    {σ : Type*} (Y : σ → (ℕ → ℝ × ℝ) → Prop) (V : σ → ℝ × ℝ → M → Prop) (G : Set R.ι) where
  /-- The index type of the trees of rescaled differences. -/
  κ : Type
  /-- The source of the points of each tree. -/
  s : κ → σ
  /-- The base points of the trees, the limits of the centres of their roots. -/
  wQ : κ → ℝ × ℝ
  /-- The trees of rescaled differences. -/
  Q : ∀ k, BubbleLevelTree (wQ k)
  /-- The index types of their leaves. -/
  τ : κ → Type
  /-- The leaves of the trees. -/
  eQ : ∀ k, τ k ↪ (Q k).ι
  /-- The points whose rescaled differences the trees describe. -/
  zQ : ∀ k, τ k → ℕ → ℝ × ℝ
  /-- The centres of the levels of the trees. -/
  cQ : ∀ k, (Q k).ι → ℕ → ℝ × ℝ
  /-- The scales of the levels of the trees. -/
  εQ : ∀ k, (Q k).ι → ℕ → ℝ
  /-- Where the levels other than the leaves go in `R`. -/
  ιQ : ∀ k, {x // x ∉ range (eQ k)} → R.ι
  /-- The levels of `R` in place of the leaves. -/
  ρ : ∀ k, τ k → R.ι
  /-- The level of `R` below which the image of the root of each tree sits, if any. -/
  B : κ → Option R.ι
  /-- The values of the constant spheres. -/
  m : κ → M
  /-- Each `Q k` is a tree of rescaled differences of its points along `φ`. -/
  isRescalingTree : ∀ k, (Q k).IsRescalingTree (zQ k) (wQ k) φ (eQ k) (cQ k) (εQ k)
  /-- The points of `Q k` come from the source `s k`. -/
  source_zQ : ∀ k i, Y (s k) (zQ k i)
  /-- The value of the constant spheres of `Q k` is related to its source and base point. -/
  source_m : ∀ k, V (s k) (wQ k) (m k)
  /-- The levels of `Q k` other than its leaves go into `R` as `IsPlacedConstLevelsMap` says. -/
  isPlacedConstLevelsMap :
    ∀ k, R.IsPlacedConstLevelsMap U (Q k) (eQ k) (B k) (m k) (ρ k) (ιQ k)
  /-- Every level of `G` is the image of a level of some `Q k`. -/
  exists_eq : ∀ X ∈ G, ∃ k x, ιQ k x = X
  /-- Distinct images of levels of trees with the same source have rescalings that are not
  equivalent. -/
  nonequivRescalings : ∀ ⦃k k'⦄, s k = s k' → ∀ (x : {x // x ∉ range (eQ k)})
    (x' : {x // x ∉ range (eQ k')}), ιQ k x ≠ ιQ k' x' →
      NonequivRescalings (cQ k x.val ∘ φ) (εQ k x.val ∘ φ) (cQ k' x'.val ∘ φ) (εQ k' x'.val ∘ φ)

/-- **A set of constant levels with one choice of witnesses.** The levels of `G` are constant
levels of trees of rescaled differences along `φ`, with points from `Y` and values from `V`,
through one choice of witnesses for all of them (`ConstRescaledLevels`): distinct levels read
from trees with the same source have rescalings related by `NonequivRescalings`. -/
def IsConstRescaledLevels (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M) (φ : ℕ → ℕ)
    {σ : Type*} (Y : σ → (ℕ → ℝ × ℝ) → Prop) (V : σ → ℝ × ℝ → M → Prop) (G : Set R.ι) : Prop :=
  Nonempty (R.ConstRescaledLevels U φ Y V G)

theorem isConstRescaledLevels_def {G : Set R.ι} :
    R.IsConstRescaledLevels U φ Y V G ↔ Nonempty (R.ConstRescaledLevels U φ Y V G) :=
  Iff.rfl

/-! ### One choice of witnesses that also relates trees with distinct sources -/

/-- **One choice of witnesses for a set of constant levels, with trees of distinct sources
related by `D`.** One choice of witnesses `ConstRescaledLevels` for the levels of `G` such that,
for trees `Q k` and `Q k'` with distinct sources, any two distinct images `ιQ k x ≠ ιQ k' x'` of
levels `x`, `x'` other than leaves, and points `w`, `w'` of the plane other than the bubbling
points `(Q k).w b` of the children `b` of `x` in `Q k` (resp. of `x'` in `Q k'`), the relation
`D (s k) (cQ k x ∘ φ) (εQ k x ∘ φ) w (s k') (cQ k' x' ∘ φ) (εQ k' x' ∘ φ) w'` holds. The
centres and scales are read along `φ`, as in the field `nonequivRescalings`.

`ConstRescaledLevels` asks nothing of trees with distinct sources, whose points need not be read
in the same coordinates; `D` says what is known of them. Since the witnesses are data here, this
is a condition on one choice of witnesses, which `IsConstRescaledLevels` cannot state.
Forgetting this field gives back `ConstRescaledLevels` (`toConstRescaledLevels`). -/
structure ConstRescaledLevelsAcross (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (φ : ℕ → ℕ) {σ : Type*} (Y : σ → (ℕ → ℝ × ℝ) → Prop) (V : σ → ℝ × ℝ → M → Prop)
    (D : σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop)
    (G : Set R.ι) extends R.ConstRescaledLevels U φ Y V G where
  /-- Distinct images of levels of trees with distinct sources, at points of their planes other
  than the bubbling points of their children, are related by `D`. -/
  rel_of_source_ne : ∀ ⦃k k'⦄, s k ≠ s k' → ∀ (x : {x // x ∉ range (eQ k)})
    (x' : {x // x ∉ range (eQ k')}), ιQ k x ≠ ιQ k' x' →
      ∀ w, (∀ b, (Q k).parent b = some x.val → w ≠ (Q k).w b) →
      ∀ w', (∀ b, (Q k').parent b = some x'.val → w' ≠ (Q k').w b) →
        D (s k) (cQ k x.val ∘ φ) (εQ k x.val ∘ φ) w (s k') (cQ k' x'.val ∘ φ)
          (εQ k' x'.val ∘ φ) w'

/-- **A set of constant levels with one choice of witnesses that relates distinct sources.**
The levels of `G` have one choice of witnesses `ConstRescaledLevelsAcross`: as in
`IsConstRescaledLevels`, and moreover distinct levels read from trees with distinct sources, at
points other than the bubbling points of their children, are related by `D`. -/
def IsConstRescaledLevelsAcross (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (φ : ℕ → ℕ) {σ : Type*} (Y : σ → (ℕ → ℝ × ℝ) → Prop) (V : σ → ℝ × ℝ → M → Prop)
    (D : σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop)
    (G : Set R.ι) : Prop :=
  Nonempty (R.ConstRescaledLevelsAcross U φ Y V D G)

section Across

variable {D : σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}

theorem isConstRescaledLevelsAcross_def {G : Set R.ι} :
    R.IsConstRescaledLevelsAcross U φ Y V D G ↔
      Nonempty (R.ConstRescaledLevelsAcross U φ Y V D G) :=
  Iff.rfl

/-- Forgetting the relation between distinct sources gives one choice of witnesses for the
levels of `G`. -/
theorem IsConstRescaledLevelsAcross.isConstRescaledLevels {G : Set R.ι}
    (h : R.IsConstRescaledLevelsAcross U φ Y V D G) : R.IsConstRescaledLevels U φ Y V G := by
  obtain ⟨C⟩ := isConstRescaledLevelsAcross_def.1 h
  exact isConstRescaledLevels_def.2 ⟨C.toConstRescaledLevels⟩

/-- One choice of witnesses that relates distinct sources by the relation that always holds is
just one choice of witnesses. -/
@[simp]
theorem isConstRescaledLevelsAcross_true_iff {G : Set R.ι} :
    R.IsConstRescaledLevelsAcross U φ Y V (fun _ _ _ _ _ _ _ _ ↦ True) G ↔
      R.IsConstRescaledLevels U φ Y V G :=
  ⟨IsConstRescaledLevelsAcross.isConstRescaledLevels, fun h ↦
    have ⟨C⟩ := isConstRescaledLevels_def.1 h
    ⟨{ C with rel_of_source_ne := fun _ _ _ _ _ _ _ _ _ _ ↦ trivial }⟩⟩

/-! ### One choice of witnesses that records the points of the trees -/

/-- **One choice of witnesses for a set of constant levels, with the points of the trees
recorded.** One choice of witnesses `ConstRescaledLevels` for the levels of `G` such that, for
each tree `Q k`, the set `range (zQ k)` of all its points satisfies `A (s k)` for its source
`s k`. Forgetting this field gives back `ConstRescaledLevels` (`toConstRescaledLevels`). -/
structure ConstRescaledLevelsWithPoints (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (φ : ℕ → ℕ) {σ : Type*} (Y : σ → (ℕ → ℝ × ℝ) → Prop) (V : σ → ℝ × ℝ → M → Prop)
    (A : σ → Set (ℕ → ℝ × ℝ) → Prop) (G : Set R.ι) extends R.ConstRescaledLevels U φ Y V G where
  /-- The set of the points of each tree is related to its source by `A`. -/
  source_range : ∀ k, A (s k) (range (zQ k))

/-- Each level of `G`, for one choice of witnesses with the points of the trees recorded, is a
constant level of a tree of rescaled differences with its points recorded. -/
theorem ConstRescaledLevelsWithPoints.isConstRescaledLevelWithPoints {G : Set R.ι}
    (C : R.ConstRescaledLevelsWithPoints U φ Y V A G) {X : R.ι} (hX : X ∈ G) :
    R.IsConstRescaledLevelWithPoints U φ Y V A X := by
  obtain ⟨k, x, rfl⟩ := C.exists_eq X hX
  exact (C.isPlacedConstLevelsMap k).isConstRescaledLevelWithPoints (C.isRescalingTree k)
    (C.source_zQ k) (C.source_m k) (C.source_range k) x

/-- **A set of constant levels with one choice of witnesses that records the points of the
trees.** The levels of `G` have one choice of witnesses `ConstRescaledLevelsWithPoints`: as in
`IsConstRescaledLevels`, and moreover the set of all the points of each witnessing tree is
related to its source by `A`. -/
def IsConstRescaledLevelsWithPoints (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (φ : ℕ → ℕ) {σ : Type*} (Y : σ → (ℕ → ℝ × ℝ) → Prop) (V : σ → ℝ × ℝ → M → Prop)
    (A : σ → Set (ℕ → ℝ × ℝ) → Prop) (G : Set R.ι) : Prop :=
  Nonempty (R.ConstRescaledLevelsWithPoints U φ Y V A G)

theorem isConstRescaledLevelsWithPoints_def {G : Set R.ι} :
    R.IsConstRescaledLevelsWithPoints U φ Y V A G ↔
      Nonempty (R.ConstRescaledLevelsWithPoints U φ Y V A G) :=
  Iff.rfl

namespace IsConstRescaledLevelsWithPoints

variable {G : Set R.ι}

/-- **Forgetting the points.** One choice of witnesses that records the points of the trees is
one choice of witnesses. -/
theorem isConstRescaledLevels (h : R.IsConstRescaledLevelsWithPoints U φ Y V A G) :
    R.IsConstRescaledLevels U φ Y V G := by
  obtain ⟨C⟩ := isConstRescaledLevelsWithPoints_def.1 h
  exact isConstRescaledLevels_def.2 ⟨C.toConstRescaledLevels⟩

/-- Each level of a set with one choice of witnesses that records the points of the trees is a
constant level of a tree of rescaled differences with its points recorded. -/
theorem isConstRescaledLevelWithPoints (h : R.IsConstRescaledLevelsWithPoints U φ Y V A G)
    {X : R.ι} (hX : X ∈ G) : R.IsConstRescaledLevelWithPoints U φ Y V A X := by
  obtain ⟨C⟩ := isConstRescaledLevelsWithPoints_def.1 h
  exact C.isConstRescaledLevelWithPoints hX

end IsConstRescaledLevelsWithPoints

/-- Recording nothing of the points gives back `IsConstRescaledLevels`. -/
@[simp]
theorem isConstRescaledLevelsWithPoints_true_iff {G : Set R.ι} :
    R.IsConstRescaledLevelsWithPoints U φ Y V (fun _ _ ↦ True) G ↔
      R.IsConstRescaledLevels U φ Y V G :=
  ⟨IsConstRescaledLevelsWithPoints.isConstRescaledLevels, fun h ↦
    have ⟨C⟩ := isConstRescaledLevels_def.1 h
    ⟨{ C with source_range := fun _ ↦ trivial }⟩⟩

/-! ### One choice of witnesses that relates distinct sources and records the points -/

/-- **One choice of witnesses for a set of constant levels, with trees of distinct sources
related by `D` and the points of the trees recorded by `A`.** One choice of witnesses
`ConstRescaledLevelsAcross` for the levels of `G` such that, for each tree `Q k`, the set
`range (zQ k)` of all its points satisfies `A (s k)` for its source `s k`. Forgetting this field
gives back `ConstRescaledLevelsAcross` (`toConstRescaledLevelsAcross`); taking `D` to be the
relation that always holds gives `ConstRescaledLevelsWithPoints`
(`isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints`). -/
structure ConstRescaledLevelsAcrossWithPoints (R : BubbleLevelTree w₀)
    (U : R.ι → OnePoint ℂ → M) (φ : ℕ → ℕ) {σ : Type*} (Y : σ → (ℕ → ℝ × ℝ) → Prop)
    (V : σ → ℝ × ℝ → M → Prop)
    (D : σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop)
    (A : σ → Set (ℕ → ℝ × ℝ) → Prop) (G : Set R.ι)
    extends R.ConstRescaledLevelsAcross U φ Y V D G where
  /-- The set of the points of each tree is related to its source by `A`. -/
  source_range : ∀ k, A (s k) (range (zQ k))

/-- **A set of constant levels with one choice of witnesses that relates distinct sources and
records the points of the trees.** The levels of `G` have one choice of witnesses
`ConstRescaledLevelsAcrossWithPoints`: as in `IsConstRescaledLevelsAcross`, and moreover the set
of all the points of each witnessing tree is related to its source by `A`. -/
def IsConstRescaledLevelsAcrossWithPoints (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (φ : ℕ → ℕ) {σ : Type*} (Y : σ → (ℕ → ℝ × ℝ) → Prop) (V : σ → ℝ × ℝ → M → Prop)
    (D : σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop)
    (A : σ → Set (ℕ → ℝ × ℝ) → Prop) (G : Set R.ι) : Prop :=
  Nonempty (R.ConstRescaledLevelsAcrossWithPoints U φ Y V D A G)

theorem isConstRescaledLevelsAcrossWithPoints_def {G : Set R.ι} :
    R.IsConstRescaledLevelsAcrossWithPoints U φ Y V D A G ↔
      Nonempty (R.ConstRescaledLevelsAcrossWithPoints U φ Y V D A G) :=
  Iff.rfl

namespace IsConstRescaledLevelsAcrossWithPoints

variable {G : Set R.ι}

/-- **Forgetting the points.** One choice of witnesses that relates distinct sources by `D` and
records the points of the trees relates distinct sources by `D`. -/
theorem isConstRescaledLevelsAcross (h : R.IsConstRescaledLevelsAcrossWithPoints U φ Y V D A G) :
    R.IsConstRescaledLevelsAcross U φ Y V D G := by
  obtain ⟨C⟩ := isConstRescaledLevelsAcrossWithPoints_def.1 h
  exact isConstRescaledLevelsAcross_def.2 ⟨C.toConstRescaledLevelsAcross⟩

/-- **Forgetting the relation between distinct sources.** One choice of witnesses that relates
distinct sources by `D` and records the points of the trees by `A` records them by `A`. -/
theorem isConstRescaledLevelsWithPoints
    (h : R.IsConstRescaledLevelsAcrossWithPoints U φ Y V D A G) :
    R.IsConstRescaledLevelsWithPoints U φ Y V A G := by
  obtain ⟨C⟩ := isConstRescaledLevelsAcrossWithPoints_def.1 h
  exact isConstRescaledLevelsWithPoints_def.2
    ⟨{ C.toConstRescaledLevels with source_range := C.source_range }⟩

end IsConstRescaledLevelsAcrossWithPoints

/-- Recording nothing of the points gives back `IsConstRescaledLevelsAcross`. -/
@[simp]
theorem isConstRescaledLevelsAcrossWithPoints_true_iff_across {G : Set R.ι} :
    R.IsConstRescaledLevelsAcrossWithPoints U φ Y V D (fun _ _ ↦ True) G ↔
      R.IsConstRescaledLevelsAcross U φ Y V D G :=
  ⟨IsConstRescaledLevelsAcrossWithPoints.isConstRescaledLevelsAcross, fun h ↦
    have ⟨C⟩ := isConstRescaledLevelsAcross_def.1 h
    ⟨{ C with source_range := fun _ ↦ trivial }⟩⟩

/-- Relating distinct sources by the relation that always holds gives back
`IsConstRescaledLevelsWithPoints`. -/
@[simp]
theorem isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints {G : Set R.ι} :
    R.IsConstRescaledLevelsAcrossWithPoints U φ Y V (fun _ _ _ _ _ _ _ _ ↦ True) A G ↔
      R.IsConstRescaledLevelsWithPoints U φ Y V A G :=
  ⟨IsConstRescaledLevelsAcrossWithPoints.isConstRescaledLevelsWithPoints, fun h ↦
    have ⟨C⟩ := isConstRescaledLevelsWithPoints_def.1 h
    ⟨{ C with
      rel_of_source_ne := fun _ _ _ _ _ _ _ _ _ _ ↦ trivial
      source_range := C.source_range }⟩⟩

/-- **One tree.** The images of the levels other than the leaves of one tree of rescaled
differences along `φ`, whose points all satisfy `Y s` and form a set satisfying `A s`, under a map
as `IsPlacedConstLevelsMap` says with constant value `m` such that `V s wQ m`, have one choice of
witnesses (`IsRescalingTree.nonequivRescalings`) that records the points of the trees by `A` and
relates distinct sources by any `D`: all of them come from the one source `s`. -/
theorem IsPlacedConstLevelsMap.isConstRescaledLevelsAcrossWithPoints {wQ : ℝ × ℝ}
    {Q : BubbleLevelTree wQ} {τ : Type} {eQ : τ ↪ Q.ι} {B : Option R.ι} {m : M} {ρ : τ → R.ι}
    {ιQ : {x // x ∉ range eQ} → R.ι} (h : R.IsPlacedConstLevelsMap U Q eQ B m ρ ιQ)
    {zQ : τ → ℕ → ℝ × ℝ} {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ}
    (hQ : Q.IsRescalingTree zQ wQ φ eQ cQ εQ) {s : σ} (hY : ∀ i, Y s (zQ i)) (hV : V s wQ m)
    (hA : A s (range zQ)) : R.IsConstRescaledLevelsAcrossWithPoints U φ Y V D A (range ιQ) :=
  isConstRescaledLevelsAcrossWithPoints_def.2
    ⟨{ κ := Unit
       s := fun _ ↦ s
       wQ := fun _ ↦ wQ
       Q := fun _ ↦ Q
       τ := fun _ ↦ τ
       eQ := fun _ ↦ eQ
       zQ := fun _ ↦ zQ
       cQ := fun _ ↦ cQ
       εQ := fun _ ↦ εQ
       ιQ := fun _ ↦ ιQ
       ρ := fun _ ↦ ρ
       B := fun _ ↦ B
       m := fun _ ↦ m
       isRescalingTree := fun _ ↦ hQ
       source_zQ := fun _ ↦ hY
       source_m := fun _ ↦ hV
       isPlacedConstLevelsMap := fun _ ↦ h
       exists_eq := by
         rintro _ ⟨x, rfl⟩
         exact ⟨(), x, rfl⟩
       nonequivRescalings := fun _ _ _ x x' hne ↦
         hQ.nonequivRescalings x.property x'.property fun e ↦
           hne (congrArg ιQ (Subtype.ext e))
       rel_of_source_ne := fun _ _ hs ↦ absurd rfl hs
       source_range := fun _ ↦ hA }⟩

/-- **One tree.** The images of the levels other than the leaves of one tree of rescaled
differences along `φ`, whose points all satisfy `Y s`, under a map as `IsPlacedConstLevelsMap`
says with constant value `m` such that `V s wQ m`, have one choice of witnesses
(`IsRescalingTree.nonequivRescalings`) that relates distinct sources by any `D`: all of them
come from the one source `s`. -/
theorem IsPlacedConstLevelsMap.isConstRescaledLevelsAcross {wQ : ℝ × ℝ} {Q : BubbleLevelTree wQ}
    {τ : Type} {eQ : τ ↪ Q.ι} {B : Option R.ι} {m : M} {ρ : τ → R.ι}
    {ιQ : {x // x ∉ range eQ} → R.ι} (h : R.IsPlacedConstLevelsMap U Q eQ B m ρ ιQ)
    {zQ : τ → ℕ → ℝ × ℝ} {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ}
    (hQ : Q.IsRescalingTree zQ wQ φ eQ cQ εQ) {s : σ} (hY : ∀ i, Y s (zQ i)) (hV : V s wQ m) :
    R.IsConstRescaledLevelsAcross U φ Y V D (range ιQ) :=
  (h.isConstRescaledLevelsAcrossWithPoints (A := fun _ _ ↦ True) hQ hY hV
    trivial).isConstRescaledLevelsAcross

/-- **One tree.** The images of the levels other than the leaves of one tree of rescaled
differences along `φ`, whose points all satisfy `Y s` and form a set satisfying `A s`, under a map
as `IsPlacedConstLevelsMap` says with constant value `m` such that `V s wQ m`, have one choice of
witnesses that records the points of the trees by `A` (`IsRescalingTree.nonequivRescalings`). -/
theorem IsPlacedConstLevelsMap.isConstRescaledLevelsWithPoints {wQ : ℝ × ℝ}
    {Q : BubbleLevelTree wQ} {τ : Type} {eQ : τ ↪ Q.ι} {B : Option R.ι} {m : M} {ρ : τ → R.ι}
    {ιQ : {x // x ∉ range eQ} → R.ι} (h : R.IsPlacedConstLevelsMap U Q eQ B m ρ ιQ)
    {zQ : τ → ℕ → ℝ × ℝ} {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ}
    (hQ : Q.IsRescalingTree zQ wQ φ eQ cQ εQ) {s : σ} (hY : ∀ i, Y s (zQ i)) (hV : V s wQ m)
    (hA : A s (range zQ)) : R.IsConstRescaledLevelsWithPoints U φ Y V A (range ιQ) :=
  (h.isConstRescaledLevelsAcrossWithPoints (D := fun _ _ _ _ _ _ _ _ ↦ True) hQ hY hV
    hA).isConstRescaledLevelsWithPoints

end Across

/-- **One tree.** The images of the levels other than the leaves of one tree of rescaled
differences along `φ`, whose points all satisfy `Y s`, under a map as `IsPlacedConstLevelsMap`
says with constant value `m` such that `V s wQ m`, are constant levels with one choice of
witnesses (`IsRescalingTree.nonequivRescalings`). -/
theorem IsPlacedConstLevelsMap.isConstRescaledLevels {wQ : ℝ × ℝ} {Q : BubbleLevelTree wQ}
    {τ : Type} {eQ : τ ↪ Q.ι} {B : Option R.ι} {m : M} {ρ : τ → R.ι}
    {ιQ : {x // x ∉ range eQ} → R.ι} (h : R.IsPlacedConstLevelsMap U Q eQ B m ρ ιQ)
    {zQ : τ → ℕ → ℝ × ℝ} {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ}
    (hQ : Q.IsRescalingTree zQ wQ φ eQ cQ εQ) {s : σ} (hY : ∀ i, Y s (zQ i)) (hV : V s wQ m) :
    R.IsConstRescaledLevels U φ Y V (range ιQ) :=
  (h.isConstRescaledLevelsAcross (D := fun _ _ _ _ _ _ _ _ ↦ True) hQ hY hV).isConstRescaledLevels

/-! ### Transport of one choice of witnesses that relates distinct sources and records points -/

section Across

variable {D : σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}

namespace IsConstRescaledLevelsAcrossWithPoints

variable {G : Set R.ι}

/-- **Fewer levels.** The same witnesses serve for a smaller set of levels. -/
theorem subset (h : R.IsConstRescaledLevelsAcrossWithPoints U φ Y V D A G) {G' : Set R.ι}
    (hG : G' ⊆ G) : R.IsConstRescaledLevelsAcrossWithPoints U φ Y V D A G' := by
  obtain ⟨C⟩ := isConstRescaledLevelsAcrossWithPoints_def.1 h
  exact isConstRescaledLevelsAcrossWithPoints_def.2
    ⟨{ C with exists_eq := fun X hX ↦ C.exists_eq X (hG hX) }⟩

/-- **Along a further subsequence.** Constant levels with one choice of witnesses along `φ` that
relates distinct sources by `D` and records the points of the trees by `A` are such levels along
`φ ∘ ψ`, for a strictly increasing `ψ`, with the same witnesses and so the same points, that
relate distinct sources by `D'`, if `D` implies `D'` with the centres and scales of both levels
read along `ψ` (`IsRescalingTree.comp_strictMono`, `NonequivRescalings.comp`). -/
theorem comp_strictMono (h : R.IsConstRescaledLevelsAcrossWithPoints U φ Y V D A G)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {D' : σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    (hD : ∀ s c ε w s' c' ε' w', D s c ε w s' c' ε' w' →
      D' s (c ∘ ψ) (ε ∘ ψ) w s' (c' ∘ ψ) (ε' ∘ ψ) w') :
    R.IsConstRescaledLevelsAcrossWithPoints U (φ ∘ ψ) Y V D' A G := by
  obtain ⟨C⟩ := isConstRescaledLevelsAcrossWithPoints_def.1 h
  exact isConstRescaledLevelsAcrossWithPoints_def.2 ⟨{ C with
    isRescalingTree := fun k ↦ (C.isRescalingTree k).comp_strictMono hψ
    nonequivRescalings := fun _ _ hs x x' hne ↦
      (C.nonequivRescalings hs x x' hne).comp hψ.tendsto_atTop
    rel_of_source_ne := fun _ _ hs x x' hne w hw w' hw' ↦
      hD _ _ _ _ _ _ _ _ (C.rel_of_source_ne hs x x' hne w hw w' hw') }⟩

/-- **Points of a subsequence.** Let `φ₀` be injective, `f` an injective map of sources, and `L`
lift points: if every point `z` that a source `Y s` allows is the sequence `L s z ∘ φ₀`, for a
point `L s z` that the source `Y' (f s)` allows, the relation `V s` implies `V' (f s)`, `D`
implies `D'` for the sources moved by `f`, and `A s Z` implies `A' (f s)` of the set `L s '' Z`
of the lifts of the points of `Z`, then constant levels with one choice of witnesses along `φ`
that relates distinct sources by `D` and records the points by `A` are such levels along
`φ₀ ∘ φ` that relate distinct sources by `D'` and record the points, the lifts of the old ones,
by `A'` (`IsRescalingTree.of_comp`). The centres and scales read along `φ₀ ∘ φ` in the new
witnesses are the old ones read along `φ`, so `D` needs no other hypothesis. The map `f` is
injective, so that trees with the same new source had the same source. -/
theorem of_comp (h : R.IsConstRescaledLevelsAcrossWithPoints U φ Y V D A G) {φ₀ : ℕ → ℕ}
    (hφ₀ : Injective φ₀) {σ' : Type*} {Y' : σ' → (ℕ → ℝ × ℝ) → Prop}
    {V' : σ' → ℝ × ℝ → M → Prop}
    {D' : σ' → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ' → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} {f : σ → σ'}
    (hf : Injective f) (L : σ → (ℕ → ℝ × ℝ) → ℕ → ℝ × ℝ)
    (hY : ∀ s z, Y s z → z = (fun ν ↦ L s z (φ₀ ν)) ∧ Y' (f s) (L s z))
    (hV : ∀ s w m, V s w m → V' (f s) w m)
    (hD : ∀ s c ε w s' c' ε' w', D s c ε w s' c' ε' w' → D' (f s) c ε w (f s') c' ε' w')
    (hA : ∀ s Z, A s Z → A' (f s) (L s '' Z)) :
    R.IsConstRescaledLevelsAcrossWithPoints U (φ₀ ∘ φ) Y' V' D' A' G := by
  obtain ⟨C⟩ := isConstRescaledLevelsAcrossWithPoints_def.1 h
  -- Centres and scales read through a left inverse of `φ₀`, then along `φ₀ ∘ φ`, are the old
  -- ones along `φ`.
  have hl {α : Type} (c : ℕ → α) : (fun n ↦ c (invFun φ₀ n)) ∘ (φ₀ ∘ φ) = c ∘ φ :=
    funext fun ν ↦ congrArg c (leftInverse_invFun hφ₀ (φ ν))
  refine isConstRescaledLevelsAcrossWithPoints_def.2 ⟨{ C with
    s := fun k ↦ f (C.s k)
    zQ := fun k i ↦ L (C.s k) (C.zQ k i)
    cQ := fun k j n ↦ C.cQ k j (invFun φ₀ n)
    εQ := fun k j n ↦ C.εQ k j (invFun φ₀ n)
    isRescalingTree := fun k ↦ ?_
    source_zQ := fun k i ↦ (hY _ _ (C.source_zQ k i)).2
    source_m := fun k ↦ hV _ _ _ (C.source_m k)
    nonequivRescalings := fun k k' hs x x' hne ↦ ?_
    rel_of_source_ne := fun k k' hs x x' hne w hw w' hw' ↦ ?_
    source_range := fun k ↦ ?_ }⟩
  · have hk := C.isRescalingTree k
    rw [show C.zQ k = fun i ν ↦ L (C.s k) (C.zQ k i) (φ₀ ν) from
      funext fun i ↦ (hY _ _ (C.source_zQ k i)).1] at hk
    exact hk.of_comp hφ₀
  · rw [hl, hl, hl, hl]
    exact C.nonequivRescalings (hf hs) x x' hne
  · rw [hl, hl, hl, hl]
    exact hD _ _ _ _ _ _ _ _
      (C.rel_of_source_ne (fun e ↦ hs (congrArg f e)) x x' hne w hw w' hw')
  · rw [range_comp']
    exact hA _ _ (C.source_range k)

/-- **Read in the indexing of a subsequence.** If `f` is an injective map of sources, the source
`Y' (f s)` allows the point `fun ν ↦ w (χ ν)` for every point `w` that `Y s` allows, the relation
`V s` implies `V' (f s)`, `D` implies `D'` for the sources moved by `f`, and `A s Z` implies
`A' (f s)` of the set of the readings along `χ` of the sequences of `Z`, then constant levels with
one choice of witnesses along `χ ∘ φ` that relates distinct sources by `D` and records the points
by `A` are such levels along `φ` that relate them by `D'` and record them by `A'`
(`IsRescalingTree.reindex`). The centres and scales read along `φ` in the new witnesses are the
old ones read along `χ ∘ φ`, so `D` needs no other hypothesis, and none on `χ` is needed;
`of_comp` goes the other way. -/
theorem reindex {χ : ℕ → ℕ} (h : R.IsConstRescaledLevelsAcrossWithPoints U (χ ∘ φ) Y V D A G)
    {σ' : Type*} {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop}
    {D' : σ' → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ' → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} {f : σ → σ'} (hf : Injective f)
    (hY : ∀ s w, Y s w → Y' (f s) fun ν ↦ w (χ ν)) (hV : ∀ s w m, V s w m → V' (f s) w m)
    (hD : ∀ s c ε w s' c' ε' w', D s c ε w s' c' ε' w' → D' (f s) c ε w (f s') c' ε' w')
    (hA : ∀ s Z, A s Z → A' (f s) ((fun w ν ↦ w (χ ν)) '' Z)) :
    R.IsConstRescaledLevelsAcrossWithPoints U φ Y' V' D' A' G := by
  obtain ⟨C⟩ := isConstRescaledLevelsAcrossWithPoints_def.1 h
  refine isConstRescaledLevelsAcrossWithPoints_def.2 ⟨{ C with
    s := fun k ↦ f (C.s k)
    zQ := fun k i ν ↦ C.zQ k i (χ ν)
    cQ := fun k j ν ↦ C.cQ k j (χ ν)
    εQ := fun k j ν ↦ C.εQ k j (χ ν)
    isRescalingTree := fun k ↦ (C.isRescalingTree k).reindex
    source_zQ := fun k i ↦ hY _ _ (C.source_zQ k i)
    source_m := fun k ↦ hV _ _ _ (C.source_m k)
    nonequivRescalings := fun _ _ hs x x' hne ↦ C.nonequivRescalings (hf hs) x x' hne
    rel_of_source_ne := fun _ _ hs x x' hne w hw w' hw' ↦
      hD _ _ _ _ _ _ _ _
        (C.rel_of_source_ne (fun e ↦ hs (congrArg f e)) x x' hne w hw w' hw')
    source_range := fun k ↦ ?_ }⟩
  have hA' := hA _ _ (C.source_range k)
  rw [← range_comp] at hA'
  exact hA'

/-- **Weaker sources.** Constant levels with one choice of witnesses that relates distinct
sources by `D` and records the points by `A`, whose points come from the sources `Y` and whose
values come from `V`, are such levels that relate distinct sources by `D'` and record the points
by `A'`, with points from `Y'` and values from `V'`, if the map `f` of sources is injective,
`Y s`, `V s` and `A s` imply `Y' (f s)`, `V' (f s)` and `A' (f s)`, and `D` implies `D'` for the
sources moved by `f`. -/
theorem mono (h : R.IsConstRescaledLevelsAcrossWithPoints U φ Y V D A G) {σ' : Type*}
    {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop}
    {D' : σ' → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ' → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} {f : σ → σ'} (hf : Injective f)
    (hY : ∀ s z, Y s z → Y' (f s) z) (hV : ∀ s w m, V s w m → V' (f s) w m)
    (hD : ∀ s c ε w s' c' ε' w', D s c ε w s' c' ε' w' → D' (f s) c ε w (f s') c' ε' w')
    (hA : ∀ s Z, A s Z → A' (f s) Z) : R.IsConstRescaledLevelsAcrossWithPoints U φ Y' V' D' A' G :=
  reindex (χ := id) h hf hY hV hD fun s Z hZ ↦ by simpa only [id, image_id'] using hA s Z hZ

/-- **Along a full subtree.** Constant levels with one choice of witnesses that relates distinct
sources by `D` and records the points of the trees by `A` in `R₁` go to such levels in `R` under
an embedding of `R₁` into `R` as a full subtree (`IsFullSubtreeEmbedding`), with the same trees
and the placements composed with the embedding
(`IsPlacedConstLevelsMap.exists_map_isFullSubtreeEmbedding`). -/
theorem map_isFullSubtreeEmbedding {w₁ : ℝ × ℝ} {R₁ : BubbleLevelTree w₁}
    {U₁ : R₁.ι → OnePoint ℂ → M} {ι : R₁.ι ↪ R.ι} (hι : R.IsFullSubtreeEmbedding U R₁ U₁ ι)
    {G : Set R₁.ι} (h : R₁.IsConstRescaledLevelsAcrossWithPoints U₁ φ Y V D A G) :
    R.IsConstRescaledLevelsAcrossWithPoints U φ Y V D A (ι '' G) := by
  obtain ⟨C⟩ := isConstRescaledLevelsAcrossWithPoints_def.1 h
  choose B hB using fun k ↦ (C.isPlacedConstLevelsMap k).exists_map_isFullSubtreeEmbedding hι
  refine isConstRescaledLevelsAcrossWithPoints_def.2 ⟨{ C with
    ιQ := fun k x ↦ ι (C.ιQ k x)
    ρ := fun k b ↦ ι (C.ρ k b)
    B := B
    isPlacedConstLevelsMap := hB
    exists_eq := ?_
    nonequivRescalings := fun _ _ hs x x' hne ↦
      C.nonequivRescalings hs x x' fun e ↦ hne (congrArg ι e)
    rel_of_source_ne := fun _ _ hs x x' hne ↦
      C.rel_of_source_ne hs x x' fun e ↦ hne (congrArg ι e) }⟩
  rintro _ ⟨X, hX, rfl⟩
  obtain ⟨k, x, rfl⟩ := C.exists_eq X hX
  exact ⟨k, x, rfl⟩

end IsConstRescaledLevelsAcrossWithPoints

namespace IsConstRescaledLevelsAcross

variable {G : Set R.ι}

/-- **Fewer levels.** The same witnesses serve for a smaller set of levels. -/
theorem subset (h : R.IsConstRescaledLevelsAcross U φ Y V D G) {G' : Set R.ι} (hG : G' ⊆ G) :
    R.IsConstRescaledLevelsAcross U φ Y V D G' :=
  isConstRescaledLevelsAcrossWithPoints_true_iff_across.1
    ((isConstRescaledLevelsAcrossWithPoints_true_iff_across.2 h).subset hG)

/-- **Along a further subsequence.** Constant levels with one choice of witnesses along `φ` that
relates distinct sources by `D` are such levels along `φ ∘ ψ`, for a strictly increasing `ψ`,
with the same witnesses, that relate distinct sources by `D'`, if `D` implies `D'` with the
centres and scales of both levels read along `ψ`
(`IsConstRescaledLevelsAcrossWithPoints.comp_strictMono`). -/
theorem comp_strictMono (h : R.IsConstRescaledLevelsAcross U φ Y V D G) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ)
    {D' : σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    (hD : ∀ s c ε w s' c' ε' w', D s c ε w s' c' ε' w' →
      D' s (c ∘ ψ) (ε ∘ ψ) w s' (c' ∘ ψ) (ε' ∘ ψ) w') :
    R.IsConstRescaledLevelsAcross U (φ ∘ ψ) Y V D' G :=
  isConstRescaledLevelsAcrossWithPoints_true_iff_across.1
    ((isConstRescaledLevelsAcrossWithPoints_true_iff_across.2 h).comp_strictMono hψ hD)

/-- **Read in the indexing of a subsequence.** Constant levels with one choice of witnesses
along `χ ∘ φ` that relates distinct sources by `D`, with points from `Y` and values from `V`,
are such levels along `φ` with points from `Y'`, values from `V'` and distinct sources related
by `D'`, if `f` is injective, `Y' (f s)` allows the points `fun ν ↦ w (χ ν)` for the points `w`
that `Y s` allows, `V s` implies `V' (f s)`, and `D` implies `D'` for the sources moved by `f`.
The centres and scales read along `φ` in the new witnesses are the old ones read along `χ ∘ φ`,
so `D` needs no other hypothesis (`IsConstRescaledLevelsAcrossWithPoints.reindex`). -/
theorem reindex {χ : ℕ → ℕ} (h : R.IsConstRescaledLevelsAcross U (χ ∘ φ) Y V D G)
    {σ' : Type*} {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop}
    {D' : σ' → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ' → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {f : σ → σ'} (hf : Injective f) (hY : ∀ s w, Y s w → Y' (f s) fun ν ↦ w (χ ν))
    (hV : ∀ s w m, V s w m → V' (f s) w m)
    (hD : ∀ s c ε w s' c' ε' w', D s c ε w s' c' ε' w' → D' (f s) c ε w (f s') c' ε' w') :
    R.IsConstRescaledLevelsAcross U φ Y' V' D' G :=
  isConstRescaledLevelsAcrossWithPoints_true_iff_across.1
    ((isConstRescaledLevelsAcrossWithPoints_true_iff_across.2 h).reindex (A' := fun _ _ ↦ True)
      hf hY hV hD fun _ _ _ ↦ trivial)

/-- **Weaker sources.** As `IsConstRescaledLevels.mono`: constant levels with one choice of
witnesses that relates distinct sources by `D`, with points from `Y` and values from `V`, are
such levels with points from `Y'`, values from `V'` and distinct sources related by `D'`, if `f`
is injective, `Y s` implies `Y' (f s)`, `V s` implies `V' (f s)`, and `D` implies `D'` for the
sources moved by `f`. -/
theorem mono (h : R.IsConstRescaledLevelsAcross U φ Y V D G) {σ' : Type*}
    {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop}
    {D' : σ' → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ' → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {f : σ → σ'} (hf : Injective f) (hY : ∀ s z, Y s z → Y' (f s) z)
    (hV : ∀ s w m, V s w m → V' (f s) w m)
    (hD : ∀ s c ε w s' c' ε' w', D s c ε w s' c' ε' w' → D' (f s) c ε w (f s') c' ε' w') :
    R.IsConstRescaledLevelsAcross U φ Y' V' D' G :=
  reindex (χ := id) h hf hY hV hD

/-- **Along a full subtree.** Constant levels with one choice of witnesses that relates distinct
sources by `D` in `R₁` go to such levels in `R` under an embedding of `R₁` into `R` as a full
subtree (`IsFullSubtreeEmbedding`), with the same trees and the placements composed with the
embedding (`IsConstRescaledLevelsAcrossWithPoints.map_isFullSubtreeEmbedding`). -/
theorem map_isFullSubtreeEmbedding {w₁ : ℝ × ℝ} {R₁ : BubbleLevelTree w₁}
    {U₁ : R₁.ι → OnePoint ℂ → M} {ι : R₁.ι ↪ R.ι} (hι : R.IsFullSubtreeEmbedding U R₁ U₁ ι)
    {G : Set R₁.ι} (h : R₁.IsConstRescaledLevelsAcross U₁ φ Y V D G) :
    R.IsConstRescaledLevelsAcross U φ Y V D (ι '' G) :=
  isConstRescaledLevelsAcrossWithPoints_true_iff_across.1
    ((isConstRescaledLevelsAcrossWithPoints_true_iff_across.2 h).map_isFullSubtreeEmbedding hι)

end IsConstRescaledLevelsAcross

end Across

namespace IsConstRescaledLevels

variable {G : Set R.ι}

/-- Each level of a set of constant levels with one choice of witnesses is a constant level of a
tree of rescaled differences. -/
theorem isConstRescaledLevel (h : R.IsConstRescaledLevels U φ Y V G) {X : R.ι} (hX : X ∈ G) :
    R.IsConstRescaledLevel U φ Y V X := by
  obtain ⟨C⟩ := isConstRescaledLevels_def.1 h
  obtain ⟨k, x, rfl⟩ := C.exists_eq X hX
  exact (C.isPlacedConstLevelsMap k).isConstRescaledLevel (C.isRescalingTree k) (C.source_zQ k)
    (C.source_m k) x

/-- **Fewer levels.** The same witnesses serve for a smaller set of levels. -/
theorem subset (h : R.IsConstRescaledLevels U φ Y V G) {G' : Set R.ι} (hG : G' ⊆ G) :
    R.IsConstRescaledLevels U φ Y V G' :=
  isConstRescaledLevelsAcross_true_iff.1 ((isConstRescaledLevelsAcross_true_iff.2 h).subset hG)

/-- **Along a further subsequence.** Constant levels with one choice of witnesses along `φ` are
such levels along `φ ∘ ψ`, for a strictly increasing `ψ`, with the same witnesses
(`IsRescalingTree.comp_strictMono`, `NonequivRescalings.comp`). -/
theorem comp_strictMono (h : R.IsConstRescaledLevels U φ Y V G) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : R.IsConstRescaledLevels U (φ ∘ ψ) Y V G :=
  isConstRescaledLevelsAcross_true_iff.1 <|
    (isConstRescaledLevelsAcross_true_iff.2 h).comp_strictMono hψ fun _ _ _ _ _ _ _ _ _ ↦ trivial

/-- **Read in the indexing of a subsequence.** If, for every point `w` that a source `Y s`
allows, the source `Y' (f s)` allows the point `fun ν ↦ w (χ ν)`, and the relation `V s`
implies `V' (f s)`, then constant levels with one choice of witnesses along `χ ∘ φ` with points
from `Y` and values from `V` are such levels along `φ` with points from `Y'` and values from `V'`
(`IsRescalingTree.reindex`). The map `f` of sources is injective, so that trees with the same
new source had the same source; no hypothesis on `χ` is needed. -/
theorem reindex {χ : ℕ → ℕ} (h : R.IsConstRescaledLevels U (χ ∘ φ) Y V G) {σ' : Type*}
    {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop} {f : σ → σ'}
    (hf : Injective f) (hY : ∀ s w, Y s w → Y' (f s) fun ν ↦ w (χ ν))
    (hV : ∀ s w m, V s w m → V' (f s) w m) :
    R.IsConstRescaledLevels U φ Y' V' G :=
  isConstRescaledLevelsAcross_true_iff.1 <|
    (isConstRescaledLevelsAcross_true_iff.2 h).reindex hf hY hV fun _ _ _ _ _ _ _ _ _ ↦ trivial

/-- **Along a full subtree.** Constant levels with one choice of witnesses in `R₁` go to such
levels in `R` under an embedding of `R₁` into `R` as a full subtree (`IsFullSubtreeEmbedding`),
with the same trees and the placements composed with the embedding. -/
theorem map_isFullSubtreeEmbedding {w₁ : ℝ × ℝ} {R₁ : BubbleLevelTree w₁}
    {U₁ : R₁.ι → OnePoint ℂ → M} {ι : R₁.ι ↪ R.ι} (hι : R.IsFullSubtreeEmbedding U R₁ U₁ ι)
    {G : Set R₁.ι} (h : R₁.IsConstRescaledLevels U₁ φ Y V G) :
    R.IsConstRescaledLevels U φ Y V (ι '' G) :=
  isConstRescaledLevelsAcross_true_iff.1 <|
    (isConstRescaledLevelsAcross_true_iff.2 h).map_isFullSubtreeEmbedding hι

end IsConstRescaledLevels

/-- **One level.** A constant level of a tree of rescaled differences forms, on its own, a set of
constant levels with one choice of witnesses. -/
theorem IsConstRescaledLevel.isConstRescaledLevels_singleton {X : R.ι}
    (h : R.IsConstRescaledLevel U φ Y V X) : R.IsConstRescaledLevels U φ Y V {X} := by
  obtain ⟨s, _, _, _, _, _, _, _, _, _, _, _, hQ, hY, hV, hι, x, rfl⟩ :=
    (isConstRescaledLevel_def ..).1 h
  exact (hι.isConstRescaledLevels hQ hY hV).subset (singleton_subset_iff.2 ⟨x, rfl⟩)

/-- A single level has one choice of witnesses exactly when it is a constant level of a tree of
rescaled differences. -/
theorem isConstRescaledLevels_singleton_iff {X : R.ι} :
    R.IsConstRescaledLevels U φ Y V {X} ↔ R.IsConstRescaledLevel U φ Y V X :=
  ⟨fun h ↦ h.isConstRescaledLevel rfl, IsConstRescaledLevel.isConstRescaledLevels_singleton⟩

/-- **Pinning the root elsewhere.** A set of levels has one choice of witnesses in
`R.recenter w₁` exactly when it has one in `R`, with the same witnesses: the two trees have the
same levels and parents (`isPlacedConstLevelsMap_recenter_iff`). -/
@[simp]
theorem isConstRescaledLevels_recenter_iff (w₁ : ℝ × ℝ) {G : Set R.ι} :
    (R.recenter w₁).IsConstRescaledLevels U φ Y V G ↔ R.IsConstRescaledLevels U φ Y V G := by
  simp only [isConstRescaledLevels_def]
  exact ⟨fun ⟨C⟩ ↦ ⟨{ C with isPlacedConstLevelsMap := fun k ↦
      (isPlacedConstLevelsMap_recenter_iff w₁).1 (C.isPlacedConstLevelsMap k) }⟩,
    fun ⟨C⟩ ↦ ⟨{ C with isPlacedConstLevelsMap := fun k ↦
      (isPlacedConstLevelsMap_recenter_iff w₁).2 (C.isPlacedConstLevelsMap k) }⟩⟩

namespace IsConstRescaledLevelsWithPoints

variable {G : Set R.ι}

/-- **Fewer levels.** The same witnesses serve for a smaller set of levels. -/
theorem subset (h : R.IsConstRescaledLevelsWithPoints U φ Y V A G) {G' : Set R.ι}
    (hG : G' ⊆ G) : R.IsConstRescaledLevelsWithPoints U φ Y V A G' :=
  isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints.1
    ((isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints.2 h).subset hG)

/-- **Along a further subsequence.** Constant levels with one choice of witnesses along `φ` that
records the points of the trees are such levels along `φ ∘ ψ`, for a strictly increasing `ψ`,
with the same witnesses and so the same points
(`IsConstRescaledLevelsAcrossWithPoints.comp_strictMono`). -/
theorem comp_strictMono (h : R.IsConstRescaledLevelsWithPoints U φ Y V A G) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : R.IsConstRescaledLevelsWithPoints U (φ ∘ ψ) Y V A G :=
  isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints.1 <|
    (isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints.2 h).comp_strictMono hψ
      fun _ _ _ _ _ _ _ _ _ ↦ trivial

/-- **Points of a subsequence.** Let `φ₀` be injective, `f` an injective map of sources, and `L`
lift points: if every point `z` that a source `Y s` allows is the sequence `L s z ∘ φ₀`, for a
point `L s z` that the source `Y' (f s)` allows, the relation `V s` implies `V' (f s)`, and
`A s Z` implies `A' (f s)` of the set `L s '' Z` of the lifts of the points of `Z`, then constant
levels with one choice of witnesses along `φ` that records the points by `A` are such levels along
`φ₀ ∘ φ` that record the points, the lifts of the old ones, by `A'`
(`IsConstRescaledLevelsAcrossWithPoints.of_comp`). The map `f` is injective, so that trees with
the same new source had the same source. -/
theorem of_comp (h : R.IsConstRescaledLevelsWithPoints U φ Y V A G) {φ₀ : ℕ → ℕ}
    (hφ₀ : Injective φ₀) {σ' : Type*} {Y' : σ' → (ℕ → ℝ × ℝ) → Prop}
    {V' : σ' → ℝ × ℝ → M → Prop} {A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} {f : σ → σ'}
    (hf : Injective f) (L : σ → (ℕ → ℝ × ℝ) → ℕ → ℝ × ℝ)
    (hY : ∀ s z, Y s z → z = (fun ν ↦ L s z (φ₀ ν)) ∧ Y' (f s) (L s z))
    (hV : ∀ s w m, V s w m → V' (f s) w m) (hA : ∀ s Z, A s Z → A' (f s) (L s '' Z)) :
    R.IsConstRescaledLevelsWithPoints U (φ₀ ∘ φ) Y' V' A' G :=
  isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints.1 <|
    (isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints.2 h).of_comp hφ₀ hf L hY hV
      (fun _ _ _ _ _ _ _ _ _ ↦ trivial) hA

/-- **Read in the indexing of a subsequence.** If `f` is an injective map of sources, the source
`Y' (f s)` allows the point `fun ν ↦ w (χ ν)` for every point `w` that `Y s` allows, the relation
`V s` implies `V' (f s)`, and `A s Z` implies `A' (f s)` of the set of the readings along `χ` of
the sequences of `Z`, then constant levels with one choice of witnesses along `χ ∘ φ` that records
the points by `A` are such levels along `φ` that record them by `A'`
(`IsConstRescaledLevelsAcrossWithPoints.reindex`). No hypothesis on `χ` is needed; `of_comp` goes
the other way. -/
theorem reindex {χ : ℕ → ℕ} (h : R.IsConstRescaledLevelsWithPoints U (χ ∘ φ) Y V A G)
    {σ' : Type*} {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop}
    {A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} {f : σ → σ'} (hf : Injective f)
    (hY : ∀ s w, Y s w → Y' (f s) fun ν ↦ w (χ ν)) (hV : ∀ s w m, V s w m → V' (f s) w m)
    (hA : ∀ s Z, A s Z → A' (f s) ((fun w ν ↦ w (χ ν)) '' Z)) :
    R.IsConstRescaledLevelsWithPoints U φ Y' V' A' G :=
  isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints.1 <|
    (isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints.2 h).reindex hf hY hV
      (fun _ _ _ _ _ _ _ _ _ ↦ trivial) hA

/-- **Weaker sources.** Constant levels with one choice of witnesses that records the points by
`A`, whose points come from the sources `Y` and whose values come from `V`, are such levels that
record the points by `A'`, with points from `Y'` and values from `V'`, if the map `f` of sources
is injective and `Y s`, `V s` and `A s` imply `Y' (f s)`, `V' (f s)` and `A' (f s)`. -/
theorem mono (h : R.IsConstRescaledLevelsWithPoints U φ Y V A G) {σ' : Type*}
    {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop}
    {A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} {f : σ → σ'} (hf : Injective f)
    (hY : ∀ s z, Y s z → Y' (f s) z) (hV : ∀ s w m, V s w m → V' (f s) w m)
    (hA : ∀ s Z, A s Z → A' (f s) Z) : R.IsConstRescaledLevelsWithPoints U φ Y' V' A' G :=
  isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints.1 <|
    (isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints.2 h).mono hf hY hV
      (fun _ _ _ _ _ _ _ _ _ ↦ trivial) hA

/-- **Along a full subtree.** Constant levels with one choice of witnesses that records the
points of the trees in `R₁` go to such levels in `R` under an embedding of `R₁` into `R` as a
full subtree (`IsFullSubtreeEmbedding`), with the same trees and the placements composed with the
embedding (`IsConstRescaledLevelsAcrossWithPoints.map_isFullSubtreeEmbedding`). -/
theorem map_isFullSubtreeEmbedding {w₁ : ℝ × ℝ} {R₁ : BubbleLevelTree w₁}
    {U₁ : R₁.ι → OnePoint ℂ → M} {ι : R₁.ι ↪ R.ι} (hι : R.IsFullSubtreeEmbedding U R₁ U₁ ι)
    {G : Set R₁.ι} (h : R₁.IsConstRescaledLevelsWithPoints U₁ φ Y V A G) :
    R.IsConstRescaledLevelsWithPoints U φ Y V A (ι '' G) :=
  isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints.1
    ((isConstRescaledLevelsAcrossWithPoints_true_iff_withPoints.2 h).map_isFullSubtreeEmbedding hι)

end IsConstRescaledLevelsWithPoints

namespace IsConstRescaledLevels

variable {G : Set R.ι}

/-- **Points of a subsequence.** If the points that the sources `Y s` allow are sequences
`z' ∘ φ₀`, for points `z'` that the sources `Y' (f s)` allow and an injective `φ₀`, and the
relation `V s` implies `V' (f s)`, then constant levels with one choice of witnesses along `φ`
with points from `Y` and values from `V` are such levels along `φ₀ ∘ φ` with points from `Y'`
and values from `V'` (`IsConstRescaledLevelsWithPoints.of_comp`). The map `f` of sources is
injective, so that trees with the same new source had the same source. -/
theorem of_comp (h : R.IsConstRescaledLevels U φ Y V G) {φ₀ : ℕ → ℕ} (hφ₀ : Injective φ₀)
    {σ' : Type*} {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop} {f : σ → σ'}
    (hf : Injective f) (hY : ∀ s z, Y s z → ∃ z', z = (fun ν ↦ z' (φ₀ ν)) ∧ Y' (f s) z')
    (hV : ∀ s w m, V s w m → V' (f s) w m) :
    R.IsConstRescaledLevels U (φ₀ ∘ φ) Y' V' G := by
  classical
  -- Lift each point by the choice that `hY` gives; nothing is recorded of the points.
  let L s z : ℕ → ℝ × ℝ := if hz : Y s z then (hY s z hz).choose else z
  have hL : ∀ s z, Y s z → z = (fun ν ↦ L s z (φ₀ ν)) ∧ Y' (f s) (L s z) := fun s z hz ↦ by
    simpa only [L, hz, dite_true] using (hY s z hz).choose_spec
  exact isConstRescaledLevelsWithPoints_true_iff.1
    ((isConstRescaledLevelsWithPoints_true_iff.2 h).of_comp (A' := fun _ _ ↦ True) hφ₀ hf L hL hV
      fun _ _ _ ↦ trivial)

/-- **Weaker sources.** Constant levels with one choice of witnesses whose points come from the
sources `Y` and whose values come from `V` are such levels with points from `Y'` and values from
`V'`, if every point that `Y s` allows is allowed by `Y' (f s)`, `V s` implies `V' (f s)`, and
the map `f` of sources is injective. -/
theorem mono (h : R.IsConstRescaledLevels U φ Y V G) {σ' : Type*}
    {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop} {f : σ → σ'}
    (hf : Injective f) (hY : ∀ s z, Y s z → Y' (f s) z) (hV : ∀ s w m, V s w m → V' (f s) w m) :
    R.IsConstRescaledLevels U φ Y' V' G :=
  h.of_comp injective_id hf (fun s z hz ↦ ⟨z, rfl, hY s z hz⟩) hV

end IsConstRescaledLevels

end SymplecticGeometry.Floer.BubbleLevelTree

end
