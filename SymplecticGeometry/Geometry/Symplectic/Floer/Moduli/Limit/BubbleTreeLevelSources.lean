/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.NonequivRescalings
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ReplaceLeavesEmbedding

/-!
# Where the levels of a tree of bubble levels come from

In the proof of the bubble tree theorem, a tree `R` of spheres is put together from a tree `T`
of the limit of one component, the trees `S k` found at the points of other components, and the
constant levels of trees of rescaled differences of points where several of these meet. This
file records such an account of the levels of `R` as data, and carries it along the contraction
of an unstable root.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.LevelSources`: an account of where each level of a
  tree `R` with spheres `U` comes from: a level of a set `D` of levels of `T` embedded by `ιT`
  with its sphere; a level of some `S k`, through given embeddings `ι k`; or a level other than a
  leaf of a tree `P k` of rescaled differences (`IsRescalingTree`), sitting at a level `level k`
  of `T`, of points from a given set `Z (level k)` of sequences, mapped into `R` by `ιP k` as
  `SymplecticGeometry.Floer.BubbleLevelTree.IsPlacedConstLevelsMap` says, with levels `ρP k b`
  of `R` in place of its leaves: below the image of `level k` when it is in `D`, at the root of
  `R` otherwise, with its bubbling points away from the root of `R`. The centres of the root of
  `P k` tend to its base point.
* `SymplecticGeometry.Floer.BubbleLevelTree.LevelSources.comap`: such an account passed to a
  tree `R'` along an injection `f` into `R` that keeps parents and the bubbling points away from
  the root and whose range has every level but the root, as the contraction
  `SymplecticGeometry.Floer.BubbleLevelTree.exists_root_contraction` gives. It keeps the trees of
  rescaled differences of the account with all their data (`comap_P`, `comap_eP`, …), sends each
  of their constant levels, and each place of a leaf, to the preimage of its image
  (`apply_comap_ιP`, `apply_comap_ρP`), and keeps the levels
  of `D` whose images lie in the range of `f` (`mem_comap_D`, `apply_comap_ιT`). Its
  construction is the contraction step of
  `BubbleLevelTree.exists_isStableAttached_hasSameSpheres_of_isLevelData_isNeckData`
  (`BubbleTreeHang/Contract.lean`), with the parents of the trees of rescaled differences kept.
* `SymplecticGeometry.Floer.BubbleLevelTree.LevelSources.mono`: the same account, for other
  trees `S' k'` into whose embeddings those of the trees `S k` fall, and for larger sets of
  points `Z' c`.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevel`: a level of a tree `R` that is
  the image of a level other than a leaf of a tree of rescaled differences, mapped into `R` as
  `SymplecticGeometry.Floer.BubbleLevelTree.IsPlacedConstLevelsMap` says, so with the places of
  its special points, whose points all come from one source `s`, and whose constant value `m` is
  related to `s` and to the base point `wQ` of the tree by a given relation `V s wQ m`. It is
  the third case of `LevelSources` for one level of `R`, without the level of `T` below which
  the tree sits and without the bubbling point of the image of the root of the tree.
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
* `SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevelWithPoints`: a level as in
  `IsConstRescaledLevel` whose witnessing tree moreover has its set of points `range zQ`
  related to its source `s` by a given relation `A s`, so that the set of points it has can be
  stated. `SymplecticGeometry.Floer.BubbleLevelTree.ConstRescaledLevelsWithPoints` records the
  same for each tree of one choice of witnesses `ConstRescaledLevels`, and
  `SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevelsWithPoints` says that a set of
  levels has such a choice.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.LevelSources.ιT_notMem_range_of_notMem_comap_D`:
  only the levels of `D` sent to a level outside the range of `f` are lost along `comap`.
* `BubbleLevelTree.IsReplaceLeavesEmbedding.exists_eq_or_isConstRescaledLevel`:
  in a tree of rescaled differences with its leaves replaced by trees `S a`, every level is a level
  of some `S a` or a constant level of a tree of rescaled differences.
* `SymplecticGeometry.Floer.BubbleLevelTree.LevelSources.isConstRescaledLevel_ιP`: each level of
  `R` that an account gives as a level of a tree of rescaled differences satisfies
  `IsConstRescaledLevel`, with its points in `Z c` for one level `c` of `T`, and with any relation
  on its value that holds for its tree. Such a level stays
  one along a further
  subsequence (`IsConstRescaledLevel.comp_strictMono`), with its points read along a subsequence
  (`IsConstRescaledLevel.of_comp`), read in the indexing of a subsequence
  (`IsConstRescaledLevel.reindex`), with weaker sources (`IsConstRescaledLevel.mono`), along
  an embedding as a full subtree (`IsConstRescaledLevel.map_isFullSubtreeEmbedding`), with its
  points translated by one vector (`IsConstRescaledLevel.add_const`), and in `R` with its root
  pinned at another point (`isConstRescaledLevel_recenter_iff`).
* `SymplecticGeometry.Floer.BubbleLevelTree.IsPlacedConstLevelsMap.isConstRescaledLevels`: the
  images of the levels of one tree of rescaled differences have one choice of witnesses.
  Each level of a set with one choice of witnesses is a constant level
  (`IsConstRescaledLevels.isConstRescaledLevel`), and such a set stays one along a further
  subsequence (`IsConstRescaledLevels.comp_strictMono`), with its points read along a
  subsequence (`IsConstRescaledLevels.of_comp`), read in the indexing of a subsequence
  (`IsConstRescaledLevels.reindex`), with weaker sources (`IsConstRescaledLevels.mono`), along an
  embedding as a full subtree (`IsConstRescaledLevels.map_isFullSubtreeEmbedding`), and for a
  smaller set of levels (`IsConstRescaledLevels.subset`), and in `R` with its root pinned at
  another point (`isConstRescaledLevels_recenter_iff`). A single level has one choice of
  witnesses exactly when it is a constant level
  (`IsConstRescaledLevel.isConstRescaledLevels_singleton`,
  `isConstRescaledLevels_singleton_iff`). The maps of sources are injective,
  since two trees whose sources become equal must already have had rescalings that are not
  equivalent.
* `IsPlacedConstLevelsMap.isConstRescaledLevelsAcross`: the images of the levels of one tree of
  rescaled differences have one choice of witnesses that relates distinct sources by any `D`.
  Such a choice gives `IsConstRescaledLevels`
  (`IsConstRescaledLevelsAcross.isConstRescaledLevels`), and is the same as it for the relation
  that always holds (`isConstRescaledLevelsAcross_true_iff`); it has the transport lemmas `subset`,
  `comp_strictMono`, `reindex`, `mono` and `map_isFullSubtreeEmbedding` in the namespace
  `IsConstRescaledLevelsAcross`, with the hypothesis on `D` that each needs.
* `BubbleLevelTree.IsReplaceLeavesEmbedding.exists_eq_or_isConstRescaledLevelWithPoints`: the
  same as `exists_eq_or_isConstRescaledLevel`, with the points of the witnessing tree those of
  the tree whose leaves are replaced. A level with its points recorded is a constant level
  (`IsConstRescaledLevelWithPoints.isConstRescaledLevel`,
  `isConstRescaledLevelWithPoints_true_iff`),
  and it has the same transport lemmas as `IsConstRescaledLevel`, in the namespace
  `IsConstRescaledLevelWithPoints`, with the relation on the set of points carried along the map
  on points in `of_comp`, `reindex` and `add_const`.
* `IsPlacedConstLevelsMap.isConstRescaledLevelsWithPoints`: the images of the levels of one tree
  of rescaled differences have one choice of witnesses that records its points. Such a choice
  gives `IsConstRescaledLevels` (`IsConstRescaledLevelsWithPoints.isConstRescaledLevels`), is the
  same as it when nothing is recorded (`isConstRescaledLevelsWithPoints_true_iff`), and has the
  transport lemmas `subset`, `comp_strictMono`, `of_comp`, `reindex`, `mono` and
  `map_isFullSubtreeEmbedding` in the namespace `IsConstRescaledLevelsWithPoints`, with the
  relation on the set of points carried along the map on points as for
  `IsConstRescaledLevelWithPoints`.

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

open Classical in
/-- **Where each level of a tree `R` with spheres `U` comes from.** Given a tree `T` with
spheres `u`, trees `S k` embedded in `R` by `ι k`, a reindexing `φ` and, for each level `c` of
`T`, a set `Z c` of sequences of points, the data of a set `D` of levels of `T` embedded in `R`
by `ιT` with their spheres, and of trees `P k` of rescaled differences along `φ`
(`IsRescalingTree`), each at a level `level k` of `T`, of points `zP k i` of `Z (level k)`, the
centres of its root tending to its base point `wP k`,
whose levels other than their leaves go into `R` by `ιP k` as `IsPlacedConstLevelsMap` says, the
level `ρP k b` taking the place of the leaf `eP k b`: below the image of `level k` when it is in
`D`, at the root of `R` otherwise, with the constant sphere at `m k`, and with the bubbling points
of `P k` away from the root of `R`; such that every level of `R` is `ιT c`, `ι k j` or
`ιP k x`. -/
structure LevelSources (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (T : BubbleLevelTree w₁) (u : T.ι → OnePoint ℂ → M) {κ : Type*} {wS : κ → ℝ × ℝ}
    (S : ∀ k, BubbleLevelTree (wS k)) (ι : ∀ k, (S k).ι ↪ R.ι) (φ : ℕ → ℕ)
    (Z : T.ι → Set (ℕ → ℝ × ℝ)) where
  /-- The levels of `T` that are levels of `R`. -/
  D : Set T.ι
  /-- Where the levels of `D` go in `R`. -/
  ιT : D ↪ R.ι
  /-- A level of `D` keeps its sphere in `R`. -/
  sphere_ιT : ∀ c, U (ιT c) = u c
  /-- The index type of the trees of rescaled differences. -/
  κP : Type
  /-- The base points of the trees of rescaled differences, the limits of the centres of their
  roots. -/
  wP : κP → ℝ × ℝ
  /-- The trees of rescaled differences. -/
  P : ∀ k, BubbleLevelTree (wP k)
  /-- The level of `T` at which the tree `P k` sits. -/
  level : κP → T.ι
  /-- The index types of their leaves. -/
  mP : κP → Type
  /-- The leaves of the trees `P k`. -/
  eP : ∀ k, mP k ↪ (P k).ι
  /-- The points whose rescaled differences the trees `P k` describe. -/
  zP : ∀ k, mP k → ℕ → ℝ × ℝ
  /-- The points of `P k` are sequences of `Z` at the level of `P k`. -/
  zP_mem : ∀ k i, zP k i ∈ Z (level k)
  /-- The centres of the levels of the trees `P k`. -/
  cP : ∀ k, (P k).ι → ℕ → ℝ × ℝ
  /-- The scales of the levels of the trees `P k`. -/
  εP : ∀ k, (P k).ι → ℕ → ℝ
  /-- Each `P k` is a tree of rescaled differences of its points along `φ`, the centres of its
  root tending to its base point `wP k`. -/
  isRescalingTree : ∀ k, (P k).IsRescalingTree (zP k) (wP k) φ (eP k) (cP k) (εP k)
  /-- Where the levels of the trees `P k` other than their leaves go in `R`. -/
  ιP : ∀ k, {x // x ∉ range (eP k)} → R.ι
  /-- The value of the constant spheres of the images of the levels of `P k`. -/
  m : κP → M
  /-- The levels of `R` that take the places of the leaves of the trees `P k`. -/
  ρP : ∀ k, mP k → R.ι
  /-- The levels of `P k` other than its leaves go into `R` injectively, with their parents and
  the constant sphere at `m k`, below the image of `level k` when it is in `D`, and at the root
  of `R` otherwise; the images of the levels other than the root of `P k` have their bubbling
  points, the level `ρP k b` is a child of the image of the parent of the leaf `eP k b`, with the
  bubbling point of that leaf, and every child of an image is an image or some `ρP k b`
  (`IsPlacedConstLevelsMap`). -/
  isPlacedConstLevelsMap : ∀ k, R.IsPlacedConstLevelsMap U (P k) (eP k)
    (if h : level k ∈ D then some (ιT ⟨level k, h⟩) else none) (m k) (ρP k) (ιP k)
  /-- The image of a level of `P k` other than the root of `R` has the bubbling point of that
  level. -/
  w_eq : ∀ k x, R.parent (ιP k x) ≠ none → R.w (ιP k x) = (P k).w x.val
  /-- Every level of `R` comes from `D`, from some `S k` or from some `P k`. -/
  exists_eq : ∀ X, (∃ c, ιT c = X) ∨ (∃ k j, ι k j = X) ∨ ∃ k x, ιP k x = X

namespace LevelSources

variable {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {T : BubbleLevelTree w₁}
  {u : T.ι → OnePoint ℂ → M} {κ : Type*} {wS : κ → ℝ × ℝ} {S : ∀ k, BubbleLevelTree (wS k)}
  {ι : ∀ k, (S k).ι ↪ R.ι} {φ : ℕ → ℕ} {Z : T.ι → Set (ℕ → ℝ × ℝ)}

/-- If the image of every level of a tree `P k` has a parent in `R`, none of them is the root
of `R`. -/
theorem ιP_ne_root (C : R.LevelSources U T u S ι φ Z)
    (hP : ∀ k x, R.parent (C.ιP k x) ≠ none) (k : C.κP) (x : {x // x ∉ range (C.eP k)}) :
    C.ιP k x ≠ R.root :=
  fun h ↦ hP k x (by rw [h, parent_root])

/-- If no image of a level of a tree `P k` is the root of `R`, then the level of `T` at which
each `P k` sits is a level of `D`: the root of `P k` has a parent in `R`. -/
theorem level_mem_D (C : R.LevelSources U T u S ι φ Z)
    (hP : ∀ k x, R.parent (C.ιP k x) ≠ none) (k : C.κP) : C.level k ∈ C.D := by
  by_contra h
  obtain ⟨x, hx⟩ : ∃ x : {x // x ∉ range (C.eP k)}, (C.P k).parent x.val = none :=
    ⟨⟨(C.P k).root, fun ⟨b, hb⟩ ↦ (C.isRescalingTree k).apply_ne_root b hb⟩, (C.P k).parent_root⟩
  exact hP k x (by
    rw [(C.isPlacedConstLevelsMap k).parent_eq_of_parent_eq_none x hx, dite_eq_right h])

/-- Conversely, if the level of `T` at which each tree `P k` sits is a level of `D`, the image of
every level of each `P k` has a parent in `R`. -/
theorem parent_ιP_ne_none (C : R.LevelSources U T u S ι φ Z) (hD : ∀ k, C.level k ∈ C.D)
    (k : C.κP) (x : {x // x ∉ range (C.eP k)}) : R.parent (C.ιP k x) ≠ none := by
  have h := C.isPlacedConstLevelsMap k
  rw [dite_eq_left (hD k)] at h
  exact h.parent_ne_none (C.isRescalingTree k).parent_ne_some_apply x

/-- The level of `R` that takes the place of a leaf of a tree `P k` is a child of the image of
the parent of that leaf. -/
theorem exists_parent_ρP_eq_some (C : R.LevelSources U T u S ι φ Z) (k : C.κP) (b : C.mP k) :
    ∃ x, (C.P k).parent (C.eP k b) = some x.val ∧ R.parent (C.ρP k b) = some (C.ιP k x) := by
  obtain ⟨x, hx⟩ := (C.P k).exists_parent_eq_some ((C.isRescalingTree k).apply_ne_root b)
  exact ⟨⟨x, (C.P k).notMem_range_of_parent_eq_some (C.eP k)
    (C.isRescalingTree k).parent_ne_some_apply hx⟩, hx,
    ((C.isPlacedConstLevelsMap k).leaf b _ hx).1⟩

/-- The level of `R` that takes the place of a leaf of a tree `P k` is not the root of `R`. -/
theorem ρP_ne_root (C : R.LevelSources U T u S ι φ Z) (k : C.κP) (b : C.mP k) :
    C.ρP k b ≠ R.root :=
  have ⟨_, _, h⟩ := C.exists_parent_ρP_eq_some k b
  R.ne_root_of_parent_eq_some h

/-- **Where the levels come from, along a contraction.** Let `f` be an injection from the levels
of a tree `R'` into those of `R`, whose range has every level but the root, such that a level
of `R'` is a child of another exactly when their images are, and that keeps the bubbling points
of the levels other than the root of `R'`, as `exists_root_contraction` gives. Let no image of a
level of a tree `P k` be the root of `R`, and let the trees `S k` embed in `R'` by `ι' k`, over
their embeddings in `R`. Then the account `C` of the levels of `R` passes to one of the levels of
`R'`, with the spheres `U ∘ f` and the trees `S k` embedded by `ι'`: its levels of `T` are those
of `D` sent into the range of `f`, each with its preimage, and it has the same trees of rescaled
differences, their constant levels and the places of their leaves mapped to the preimages of
their images in `R`. -/
@[expose] noncomputable def comap (C : R.LevelSources U T u S ι φ Z) {w₂ : ℝ × ℝ}
    {R' : BubbleLevelTree w₂} {f : R'.ι → R.ι} (hf : Injective f)
    (hrange : ∀ X, X ≠ R.root → X ∈ range f)
    (hpar : ∀ b b', R'.parent b = some b' ↔ R.parent (f b) = some (f b'))
    (hw : ∀ b, b ≠ R'.root → R'.w b = R.w (f b))
    (hP : ∀ k x, R.parent (C.ιP k x) ≠ none) {ι' : ∀ k, (S k).ι ↪ R'.ι}
    (hι' : ∀ k j, f (ι' k j) = ι k j) :
    R'.LevelSources (fun b ↦ U (f b)) T u S ι' φ Z where
  D := {c | ∃ hc : c ∈ C.D, C.ιT ⟨c, hc⟩ ∈ range f}
  ιT := ⟨fun c ↦ Classical.choose c.property.2, fun c c' h ↦ by
    have := C.ιT.injective ((Classical.choose_spec c.property.2).symm.trans
      ((congrArg f h).trans (Classical.choose_spec c'.property.2)))
    exact Subtype.ext (Subtype.mk.inj this)⟩
  sphere_ιT c := (congrArg U (Classical.choose_spec c.property.2)).trans (C.sphere_ιT _)
  κP := C.κP
  wP := C.wP
  P := C.P
  level := C.level
  mP := C.mP
  eP := C.eP
  zP := C.zP
  zP_mem := C.zP_mem
  cP := C.cP
  εP := C.εP
  isRescalingTree := C.isRescalingTree
  ιP k x := Classical.choose (hrange _ (C.ιP_ne_root hP k x))
  m := C.m
  ρP k b := Classical.choose (hrange _ (C.ρP_ne_root k b))
  isPlacedConstLevelsMap k := by
    have hgP (x) : f (Classical.choose (hrange _ (C.ιP_ne_root hP k x))) = C.ιP k x :=
      Classical.choose_spec (hrange _ (C.ιP_ne_root hP k x))
    have H := C.isPlacedConstLevelsMap k
    refine H.comap hf hpar hw (fun x hx ↦ ?_)
      (fun b ↦ Classical.choose_spec (hrange _ (C.ρP_ne_root k b))) hgP
    have h₀ := H.parent_eq_of_parent_eq_none x hx
    rw [dite_eq_left (C.level_mem_D hP k)] at h₀
    split_ifs with h
    · exact (hpar _ _).2 ((congrArg R.parent (hgP x)).trans (h₀.trans
        (congrArg some (Classical.choose_spec h.2).symm)))
    · cases hb : R'.parent (Classical.choose (hrange _ (C.ιP_ne_root hP k x))) with
      | none => rfl
      | some b' =>
        exact absurd ⟨C.level_mem_D hP k, b', Option.some_injective _
          (((hpar _ _).1 hb).symm.trans ((congrArg R.parent (hgP x)).trans h₀))⟩ h
  w_eq k x hx := by
    rw [hw _ fun h ↦ hx (by rw [h, parent_root]),
      Classical.choose_spec (hrange _ (C.ιP_ne_root hP k x))]
    exact C.w_eq k x (hP k x)
  exists_eq X := by
    rcases C.exists_eq (f X) with ⟨c, h⟩ | ⟨k, j, h⟩ | ⟨k, x, h⟩
    · exact .inl ⟨⟨c, c.property, X, h.symm⟩,
        hf ((Classical.choose_spec (p := fun y ↦ f y = C.ιT c) ⟨X, h.symm⟩).trans h)⟩
    · exact .inr (.inl ⟨k, j, hf ((hι' k j).trans h)⟩)
    · exact .inr (.inr ⟨k, x,
        hf ((Classical.choose_spec (hrange _ (C.ιP_ne_root hP k x))).trans h)⟩)

section comap

variable (C : R.LevelSources U T u S ι φ Z) {w₂ : ℝ × ℝ} {R' : BubbleLevelTree w₂}
  {f : R'.ι → R.ι} (hf : Injective f) (hrange : ∀ X, X ≠ R.root → X ∈ range f)
  (hpar : ∀ b b', R'.parent b = some b' ↔ R.parent (f b) = some (f b'))
  (hw : ∀ b, b ≠ R'.root → R'.w b = R.w (f b))
  (hP : ∀ k x, R.parent (C.ιP k x) ≠ none) {ι' : ∀ k, (S k).ι ↪ R'.ι}
  (hι' : ∀ k j, f (ι' k j) = ι k j)

/-- The levels of `T` that the account along a contraction has are those of `D` whose images lie
in the range of `f`. -/
@[simp] theorem mem_comap_D {c : T.ι} :
    c ∈ (C.comap hf hrange hpar hw hP hι').D ↔ ∃ hc : c ∈ C.D, C.ιT ⟨c, hc⟩ ∈ range f :=
  Iff.rfl

variable {hf hrange hpar hw hP hι'} in
/-- A level of `D` that the account along a contraction has goes, by `f`, to its image under
`ιT`. -/
theorem apply_comap_ιT (c : (C.comap hf hrange hpar hw hP hι').D) :
    f ((C.comap hf hrange hpar hw hP hι').ιT c) =
      C.ιT ⟨c, ((C.mem_comap_D hf hrange hpar hw hP hι').1 c.property).1⟩ :=
  Classical.choose_spec ((C.mem_comap_D hf hrange hpar hw hP hι').1 c.property).2

variable {hf hrange hpar hw hP hι'} in
/-- A level of `T` that `C` has and the account along a contraction has not goes to a level of
`R` outside the range of `f`. -/
theorem ιT_notMem_range_of_notMem_comap_D {c : T.ι} (hc : c ∈ C.D)
    (hc' : c ∉ (C.comap hf hrange hpar hw hP hι').D) : C.ιT ⟨c, hc⟩ ∉ range f :=
  fun h ↦ hc' ((C.mem_comap_D hf hrange hpar hw hP hι').2 ⟨hc, h⟩)

@[simp] theorem comap_κP : (C.comap hf hrange hpar hw hP hι').κP = C.κP := rfl

@[simp] theorem comap_wP : (C.comap hf hrange hpar hw hP hι').wP = C.wP := rfl

@[simp] theorem comap_P : (C.comap hf hrange hpar hw hP hι').P = C.P := rfl

@[simp] theorem comap_level : (C.comap hf hrange hpar hw hP hι').level = C.level := rfl

@[simp] theorem comap_mP : (C.comap hf hrange hpar hw hP hι').mP = C.mP := rfl

@[simp] theorem comap_eP : (C.comap hf hrange hpar hw hP hι').eP = C.eP := rfl

@[simp] theorem comap_zP : (C.comap hf hrange hpar hw hP hι').zP = C.zP := rfl

@[simp] theorem comap_cP : (C.comap hf hrange hpar hw hP hι').cP = C.cP := rfl

@[simp] theorem comap_εP : (C.comap hf hrange hpar hw hP hι').εP = C.εP := rfl

@[simp] theorem comap_m : (C.comap hf hrange hpar hw hP hι').m = C.m := rfl

/-- The account along a contraction sends a constant level of a tree `P k` to a preimage under
`f` of its image under `C`. -/
theorem apply_comap_ιP (k : C.κP) (x : {x // x ∉ range (C.eP k)}) :
    f ((C.comap hf hrange hpar hw hP hι').ιP k x) = C.ιP k x :=
  Classical.choose_spec (hrange _ (C.ιP_ne_root hP k x))

/-- The account along a contraction sends the place of a leaf of a tree `P k` to a preimage
under `f` of its place under `C`. -/
theorem apply_comap_ρP (k : C.κP) (b : C.mP k) :
    f ((C.comap hf hrange hpar hw hP hι').ρP k b) = C.ρP k b :=
  Classical.choose_spec (hrange _ (C.ρP_ne_root k b))

end comap

/-- **Where the levels come from, with other trees and larger sets of points.** An account `C` of
the levels of `R` is also one with trees `S' k'` embedded in `R` by `ι' k'` in place of the trees
`S k` and their embeddings `ι k`, when each `ι k j` is some `ι' k' j'`, and with sets `Z' c` in
place of the `Z c`, when these contain them. It keeps all the data of `C`. -/
@[expose] def mono (C : R.LevelSources U T u S ι φ Z) {κ' : Type*} {wS' : κ' → ℝ × ℝ}
    {S' : ∀ k, BubbleLevelTree (wS' k)} {ι' : ∀ k, (S' k).ι ↪ R.ι}
    (hι : ∀ k j, ∃ k' j', ι' k' j' = ι k j) {Z' : T.ι → Set (ℕ → ℝ × ℝ)}
    (hZ : ∀ c, Z c ⊆ Z' c) :
    R.LevelSources U T u S' ι' φ Z' :=
  { C with
    zP_mem := fun k i ↦ hZ _ (C.zP_mem k i)
    exists_eq := fun X ↦ (C.exists_eq X).imp_right (Or.imp_left fun ⟨k, j, h⟩ ↦
      let ⟨k', j', h'⟩ := hι k j
      ⟨k', j', h'.trans h⟩) }

section mono

variable (C : R.LevelSources U T u S ι φ Z) {κ' : Type*} {wS' : κ' → ℝ × ℝ}
  {S' : ∀ k, BubbleLevelTree (wS' k)} {ι' : ∀ k, (S' k).ι ↪ R.ι}
  (hι : ∀ k j, ∃ k' j', ι' k' j' = ι k j) {Z' : T.ι → Set (ℕ → ℝ × ℝ)} (hZ : ∀ c, Z c ⊆ Z' c)

@[simp] theorem mono_D : (C.mono hι hZ).D = C.D := rfl

@[simp] theorem mono_ιT : (C.mono hι hZ).ιT = C.ιT := rfl

@[simp] theorem mono_κP : (C.mono hι hZ).κP = C.κP := rfl

@[simp] theorem mono_wP : (C.mono hι hZ).wP = C.wP := rfl

@[simp] theorem mono_P : (C.mono hι hZ).P = C.P := rfl

@[simp] theorem mono_level : (C.mono hι hZ).level = C.level := rfl

@[simp] theorem mono_mP : (C.mono hι hZ).mP = C.mP := rfl

@[simp] theorem mono_eP : (C.mono hι hZ).eP = C.eP := rfl

@[simp] theorem mono_zP : (C.mono hι hZ).zP = C.zP := rfl

@[simp] theorem mono_cP : (C.mono hι hZ).cP = C.cP := rfl

@[simp] theorem mono_εP : (C.mono hι hZ).εP = C.εP := rfl

@[simp] theorem mono_ιP : (C.mono hι hZ).ιP = C.ιP := rfl

@[simp] theorem mono_m : (C.mono hι hZ).m = C.m := rfl

@[simp] theorem mono_ρP : (C.mono hι hZ).ρP = C.ρP := rfl

end mono

end LevelSources

/-! ### Constant levels of trees of rescaled differences -/

/-- **A constant level of a tree of rescaled differences.** A level `X` of a tree `R` with
spheres `U` is the image of a level other than a leaf of a tree `Q` of rescaled differences
(`IsRescalingTree`) along `φ`, under a map of these levels into `R` as `IsPlacedConstLevelsMap`
says, below some level or at the root of `R`, with a constant sphere, and with levels `ρ b` of `R`
in place of the leaves `eQ b`; every point of `Q` satisfies `Y s` for one source `s`, the same
for all the points of `Q`; and the value `m` of the constant sphere is related to `s` and to the
base point `wQ` of `Q` by `V s wQ m`. So the image of each constant level of `Q` with a
parent in `Q` has the bubbling point of that level, and its children in `R` are the images of
its constant children and the levels `ρ b` of its leaves `eQ b`, each at the bubbling point of
that child in `Q`. -/
def IsConstRescaledLevel (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M) (φ : ℕ → ℕ)
    {σ : Type*} (Y : σ → (ℕ → ℝ × ℝ) → Prop) (V : σ → ℝ × ℝ → M → Prop) (X : R.ι) : Prop :=
  ∃ (s : σ) (wQ : ℝ × ℝ) (Q : BubbleLevelTree wQ) (τ : Type) (eQ : τ ↪ Q.ι)
    (zQ : τ → ℕ → ℝ × ℝ) (cQ : Q.ι → ℕ → ℝ × ℝ) (εQ : Q.ι → ℕ → ℝ)
    (ιQ : {x // x ∉ range eQ} → R.ι) (ρ : τ → R.ι) (B : Option R.ι) (m : M),
    Q.IsRescalingTree zQ wQ φ eQ cQ εQ ∧ (∀ i, Y s (zQ i)) ∧ V s wQ m ∧
      R.IsPlacedConstLevelsMap U Q eQ B m ρ ιQ ∧ X ∈ range ιQ

theorem isConstRescaledLevel_def (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (φ : ℕ → ℕ) {σ : Type*} (Y : σ → (ℕ → ℝ × ℝ) → Prop) (V : σ → ℝ × ℝ → M → Prop)
    (X : R.ι) :
    R.IsConstRescaledLevel U φ Y V X ↔
      ∃ (s : σ) (wQ : ℝ × ℝ) (Q : BubbleLevelTree wQ) (τ : Type) (eQ : τ ↪ Q.ι)
        (zQ : τ → ℕ → ℝ × ℝ) (cQ : Q.ι → ℕ → ℝ × ℝ) (εQ : Q.ι → ℕ → ℝ)
        (ιQ : {x // x ∉ range eQ} → R.ι) (ρ : τ → R.ι) (B : Option R.ι) (m : M),
        Q.IsRescalingTree zQ wQ φ eQ cQ εQ ∧ (∀ i, Y s (zQ i)) ∧ V s wQ m ∧
          R.IsPlacedConstLevelsMap U Q eQ B m ρ ιQ ∧ X ∈ range ιQ :=
  Iff.rfl

variable {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {φ : ℕ → ℕ} {σ : Type*}
  {Y : σ → (ℕ → ℝ × ℝ) → Prop} {V : σ → ℝ × ℝ → M → Prop}

/-- The image of a level other than a leaf of a tree of rescaled differences along `φ`, whose
points all satisfy `Y s`, under a map as `IsPlacedConstLevelsMap` says with constant value `m`
such that `V s wQ m`, is a constant level of a tree of rescaled differences. -/
theorem IsPlacedConstLevelsMap.isConstRescaledLevel {wQ : ℝ × ℝ} {Q : BubbleLevelTree wQ}
    {τ : Type} {eQ : τ ↪ Q.ι} {B : Option R.ι} {m : M} {ρ : τ → R.ι}
    {ιQ : {x // x ∉ range eQ} → R.ι} (h : R.IsPlacedConstLevelsMap U Q eQ B m ρ ιQ)
    {zQ : τ → ℕ → ℝ × ℝ} {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ}
    (hQ : Q.IsRescalingTree zQ wQ φ eQ cQ εQ) {s : σ} (hY : ∀ i, Y s (zQ i)) (hV : V s wQ m)
    (x : {x // x ∉ range eQ}) : R.IsConstRescaledLevel U φ Y V (ιQ x) :=
  (isConstRescaledLevel_def ..).2 ⟨s, wQ, Q, τ, eQ, zQ, cQ, εQ, ιQ, ρ, B, m, hQ, hY, hV, h, x, rfl⟩

/-! ### Constant levels that record the points of their tree -/

/-- **A constant level of a tree of rescaled differences, with its points recorded.** The same as
`IsConstRescaledLevel`, and moreover the set `range zQ` of all the points of the witnessing tree
`Q` satisfies `A s` for the source `s` of its points. So, unlike `IsConstRescaledLevel`, this can
say which points the tree has, such as all the points of a given family. -/
def IsConstRescaledLevelWithPoints (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (φ : ℕ → ℕ) {σ : Type*} (Y : σ → (ℕ → ℝ × ℝ) → Prop) (V : σ → ℝ × ℝ → M → Prop)
    (A : σ → Set (ℕ → ℝ × ℝ) → Prop) (X : R.ι) : Prop :=
  ∃ (s : σ) (wQ : ℝ × ℝ) (Q : BubbleLevelTree wQ) (τ : Type) (eQ : τ ↪ Q.ι)
    (zQ : τ → ℕ → ℝ × ℝ) (cQ : Q.ι → ℕ → ℝ × ℝ) (εQ : Q.ι → ℕ → ℝ)
    (ιQ : {x // x ∉ range eQ} → R.ι) (ρ : τ → R.ι) (B : Option R.ι) (m : M),
    Q.IsRescalingTree zQ wQ φ eQ cQ εQ ∧ (∀ i, Y s (zQ i)) ∧ V s wQ m ∧ A s (range zQ) ∧
      R.IsPlacedConstLevelsMap U Q eQ B m ρ ιQ ∧ X ∈ range ιQ

theorem isConstRescaledLevelWithPoints_def (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (φ : ℕ → ℕ) {σ : Type*} (Y : σ → (ℕ → ℝ × ℝ) → Prop) (V : σ → ℝ × ℝ → M → Prop)
    (A : σ → Set (ℕ → ℝ × ℝ) → Prop) (X : R.ι) :
    R.IsConstRescaledLevelWithPoints U φ Y V A X ↔
      ∃ (s : σ) (wQ : ℝ × ℝ) (Q : BubbleLevelTree wQ) (τ : Type) (eQ : τ ↪ Q.ι)
        (zQ : τ → ℕ → ℝ × ℝ) (cQ : Q.ι → ℕ → ℝ × ℝ) (εQ : Q.ι → ℕ → ℝ)
        (ιQ : {x // x ∉ range eQ} → R.ι) (ρ : τ → R.ι) (B : Option R.ι) (m : M),
        Q.IsRescalingTree zQ wQ φ eQ cQ εQ ∧ (∀ i, Y s (zQ i)) ∧ V s wQ m ∧ A s (range zQ) ∧
          R.IsPlacedConstLevelsMap U Q eQ B m ρ ιQ ∧ X ∈ range ιQ :=
  Iff.rfl

variable {A : σ → Set (ℕ → ℝ × ℝ) → Prop}

/-- The image of a level other than a leaf of a tree of rescaled differences along `φ`, whose
points all satisfy `Y s` and form a set satisfying `A s`, under a map as `IsPlacedConstLevelsMap`
says with constant value `m` such that `V s wQ m`, is a constant level of a tree of rescaled
differences with its points recorded by `A`. -/
theorem IsPlacedConstLevelsMap.isConstRescaledLevelWithPoints {wQ : ℝ × ℝ}
    {Q : BubbleLevelTree wQ} {τ : Type} {eQ : τ ↪ Q.ι} {B : Option R.ι} {m : M} {ρ : τ → R.ι}
    {ιQ : {x // x ∉ range eQ} → R.ι} (h : R.IsPlacedConstLevelsMap U Q eQ B m ρ ιQ)
    {zQ : τ → ℕ → ℝ × ℝ} {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ}
    (hQ : Q.IsRescalingTree zQ wQ φ eQ cQ εQ) {s : σ} (hY : ∀ i, Y s (zQ i)) (hV : V s wQ m)
    (hA : A s (range zQ)) (x : {x // x ∉ range eQ}) :
    R.IsConstRescaledLevelWithPoints U φ Y V A (ιQ x) :=
  (isConstRescaledLevelWithPoints_def ..).2
    ⟨s, wQ, Q, τ, eQ, zQ, cQ, εQ, ιQ, ρ, B, m, hQ, hY, hV, hA, h, x, rfl⟩

/-- **Forgetting the points.** A constant level of a tree of rescaled differences with its points
recorded is a constant level of a tree of rescaled differences. -/
theorem IsConstRescaledLevelWithPoints.isConstRescaledLevel {X : R.ι}
    (h : R.IsConstRescaledLevelWithPoints U φ Y V A X) : R.IsConstRescaledLevel U φ Y V X := by
  obtain ⟨s, _, _, _, _, _, _, _, _, _, _, _, hQ, hY, hV, -, hι, x, rfl⟩ :=
    (isConstRescaledLevelWithPoints_def ..).1 h
  exact hι.isConstRescaledLevel hQ hY hV x

/-- Recording nothing of the points gives back `IsConstRescaledLevel`. -/
@[simp]
theorem isConstRescaledLevelWithPoints_true_iff {X : R.ι} :
    R.IsConstRescaledLevelWithPoints U φ Y V (fun _ _ ↦ True) X ↔
      R.IsConstRescaledLevel U φ Y V X := by
  refine ⟨IsConstRescaledLevelWithPoints.isConstRescaledLevel, fun h ↦ ?_⟩
  obtain ⟨s, _, _, _, _, _, _, _, _, _, _, _, hQ, hY, hV, hι, x, rfl⟩ :=
    (isConstRescaledLevel_def ..).1 h
  exact hι.isConstRescaledLevelWithPoints (A := fun _ _ ↦ True) hQ hY hV trivial x

/-- **The levels of a tree with the leaves of a tree of rescaled differences replaced, with their
points recorded.** If `R` is a tree `P` of rescaled differences along `φ` with each leaf `e a`
replaced by a tree `S a` (`IsReplaceLeavesEmbedding`), all the points of `P` satisfy `Y s` for one
source `s`, their set `range z` satisfies `A s`, and `V s q m` holds for the value `m` of its
constant spheres and the limit `q` of its points, then every level of `R` that is not the image of
a level of some `S a` is a constant level whose witnessing tree has its set of points satisfying
`A s`: the witnessing tree is `P` with its root pinned at `q`, with the same points. The root of
`P` need not be pinned at `q`. With `A s' Z` the relation `Z = range z`, the points of the
witnessing tree are exactly those of `P`. -/
theorem IsReplaceLeavesEmbedding.exists_eq_or_isConstRescaledLevelWithPoints {p : ℝ × ℝ}
    {P : BubbleLevelTree p} {t : Type} {e : t ↪ P.ι} {m : M} {w₁ : ℝ × ℝ}
    {S : t → BubbleLevelTree w₁} {W : ∀ a, (S a).ι → OnePoint ℂ → M} {ιS : ∀ a, (S a).ι ↪ R.ι}
    {ιP : {x // x ∉ range e} → R.ι} (hR : R.IsReplaceLeavesEmbedding U P e m W ιS ιP)
    {z : t → ℕ → ℝ × ℝ} {c : P.ι → ℕ → ℝ × ℝ} {ε : P.ι → ℕ → ℝ}
    {q : ℝ × ℝ} (hP : P.IsRescalingTree z q φ e c ε) {s : σ} (hY : ∀ a, Y s (z a))
    (hV : V s q m) (hA : A s (range z)) (X : R.ι) :
    (∃ a j, ιS a j = X) ∨ R.IsConstRescaledLevelWithPoints U φ Y V A X := by
  rcases hR.exists_eq X with ⟨a, j, rfl⟩ | ⟨x, rfl⟩
  · exact .inl ⟨a, j, rfl⟩
  · -- `P` with its root pinned at the limit `q` of its points.
    exact .inr (((isPlacedConstLevelsMap_recenter_source_iff q).2
      (hR.isPlacedConstLevelsMap hP.parent_ne_some_apply)).isConstRescaledLevelWithPoints
      ((isRescalingTree_recenter_iff q).2 hP) hY hV hA x)

namespace IsConstRescaledLevelWithPoints

variable {X : R.ι}

/-- **Along a further subsequence.** A constant level with its points recorded along `φ` is one
along `φ ∘ ψ`, for a strictly increasing `ψ`, with the same points. -/
theorem comp_strictMono (h : R.IsConstRescaledLevelWithPoints U φ Y V A X) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : R.IsConstRescaledLevelWithPoints U (φ ∘ ψ) Y V A X := by
  obtain ⟨s, _, _, _, _, _, _, _, _, _, _, _, hQ, hY, hV, hA, hι, x, rfl⟩ :=
    (isConstRescaledLevelWithPoints_def ..).1 h
  exact hι.isConstRescaledLevelWithPoints (hQ.comp_strictMono hψ) hY hV hA x

/-- **Points of a subsequence.** Let `φ₀` be injective and `L` lift points: if every point `z`
that a source `Y s` allows is the sequence `L s z ∘ φ₀`, for a point `L s z` that the source
`Y' (f s)` allows, the relation `V s` implies `V' (f s)`, and `A s Z` implies `A' (f s)` of the
set `L s '' Z` of the lifts of the points of `Z`, then a constant level of a tree of rescaled
differences along `φ` with its points recorded by `A` is one along `φ₀ ∘ φ` with its points, the
lifts of the old ones, recorded by `A'` (`IsRescalingTree.of_comp`). -/
theorem of_comp (h : R.IsConstRescaledLevelWithPoints U φ Y V A X) {φ₀ : ℕ → ℕ}
    (hφ₀ : Injective φ₀) {σ' : Type*} {Y' : σ' → (ℕ → ℝ × ℝ) → Prop}
    {V' : σ' → ℝ × ℝ → M → Prop} {A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} (f : σ → σ')
    (L : σ → (ℕ → ℝ × ℝ) → ℕ → ℝ × ℝ)
    (hY : ∀ s z, Y s z → z = (fun ν ↦ L s z (φ₀ ν)) ∧ Y' (f s) (L s z))
    (hV : ∀ s w m, V s w m → V' (f s) w m) (hA : ∀ s Z, A s Z → A' (f s) (L s '' Z)) :
    R.IsConstRescaledLevelWithPoints U (φ₀ ∘ φ) Y' V' A' X := by
  obtain ⟨s, _, _, _, _, zQ, _, _, _, _, _, _, hQ, hz, hVs, hAs, hι, x, rfl⟩ :=
    (isConstRescaledLevelWithPoints_def ..).1 h
  have hA' := hA _ _ hAs
  rw [← range_comp] at hA'
  rw [show zQ = fun i ν ↦ L s (zQ i) (φ₀ ν) from funext fun i ↦ (hY s _ (hz i)).1] at hQ
  exact hι.isConstRescaledLevelWithPoints (hQ.of_comp hφ₀) (fun i ↦ (hY s _ (hz i)).2)
    (hV _ _ _ hVs) hA' x

/-- **Read in the indexing of a subsequence.** If, for every point `w` that a source `Y s`
allows, the source `Y' (f s)` allows the point `fun ν ↦ w (χ ν)`, the relation `V s` implies
`V' (f s)`, and `A s Z` implies `A' (f s)` of the set of the readings of the sequences of `Z`,
then a constant level of a tree of rescaled differences along `χ ∘ φ` with its points recorded by
`A` is one along `φ` with its points recorded by `A'` (`IsRescalingTree.reindex`). No hypothesis
on `χ` is needed; `of_comp` goes the other way. -/
theorem reindex {χ : ℕ → ℕ} (h : R.IsConstRescaledLevelWithPoints U (χ ∘ φ) Y V A X)
    {σ' : Type*} {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop}
    {A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} (f : σ → σ')
    (hY : ∀ s w, Y s w → Y' (f s) fun ν ↦ w (χ ν)) (hV : ∀ s w m, V s w m → V' (f s) w m)
    (hA : ∀ s Z, A s Z → A' (f s) ((fun w ν ↦ w (χ ν)) '' Z)) :
    R.IsConstRescaledLevelWithPoints U φ Y' V' A' X := by
  obtain ⟨s, _, _, _, _, zQ, _, _, _, _, _, _, hQ, hz, hVs, hAs, hι, x, rfl⟩ :=
    (isConstRescaledLevelWithPoints_def ..).1 h
  have hA' := hA _ _ hAs
  rw [← range_comp] at hA'
  exact hι.isConstRescaledLevelWithPoints hQ.reindex (fun i ↦ hY s _ (hz i)) (hV _ _ _ hVs) hA' x

/-- **Weaker sources.** A constant level of a tree of rescaled differences with its points
recorded by `A`, whose points come from the sources `Y` and whose value comes from `V`, is one
with its points recorded by `A'`, whose points come from `Y'` and whose value comes from `V'`, if
`Y s`, `V s` and `A s` imply `Y' (f s)`, `V' (f s)` and `A' (f s)`. -/
theorem mono (h : R.IsConstRescaledLevelWithPoints U φ Y V A X) {σ' : Type*}
    {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop}
    {A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} (f : σ → σ') (hY : ∀ s z, Y s z → Y' (f s) z)
    (hV : ∀ s w m, V s w m → V' (f s) w m) (hA : ∀ s Z, A s Z → A' (f s) Z) :
    R.IsConstRescaledLevelWithPoints U φ Y' V' A' X :=
  h.of_comp injective_id f (fun _ z ↦ z) (fun s z hz ↦ ⟨rfl, hY s z hz⟩) hV
    fun s Z hZ ↦ by simpa only [image_id'] using hA s Z hZ

/-- **Along a full subtree.** A constant level with its points recorded in `R₁` goes to one in `R`
under an embedding of `R₁` into `R` as a full subtree (`IsFullSubtreeEmbedding`), with the same
witnessing tree. -/
theorem map_isFullSubtreeEmbedding {w₁ : ℝ × ℝ} {R₁ : BubbleLevelTree w₁}
    {U₁ : R₁.ι → OnePoint ℂ → M} {ι : R₁.ι ↪ R.ι} (hι : R.IsFullSubtreeEmbedding U R₁ U₁ ι)
    {X : R₁.ι} (h : R₁.IsConstRescaledLevelWithPoints U₁ φ Y V A X) :
    R.IsConstRescaledLevelWithPoints U φ Y V A (ι X) := by
  obtain ⟨s, _, _, _, _, _, _, _, _, _, _, _, hQ, hY, hV, hA, hc, x, rfl⟩ :=
    (isConstRescaledLevelWithPoints_def ..).1 h
  obtain ⟨B, hB⟩ := hc.exists_map_isFullSubtreeEmbedding hι
  exact hB.isConstRescaledLevelWithPoints hQ hY hV hA x

/-- **Translated points.** A constant level of a tree of rescaled differences with its points
recorded by `A`, whose points come from the sources `Y` and whose value comes from `V`, is one
with its points recorded by `A'`, whose points come from `Y'` and whose value comes from `V'`, if
for every point `z` that `Y s` allows, `Y' (f s)` allows the translated point `z + v`,
`V s w m` implies `V' (f s) (w + v) m`, and `A s Z` implies `A' (f s)` of the set of the
translates by `v` of the sequences of `Z`. The tree of the translated points is the same tree with
its root pinned at the translated base point (`IsRescalingTree.add_const`). -/
theorem add_const (h : R.IsConstRescaledLevelWithPoints U φ Y V A X) {σ' : Type*}
    {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop}
    {A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} (f : σ → σ') (v : ℝ × ℝ)
    (hY : ∀ s z, Y s z → Y' (f s) fun ν ↦ z ν + v)
    (hV : ∀ s w m, V s w m → V' (f s) (w + v) m)
    (hA : ∀ s Z, A s Z → A' (f s) ((fun z ν ↦ z ν + v) '' Z)) :
    R.IsConstRescaledLevelWithPoints U φ Y' V' A' X := by
  obtain ⟨s, wQ, Q, _, _, zQ, _, _, _, _, _, _, hQ, hz, hVs, hAs, hι, x, rfl⟩ :=
    (isConstRescaledLevelWithPoints_def ..).1 h
  have hA' := hA _ _ hAs
  rw [← range_comp] at hA'
  exact ((isPlacedConstLevelsMap_recenter_source_iff (wQ + v)).2
    hι).isConstRescaledLevelWithPoints ((isRescalingTree_recenter_iff _).2 (hQ.add_const v))
    (fun i ↦ hY s _ (hz i)) (hV _ _ _ hVs) hA' x

end IsConstRescaledLevelWithPoints

/-- **Pinning the root elsewhere.** A level is a constant level with its points recorded in
`R.recenter w₁` exactly when it is one in `R`: the two trees have the same levels and parents
(`isPlacedConstLevelsMap_recenter_iff`). -/
@[simp]
theorem isConstRescaledLevelWithPoints_recenter_iff (w₁ : ℝ × ℝ) {X : R.ι} :
    (R.recenter w₁).IsConstRescaledLevelWithPoints U φ Y V A X ↔
      R.IsConstRescaledLevelWithPoints U φ Y V A X := by
  simp only [isConstRescaledLevelWithPoints_def, isPlacedConstLevelsMap_recenter_iff]

/-! ### Transport of constant levels

Each lemma here is the case `A := fun _ _ ↦ True` of its form with the points recorded
(`isConstRescaledLevelWithPoints_true_iff`). -/

/-- **The levels of a tree with the leaves of a tree of rescaled differences replaced.** If `R`
is a tree `P` of rescaled differences along `φ` with each leaf `e a` replaced by a tree `S a`
(`IsReplaceLeavesEmbedding`), all the points of `P` satisfy `Y s` for one source `s`, and
`V s q m` holds for the value `m` of its constant spheres and the limit `q` of its points, then
every level of `R` is the image of a level of some `S a` or a constant level of a tree of
rescaled differences along `φ` whose points come from `Y` and whose value comes from `V`. The
root of `P` need not be pinned at the limit `q` of its points. -/
theorem IsReplaceLeavesEmbedding.exists_eq_or_isConstRescaledLevel {p : ℝ × ℝ}
    {P : BubbleLevelTree p} {t : Type} {e : t ↪ P.ι} {m : M} {w₁ : ℝ × ℝ}
    {S : t → BubbleLevelTree w₁} {W : ∀ a, (S a).ι → OnePoint ℂ → M} {ιS : ∀ a, (S a).ι ↪ R.ι}
    {ιP : {x // x ∉ range e} → R.ι} (hR : R.IsReplaceLeavesEmbedding U P e m W ιS ιP)
    {z : t → ℕ → ℝ × ℝ} {c : P.ι → ℕ → ℝ × ℝ} {ε : P.ι → ℕ → ℝ}
    {q : ℝ × ℝ} (hP : P.IsRescalingTree z q φ e c ε) {s : σ} (hY : ∀ a, Y s (z a))
    (hV : V s q m) (X : R.ι) : (∃ a j, ιS a j = X) ∨ R.IsConstRescaledLevel U φ Y V X :=
  (hR.exists_eq_or_isConstRescaledLevelWithPoints (A := fun _ _ ↦ True) hP hY hV trivial
    X).imp_right isConstRescaledLevelWithPoints_true_iff.1
/-- Each image `C.ιP k x` of a level of a tree of rescaled differences of an account `C` of the
levels of `R` is a constant level of a tree of rescaled differences along `φ`, whose points lie
in `Z c` for one level `c` of `T`, and whose value satisfies any relation `V` that holds for
the level `C.level k`, the base point `C.wP k` and the value `C.m k` of `C.P k`. -/
theorem LevelSources.isConstRescaledLevel_ιP {T : BubbleLevelTree w₁}
    {u : T.ι → OnePoint ℂ → M} {κ : Type*} {wS : κ → ℝ × ℝ} {S : ∀ k, BubbleLevelTree (wS k)}
    {ι : ∀ k, (S k).ι ↪ R.ι} {Z : T.ι → Set (ℕ → ℝ × ℝ)} (C : R.LevelSources U T u S ι φ Z)
    {V : T.ι → ℝ × ℝ → M → Prop} (k : C.κP) (hV : V (C.level k) (C.wP k) (C.m k))
    (x : {x // x ∉ range (C.eP k)}) :
    R.IsConstRescaledLevel U φ (fun c z ↦ z ∈ Z c) V (C.ιP k x) :=
  (C.isPlacedConstLevelsMap k).isConstRescaledLevel (Y := fun c z ↦ z ∈ Z c) (C.isRescalingTree k)
    (C.zP_mem k) hV x

namespace IsConstRescaledLevel

variable {X : R.ι}

/-- **Along a further subsequence.** A constant level of a tree of rescaled differences along `φ`
is one along `φ ∘ ψ`, for a strictly increasing `ψ`. -/
theorem comp_strictMono (h : R.IsConstRescaledLevel U φ Y V X) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : R.IsConstRescaledLevel U (φ ∘ ψ) Y V X :=
  isConstRescaledLevelWithPoints_true_iff.1
    ((isConstRescaledLevelWithPoints_true_iff.2 h).comp_strictMono hψ)

/-- **Points of a subsequence.** If the points that the sources `Y s` allow are sequences
`z' ∘ φ₀`, for points `z'` that the sources `Y' (f s)` allow and an injective `φ₀`, and the
relation `V s` implies `V' (f s)`, then a constant level of a tree of rescaled differences along
`φ` with points from `Y` and value from `V` is one along `φ₀ ∘ φ` with points from `Y'` and value
from `V'` (`IsRescalingTree.of_comp`). -/
theorem of_comp (h : R.IsConstRescaledLevel U φ Y V X) {φ₀ : ℕ → ℕ} (hφ₀ : Injective φ₀)
    {σ' : Type*} {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop} (f : σ → σ')
    (hY : ∀ s z, Y s z → ∃ z', z = (fun ν ↦ z' (φ₀ ν)) ∧ Y' (f s) z')
    (hV : ∀ s w m, V s w m → V' (f s) w m) :
    R.IsConstRescaledLevel U (φ₀ ∘ φ) Y' V' X := by
  classical
  -- A lift of each allowed point, chosen from `hY`.
  let L s z : ℕ → ℝ × ℝ := if hz : Y s z then (hY s z hz).choose else z
  have hL : ∀ s z, Y s z → z = (fun ν ↦ L s z (φ₀ ν)) ∧ Y' (f s) (L s z) := fun s z hz ↦ by
    simpa only [L, hz, dite_true] using (hY s z hz).choose_spec
  exact isConstRescaledLevelWithPoints_true_iff.1
    ((isConstRescaledLevelWithPoints_true_iff.2 h).of_comp (A' := fun _ _ ↦ True) hφ₀ f L hL hV
      fun _ _ _ ↦ trivial)

/-- **Read in the indexing of a subsequence.** If, for every point `w` that a source `Y s`
allows, the source `Y' (f s)` allows the point `fun ν ↦ w (χ ν)`, and the relation `V s`
implies `V' (f s)`, then a constant level of a tree of rescaled differences along `χ ∘ φ` with
points from `Y` and value from `V` is one along `φ` with points from `Y'` and value from `V'`
(`IsRescalingTree.reindex`). No hypothesis on `χ` is needed; `of_comp` goes the other way. -/
theorem reindex {χ : ℕ → ℕ} (h : R.IsConstRescaledLevel U (χ ∘ φ) Y V X) {σ' : Type*}
    {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop} (f : σ → σ')
    (hY : ∀ s w, Y s w → Y' (f s) fun ν ↦ w (χ ν)) (hV : ∀ s w m, V s w m → V' (f s) w m) :
    R.IsConstRescaledLevel U φ Y' V' X :=
  isConstRescaledLevelWithPoints_true_iff.1
    ((isConstRescaledLevelWithPoints_true_iff.2 h).reindex (A' := fun _ _ ↦ True) f hY hV
      fun _ _ _ ↦ trivial)

/-- **Weaker sources.** A constant level of a tree of rescaled differences whose points come from
the sources `Y` and whose value comes from `V` is one whose points come from the sources `Y'` and
whose value comes from `V'`, if every point that `Y s` allows is allowed by `Y' (f s)`, and
`V s` implies `V' (f s)`. -/
theorem mono (h : R.IsConstRescaledLevel U φ Y V X) {σ' : Type*}
    {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop} (f : σ → σ')
    (hY : ∀ s z, Y s z → Y' (f s) z) (hV : ∀ s w m, V s w m → V' (f s) w m) :
    R.IsConstRescaledLevel U φ Y' V' X :=
  isConstRescaledLevelWithPoints_true_iff.1
    ((isConstRescaledLevelWithPoints_true_iff.2 h).mono (A' := fun _ _ ↦ True) f hY hV
      fun _ _ _ ↦ trivial)

/-- **Along a full subtree.** A constant level of a tree of rescaled differences in `R₁` goes to
one in `R` under an embedding of `R₁` into `R` as a full subtree (`IsFullSubtreeEmbedding`). -/
theorem map_isFullSubtreeEmbedding {w₁ : ℝ × ℝ} {R₁ : BubbleLevelTree w₁}
    {U₁ : R₁.ι → OnePoint ℂ → M} {ι : R₁.ι ↪ R.ι} (hι : R.IsFullSubtreeEmbedding U R₁ U₁ ι)
    {X : R₁.ι} (h : R₁.IsConstRescaledLevel U₁ φ Y V X) :
    R.IsConstRescaledLevel U φ Y V (ι X) :=
  isConstRescaledLevelWithPoints_true_iff.1
    (IsConstRescaledLevelWithPoints.map_isFullSubtreeEmbedding hι
      (isConstRescaledLevelWithPoints_true_iff.2 h))

/-- **Translated points.** A constant level of a tree of rescaled differences whose points come
from the sources `Y` and whose value comes from `V` is one whose points come from the sources `Y'`
and whose value comes from `V'`, if for every point `z` that `Y s` allows, `Y' (f s)` allows the
translated point `z + v`, and `V s w m` implies `V' (f s) (w + v) m`. The tree of the translated
points is the same tree with its root pinned at the translated base point
(`IsRescalingTree.add_const`). -/
theorem add_const (h : R.IsConstRescaledLevel U φ Y V X) {σ' : Type*}
    {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop} (f : σ → σ') (v : ℝ × ℝ)
    (hY : ∀ s z, Y s z → Y' (f s) fun ν ↦ z ν + v)
    (hV : ∀ s w m, V s w m → V' (f s) (w + v) m) : R.IsConstRescaledLevel U φ Y' V' X :=
  isConstRescaledLevelWithPoints_true_iff.1
    ((isConstRescaledLevelWithPoints_true_iff.2 h).add_const (A' := fun _ _ ↦ True) f v hY hV
      fun _ _ _ ↦ trivial)

end IsConstRescaledLevel

/-- **Pinning the root elsewhere.** A level is a constant level of a tree of rescaled differences
in `R.recenter w₁` exactly when it is one in `R`: the two trees have the same levels and
parents (`isPlacedConstLevelsMap_recenter_iff`). -/
@[simp]
theorem isConstRescaledLevel_recenter_iff (w₁ : ℝ × ℝ) {X : R.ι} :
    (R.recenter w₁).IsConstRescaledLevel U φ Y V X ↔ R.IsConstRescaledLevel U φ Y V X := by
  simp only [← isConstRescaledLevelWithPoints_true_iff, isConstRescaledLevelWithPoints_recenter_iff]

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
theorem isConstRescaledLevelsAcross_true_iff {G : Set R.ι} :
    R.IsConstRescaledLevelsAcross U φ Y V (fun _ _ _ _ _ _ _ _ ↦ True) G ↔
      R.IsConstRescaledLevels U φ Y V G :=
  ⟨IsConstRescaledLevelsAcross.isConstRescaledLevels, fun h ↦
    have ⟨C⟩ := isConstRescaledLevels_def.1 h
    ⟨{ C with rel_of_source_ne := fun _ _ _ _ _ _ _ _ _ _ ↦ trivial }⟩⟩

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
  isConstRescaledLevelsAcross_def.2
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
       rel_of_source_ne := fun _ _ hs ↦ absurd rfl hs }⟩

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

/-! ### Transport of one choice of witnesses that relates distinct sources -/

section Across

variable {D : σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}

namespace IsConstRescaledLevelsAcross

variable {G : Set R.ι}

/-- **Fewer levels.** The same witnesses serve for a smaller set of levels. -/
theorem subset (h : R.IsConstRescaledLevelsAcross U φ Y V D G) {G' : Set R.ι} (hG : G' ⊆ G) :
    R.IsConstRescaledLevelsAcross U φ Y V D G' := by
  obtain ⟨C⟩ := isConstRescaledLevelsAcross_def.1 h
  exact isConstRescaledLevelsAcross_def.2
    ⟨{ C with exists_eq := fun X hX ↦ C.exists_eq X (hG hX) }⟩

/-- **Along a further subsequence.** Constant levels with one choice of witnesses along `φ` that
relates distinct sources by `D` are such levels along `φ ∘ ψ`, for a strictly increasing `ψ`,
with the same witnesses, that relate distinct sources by `D'`, if `D` implies `D'` with the
centres and scales of both levels read along `ψ` (`IsRescalingTree.comp_strictMono`,
`NonequivRescalings.comp`). -/
theorem comp_strictMono (h : R.IsConstRescaledLevelsAcross U φ Y V D G) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ)
    {D' : σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    (hD : ∀ s c ε w s' c' ε' w', D s c ε w s' c' ε' w' →
      D' s (c ∘ ψ) (ε ∘ ψ) w s' (c' ∘ ψ) (ε' ∘ ψ) w') :
    R.IsConstRescaledLevelsAcross U (φ ∘ ψ) Y V D' G := by
  obtain ⟨C⟩ := isConstRescaledLevelsAcross_def.1 h
  exact isConstRescaledLevelsAcross_def.2 ⟨{ C with
    isRescalingTree := fun k ↦ (C.isRescalingTree k).comp_strictMono hψ
    nonequivRescalings := fun _ _ hs x x' hne ↦
      (C.nonequivRescalings hs x x' hne).comp hψ.tendsto_atTop
    rel_of_source_ne := fun _ _ hs x x' hne w hw w' hw' ↦
      hD _ _ _ _ _ _ _ _ (C.rel_of_source_ne hs x x' hne w hw w' hw') }⟩

/-- **Read in the indexing of a subsequence.** Constant levels with one choice of witnesses
along `χ ∘ φ` that relates distinct sources by `D`, with points from `Y` and values from `V`,
are such levels along `φ` with points from `Y'`, values from `V'` and distinct sources related
by `D'`, if `f` is injective, `Y' (f s)` allows the points `fun ν ↦ w (χ ν)` for the points `w`
that `Y s` allows, `V s` implies `V' (f s)`, and `D` implies `D'` for the sources moved by `f`.
The centres and scales read along `φ` in the new witnesses are the old ones read along `χ ∘ φ`,
so `D` needs no other hypothesis (`IsRescalingTree.reindex`). -/
theorem reindex {χ : ℕ → ℕ} (h : R.IsConstRescaledLevelsAcross U (χ ∘ φ) Y V D G)
    {σ' : Type*} {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop}
    {D' : σ' → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → σ' → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
    {f : σ → σ'} (hf : Injective f) (hY : ∀ s w, Y s w → Y' (f s) fun ν ↦ w (χ ν))
    (hV : ∀ s w m, V s w m → V' (f s) w m)
    (hD : ∀ s c ε w s' c' ε' w', D s c ε w s' c' ε' w' → D' (f s) c ε w (f s') c' ε' w') :
    R.IsConstRescaledLevelsAcross U φ Y' V' D' G := by
  obtain ⟨C⟩ := isConstRescaledLevelsAcross_def.1 h
  exact isConstRescaledLevelsAcross_def.2 ⟨{ C with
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
        (C.rel_of_source_ne (fun e ↦ hs (congrArg f e)) x x' hne w hw w' hw') }⟩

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
embedding (`IsPlacedConstLevelsMap.exists_map_isFullSubtreeEmbedding`). -/
theorem map_isFullSubtreeEmbedding {w₁ : ℝ × ℝ} {R₁ : BubbleLevelTree w₁}
    {U₁ : R₁.ι → OnePoint ℂ → M} {ι : R₁.ι ↪ R.ι} (hι : R.IsFullSubtreeEmbedding U R₁ U₁ ι)
    {G : Set R₁.ι} (h : R₁.IsConstRescaledLevelsAcross U₁ φ Y V D G) :
    R.IsConstRescaledLevelsAcross U φ Y V D (ι '' G) := by
  obtain ⟨C⟩ := isConstRescaledLevelsAcross_def.1 h
  choose B hB using fun k ↦ (C.isPlacedConstLevelsMap k).exists_map_isFullSubtreeEmbedding hι
  refine isConstRescaledLevelsAcross_def.2 ⟨{ C with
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

/-- **Points of a subsequence.** If the points that the sources `Y s` allow are sequences
`z' ∘ φ₀`, for points `z'` that the sources `Y' (f s)` allow and an injective `φ₀`, and the
relation `V s` implies `V' (f s)`, then constant levels with one choice of witnesses along `φ`
with points from `Y` and values from `V` are such levels along `φ₀ ∘ φ` with points from `Y'`
and values from `V'` (`IsRescalingTree.of_comp`). The map `f` of sources is injective, so that
trees with the same new source had the same source. -/
theorem of_comp (h : R.IsConstRescaledLevels U φ Y V G) {φ₀ : ℕ → ℕ} (hφ₀ : Injective φ₀)
    {σ' : Type*} {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop} {f : σ → σ'}
    (hf : Injective f) (hY : ∀ s z, Y s z → ∃ z', z = (fun ν ↦ z' (φ₀ ν)) ∧ Y' (f s) z')
    (hV : ∀ s w m, V s w m → V' (f s) w m) :
    R.IsConstRescaledLevels U (φ₀ ∘ φ) Y' V' G := by
  obtain ⟨C⟩ := isConstRescaledLevels_def.1 h
  choose z' hz' hY' using fun k i ↦ hY _ _ (C.source_zQ k i)
  -- Centres and scales read through a left inverse of `φ₀`, then along `φ₀ ∘ φ`, are the old
  -- ones along `φ`.
  have hl {α : Type} (c : ℕ → α) : (fun n ↦ c (invFun φ₀ n)) ∘ (φ₀ ∘ φ) = c ∘ φ :=
    funext fun ν ↦ congrArg c (leftInverse_invFun hφ₀ (φ ν))
  refine isConstRescaledLevels_def.2 ⟨{ C with
    s := fun k ↦ f (C.s k)
    zQ := z'
    cQ := fun k j n ↦ C.cQ k j (invFun φ₀ n)
    εQ := fun k j n ↦ C.εQ k j (invFun φ₀ n)
    isRescalingTree := fun k ↦ ?_
    source_zQ := hY'
    source_m := fun k ↦ hV _ _ _ (C.source_m k)
    nonequivRescalings := fun k k' hs x x' hne ↦ ?_ }⟩
  · have hk := C.isRescalingTree k
    rw [show C.zQ k = fun i ν ↦ z' k i (φ₀ ν) from funext (hz' k)] at hk
    exact hk.of_comp hφ₀
  · rw [hl, hl, hl, hl]
    exact C.nonequivRescalings (hf hs) x x' hne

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

/-- **Weaker sources.** Constant levels with one choice of witnesses whose points come from the
sources `Y` and whose values come from `V` are such levels with points from `Y'` and values from
`V'`, if every point that `Y s` allows is allowed by `Y' (f s)`, `V s` implies `V' (f s)`, and
the map `f` of sources is injective. -/
theorem mono (h : R.IsConstRescaledLevels U φ Y V G) {σ' : Type*}
    {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop} {f : σ → σ'}
    (hf : Injective f) (hY : ∀ s z, Y s z → Y' (f s) z) (hV : ∀ s w m, V s w m → V' (f s) w m) :
    R.IsConstRescaledLevels U φ Y' V' G :=
  h.of_comp injective_id hf (fun s z hz ↦ ⟨z, rfl, hY s z hz⟩) hV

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
  isConstRescaledLevelsWithPoints_def.2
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
       source_range := fun _ ↦ hA }⟩

namespace IsConstRescaledLevelsWithPoints

variable {G : Set R.ι}

/-- **Fewer levels.** The same witnesses serve for a smaller set of levels. -/
theorem subset (h : R.IsConstRescaledLevelsWithPoints U φ Y V A G) {G' : Set R.ι}
    (hG : G' ⊆ G) : R.IsConstRescaledLevelsWithPoints U φ Y V A G' := by
  obtain ⟨C⟩ := isConstRescaledLevelsWithPoints_def.1 h
  exact isConstRescaledLevelsWithPoints_def.2
    ⟨{ C with exists_eq := fun X hX ↦ C.exists_eq X (hG hX) }⟩

/-- **Along a further subsequence.** Constant levels with one choice of witnesses along `φ` that
records the points of the trees are such levels along `φ ∘ ψ`, for a strictly increasing `ψ`,
with the same witnesses and so the same points (`IsRescalingTree.comp_strictMono`,
`NonequivRescalings.comp`). -/
theorem comp_strictMono (h : R.IsConstRescaledLevelsWithPoints U φ Y V A G) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : R.IsConstRescaledLevelsWithPoints U (φ ∘ ψ) Y V A G := by
  obtain ⟨C⟩ := isConstRescaledLevelsWithPoints_def.1 h
  exact isConstRescaledLevelsWithPoints_def.2 ⟨{ C with
    isRescalingTree := fun k ↦ (C.isRescalingTree k).comp_strictMono hψ
    nonequivRescalings := fun _ _ hs x x' hne ↦
      (C.nonequivRescalings hs x x' hne).comp hψ.tendsto_atTop }⟩

/-- **Points of a subsequence.** Let `φ₀` be injective, `f` an injective map of sources, and `L`
lift points: if every point `z` that a source `Y s` allows is the sequence `L s z ∘ φ₀`, for a
point `L s z` that the source `Y' (f s)` allows, the relation `V s` implies `V' (f s)`, and
`A s Z` implies `A' (f s)` of the set `L s '' Z` of the lifts of the points of `Z`, then constant
levels with one choice of witnesses along `φ` that records the points by `A` are such levels along
`φ₀ ∘ φ` that record the points, the lifts of the old ones, by `A'` (`IsRescalingTree.of_comp`).
The map `f` is injective, so that trees with the same new source had the same source. -/
theorem of_comp (h : R.IsConstRescaledLevelsWithPoints U φ Y V A G) {φ₀ : ℕ → ℕ}
    (hφ₀ : Injective φ₀) {σ' : Type*} {Y' : σ' → (ℕ → ℝ × ℝ) → Prop}
    {V' : σ' → ℝ × ℝ → M → Prop} {A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} {f : σ → σ'}
    (hf : Injective f) (L : σ → (ℕ → ℝ × ℝ) → ℕ → ℝ × ℝ)
    (hY : ∀ s z, Y s z → z = (fun ν ↦ L s z (φ₀ ν)) ∧ Y' (f s) (L s z))
    (hV : ∀ s w m, V s w m → V' (f s) w m) (hA : ∀ s Z, A s Z → A' (f s) (L s '' Z)) :
    R.IsConstRescaledLevelsWithPoints U (φ₀ ∘ φ) Y' V' A' G := by
  obtain ⟨C⟩ := isConstRescaledLevelsWithPoints_def.1 h
  -- Centres and scales read through a left inverse of `φ₀`, then along `φ₀ ∘ φ`, are the old
  -- ones along `φ`.
  have hl {α : Type} (c : ℕ → α) : (fun n ↦ c (invFun φ₀ n)) ∘ (φ₀ ∘ φ) = c ∘ φ :=
    funext fun ν ↦ congrArg c (leftInverse_invFun hφ₀ (φ ν))
  refine isConstRescaledLevelsWithPoints_def.2 ⟨{ C with
    s := fun k ↦ f (C.s k)
    zQ := fun k i ↦ L (C.s k) (C.zQ k i)
    cQ := fun k j n ↦ C.cQ k j (invFun φ₀ n)
    εQ := fun k j n ↦ C.εQ k j (invFun φ₀ n)
    isRescalingTree := fun k ↦ ?_
    source_zQ := fun k i ↦ (hY _ _ (C.source_zQ k i)).2
    source_m := fun k ↦ hV _ _ _ (C.source_m k)
    nonequivRescalings := fun k k' hs x x' hne ↦ ?_
    source_range := fun k ↦ ?_ }⟩
  · have hk := C.isRescalingTree k
    rw [show C.zQ k = fun i ν ↦ L (C.s k) (C.zQ k i) (φ₀ ν) from
      funext fun i ↦ (hY _ _ (C.source_zQ k i)).1] at hk
    exact hk.of_comp hφ₀
  · rw [hl, hl, hl, hl]
    exact C.nonequivRescalings (hf hs) x x' hne
  · rw [range_comp']
    exact hA _ _ (C.source_range k)

/-- **Read in the indexing of a subsequence.** If `f` is an injective map of sources, the source
`Y' (f s)` allows the point `fun ν ↦ w (χ ν)` for every point `w` that `Y s` allows, the relation
`V s` implies `V' (f s)`, and `A s Z` implies `A' (f s)` of the set of the readings along `χ` of
the sequences of `Z`, then constant levels with one choice of witnesses along `χ ∘ φ` that records
the points by `A` are such levels along `φ` that record them by `A'`
(`IsRescalingTree.reindex`). No hypothesis on `χ` is needed; `of_comp` goes the other way. -/
theorem reindex {χ : ℕ → ℕ} (h : R.IsConstRescaledLevelsWithPoints U (χ ∘ φ) Y V A G)
    {σ' : Type*} {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop}
    {A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} {f : σ → σ'} (hf : Injective f)
    (hY : ∀ s w, Y s w → Y' (f s) fun ν ↦ w (χ ν)) (hV : ∀ s w m, V s w m → V' (f s) w m)
    (hA : ∀ s Z, A s Z → A' (f s) ((fun w ν ↦ w (χ ν)) '' Z)) :
    R.IsConstRescaledLevelsWithPoints U φ Y' V' A' G := by
  obtain ⟨C⟩ := isConstRescaledLevelsWithPoints_def.1 h
  refine isConstRescaledLevelsWithPoints_def.2 ⟨{ C with
    s := fun k ↦ f (C.s k)
    zQ := fun k i ν ↦ C.zQ k i (χ ν)
    cQ := fun k j ν ↦ C.cQ k j (χ ν)
    εQ := fun k j ν ↦ C.εQ k j (χ ν)
    isRescalingTree := fun k ↦ (C.isRescalingTree k).reindex
    source_zQ := fun k i ↦ hY _ _ (C.source_zQ k i)
    source_m := fun k ↦ hV _ _ _ (C.source_m k)
    nonequivRescalings := fun _ _ hs x x' hne ↦ C.nonequivRescalings (hf hs) x x' hne
    source_range := fun k ↦ ?_ }⟩
  have hA' := hA _ _ (C.source_range k)
  rw [← range_comp] at hA'
  exact hA'

/-- **Weaker sources.** Constant levels with one choice of witnesses that records the points by
`A`, whose points come from the sources `Y` and whose values come from `V`, are such levels that
record the points by `A'`, with points from `Y'` and values from `V'`, if the map `f` of sources
is injective and `Y s`, `V s` and `A s` imply `Y' (f s)`, `V' (f s)` and `A' (f s)`. -/
theorem mono (h : R.IsConstRescaledLevelsWithPoints U φ Y V A G) {σ' : Type*}
    {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} {V' : σ' → ℝ × ℝ → M → Prop}
    {A' : σ' → Set (ℕ → ℝ × ℝ) → Prop} {f : σ → σ'} (hf : Injective f)
    (hY : ∀ s z, Y s z → Y' (f s) z) (hV : ∀ s w m, V s w m → V' (f s) w m)
    (hA : ∀ s Z, A s Z → A' (f s) Z) : R.IsConstRescaledLevelsWithPoints U φ Y' V' A' G :=
  reindex (χ := id) h hf hY hV fun s Z hZ ↦ by simpa only [id, image_id'] using hA s Z hZ

/-- **Along a full subtree.** Constant levels with one choice of witnesses that records the
points of the trees in `R₁` go to such levels in `R` under an embedding of `R₁` into `R` as a
full subtree (`IsFullSubtreeEmbedding`), with the same trees and the placements composed with the
embedding (`IsPlacedConstLevelsMap.exists_map_isFullSubtreeEmbedding`). -/
theorem map_isFullSubtreeEmbedding {w₁ : ℝ × ℝ} {R₁ : BubbleLevelTree w₁}
    {U₁ : R₁.ι → OnePoint ℂ → M} {ι : R₁.ι ↪ R.ι} (hι : R.IsFullSubtreeEmbedding U R₁ U₁ ι)
    {G : Set R₁.ι} (h : R₁.IsConstRescaledLevelsWithPoints U₁ φ Y V A G) :
    R.IsConstRescaledLevelsWithPoints U φ Y V A (ι '' G) := by
  obtain ⟨C⟩ := isConstRescaledLevelsWithPoints_def.1 h
  choose B hB using fun k ↦ (C.isPlacedConstLevelsMap k).exists_map_isFullSubtreeEmbedding hι
  refine isConstRescaledLevelsWithPoints_def.2 ⟨{ C with
    ιQ := fun k x ↦ ι (C.ιQ k x)
    ρ := fun k b ↦ ι (C.ρ k b)
    B := B
    isPlacedConstLevelsMap := hB
    exists_eq := ?_
    nonequivRescalings := fun _ _ hs x x' hne ↦
      C.nonequivRescalings hs x x' fun e ↦ hne (congrArg ι e) }⟩
  rintro _ ⟨X, hX, rfl⟩
  obtain ⟨k, x, rfl⟩ := C.exists_eq X hX
  exact ⟨k, x, rfl⟩

end IsConstRescaledLevelsWithPoints

end SymplecticGeometry.Floer.BubbleLevelTree

end
