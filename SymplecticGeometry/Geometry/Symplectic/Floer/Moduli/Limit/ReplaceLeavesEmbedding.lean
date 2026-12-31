/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEmbedding
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeReplaceLeaves

/-!
# How the trees put in place of the leaves of a tree sit in the result

Let `P` be a tree of bubble levels with leaves `e a`, and `S a` a tree for each `a`. In the tree
`P.replaceLeaves e hl hleaf S` (`SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves`), with the
constant sphere `m` on the levels of `P` and the spheres `V a` on `S a`, each `S a` is a full
subtree with its spheres, the images of the trees `S a` meet neither each other nor the levels of
`P`, every level comes from `P` or from some `S a`, and the levels of `P` other than its leaves
form an embedding of constant levels rooted at the root
(`SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsEmbedding` with `A = none`). This is the
shape of a tree of rescaled differences of points whose leaves are replaced by the trees of
spheres found at these points, as at a point where several components of a sequence of Floer
trajectories come together (McDuff–Salamon, proof of Theorem 5.3.1).

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsMap`: the constant levels of a tree of
  rescaled differences mapped injectively below a level of a tree, or at its root, with their
  parents and a constant sphere.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsPlacedConstLevelsMap`: such a map that also fixes
  where the special points of each image level sit: the bubbling points of the images of the
  levels other than the root, the levels that take the place of the leaves, and the children of
  each image.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsEmbedding`: the constant levels of a
  tree of rescaled differences embedded below a level of a tree, or at its root, with given trees
  in place of its leaves.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsReplaceLeavesEmbedding`: embeddings of the trees
  `S a` and of the levels of `P` other than its leaves into a tree `R` that make `R` the tree `P`
  with each leaf `e a` replaced by `S a`, the levels of `P` carrying the constant sphere `m`. It
  extends `SymplecticGeometry.Floer.BubbleLevelTree.IsDisjointFullSubtreesEmbedding`
  (`BubbleTreeEmbedding.lean`).

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsMap.parent_ne_none`: below a
  level, the images of the constant levels have parents.
* `SymplecticGeometry.Floer.BubbleLevelTree.isConstLevelsMap_recenter_iff`,
  `SymplecticGeometry.Floer.BubbleLevelTree.isConstLevelsMap_recenter_source_iff`: such a map
  stays one when the root of either tree is pinned at another point.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsEmbedding.apply_ne_apply`: below a level
  of a subtree, at a point where that level has no child, the images of the constant levels miss
  the subtree.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsEmbedding.exists_map_equiv`: an embedding
  of constant levels carried along a subtree embedding and a relabelling of the leaves, with its
  image.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsEmbedding.map_isLevelMap`: an embedding
  of constant levels at the root of a tree, carried along a map of levels that sends this root
  to a child of a level `a`, becomes one below `a`.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsMap.exists_map_isLevelMap`: a map of
  constant levels, followed by an embedding that keeps parents and spheres, is one too.
* `SymplecticGeometry.Floer.BubbleLevelTree.isPlacedConstLevelsMap_recenter_iff`,
  `SymplecticGeometry.Floer.BubbleLevelTree.isPlacedConstLevelsMap_recenter_source_iff`: the
  same for maps that fix the places of the special points.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsEmbedding.isPlacedConstLevelsMap`: an
  embedding of constant levels fixes these places once the children of the images are known.
* A map that fixes these places, followed by a full subtree embedding, is one too:
`SymplecticGeometry.Floer.BubbleLevelTree.IsPlacedConstLevelsMap.exists_map_isFullSubtreeEmbedding`,
  and `SymplecticGeometry.Floer.BubbleLevelTree.IsPlacedConstLevelsMap.map_isFullSubtreeEmbedding`
  below the parent of the image of the root.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsPlacedConstLevelsMap.comap`: such a map pulled
  back along an injection that keeps parents in both directions and the bubbling points.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsPlacedConstLevelsMap.map_equiv`: such a map moved
  along a subtree embedding that gives the images no new children, and a relabelling of the
  leaves.
* `SymplecticGeometry.Floer.BubbleLevelTree.isReplaceLeavesEmbedding_replaceLeaves`:
  `P.replaceLeaves e hl hleaf S` is `P` with its leaves replaced (`IsReplaceLeavesEmbedding`),
  through `replaceLeavesInr` and `replaceLeavesInl`.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsReplaceLeavesEmbedding.isPlacedConstLevelsMap`:
  in a tree with the leaves of `P` replaced, the levels of `P` fix the places of the special
  points, the roots of the trees `S a` taking the places of the leaves.
* `SymplecticGeometry.Floer.BubbleLevelTree.isPlacedConstLevelsMap_replaceLeaves`: in particular,
  in `P.replaceLeaves e hl hleaf S` the levels of `P` fix these places.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Function Set
open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} {M : Type*}

/-- The constant levels of a tree `P` of rescaled differences, with leaves `e`, mapped into the
levels of a tree `R` with spheres `U` through `ιP`, below `A`: `ιP` is injective; it sends the
root of `P` to a level of `R` whose parent is `A`, that is to a child of `a` when `A = some a` and
to the root of `R` when `A = none`, and a child to a child of the image of its parent; and the
sphere of each image is the constant map at `m`. -/
structure IsConstLevelsMap (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    {p : ℝ × ℝ} (P : BubbleLevelTree p) {t : Type*} (e : t ↪ P.ι) (A : Option R.ι)
    (m : M) (ιP : {x // x ∉ range e} → R.ι) : Prop where
  /-- Distinct constant levels of `P` go to distinct levels of `R`. -/
  injective : Injective ιP
  /-- A constant level of `P` without a parent, that is the root of `P`, goes to a level whose
  parent is `A`. -/
  parent_eq_of_parent_eq_none : ∀ x, P.parent x.val = none → R.parent (ιP x) = A
  /-- A constant level of `P` whose parent is the constant level `x'` goes to a child of the
  image of `x'`. -/
  parent_eq_of_parent_eq_some :
    ∀ x x', P.parent x.val = some x'.val → R.parent (ιP x) = some (ιP x')
  /-- The sphere of the image of a constant level of `P` is the constant map at `m`. -/
  sphere_eq : ∀ x, U (ιP x) = fun _ ↦ m

/-- The constant levels of a tree `P` of rescaled differences, with leaves `e`, embedded in the
levels of a tree `R` with spheres `U` through `ιP`, below `A`: they are mapped as
`IsConstLevelsMap` says, each image has the bubbling point of its level, and the level `ρ b` of
`R` takes the place of the leaf `e b`, as a child of the image of its parent found at its bubbling
point. Nothing is said of the number of children of the images. -/
structure IsConstLevelsEmbedding (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    {p : ℝ × ℝ} (P : BubbleLevelTree p) {t : Type*} (e : t ↪ P.ι) (A : Option R.ι)
    (m : M) (ρ : t → R.ι) (ιP : {x // x ∉ range e} → R.ι) : Prop
    extends R.IsConstLevelsMap U P e A m ιP where
  /-- The image of a constant level of `P` has the bubbling point of that level. -/
  w_eq : ∀ x, R.w (ιP x) = P.w x.val
  /-- For a leaf `e b` of `P` whose parent is the constant level `x`, the level `ρ b` of `R` is
  a child of the image of `x`, with the bubbling point of `e b`. -/
  leaf : ∀ b x, P.parent (e b) = some x.val →
    R.parent (ρ b) = some (ιP x) ∧ R.w (ρ b) = P.w (e b)

/-- **The constant levels below a level have parents.** When the constant levels of `P` are
mapped below a level `a` of `R` (`A = some a`) and the leaves of `P` have no children, the image
of each constant level of `P` has a parent in `R`, so it is not the root of `R`. -/
theorem IsConstLevelsMap.parent_ne_none {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M}
    {p : ℝ × ℝ} {P : BubbleLevelTree p} {t : Type*} {e : t ↪ P.ι} {a : R.ι} {m : M}
    {ιP : {x // x ∉ range e} → R.ι} (h : R.IsConstLevelsMap U P e (some a) m ιP)
    (hleaf : ∀ b i, P.parent i ≠ some (e b)) (x : {x // x ∉ range e}) :
    R.parent (ιP x) ≠ none := by
  cases hx : P.parent x.val with
  | none => simp [h.parent_eq_of_parent_eq_none x hx]
  | some x' =>
    have hx' : x' ∉ range e := fun ⟨b, hb⟩ ↦ hleaf b x.val (hb ▸ hx)
    simp [h.parent_eq_of_parent_eq_some x ⟨x', hx'⟩ hx]

/-- **Pinning the root of the target tree elsewhere.** The constant levels of `P` go into
`R.recenter w₁` as `IsConstLevelsMap` says exactly when they go into `R` in that way: the two
trees have the same levels and parents, and the map says nothing of bubbling points. -/
@[simp]
theorem isConstLevelsMap_recenter_iff {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M}
    {p : ℝ × ℝ} {P : BubbleLevelTree p} {t : Type*} {e : t ↪ P.ι} {A : Option R.ι} {m : M}
    {ιP : {x // x ∉ range e} → R.ι} (w₁ : ℝ × ℝ) :
    (R.recenter w₁).IsConstLevelsMap U P e A m ιP ↔ R.IsConstLevelsMap U P e A m ιP :=
  ⟨fun h ↦ ⟨h.injective, h.parent_eq_of_parent_eq_none, h.parent_eq_of_parent_eq_some,
      h.sphere_eq⟩,
    fun h ↦ ⟨h.injective, h.parent_eq_of_parent_eq_none, h.parent_eq_of_parent_eq_some,
      h.sphere_eq⟩⟩

/-- **Pinning the root of the source tree elsewhere.** The constant levels of `P.recenter p₁` go
into `R` as `IsConstLevelsMap` says exactly when those of `P` do: the two trees have the same
levels and parents. -/
@[simp]
theorem isConstLevelsMap_recenter_source_iff {R : BubbleLevelTree w₀}
    {U : R.ι → OnePoint ℂ → M} {p : ℝ × ℝ} {P : BubbleLevelTree p} {t : Type*} {e : t ↪ P.ι}
    {A : Option R.ι} {m : M} {ιP : {x // x ∉ range e} → R.ι} (p₁ : ℝ × ℝ) :
    R.IsConstLevelsMap U (P.recenter p₁) e A m ιP ↔ R.IsConstLevelsMap U P e A m ιP :=
  ⟨fun h ↦ ⟨h.injective, h.parent_eq_of_parent_eq_none, h.parent_eq_of_parent_eq_some,
      h.sphere_eq⟩,
    fun h ↦ ⟨h.injective, h.parent_eq_of_parent_eq_none, h.parent_eq_of_parent_eq_some,
      h.sphere_eq⟩⟩

/-- **Constant levels hung at a free point miss a subtree.** Let `ιT` embed `T` in `R` with its
parents (`IsSubtreeEmbedding`), and let the constant levels of a tree `P` with base point `p`,
whose leaves have no children, sit below the image of a level `c` of `T` at which no child of `c`
is found at `p`. Then no image of a constant level of `P` is the image of a level of `T`. -/
theorem IsConstLevelsEmbedding.apply_ne_apply {R : BubbleLevelTree w₀}
    {U : R.ι → OnePoint ℂ → M} {T : BubbleLevelTree w₀} {u : T.ι → OnePoint ℂ → M}
    {ιT : T.ι ↪ R.ι} (hT : R.IsSubtreeEmbedding U T u ιT) {p : ℝ × ℝ} {P : BubbleLevelTree p}
    {t : Type*} {e : t ↪ P.ι} {c : T.ι} {m : M} {ρ : t → R.ι} {ιP : {x // x ∉ range e} → R.ι}
    (h : R.IsConstLevelsEmbedding U P e (some (ιT c)) m ρ ιP)
    (hleaf : ∀ b i, P.parent i ≠ some (e b)) (hw : ∀ j, T.parent j = some c → T.w j ≠ p)
    (x : {x // x ∉ range e}) (a : T.ι) : ιP x ≠ ιT a := by
  suffices H : ∀ x (hx : x ∉ range e) a, ιP ⟨x, hx⟩ ≠ ιT a from H x.val x.property a
  intro x
  induction P.isAncestor_root x using TauCeti.IsAncestor.tail_induction_on with
  | refl =>
    intro hx a ha
    have h₁ := h.parent_eq_of_parent_eq_none ⟨_, hx⟩ P.parent_root
    rw [ha, hT.parent_eq] at h₁
    obtain ⟨j, hj, hja⟩ := Option.map_eq_some_iff.1 h₁
    obtain rfl := ιT.injective hja
    have h₂ := h.w_eq ⟨_, hx⟩
    rw [ha, hT.w_eq, P.w_root] at h₂
    exact hw a hj h₂
  | @tail b c _ hb ih =>
    intro hx a ha
    have hb' : b ∉ range e := by
      rintro ⟨b', rfl⟩
      exact hleaf b' c hb
    have h₁ := h.parent_eq_of_parent_eq_some ⟨_, hx⟩ ⟨_, hb'⟩ hb
    rw [ha, hT.parent_eq] at h₁
    obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.1 h₁
    exact ih hb' j hj.symm

/-- An embedding of constant levels into `R₁`, moved along an embedding `ι` of `R₁` into `R` that
keeps parents, bubbling points and spheres (`IsSubtreeEmbedding`), and along an equivalence `σ`
of the index types of the leaves, is one into `R`, below the image of `A`, with the levels
`ρ` of `R` that correspond to the levels `ρ₁` of `R₁` in place of the leaves; it sends each
constant level of `P` to the image under `ι` of its image by the first, so that its image is the
image under `ι` of that of the first. -/
theorem IsConstLevelsEmbedding.exists_map_equiv {R₁ R : BubbleLevelTree w₀}
    {U₁ : R₁.ι → OnePoint ℂ → M} {U : R.ι → OnePoint ℂ → M} {ι : R₁.ι ↪ R.ι}
    (hι : R.IsSubtreeEmbedding U R₁ U₁ ι) {p : ℝ × ℝ} {P : BubbleLevelTree p} {t t' : Type*}
    {e : t ↪ P.ι} (σ : t ≃ t') {A : Option R₁.ι} {m : M} {ρ₁ : t → R₁.ι} {ρ : t' → R.ι}
    (hρ : ∀ b, ρ (σ b) = ι (ρ₁ b)) {ιP : {x // x ∉ range e} → R₁.ι}
    (h : R₁.IsConstLevelsEmbedding U₁ P e A m ρ₁ ιP) :
    ∃ ιP' : {x // x ∉ range (σ.symm.toEmbedding.trans e)} → R.ι,
      R.IsConstLevelsEmbedding U P (σ.symm.toEmbedding.trans e) (A.map ι) m ρ ιP' ∧
        (∀ x x', x.val = Subtype.val x' → ιP' x = ι (ιP x')) ∧ range ιP' = ι '' range ιP := by
  have hr : range (σ.symm.toEmbedding.trans e) = range e := σ.symm.surjective.range_comp e
  refine ⟨fun x ↦ ι (ιP ⟨x.val, hr ▸ x.property⟩), ⟨⟨fun x x' hx ↦ ?_, fun x hx ↦ ?_,
    fun x x' hx ↦ ?_, fun x ↦ ?_⟩, fun x ↦ ?_, fun b x hx ↦ ?_⟩,
    fun x x' hx ↦ congrArg (fun y ↦ ι (ιP y)) (Subtype.ext hx), ?_⟩
  · have := congrArg Subtype.val (h.injective (ι.injective hx))
    exact Subtype.ext this
  · rw [hι.parent_eq, h.parent_eq_of_parent_eq_none _ hx]
  · exact hι.parent_apply_of_parent_eq_some
      (h.parent_eq_of_parent_eq_some _ ⟨x'.val, hr ▸ x'.property⟩ hx)
  · rw [hι.sphere_eq, h.sphere_eq]
  · rw [hι.w_eq, h.w_eq]
  · obtain ⟨b, rfl⟩ := σ.surjective b
    simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at hx ⊢
    obtain ⟨e1, e2⟩ := h.leaf b ⟨x.val, hr ▸ x.property⟩ hx
    rw [hρ, hι.w_eq, e2]
    exact ⟨hι.parent_apply_of_parent_eq_some e1, rfl⟩
  · ext r
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, mem_range_self _, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨⟨x.val, hr.symm ▸ x.property⟩, rfl⟩

/-- **An embedding of constant levels at the root, moved below a level.** An embedding of
constant levels into `R₁` at its root (`A = none`), moved along an embedding `ι` of the levels of
`R₁` into `R` that keeps parents, spheres and the bubbling points away from the root
(`IsLevelMap`, as a full subtree embedding does), is one into `R` below `a`, when `ι` sends the
root of `R₁` to a child of `a` found at the base point `w₁` of `R₁`. -/
theorem IsConstLevelsEmbedding.map_isLevelMap {w₁ : ℝ × ℝ} {R₁ : BubbleLevelTree w₁}
    {R : BubbleLevelTree w₀} {U₁ : R₁.ι → OnePoint ℂ → M} {U : R.ι → OnePoint ℂ → M}
    {ι : R₁.ι ↪ R.ι} (hι : R.IsLevelMap U R₁ U₁ ι) {a : R.ι}
    (ha : R.parent (ι R₁.root) = some a) (hw : R.w (ι R₁.root) = w₁) {p : ℝ × ℝ}
    {P : BubbleLevelTree p} {t : Type*} {e : t ↪ P.ι} {m : M} {ρ : t → R₁.ι}
    {ιP : {x // x ∉ range e} → R₁.ι} (h : R₁.IsConstLevelsEmbedding U₁ P e none m ρ ιP) :
    R.IsConstLevelsEmbedding U P e (some a) m (fun b ↦ ι (ρ b)) fun x ↦ ι (ιP x) where
  injective := ι.injective.comp h.injective
  parent_eq_of_parent_eq_none x hx := by
    rw [(R₁.parent_eq_none_iff _).1 (h.parent_eq_of_parent_eq_none x hx), ha]
  parent_eq_of_parent_eq_some x x' hx := hι.parent_eq _ _ (h.parent_eq_of_parent_eq_some x x' hx)
  w_eq x := by
    rw [← h.w_eq x]
    by_cases hx : ιP x = R₁.root
    · rw [hx, hw, w_root]
    · exact hι.w_eq _ hx
  sphere_eq x := by rw [hι.sphere_eq, h.sphere_eq]
  leaf b x hx := by
    obtain ⟨h₁, h₂⟩ := h.leaf b x hx
    refine ⟨hι.parent_eq _ _ h₁, ?_⟩
    rw [hι.w_eq _ fun hb ↦ by simp [hb] at h₁, h₂]

/-- **Constant levels carried along a map of levels.** If the constant levels of `P` go into
`R₁` as `IsConstLevelsMap` says, then their images under an embedding `ι` of `R₁` into `R` that
keeps parents and spheres (`IsLevelMap`) go into `R` in the same way, below some `A`: the parent
in `R` of the image of the root of `P`. -/
theorem IsConstLevelsMap.exists_map_isLevelMap {w₁ : ℝ × ℝ} {R₁ : BubbleLevelTree w₁}
    {R : BubbleLevelTree w₀} {U₁ : R₁.ι → OnePoint ℂ → M} {U : R.ι → OnePoint ℂ → M}
    {ι : R₁.ι ↪ R.ι} (hι : R.IsLevelMap U R₁ U₁ ι) {p : ℝ × ℝ} {P : BubbleLevelTree p}
    {t : Type*} {e : t ↪ P.ι} {A₁ : Option R₁.ι} {m : M} {ιP : {x // x ∉ range e} → R₁.ι}
    (h : R₁.IsConstLevelsMap U₁ P e A₁ m ιP) :
    ∃ A, R.IsConstLevelsMap U P e A m fun x ↦ ι (ιP x) := by
  have hsome (x x' : {x // x ∉ range e}) (hx : P.parent x.val = some x'.val) :
      R.parent (ι (ιP x)) = some (ι (ιP x')) :=
    hι.parent_eq _ _ (h.parent_eq_of_parent_eq_some x x' hx)
  have hsph (x : {x // x ∉ range e}) : U (ι (ιP x)) = fun _ ↦ m := by
    rw [hι.sphere_eq, h.sphere_eq]
  by_cases hr : P.root ∈ range e
  · refine ⟨none, ι.injective.comp h.injective, fun x hx ↦ ?_, hsome, hsph⟩
    exact (x.property (by rwa [(P.parent_eq_none_iff _).1 hx])).elim
  · refine ⟨R.parent (ι (ιP ⟨P.root, hr⟩)), ι.injective.comp h.injective, fun x hx ↦ ?_, hsome,
      hsph⟩
    obtain rfl : x = ⟨P.root, hr⟩ := Subtype.ext ((P.parent_eq_none_iff _).1 hx)
    rfl

/-- **Constant levels mapped with the places of their special points.** The constant levels of a
tree `P` of rescaled differences, with leaves `e`, go into the levels of a tree `R` with spheres
`U` through `ιP`, below `A`, as `IsConstLevelsMap` says, and moreover:

* the image of a constant level whose parent is a constant level has the bubbling point of that
  level; nothing is said of the image of the root of `P`;
* the level `ρ b` of `R` takes the place of the leaf `e b`: it is a child of the image of the
  parent of `e b`, with the bubbling point of `e b`;
* every child in `R` of the image of a constant level `x` is the image of a constant child of `x`
  or the level `ρ b` of a leaf `e b` whose parent is `x`.

So the special points of each image level sit where those of its level of `P` do. -/
structure IsPlacedConstLevelsMap (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    {p : ℝ × ℝ} (P : BubbleLevelTree p) {t : Type*} (e : t ↪ P.ι) (A : Option R.ι)
    (m : M) (ρ : t → R.ι) (ιP : {x // x ∉ range e} → R.ι) : Prop
    extends R.IsConstLevelsMap U P e A m ιP where
  /-- The image of a constant level of `P` whose parent is a constant level has the bubbling
  point of that level. -/
  w_eq : ∀ x x' : {x // x ∉ range e}, P.parent x.val = some x'.val → R.w (ιP x) = P.w x.val
  /-- For a leaf `e b` of `P` whose parent is the constant level `x`, the level `ρ b` of `R` is
  a child of the image of `x`, with the bubbling point of `e b`. -/
  leaf : ∀ b x, P.parent (e b) = some x.val →
    R.parent (ρ b) = some (ιP x) ∧ R.w (ρ b) = P.w (e b)
  /-- Every child in `R` of the image of a constant level `x` of `P` is the image of a constant
  child of `x`, or the level `ρ b` of a leaf `e b` of `P` whose parent is `x`. -/
  child : ∀ (x : {x // x ∉ range e}) r, R.parent r = some (ιP x) →
    (∃ x' : {x // x ∉ range e}, P.parent x'.val = some x.val ∧ r = ιP x') ∨
      ∃ b, P.parent (e b) = some x.val ∧ r = ρ b

/-- **An embedding of constant levels with its children placed.** An embedding of constant levels
(`IsConstLevelsEmbedding`) goes in the way `IsPlacedConstLevelsMap` says as soon as every child in
`R` of the image of a constant level `x` of `P` is the image of a constant child of `x`, or the
level `ρ b` of a leaf `e b` of `P` whose parent is `x`: the embedding already gives the other
fields. -/
theorem IsConstLevelsEmbedding.isPlacedConstLevelsMap {R : BubbleLevelTree w₀}
    {U : R.ι → OnePoint ℂ → M} {p : ℝ × ℝ} {P : BubbleLevelTree p} {t : Type*} {e : t ↪ P.ι}
    {A : Option R.ι} {m : M} {ρ : t → R.ι} {ιP : {x // x ∉ range e} → R.ι}
    (h : R.IsConstLevelsEmbedding U P e A m ρ ιP)
    (hchild : ∀ (x : {x // x ∉ range e}) r, R.parent r = some (ιP x) →
      (∃ x' : {x // x ∉ range e}, P.parent x'.val = some x.val ∧ r = ιP x') ∨
        ∃ b, P.parent (e b) = some x.val ∧ r = ρ b) :
    R.IsPlacedConstLevelsMap U P e A m ρ ιP where
  toIsConstLevelsMap := h.toIsConstLevelsMap
  w_eq x _ _ := h.w_eq x
  leaf := h.leaf
  child := hchild

/-- **Pinning the root of the target tree elsewhere.** The constant levels of `P` go into
`R.recenter w₁` as `IsPlacedConstLevelsMap` says exactly when they go into `R` in that way: the
two trees have the same levels and parents, and the bubbling points that the map fixes are those
of levels with a parent, which are not the root of `R`. -/
@[simp]
theorem isPlacedConstLevelsMap_recenter_iff {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M}
    {p : ℝ × ℝ} {P : BubbleLevelTree p} {t : Type*} {e : t ↪ P.ι} {A : Option R.ι} {m : M}
    {ρ : t → R.ι} {ιP : {x // x ∉ range e} → R.ι} (w₁ : ℝ × ℝ) :
    (R.recenter w₁).IsPlacedConstLevelsMap U P e A m ρ ιP ↔
      R.IsPlacedConstLevelsMap U P e A m ρ ιP := by
  refine ⟨fun h ↦ ⟨(isConstLevelsMap_recenter_iff w₁).1 h.toIsConstLevelsMap,
      fun x x' hx ↦ ?_, fun b x hx ↦ ?_, h.child⟩,
    fun h ↦ ⟨(isConstLevelsMap_recenter_iff w₁).2 h.toIsConstLevelsMap,
      fun x x' hx ↦ ?_, fun b x hx ↦ ?_, h.child⟩⟩
  · have h₁ := h.parent_eq_of_parent_eq_some x x' hx
    rw [recenter_parent] at h₁
    rw [← h.w_eq x x' hx, R.recenter_w_of_parent_eq_some w₁ h₁]
  · obtain ⟨h₁, h₂⟩ := h.leaf b x hx
    rw [recenter_parent] at h₁
    exact ⟨h₁, by rw [← h₂, R.recenter_w_of_parent_eq_some w₁ h₁]⟩
  · have h₁ := h.parent_eq_of_parent_eq_some x x' hx
    rw [R.recenter_w_of_parent_eq_some w₁ h₁, h.w_eq x x' hx]
  · obtain ⟨h₁, h₂⟩ := h.leaf b x hx
    exact ⟨h₁, by rw [R.recenter_w_of_parent_eq_some w₁ h₁, h₂]⟩

/-- **Pinning the root of the source tree elsewhere.** The constant levels of `P.recenter p₁` go
into `R` as `IsPlacedConstLevelsMap` says exactly when those of `P` do: the two trees have the
same levels and parents, and the bubbling points that the map uses are those of levels with a
parent, which are not the root of `P`. -/
@[simp]
theorem isPlacedConstLevelsMap_recenter_source_iff {R : BubbleLevelTree w₀}
    {U : R.ι → OnePoint ℂ → M} {p : ℝ × ℝ} {P : BubbleLevelTree p} {t : Type*} {e : t ↪ P.ι}
    {A : Option R.ι} {m : M} {ρ : t → R.ι} {ιP : {x // x ∉ range e} → R.ι} (p₁ : ℝ × ℝ) :
    R.IsPlacedConstLevelsMap U (P.recenter p₁) e A m ρ ιP ↔
      R.IsPlacedConstLevelsMap U P e A m ρ ιP := by
  refine ⟨fun h ↦ ⟨(isConstLevelsMap_recenter_source_iff p₁).1 h.toIsConstLevelsMap,
      fun x x' hx ↦ ?_, fun b x hx ↦ ?_, fun x r hr ↦ ?_⟩,
    fun h ↦ ⟨(isConstLevelsMap_recenter_source_iff p₁).2 h.toIsConstLevelsMap,
      fun x x' hx ↦ ?_, fun b x hx ↦ ?_, fun x r hr ↦ ?_⟩⟩
  · rw [h.w_eq x x' (by rwa [recenter_parent]), P.recenter_w_of_parent_eq_some p₁ hx]
  · rw [← P.recenter_w_of_parent_eq_some p₁ hx]
    exact h.leaf b x (by rwa [recenter_parent])
  · simpa only [recenter_parent] using h.child x r hr
  · rw [h.w_eq x x' hx, P.recenter_w_of_parent_eq_some p₁ hx]
  · rw [recenter_parent] at hx
    rw [P.recenter_w_of_parent_eq_some p₁ hx]
    exact h.leaf b x hx
  · simpa only [recenter_parent] using h.child x r hr

/-- **Placed constant levels carried along a full subtree.** If the constant levels of `P` go
into `R₁` as `IsPlacedConstLevelsMap` says, then their images under an embedding `ι` of `R₁` into
`R` as a full subtree (`IsFullSubtreeEmbedding`) go into `R` in the same way, with the images of
the levels `ρ b`, below some `A`: the parent in `R` of the image of the root of `P`. -/
theorem IsPlacedConstLevelsMap.exists_map_isFullSubtreeEmbedding {w₁ : ℝ × ℝ}
    {R₁ : BubbleLevelTree w₁} {R : BubbleLevelTree w₀} {U₁ : R₁.ι → OnePoint ℂ → M}
    {U : R.ι → OnePoint ℂ → M} {ι : R₁.ι ↪ R.ι} (hι : R.IsFullSubtreeEmbedding U R₁ U₁ ι)
    {p : ℝ × ℝ} {P : BubbleLevelTree p} {t : Type*} {e : t ↪ P.ι} {A₁ : Option R₁.ι} {m : M}
    {ρ : t → R₁.ι} {ιP : {x // x ∉ range e} → R₁.ι}
    (h : R₁.IsPlacedConstLevelsMap U₁ P e A₁ m ρ ιP) :
    ∃ A, R.IsPlacedConstLevelsMap U P e A m (fun b ↦ ι (ρ b)) fun x ↦ ι (ιP x) := by
  obtain ⟨A, hA⟩ := h.exists_map_isLevelMap hι.toIsLevelMap
  refine ⟨A, hA, fun x x' hx ↦ ?_, fun b x hx ↦ ?_, fun x r hr ↦ ?_⟩
  · have h₁ := h.parent_eq_of_parent_eq_some x x' hx
    rw [hι.w_eq _ (R₁.ne_root_of_parent_eq_some h₁), h.w_eq x x' hx]
  · obtain ⟨h₁, h₂⟩ := h.leaf b x hx
    exact ⟨hι.parent_eq _ _ h₁, by rw [hι.w_eq _ (R₁.ne_root_of_parent_eq_some h₁), h₂]⟩
  · obtain ⟨r₁, hr₁, rfl⟩ := hι.exists_eq_of_parent_eq_some _ r hr
    rcases h.child x r₁ hr₁ with ⟨x', hx', rfl⟩ | ⟨b, hb, rfl⟩
    · exact .inl ⟨x', hx', rfl⟩
    · exact .inr ⟨b, hb, rfl⟩

/-- **Placed constant levels at the root, moved below a given level.** If the constant levels of
`P` go into `R₁` at its root (`A₁ = none`) as `IsPlacedConstLevelsMap` says, and `ι` embeds `R₁` in
`R` as a full subtree (`IsFullSubtreeEmbedding`) whose root has the parent `A` in `R`, then their
images under `ι` go into `R` in the same way below `A`, with the images of the levels `ρ b`. -/
theorem IsPlacedConstLevelsMap.map_isFullSubtreeEmbedding {w₁ : ℝ × ℝ}
    {R₁ : BubbleLevelTree w₁} {R : BubbleLevelTree w₀} {U₁ : R₁.ι → OnePoint ℂ → M}
    {U : R.ι → OnePoint ℂ → M} {ι : R₁.ι ↪ R.ι} (hι : R.IsFullSubtreeEmbedding U R₁ U₁ ι)
    {A : Option R.ι} (hA : R.parent (ι R₁.root) = A) {p : ℝ × ℝ} {P : BubbleLevelTree p}
    {t : Type*} {e : t ↪ P.ι} {m : M} {ρ : t → R₁.ι} {ιP : {x // x ∉ range e} → R₁.ι}
    (h : R₁.IsPlacedConstLevelsMap U₁ P e none m ρ ιP) :
    R.IsPlacedConstLevelsMap U P e A m (fun b ↦ ι (ρ b)) fun x ↦ ι (ιP x) := by
  obtain ⟨_, hA'⟩ := h.exists_map_isFullSubtreeEmbedding hι
  exact { hA' with
    parent_eq_of_parent_eq_none x hx := by
      rw [(R₁.parent_eq_none_iff _).1 (h.parent_eq_of_parent_eq_none x hx), hA] }

/-- **Placed constant levels pulled back along an injection.** Let `f` be an injection from the
levels of a tree `R'` into those of `R` such that a level of `R'` is a child of another exactly
when their images are, and that keeps the bubbling points of the levels other than the root of
`R'`. If the constant levels of `P` go into `R` through `ιP` as `IsPlacedConstLevelsMap` says,
and `ιP'` and `ρ'` lift `ιP` and `ρ` through `f`, then they go into `R'` through `ιP'` in the
same way, with the spheres `U ∘ f` and the levels `ρ'` in place of the leaves, below the parent
`A'` in `R'` of the image of the root of `P`. -/
theorem IsPlacedConstLevelsMap.comap {w₁ : ℝ × ℝ} {R : BubbleLevelTree w₀}
    {R' : BubbleLevelTree w₁} {U : R.ι → OnePoint ℂ → M} {f : R'.ι → R.ι} (hf : Injective f)
    (hpar : ∀ b b', R'.parent b = some b' ↔ R.parent (f b) = some (f b'))
    (hw : ∀ b, b ≠ R'.root → R'.w b = R.w (f b)) {p : ℝ × ℝ} {P : BubbleLevelTree p}
    {t : Type*} {e : t ↪ P.ι} {A : Option R.ι} {A' : Option R'.ι} {m : M} {ρ : t → R.ι}
    {ρ' : t → R'.ι} {ιP : {x // x ∉ range e} → R.ι} {ιP' : {x // x ∉ range e} → R'.ι}
    (hA' : ∀ x, P.parent x.val = none → R'.parent (ιP' x) = A')
    (hρ : ∀ b, f (ρ' b) = ρ b) (hιP : ∀ x, f (ιP' x) = ιP x)
    (h : R.IsPlacedConstLevelsMap U P e A m ρ ιP) :
    R'.IsPlacedConstLevelsMap (fun b ↦ U (f b)) P e A' m ρ' ιP' := by
  have hpar' (x x' : {x // x ∉ range e}) (hx : P.parent x.val = some x'.val) :
      R'.parent (ιP' x) = some (ιP' x') :=
    (hpar _ _).2 (by rw [hιP, hιP]; exact h.parent_eq_of_parent_eq_some x x' hx)
  refine
    { injective := fun x x' hxx' ↦ h.injective (by rw [← hιP, ← hιP, hxx'])
      parent_eq_of_parent_eq_none := hA'
      parent_eq_of_parent_eq_some := hpar'
      sphere_eq := fun x ↦ by rw [hιP, h.sphere_eq x]
      w_eq := fun x x' hx ↦ by
        rw [hw _ (R'.ne_root_of_parent_eq_some (hpar' x x' hx)), hιP]
        exact h.w_eq x x' hx
      leaf := fun b x hx ↦ ?_
      child := fun x r hr ↦ ?_ }
  · obtain ⟨h₁, h₂⟩ := h.leaf b x hx
    have h₃ : R'.parent (ρ' b) = some (ιP' x) := (hpar _ _).2 (by rw [hρ, hιP]; exact h₁)
    exact ⟨h₃, by rw [hw _ (R'.ne_root_of_parent_eq_some h₃), hρ, h₂]⟩
  · rcases h.child x (f r) (by rw [← hιP]; exact (hpar _ _).1 hr) with
      ⟨x', hx', h'⟩ | ⟨b, hb, h'⟩
    · exact .inl ⟨x', hx', hf (h'.trans (hιP x').symm)⟩
    · exact .inr ⟨b, hb, hf (h'.trans (hρ b).symm)⟩

/-- **Placed constant levels moved along a subtree embedding and a relabelling.** Let the
constant levels of `P` go into `R₁` through `ιP` as `IsPlacedConstLevelsMap` says, and let `ι`
embed `R₁` in `R` with its parents (`IsSubtreeEmbedding`), such that every child in `R` of the
image of a constant level is a level of `R₁`. If, after relabelling the leaves by an equivalence
`σ`, the constant levels of `P` embed in `R` below the image of `A` (`IsConstLevelsEmbedding`, as
`IsConstLevelsEmbedding.exists_map_equiv` gives) through a map `ιP'` that sends each of them to
the image under `ι` of its image by `ιP`, with the levels `ρ` of `R` that correspond to the levels
`ρ₁` of `R₁` in place of the leaves, then they go into `R` through `ιP'` as
`IsPlacedConstLevelsMap` says. -/
theorem IsPlacedConstLevelsMap.map_equiv {R₁ R : BubbleLevelTree w₀}
    {U₁ : R₁.ι → OnePoint ℂ → M} {U : R.ι → OnePoint ℂ → M} {ι : R₁.ι ↪ R.ι}
    (hι : R.IsSubtreeEmbedding U R₁ U₁ ι) {p : ℝ × ℝ} {P : BubbleLevelTree p} {t t' : Type*}
    {e : t ↪ P.ι} (σ : t ≃ t') {A : Option R₁.ι} {m : M} {ρ₁ : t → R₁.ι} {ρ : t' → R.ι}
    (hρ : ∀ b, ρ (σ b) = ι (ρ₁ b)) {ιP : {x // x ∉ range e} → R₁.ι}
    {ιP' : {x // x ∉ range (σ.symm.toEmbedding.trans e)} → R.ι}
    (h' : R.IsConstLevelsEmbedding U P (σ.symm.toEmbedding.trans e) (A.map ι) m ρ ιP')
    (hιP' : ∀ x x', x.val = Subtype.val x' → ιP' x = ι (ιP x'))
    (hchild : ∀ x r, R.parent r = some (ι (ιP x)) → r ∈ range ι)
    (h : R₁.IsPlacedConstLevelsMap U₁ P e A m ρ₁ ιP) :
    R.IsPlacedConstLevelsMap U P (σ.symm.toEmbedding.trans e) (A.map ι) m ρ ιP' := by
  have hr : range (σ.symm.toEmbedding.trans e) = range e := σ.symm.surjective.range_comp e
  refine h'.isPlacedConstLevelsMap fun x r hr' ↦ ?_
  rw [hιP' x ⟨x.val, hr ▸ x.property⟩ rfl] at hr'
  obtain ⟨r₁, rfl⟩ := hchild _ r hr'
  rw [hι.parent_eq, Option.map_eq_some_iff] at hr'
  obtain ⟨_, hr₁, he₁⟩ := hr'
  obtain rfl := ι.injective he₁
  rcases h.child _ r₁ hr₁ with ⟨x', hx', rfl⟩ | ⟨b, hb, rfl⟩
  · exact .inl ⟨⟨x'.val, hr.symm ▸ x'.property⟩, hx', (hιP' _ x' rfl).symm⟩
  · refine .inr ⟨σ b, ?_, (hρ b).symm⟩
    simpa only [Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] using hb

/-- **A tree with the leaves of another replaced by trees, inside a larger tree.** The embeddings
`ιS a` of the levels of the trees `S a`, and the map `ιP` of the levels of `P` other than its
leaves `e a`, into the levels of `R`, with spheres `V a` on `S a` and `U` on `R`, make `R` the
tree `P` with each leaf `e a` replaced by `S a`:

* the levels of `P` other than its leaves embed in `R` as constant levels with the sphere `m`,
  the root of `P` going to the root of `R` and the root of each `S a` taking the place of the leaf
  `e a` (`IsConstLevelsEmbedding` with `A = none`);
* each `S a` is a full subtree of `R`, with its spheres, levels of two trees `S a` and `S a'` with
  the same image belong to the same tree, and no level of a tree `S a` goes to a level of `P`
  (`IsDisjointFullSubtreesEmbedding` with `ι = ιP`);
* every level of `R` is the image of a level of some `S a` or of a level of `P`. -/
structure IsReplaceLeavesEmbedding (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    {p : ℝ × ℝ} (P : BubbleLevelTree p) {t : Type*} (e : t ↪ P.ι) (m : M) {w₁ : ℝ × ℝ}
    {S : t → BubbleLevelTree w₁} (V : ∀ a, (S a).ι → OnePoint ℂ → M) (ιS : ∀ a, (S a).ι ↪ R.ι)
    (ιP : {x // x ∉ range e} → R.ι) : Prop
    extends R.IsConstLevelsEmbedding U P e none m (fun a ↦ ιS a (S a).root) ιP,
      R.IsDisjointFullSubtreesEmbedding U V ιS ιP where
  /-- Every level of `R` comes from some `S a` or from `P`. -/
  exists_eq : ∀ r, (∃ a j, r = ιS a j) ∨ ∃ x, r = ιP x

/-- **Replacing the leaves of a tree by trees.** In `P.replaceLeaves e hl hleaf S`, with the
constant sphere `m` on the levels of `P` and the spheres `V a` on `S a`, the trees `S a`
(`replaceLeavesInr`) and the levels of `P` other than its leaves (`replaceLeavesInl`) sit as
`IsReplaceLeavesEmbedding` says. Nothing is asked of the number of children of the levels of
`P`. -/
theorem isReplaceLeavesEmbedding_replaceLeaves {t : Type} [Fintype t] (P : BubbleLevelTree w₀)
    (e : t ↪ P.ι) (hl : ∀ a, e a ≠ P.root) (hleaf : ∀ a b, P.parent b ≠ some (e a)) {w₁ : ℝ × ℝ}
    (S : t → BubbleLevelTree w₁) (V : ∀ a, (S a).ι → OnePoint ℂ → M) (m : M) :
    (P.replaceLeaves e hl hleaf S).IsReplaceLeavesEmbedding (replaceLeavesSphere (fun _ _ ↦ m) V)
      P e m V
      (P.replaceLeavesInrEmbedding e hl hleaf S)
      (fun x ↦ P.replaceLeavesInl e hl hleaf S x.val x.property) where
  injective _ _ h := Subtype.ext ((P.replaceLeavesInl_inj e hl hleaf S).1 h)
  parent_eq_of_parent_eq_none x hx := by
    obtain ⟨x, hx'⟩ := x
    obtain rfl := (P.parent_eq_none_iff x).1 hx
    exact (parent_eq_none_iff _ _).2 (replaceLeaves_root ..).symm
  parent_eq_of_parent_eq_some x _ h :=
    replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some x.property h
  sphere_eq x := replaceLeavesSphere_replaceLeavesInl _ V x.val x.property
  w_eq x := replaceLeaves_w_replaceLeavesInl P e hl hleaf S x.val x.property
  leaf a _ h := by
    rw [replaceLeavesInrEmbedding_apply]
    exact ⟨replaceLeaves_parent_replaceLeavesInr_root h,
      replaceLeaves_w_replaceLeavesInr_root P e hl hleaf S a⟩
  inr := isFullSubtreeEmbedding_replaceLeavesInr _ V
  eq_of_inr_eq _ _ _ _ h := by
    rw [replaceLeavesInrEmbedding_apply, replaceLeavesInrEmbedding_apply,
      replaceLeavesInr_inj] at h
    exact h.1
  inr_ne_inl _ _ _ := by simp
  exists_eq r := by
    induction r using replaceLeaves_induction with
    | inl i hi => exact .inr ⟨⟨i, hi⟩, rfl⟩
    | inr a j => exact .inl ⟨a, j, (replaceLeavesInrEmbedding_apply ..).symm⟩

/-- **The levels of `P` in a tree with its leaves replaced, with their special points.** When
`R` is the tree `P` with each leaf `e a` replaced by `S a` (`IsReplaceLeavesEmbedding`), and the
leaves of `P` have no children, then the constant levels of `P` go into `R` at
its root as `IsPlacedConstLevelsMap` says, the root of `S a` taking the place of the leaf `e a`. -/
theorem IsReplaceLeavesEmbedding.isPlacedConstLevelsMap {R : BubbleLevelTree w₀}
    {U : R.ι → OnePoint ℂ → M} {p : ℝ × ℝ} {P : BubbleLevelTree p} {t : Type*} {e : t ↪ P.ι}
    {m : M} {w₁ : ℝ × ℝ} {S : t → BubbleLevelTree w₁} {V : ∀ a, (S a).ι → OnePoint ℂ → M}
    {ιS : ∀ a, (S a).ι ↪ R.ι} {ιP : {x // x ∉ range e} → R.ι}
    (h : R.IsReplaceLeavesEmbedding U P e m V ιS ιP)
    (hleaf : ∀ a i, P.parent i ≠ some (e a)) :
    R.IsPlacedConstLevelsMap U P e none m (fun a ↦ ιS a (S a).root) ιP := by
  refine h.toIsConstLevelsEmbedding.isPlacedConstLevelsMap fun x r hr ↦ ?_
  rcases h.exists_eq r with ⟨a, j, rfl⟩ | ⟨x'', rfl⟩
  · by_cases hj : j = (S a).root
    · subst hj
      -- A leaf at the root would make every level that leaf, leaving no constant level `x`.
      have hl : e a ≠ P.root := fun h₀ ↦ x.property
        ⟨a, h₀.trans (P.eq_root_of_forall_parent_ne_some_root (h₀ ▸ hleaf a) x.val).symm⟩
      obtain ⟨y, hy⟩ := P.exists_parent_eq_some hl
      have hy' : y ∉ range e := fun ⟨b, hb⟩ ↦ hleaf b (e a) (hb ▸ hy)
      have h₁ := (h.leaf a ⟨y, hy'⟩ hy).1
      rw [hr, Option.some_inj] at h₁
      obtain rfl := h.injective h₁
      exact .inr ⟨a, hy, rfl⟩
    · obtain ⟨j', hj'⟩ := (S a).exists_parent_eq_some hj
      rw [(h.inr a).parent_eq _ _ hj', Option.some_inj] at hr
      exact (h.inr_ne_inl a j' x hr).elim
  · refine .inl ⟨x'', ?_, rfl⟩
    cases hx'' : P.parent x''.val with
    | none => simp [h.parent_eq_of_parent_eq_none x'' hx''] at hr
    | some y =>
      have hy : y ∉ range e := fun ⟨b, hb⟩ ↦ hleaf b x''.val (hb ▸ hx'')
      rw [h.parent_eq_of_parent_eq_some x'' ⟨y, hy⟩ hx'', Option.some_inj] at hr
      rw [← congrArg Subtype.val (h.injective hr)]

/-- **The levels of `P` in the tree with its leaves replaced, with their special points.** In
`P.replaceLeaves e hl hleaf S`, with the constant sphere `m` on the levels of `P` and the spheres
`V a` on `S a`, the levels of `P` other than its leaves (`replaceLeavesInl`) go in at the root as
`IsPlacedConstLevelsMap` says, the root of each `S a` (`replaceLeavesInr`) taking the place of the
leaf `e a`. Nothing is asked of the number of children of the levels of `P`. -/
theorem isPlacedConstLevelsMap_replaceLeaves {t : Type} [Fintype t] (P : BubbleLevelTree w₀)
    (e : t ↪ P.ι) (hl : ∀ a, e a ≠ P.root) (hleaf : ∀ a b, P.parent b ≠ some (e a)) {w₁ : ℝ × ℝ}
    (S : t → BubbleLevelTree w₁) (V : ∀ a, (S a).ι → OnePoint ℂ → M) (m : M) :
    (P.replaceLeaves e hl hleaf S).IsPlacedConstLevelsMap
      (replaceLeavesSphere (fun _ _ ↦ m) V) P e none m
      (fun a ↦ P.replaceLeavesInr e hl hleaf S a (S a).root)
      (fun x ↦ P.replaceLeavesInl e hl hleaf S x.val x.property) := by
  simpa only [replaceLeavesInrEmbedding_apply] using
    (isReplaceLeavesEmbedding_replaceLeaves P e hl hleaf S V m).isPlacedConstLevelsMap hleaf

end SymplecticGeometry.Floer.BubbleLevelTree

end
