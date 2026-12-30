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
* `SymplecticGeometry.Floer.BubbleLevelTree.isReplaceLeavesEmbedding_replaceLeaves`:
  `P.replaceLeaves e hl hleaf S` has this property, through `replaceLeavesInr` and
  `replaceLeavesInl`, when every level of `P` other than its leaves has at least two children.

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
`IsConstLevelsMap` says, each image has the bubbling point of its level and at least two children
in `R`, and the level `ρ b` of `R` takes the place of the leaf `e b`, as a child of the image of
its parent found at its bubbling point. -/
structure IsConstLevelsEmbedding (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    {p : ℝ × ℝ} (P : BubbleLevelTree p) {t : Type*} (e : t ↪ P.ι) (A : Option R.ι)
    (m : M) (ρ : t → R.ι) (ιP : {x // x ∉ range e} → R.ι) : Prop
    extends R.IsConstLevelsMap U P e A m ιP where
  /-- The image of a constant level of `P` has the bubbling point of that level. -/
  w_eq : ∀ x, R.w (ιP x) = P.w x.val
  /-- The image of a constant level of `P` has at least two children in `R`. -/
  two_le_natCard : ∀ x, 2 ≤ Nat.card {r // R.parent r = some (ιP x)}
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
`ρ` of `R` that correspond to the levels `ρ₁` of `R₁` in place of the leaves; its image is the
image under `ι` of that of the first. -/
theorem IsConstLevelsEmbedding.exists_map_equiv {R₁ R : BubbleLevelTree w₀}
    {U₁ : R₁.ι → OnePoint ℂ → M} {U : R.ι → OnePoint ℂ → M} {ι : R₁.ι ↪ R.ι}
    (hι : R.IsSubtreeEmbedding U R₁ U₁ ι) {p : ℝ × ℝ} {P : BubbleLevelTree p} {t t' : Type*}
    {e : t ↪ P.ι} (σ : t ≃ t') {A : Option R₁.ι} {m : M} {ρ₁ : t → R₁.ι} {ρ : t' → R.ι}
    (hρ : ∀ b, ρ (σ b) = ι (ρ₁ b)) {ιP : {x // x ∉ range e} → R₁.ι}
    (h : R₁.IsConstLevelsEmbedding U₁ P e A m ρ₁ ιP) :
    ∃ ιP' : {x // x ∉ range (σ.symm.toEmbedding.trans e)} → R.ι,
      R.IsConstLevelsEmbedding U P (σ.symm.toEmbedding.trans e) (A.map ι) m ρ ιP' ∧
        range ιP' = ι '' range ιP := by
  have hr : range (σ.symm.toEmbedding.trans e) = range e := σ.symm.surjective.range_comp e
  refine ⟨fun x ↦ ι (ιP ⟨x.val, hr ▸ x.property⟩), ⟨⟨fun x x' hx ↦ ?_, fun x hx ↦ ?_,
    fun x x' hx ↦ ?_, fun x ↦ ?_⟩, fun x ↦ ?_, fun x ↦ ?_, fun b x hx ↦ ?_⟩, ?_⟩
  · have := congrArg Subtype.val (h.injective (ι.injective hx))
    exact Subtype.ext this
  · rw [hι.parent_eq, h.parent_eq_of_parent_eq_none _ hx]
  · exact hι.parent_apply_of_parent_eq_some
      (h.parent_eq_of_parent_eq_some _ ⟨x'.val, hr ▸ x'.property⟩ hx)
  · rw [hι.sphere_eq, h.sphere_eq]
  · rw [hι.w_eq, h.w_eq]
  · exact (h.two_le_natCard _).trans (hι.natCard_parent_eq_some_le _)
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
  two_le_natCard x := (h.two_le_natCard x).trans (hι.natCard_parent_eq_some_le ι.injective _)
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
`IsReplaceLeavesEmbedding` says, provided that every level of `P` other than its leaves has at
least two children in `P`. -/
theorem isReplaceLeavesEmbedding_replaceLeaves {t : Type} [Fintype t] (P : BubbleLevelTree w₀)
    (e : t ↪ P.ι) (hl : ∀ a, e a ≠ P.root) (hleaf : ∀ a b, P.parent b ≠ some (e a)) {w₁ : ℝ × ℝ}
    (S : t → BubbleLevelTree w₁) (V : ∀ a, (S a).ι → OnePoint ℂ → M) (m : M)
    (h2 : ∀ i, i ∉ range e → 2 ≤ Nat.card {b // P.parent b = some i}) :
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
  w_eq x := replaceLeaves_w_replaceLeavesInl P e hl hleaf S x.val x.property
  sphere_eq x := replaceLeavesSphere_replaceLeavesInl _ V x.val x.property
  two_le_natCard x := (h2 x.val x.property).trans
    (natCard_parent_eq_some_le_natCard_replaceLeaves_parent_eq_some_inl P e hl hleaf S x.val
      x.property)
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

end SymplecticGeometry.Floer.BubbleLevelTree

end
