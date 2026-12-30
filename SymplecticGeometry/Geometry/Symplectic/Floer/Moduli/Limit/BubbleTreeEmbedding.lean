/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeCurve
import SymplecticGeometry.Combinatorics.ParentForest

/-!
# Trees of bubble levels with spheres inside larger ones

When the limit of a sequence of pseudoholomorphic curves is assembled, trees of bubble levels
with spheres on their levels are put inside larger ones: by grafting, by replacing leaves, by
splicing trees into necks, and by hanging trees on levels. Two ways in which a tree `T`, with
spheres `u`, sits in a tree `R`, with spheres `U`, through an embedding `ι` of its levels recur in
these constructions:

* `SymplecticGeometry.Floer.BubbleLevelTree.IsSubtreeEmbedding`: `ι` keeps the parent, the
  bubbling point and the sphere of every level of `T`, both trees having the same base point. It
  sends the root of `T` to that of `R` (`IsSubtreeEmbedding.apply_root`). This is how a tree sits
  in the trees built from it.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsFullSubtreeEmbedding`: `ι` keeps the parents of the
  levels that have one, and the bubbling points of the levels other than the root, carries the
  spheres, and every child in `R` of the image of a level is the image of one of its children.
  This is how a tree that is hung somewhere sits in the result, together with all that lies below
  it; its root may be found anywhere, and the base points of the two trees may differ.

Both are kept by composition with an embedding of the first kind
(`IsSubtreeEmbedding.trans`, `IsFullSubtreeEmbedding.trans_isSubtreeEmbedding`), the second
when no new child is given to the image of a level. A full subtree of a full subtree is one too
(`IsFullSubtreeEmbedding.trans`).

When several trees `S a` are put into `R`, each as a full subtree, beside levels of `R` that
come from elsewhere, the images of the trees meet neither each other nor those other levels
(`IsDisjointFullSubtreesEmbedding`). Replacing leaves and hanging trees both give this shape.

The image of a map that covers children contains every descendant of each of its points
(`IsChildCovering.mem_range_of_isAncestor`). So when subtrees hang from pairwise distinct
children of the root of a tree, one from each child, by injective maps that keep parents and cover
children, every level other than the root is the image of exactly one level of one of them
(`bijective_optionElim_sigma`). A sum over the levels of the tree is then the term of the root
plus the sums over the subtrees (`sum_eq_add_sum_sum_of_isChildCovering`), and for full subtrees,
a sum over the spheres of the tree is the term of the root sphere plus the sums over the spheres
of the subtrees (`sum_eq_add_sum_sum_of_isFullSubtreeEmbedding`).

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.IsSubtreeEmbedding`: an embedding of a tree with
  spheres that keeps parents, bubbling points and spheres.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsFullSubtreeEmbedding`: an embedding of a tree with
  spheres as a full subtree.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsDisjointFullSubtreesEmbedding`: embeddings of trees
  `S a` into a tree `R` as full subtrees with their spheres, whose images meet neither each other
  nor the image of a given map into the levels of `R`; `IsReplaceLeavesEmbedding`
  (`ReplaceLeavesEmbedding.lean`) and `IsHangEmbedding` (`BubbleTreeHang/Basic.lean`) both
  extend it.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsChildCovering`: a map of levels that keeps the
  bubbling points away from the root, the images having no children but images of children; a
  full subtree embedding is one (`IsFullSubtreeEmbedding.toIsChildCovering`), and so is the
  identity of a tree (`IsChildCovering.refl`).
* `SymplecticGeometry.Floer.BubbleLevelTree.IsLevelMap`: a map of levels that keeps the bubbling
  points away from the root, the parents and the spheres; a full subtree embedding is one
  (`IsFullSubtreeEmbedding.toIsLevelMap`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Function Set
open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ w₁ : ℝ × ℝ} {M : Type*}

/-- **A tree with spheres inside another, with its parents, bubbling points and spheres.** The
embedding `ι` of the levels of `T` into those of `R` sends the parent of each level of `T` to the
parent of its image, the root of `T` having no parent and its image none either, and keeps the
bubbling point `w` and the sphere of every level. -/
structure IsSubtreeEmbedding (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (T : BubbleLevelTree w₀) (u : T.ι → OnePoint ℂ → M) (ι : T.ι ↪ R.ι) : Prop where
  /-- A level of `T` keeps its parent in `R`. -/
  parent_eq : ∀ a, R.parent (ι a) = (T.parent a).map ι
  /-- A level of `T` keeps its bubbling point in `R`. -/
  w_eq : ∀ a, R.w (ι a) = T.w a
  /-- A level of `T` keeps its sphere in `R`. -/
  sphere_eq : ∀ a, U (ι a) = u a

namespace IsSubtreeEmbedding

variable {R R₁ T : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {U₁ : R₁.ι → OnePoint ℂ → M}
  {u : T.ι → OnePoint ℂ → M} {ι : T.ι ↪ R.ι}

/-- A tree with spheres sits in itself through the identity. -/
theorem refl (T : BubbleLevelTree w₀) (u : T.ι → OnePoint ℂ → M) :
    T.IsSubtreeEmbedding u T u (Embedding.refl _) where
  parent_eq a := by simp [Embedding.coe_refl]
  w_eq _ := rfl
  sphere_eq _ := rfl

/-- The composition of two embeddings that keep parents, bubbling points and spheres keeps
them. -/
theorem trans {ι₁ : T.ι ↪ R₁.ι} {ι₂ : R₁.ι ↪ R.ι} (h₁ : R₁.IsSubtreeEmbedding U₁ T u ι₁)
    (h₂ : R.IsSubtreeEmbedding U R₁ U₁ ι₂) : R.IsSubtreeEmbedding U T u (ι₁.trans ι₂) where
  parent_eq a := by
    rw [Embedding.trans_apply, h₂.parent_eq, h₁.parent_eq, Option.map_map, Embedding.coe_trans]
  w_eq a := by rw [Embedding.trans_apply, h₂.w_eq, h₁.w_eq]
  sphere_eq a := by rw [Embedding.trans_apply, h₂.sphere_eq, h₁.sphere_eq]

/-- The root of `T` goes to the root of `R`. -/
theorem apply_root (h : R.IsSubtreeEmbedding U T u ι) : ι T.root = R.root := by
  rw [← R.parent_eq_none_iff, h.parent_eq, parent_root, Option.map_none]

/-- A child of a level `a` of `T` goes to a child of the image of `a`. -/
theorem parent_apply_of_parent_eq_some (h : R.IsSubtreeEmbedding U T u ι) {a b : T.ι}
    (hab : T.parent a = some b) : R.parent (ι a) = some (ι b) := by
  rw [h.parent_eq, hab, Option.map_some]

/-- The image of a level of `T` has at least as many children in `R` as the level has in `T`. -/
theorem natCard_parent_eq_some_le (h : R.IsSubtreeEmbedding U T u ι) (a : T.ι) :
    Nat.card {r // T.parent r = some a} ≤ Nat.card {r // R.parent r = some (ι a)} :=
  natCard_parent_eq_some_le_of_injective ι.injective fun _ ↦ h.parent_apply_of_parent_eq_some

end IsSubtreeEmbedding

/-- **A map of levels that covers the children of its images.** The map `f` of the levels of `S`
into those of `R` keeps the bubbling point of every level other than the root of `S`, and every
child in `R` of the image of a level of `S` is the image of a child of that level. Nothing is said
of parents, of injectivity or of spheres: these are the two clauses of `IsFullSubtreeEmbedding`
that a placement of moving points in `R` through `f` needs. -/
structure IsChildCovering (R : BubbleLevelTree w₀) (S : BubbleLevelTree w₁) (f : S.ι → R.ι) :
    Prop where
  /-- A level of `S` other than its root keeps its bubbling point in `R`. -/
  w_eq : ∀ j, j ≠ S.root → R.w (f j) = S.w j
  /-- The children in `R` of the image of a level of `S` are images of its children. -/
  exists_eq_of_parent_eq_some :
    ∀ j r, R.parent r = some (f j) → ∃ j', S.parent j' = some j ∧ r = f j'

/-- A tree of levels covers the children of its levels through the identity. -/
theorem IsChildCovering.refl (T : BubbleLevelTree w₀) : T.IsChildCovering T id where
  w_eq _ _ := rfl
  exists_eq_of_parent_eq_some _ r h := ⟨r, h, rfl⟩

/-- **A map of levels that keeps bubbling points, parents and spheres.** The map `f` of the levels
of `S`, with spheres `V`, into those of `R`, with spheres `U`, keeps the bubbling point of every
level other than the root of `S`, sends the parent of each level of `S` that has one to the parent
of its image, and carries the sphere of every level. Nothing is said of injectivity, of the parent
in `R` of the image of the root of `S`, of its bubbling point, nor of the other children in `R` of
the images. -/
structure IsLevelMap (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M) (S : BubbleLevelTree w₁)
    (V : S.ι → OnePoint ℂ → M) (f : S.ι → R.ι) : Prop where
  /-- A level of `S` other than its root keeps its bubbling point in `R`. -/
  w_eq : ∀ j, j ≠ S.root → R.w (f j) = S.w j
  /-- A level of `S` with a parent is a child in `R` of the image of that parent. -/
  parent_eq : ∀ j j', S.parent j = some j' → R.parent (f j) = some (f j')
  /-- A level of `S` keeps its sphere in `R`. -/
  sphere_eq : ∀ j, U (f j) = V j

/-- Under an injective map of levels that keeps parents, the image of a level of `S` has at least
as many children in `R` as the level has in `S`. -/
theorem IsLevelMap.natCard_parent_eq_some_le {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M}
    {S : BubbleLevelTree w₁} {V : S.ι → OnePoint ℂ → M} {f : S.ι → R.ι}
    (h : R.IsLevelMap U S V f) (hf : Injective f) (j : S.ι) :
    Nat.card {r // S.parent r = some j} ≤ Nat.card {r // R.parent r = some (f j)} :=
  natCard_parent_eq_some_le_of_injective hf fun _ ↦ h.parent_eq _ _

/-- **A tree with spheres inside another as a full subtree.** The embedding `ι` of the levels of
`S` into those of `R` covers the children of its images (`IsChildCovering`) and keeps bubbling
points, parents and spheres (`IsLevelMap`): it keeps the bubbling point of every level other than
the root of `S`, every child in `R` of the image of a level of `S` is the image of a child of that
level, `ι` sends the parent of each level of `S` that has one to the parent of its image, and it
keeps the sphere of every level. Nothing is said of the parent in `R` of the image of the root of
`S`, nor of its bubbling point. -/
structure IsFullSubtreeEmbedding (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (S : BubbleLevelTree w₁) (V : S.ι → OnePoint ℂ → M) (ι : S.ι ↪ R.ι) : Prop
    extends R.IsChildCovering S ι, R.IsLevelMap U S V ι

/-- A tree with spheres is a full subtree of itself through the identity. -/
theorem IsFullSubtreeEmbedding.refl (T : BubbleLevelTree w₀) (u : T.ι → OnePoint ℂ → M) :
    T.IsFullSubtreeEmbedding u T u (Embedding.refl _) where
  w_eq _ _ := by simp only [Embedding.refl_apply]
  exists_eq_of_parent_eq_some _ r h := ⟨r, by simpa only [Embedding.refl_apply] using h, rfl⟩
  parent_eq _ _ h := by simpa only [Embedding.refl_apply] using h
  sphere_eq _ := by simp only [Embedding.refl_apply]

/-- The children in `R` of the image of a level `j` of `S` are exactly the images of the
children of `j` in `S`. -/
theorem IsFullSubtreeEmbedding.parent_eq_some_iff {R : BubbleLevelTree w₀}
    {U : R.ι → OnePoint ℂ → M} {S : BubbleLevelTree w₁} {V : S.ι → OnePoint ℂ → M}
    {ι : S.ι ↪ R.ι} (h : R.IsFullSubtreeEmbedding U S V ι) {r : R.ι} {j : S.ι} :
    R.parent r = some (ι j) ↔ ∃ j', S.parent j' = some j ∧ ι j' = r := by
  refine ⟨fun hr ↦ ?_, ?_⟩
  · obtain ⟨j', hj', rfl⟩ := h.exists_eq_of_parent_eq_some j r hr
    exact ⟨j', hj', rfl⟩
  · rintro ⟨j', hj', rfl⟩
    exact h.parent_eq j' j hj'

/-- **Pinning the root of a full subtree elsewhere.** The embedding `ι` makes `S.recenter w₂` a
full subtree of `R` exactly when it makes `S` one: the two trees differ only in the bubbling point
of the root, of which a full subtree embedding says nothing. -/
@[simp]
theorem isFullSubtreeEmbedding_recenter_iff {R : BubbleLevelTree w₀}
    {U : R.ι → OnePoint ℂ → M} {S : BubbleLevelTree w₁} {V : S.ι → OnePoint ℂ → M}
    {ι : S.ι ↪ R.ι} (w₂ : ℝ × ℝ) :
    R.IsFullSubtreeEmbedding U (S.recenter w₂) V ι ↔ R.IsFullSubtreeEmbedding U S V ι := by
  refine ⟨fun h ↦ ⟨⟨fun j hj ↦ ?_, h.exists_eq_of_parent_eq_some⟩, h.parent_eq, h.sphere_eq⟩,
    fun h ↦ ⟨⟨fun j hj ↦ ?_, h.exists_eq_of_parent_eq_some⟩, h.parent_eq, h.sphere_eq⟩⟩
  all_goals rw [h.w_eq j hj, S.recenter_w_of_ne w₂ hj]

/-- **A full subtree of a tree pinned elsewhere.** The embedding `ι` makes `S` a full subtree of
`R.recenter w₂` exactly when it makes `S` one of `R`: the image of a level of `S` other than its
root has a parent, so it is not the root of `R`, the only level whose bubbling point moves. -/
@[simp]
theorem isFullSubtreeEmbedding_recenter_left_iff {R : BubbleLevelTree w₀}
    {U : R.ι → OnePoint ℂ → M} {S : BubbleLevelTree w₁} {V : S.ι → OnePoint ℂ → M}
    {ι : S.ι ↪ R.ι} (w₂ : ℝ × ℝ) :
    (R.recenter w₂).IsFullSubtreeEmbedding U S V ι ↔ R.IsFullSubtreeEmbedding U S V ι := by
  have hne {j : S.ι} (hj : j ≠ S.root)
      (hpar : ∀ j j', S.parent j = some j' → R.parent (ι j) = some (ι j')) : ι j ≠ R.root := by
    obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 (mt (S.parent_eq_none_iff j).1 hj)
    intro h
    simpa [h] using hpar j j' hj'
  refine ⟨fun h ↦ ⟨⟨fun j hj ↦ ?_, h.exists_eq_of_parent_eq_some⟩, h.parent_eq, h.sphere_eq⟩,
    fun h ↦ ⟨⟨fun j hj ↦ ?_, h.exists_eq_of_parent_eq_some⟩, h.parent_eq, h.sphere_eq⟩⟩
  · rw [← h.w_eq j hj, R.recenter_w_of_ne w₂ (hne hj h.parent_eq)]
  · rw [R.recenter_w_of_ne w₂ (hne hj h.parent_eq), h.w_eq j hj]

/-- **A full subtree stays one inside a larger tree** into which its tree sits keeping parents,
bubbling points and spheres, when the images of its levels get no new children there. -/
theorem IsFullSubtreeEmbedding.trans_isSubtreeEmbedding {R R₁ : BubbleLevelTree w₀}
    {U : R.ι → OnePoint ℂ → M} {U₁ : R₁.ι → OnePoint ℂ → M} {S : BubbleLevelTree w₁}
    {V : S.ι → OnePoint ℂ → M}
    {ι₁ : S.ι ↪ R₁.ι} {ι₂ : R₁.ι ↪ R.ι} (h₁ : R₁.IsFullSubtreeEmbedding U₁ S V ι₁)
    (h₂ : R.IsSubtreeEmbedding U R₁ U₁ ι₂)
    (hc : ∀ j r, R.parent r = some (ι₂ (ι₁ j)) → r ∈ range ι₂) :
    R.IsFullSubtreeEmbedding U S V (ι₁.trans ι₂) where
  parent_eq j j' hj := h₂.parent_apply_of_parent_eq_some (h₁.parent_eq j j' hj)
  exists_eq_of_parent_eq_some j r hr := by
    obtain ⟨r₁, rfl⟩ := hc j r hr
    rw [h₂.parent_eq, Option.map_eq_some_iff] at hr
    obtain ⟨x, hx, hxj⟩ := hr
    obtain ⟨j', hj', rfl⟩ := h₁.exists_eq_of_parent_eq_some j r₁ (hx.trans (congrArg some
      (ι₂.injective hxj)))
    exact ⟨j', hj', rfl⟩
  w_eq j hj := by rw [Embedding.trans_apply, h₂.w_eq, h₁.w_eq j hj]
  sphere_eq j := by rw [Embedding.trans_apply, h₂.sphere_eq, h₁.sphere_eq]

/-- **A full subtree of a full subtree is a full subtree.** -/
theorem IsFullSubtreeEmbedding.trans {w₂ : ℝ × ℝ} {R : BubbleLevelTree w₀}
    {R₁ : BubbleLevelTree w₂} {U : R.ι → OnePoint ℂ → M} {U₁ : R₁.ι → OnePoint ℂ → M}
    {S : BubbleLevelTree w₁} {V : S.ι → OnePoint ℂ → M} {ι₁ : S.ι ↪ R₁.ι} {ι₂ : R₁.ι ↪ R.ι}
    (h₁ : R₁.IsFullSubtreeEmbedding U₁ S V ι₁) (h₂ : R.IsFullSubtreeEmbedding U R₁ U₁ ι₂) :
    R.IsFullSubtreeEmbedding U S V (ι₁.trans ι₂) where
  parent_eq j j' hj := h₂.parent_eq _ _ (h₁.parent_eq j j' hj)
  exists_eq_of_parent_eq_some j r hr := by
    obtain ⟨r₁, hr₁, rfl⟩ := h₂.exists_eq_of_parent_eq_some _ r hr
    obtain ⟨j', hj', rfl⟩ := h₁.exists_eq_of_parent_eq_some j r₁ hr₁
    exact ⟨j', hj', rfl⟩
  w_eq j hj := by
    rw [Embedding.trans_apply, h₂.w_eq _ (R₁.apply_ne_root_of_ne_root h₁.parent_eq hj),
      h₁.w_eq j hj]
  sphere_eq j := by rw [Embedding.trans_apply, h₂.sphere_eq, h₁.sphere_eq]

/-- **Disjoint full subtrees of a tree.** The embeddings `ιS a` of the levels of trees `S a` into
the levels of `R`, with spheres `V a` on `S a` and `U` on `R`, make each `S a` a full subtree of
`R` with its spheres (`IsFullSubtreeEmbedding`); levels of two trees `S a` and `S a'` with the same
image belong to the same tree; and no level of a tree `S a` is the image under `ι` of an element
of `α`. -/
structure IsDisjointFullSubtreesEmbedding (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    {t : Type*} {S : t → BubbleLevelTree w₁} (V : ∀ a, (S a).ι → OnePoint ℂ → M)
    (ιS : ∀ a, (S a).ι ↪ R.ι) {α : Type*} (ι : α → R.ι) : Prop where
  /-- Each tree `S a` is a full subtree of `R`, with its spheres. -/
  inr : ∀ a, R.IsFullSubtreeEmbedding U (S a) (V a) (ιS a)
  /-- Levels of two trees `S a` and `S a'` with the same image belong to the same tree. -/
  eq_of_inr_eq : ∀ a a' j j', ιS a j = ιS a' j' → a = a'
  /-- No level of a tree `S a` is an image under `ι`. -/
  inr_ne_inl : ∀ a j x, ιS a j ≠ ι x

/-- **The image of a map that covers children is closed under descendants**: every descendant in
`R` of the image of a level of `S` is the image of a level of `S`. -/
theorem IsChildCovering.mem_range_of_isAncestor {R : BubbleLevelTree w₀} {S : BubbleLevelTree w₁}
    {f : S.ι → R.ι} (h : R.IsChildCovering S f) {j : S.ι} {r : R.ι}
    (hr : TauCeti.IsAncestor R.parent (f j) r) : r ∈ range f := by
  induction hr using TauCeti.IsAncestor.tail_induction_on with
  | refl => exact mem_range_self j
  | tail _ hc ih =>
    obtain ⟨i, rfl⟩ := ih
    obtain ⟨i', -, rfl⟩ := h.exists_eq_of_parent_eq_some i _ hc
    exact mem_range_self i'

section Decomposition

variable {κ : Type*} {w : κ → ℝ × ℝ} {R : BubbleLevelTree w₀}
  {S : (k : κ) → BubbleLevelTree (w k)} {f : (k : κ) → (S k).ι → R.ι}

/-- **A tree is its root and the subtrees hanging from its root.** Let `f k` be injective maps
from the levels of trees `S k` to those of `R`, each sending the parent of a level to the parent
of its image and covering the children of its images (`IsChildCovering`), and sending the roots
of the `S k` to pairwise distinct children of the root of `R`, every child of the root of `R`
being one of these. Then every level of `R` is either its root, or the image of exactly one level
of exactly one `S k`, and not both. -/
theorem bijective_optionElim_sigma
    (hp : ∀ k j i, (S k).parent j = some i → R.parent (f k j) = some (f k i))
    (hf : ∀ k, R.IsChildCovering (S k) (f k)) (hfi : ∀ k, Injective (f k))
    (hroot : ∀ k, R.parent (f k (S k).root) = some R.root)
    (hinj : Injective fun k ↦ f k (S k).root)
    (hcov : ∀ c, R.parent c = some R.root → ∃ k, f k (S k).root = c) :
    Bijective fun o : Option (Σ k, (S k).ι) ↦ o.elim R.root fun x ↦ f x.1 x.2 := by
  refine ⟨?_, fun a ↦ ?_⟩
  · exact Option.injective_iff.2 ⟨R.injective_sigma hfi hp hroot hinj,
      R.root_notMem_range_sigma hp fun k ↦ ⟨_, hroot k⟩⟩
  · by_cases ha : a = R.root
    · exact ⟨none, ha.symm⟩
    obtain ⟨c, hc, hca⟩ := R.exists_parent_eq_some_root_isAncestor ha
    obtain ⟨k, rfl⟩ := hcov c hc
    obtain ⟨j, rfl⟩ := (hf k).mem_range_of_isAncestor hca
    exact ⟨some ⟨k, j⟩, rfl⟩

/-- **A sum over the levels of a tree, split at the subtrees hanging from its root.** Under the
hypotheses of `bijective_optionElim_sigma`, for finitely many trees `S k`, the sum of a function
`ψ` on the levels of `R` into an additive commutative monoid is its value at the root of `R`
plus its sums over the images of the levels of the `S k`. -/
theorem sum_eq_add_sum_sum_of_isChildCovering [Fintype κ]
    (hp : ∀ k j i, (S k).parent j = some i → R.parent (f k j) = some (f k i))
    (hf : ∀ k, R.IsChildCovering (S k) (f k)) (hfi : ∀ k, Injective (f k))
    (hroot : ∀ k, R.parent (f k (S k).root) = some R.root)
    (hinj : Injective fun k ↦ f k (S k).root)
    (hcov : ∀ c, R.parent c = some R.root → ∃ k, f k (S k).root = c)
    {β : Type*} [AddCommMonoid β] (ψ : R.ι → β) :
    ∑ a, ψ a = ψ R.root + ∑ k, ∑ j, ψ (f k j) := by
  rw [← Fintype.sum_sigma (fun x : Σ k, (S k).ι ↦ ψ (f x.1 x.2))]
  refine (Fintype.sum_bijective _ (bijective_optionElim_sigma hp hf hfi hroot hinj hcov)
    (fun o ↦ o.elim (ψ R.root) fun x ↦ ψ (f x.1 x.2)) ψ ?_).symm.trans (Fintype.sum_option _)
  rintro (_ | _) <;> rfl

end Decomposition

/-- **A sum over the spheres of a tree, split at the full subtrees hanging from its root.** Let
`ι k` make trees `S k` with spheres `V k` full subtrees of `R` with spheres `U`, for `k` in a
finite type, sending the roots of the `S k` to pairwise distinct children of the root of `R`,
every child of the root of `R` being one of these. Then, for every function `φ` of spheres into
an additive commutative monoid, the sum of `φ` over the spheres of `R` is its value at the root
sphere plus its sums over the spheres of the `S k`. -/
theorem sum_eq_add_sum_sum_of_isFullSubtreeEmbedding {κ : Type*} [Fintype κ] {w : κ → ℝ × ℝ}
    {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {S : (k : κ) → BubbleLevelTree (w k)}
    {V : (k : κ) → (S k).ι → OnePoint ℂ → M} {ι : (k : κ) → (S k).ι ↪ R.ι}
    (hι : ∀ k, R.IsFullSubtreeEmbedding U (S k) (V k) (ι k))
    (hroot : ∀ k, R.parent (ι k (S k).root) = some R.root)
    (hinj : Injective fun k ↦ ι k (S k).root)
    (hcov : ∀ c, R.parent c = some R.root → ∃ k, ι k (S k).root = c)
    {β : Type*} [AddCommMonoid β] (φ : (OnePoint ℂ → M) → β) :
    ∑ a, φ (U a) = φ (U R.root) + ∑ k, ∑ j, φ (V k j) := by
  have hU (k : κ) (j : (S k).ι) : U (ι k j) = V k j := (hι k).sphere_eq j
  refine (sum_eq_add_sum_sum_of_isChildCovering (f := fun k ↦ ι k)
    (fun k ↦ (hι k).parent_eq) (fun k ↦ (hι k).toIsChildCovering)
    (fun k ↦ (ι k).injective) hroot hinj hcov (φ ∘ U)).trans ?_
  simp only [comp_apply, hU]

end SymplecticGeometry.Floer.BubbleLevelTree

end
