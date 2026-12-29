/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.Basic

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

* `SymplecticGeometry.Floer.BubbleLevelTree.IsReplaceLeavesEmbedding`: embeddings of the trees
  `S a` and of the levels of `P` other than its leaves into a tree `R` that make `R` the tree `P`
  with each leaf `e a` replaced by `S a`, the levels of `P` carrying the constant sphere `m`.

## Main results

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

/-- **A tree with the leaves of another replaced by trees, inside a larger tree.** The embeddings
`ιS a` of the levels of the trees `S a`, and the map `ιP` of the levels of `P` other than its
leaves `e a`, into the levels of `R`, with spheres `V a` on `S a` and `U` on `R`, make `R` the
tree `P` with each leaf `e a` replaced by `S a`:

* the levels of `P` other than its leaves embed in `R` as constant levels with the sphere `m`,
  the root of `P` going to the root of `R` and the root of each `S a` taking the place of the leaf
  `e a` (`IsConstLevelsEmbedding` with `A = none`);
* each `S a` is a full subtree of `R`, with its spheres (`IsFullSubtreeEmbedding`);
* levels of two trees `S a` and `S a'` with the same image belong to the same tree, and no level
  of a tree `S a` goes to a level of `P`;
* every level of `R` is the image of a level of some `S a` or of a level of `P`. -/
structure IsReplaceLeavesEmbedding (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    {p : ℝ × ℝ} (P : BubbleLevelTree p) {t : Type*} (e : t ↪ P.ι) (m : M) {w₁ : ℝ × ℝ}
    {S : t → BubbleLevelTree w₁} (V : ∀ a, (S a).ι → OnePoint ℂ → M) (ιS : ∀ a, (S a).ι ↪ R.ι)
    (ιP : {x // x ∉ range e} → R.ι) : Prop
    extends R.IsConstLevelsEmbedding U P e none m (fun a ↦ ιS a (S a).root) ιP where
  /-- Each tree `S a` is a full subtree of `R`, with its spheres. -/
  inr : ∀ a, R.IsFullSubtreeEmbedding U (S a) (V a) (ιS a)
  /-- Levels of two trees `S a` and `S a'` with the same image belong to the same tree. -/
  eq_of_inr_eq : ∀ a a' j j', ιS a j = ιS a' j' → a = a'
  /-- No level of a tree `S a` goes to a level of `P`. -/
  inr_ne_inl : ∀ a j x, ιS a j ≠ ιP x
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
      (fun a ↦ ⟨P.replaceLeavesInr e hl hleaf S a, P.replaceLeavesInr_injective e hl hleaf S a⟩)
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
  leaf a _ h := ⟨replaceLeaves_parent_replaceLeavesInr_root h,
    replaceLeaves_w_replaceLeavesInr_root P e hl hleaf S a⟩
  inr a :=
    { w_eq j hj := by
        obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 ((S a).isSome_parent hj)
        exact replaceLeaves_w_replaceLeavesInr_of_parent_eq_some hj'
      exists_eq_of_parent_eq_some j r h := by
        obtain ⟨j', rfl, hj'⟩ := replaceLeaves_parent_eq_some_replaceLeavesInr_iff.1 h
        exact ⟨j', hj', rfl⟩
      parent_eq _ _ h := replaceLeaves_parent_replaceLeavesInr_of_parent_eq_some h
      sphere_eq j := replaceLeavesSphere_replaceLeavesInr _ V a j }
  eq_of_inr_eq _ _ _ _ h := ((P.replaceLeavesInr_inj e hl hleaf S).1 h).1
  inr_ne_inl a j x := P.replaceLeavesInr_ne_replaceLeavesInl e hl hleaf S a j x.val x.property
  exists_eq r := by
    induction r using replaceLeaves_induction with
    | inl i hi => exact .inr ⟨⟨i, hi⟩, rfl⟩
    | inr a j => exact .inl ⟨a, j, rfl⟩

end SymplecticGeometry.Floer.BubbleLevelTree

end
