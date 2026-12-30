/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.AllNeckTrees
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEmbedding

/-!
# The spheres of the tree with trees of components hung in all its necks

`AllNeckTrees.lean` builds, from a tree `T : BubbleLevelTree w₀`, trees `R j` of constant levels
for the levels `j` in the range of `n : s → T.ι`, and trees `S a` for the components `a : s`, the
tree `T.spliceAllNeckTrees n hleaf S`. This file puts spheres on it. Given spheres `u` on
the levels of `T` and `V a` on those of `S a`, the new tree carries `u i` on each level `i` of
`T`, `V a k` on each level `k` of `S a`, and the constant map at `u j ∞` on each level of `R j`
that it keeps. These are the spheres
`replaceLeavesSphere (spliceNecksSphere u fun j _ _ ↦ u j ∞) V`. This is the step of the proof of
Theorem 5.3.1 of McDuff and Salamon where the trees of the components in all the necks of a tree
are hung below the constant levels of those necks, and the energy is counted on the new tree.

The spheres `spliceNecksSphere` of `spliceNecks` and their lemmas are in
`BubbleTreeMultiSplice.lean`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.replaceLeavesSphere_spliceAllNeckTreesInl`,
  `SymplecticGeometry.Floer.BubbleLevelTree.replaceLeavesSphere_spliceAllNeckTreesNeck`: the
  spheres of `spliceAllNeckTrees` on the levels of `T` and of the `R j`. On the levels of the
  `S a` they are the spheres `V a k` by `replaceLeavesSphere_replaceLeavesInr`, which applies to
  `spliceAllNeckTreesInr` as it stands.
* `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_spliceAllNeckTrees`: the spheres are
  attached.
* `SymplecticGeometry.Floer.BubbleLevelTree.sum_spliceAllNeckTrees`: a sum over the spheres of a
  function that vanishes on the constant maps at the `u j ∞`, such as the energy, is the sum over
  `T` plus the sums over the trees `S a`.
* `SymplecticGeometry.Floer.BubbleLevelTree.hasSameSpheres_spliceAllNeckTrees`: the non-constant
  spheres are those of `T` together with those of the trees `S a`, with the same maps.
* `SymplecticGeometry.Floer.BubbleLevelTree.two_le_natCard_spliceAllNeckTrees_of_forall_eq`:
  a level `x` with a constant sphere has at least two children, when this holds on every `S a`,
  on the levels of the `R j`, and at the level of `T` that is `x`, if there is one.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsFullSubtreeEmbedding.spliceAllNeckTrees`: a full
  subtree of `T` that misses the range of `n` is a full subtree of the new tree, with its
  spheres.
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_embedding_spliceAllNeckTrees`: for
  trees `S k` indexed by `κ`, those hung in the necks and those that already sit in `T` as full
  subtrees away from the range of `n` are all full subtrees of the new tree
  (`IsFullSubtreeEmbedding`), with their spheres.
* `BubbleLevelTree.IsSubtreeEmbedding.spliceAllNeckTrees_root_of_forall_ne`:
  for a subtree `T` of `R` by `ι` and levels `n a` of `T`, none of them the root of `T`, the root
  of `R.spliceAllNeckTrees (ι ∘ n) hleaf N` is the image of the root of `T`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public noncomputable section

open Set
open scoped OnePoint
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} {M : Type*}

section spliceAllNeckTrees

variable {T : BubbleLevelTree w₀} {s : Type} {n : s → T.ι}
  {R : (j : range n) → BubbleLevelTree (T.w j)}
  {e : (j : range n) → Option {a // n a = j} ↪ (R j).ι}
  {hleaf : ∀ j x r, (R j).parent r ≠ some (e j x)}
  [Fintype s] {w₁ : ℝ × ℝ} {S : s → BubbleLevelTree w₁}

/-- The sphere of a level of `T` in the tree with the trees of components hung in all its necks
is its sphere `u i`. -/
theorem replaceLeavesSphere_spliceAllNeckTreesInl (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (i : T.ι) :
    replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V
      (T.spliceAllNeckTreesInl n hleaf S i) = u i := by
  rw [replaceLeavesSphere_replaceLeavesInl, spliceNecksSphere_spliceNecksInl]

/-- The sphere of a level of `R j` in the tree with the trees of components hung in all its
necks is the constant map at `u j ∞`. -/
theorem replaceLeavesSphere_spliceAllNeckTreesNeck (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (j : range n) (r : (R j).ι)
    (hr : r ∉ range (e j)) :
    replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V
      (T.spliceAllNeckTreesNeck n hleaf S j r hr) = fun _ ↦ u j ∞ := by
  rw [replaceLeavesSphere_replaceLeavesInl, spliceNecksSphere_spliceNecksInr]

/-- **The spheres of the tree with the trees of components hung in all its necks are attached**
when those of `T` and of every `S a` are, and the sphere of the root of each `S a` takes at `∞`
the value at `∞` of the sphere of the level `n a` above whose neck it hangs. -/
theorem isAttached_spliceAllNeckTrees {u : T.ι → OnePoint ℂ → M}
    {V : (a : s) → (S a).ι → OnePoint ℂ → M} (hu : T.IsAttached u)
    (hV : ∀ a, (S a).IsAttached (V a)) (hVroot : ∀ a, V a (S a).root ∞ = u (n a) ∞) :
    (T.spliceAllNeckTrees n hleaf S).IsAttached
      (replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V) :=
  isAttached_replaceLeavesSphere (isAttached_spliceNecksSphere_const hu) hV fun a ↦ by
    rw [hVroot, rangeNeckLeaf_apply, spliceNecksSphere_spliceNecksInr]

/-- **The sum over the spheres of the tree with the trees of components hung in all its necks.**
For a function `f` of the spheres that vanishes on the constant map at `u j ∞` for every `j` in
the range of `n`, such as the energy, the sum of `f` over the spheres of the new tree is its sum
over the spheres of `T` plus its sums over the spheres of the trees `S a`. It holds for any
`Fintype` instance on the levels of the new tree. -/
theorem sum_spliceAllNeckTrees {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β)
    (u : T.ι → OnePoint ℂ → M) (V : (a : s) → (S a).ι → OnePoint ℂ → M)
    (hf : ∀ j ∈ range n, f (fun _ ↦ u j ∞) = 0)
    {_ : Fintype (T.spliceAllNeckTrees n hleaf S).ι} :
    ∑ x : (T.spliceAllNeckTrees n hleaf S).ι,
        f (replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x) =
      ∑ i, f (u i) + ∑ a, ∑ k, f (V a k) := by
  classical
  have h : ∑ x : (T.spliceAllNeckTrees n hleaf S).ι,
        f (replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x) +
        ∑ a, f (spliceNecksSphere u (fun (j : range n) _ _ ↦ u j ∞) (T.rangeNeckLeaf n hleaf a)) =
      ∑ i, f (spliceNecksSphere u (fun (j : range n) _ _ ↦ u j ∞) i) + ∑ a, ∑ k, f (V a k) :=
    sum_replaceLeavesSphere_add_sum ..
  simp only [rangeNeckLeaf_apply, spliceNecksSphere_spliceNecksInr, hf _ (mem_range_self _),
    Finset.sum_const_zero, add_zero] at h
  rw [h, sum_spliceNecksSphere, Fintype.sum_eq_zero (fun y : Σ j : range n, _ ↦ f fun _ ↦ u y.1 ∞)
    fun y ↦ hf y.1 y.1.property, add_zero]

/-- **The non-constant spheres of the tree with the trees of components hung in all its necks**
are those of `T` together with those of the trees `S a`, with the same maps (`HasSameSpheres`):
the spheres of the levels that it keeps of the trees `R j` are constant. -/
theorem hasSameSpheres_spliceAllNeckTrees (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) :
    HasSameSpheres
      (replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V :
        (T.spliceAllNeckTrees n hleaf S).ι → OnePoint ℂ → M)
      (Sum.elim u (Sigma.uncurry V)) := by
  refine (hasSameSpheres_replaceLeavesSphere _ V).trans (.sumElim ?_ .rfl)
  refine (hasSameSpheres_subtype _ fun x hx ↦ ?_).trans
    ((hasSameSpheres_spliceNecksSphere _ _).trans
      (hasSameSpheres_sumElim_of_forall_const u fun _ ↦ ⟨_, rfl⟩))
  rintro ⟨a, rfl⟩
  exact hx _ (by rw [rangeNeckLeaf_apply, spliceNecksSphere_spliceNecksInr])

/-- **Constant levels stay stable in the tree with the trees of components hung in all its
necks**: when every level of each `R j`, for `j` in the range of `n`, outside the range of `e j`
has at least two children in `R j`, and every level of every `S a` with a constant sphere has at
least two children, so has a level `x` of the new tree with a constant sphere, provided that this
holds for the level of `T` that is `x`, if there is one. -/
theorem two_le_natCard_spliceAllNeckTrees_of_forall_eq
    (hR : ∀ j, ∀ r ∉ range (e j), 2 ≤ Nat.card {b // (R j).parent b = some r})
    {u : T.ι → OnePoint ℂ → M} {V : (a : s) → (S a).ι → OnePoint ℂ → M}
    (x : (T.spliceAllNeckTrees n hleaf S).ι)
    (hT : ∀ i, T.spliceAllNeckTreesInl n hleaf S i = x → (∀ z z', u i z = u i z') →
      2 ≤ Nat.card {b // T.parent b = some i})
    (hS : ∀ a, (S a).IsStable (V a))
    (hx : ∀ z z', replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x z =
      replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x z') :
    2 ≤ Nat.card {b // (T.spliceAllNeckTrees n hleaf S).parent b = some x} := by
  refine two_le_natCard_replaceLeaves_of_replaceLeavesSphere_eq x (fun y hy hyx hcst ↦ ?_) hS hx
  induction y using spliceNecks_induction with
  | inl i =>
    rw [spliceNecksSphere_spliceNecksInl] at hcst
    exact (hT i hyx hcst).trans (natCard_parent_eq_some_le_natCard_spliceNecks_inl i)
  | inr j r =>
    obtain ⟨r, hr⟩ := r
    exact (hR j r ((spliceNecksInr_mem_range_rangeNeckLeaf_iff _ _ _ hr).not.1 hy)).trans
      (natCard_parent_eq_some_le_natCard_spliceNecks_inr (ν := Subtype.val) (R := R) j ⟨r, hr⟩)

/-- **A full subtree of `T` that misses the range of `n` stays a full subtree** of the tree with
the trees `S a` hung in the necks above the levels `n a`, through `spliceAllNeckTreesInl`, with
the same spheres. -/
theorem IsFullSubtreeEmbedding.spliceAllNeckTrees {u : T.ι → OnePoint ℂ → M}
    {V : (a : s) → (S a).ι → OnePoint ℂ → M} {w₂ : ℝ × ℝ} {Q : BubbleLevelTree w₂}
    {W : Q.ι → OnePoint ℂ → M} {ι : Q.ι ↪ T.ι} (h : T.IsFullSubtreeEmbedding u Q W ι)
    (hn : ∀ j, ι j ∉ range n) :
    (T.spliceAllNeckTrees n hleaf S).IsFullSubtreeEmbedding
      (replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V) Q W
      (ι.trans ⟨_, spliceAllNeckTreesInl_injective T n hleaf S⟩) where
  w_eq j hj := by
    simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
    rw [spliceAllNeckTrees_w_spliceAllNeckTreesInl_of_notMem (hn j), h.w_eq j hj]
  exists_eq_of_parent_eq_some j x hx := by
    simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk] at hx ⊢
    obtain ⟨c, hcj, ⟨-, rfl⟩ | ⟨hcn, -⟩⟩ :=
      spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesInl_iff.1 hx
    · obtain ⟨j', hj', rfl⟩ := h.exists_eq_of_parent_eq_some j c hcj
      exact ⟨j', hj', rfl⟩
    · obtain ⟨j', -, rfl⟩ := h.exists_eq_of_parent_eq_some j c hcj
      exact (hn j' hcn).elim
  parent_eq j j' hj := by
    simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
    rw [spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem (hn j), h.parent_eq j j' hj,
      Option.map_some]
  sphere_eq j := by
    simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
    rw [replaceLeavesSphere_spliceAllNeckTreesInl, h.sphere_eq j]

end spliceAllNeckTrees

section subtree

variable {T : BubbleLevelTree w₀} {κ : Type} {s t : Finset κ} {n : t → T.ι}
  {R : (j : range n) → BubbleLevelTree (T.w j)}
  {e : (j : range n) → Option {a // n a = j} ↪ (R j).ι}
  {hleaf : ∀ j x r, (R j).parent r ≠ some (e j x)}
  {w₁ : ℝ × ℝ} {S : κ → BubbleLevelTree w₁}

/-- **Every tree `S k`, for `k` in `s` or in `t`, is a full subtree of the tree with the trees
`S a`, for `a : t`, hung in the necks above the levels `n a`.** For `a` in `t` the tree `S a` is
there by construction. For `b` in `s`, let `ιS b` embed `S b` with its spheres `V b` in `T`
with spheres `u` as a full subtree (`IsFullSubtreeEmbedding`) that misses the range of `n` and
does not send the root of `S b` to the root of `T`. Then each `S k`, with its spheres `V k`,
embeds as a full subtree in the new tree, with the spheres `replaceLeavesSphere` of its levels,
and its root does not go to the root of the new tree. The embedding of `S b`, for `b` in `s`, is
`ιS b` followed by `spliceAllNeckTreesInl`, and that of `S a`, for `a` in `t` but not in `s`, is
`spliceAllNeckTreesInr`. -/
theorem exists_embedding_spliceAllNeckTrees (u : T.ι → OnePoint ℂ → M)
    (V : ∀ k, (S k).ι → OnePoint ℂ → M) (ιS : ∀ b : s, (S b).ι ↪ T.ι)
    (hS : ∀ b : s, T.IsFullSubtreeEmbedding u (S b) (V b) (ιS b))
    (hn : ∀ (b : s) j, ιS b j ∉ range n)
    (hr : ∀ b : s, ιS b (S b).root ≠ T.root) :
    ∃ ι : ∀ k : {k // k ∈ s ∨ k ∈ t}, (S k).ι ↪ (T.spliceAllNeckTrees n hleaf fun a : t ↦ S a).ι,
      (∀ k : {k // k ∈ s ∨ k ∈ t},
        (T.spliceAllNeckTrees n hleaf fun a : t ↦ S a).IsFullSubtreeEmbedding
          (replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞)
            fun a : t ↦ V a)
          (S k) (V k) (ι k)) ∧
      (∀ k : {k // k ∈ s ∨ k ∈ t},
        ι k (S k).root ≠ (T.spliceAllNeckTrees n hleaf fun a : t ↦ S a).root) ∧
      (∀ (b : s) j, ι ⟨b, .inl b.property⟩ j =
        T.spliceAllNeckTreesInl n hleaf (fun a : t ↦ S a) (ιS b j)) ∧
      ∀ a : t, (a : κ) ∉ s → ∀ j, ι ⟨a, .inr a.property⟩ j =
        T.spliceAllNeckTreesInr n hleaf (fun a : t ↦ S a) a j := by
  classical
  have ht (k : {k // k ∈ s ∨ k ∈ t}) (h : (k : κ) ∉ s) : (k : κ) ∈ t :=
    k.property.resolve_left h
  refine ⟨fun k ↦ if h : (k : κ) ∈ s then
      (ιS ⟨k, h⟩).trans ⟨_, spliceAllNeckTreesInl_injective T n hleaf fun a : t ↦ S a⟩
    else ⟨_, spliceAllNeckTreesInr_injective T n hleaf (fun a : t ↦ S a) ⟨k, ht k h⟩⟩,
    fun k ↦ ?_, fun k ↦ ?_, fun b j ↦ ?_, fun a ha j ↦ ?_⟩
  · by_cases h : (k : κ) ∈ s
    · simp only [h, dite_true]
      exact (hS ⟨k, h⟩).spliceAllNeckTrees (hn ⟨k, h⟩)
    · simp only [h, dite_false]
      exact isFullSubtreeEmbedding_replaceLeavesInr (a := (⟨k, ht k h⟩ : t)) ..
  · by_cases h : (k : κ) ∈ s
    · simp only [h, dite_true, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
      exact spliceAllNeckTreesInl_ne_root (hr ⟨k, h⟩)
    · simp only [h, dite_false, Function.Embedding.coeFn_mk]
      exact replaceLeavesInr_ne_root _ _ _ _ _ _ _
  · simp only [b.property, dite_true, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk]
  · simp only [ha, dite_false, Function.Embedding.coeFn_mk]

end subtree

/-- **The root of the tree with trees of components hung in all the necks** at the images under
a subtree embedding `ι` of levels `n a` of `T`, none of them the root of `T`, is the image of the
root of `T` in that tree. -/
theorem IsSubtreeEmbedding.spliceAllNeckTrees_root_of_forall_ne {R : BubbleLevelTree w₀}
    {U : R.ι → OnePoint ℂ → M} {T : BubbleLevelTree w₀} {u : T.ι → OnePoint ℂ → M}
    {ι : T.ι ↪ R.ι} (h : R.IsSubtreeEmbedding U T u ι) {t : Type} [Fintype t] {n : t → T.ι}
    (hn : ∀ a, n a ≠ T.root) {Rn : (r : range (ι ∘ n)) → BubbleLevelTree (R.w r)}
    {e : (r : range (ι ∘ n)) → Option {a // (ι ∘ n) a = r} ↪ (Rn r).ι}
    (hleaf : ∀ r x k, (Rn r).parent k ≠ some (e r x)) {w₁ : ℝ × ℝ} (N : t → BubbleLevelTree w₁) :
    (R.spliceAllNeckTrees (ι ∘ n) hleaf N).root =
      R.spliceAllNeckTreesInl (ι ∘ n) hleaf N (ι T.root) := by
  rw [h.apply_root]
  exact spliceAllNeckTrees_root_of_notMem fun ⟨a, ha⟩ ↦
    hn a (ι.injective (ha.trans h.apply_root.symm))

end SymplecticGeometry.Floer.BubbleLevelTree

end
