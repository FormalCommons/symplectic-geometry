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
that it keeps. These are the spheres `spliceAllNeckTreesSphere n hleaf u V`, built from
`replaceLeavesSphere` and `spliceNecksSphere`. This is the step of the proof of
Theorem 5.3.1 of McDuff and Salamon where the trees of the components in all the necks of a tree
are hung below the constant levels of those necks, and the energy is counted on the new tree.

The spheres `spliceNecksSphere` of `spliceNecks` and their lemmas are in
`BubbleTreeMultiSplice.lean`.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesSphere`: the spheres of
  `spliceAllNeckTrees`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesSphere_spliceAllNeckTreesInl`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesSphere_spliceAllNeckTreesNeck`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesSphere_spliceAllNeckTreesInr`: the
  spheres of `spliceAllNeckTrees` on the levels of `T`, of the `R j` and of the `S a`.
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
* `SymplecticGeometry.Floer.BubbleLevelTree.isFullSubtreeEmbedding_spliceAllNeckTreesInrEmbedding`:
  each tree `S a` is a full subtree of the new tree, with its spheres.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesEmbedding`: for trees `S k`
  indexed by `κ` and embeddings `ιS b` in `T` of those with `b` in `s`, the embedding of `S k`
  in the new tree: `ιS k` followed by `spliceAllNeckTreesInl` for `k` in `s`, and
  `spliceAllNeckTreesInr` otherwise;
  `SymplecticGeometry.Floer.BubbleLevelTree.isFullSubtreeEmbedding_spliceAllNeckTreesEmbedding`:
  it is a full subtree embedding (`IsFullSubtreeEmbedding`) whenever both of these kinds of
  embedding are.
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

variable (n hleaf) in
/-- **The spheres of the tree with the trees of components hung in all its necks**, for spheres
`u` on the levels of `T` and `V a` on those of `S a`: the sphere `u i` on each level `i` of `T`,
`V a k` on each level `k` of `S a`, and the constant map at `u j ∞` on each level that the tree
keeps of `R j`. -/
def spliceAllNeckTreesSphere (u : T.ι → OnePoint ℂ → M) (V : (a : s) → (S a).ι → OnePoint ℂ → M) :
    (T.spliceAllNeckTrees n hleaf S).ι → OnePoint ℂ → M :=
  replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V

variable (n hleaf) in
theorem spliceAllNeckTreesSphere_def (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) :
    spliceAllNeckTreesSphere n hleaf u V =
      replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V :=
  (rfl)

/-- The sphere of a level of `T` in the tree with the trees of components hung in all its necks
is its sphere `u i`. -/
@[simp]
theorem spliceAllNeckTreesSphere_spliceAllNeckTreesInl (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (i : T.ι) :
    spliceAllNeckTreesSphere n hleaf u V (T.spliceAllNeckTreesInl n hleaf S i) = u i := by
  rw [spliceAllNeckTreesSphere_def, replaceLeavesSphere_replaceLeavesInl,
    spliceNecksSphere_spliceNecksInl]

/-- The sphere of a level of `R j` in the tree with the trees of components hung in all its
necks is the constant map at `u j ∞`. -/
@[simp]
theorem spliceAllNeckTreesSphere_spliceAllNeckTreesNeck (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (j : range n) (r : (R j).ι)
    (hr : r ∉ range (e j)) :
    spliceAllNeckTreesSphere n hleaf u V (T.spliceAllNeckTreesNeck n hleaf S j r hr) =
      fun _ ↦ u j ∞ := by
  rw [spliceAllNeckTreesSphere_def, replaceLeavesSphere_replaceLeavesInl,
    spliceNecksSphere_spliceNecksInr]

/-- The sphere of a level `k` of `S a` in the tree with the trees of components hung in all its
necks is its sphere `V a k`. -/
@[simp]
theorem spliceAllNeckTreesSphere_spliceAllNeckTreesInr (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (a : s) (k : (S a).ι) :
    spliceAllNeckTreesSphere n hleaf u V (T.spliceAllNeckTreesInr n hleaf S a k) = V a k := by
  rw [spliceAllNeckTreesSphere_def, replaceLeavesSphere_replaceLeavesInr]

/-- **The spheres of the tree with the trees of components hung in all its necks are attached**
when those of `T` and of every `S a` are, and the sphere of the root of each `S a` takes at `∞`
the value at `∞` of the sphere of the level `n a` above whose neck it hangs. -/
theorem isAttached_spliceAllNeckTrees {u : T.ι → OnePoint ℂ → M}
    {V : (a : s) → (S a).ι → OnePoint ℂ → M} (hu : T.IsAttached u)
    (hV : ∀ a, (S a).IsAttached (V a)) (hVroot : ∀ a, V a (S a).root ∞ = u (n a) ∞) :
    (T.spliceAllNeckTrees n hleaf S).IsAttached (spliceAllNeckTreesSphere n hleaf u V) :=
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
    ∑ x : (T.spliceAllNeckTrees n hleaf S).ι, f (spliceAllNeckTreesSphere n hleaf u V x) =
      ∑ i, f (u i) + ∑ a, ∑ k, f (V a k) := by
  classical
  have h : ∑ x : (T.spliceAllNeckTrees n hleaf S).ι, f (spliceAllNeckTreesSphere n hleaf u V x) +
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
    HasSameSpheres (spliceAllNeckTreesSphere n hleaf u V : (T.spliceAllNeckTrees n hleaf S).ι → _)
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
    (hx : ∀ z z', spliceAllNeckTreesSphere n hleaf u V x z =
      spliceAllNeckTreesSphere n hleaf u V x z') :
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
      (spliceAllNeckTreesSphere n hleaf u V) Q W
      (ι.trans (T.spliceAllNeckTreesInlEmbedding n hleaf S)) where
  w_eq j hj := by
    simp only [Function.Embedding.trans_apply, spliceAllNeckTreesInlEmbedding_apply]
    rw [spliceAllNeckTrees_w_spliceAllNeckTreesInl_of_notMem (hn j), h.w_eq j hj]
  exists_eq_of_parent_eq_some j x hx := by
    simp only [Function.Embedding.trans_apply, spliceAllNeckTreesInlEmbedding_apply] at hx ⊢
    obtain ⟨c, hcj, ⟨-, rfl⟩ | ⟨hcn, -⟩⟩ :=
      spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesInl_iff.1 hx
    · obtain ⟨j', hj', rfl⟩ := h.exists_eq_of_parent_eq_some j c hcj
      exact ⟨j', hj', rfl⟩
    · obtain ⟨j', -, rfl⟩ := h.exists_eq_of_parent_eq_some j c hcj
      exact (hn j' hcn).elim
  parent_eq j j' hj := by
    simp only [Function.Embedding.trans_apply, spliceAllNeckTreesInlEmbedding_apply]
    rw [spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem (hn j), h.parent_eq j j' hj,
      Option.map_some]
  sphere_eq j := by
    simp only [Function.Embedding.trans_apply, spliceAllNeckTreesInlEmbedding_apply]
    rw [spliceAllNeckTreesSphere_spliceAllNeckTreesInl, h.sphere_eq j]

/-- **Every tree `S a` is a full subtree of the tree with the trees of components hung in all
its necks**, by `spliceAllNeckTreesInrEmbedding`, with its spheres `V a`. -/
theorem isFullSubtreeEmbedding_spliceAllNeckTreesInrEmbedding (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (a : s) :
    (T.spliceAllNeckTrees n hleaf S).IsFullSubtreeEmbedding (spliceAllNeckTreesSphere n hleaf u V)
      (S a) (V a) (T.spliceAllNeckTreesInrEmbedding n hleaf S a) := by
  rw [spliceAllNeckTreesInrEmbedding_def, spliceAllNeckTreesSphere_def]
  exact isFullSubtreeEmbedding_replaceLeavesInr _ V a

end spliceAllNeckTrees

section subtree

variable {T : BubbleLevelTree w₀} {κ : Type} {s t : Finset κ} {n : t → T.ι}
  {R : (j : range n) → BubbleLevelTree (T.w j)}
  {e : (j : range n) → Option {a // n a = j} ↪ (R j).ι}
  {hleaf : ∀ j x r, (R j).parent r ≠ some (e j x)}
  {w₁ : ℝ × ℝ} {S : κ → BubbleLevelTree w₁}

variable (T n hleaf S) in
open scoped Classical in
/-- The embedding of the tree `S k`, for `k` in `s` or in `t`, in the tree with the trees `S a`,
for `a : t`, hung in the necks above the levels `n a`: for `k` in `s` it is `ιS k` followed by
`spliceAllNeckTreesInl`, and otherwise it is `spliceAllNeckTreesInr` at `k`. -/
def spliceAllNeckTreesEmbedding (ιS : ∀ b : s, (S b).ι ↪ T.ι) (k : {k // k ∈ s ∨ k ∈ t}) :
    (S k).ι ↪ (T.spliceAllNeckTrees n hleaf fun a : t ↦ S a).ι :=
  if h : (k : κ) ∈ s then
    (ιS ⟨k, h⟩).trans (T.spliceAllNeckTreesInlEmbedding n hleaf fun a : t ↦ S a)
  else T.spliceAllNeckTreesInrEmbedding n hleaf (fun a : t ↦ S a)
    ⟨k, k.property.resolve_left h⟩

theorem spliceAllNeckTreesEmbedding_of_mem (ιS : ∀ b : s, (S b).ι ↪ T.ι)
    (k : {k // k ∈ s ∨ k ∈ t}) (h : (k : κ) ∈ s) :
    T.spliceAllNeckTreesEmbedding n hleaf S ιS k =
      (ιS ⟨k, h⟩).trans (T.spliceAllNeckTreesInlEmbedding n hleaf fun a : t ↦ S a) := by
  ext
  simp [spliceAllNeckTreesEmbedding, h]

theorem spliceAllNeckTreesEmbedding_of_notMem (ιS : ∀ b : s, (S b).ι ↪ T.ι)
    (k : {k // k ∈ s ∨ k ∈ t}) (h : (k : κ) ∉ s) :
    T.spliceAllNeckTreesEmbedding n hleaf S ιS k =
      T.spliceAllNeckTreesInrEmbedding n hleaf (fun a : t ↦ S a)
        ⟨k, k.property.resolve_left h⟩ := by
  ext
  simp [spliceAllNeckTreesEmbedding, h]

@[simp]
theorem spliceAllNeckTreesEmbedding_apply_of_mem (ιS : ∀ b : s, (S b).ι ↪ T.ι)
    (k : {k // k ∈ s ∨ k ∈ t}) (h : (k : κ) ∈ s) (j : (S k).ι) :
    T.spliceAllNeckTreesEmbedding n hleaf S ιS k j =
      T.spliceAllNeckTreesInl n hleaf (fun a : t ↦ S a) (ιS ⟨k, h⟩ j) := by
  simp [spliceAllNeckTreesEmbedding_of_mem ιS k h]

@[simp]
theorem spliceAllNeckTreesEmbedding_apply_of_notMem (ιS : ∀ b : s, (S b).ι ↪ T.ι)
    (k : {k // k ∈ s ∨ k ∈ t}) (h : (k : κ) ∉ s) (j : (S k).ι) :
    T.spliceAllNeckTreesEmbedding n hleaf S ιS k j =
      T.spliceAllNeckTreesInr n hleaf (fun a : t ↦ S a) ⟨k, k.property.resolve_left h⟩ j := by
  simp [spliceAllNeckTreesEmbedding_of_notMem ιS k h]

/-- **Every tree `S k`, for `k` in `s` or in `t`, is a full subtree of the tree with the trees
`S a`, for `a : t`, hung in the necks above the levels `n a`**, by
`spliceAllNeckTreesEmbedding ιS`, for spheres `W` on that tree for which each `S b`, for `b` in
`s`, is a full subtree by `ιS b` followed by `spliceAllNeckTreesInl`, and each `S a`, for `a` in
`t`, by `spliceAllNeckTreesInr`. -/
theorem isFullSubtreeEmbedding_spliceAllNeckTreesEmbedding
    {W : (T.spliceAllNeckTrees n hleaf fun a : t ↦ S a).ι → OnePoint ℂ → M}
    {V : ∀ k, (S k).ι → OnePoint ℂ → M} {ιS : ∀ b : s, (S b).ι ↪ T.ι}
    (hs : ∀ b : s, (T.spliceAllNeckTrees n hleaf fun a : t ↦ S a).IsFullSubtreeEmbedding W
      (S b) (V b) ((ιS b).trans (T.spliceAllNeckTreesInlEmbedding n hleaf fun a : t ↦ S a)))
    (ht : ∀ a : t, (T.spliceAllNeckTrees n hleaf fun a : t ↦ S a).IsFullSubtreeEmbedding W
      (S a) (V a) (T.spliceAllNeckTreesInrEmbedding n hleaf (fun a : t ↦ S a) a))
    (k : {k // k ∈ s ∨ k ∈ t}) :
    (T.spliceAllNeckTrees n hleaf fun a : t ↦ S a).IsFullSubtreeEmbedding W (S k) (V k)
      (T.spliceAllNeckTreesEmbedding n hleaf S ιS k) := by
  by_cases h : (k : κ) ∈ s
  · rw [spliceAllNeckTreesEmbedding_of_mem ιS k h]
    exact hs ⟨k, h⟩
  · rw [spliceAllNeckTreesEmbedding_of_notMem ιS k h]
    exact ht ⟨k, k.property.resolve_left h⟩

/-- **No tree `S k` has its root at the root of the tree with the trees `S a`, for `a : t`, hung
in the necks**, when no `ιS b` sends the root of `S b` to the root of `T`. -/
theorem spliceAllNeckTreesEmbedding_root_ne {ιS : ∀ b : s, (S b).ι ↪ T.ι}
    (hr : ∀ b : s, ιS b (S b).root ≠ T.root) (k : {k // k ∈ s ∨ k ∈ t}) :
    T.spliceAllNeckTreesEmbedding n hleaf S ιS k (S k).root ≠
      (T.spliceAllNeckTrees n hleaf fun a : t ↦ S a).root := by
  by_cases h : (k : κ) ∈ s
  · rw [spliceAllNeckTreesEmbedding_apply_of_mem ιS k h]
    exact spliceAllNeckTreesInl_ne_root (hr ⟨k, h⟩)
  · rw [spliceAllNeckTreesEmbedding_apply_of_notMem ιS k h]
    exact replaceLeavesInr_ne_root _ _ _ _ _ _ _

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
