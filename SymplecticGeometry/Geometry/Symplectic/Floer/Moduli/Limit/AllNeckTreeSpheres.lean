/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.AllNeckTrees

/-!
# The spheres of the tree with trees of components hung in all its necks

`AllNeckTrees.lean` builds, from a tree `T : BubbleLevelTree w₀`, trees `R j` of constant levels
for the levels `j` in the range of `n : s → T.ι`, and trees `S a` for the components `a : s`, the
tree `T.spliceAllNeckTrees n hroot hleaf S`. This file puts spheres on it. Given spheres `u` on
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
* `SymplecticGeometry.Floer.BubbleLevelTree.two_le_natCard_spliceAllNeckTrees_of_forall_eq`:
  every level with a constant sphere has at least two children, when this holds on `T`, on every
  `S a` and on the levels of the `R j`.

## Implementation notes

The proofs follow those of `isAttached_spliceNeckTrees`, `sum_spliceNeckTrees` and
`two_le_natCard_spliceNeckTrees_of_forall_eq`, for all the necks at once.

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
  {R : (j : T.ι) → BubbleLevelTree (T.w j)} {e : (j : T.ι) → Option {a // n a = j} ↪ (R j).ι}
  {hroot : ∀ j, (R j).root ∉ range (e j)} {hleaf : ∀ j x r, (R j).parent r ≠ some (e j x)}
  [Fintype s] {w₁ : ℝ × ℝ} {S : s → BubbleLevelTree w₁}

/-- The sphere of a level of `T` in the tree with the trees of components hung in all its necks
is its sphere `u i`. -/
theorem replaceLeavesSphere_spliceAllNeckTreesInl (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (i : T.ι) :
    replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V
      (T.spliceAllNeckTreesInl n hroot hleaf S i) = u i := by
  rw [replaceLeavesSphere_replaceLeavesInl, spliceNecksSphere_spliceNecksInl]

/-- The sphere of a level of `R j` in the tree with the trees of components hung in all its
necks is the constant map at `u j ∞`. -/
theorem replaceLeavesSphere_spliceAllNeckTreesNeck (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) {j : T.ι} (hj : j ∈ range n) (r : (R j).ι)
    (hr : r ∉ range (e j)) :
    replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V
      (T.spliceAllNeckTreesNeck n hroot hleaf S hj r hr) = fun _ ↦ u j ∞ := by
  rw [replaceLeavesSphere_replaceLeavesInl, spliceNecksSphere_spliceNecksInr]

/-- **The spheres of the tree with the trees of components hung in all its necks are attached**
when those of `T` and of every `S a` are, and the sphere of the root of each `S a` takes at `∞`
the value at `∞` of the sphere of the level `n a` above whose neck it hangs. -/
theorem isAttached_spliceAllNeckTrees {u : T.ι → OnePoint ℂ → M}
    {V : (a : s) → (S a).ι → OnePoint ℂ → M} (hu : T.IsAttached u)
    (hV : ∀ a, (S a).IsAttached (V a)) (hVroot : ∀ a, V a (S a).root ∞ = u (n a) ∞) :
    (T.spliceAllNeckTrees n hroot hleaf S).IsAttached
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
    {_ : Fintype (T.spliceAllNeckTrees n hroot hleaf S).ι} :
    ∑ x : (T.spliceAllNeckTrees n hroot hleaf S).ι,
        f (replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x) =
      ∑ i, f (u i) + ∑ a, ∑ k, f (V a k) := by
  classical
  have h : ∑ x : (T.spliceAllNeckTrees n hroot hleaf S).ι,
        f (replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x) +
        ∑ a, f (spliceNecksSphere u (fun (j : range n) _ _ ↦ u j ∞) (T.rangeNeckLeaf n hleaf a)) =
      ∑ i, f (spliceNecksSphere u (fun (j : range n) _ _ ↦ u j ∞) i) + ∑ a, ∑ k, f (V a k) :=
    sum_replaceLeavesSphere_add_sum ..
  simp only [rangeNeckLeaf_apply, spliceNecksSphere_spliceNecksInr, hf _ (mem_range_self _),
    Finset.sum_const_zero, add_zero] at h
  rw [h, sum_spliceNecksSphere, Fintype.sum_eq_zero (fun y : Σ j : range n, _ ↦ f fun _ ↦ u y.1 ∞)
    fun y ↦ hf y.1 y.1.property, add_zero]

/-- **Constant levels stay stable in the tree with the trees of components hung in all its
necks**: when every level of each `R j`, for `j` in the range of `n`, outside the range of `e j`
has at least two children in `R j`, and every level of `T` and of every `S a` with a constant
sphere has at least two children, so has every level of the new tree with a constant sphere. -/
theorem two_le_natCard_spliceAllNeckTrees_of_forall_eq
    (hR : ∀ j ∈ range n, ∀ r ∉ range (e j), 2 ≤ Nat.card {b // (R j).parent b = some r})
    {u : T.ι → OnePoint ℂ → M} {V : (a : s) → (S a).ι → OnePoint ℂ → M}
    (hT : ∀ i, (∀ z z', u i z = u i z') → 2 ≤ Nat.card {b // T.parent b = some i})
    (hS : ∀ a k, (∀ z z', V a k z = V a k z') → 2 ≤ Nat.card {b // (S a).parent b = some k})
    (x : (T.spliceAllNeckTrees n hroot hleaf S).ι)
    (hx : ∀ z z', replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x z =
      replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x z') :
    2 ≤ Nat.card {b // (T.spliceAllNeckTrees n hroot hleaf S).parent b = some x} := by
  refine two_le_natCard_replaceLeaves_of_replaceLeavesSphere_eq (fun y hy hcst ↦ ?_) hS x hx
  induction y using spliceNecks_induction with
  | inl i =>
    rw [spliceNecksSphere_spliceNecksInl] at hcst
    exact (hT i hcst).trans (natCard_parent_eq_some_le_natCard_spliceNecks_inl i)
  | inr j r =>
    obtain ⟨j, hj⟩ := j
    obtain ⟨r, hr⟩ := r
    exact (hR j hj r (notMem_range_of_spliceNecksInr_notMem_range_rangeNeckLeaf _ _ _ hj hr
      hy)).trans
      (natCard_parent_eq_some_le_natCard_spliceNecks_inr (ν := Subtype.val) (R := fun j ↦ R j)
        ⟨j, hj⟩ ⟨r, hr⟩)

end spliceAllNeckTrees

end SymplecticGeometry.Floer.BubbleLevelTree

end
