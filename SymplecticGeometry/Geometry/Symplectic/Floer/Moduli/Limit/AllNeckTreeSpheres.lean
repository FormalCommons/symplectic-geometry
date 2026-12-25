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

The file first does this for `spliceNecks`, the trees `R j` spliced into the necks above the
levels of a set `N`, with spheres `v j` on `R j`, as `spliceSphere` does for `splice`.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.spliceNecksSphere`: the spheres of `spliceNecks`,
  given spheres `u` on `T` and `v j` on each `R j`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_spliceNecksSphere`,
  `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_spliceNecksSphere_const`: the spheres of
  `spliceNecks` are attached.
* `SymplecticGeometry.Floer.BubbleLevelTree.sum_spliceNecksSphere`: a sum over the spheres of
  `spliceNecks` is the sum over `T` plus the sums over the levels that it keeps of the `R j`.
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

The proofs follow those of `isAttached_spliceSphere`, `sum_spliceSphere`,
`isAttached_spliceNeckTrees`, `sum_spliceNeckTrees` and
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

section spliceNecks

variable {T : BubbleLevelTree w₀} {N : Set T.ι} {R : (j : T.ι) → BubbleLevelTree (T.w j)}
  {l : (j : T.ι) → (R j).ι} {hleaf : ∀ j r, (R j).parent r ≠ some (l j)}
  {hl : ∀ j, l j ≠ (R j).root}

/-- **The spheres of the levels of `spliceNecks`**, given maps `u i` on the spheres of the levels
`i` of `T` and `v j r` on those of the levels `r` of each tree `R j`. -/
def spliceNecksSphere (u : T.ι → OnePoint ℂ → M) (v : (j : T.ι) → (R j).ι → OnePoint ℂ → M)
    (x : (T.spliceNecks N l hleaf hl).ι) : OnePoint ℂ → M :=
  Sum.elim u (fun y ↦ v y.1 y.2.val) ((T.spliceNecksEquiv N l hleaf hl).symm x)

theorem spliceNecksSphere_def (u : T.ι → OnePoint ℂ → M)
    (v : (j : T.ι) → (R j).ι → OnePoint ℂ → M) (x : (T.spliceNecks N l hleaf hl).ι) :
    spliceNecksSphere u v x =
      Sum.elim u (fun y ↦ v y.1 y.2.val) ((T.spliceNecksEquiv N l hleaf hl).symm x) :=
  (rfl)

/-- **The levels of `T` keep their spheres** in `spliceNecks`. -/
@[simp]
theorem spliceNecksSphere_spliceNecksInl (u : T.ι → OnePoint ℂ → M)
    (v : (j : T.ι) → (R j).ι → OnePoint ℂ → M) (i : T.ι) :
    spliceNecksSphere u v (T.spliceNecksInl N l hleaf hl i) = u i := by
  rw [spliceNecksSphere_def, ← spliceNecksEquiv_inl, Equiv.symm_apply_apply, Sum.elim_inl]

/-- The levels of the trees `R j` keep their spheres in `spliceNecks`. -/
@[simp]
theorem spliceNecksSphere_spliceNecksInr (u : T.ι → OnePoint ℂ → M)
    (v : (j : T.ι) → (R j).ι → OnePoint ℂ → M) (j : N) (r : {r : (R j).ι // r ≠ l j}) :
    spliceNecksSphere u v (T.spliceNecksInr N l hleaf hl j r) = v j r := by
  rw [spliceNecksSphere_def, ← spliceNecksEquiv_inr, Equiv.symm_apply_apply, Sum.elim_inr]

/-- **The spheres of `spliceNecks` are attached** when those of `T` and of every `R j`, `j ∈ N`,
are attached and they agree at the new nodes: for `j ∈ N`, the sphere of the root of `R j` takes
at `∞` the value of the sphere of the parent of `j` at `T.w j`, and the sphere of the parent of
`l j` in `R j` takes at `(R j).w (l j)` the value of the sphere of `j` at `∞`. -/
theorem isAttached_spliceNecksSphere {u : T.ι → OnePoint ℂ → M}
    {v : (j : T.ι) → (R j).ι → OnePoint ℂ → M} (hu : T.IsAttached u)
    (hv : ∀ j : N, (R j).IsAttached (v j))
    (hroot : ∀ j : N, ∀ i, T.parent j = some i →
      v j (R j).root ∞ = u i (equivRealProdCLM.symm (T.w j) : ℂ))
    (hlv : ∀ j : N, ∀ p, (R j).parent (l j) = some p →
      v j p (equivRealProdCLM.symm ((R j).w (l j)) : ℂ) = u j ∞) :
    (T.spliceNecks N l hleaf hl).IsAttached (spliceNecksSphere u v) := by
  refine isAttached_iff.2 fun x y hxy ↦ ?_
  induction x using spliceNecks_induction with
  | inl i =>
    rw [spliceNecksSphere_spliceNecksInl]
    by_cases hi : i ∈ N
    · obtain ⟨p, hp⟩ := (R i).exists_parent_eq_some (hl i)
      rw [spliceNecks_parent_spliceNecksInl_of_mem hi (p := ⟨p, (R i).ne_of_parent_eq_some hp⟩)
        hp, Option.some_inj] at hxy
      subst hxy
      rw [spliceNecksSphere_spliceNecksInr, spliceNecks_w_spliceNecksInl_of_mem hi]
      exact (hlv ⟨i, hi⟩ p hp).symm
    · rw [spliceNecks_parent_spliceNecksInl_of_notMem hi] at hxy
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hxy
      rw [spliceNecksSphere_spliceNecksInl, spliceNecks_w_spliceNecksInl_of_notMem hi]
      exact hu.apply_infty hk
  | inr j r =>
    rw [spliceNecksSphere_spliceNecksInr, spliceNecks_w_spliceNecksInr]
    by_cases hr : r.val = (R j).root
    · obtain ⟨r, hr'⟩ := r
      obtain rfl : r = (R j).root := hr
      rw [spliceNecks_parent_spliceNecksInr_root] at hxy
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hxy
      rw [spliceNecksSphere_spliceNecksInl, w_root]
      exact hroot j k hk
    · obtain ⟨p, hp⟩ := (R j).exists_parent_eq_some hr
      rw [spliceNecks_parent_spliceNecksInr_of_parent_eq_some
        (r' := ⟨p, ne_of_forall_parent_ne_some (hleaf j) hp⟩) hp, Option.some_inj] at hxy
      subst hxy
      rw [spliceNecksSphere_spliceNecksInr]
      exact (hv j).apply_infty hp

/-- **Spheres of each `R j` that are all constant at the value of the sphere of `j` at `∞`**
give, with attached spheres on `T`, attached spheres on `spliceNecks`. -/
theorem isAttached_spliceNecksSphere_const {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) :
    (T.spliceNecks N l hleaf hl).IsAttached (spliceNecksSphere u fun j _ _ ↦ u j ∞) :=
  isAttached_spliceNecksSphere hu (fun _ ↦ isAttached_const _ _)
    (fun _ _ hi ↦ hu.apply_infty hi) fun _ _ _ ↦ rfl

/-- **A sum over the spheres of `spliceNecks`** is the sum over the spheres of `T` plus the sum
over the spheres of the levels `r ≠ l j` of the trees `R j`, `j ∈ N`. It holds for any `Fintype`
instance on the levels of `spliceNecks`. -/
theorem sum_spliceNecksSphere {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β)
    (u : T.ι → OnePoint ℂ → M) (v : (j : T.ι) → (R j).ι → OnePoint ℂ → M)
    {_ : Fintype (T.spliceNecks N l hleaf hl).ι} [Fintype (Σ j : N, {r : (R j).ι // r ≠ l j})] :
    ∑ x : (T.spliceNecks N l hleaf hl).ι, f (spliceNecksSphere u v x) =
      ∑ i, f (u i) + ∑ y : Σ j : N, {r : (R j).ι // r ≠ l j}, f (v y.1 y.2) := by
  refine ((Fintype.sum_bijective (T.spliceNecksEquiv N l hleaf hl)
    (T.spliceNecksEquiv N l hleaf hl).bijective
    (Sum.elim (fun i ↦ f (u i)) fun y ↦ f (v y.1 y.2)) _ ?_).symm.trans
    (Fintype.sum_sum_type _))
  rintro (i | ⟨j, r⟩) <;> simp

end spliceNecks

section spliceAllNeckTrees

variable {T : BubbleLevelTree w₀} {s : Type} {n : s → T.ι}
  {R : (j : T.ι) → BubbleLevelTree (T.w j)} {e : (j : T.ι) → Option {a // n a = j} ↪ (R j).ι}
  {hroot : ∀ j, (R j).root ∉ range (e j)} {hleaf : ∀ j x r, (R j).parent r ≠ some (e j x)}
  [Fintype s] {w₁ : ℝ × ℝ} {S : s → BubbleLevelTree w₁}

/-- The sphere of a level of `T` in the tree with the trees of components hung in all its necks
is its sphere `u i`. -/
theorem replaceLeavesSphere_spliceAllNeckTreesInl (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (i : T.ι) :
    replaceLeavesSphere (spliceNecksSphere u fun j _ _ ↦ u j ∞) V
      (T.spliceAllNeckTreesInl n hroot hleaf S i) = u i := by
  rw [replaceLeavesSphere_replaceLeavesInl, spliceNecksSphere_spliceNecksInl]

/-- The sphere of a level of `R j` in the tree with the trees of components hung in all its
necks is the constant map at `u j ∞`. -/
theorem replaceLeavesSphere_spliceAllNeckTreesNeck (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) {j : T.ι} (hj : j ∈ range n) (r : (R j).ι)
    (hr : r ∉ range (e j)) :
    replaceLeavesSphere (spliceNecksSphere u fun j _ _ ↦ u j ∞) V
      (T.spliceAllNeckTreesNeck n hroot hleaf S hj r hr) = fun _ ↦ u j ∞ := by
  rw [replaceLeavesSphere_replaceLeavesInl, spliceNecksSphere_spliceNecksInr]

/-- **The spheres of the tree with the trees of components hung in all its necks are attached**
when those of `T` and of every `S a` are, and the sphere of the root of each `S a` takes at `∞`
the value at `∞` of the sphere of the level `n a` above whose neck it hangs. -/
theorem isAttached_spliceAllNeckTrees {u : T.ι → OnePoint ℂ → M}
    {V : (a : s) → (S a).ι → OnePoint ℂ → M} (hu : T.IsAttached u)
    (hV : ∀ a, (S a).IsAttached (V a)) (hVroot : ∀ a, V a (S a).root ∞ = u (n a) ∞) :
    (T.spliceAllNeckTrees n hroot hleaf S).IsAttached
      (replaceLeavesSphere (spliceNecksSphere u fun j _ _ ↦ u j ∞) V) :=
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
        f (replaceLeavesSphere (spliceNecksSphere u fun j _ _ ↦ u j ∞) V x) =
      ∑ i, f (u i) + ∑ a, ∑ k, f (V a k) := by
  classical
  have h : ∑ x : (T.spliceAllNeckTrees n hroot hleaf S).ι,
        f (replaceLeavesSphere (spliceNecksSphere u fun j _ _ ↦ u j ∞) V x) +
        ∑ a, f (spliceNecksSphere u (fun j _ _ ↦ u j ∞) (T.rangeNeckLeaf n hroot hleaf a)) =
      ∑ i, f (spliceNecksSphere u (fun j _ _ ↦ u j ∞) i) + ∑ a, ∑ k, f (V a k) :=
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
    (hx : ∀ z z', replaceLeavesSphere (spliceNecksSphere u fun j _ _ ↦ u j ∞) V x z =
      replaceLeavesSphere (spliceNecksSphere u fun j _ _ ↦ u j ∞) V x z') :
    2 ≤ Nat.card {b // (T.spliceAllNeckTrees n hroot hleaf S).parent b = some x} := by
  refine two_le_natCard_replaceLeaves_of_replaceLeavesSphere_eq (fun y hy hcst ↦ ?_) hS x hx
  induction y using spliceNecks_induction with
  | inl i =>
    rw [spliceNecksSphere_spliceNecksInl] at hcst
    exact (hT i hcst).trans (natCard_parent_eq_some_le_natCard_spliceNecks_inl i)
  | inr j r =>
    obtain ⟨j, hj⟩ := j
    obtain ⟨r, hr⟩ := r
    -- a level of `R j` that is not the leaf of a component is outside the range of `e j`
    have hr' : r ∉ range (e j) := by
      rintro ⟨x | x, rfl⟩
      · exact hr rfl
      · obtain ⟨a, rfl⟩ := x
        exact hy ⟨a, rangeNeckLeaf_apply ..⟩
    exact (hR j hj r hr').trans
      (natCard_parent_eq_some_le_natCard_spliceNecks_inr (R := R) ⟨j, hj⟩ ⟨r, hr⟩)

end spliceAllNeckTrees

end SymplecticGeometry.Floer.BubbleLevelTree

end
