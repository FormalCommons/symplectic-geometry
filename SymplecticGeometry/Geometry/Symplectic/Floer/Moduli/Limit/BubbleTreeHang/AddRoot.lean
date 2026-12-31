/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeAddRoot
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.LevelData
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.AllNeckRescalingTrees

/-!
# Level and neck data on a tree with a new root

Let `T : BubbleLevelTree w` be pinned at `w`, and let `T.addRoot w₁` be the tree with a new
root above `T` (`BubbleTreeAddRoot.lean`). Its spheres `T.addRootSphere w₁ u` are `u` on the
levels of `T` and the constant map `u T.root ∞` on the new root.

Level data on `T` (`IsLevelData`) give level data on the new tree along `T.addRootEmb w₁`
(`IsLevelData.addRoot`). Neck data on `T` (`IsNeckData`) above levels other than the root, with
more points `z' a ν` that tend to `w` and, for each `ν`, differ from each other and from the
centre `p T.root ν` of the root of `T`, give one family of neck data on the new tree
(`IsNeckData.addRoot`). The points of `T` stay in their necks, and the points `z'` go in the neck
above the old root. That neck now lies above a level with a parent. In the new tree every point
of this family lies above a level with a parent, and the sphere of that level takes at `∞` the
value of the sphere of `T` at its level, or `u T.root ∞` for the points `z'`. This is the form
that the fields `parent_eq`, `apply_eq` and `isNeckData` of `IsLevelsAndNecks` and the hang
theorem `exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees` take
(`IsNeckData.addRoot_of_parent_eq_some`).

Conversely, the limit of level data on the image of a level of `T` in the new tree is the point
`T.w j` of no child `j` of that level in `T` (`IsLevelData.w_ne_of_addRoot`).

In the limit of a sequence of Floer trajectories, the points `z'` are the components that fall
in the neck between the limit cylinder and the root of the tree of a bubbling point.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.IsLevelData.addRoot`: level data on the new tree.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsLevelData.w_ne_of_addRoot`: the limits of level
  data on the new tree, at the image of a level of `T`, are the points of no child of that level.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsNeckData.addRoot`: neck data on the new tree, with
  the points `z'` in the neck above the old root.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsNeckData.addRoot_of_parent_eq_some`: the same, with
  the parents and the values at `∞` of the levels of the necks.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Filter Function Topology
open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w : ℝ × ℝ} {T : BubbleLevelTree w} {X : Type*}

/-- **Level data on the tree with a new root.** Level data on `T` with spheres `u` give level data
on `T.addRoot w₁` with spheres `T.addRootSphere w₁ u`, on the images of the same levels. -/
theorem IsLevelData.addRoot {u : T.ι → OnePoint ℂ → X} {s : Type*} {l : s → T.ι}
    {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ} {v : s → X} (h : T.IsLevelData u l y q v)
    (w₁ : ℝ × ℝ) :
    (T.addRoot w₁).IsLevelData (T.addRootSphere w₁ u) (fun b ↦ T.addRootEmb w₁ (l b)) y q v :=
  h.map (T.addRootEmb w₁).injective (T.addRoot_w_addRootEmb w₁) (T.addRootSphere_addRootEmb w₁ u)
    fun _ _ hr ↦ T.exists_eq_addRootEmb_of_parent_eq_some w₁ hr

/-- **Level data on the tree with a new root, read on `T`.** Let level data on `T.addRoot w₁` put
`b` on the image of a level `a` of `T`. Then the limit `q b` of its points is the point `T.w j`
of no child `j` of `a` in `T`. -/
theorem IsLevelData.w_ne_of_addRoot {w₁ : ℝ × ℝ} {u : (T.addRoot w₁).ι → OnePoint ℂ → X}
    {s : Type*} {l : s → (T.addRoot w₁).ι} {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ} {v : s → X}
    (h : (T.addRoot w₁).IsLevelData u l y q v) {b : s} {a j : T.ι} (hb : l b = T.addRootEmb w₁ a)
    (hj : T.parent j = some a) : T.w j ≠ q b := by
  rw [← T.addRoot_w_addRootEmb w₁]
  exact h.w_ne b _ (hb ▸ T.addRoot_parent_addRootEmb_of_parent_eq_some w₁ hj)

/-- **Neck data on the tree with a new root.** Let `T` carry neck data with centres `p` and
points `z a` in the necks above levels `n a`, none of which is the root. Let points `z' a ν`, for
`a` in `r`, tend to `w` together with the centre `p T.root ν` of the root, and for each `ν` let
them be pairwise distinct and distinct from `p T.root ν`. Then on `T.addRoot w₁`, for centres
`p'` that agree with `p` on the levels of `T`, these are neck data indexed by `t ⊕ r`: each `a`
of `t` in the neck above the image of `n a`, and each `a` of `r` in the neck above the image of
the root of `T`. -/
theorem IsNeckData.addRoot {t r : Type*} {n : t → T.ι} {p : T.ι → ℕ → ℝ × ℝ}
    {z : t → ℕ → ℝ × ℝ} (h : T.IsNeckData n p z) (hn : ∀ a, n a ≠ T.root)
    {z' : r → ℕ → ℝ × ℝ} (hinj : ∀ ν, Injective (z' · ν)) (hne : ∀ a ν, z' a ν ≠ p T.root ν)
    (hp : Tendsto (p T.root) atTop (𝓝 w)) (hz' : ∀ a, Tendsto (z' a) atTop (𝓝 w))
    (w₁ : ℝ × ℝ) {p' : (T.addRoot w₁).ι → ℕ → ℝ × ℝ}
    (hp' : ∀ a, p' (T.addRootEmb w₁ a) = p a) :
    (T.addRoot w₁).IsNeckData
      (Sum.elim (fun a ↦ T.addRootEmb w₁ (n a)) fun _ ↦ T.addRootEmb w₁ T.root) p'
      (Sum.elim z z') :=
  (h.map (T.addRootEmb w₁).injective (T.addRoot_w_addRootEmb w₁) hp').sum
    (isNeckData_const hinj (by simpa [hp'] using hne) (by simpa [hp'] using hp)
      (by simpa using hz'))
    fun a _ ha ↦ hn a ((T.addRootEmb w₁).injective ha)

/-- **Neck data on the tree with a new root, in the form that the hang theorem takes.** As in
`IsNeckData.addRoot`, where each level `n a` has the parent `m a` in `T`: in `T.addRoot w₁`, each
level of the necks has a parent, the image of `m a` for `a` in `t` and the new root for `a` in
`r`; the sphere `T.addRootSphere w₁ u` of that level takes at `∞` the value `u (n a) ∞` for `a`
in `t` and `u T.root ∞` for `a` in `r`; and the points are neck data there. -/
theorem IsNeckData.addRoot_of_parent_eq_some {t r : Type*} {n m : t → T.ι}
    {p : T.ι → ℕ → ℝ × ℝ} {z : t → ℕ → ℝ × ℝ} (h : T.IsNeckData n p z)
    (hnm : ∀ a, T.parent (n a) = some (m a)) {z' : r → ℕ → ℝ × ℝ}
    (hinj : ∀ ν, Injective (z' · ν)) (hne : ∀ a ν, z' a ν ≠ p T.root ν)
    (hp : Tendsto (p T.root) atTop (𝓝 w)) (hz' : ∀ a, Tendsto (z' a) atTop (𝓝 w))
    (w₁ : ℝ × ℝ) {p' : (T.addRoot w₁).ι → ℕ → ℝ × ℝ}
    (hp' : ∀ a, p' (T.addRootEmb w₁ a) = p a) (u : T.ι → OnePoint ℂ → X) :
    (∀ a : t ⊕ r, (T.addRoot w₁).parent
        (Sum.elim (fun a ↦ T.addRootEmb w₁ (n a)) (fun _ : r ↦ T.addRootEmb w₁ T.root) a) =
      some (Sum.elim (fun a ↦ T.addRootEmb w₁ (m a)) (fun _ ↦ (T.addRoot w₁).root) a)) ∧
    (∀ a : t ⊕ r, T.addRootSphere w₁ u
        (Sum.elim (fun a ↦ T.addRootEmb w₁ (n a)) (fun _ : r ↦ T.addRootEmb w₁ T.root) a) ∞ =
      Sum.elim (fun a ↦ u (n a) ∞) (fun _ ↦ u T.root ∞) a) ∧
    (T.addRoot w₁).IsNeckData
      (Sum.elim (fun a ↦ T.addRootEmb w₁ (n a)) fun _ : r ↦ T.addRootEmb w₁ T.root) p'
      (Sum.elim z z') := by
  refine ⟨?_, ?_, h.addRoot (fun a ha ↦ ?_) hinj hne hp hz' w₁ hp'⟩
  · rintro (a | _)
    · exact T.addRoot_parent_addRootEmb_of_parent_eq_some w₁ (hnm a)
    · exact T.addRoot_parent_addRootEmb_root w₁
  · rintro (_ | _) <;> simp
  · simpa [ha] using hnm a

end SymplecticGeometry.Floer.BubbleLevelTree

end
