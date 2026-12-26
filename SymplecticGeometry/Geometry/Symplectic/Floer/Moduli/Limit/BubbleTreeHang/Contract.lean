/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.Necks
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeContraction

/-!
# Trees hung on the levels and in the necks of a tree, with an unstable root contracted

Let `T : BubbleLevelTree w₀` carry attached spheres, with every level other than its root stable:
a level with a constant sphere has at least two children. Trees of attached spheres are hung on
the levels of `T` and put into the necks above levels other than the root, by
`BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`
(`BubbleTreeHang/Necks.lean`). Every level of the result but its root is then stable. When the
root is not, it is erased by `BubbleLevelTree.exists_root_contraction`
(`BubbleTreeContraction.lean`), which keeps the value of the root sphere at `∞` and the sums over
the spheres of functions that vanish on constant maps.

This is the step of the proof of
`Trajectory.exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none`
(`BubblingPointTree.lean`) that involves only trees. It follows the contraction step of the proof
of `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children`
(`SphereBubbleTree/Merge.lean`).

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.exists_isAttached_sum_eq_of_isLevelData_isNeckData`:
  trees hung on the levels and in the necks of a tree that is stable away from its root, with the
  root contracted when it is not stable.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Function Set
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace BubbleLevelTree

variable {w₀ : ℝ × ℝ} {M : Type*}

/-- **Trees hung on the levels and in the necks of a tree, with an unstable root contracted.**
Let `T` carry attached spheres `u`, with at least two children at every level other than its root
whose sphere is constant, and with a level other than its root. Let the `b` of a finite type `s`
carry level data on `T` (`IsLevelData`) and trees `S b` of attached spheres `V b` whose root
sphere takes at `∞` the value of `u (l b)` at the limit of their points, and let the `a` of a
finite type `t` carry neck data on `T` (`IsNeckData`) above levels `n a` other than the root, and
trees `N a` of attached spheres `W a` whose root sphere takes at `∞` the value of `u (n a)` at
`∞`. Let every level of the trees `S b` and `N a` with a constant sphere have at least two
children.

Then there is a tree `R` of attached spheres `U` whose root sphere takes at `∞` the value of
`u T.root` at `∞`, with at least two children at every level whose sphere is constant, each of
whose spheres is constant, a sphere of `T`, of some `S b` or of some `N a`, and over whose spheres
a function `f` that vanishes on constant maps adds up to its sum over the spheres of `T`, of the
`S b` and of the `N a`. -/
theorem exists_isAttached_sum_eq_of_isLevelData_isNeckData {s t : Type} [Fintype s] [Fintype t]
    (T : BubbleLevelTree w₀) {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u)
    (hstab : ∀ a, a ≠ T.root → (∀ z z', u a z = u a z') →
      2 ≤ Nat.card {c // T.parent c = Option.some a})
    (hne : ∃ a, a ≠ T.root) (l : s → T.ι) {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ}
    {S : s → BubbleLevelTree 0} {V : ∀ b, (S b).ι → OnePoint ℂ → M}
    (hV : ∀ b, (S b).IsAttached (V b)) (hl : T.IsLevelData u l y q fun b ↦ V b (S b).root ∞)
    (hVS : ∀ b j, (∀ z z', V b j z = V b j z') → 2 ≤ Nat.card {r // (S b).parent r = Option.some j})
    (n : t → T.ι) {p : T.ι → ℕ → ℝ × ℝ} {z : t → ℕ → ℝ × ℝ} (hn : T.IsNeckData n p z)
    (hnr : ∀ a, n a ≠ T.root) {w₁ : ℝ × ℝ} {N : t → BubbleLevelTree w₁}
    {W : ∀ a, (N a).ι → OnePoint ℂ → M} (hW : ∀ a, (N a).IsAttached (W a))
    (hWr : ∀ a, W a (N a).root ∞ = u (n a) ∞)
    (hWS : ∀ a k, (∀ z z', W a k z = W a k z') →
      2 ≤ Nat.card {x // (N a).parent x = Option.some k}) :
    ∃ (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M), R.IsAttached U ∧
      U R.root ∞ = u T.root ∞ ∧
      (∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}) ∧
      (∀ X, (∃ m, U X = fun _ ↦ m) ∨ (∃ a, U X = u a) ∨ (∃ b j, U X = V b j) ∨
        ∃ a k, U X = W a k) ∧
      ∀ {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β), (∀ m, f (fun _ ↦ m) = 0) →
        ∑ X, f (U X) = ∑ a, f (u a) + ∑ b, ∑ j, f (V b j) + ∑ a, ∑ k, f (W a k) := by
  classical
  obtain ⟨-, -, R, U, ιT, ιS, hH, -, -, Rn, en, cn, εn, hleaf, -, hneck⟩ :=
    exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees T hu l hV hl n hn
  obtain ⟨k1, -, k3, kU, k4⟩ := hneck N hW hWr
  -- No level of a neck is the root of `T`, so the root of the new tree is that of `R`.
  have hroot : (R.spliceAllNeckTrees (ιT ∘ n) hleaf N).root =
      R.spliceAllNeckTreesInl (ιT ∘ n) hleaf N (ιT T.root) := by
    refine (spliceAllNeckTrees_root_of_notMem fun ⟨a, ha⟩ ↦ hnr a ?_).trans (by rw [hH.root_eq])
    rw [hH.root_eq, comp_apply] at ha
    exact ιT.injective ha
  have hU (a : T.ι) : replaceLeavesSphere
      (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W
      (R.spliceAllNeckTreesInl (ιT ∘ n) hleaf N (ιT a)) = u a := by
    rw [replaceLeavesSphere_spliceAllNeckTreesInl, hH.inl.sphere_eq]
  -- Every level of the new tree but its root is stable.
  have hstab' : ∀ X, X ≠ (R.spliceAllNeckTrees (ιT ∘ n) hleaf N).root →
      (∀ z z', replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W
          X z =
        replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W X z') →
      2 ≤ Nat.card {k // (R.spliceAllNeckTrees (ιT ∘ n) hleaf N).parent k = Option.some X} :=
    fun X hX ↦ k3 hVS hWS X fun c hc ↦ hstab c fun h ↦ hX (by rw [hroot, ← hc, h])
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨R', g, -, -, -, -, -, -, hA, hr, hS, hsum⟩ := exists_root_contraction _ k1 hstab'
    (.inl ⟨_, fun h ↦ ha₀ (ιT.injective
      (spliceAllNeckTreesInl_injective _ _ _ _ (h.trans hroot)))⟩)
  exact ⟨R', _, hA, by rw [hr, hroot, hU], hS, fun X ↦ kU (g X),
    fun f hf ↦ by rw [hsum f hf, k4 f hf]⟩

end BubbleLevelTree

end SymplecticGeometry.Floer

end
