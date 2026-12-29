/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.Necks
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeStable
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeContraction

/-!
# Trees hung on the levels and in the necks of a tree, with an unstable root contracted

Let `T : BubbleLevelTree w₀` carry attached spheres, with every level other than its root stable:
a level with a constant sphere has at least two children. Trees of attached spheres are hung on
the levels of `T` and put into the necks above levels other than the root, by
`BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`
(`BubbleTreeHang/Necks.lean`). Every level of the result but its root is then stable. When the
root is not, it is erased by `BubbleLevelTree.exists_root_contraction`
(`BubbleTreeContraction.lean`), which keeps the value of the root sphere at `∞` and the
non-constant spheres. The sums over the spheres of functions that vanish on constant maps follow
from the non-constant spheres (`SymplecticGeometry.Floer.HasSameSpheres.hasSphereSum`).

This is the step of the proof of
`Trajectory.exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none`
(`BubblingPointTree.lean`) that involves only trees. It follows the contraction step of the proof
of `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children`
(`SphereBubbleTree/Merge.lean`).

## Main results

* `BubbleLevelTree.exists_isStableAttached_sum_eq_of_isLevelData_isNeckData` (in the namespace
  `SymplecticGeometry.Floer`): trees hung on the levels and in the necks of a tree that is stable
  away from its root, with the root contracted when it is not stable.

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
whose spheres is constant, a sphere of `T`, of some `S b` or of some `N a`, whose non-constant
spheres are those of `T`, of the `S b` and of the `N a`, with the same maps (`HasSameSpheres`), and
over whose spheres a function `f` that vanishes on constant maps adds up to its sum over the
spheres of `T`, of the `S b` and of the `N a`. -/
theorem exists_isStableAttached_sum_eq_of_isLevelData_isNeckData {s t : Type} [Fintype s]
    [Fintype t] (T : BubbleLevelTree w₀) {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u)
    (hstab : ∀ a, a ≠ T.root → (∀ z z', u a z = u a z') →
      2 ≤ Nat.card {c // T.parent c = Option.some a})
    (hne : ∃ a, a ≠ T.root) (l : s → T.ι) {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ}
    {S : s → BubbleLevelTree 0} {V : ∀ b, (S b).ι → OnePoint ℂ → M}
    (hV : ∀ b, (S b).IsAttached (V b)) (hl : T.IsLevelData u l y q fun b ↦ V b (S b).root ∞)
    (hVS : ∀ b, (S b).IsStable (V b))
    (n : t → T.ι) {p : T.ι → ℕ → ℝ × ℝ} {z : t → ℕ → ℝ × ℝ} (hn : T.IsNeckData n p z)
    (hnr : ∀ a, n a ≠ T.root) {w₁ : ℝ × ℝ} {N : t → BubbleLevelTree w₁}
    {W : ∀ a, (N a).ι → OnePoint ℂ → M}
    (hN : ∀ a, (N a).IsStableAttached (W a) (u (n a) ∞)) :
    ∃ (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M), R.IsStableAttached U (u T.root ∞) ∧
      (∀ X, (∃ m, U X = fun _ ↦ m) ∨ (∃ a, U X = u a) ∨ (∃ b j, U X = V b j) ∨
        ∃ a k, U X = W a k) ∧
      HasSameSpheres U (Sum.elim (Sum.elim u (Sigma.uncurry V)) (Sigma.uncurry W)) ∧
      HasSphereSum U fun f ↦ ∑ a, f (u a) + ∑ b, ∑ j, f (V b j) + ∑ a, ∑ k, f (W a k) := by
  classical
  have hW a := (hN a).isAttached
  have hWS a := (hN a).isStable
  obtain ⟨-, -, R, U, ιT, ιS, hH, -, -, Rn, en, cn, εn, hleaf, -, hneck⟩ :=
    exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees T hu l hV hl n hn
  obtain ⟨k1, -, k3, kU, k5⟩ := hneck N hW fun a ↦ (hN a).apply_root_infty
  -- No level of a neck is the root of `T`, so the root of the new tree is that of `R`.
  have hroot := hH.inl.spliceAllNeckTrees_root_of_forall_ne hnr hleaf N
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
  obtain ⟨R', g, -, -, -, -, -, -, hA, hr, hS, hss⟩ := exists_root_contraction _ k1 hstab'
    (.inl ⟨_, fun h ↦ ha₀ (ιT.injective
      (spliceAllNeckTreesInl_injective _ _ _ _ (h.trans hroot)))⟩)
  have hsame := hss.trans k5
  exact ⟨R', _, ⟨hA, by rw [hr, hroot, hU], hS⟩, fun X ↦ kU (g X), hsame,
    hsame.hasSphereSum.trans <| hasSphereSum_iff.2 fun f _ ↦ by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma,
        Sigma.uncurry]⟩

end BubbleLevelTree

end SymplecticGeometry.Floer

end
