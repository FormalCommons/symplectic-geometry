/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.LevelSources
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
non-constant spheres.

The account of where each level of the spliced tree comes from is recorded as a
`BubbleLevelTree.LevelSources` (`BubbleTreeLevelSources.lean`) by
`BubbleLevelTree.HangAndSplice.IsSplice.levelSources` (`BubbleTreeHang/LevelSources.lean`). It is
carried through the contraction by `BubbleLevelTree.LevelSources.comap`, which keeps the trees
of rescaled differences with their data, so that the theorem can still name them and say that
their constant levels go into the result injectively and with their parents. The full subtrees
pass by
`BubbleLevelTree.exists_embedding_comp_eq`. The root of the spliced tree has no more children than
the root of `T` when no tree hangs on the latter
(`BubbleLevelTree.IsHangEmbedding.natCard_parent_eq_some_eq` and
`BubbleLevelTree.natCard_spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesInl_le`), so it is
erased when its sphere is constant and the root of `T` has at most one child. The hypothesis of
`IsSplice.levelSources` that no constant level of a tree of rescaled differences is the image of a
level of `T` is `BubbleLevelTree.HangAndSplice.ιP_ne_ιT`, and the neck trees enter with their
leaves `BubbleLevelTree.HangAndSplice.neckLeaves` (both in `BubbleTreeHang/Necks.lean`).

This is the step of the proof of
`Trajectory.exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none`
(`BubblingPointTree.lean`) that involves only trees. It follows the contraction step of the proof
of `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children`
(`SphereBubbleTree/Merge.lean`).

## Main results

* `exists_isStableAttached_hasSameSpheres_of_isLevelData_isNeckData` (in the namespace
  `SymplecticGeometry.Floer.BubbleLevelTree`): trees hung on the levels and in the necks of a
  tree that is stable away from its root, with the root contracted when it is not stable, and
  where each level of the result comes from.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Function Set
open Complex (equivRealProdCLM)
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace BubbleLevelTree

variable {w₀ : ℝ × ℝ} {M : Type*}

open Classical in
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
spheres are those of `T`, of the `S b` and of the `N a`, with the same maps (`HasSameSpheres`).

Moreover, along a subsequence `φ`, each level of `R` comes from one of the given trees or from a
tree of rescaled differences:

* the levels of a set `D` of levels of `T` embed into `R` by `ιT` with their spheres, and a
  level outside `D` is the root of `T`, whose sphere is then constant; and the root of `T` is
  outside `D` when its sphere is constant, it has at most one child, and no `l b` is the root;
* each `S b` and each `N a` is a full subtree of `R` with its spheres
  (`IsFullSubtreeEmbedding`);
* for each level and point `k` at which several `y b` meet, there is a tree `P k` of rescaled
  differences of these `y b` along `φ` (`IsRescalingTree`), whose levels other than its leaves
  go into `R` by `ιP k` with the constant sphere at the value of `u k.1` at `k.2`;
* for each `a` of `t` there is a tree `Rn a`, whose root point `wn a` is the point `T.w (n a)`
  of `n a`, of rescaled differences along `φ` of the centre `p (n a)` and the points `z a'` with
  `n a' = n a`, whose levels other than its leaves go into
  `R` by `ιR a` with the constant sphere at the value of `u (n a)` at `∞`;
* every level of `R` is in the image of `ιT`, of some `ιS b`, of some `ιN a`, of some `ιP k`
  or of some `ιR a`;
* the maps `ιP k` and `ιR a` are injective and keep parents (`IsConstLevelsMap`): the root of
  `P k` goes to a child of the image of the level `k.1` when that level is in `D`, and to the
  root of `R` otherwise, and the root of `Rn a` likewise below the image of the parent of `n a`;
  and the image of a level of `P k` or of `Rn a` other than the root of `R` has the bubbling
  point of that level. -/
theorem exists_isStableAttached_hasSameSpheres_of_isLevelData_isNeckData {s t : Type} [Finite s]
    [Finite t] (T : BubbleLevelTree w₀) {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u)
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
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (D : Set T.ι) (ιT : D ↪ R.ι) (ιS : ∀ b, (S b).ι ↪ R.ι) (ιN : ∀ a, (N a).ι ↪ R.ι)
        (P : ∀ k : {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}},
          BubbleLevelTree k.val.2)
        (eP : ∀ k, {b // l b = k.val.1 ∧ q b = k.val.2} ↪ (P k).ι)
        (cP : ∀ k, (P k).ι → ℕ → ℝ × ℝ) (εP : ∀ k, (P k).ι → ℕ → ℝ)
        (ιP : ∀ k, {x // x ∉ range (eP k)} → R.ι)
        (wn : t → ℝ × ℝ) (Rn : ∀ a, BubbleLevelTree (wn a))
        (en : ∀ a, Option {a' // n a' = n a} ↪ (Rn a).ι)
        (cn : ∀ a, (Rn a).ι → ℕ → ℝ × ℝ) (εn : ∀ a, (Rn a).ι → ℕ → ℝ)
        (ιR : ∀ a, {x // x ∉ range (en a)} → R.ι),
        (∀ a, a ∉ D → a = T.root ∧ ∀ z z', u a z = u a z') ∧
        ((∀ z z', u T.root z = u T.root z') → Nat.card {c // T.parent c = some T.root} ≤ 1 →
          (∀ b, l b ≠ T.root) → T.root ∉ D) ∧
        (∀ a, U (ιT a) = u a) ∧
        (∀ b, R.IsFullSubtreeEmbedding U (S b) (V b) (ιS b)) ∧
        (∀ a, R.IsFullSubtreeEmbedding U (N a) (W a) (ιN a)) ∧
        (∀ k, (P k).IsRescalingTree (fun (b : {b // l b = k.val.1 ∧ q b = k.val.2}) ν ↦ y b ν)
            k.val.2 φ (eP k) (cP k) (εP k) ∧
          ∀ x, U (ιP k x) = fun _ ↦ u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ)) ∧
        (∀ a, wn a = T.w (n a)) ∧
        (∀ a, (Rn a).IsRescalingTree (fun x ν ↦ x.elim (p (n a) ν) (z ·.val ν)) (T.w (n a)) φ
            (en a) (cn a) (εn a) ∧
          ∀ x, U (ιR a x) = fun _ ↦ u (n a) ∞) ∧
        (∀ X, (∃ a, ιT a = X) ∨ (∃ b j, ιS b j = X) ∨ (∃ a k, ιN a k = X) ∨
          (∃ k x, ιP k x = X) ∨ ∃ a x, ιR a x = X) ∧
        (∀ k, R.IsConstLevelsMap U (P k) (eP k)
            (if h : k.val.1 ∈ D then some (ιT ⟨k.val.1, h⟩) else none)
            (u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ)) (ιP k)) ∧
        (∀ k x, R.parent (ιP k x) ≠ none → R.w (ιP k x) = (P k).w x.val) ∧
        (∀ a c, T.parent (n a) = some c → R.IsConstLevelsMap U (Rn a) (en a)
            (if h : c ∈ D then some (ιT ⟨c, h⟩) else none) (u (n a) ∞) (ιR a)) ∧
        ∀ a x, R.parent (ιR a x) ≠ none → R.w (ιR a x) = (Rn a).w x.val := by
  classical
  have := Fintype.ofFinite t
  obtain ⟨C, hC⟩ :=
    exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees T hu l hV hl n hn
  have K := hC N (fun a ↦ (hN a).isAttached) fun a ↦ (hN a).apply_root_infty
  have hH := C.isHangEmbedding
  -- No level of a neck is the root of `T`, so the root of the new tree is that of `C.R`.
  have hroot := hH.inl.spliceAllNeckTrees_root_of_forall_ne hnr C.hleaf N
  -- Every level of the new tree but its root is stable.
  have hstab' : ∀ X, X ≠ (C.R.spliceAllNeckTrees (C.ιT ∘ n) C.hleaf N).root →
      (∀ z z',
        replaceLeavesSphere (spliceNecksSphere C.U fun (r : range (C.ιT ∘ n)) _ _ ↦ C.U r ∞) W
            X z =
          replaceLeavesSphere (spliceNecksSphere C.U fun (r : range (C.ιT ∘ n)) _ _ ↦ C.U r ∞) W
            X z') →
      2 ≤ Nat.card {k // (C.R.spliceAllNeckTrees (C.ιT ∘ n) C.hleaf N).parent k = Option.some X} :=
    fun X hX ↦ K.two_le_natCard hVS (fun a ↦ (hN a).isStable) X fun c hc ↦
      hstab c fun h ↦ hX (by rw [hroot, ← hc, h])
  -- Only the image of the root of `T` is the root of the new tree.
  have hinl (r : C.R.ι) (hr : r ≠ C.ιT T.root) :
      C.R.spliceAllNeckTreesInl (C.ιT ∘ n) C.hleaf N r ≠
        (C.R.spliceAllNeckTrees (C.ιT ∘ n) C.hleaf N).root :=
    spliceAllNeckTreesInl_ne_root (hH.root_eq ▸ hr)
  -- Where each level of the new tree comes from, with the neck trees at the parents of the `n a`.
  choose m hm using fun a ↦ Option.ne_none_iff_exists'.1 fun h ↦
    hnr a ((T.parent_eq_none_iff _).1 h)
  let C₀ := K.levelSources (C.ιP_ne_ιT hl) hm
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨R', g, hg, hA, hA', hpar, -, hw, hatt, hr, hS, hss⟩ :=
    exists_root_contraction _ K.isAttached hstab' (.inl ⟨_, hinl _ fun h ↦ ha₀ (C.ιT.injective h)⟩)
  -- The full subtrees `S b` and `N a` pass to the contraction.
  choose ιS' hιS' hS' using fun b ↦ exists_embedding_comp_eq hg hA hpar hw
    (K.isFullSubtreeEmbedding_S b)
    (by
      rw [Embedding.trans_apply, spliceAllNeckTreesInlEmbedding_apply]
      exact hinl _ (hH.inr_ne_inl b _ T.root))
  choose ιN' hιN' hN' using fun a ↦ exists_embedding_comp_eq hg hA hpar hw
    (K.isFullSubtreeEmbedding_N a)
    (by
      rw [hroot, spliceAllNeckTreesInrEmbedding_apply]
      exact ne_comm.1 (spliceAllNeckTreesInl_ne_spliceAllNeckTreesInr _ _ _ _ _ _ _))
  -- The account of the levels passes to the contraction.
  let C' := C₀.comap hg hA hpar hw (C₀.parent_ιP_ne_none fun _ ↦ mem_univ _)
    (ι' := fun | .inl b => ιS' b | .inr a => ιN' a) fun | .inl b => hιS' b | .inr a => hιN' a
  refine ⟨R', _, ⟨hatt, by rw [hr, hroot, K.sphere_inl_ιT], hS⟩,
    fun X ↦ K.exists_sphere_eq (g X), hss.trans K.hasSameSpheres, C.φ, C.strictMono_φ,
    C'.D, C'.ιT, ιS', ιN', C.P, C.eP, C.cP, C.εP, fun k ↦ C'.ιP (.inl k), _,
    fun a ↦ C.Rn ⟨C.ιT (n a), a, rfl⟩, C.neckLeaves, fun a ↦ C.cn ⟨C.ιT (n a), a, rfl⟩,
    fun a ↦ C.εn ⟨C.ιT (n a), a, rfl⟩, fun a ↦ C'.ιP (.inr a), fun a ha ↦ ?_,
    fun hc hle hlr hD ↦ ?_, C'.sphere_ιT, hS', hN',
    fun k ↦ ⟨C.isRescalingTree_P k, (C'.isConstLevelsMap (.inl k)).sphere_eq⟩,
    fun a ↦ hH.inl.w_eq (n a),
    fun a ↦ ⟨C.isRescalingTree_neckLeaves a, (C'.isConstLevelsMap (.inr a)).sphere_eq⟩,
    fun X ↦ ?_, fun k ↦ C'.isConstLevelsMap (.inl k), fun k ↦ C'.w_eq (.inl k),
    fun a c hc ↦ ?_, fun a ↦ C'.w_eq (.inr a)⟩
  · -- A level of `T` whose image is lost is the root, which was contracted with its constant
    -- sphere.
    have hcf := C₀.ιT_notMem_range_of_notMem_comap_D (mem_univ a) ha
    rw [HangAndSplice.IsSplice.levelSources_ιT] at hcf
    have ha' : a = T.root := by_contra fun ha' ↦ hcf (hA _ (hinl _ fun e ↦ ha' (C.ιT.injective e)))
    subst ha'
    refine ⟨rfl, fun z z' ↦ by_contra fun hc ↦ hcf ?_⟩
    rw [← hroot]
    refine hA'.2 fun hc' ↦ (hc ?_).elim
    simpa only [hroot, K.sphere_inl_ιT] using hc' z z'
  · -- The root of the new tree has at most one child, like the root of `T`, so a constant sphere
    -- on it is contracted.
    obtain ⟨_, hD'⟩ := (C₀.mem_comap_D _ _ _ _ _ _).1 hD
    rw [HangAndSplice.IsSplice.levelSources_ιT] at hD'
    have h2 := hA'.1 (by rw [hroot]; exact hD') fun z z' ↦ by
      rw [hroot, K.sphere_inl_ιT]; exact hc z z'
    rw [hroot] at h2
    have : Nat.card {x // (C.R.spliceAllNeckTrees (C.ιT ∘ n) C.hleaf N).parent x =
        some (C.R.spliceAllNeckTreesInl (C.ιT ∘ n) C.hleaf N (C.ιT T.root))} ≤ 1 :=
      ((natCard_spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesInl_le _).trans
        (hH.natCard_parent_eq_some_eq fun ⟨b, hb⟩ ↦ hlr b hb).le).trans hle
    omega
  · obtain ⟨c, h⟩ | ⟨b | a, j, h⟩ | ⟨k | a, x, h⟩ := C'.exists_eq X
    exacts [.inl ⟨c, h⟩, .inr (.inl ⟨b, j, h⟩), .inr (.inr (.inl ⟨a, j, h⟩)),
      .inr (.inr (.inr (.inl ⟨k, x, h⟩))), .inr (.inr (.inr (.inr ⟨a, x, h⟩)))]
  · obtain rfl : m a = c := Option.some_injective _ ((hm a).symm.trans hc)
    exact C'.isConstLevelsMap (.inr a)

end BubbleLevelTree

end SymplecticGeometry.Floer

end
