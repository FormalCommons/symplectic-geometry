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
non-constant spheres. Every level of the spliced tree other than its root survives the
contraction, so the account of where each level comes from that
`BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees` gives passes
to the result; the full subtrees pass by `BubbleLevelTree.exists_embedding_comp_eq`. The root
of the spliced tree has no more children than the root of `T` when no tree hangs on the latter
(`BubbleLevelTree.IsHangEmbedding.natCard_parent_eq_some_eq` and
`BubbleLevelTree.natCard_spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesInl_le`), so it is
erased when its sphere is constant and the root of `T` has at most one child.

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
  or of some `ιR a`. -/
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
        ∀ X, (∃ a, ιT a = X) ∨ (∃ b j, ιS b j = X) ∨ (∃ a k, ιN a k = X) ∨
          (∃ k x, ιP k x = X) ∨ ∃ a x, ιR a x = X := by
  classical
  have := Fintype.ofFinite t
  have hW a := (hN a).isAttached
  have hWS a := (hN a).isStable
  obtain ⟨C, hC⟩ :=
    exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees T hu l hV hl n hn
  have K := hC N hW fun a ↦ (hN a).apply_root_infty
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
    fun X hX ↦ K.two_le_natCard hVS hWS X fun c hc ↦ hstab c fun h ↦ hX (by rw [hroot, ← hc, h])
  -- Only the image of the root of `T` is the root of the new tree.
  have hinl (r : C.R.ι) (hr : r ≠ C.ιT T.root) :
      C.R.spliceAllNeckTreesInl (C.ιT ∘ n) C.hleaf N r ≠
        (C.R.spliceAllNeckTrees (C.ιT ∘ n) C.hleaf N).root :=
    spliceAllNeckTreesInl_ne_root (hH.root_eq ▸ hr)
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨R', g, hg, hA, hA', hpar, -, hw, hatt, hr, hS, hss⟩ :=
    exists_root_contraction _ K.isAttached hstab' (.inl ⟨_, hinl _ fun h ↦ ha₀ (C.ιT.injective h)⟩)
  -- The levels of `T` whose image survives the contraction, and where they go.
  choose fT hfT using
    fun a : {a // C.R.spliceAllNeckTreesInl (C.ιT ∘ n) C.hleaf N (C.ιT a) ∈ range g} ↦
      mem_range.1 a.property
  have hfT' : Injective fT := fun a a' h ↦ Subtype.ext (C.ιT.injective
    (spliceAllNeckTreesInl_injective _ _ _ _ (by rw [← hfT, ← hfT, h])))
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
  simp only [Embedding.trans_apply, spliceAllNeckTreesInlEmbedding_apply,
    spliceAllNeckTreesInrEmbedding_apply] at hιS' hιN'
  -- The constant levels of the trees `C.P k` have a parent in `C.R`, so they are not its root.
  have hPr (k) (x : {x // x ∉ range (C.eP k)}) : C.ιP k x ≠ C.ιT T.root := fun h ↦
    (C.isConstLevelsEmbedding_P k).parent_ne_none (C.isRescalingTree_P k).parent_ne_some_apply x
      (by rw [h, ← hH.root_eq, parent_root])
  choose ιP' hιP' using fun k x ↦ mem_range.1 (hA _ (hinl _ (hPr k x)))
  -- The neck trees, indexed by the points of `t`.
  let σ (a : t) : Option {a' // n a' = n a} ≃ Option {a' // (C.ιT ∘ n) a' = C.ιT (n a)} :=
    Equiv.optionCongr (Equiv.subtypeEquivRight fun _ ↦ C.ιT.injective.eq_iff.symm)
  have hσ (a : t) : range ((σ a).toEmbedding.trans (C.en ⟨C.ιT (n a), a, rfl⟩)) =
      range (C.en ⟨C.ιT (n a), a, rfl⟩) :=
    (σ a).surjective.range_comp _
  choose ιR' hιR' using fun a (x : {x // x ∉ range ((σ a).toEmbedding.trans
      (C.en ⟨C.ιT (n a), a, rfl⟩))}) ↦
    mem_range.1 (hA (C.R.spliceAllNeckTreesNeck (C.ιT ∘ n) C.hleaf N
        ⟨C.ιT (n a), a, rfl⟩ x.val (hσ a ▸ x.property))
      (by
        rw [hroot]
        exact ne_comm.1 (spliceAllNeckTreesInl_ne_spliceAllNeckTreesNeck _ _ _ _ _ _ _ _)))
  refine ⟨R', _, ⟨hatt, by rw [hr, hroot, K.sphere_inl_ιT], hS⟩,
    fun X ↦ K.exists_sphere_eq (g X), hss.trans K.hasSameSpheres, C.φ, C.strictMono_φ,
    {a | C.R.spliceAllNeckTreesInl (C.ιT ∘ n) C.hleaf N (C.ιT a) ∈ range g},
    ⟨fT, hfT'⟩, ιS', ιN', C.P, C.eP, C.cP, C.εP, ιP', _, fun a ↦ C.Rn ⟨C.ιT (n a), a, rfl⟩,
    fun a ↦ (σ a).toEmbedding.trans
      (C.en ⟨C.ιT (n a), a, rfl⟩), fun a ↦ C.cn ⟨C.ιT (n a), a, rfl⟩,
    fun a ↦ C.εn ⟨C.ιT (n a), a, rfl⟩, ιR', fun a ha ↦ ?_, fun hc hle hlr hD ↦ ?_, fun a ↦ ?_,
    hS', hN',
    fun k ↦ ⟨C.isRescalingTree_P k, fun x ↦ by simp only [hιP', K.sphere_inl_ιP]⟩,
    fun a ↦ hH.inl.w_eq (n a), fun a ↦ ⟨?_, fun x ↦ ?_⟩, fun X ↦ ?_⟩
  · -- A level of `T` whose image is lost is the root, which was contracted with its constant
    -- sphere.
    have ha' : a = T.root := by_contra fun ha' ↦ ha (hA _ (hinl _ fun e ↦ ha' (C.ιT.injective e)))
    subst ha'
    refine ⟨rfl, fun z z' ↦ by_contra fun hc ↦ ha ?_⟩
    rw [mem_ofPred_eq, ← hroot]
    refine hA'.2 fun hc' ↦ (hc ?_).elim
    simpa only [hroot, K.sphere_inl_ιT] using hc' z z'
  · -- The root of the new tree has at most one child, like the root of `T`, so a constant sphere
    -- on it is contracted.
    have h2 := hA'.1 (by rw [hroot]; exact hD) fun z z' ↦ by
      rw [hroot, K.sphere_inl_ιT]; exact hc z z'
    rw [hroot] at h2
    have : Nat.card {x // (C.R.spliceAllNeckTrees (C.ιT ∘ n) C.hleaf N).parent x =
        some (C.R.spliceAllNeckTreesInl (C.ιT ∘ n) C.hleaf N (C.ιT T.root))} ≤ 1 :=
      ((natCard_spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesInl_le _).trans
        (hH.natCard_parent_eq_some_eq fun ⟨b, hb⟩ ↦ hlr b hb).le).trans hle
    omega
  · simp only [Embedding.coeFn_mk, hfT, K.sphere_inl_ιT]
  · have := (C.isRescalingTree_Rn a).comp_equiv (σ a)
    convert this using 2 with x
    cases x <;> simp [σ]
  · simp only [hιR', K.sphere_neck]
  · obtain ⟨a, h⟩ | ⟨b, j, h⟩ | ⟨k, x, h⟩ | ⟨a, x, hx, h⟩ | ⟨a, k, h⟩ := K.exists_eq (g X)
    · exact .inl ⟨⟨a, X, h.symm⟩, hg ((hfT _).trans h)⟩
    · exact .inr (.inl ⟨b, j, hg ((hιS' b j).trans h)⟩)
    · exact .inr (.inr (.inr (.inl ⟨k, x, hg ((hιP' k x).trans h)⟩)))
    · exact .inr (.inr (.inr (.inr ⟨a, ⟨x, hσ a ▸ hx⟩, hg ((hιR' a _).trans h)⟩)))
    · exact .inr (.inr (.inl ⟨a, k, hg ((hιN' a k).trans h)⟩))

end BubbleLevelTree

end SymplecticGeometry.Floer

end
