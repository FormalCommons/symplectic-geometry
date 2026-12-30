/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.Levels
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.AllNeckRescalingTrees

/-!
# Trees of spheres on levels and in necks of a tree, along one subsequence

Let `T : BubbleLevelTree w₀` carry attached spheres `u`. Two finite families of trees with
attached spheres are to be placed in `T`: each `b` of `s` on a level `l b` of `T`, at the limit
`q b` of points `y b ν` where no child of `l b` is found, and each `a` of `t` in the neck above a
level `n a` of `T`, at points `z a ν` that tend, with the centres `p (n a) ν` of the level, to
`T.w (n a)`.

`BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`
does both along one subsequence. It first hangs the trees of `s` by
`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels`
(`BubbleTreeHang/Levels.lean`), which returns a tree `R` into which the levels of `T` embed by
`ιT` with their parents and bubbling points, so that the neck above `n a` in `T` is the neck
above `ιT (n a)` in `R`. It then puts the trees of `t` into the necks of `R` by
`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_spliceAllNeckTrees`
(`AllNeckRescalingTrees.lean`), applied to `ιT ∘ n` along the first subsequence, with the neck
data moved to `R` by `SymplecticGeometry.Floer.BubbleLevelTree.IsNeckData.map`. The trees of
rescaled differences of the first step are passed to the composed subsequence by
`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.comp_strictMono`, and those of the
second by `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.of_comp`. The covering of the
levels of the final tree comes from that of `exists_strictMono_isRescalingTree_graft_levels` and
`SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTrees_induction`; the trees `S b` stay full
subtrees by `SymplecticGeometry.Floer.BubbleLevelTree.IsFullSubtreeEmbedding.spliceAllNeckTrees`.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.IsLevelsAndNecks`: points of the Riemann sphere,
  read at the levels of `T`, sorted along a subsequence into those tending to `∞`, those with
  level data (`IsLevelData`, `BubbleTreeHang/LevelData.lean`) and those with neck data
  (`IsNeckData`, `AllNeckRescalingTrees.lean`).

It is kept along a reindexing that tends to `∞` (`IsLevelsAndNecks.comp`), in particular after
dropping the first terms of the subsequence (`IsLevelsAndNecks.add`).

## Main results

* `BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`:
  the trees of `s` hung on levels of `T` and those of `t` put into necks of `T`, along one
  subsequence, in one tree with attached spheres, each constant or one of `T` or of a tree of `s`
  or `t`, stable inserted levels and the same non-constant spheres; every level of that tree is
  the image of a level of `T`, of an `S b`, of an `N a`, or of a constant level of a tree of
  rescaled differences, either one hung on a level or one in a neck.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Filter Function Set Topology
open scoped OnePoint
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} {M : Type*}

section Data

variable {X : Type*} {T : BubbleLevelTree w₀} {U : T.ι → OnePoint ℂ → X}

/-- **Points sorted onto the levels and into the necks of a tree, along a subsequence.** Let `R l`
read the points of the Riemann sphere at the level `l` of `T`, and `p` be the centres of the
levels. Along `φ`, the points `y k` with values `v k` split into three disjoint parts: those
outside `s` and `t` tend to `∞`; those of `s` have level data for their readings at some levels
`l b` (`IsLevelData`); and those of `t` have neck data for their readings at the parents `m a` of
some levels `n a` (`IsNeckData`), with `v a` the value of the sphere `U (n a)` at `∞`. -/
structure IsLevelsAndNecks (T : BubbleLevelTree w₀) (U : T.ι → OnePoint ℂ → X)
    (R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (p : T.ι → ℕ → ℝ × ℝ) {κ : Type*}
    (y : κ → ℕ → OnePoint ℂ) (v : κ → X) (φ : ℕ → ℕ) (s t : Set κ) : Prop where
  disjoint : Disjoint s t
  tendsto_infty : ∀ k ∉ s, k ∉ t → Tendsto (fun ν ↦ y k (φ ν)) atTop (𝓝 ∞)
  exists_isLevelData : ∃ (l : s → T.ι) (q : s → ℝ × ℝ),
    T.IsLevelData U l (fun b ν ↦ R (l b) (φ ν) (y b (φ ν))) q fun b ↦ v b
  exists_isNeckData : ∃ n m : t → T.ι, (∀ a, T.parent (n a) = some (m a)) ∧
    (∀ a : t, v a = U (n a) ∞) ∧
    T.IsNeckData n (fun j ν ↦ p j (φ ν)) (fun a ν ↦ R (m a) (φ ν) (y a (φ ν)))

/-- The sorting of points onto levels and into necks along `φ` holds along `φ ∘ ψ` for every `ψ`
that tends to `∞`. -/
theorem IsLevelsAndNecks.comp {R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ} {p : T.ι → ℕ → ℝ × ℝ}
    {κ : Type*} {y : κ → ℕ → OnePoint ℂ} {v : κ → X} {φ : ℕ → ℕ} {s t : Set κ}
    (h : T.IsLevelsAndNecks U R p y v φ s t) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    T.IsLevelsAndNecks U R p y v (fun ν ↦ φ (ψ ν)) s t where
  disjoint := h.disjoint
  tendsto_infty k hs ht := (h.tendsto_infty k hs ht).comp hψ
  exists_isLevelData := by
    obtain ⟨l, q, hl⟩ := h.exists_isLevelData
    exact ⟨l, q, hl.comp hψ⟩
  exists_isNeckData := by
    obtain ⟨n, m, hnm, hv, hn⟩ := h.exists_isNeckData
    exact ⟨n, m, hnm, hv, hn.comp hψ⟩

/-- The sorting of points onto levels and into necks along `φ` holds after dropping the first `N`
terms of `φ`. -/
theorem IsLevelsAndNecks.add {R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ} {p : T.ι → ℕ → ℝ × ℝ}
    {κ : Type*} {y : κ → ℕ → OnePoint ℂ} {v : κ → X} {φ : ℕ → ℕ} {s t : Set κ}
    (h : T.IsLevelsAndNecks U R p y v φ s t) (N : ℕ) :
    T.IsLevelsAndNecks U R p y v (fun ν ↦ φ (ν + N)) s t :=
  h.comp (tendsto_add_atTop_nat N)

end Data

/-- **Trees of spheres hung on levels and put into necks of a tree, along one subsequence.** Let
`T` carry attached spheres `u`.

* Let each `b` of a finite type `s` come with a level `l b` of `T`, points `y b ν → q b` such
  that for each `ν` two distinct `b` on one level have distinct points, where `q b` is the
  bubbling point of no child of `l b`, and a tree `S b` with attached spheres `V b` whose root
  sphere takes at `∞` the value of `u (l b)` at `q b` (`IsLevelData`).
* Let `n : t → T.ι`, for a finite type `t`, send each `a` to the level above whose neck it
  falls; let `p j ν` be the centre of the level `j` and `z a ν` the point of `a`, read in the
  coordinates of the level above `n a`, such that for every `ν` and `j` the point `p j ν` and the
  points `z a ν` with `n a = j` are pairwise distinct, and `p (n a)` and `z a` tend to
  `T.w (n a)` (`IsNeckData`).

Then along one subsequence `φ` there are a tree `R` with spheres `U` and embeddings `ιT` of `T`
and `ιS b` of the `S b` with `IsHangEmbedding`, the next property of
`exists_strictMono_isRescalingTree_graft_levels` and its family of trees `P k` of rescaled
differences, one for each level and point `k` at which several `y b` meet, with their constant
levels in `R` through `ιP k`. In its necks above the levels `r` in the range of `ιT ∘ n`, there
are trees `Rn r` with embeddings `e r` of the centre (`none`) and of the points of the `a` with
`ιT (n a) = r`, which for `r = ιT (n a)` are trees of rescaled differences of `p (n a)` and these
points along `φ` (`IsRescalingTree`). For trees `N a` with attached spheres `W a` whose roots take
at `∞` the value of `u (n a)` at `∞`, the tree `R.spliceAllNeckTrees (ιT ∘ n) _ N`, which puts
these trees into the necks of `R` and hangs `N a` at the leaf of `a`, with the spheres of `R`, of
the `N a` and constant ones on the other levels of the `Rn`:

* has attached spheres;
* has at least two children at every inserted level of a neck;
* has at least two children at a level `x` with a constant sphere, when this holds on every
  `S b`, on every `N a` and, if `x` is the image of a level of `T`, at that level of `T`; so at
  every level other than the image of `T.root` when this holds on `T` away from its root;
* has as each of its spheres a constant map, a sphere of `T`, of some `S b` or of some `N a`;
* has as its non-constant spheres those of `T`, of the `S b` and of the `N a`, with the same maps
  (`HasSameSpheres`);
* has the sphere `u a` at the image of each level `a` of `T`;
* has each `S b` and each `N a` as a full subtree, with its spheres (`IsFullSubtreeEmbedding`);
* has the constant sphere at the value of `u k.1` at `k.2` at the image of each constant level of
  `P k`, and the constant sphere at the value of `u (n a)` at `∞` at each level that it keeps of
  the neck tree above `ιT (n a)`;
* has as each of its levels the image of a level of `T`, of a level of some `S b`, of a constant
  level of some `P k`, of a level of some neck tree outside the range of its `e`, or of a level
  of some `N a`. -/
theorem exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees {s t : Type}
    [Finite s] [Fintype t] (T : BubbleLevelTree w₀) {u : T.ι → OnePoint ℂ → M}
    (hu : T.IsAttached u) (l : s → T.ι) {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ}
    {S : s → BubbleLevelTree 0} {V : ∀ b, (S b).ι → OnePoint ℂ → M}
    (hV : ∀ b, (S b).IsAttached (V b)) (hl : T.IsLevelData u l y q fun b ↦ V b (S b).root ∞)
    (n : t → T.ι) {p : T.ι → ℕ → ℝ × ℝ} {z : t → ℕ → ℝ × ℝ}
    (hn : T.IsNeckData n p z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
      (ιT : T.ι ↪ R.ι) (ιS : ∀ b, (S b).ι ↪ R.ι), R.IsHangEmbedding U T u (range l) V ιT ιS ∧
      (∀ b, (∀ b', l b' = l b → q b' = q b → b' = b) →
        R.parent (ιS b (S b).root) = some (ιT (l b)) ∧ R.w (ιS b (S b).root) = q b) ∧
      ∃ (P : ∀ k : {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}},
          BubbleLevelTree k.val.2)
        (eP : ∀ k, {b // l b = k.val.1 ∧ q b = k.val.2} ↪ (P k).ι)
        (cP : ∀ k, (P k).ι → ℕ → ℝ × ℝ) (εP : ∀ k, (P k).ι → ℕ → ℝ)
        (ιP : ∀ k, {x // x ∉ range (eP k)} → R.ι),
        (∀ k, (P k).IsRescalingTree (fun (b : {b // l b = k.val.1 ∧ q b = k.val.2}) ν ↦ y b ν)
            k.val.2 φ (eP k) (cP k) (εP k) ∧
          R.IsConstLevelsEmbedding U (P k) (eP k) (some (ιT k.val.1))
            (u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ)) (fun b ↦ ιS b (S b).root) (ιP k)) ∧
      ∃ (Rn : (r : range (ιT ∘ n)) → BubbleLevelTree (R.w r))
        (e : (r : range (ιT ∘ n)) → Option {a // (ιT ∘ n) a = r} ↪ (Rn r).ι)
        (c : (r : range (ιT ∘ n)) → (Rn r).ι → ℕ → ℝ × ℝ)
        (ε : (r : range (ιT ∘ n)) → (Rn r).ι → ℕ → ℝ)
        (hleaf : ∀ r x k, (Rn r).parent k ≠ some (e r x)),
        (∀ a, (Rn ⟨ιT (n a), a, rfl⟩).IsRescalingTree
          (fun x ν ↦ x.elim (p (n a) ν) (z ·.val ν)) (T.w (n a)) φ (e ⟨ιT (n a), a, rfl⟩)
          (c ⟨ιT (n a), a, rfl⟩) (ε ⟨ιT (n a), a, rfl⟩)) ∧
        ∀ {w₁ : ℝ × ℝ} (N : t → BubbleLevelTree w₁) {W : (a : t) → (N a).ι → OnePoint ℂ → M},
          (∀ a, (N a).IsAttached (W a)) → (∀ a, W a (N a).root ∞ = u (n a) ∞) →
          (R.spliceAllNeckTrees (ιT ∘ n) hleaf N).IsAttached
              (replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W) ∧
            (∀ r k hk, 2 ≤ Nat.card {x //
              (R.spliceAllNeckTrees (ιT ∘ n) hleaf N).parent x =
                some (R.spliceAllNeckTreesNeck (ιT ∘ n) hleaf N r k hk)}) ∧
            ((∀ b, (S b).IsStable (V b)) → (∀ a, (N a).IsStable (W a)) →
              ∀ x, (∀ a, R.spliceAllNeckTreesInl (ιT ∘ n) hleaf N (ιT a) = x →
                (∀ z z', u a z = u a z') → 2 ≤ Nat.card {r // T.parent r = some a}) →
              (∀ z z',
                replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞)
                    W x z =
                  replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞)
                    W x z') →
              2 ≤ Nat.card {k // (R.spliceAllNeckTrees (ιT ∘ n) hleaf N).parent k = some x})
              ∧
            (∀ x : (R.spliceAllNeckTrees (ιT ∘ n) hleaf N).ι,
                (∃ m, replaceLeavesSphere
                    (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W x = fun _ ↦ m) ∨
                (∃ a, replaceLeavesSphere
                    (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W x = u a) ∨
                (∃ b j, replaceLeavesSphere
                    (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W x = V b j) ∨
                ∃ a k, replaceLeavesSphere
                    (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W x = W a k) ∧
            HasSameSpheres
              (replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W :
                (R.spliceAllNeckTrees (ιT ∘ n) hleaf N).ι → OnePoint ℂ → M)
              (Sum.elim (Sum.elim u (Sigma.uncurry V)) (Sigma.uncurry W)) ∧
            (∀ a, replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞)
              W (R.spliceAllNeckTreesInl (ιT ∘ n) hleaf N (ιT a)) = u a) ∧
            (∀ b, (R.spliceAllNeckTrees (ιT ∘ n) hleaf N).IsFullSubtreeEmbedding
              (replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W)
              (S b) (V b) ((ιS b).trans (R.spliceAllNeckTreesInlEmbedding (ιT ∘ n) hleaf N)))
              ∧
            (∀ a, (R.spliceAllNeckTrees (ιT ∘ n) hleaf N).IsFullSubtreeEmbedding
              (replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W)
              (N a) (W a) (R.spliceAllNeckTreesInrEmbedding (ιT ∘ n) hleaf N a)) ∧
            (∀ k x, replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞)
              W (R.spliceAllNeckTreesInl (ιT ∘ n) hleaf N (ιP k x)) =
                fun _ ↦ u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ)) ∧
            (∀ a x hx, replaceLeavesSphere
              (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W
                (R.spliceAllNeckTreesNeck (ιT ∘ n) hleaf N ⟨ιT (n a), a, rfl⟩ x hx) =
                fun _ ↦ u (n a) ∞) ∧
            ∀ X : (R.spliceAllNeckTrees (ιT ∘ n) hleaf N).ι,
              (∃ a, R.spliceAllNeckTreesInl (ιT ∘ n) hleaf N (ιT a) = X) ∨
              (∃ b j, R.spliceAllNeckTreesInl (ιT ∘ n) hleaf N (ιS b j) = X) ∨
              (∃ k x, R.spliceAllNeckTreesInl (ιT ∘ n) hleaf N (ιP k x) = X) ∨
              (∃ a x hx, R.spliceAllNeckTreesNeck (ιT ∘ n) hleaf N ⟨ιT (n a), a, rfl⟩ x hx = X) ∨
              ∃ a k, R.spliceAllNeckTreesInr (ιT ∘ n) hleaf N a k = X := by
  classical
  -- Hang the trees of `s` on their levels.
  obtain ⟨φ₁, hφ₁, R, U, ιT, ιS, H, h9, ⟨P, eP, cP, εP, ιP, hP, hcov⟩, hstab, hU, hsame⟩ :=
    exists_strictMono_isRescalingTree_graft_levels T hu l hV hl
  -- The centres of the necks of `T`, read on the levels of `R` along `φ₁`.
  set p' : R.ι → ℕ → ℝ × ℝ := extend ιT (fun j ν ↦ p j (φ₁ ν)) fun _ _ ↦ 0
  have hp'T (j : T.ι) : p' (ιT j) = fun ν ↦ p j (φ₁ ν) := ιT.injective.extend_apply _ _ j
  -- Put the trees of `t` into the necks of `R` above the levels `ιT (n a)`.
  obtain ⟨φ₂, hφ₂, Rn, e, c, ε, hleaf, hRn, hneck⟩ :=
    exists_strictMono_isRescalingTree_spliceAllNeckTrees R (ιT ∘ n) (p := p')
      (y := fun a ν ↦ z a (φ₁ ν)) ((hn.comp hφ₁.tendsto_atTop).map ιT.injective H.inl.w_eq hp'T)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, R, U, ιT, ιS, H, h9, P, eP, cP, εP, ιP,
    fun k ↦ ⟨(hP k).1.comp_strictMono hφ₂, (hP k).2⟩, Rn, e,
    fun r k m ↦ c r k (invFun φ₁ m), fun r k m ↦ ε r k (invFun φ₁ m), hleaf, fun a ↦ ?_,
    fun N W hW hWroot ↦ ?_⟩
  · have := hRn ⟨ιT (n a), a, rfl⟩
    rw [hp'T] at this
    rw [← H.inl.w_eq]
    exact IsRescalingTree.of_comp
      (z := fun (x : Option {b // (ιT ∘ n) b = ιT (n a)}) ν ↦ x.elim (p (n a) ν) (z ·.val ν))
      hφ₁.injective this
  · have hWroot' (a : t) : W a (N a).root ∞ = U ((ιT ∘ n) a) ∞ := by
      rw [comp_apply, H.inl.sphere_eq]
      exact hWroot a
    obtain ⟨k1, k2, k3, kU⟩ := hneck N H.isAttached hW hWroot'
    refine ⟨k1, k2, fun hS hN x hT ↦
      k3 hN x fun r hr ↦ hstab hS r fun a ha ↦ hT a (by rw [ha, hr]), fun x ↦ ?_,
      (hasSameSpheres_spliceAllNeckTrees U W).trans (hsame.sumElim .rfl), fun a ↦ ?_,
      fun b ↦ (H.inr b).spliceAllNeckTrees fun j ⟨a, ha⟩ ↦ H.inr_ne_inl b j (n a) ha.symm,
      fun a ↦ spliceAllNeckTreesInrEmbedding_def R (ιT ∘ n) hleaf N a ▸
        isFullSubtreeEmbedding_replaceLeavesInr _ W a, fun k x ↦ ?_, fun a x hx ↦ ?_,
      fun X ↦ ?_⟩
    · -- A sphere of the new tree is constant, one of `R` or one of an `N a`; and a sphere of `R`
      -- is constant, one of `T` or one of an `S b`.
      obtain h | ⟨r, h⟩ | ⟨a, k, h⟩ := kU x
      · exact .inl h
      · obtain ⟨m, h'⟩ | ⟨a, h'⟩ | ⟨b, j, h'⟩ := hU r
        exacts [.inl ⟨m, h.trans h'⟩, .inr (.inl ⟨a, h.trans h'⟩),
          .inr (.inr (.inl ⟨b, j, h.trans h'⟩))]
      · exact .inr (.inr (.inr ⟨a, k, h⟩))
    · rw [replaceLeavesSphere_spliceAllNeckTreesInl, H.inl.sphere_eq]
    · rw [replaceLeavesSphere_spliceAllNeckTreesInl, (hP k).2.sphere_eq]
    · rw [replaceLeavesSphere_spliceAllNeckTreesNeck, H.inl.sphere_eq]
    · -- A level of the new tree is a level of `R`, of a neck tree or of an `N a`; and a level of
      -- `R` is a level of `T`, of an `S b` or a constant level of a `P k`.
      induction X using spliceAllNeckTrees_induction with
      | inl r =>
        obtain ⟨a, rfl⟩ | ⟨b, j, rfl⟩ | ⟨k, x, rfl⟩ := hcov r
        exacts [.inl ⟨a, rfl⟩, .inr (.inl ⟨b, j, rfl⟩), .inr (.inr (.inl ⟨k, x, rfl⟩))]
      | neck r x hx =>
        obtain ⟨_, a, rfl⟩ := r
        exact .inr (.inr (.inr (.inl ⟨a, x, hx, rfl⟩)))
      | inr a k => exact .inr (.inr (.inr (.inr ⟨a, k, rfl⟩)))

end SymplecticGeometry.Floer.BubbleLevelTree

end
