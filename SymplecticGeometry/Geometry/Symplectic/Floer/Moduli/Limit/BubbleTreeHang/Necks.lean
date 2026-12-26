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
(`AllNeckRescalingTrees.lean`), applied to `ιT ∘ n` along the first subsequence. The trees of
rescaled differences of the first step are passed to the composed subsequence by
`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.comp_strictMono`, and those of the
second by `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.of_comp`.

## Main definitions

In the namespace `SymplecticGeometry.Floer.BubbleLevelTree`:

* `IsLevelData`: the data of points on levels of `T` that the theorem takes for the trees of `s`;
* `IsNeckData`: the data of points in necks of `T` that it takes for the trees of `t`;
* `IsLevelsAndNecks`: points of the Riemann sphere, read at the levels of `T`, sorted along a
  subsequence into those tending to `∞`, those with level data and those with neck data.

Each is kept along a reindexing that tends to `∞` (`IsLevelData.comp`, `IsNeckData.comp`,
`IsLevelsAndNecks.comp`), in particular after dropping the first terms of the subsequence
(`IsLevelsAndNecks.add`).

## Main results

* `BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`:
  the trees of `s` hung on levels of `T` and those of `t` put into necks of `T`, along one
  subsequence, in one tree with attached spheres, stable inserted levels and the sum of the
  energies.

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

/-- **Points on levels of a tree.** Each `b` of `s` lies on the level `l b` of `T`: for each `ν`,
two distinct `b` on one level have distinct points `y b ν`; the points `y b ν` tend to `q b`, which
is the bubbling point of no child of `l b`; and `v b` is the value of the sphere `U (l b)` at
`q b`. -/
structure IsLevelData (T : BubbleLevelTree w₀) (U : T.ι → OnePoint ℂ → X) {s : Type*}
    (l : s → T.ι) (y : s → ℕ → ℝ × ℝ) (q : s → ℝ × ℝ) (v : s → X) : Prop where
  injective : ∀ ν b b', l b = l b' → y b ν = y b' ν → b = b'
  tendsto : ∀ b, Tendsto (y b) atTop (𝓝 (q b))
  w_ne : ∀ b j, T.parent j = some (l b) → T.w j ≠ q b
  value : ∀ b, v b = U (l b) (equivRealProdCLM.symm (q b) : ℂ)

/-- **Points in necks of a tree.** Each `a` of `t` lies in the neck above the level `n a` of `T`:
for every level `j` and every `ν`, the centre `p j ν` and the points `z a ν` with `n a = j` are
pairwise distinct; the centres `p (n a)` and the points `z a` tend to `T.w (n a)`; and `v a` is the
value of the sphere `U (n a)` at `∞`. -/
structure IsNeckData (T : BubbleLevelTree w₀) (U : T.ι → OnePoint ℂ → X) {t : Type*}
    (n : t → T.ι) (p : T.ι → ℕ → ℝ × ℝ) (z : t → ℕ → ℝ × ℝ) (v : t → X) : Prop where
  injective : ∀ j ν, Injective fun x : Option {a // n a = j} ↦ x.elim (p j ν) (z · ν)
  tendsto_centre : ∀ a, Tendsto (p (n a)) atTop (𝓝 (T.w (n a)))
  tendsto : ∀ a, Tendsto (z a) atTop (𝓝 (T.w (n a)))
  value : ∀ a, v a = U (n a) ∞

/-- Level data stay level data along a reindexing `ψ` that tends to `∞`. -/
theorem IsLevelData.comp {s : Type*} {l : s → T.ι} {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ}
    {v : s → X} (h : T.IsLevelData U l y q v) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    T.IsLevelData U l (fun b ν ↦ y b (ψ ν)) q v where
  injective ν := h.injective (ψ ν)
  tendsto b := (h.tendsto b).comp hψ
  w_ne := h.w_ne
  value := h.value

/-- Neck data stay neck data along a reindexing `ψ` that tends to `∞`. -/
theorem IsNeckData.comp {t : Type*} {n : t → T.ι} {p : T.ι → ℕ → ℝ × ℝ} {z : t → ℕ → ℝ × ℝ}
    {v : t → X} (h : T.IsNeckData U n p z v) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    T.IsNeckData U n (fun j ν ↦ p j (ψ ν)) (fun a ν ↦ z a (ψ ν)) v where
  injective j ν := h.injective j (ψ ν)
  tendsto_centre a := (h.tendsto_centre a).comp hψ
  tendsto a := (h.tendsto a).comp hψ
  value := h.value

/-- **Points sorted onto the levels and into the necks of a tree, along a subsequence.** Let `R l`
read the points of the Riemann sphere at the level `l` of `T`, and `p` be the centres of the
levels. Along `φ`, the points `y k` with values `v k` split into three disjoint parts: those
outside `s` and `t` tend to `∞`; those of `s` have level data for their readings at some levels
`l b` (`IsLevelData`); and those of `t` have neck data for their readings at the parents `m a` of
some levels `n a` (`IsNeckData`). -/
structure IsLevelsAndNecks (T : BubbleLevelTree w₀) (U : T.ι → OnePoint ℂ → X)
    (R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (p : T.ι → ℕ → ℝ × ℝ) {κ : Type*}
    (y : κ → ℕ → OnePoint ℂ) (v : κ → X) (φ : ℕ → ℕ) (s t : Set κ) : Prop where
  disjoint : Disjoint s t
  tendsto_infty : ∀ k ∉ s, k ∉ t → Tendsto (fun ν ↦ y k (φ ν)) atTop (𝓝 ∞)
  exists_isLevelData : ∃ (l : s → T.ι) (q : s → ℝ × ℝ),
    T.IsLevelData U l (fun b ν ↦ R (l b) (φ ν) (y b (φ ν))) q fun b ↦ v b
  exists_isNeckData : ∃ n m : t → T.ι, (∀ a, T.parent (n a) = some (m a)) ∧
    T.IsNeckData U n (fun j ν ↦ p j (φ ν)) (fun a ν ↦ R (m a) (φ ν) (y a (φ ν))) fun a ↦ v a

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
    obtain ⟨n, m, hnm, hn⟩ := h.exists_isNeckData
    exact ⟨n, m, hnm, hn.comp hψ⟩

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
and `ιS b` of the `S b` with every property of
`exists_strictMono_isRescalingTree_graft_levels` but the last two, and in its necks above the
levels `r` in the range of `ιT ∘ n`, trees `Rn r` with embeddings `e r` of the centre (`none`)
and of the points of the `a` with `ιT (n a) = r`, which for `r = ιT (n a)` are trees of rescaled
differences of `p (n a)` and these points along `φ` (`IsRescalingTree`). For trees `N a`
with attached spheres `W a` whose roots take at `∞` the value of `u (n a)` at `∞`, the tree
`R.spliceAllNeckTrees (ιT ∘ n) _ N`, which puts these trees into the necks of `R` and hangs
`N a` at the leaf of `a`, with the spheres of `R`, of the `N a` and constant ones on the other
levels of the `Rn`:

* has attached spheres;
* has at least two children at every inserted level of a neck;
* has at least two children at a level `x` with a constant sphere, when this holds on every
  `S b`, on every `N a` and, if `x` is the image of a level of `T`, at that level of `T`; so at
  every level other than the image of `T.root` when this holds on `T` away from its root;
* has as the sum over its spheres of a function `f` that vanishes on constant maps the sum over
  the spheres of `T` plus the sums over the spheres of the `S b` and of the `N a`.

That `R` and every `N a` are subtrees of the final tree, with their spheres, is the API of
`spliceAllNeckTrees`, as in `exists_strictMono_isRescalingTree_spliceAllNeckTrees`. -/
theorem exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees {s t : Type}
    [Fintype s] [Fintype t] (T : BubbleLevelTree w₀) {u : T.ι → OnePoint ℂ → M}
    (hu : T.IsAttached u) (l : s → T.ι) {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ}
    {S : s → BubbleLevelTree 0} {V : ∀ b, (S b).ι → OnePoint ℂ → M}
    (hV : ∀ b, (S b).IsAttached (V b)) (hl : T.IsLevelData u l y q fun b ↦ V b (S b).root ∞)
    (n : t → T.ι) {p : T.ι → ℕ → ℝ × ℝ} {z : t → ℕ → ℝ × ℝ}
    (hn : T.IsNeckData u n p z fun a ↦ u (n a) ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
      (ιT : T.ι ↪ R.ι) (ιS : ∀ b, (S b).ι ↪ R.ι),
      R.root = ιT T.root ∧ (∀ a, R.parent (ιT a) = (T.parent a).map ιT) ∧
      (∀ a, R.w (ιT a) = T.w a) ∧ (∀ a, U (ιT a) = u a) ∧
      (∀ r a, R.parent r = some (ιT a) → (∀ b, l b ≠ a) → ∃ j, r = ιT j ∧ T.parent j = some a) ∧
      (∀ b j j', (S b).parent j = some j' → R.parent (ιS b j) = some (ιS b j')) ∧
      (∀ b j, j ≠ (S b).root → R.w (ιS b j) = (S b).w j) ∧ (∀ b j, U (ιS b j) = V b j) ∧
      R.IsAttached U ∧
      (∀ b, (∀ b', l b' = l b → q b' = q b → b' = b) →
        R.parent (ιS b (S b).root) = some (ιT (l b)) ∧ R.w (ιS b (S b).root) = q b) ∧
      (∀ a p, 1 < Nat.card {b // l b = a ∧ q b = p} →
        ∃ (P : BubbleLevelTree p) (e : {b // l b = a ∧ q b = p} ↪ P.ι)
          (c : P.ι → ℕ → ℝ × ℝ) (ε : P.ι → ℕ → ℝ),
          P.IsRescalingTree (fun (b : {b // l b = a ∧ q b = p}) ν ↦ y b ν) p φ e c ε ∧
          ∃ ιP, R.IsConstLevelsEmbedding U P e (ιT a) (u a (equivRealProdCLM.symm p : ℂ))
            (fun b ↦ ιS b (S b).root) ιP) ∧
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
            ((∀ b j, (∀ z z', V b j z = V b j z') →
                2 ≤ Nat.card {r // (S b).parent r = some j}) →
              (∀ a k, (∀ z z', W a k z = W a k z') →
                2 ≤ Nat.card {x // (N a).parent x = some k}) →
              ∀ x, (∀ a, R.spliceAllNeckTreesInl (ιT ∘ n) hleaf N (ιT a) = x →
                (∀ z z', u a z = u a z') → 2 ≤ Nat.card {r // T.parent r = some a}) →
              (∀ z z',
                replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞)
                    W x z =
                  replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞)
                    W x z') →
              2 ≤ Nat.card {k // (R.spliceAllNeckTrees (ιT ∘ n) hleaf N).parent k = some x})
              ∧
            ∀ {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β), (∀ m, f (fun _ ↦ m) = 0) →
              ∑ x : (R.spliceAllNeckTrees (ιT ∘ n) hleaf N).ι,
                  f (replaceLeavesSphere
                    (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W x) =
                ∑ a, f (u a) + ∑ b, ∑ j, f (V b j) + ∑ a, ∑ k, f (W a k) := by
  classical
  -- Hang the trees of `s` on their levels.
  obtain ⟨φ₁, hφ₁, R, U, ιT, ιS, h1, h2, h3, h4, hcov, h5, h6, h7, hU, h9, h10, hstab, hsum⟩ :=
    exists_strictMono_isRescalingTree_graft_levels T hu l hl.injective hl.tendsto hl.w_ne hV
      hl.value
  -- The centres of the necks of `T`, read on the levels of `R` along `φ₁`.
  set p' : R.ι → ℕ → ℝ × ℝ := extend ιT (fun j ν ↦ p j (φ₁ ν)) fun _ _ ↦ 0
  have hp'T (j : T.ι) : p' (ιT j) = fun ν ↦ p j (φ₁ ν) := ιT.injective.extend_apply _ _ j
  have hinj' (r : R.ι) (ν : ℕ) : Injective fun x : Option {a // (ιT ∘ n) a = r} ↦
      x.elim (p' r ν) (z · (φ₁ ν)) := by
    by_cases hr : r ∈ range ιT
    · obtain ⟨j, rfl⟩ := hr
      let σ : {a // (ιT ∘ n) a = ιT j} → {a // n a = j} :=
        fun a ↦ ⟨a.val, ιT.injective a.property⟩
      have hσ : Injective σ := fun a a' h ↦ Subtype.ext (Subtype.ext_iff.1 h :)
      convert (hn.injective j (φ₁ ν)).comp (Option.map_injective hσ) using 1
      funext x
      cases x <;> simp [hp'T, σ]
    · have : IsEmpty {a // (ιT ∘ n) a = r} := ⟨fun a ↦ hr ⟨n a.val, a.property⟩⟩
      exact injective_of_subsingleton _
  -- Put the trees of `t` into the necks of `R` above the levels `ιT (n a)`.
  obtain ⟨φ₂, hφ₂, Rn, e, c, ε, hleaf, hRn, hneck⟩ :=
    exists_strictMono_isRescalingTree_spliceAllNeckTrees R (ιT ∘ n) (p := p')
      (y := fun a ν ↦ z a (φ₁ ν)) hinj'
      (fun a ↦ by rw [comp_apply, hp'T, h3]; exact (hn.tendsto_centre a).comp hφ₁.tendsto_atTop)
      (fun a ↦ by rw [comp_apply, h3]; exact (hn.tendsto a).comp hφ₁.tendsto_atTop)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, R, U, ιT, ιS, h1, h2, h3, h4, hcov, h5, h6, h7, hU, h9,
    fun a p hp ↦ ?_, Rn, e,
    fun r k m ↦ c r k (invFun φ₁ m), fun r k m ↦ ε r k (invFun φ₁ m), hleaf, fun a ↦ ?_,
    fun N W hW hWroot ↦ ?_⟩
  · obtain ⟨P, e, c, ε, hP, hιP⟩ := h10 a p hp
    exact ⟨P, e, c, ε, hP.comp_strictMono hφ₂, hιP⟩
  · have := hRn ⟨ιT (n a), a, rfl⟩
    rw [hp'T] at this
    rw [← h3]
    exact IsRescalingTree.of_comp
      (z := fun (x : Option {b // (ιT ∘ n) b = ιT (n a)}) ν ↦ x.elim (p (n a) ν) (z ·.val ν))
      hφ₁.injective this
  · have hWroot' (a : t) : W a (N a).root ∞ = U ((ιT ∘ n) a) ∞ := by
      rw [comp_apply, h4]
      exact hWroot a
    obtain ⟨k1, k2, k3, k4⟩ := hneck N hU hW hWroot'
    refine ⟨k1, k2, fun hS hN x hT ↦
      k3 hN x fun r hr ↦ hstab hS r fun a ha ↦ hT a (by rw [ha, hr]), fun f hf ↦ ?_⟩
    rw [k4 f fun _ _ ↦ hf _, hsum f hf]

end SymplecticGeometry.Floer.BubbleLevelTree

end
