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

/-- **Trees of spheres hung on levels and put into necks of a tree, along one subsequence.** Let
`T` carry attached spheres `u`.

* Let each `b` of a finite type `s` come with a level `l b` of `T`, points `y b ν → q b` such
  that for each `ν` two distinct `b` on one level have distinct points, where `q b` is the
  bubbling point of no child of `l b`, and a tree `S b` with attached spheres `V b` whose root
  sphere takes at `∞` the value of `u (l b)` at `q b`.
* Let `n : t → T.ι`, for a finite type `t`, send each `a` to the level above whose neck it
  falls; let `p j ν` be the centre of the level `j` and `z a ν` the point of `a`, read in the
  coordinates of the level above `n a`, such that for every `ν` and `j` the point `p j ν` and the
  points `z a ν` with `n a = j` are pairwise distinct, and `p (n a)` and `z a` tend to
  `T.w (n a)`.

Then along one subsequence `φ` there are a tree `R` with spheres `U` and embeddings `ιT` of `T`
and `ιS b` of the `S b` with every property of
`exists_strictMono_isRescalingTree_graft_levels` but the last two, and in its necks above the
levels `r` in the range of `ιT ∘ n`, trees `Rn r` with embeddings `e r` of the centre (`none`)
and of the points of the `a` with `ιT (n a) = r`, which for `r = ιT (n a)` are trees of rescaled
differences of `p (n a)` and these points along `φ` (`IsRescalingTree`). For trees `N a`
with attached spheres `W a` whose roots take at `∞` the value of `u (n a)` at `∞`, the tree
`R.spliceAllNeckTrees (ιT ∘ n) _ _ N`, which puts these trees into the necks of `R` and hangs
`N a` at the leaf of `a`, with the spheres of `R`, of the `N a` and constant ones on the other
levels of the `Rn`:

* has attached spheres;
* has at least two children at every inserted level of a neck;
* has at least two children at every level with a constant sphere, when this holds on `T`, on
  every `S b` and on every `N a`;
* has as the sum over its spheres of a function `f` that vanishes on constant maps the sum over
  the spheres of `T` plus the sums over the spheres of the `S b` and of the `N a`.

That `R` and every `N a` are subtrees of the final tree, with their spheres, is the API of
`spliceAllNeckTrees`, as in `exists_strictMono_isRescalingTree_spliceAllNeckTrees`. -/
theorem exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees {s t : Type}
    [Fintype s] [Fintype t] (T : BubbleLevelTree w₀) {u : T.ι → OnePoint ℂ → M}
    (hu : T.IsAttached u) (l : s → T.ι) {y : s → ℕ → ℝ × ℝ}
    (hy : ∀ ν b b', l b = l b' → y b ν = y b' ν → b = b') {q : s → ℝ × ℝ}
    (hq : ∀ b, Tendsto (y b) atTop (𝓝 (q b))) (hqw : ∀ b j, T.parent j = some (l b) → T.w j ≠ q b)
    {S : s → BubbleLevelTree 0} {V : ∀ b, (S b).ι → OnePoint ℂ → M}
    (hV : ∀ b, (S b).IsAttached (V b))
    (hVq : ∀ b, V b (S b).root ∞ = u (l b) (equivRealProdCLM.symm (q b) : ℂ)) (n : t → T.ι)
    {p : T.ι → ℕ → ℝ × ℝ} {z : t → ℕ → ℝ × ℝ}
    (hinj : ∀ j ν, Injective fun x : Option {a // n a = j} ↦ x.elim (p j ν) (z · ν))
    (hp : ∀ a, Tendsto (p (n a)) atTop (𝓝 (T.w (n a))))
    (hz : ∀ a, Tendsto (z a) atTop (𝓝 (T.w (n a)))) :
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
          ∃ ιP : {x // x ∉ range e} → R.ι, Injective ιP ∧
            (∀ x, P.parent x.val = none → R.parent (ιP x) = some (ιT a)) ∧
            (∀ x x', P.parent x.val = some x'.val → R.parent (ιP x) = some (ιP x')) ∧
            (∀ x, R.w (ιP x) = P.w x.val) ∧
            (∀ x, U (ιP x) = fun _ ↦ u a (equivRealProdCLM.symm p : ℂ)) ∧
            (∀ x, 2 ≤ Nat.card {r // R.parent r = some (ιP x)}) ∧
            ∀ b x, P.parent (e b) = some x.val →
              R.parent (ιS b (S b).root) = some (ιP x) ∧ R.w (ιS b (S b).root) = P.w (e b)) ∧
      ∃ (Rn : (r : range (ιT ∘ n)) → BubbleLevelTree (R.w r))
        (e : (r : range (ιT ∘ n)) → Option {a // (ιT ∘ n) a = r} ↪ (Rn r).ι)
        (c : (r : range (ιT ∘ n)) → (Rn r).ι → ℕ → ℝ × ℝ)
        (ε : (r : range (ιT ∘ n)) → (Rn r).ι → ℕ → ℝ)
        (hroot : ∀ r, (Rn r).root ∉ range (e r)) (hleaf : ∀ r x k, (Rn r).parent k ≠ some (e r x)),
        (∀ a, (Rn ⟨ιT (n a), a, rfl⟩).IsRescalingTree
          (fun x ν ↦ x.elim (p (n a) ν) (z ·.val ν)) (T.w (n a)) φ (e ⟨ιT (n a), a, rfl⟩)
          (c ⟨ιT (n a), a, rfl⟩) (ε ⟨ιT (n a), a, rfl⟩)) ∧
        ∀ {w₁ : ℝ × ℝ} (N : t → BubbleLevelTree w₁) {W : (a : t) → (N a).ι → OnePoint ℂ → M},
          (∀ a, (N a).IsAttached (W a)) → (∀ a, W a (N a).root ∞ = u (n a) ∞) →
          (R.spliceAllNeckTrees (ιT ∘ n) hroot hleaf N).IsAttached
              (replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W) ∧
            (∀ r k hk, 2 ≤ Nat.card {x //
              (R.spliceAllNeckTrees (ιT ∘ n) hroot hleaf N).parent x =
                some (R.spliceAllNeckTreesNeck (ιT ∘ n) hroot hleaf N r k hk)}) ∧
            ((∀ a, (∀ z z', u a z = u a z') → 2 ≤ Nat.card {r // T.parent r = some a}) →
              (∀ b j, (∀ z z', V b j z = V b j z') →
                2 ≤ Nat.card {r // (S b).parent r = some j}) →
              (∀ a k, (∀ z z', W a k z = W a k z') →
                2 ≤ Nat.card {x // (N a).parent x = some k}) →
              ∀ x, (∀ z z',
                replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞)
                    W x z =
                  replaceLeavesSphere (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞)
                    W x z') →
              2 ≤ Nat.card {k // (R.spliceAllNeckTrees (ιT ∘ n) hroot hleaf N).parent k = some x})
              ∧
            ∀ {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β), (∀ m, f (fun _ ↦ m) = 0) →
              ∑ x : (R.spliceAllNeckTrees (ιT ∘ n) hroot hleaf N).ι,
                  f (replaceLeavesSphere
                    (spliceNecksSphere U fun (r : range (ιT ∘ n)) _ _ ↦ U r ∞) W x) =
                ∑ a, f (u a) + ∑ b, ∑ j, f (V b j) + ∑ a, ∑ k, f (W a k) := by
  classical
  -- Hang the trees of `s` on their levels.
  obtain ⟨φ₁, hφ₁, R, U, ιT, ιS, h1, h2, h3, h4, hcov, h5, h6, h7, hU, h9, h10, hstab, hsum⟩ :=
    exists_strictMono_isRescalingTree_graft_levels T hu l hy hq hqw hV hVq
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
      convert (hinj j (φ₁ ν)).comp (Option.map_injective hσ) using 1
      funext x
      cases x <;> simp [hp'T, σ]
    · have : IsEmpty {a // (ιT ∘ n) a = r} := ⟨fun a ↦ hr ⟨n a.val, a.property⟩⟩
      exact injective_of_subsingleton _
  -- Put the trees of `t` into the necks of `R` above the levels `ιT (n a)`.
  obtain ⟨φ₂, hφ₂, Rn, e, c, ε, hroot, hleaf, hRn, hneck⟩ :=
    exists_strictMono_isRescalingTree_spliceAllNeckTrees R (ιT ∘ n) (p := p')
      (y := fun a ν ↦ z a (φ₁ ν)) hinj'
      (fun a ↦ by rw [comp_apply, hp'T, h3]; exact (hp a).comp hφ₁.tendsto_atTop)
      (fun a ↦ by rw [comp_apply, h3]; exact (hz a).comp hφ₁.tendsto_atTop)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, R, U, ιT, ιS, h1, h2, h3, h4, hcov, h5, h6, h7, hU, h9,
    fun a p hp ↦ ?_, Rn, e,
    fun r k m ↦ c r k (invFun φ₁ m), fun r k m ↦ ε r k (invFun φ₁ m), hroot, hleaf, fun a ↦ ?_,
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
    refine ⟨k1, k2, fun hT hS hN ↦ k3 (hstab hT hS) hN, fun f hf ↦ ?_⟩
    rw [k4 f fun _ _ ↦ hf _, hsum f hf]

end SymplecticGeometry.Floer.BubbleLevelTree

end
