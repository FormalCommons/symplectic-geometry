/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.AllNeckTreeSpheres
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeGraft
import TauCeti.Order.Filter.AtTopBot

/-!
# Trees of components in all necks of a tree, along one subsequence

Let `T : BubbleLevelTree w₀` carry attached spheres `u`, and let `n : s → T.ι` send each
component `a` of a finite type `s` to the level `n a` above whose neck it falls. In the
coordinates of the level above `n a`, the centre `p (n a) ν` of the level `n a` and the points
`y a ν` of the components in its neck are pairwise distinct and tend to `T.w (n a)`.

`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_spliceAllNeckTrees`
finds one subsequence along which every neck `j` in the range of `n` has a tree `R j` of rescaled
differences of these points
(`SymplecticGeometry.Floer.exists_strictMono_bubbleLevelTree_option_of_tendsto`), and shows that
the tree `T.spliceAllNeckTrees n _ _ S` built from them (`AllNeckTrees.lean`) has attached
spheres, stable inserted levels, and the sum of energies of `T` and of the trees `S a`. It is the
one-neck theorem
`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_spliceNeckTrees`
(`NeckComponentTrees.lean`) for all necks at once.

The trees of the necks are found along nested subsequences, which
`TauCeti.extraction_forall_mem_finset` turns into one, as in
`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_forall_isRescalingTree`
(`BubbleTreeHang/Basic.lean`), whose proof this one adapts. The construction asks for a tree
`R j` with a leaf other than its root at every level `j` of `T`; at a level outside the range of
`n`, whose neck holds the centre alone and has no tree of rescaled differences, any such tree
does, since the construction reads only the trees of the levels in the range of `n`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_spliceAllNeckTrees`:
  along one subsequence, with `R j` the trees of rescaled differences in the necks, the tree with
  the trees of components hung in all necks has attached spheres, stable inserted levels and the
  sum of the energies.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public noncomputable section

open Filter Function Set Topology
open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

/-- A tree pinned at `q` with an embedding of a subsingleton type whose image is a leaf other than
the root: the tree `single 0` grafted onto `single q`. -/
private theorem exists_embedding_root_notMem_range_of_subsingleton (q : ℝ × ℝ) (α : Type)
    [Subsingleton α] :
    ∃ (R : BubbleLevelTree q) (e : α ↪ R.ι), R.root ∉ range e ∧ ∀ x r, R.parent r ≠ some (e x) :=
  ⟨(single q).graft (fun _ : Unit ↦ ()) (fun _ ↦ 0) (fun _ ↦ single 0)
      (fun _ _ _ _ ↦ rfl) (fun _ _ h ↦ by simp at h),
    ⟨fun _ ↦ graftInr _ _ _ _ _ _ () (), fun _ _ _ ↦ Subsingleton.elim _ _⟩,
    fun ⟨_, h⟩ ↦ graftInr_ne_graftInl _ _ _ _ _ _ _ _ _ (h.trans (graft_root ..)),
    fun _ _ h ↦ by
      obtain ⟨_, -, h⟩ := graft_parent_eq_some_graftInr_iff.1 h
      simp at h⟩

/-- **The trees of components hung in all necks of a tree, along one subsequence.** Let
`T : BubbleLevelTree w₀`, and let `n : s → T.ι`, for a finite type `s`, send each component `a`
to the level `n a` above whose neck it falls. Let `p j ν` be the centre of the level `j` and
`y a ν` the point of the component `a`, read in the coordinates of the level above `n a`. For
every `ν` and every level `j`, let `p j ν` and the points `y a ν` with `n a = j` be pairwise
distinct, and let `p (n a)` and `y a` tend to `T.w (n a)`.

Then along one subsequence `φ` there are, for each level `j`, a tree `R j` pinned at `T.w j` with
an embedding `e j` of `Option {a // n a = j}` (`none` for the centre of `j`) whose root is not in
its range and whose image consists of leaves, and centres `c j` and scales `ε j` of its levels,
such that for each `j` in the range of `n` they form a tree of rescaled differences of the centre
of `j` and the points of the components in its neck (`IsRescalingTree`). For trees `S a` with
attached spheres `V a` whose roots take at `∞` the value at `∞` of attached spheres `u` of `T` on
`n a`, the tree `T.spliceAllNeckTrees n _ _ S`, which puts `R j` into the neck above each `j` in
the range of `n` and hangs `S a` at the leaf of the component `a`, has the following properties
for the spheres `replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V`
(those of `T` on the levels of `T`, those of `S a` on the levels of `S a`, and the constant map
at `u j ∞` on the other levels of `R j`):

* they are attached;
* every inserted constant level has at least two children;
* every level with a constant sphere has at least two children when this holds on `T` and on
  every `S a`;
* the sum over them of a function `f` of the spheres that vanishes on the constant map at
  `u j ∞` for each `j` in the range of `n` is the sum over the spheres of `T` plus the sums over
  the spheres of the `S a`.

That `T` and every `S a` are subtrees of the new tree, with their spheres, is the API of
`spliceAllNeckTrees` (`spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem` and the lemmas
around it). -/
theorem exists_strictMono_isRescalingTree_spliceAllNeckTrees {w₀ : ℝ × ℝ} {s : Type} [Fintype s]
    (T : BubbleLevelTree w₀) (n : s → T.ι) {p : T.ι → ℕ → ℝ × ℝ} {y : s → ℕ → ℝ × ℝ}
    (hinj : ∀ j ν, Injective fun x : Option {a // n a = j} ↦ x.elim (p j ν) (y · ν))
    (hp : ∀ a, Tendsto (p (n a)) atTop (𝓝 (T.w (n a))))
    (hy : ∀ a, Tendsto (y a) atTop (𝓝 (T.w (n a)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : (j : T.ι) → BubbleLevelTree (T.w j))
      (e : (j : T.ι) → Option {a // n a = j} ↪ (R j).ι) (c : (j : T.ι) → (R j).ι → ℕ → ℝ × ℝ)
      (ε : (j : T.ι) → (R j).ι → ℕ → ℝ) (hroot : ∀ j, (R j).root ∉ range (e j))
      (hleaf : ∀ j x r, (R j).parent r ≠ some (e j x)),
      (∀ j ∈ range n, (R j).IsRescalingTree (fun x ν ↦ x.elim (p j ν) (y · ν)) (T.w j) φ (e j)
        (c j) (ε j)) ∧
      ∀ {w₁ : ℝ × ℝ} (S : s → BubbleLevelTree w₁) {M : Type*} {u : T.ι → OnePoint ℂ → M}
        {V : (a : s) → (S a).ι → OnePoint ℂ → M}, T.IsAttached u →
        (∀ a, (S a).IsAttached (V a)) → (∀ a, V a (S a).root ∞ = u (n a) ∞) →
        (T.spliceAllNeckTrees n hroot hleaf S).IsAttached
            (replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V) ∧
          (∀ j (hj : j ∈ range n) r hr, 2 ≤ Nat.card {x //
            (T.spliceAllNeckTrees n hroot hleaf S).parent x =
              some (T.spliceAllNeckTreesNeck n hroot hleaf S hj r hr)}) ∧
          ((∀ i, (∀ z z', u i z = u i z') → 2 ≤ Nat.card {b // T.parent b = some i}) →
            (∀ a k, (∀ z z', V a k z = V a k z') →
              2 ≤ Nat.card {b // (S a).parent b = some k}) →
            ∀ x, (∀ z z',
              replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x z =
                replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x z') →
            2 ≤ Nat.card {b // (T.spliceAllNeckTrees n hroot hleaf S).parent b = some x}) ∧
          ∀ {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β),
            (∀ j ∈ range n, f (fun _ ↦ u j ∞) = 0) →
            ∑ x : (T.spliceAllNeckTrees n hroot hleaf S).ι,
                f (replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x) =
              ∑ i, f (u i) + ∑ a, ∑ k, f (V a k) := by
  classical
  -- One subsequence along which every neck in the range of `n` has its tree.
  obtain ⟨φ, hφ, hP⟩ := TauCeti.extraction_forall_mem_finset (s := Finset.univ.image n)
    (P := fun j φ ↦ ∃ (R : BubbleLevelTree (T.w j)) (e : Option {a // n a = j} ↪ R.ι)
      (c : R.ι → ℕ → ℝ × ℝ) (ε : R.ι → ℕ → ℝ),
      R.IsRescalingTree (fun (x : Option {a // n a = j}) ν ↦ x.elim (p j ν) fun a ↦ y a ν)
        (T.w j) φ e c ε)
    (fun j hj ψ hψ ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hj
      have : Nonempty {b // n b = n a} := ⟨⟨a, rfl⟩⟩
      obtain ⟨ψ', hψ', R, e, c, ε, h⟩ :=
        exists_strictMono_bubbleLevelTree_option_of_tendsto (s := {b // n b = n a})
          (p := fun ν ↦ p (n a) (ψ ν)) (y := fun b ν ↦ y b (ψ ν)) (fun ν ↦ hinj (n a) (ψ ν))
          ((hp a).comp hψ.tendsto_atTop)
          (fun b ↦ by simpa only [b.property, comp_def] using (hy b.val).comp hψ.tendsto_atTop)
          (T.w (n a))
      exact ⟨ψ', hψ', R, e, _, _, h.of_comp hψ.injective⟩)
    fun _ _ _ _ hψ ⟨R, e, c, ε, h⟩ ↦ ⟨R, e, c, ε, h.comp_strictMono hψ⟩
  -- At a level outside the range of `n`, any tree with a leaf other than its root does.
  have key (j : T.ι) : ∃ (R : BubbleLevelTree (T.w j)) (e : Option {a // n a = j} ↪ R.ι)
      (c : R.ι → ℕ → ℝ × ℝ) (ε : R.ι → ℕ → ℝ), R.root ∉ range e ∧
        (∀ x r, R.parent r ≠ some (e x)) ∧ (j ∈ range n →
          R.IsRescalingTree (fun x ν ↦ x.elim (p j ν) (y · ν)) (T.w j) φ e c ε) := by
    by_cases hj : j ∈ range n
    · obtain ⟨R, e, c, ε, h⟩ :=
        hP j (Finset.mem_image.2 (by obtain ⟨a, ha⟩ := hj; exact ⟨a, Finset.mem_univ _, ha⟩))
      exact ⟨R, e, c, ε, h.root_notMem_range, h.parent_ne_some_apply, fun _ ↦ h⟩
    · have : IsEmpty {a // n a = j} := ⟨fun a ↦ hj ⟨a.val, a.property⟩⟩
      obtain ⟨R, e, hroot, hleaf⟩ :=
        exists_embedding_root_notMem_range_of_subsingleton (T.w j) (Option {a // n a = j})
      exact ⟨R, e, fun _ _ ↦ 0, fun _ _ ↦ 0, hroot, hleaf, fun h ↦ absurd h hj⟩
  choose R e c ε hroot hleaf hR using key
  have hR2 (j : T.ι) (hj : j ∈ range n) (r : (R j).ι) (hr : r ∉ range (e j)) :
      2 ≤ Nat.card {b // (R j).parent b = some r} :=
    (hR j hj).two_le_natCard hr
  exact ⟨φ, hφ, R, e, c, ε, hroot, hleaf, hR, fun S _ u V hu hV hVroot ↦
    ⟨isAttached_spliceAllNeckTrees hu hV hVroot,
      fun j hj r hr ↦ two_le_natCard_spliceAllNeckTrees_neck (hR2 j hj) hj r hr,
      fun hT hS ↦ two_le_natCard_spliceAllNeckTrees_of_forall_eq hR2 hT hS,
      fun f hf ↦ sum_spliceAllNeckTrees f u V hf⟩⟩

end SymplecticGeometry.Floer.BubbleLevelTree

end
