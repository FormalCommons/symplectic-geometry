/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.AllNeckTreeSpheres
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree

/-!
# Trees of components in all necks of a tree, along one subsequence

Let `T : BubbleLevelTree w₀` carry attached spheres `u`, and let `n : s → T.ι` send each
component `a` of a finite type `s` to the level `n a` above whose neck it falls. In the
coordinates of the level above `n a`, the centre `p (n a) ν` of the level `n a` and the points
`y a ν` of the components in its neck are pairwise distinct and tend to `T.w (n a)`.

`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_spliceAllNeckTrees`
finds one subsequence along which every neck `j` in the range of `n` has a tree `R j` of rescaled
differences of these points, and shows that
the tree `T.spliceAllNeckTrees n _ _ S` built from them (`AllNeckTrees.lean`) has attached
spheres, stable inserted levels, and the sum of energies of `T` and of the trees `S a`. It is the
one-neck theorem
`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_spliceNeckTrees`
(`NeckComponentTrees.lean`) for all necks at once.

The trees of the necks in the range of `n` come along one subsequence from
`SymplecticGeometry.Floer.exists_strictMono_forall_bubbleLevelTree_of_tendsto`
(`GhostClusterTree.lean`), with the points of the neck of `j` indexed by
`Option {a // n a = j}`. The construction asks for these trees only at the levels in the range
of `n`, indexed by `j : range n`.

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

/-- **The trees of components hung in all necks of a tree, along one subsequence.** Let
`T : BubbleLevelTree w₀`, and let `n : s → T.ι`, for a finite type `s`, send each component `a`
to the level `n a` above whose neck it falls. Let `p j ν` be the centre of the level `j` and
`y a ν` the point of the component `a`, read in the coordinates of the level above `n a`. For
every `ν` and every level `j`, let `p j ν` and the points `y a ν` with `n a = j` be pairwise
distinct, and let `p (n a)` and `y a` tend to `T.w (n a)`.

Then along one subsequence `φ` there are, for each level `j` in the range of `n`, a tree `R j`
pinned at `T.w j` with an embedding `e j` of `Option {a // n a = j}` (`none` for the centre of
`j`) whose root is not in its range and whose image consists of leaves, and centres `c j` and
scales `ε j` of its levels, that form a tree of rescaled differences of the centre of `j` and
the points of the components in its neck (`IsRescalingTree`). For trees `S a` with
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
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : (j : range n) → BubbleLevelTree (T.w j))
      (e : (j : range n) → Option {a // n a = j} ↪ (R j).ι)
      (c : (j : range n) → (R j).ι → ℕ → ℝ × ℝ) (ε : (j : range n) → (R j).ι → ℕ → ℝ)
      (hroot : ∀ j, (R j).root ∉ range (e j)) (hleaf : ∀ j x r, (R j).parent r ≠ some (e j x)),
      (∀ j, (R j).IsRescalingTree (fun x ν ↦ x.elim (p j ν) (y · ν)) (T.w j) φ (e j)
        (c j) (ε j)) ∧
      ∀ {w₁ : ℝ × ℝ} (S : s → BubbleLevelTree w₁) {M : Type*} {u : T.ι → OnePoint ℂ → M}
        {V : (a : s) → (S a).ι → OnePoint ℂ → M}, T.IsAttached u →
        (∀ a, (S a).IsAttached (V a)) → (∀ a, V a (S a).root ∞ = u (n a) ∞) →
        (T.spliceAllNeckTrees n hroot hleaf S).IsAttached
            (replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V) ∧
          (∀ j r hr, 2 ≤ Nat.card {x //
            (T.spliceAllNeckTrees n hroot hleaf S).parent x =
              some (T.spliceAllNeckTreesNeck n hroot hleaf S j r hr)}) ∧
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
  have : ∀ j : range n, Nonempty {a // n a = j.val} := fun ⟨_, a, ha⟩ ↦ ⟨⟨a, ha⟩⟩
  obtain ⟨φ, hφ, hP⟩ := exists_strictMono_forall_bubbleLevelTree_of_tendsto (κ := range n)
    (α := fun j ↦ Option {a // n a = j.val})
    (z := fun j x ν ↦ x.elim (p j ν) fun a ↦ y a ν) (q := fun j ↦ T.w j)
    (fun j ν ↦ hinj j ν) fun ⟨_, a, ha⟩ x ↦ by
      subst ha
      cases x with
      | none => exact hp a
      | some b => simpa only [Option.elim_some, b.property] using hy b.val
  choose R e c ε hR using hP
  exact ⟨φ, hφ, R, e, c, ε, fun j ↦ (hR j).root_notMem_range,
    fun j ↦ (hR j).parent_ne_some_apply, hR, fun S _ u V hu hV hVroot ↦
    ⟨isAttached_spliceAllNeckTrees hu hV hVroot,
      fun j r hr ↦ two_le_natCard_spliceAllNeckTrees_neck (fun _ ↦ (hR j).two_le_natCard) r hr,
      fun hT hS ↦ two_le_natCard_spliceAllNeckTrees_of_forall_eq
        (fun j _ ↦ (hR j).two_le_natCard) hT hS,
      fun f hf ↦ sum_spliceAllNeckTrees f u V hf⟩⟩

end SymplecticGeometry.Floer.BubbleLevelTree

end
