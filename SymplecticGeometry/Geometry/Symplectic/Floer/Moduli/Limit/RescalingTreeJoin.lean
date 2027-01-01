/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeLevelSources
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeReplaceLeaves
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeStable
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum

/-!
# Trees of spheres joined through the tree of rescaled differences of their points

Let `S a`, for `a` in a finite type `s` with at least two elements, be trees of bubble levels
carrying stable attached spheres `V a` whose root spheres all take the value `m` at `∞`, and let
`z a ν` be points of the plane, pairwise distinct for all large `ν`, that all tend to one point
`q`. Along a subsequence, the points form a tree `P` of rescaled differences
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`), whose leaves are the elements of
`s`. Putting each tree `S a` in place of the leaf of `a`
(`SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves`), and giving every constant level of `P`
the constant sphere `m`, gives one tree of spheres that is again stable and attached, whose root
sphere is the constant map `m`, and whose non-constant spheres are those of the trees `S a`.

In the limit of a sequence of Floer trajectories, the trees `S a` are those of sphere components
attached at points `z a ν` that come together at `q`, where the limit takes the value `m`: the
constant levels of `P` are the ghost components between them, as in the proof of Theorem 5.3.1
of [McDuffSalamon2012].

For a nonempty finite type `s`, keeping a single tree as it is, with its root pinned at the base
point of `P`, gives a join in every case: each `S a` is then a full subtree of the joined tree,
and with at least two trees the joined tree is `P` with its leaves replaced
(`SymplecticGeometry.Floer.BubbleLevelTree.IsReplaceLeavesEmbedding`).

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.isStableAttached_replaceLeavesSphere`:
  the trees `S a` put in place of the leaves of a tree of rescaled differences, with the constant
  sphere `m` on its constant levels, form a stable attached tree of spheres with root value `m`.
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_isRescalingTree_isStableAttached_replaceLeaves`:
  the tree of rescaled differences of the points `z a`, along a subsequence, with the trees `S a`
  in place of its leaves.
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_isStableAttached_isFullSubtreeEmbedding`:
  the single tree, or the trees put in place of the leaves of the tree of rescaled differences of
  their points, each a full subtree of the joined tree; the levels of the joined tree that come
  from none of them are constant levels of a tree of rescaled differences whose points are
  exactly the given points, based at their limit, with the constant sphere `m`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Filter Function Set Topology
open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} {M : Type*} {s : Type}

namespace IsRescalingTree

variable {P : BubbleLevelTree w₀} {z : s → ℕ → ℝ × ℝ} {q : ℝ × ℝ} {φ : ℕ → ℕ} {e : s ↪ P.ι}
  {c : P.ι → ℕ → ℝ × ℝ} {ε : P.ι → ℕ → ℝ}

/-- **Trees of spheres in place of the leaves of a tree of rescaled differences.** Let `P` be a
tree of rescaled differences, and `S a`, for each element `a` of `s`, a tree with stable attached
spheres `V a` whose root sphere takes the value `m` at `∞`. Put each `S a` in place of the leaf
`e a` of `P`, and give every other level of `P`, which is a constant level, the constant sphere
`m`. Then the spheres are stable and attached, and the root sphere takes the value `m` at `∞`. -/
theorem isStableAttached_replaceLeavesSphere [Fintype s] (h : P.IsRescalingTree z q φ e c ε)
    {S : s → BubbleLevelTree 0} {V : ∀ a, (S a).ι → OnePoint ℂ → M} {m : M}
    (hS : ∀ a, (S a).IsStableAttached (V a) m) :
    (P.replaceLeaves e h.apply_ne_root h.parent_ne_some_apply S).IsStableAttached
      (replaceLeavesSphere (fun _ _ ↦ m) V) m where
  isAttached := isAttached_replaceLeavesSphere (isAttached_const P m) (fun a ↦ (hS a).isAttached)
    fun a ↦ (hS a).apply_root_infty
  apply_root_infty := by rw [replaceLeavesSphere_root]
  isStable := ⟨fun x hx ↦ two_le_natCard_replaceLeaves_of_replaceLeavesSphere_eq x
    (fun _ hi _ _ ↦ h.two_le_natCard hi) (fun a ↦ (hS a).isStable) hx⟩

end IsRescalingTree

/-- **Trees of spheres joined through the tree of rescaled differences of their points.** Let
`S a`, for `a` in a finite type `s` with at least two elements, be trees with stable attached
spheres `V a` whose root spheres take the value `m` at `∞`, and `z a ν` points of the plane,
pairwise distinct for all large `ν`, that all tend to `q`. Then along a subsequence `φ` there is a
tree `P` of rescaled differences of the points `z a` (`IsRescalingTree`) such that, with each
`S a` put in place of the leaf `e a` of `P` and the constant sphere `m` on the other levels of
`P`:

* the spheres are stable and attached, and the root sphere is the constant map `m`;
* every level is a constant level `i` of `P`, with the sphere `m`, or a level `j` of some `S a`,
  with the sphere `V a j`;
* the non-constant spheres are those of the trees `S a`, with the same maps (`HasSameSpheres`). -/
theorem exists_isRescalingTree_isStableAttached_replaceLeaves [Fintype s] [Nontrivial s]
    {z : s → ℕ → ℝ × ℝ} (hz : ∀ᶠ ν in atTop, Injective (z · ν)) {q : ℝ × ℝ}
    (hq : ∀ a, Tendsto (z a) atTop (𝓝 q)) (w₀ : ℝ × ℝ) {S : s → BubbleLevelTree 0}
    {V : ∀ a, (S a).ι → OnePoint ℂ → M} {m : M} (hS : ∀ a, (S a).IsStableAttached (V a) m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (P : BubbleLevelTree w₀) (e : s ↪ P.ι) (c : P.ι → ℕ → ℝ × ℝ)
      (ε : P.ι → ℕ → ℝ) (h : P.IsRescalingTree z q φ e c ε),
      (P.replaceLeaves e h.apply_ne_root h.parent_ne_some_apply S).IsStableAttached
        (replaceLeavesSphere (fun _ _ ↦ m) V) m ∧
      replaceLeavesSphere (fun _ _ ↦ m) V
        (P.replaceLeaves e h.apply_ne_root h.parent_ne_some_apply S).root = (fun _ ↦ m) ∧
      (∀ x, (∃ i hi, x = P.replaceLeavesInl e h.apply_ne_root h.parent_ne_some_apply S i hi ∧
          replaceLeavesSphere (fun _ _ ↦ m) V x = fun _ ↦ m) ∨
        ∃ a j, x = P.replaceLeavesInr e h.apply_ne_root h.parent_ne_some_apply S a j ∧
          replaceLeavesSphere (fun _ _ ↦ m) V x = V a j) ∧
      HasSameSpheres
        (replaceLeavesSphere (fun _ _ ↦ m) V :
          (P.replaceLeaves e h.apply_ne_root h.parent_ne_some_apply S).ι → OnePoint ℂ → M)
        (Sigma.uncurry V) := by
  obtain ⟨φ, hφ, P, e, c, ε, h⟩ :=
    exists_strictMono_bubbleLevelTree_of_eventually_injective hz hq w₀
  refine ⟨φ, hφ, P, e, c, ε, h, h.isStableAttached_replaceLeavesSphere hS,
    replaceLeavesSphere_root _ V, fun x ↦ ?_,
    hasSameSpheres_replaceLeavesSphere_of_forall_const (fun _ _ ↦ ⟨m, rfl⟩) V⟩
  induction x using replaceLeaves_induction with
  | inl i hi => exact .inl ⟨i, hi, rfl, replaceLeavesSphere_replaceLeavesInl ..⟩
  | inr a j => exact .inr ⟨a, j, rfl, replaceLeavesSphere_replaceLeavesInr ..⟩

/-- **One tree, or trees joined through the tree of rescaled differences of their points.** Let
`S a`, for `a` in a nonempty finite type `s`, be trees with stable attached spheres `V a` whose
root spheres take the value `m` at `∞`, and `z a ν` points of the plane, pairwise distinct for all
large `ν`, that all tend to `q`. Then along a subsequence `φ` there are a tree `R` rooted at `w₀`
with stable attached spheres `U`, whose root sphere takes the value `m` at `∞`, whose non-constant
spheres are those of the trees `S a`, with the same maps (`HasSameSpheres`), each of whose spheres
is a sphere `V a j` of some `S a` or the constant map `m`, and embeddings `ιS a` that make each
`S a` a full subtree of `R`, with its spheres (`IsFullSubtreeEmbedding`), such that either

* `s` has one element `a`, and every level of `R` is a level of `S a`; or
* `s` has at least two elements, and there is a tree `P` of rescaled differences of the points
  `z a` along `φ` (`IsRescalingTree`) such that `R` is `P` with each leaf `e a` replaced by `S a`
  and the constant sphere `m` on the other levels of `P` (`IsReplaceLeavesEmbedding`).

In both cases, every level of `R` is the image of a level of some `S a` or a constant level of a
tree of rescaled differences along `φ` whose points are exactly the `z a`
(`IsConstRescaledLevelWithPoints`, with the set of points `range z`), based at `q`, whose constant
sphere is the map `m`. -/
theorem exists_isStableAttached_isFullSubtreeEmbedding [Finite s] [Nonempty s]
    {z : s → ℕ → ℝ × ℝ} (hz : ∀ᶠ ν in atTop, Injective (z · ν)) {q : ℝ × ℝ}
    (hq : ∀ a, Tendsto (z a) atTop (𝓝 q)) (w₀ : ℝ × ℝ) {S : s → BubbleLevelTree 0}
    {V : ∀ a, (S a).ι → OnePoint ℂ → M} {m : M} (hS : ∀ a, (S a).IsStableAttached (V a) m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
      (ιS : ∀ a, (S a).ι ↪ R.ι),
      R.IsStableAttached U m ∧ HasSameSpheres U (Sigma.uncurry V) ∧
      (∀ X, (∃ a j, U X = V a j) ∨ U X = fun _ ↦ m) ∧
      (∀ a, R.IsFullSubtreeEmbedding U (S a) (V a) (ιS a)) ∧
      ((Subsingleton s ∧ ∃ a, ∀ X, ∃ j, X = ιS a j) ∨
        Nontrivial s ∧ ∃ (P : BubbleLevelTree w₀) (e : s ↪ P.ι) (c : P.ι → ℕ → ℝ × ℝ)
          (ε : P.ι → ℕ → ℝ), P.IsRescalingTree z q φ e c ε ∧
          ∃ ιP, R.IsReplaceLeavesEmbedding U P e m V ιS ιP) ∧
      ∀ X, (∃ a j, ιS a j = X) ∨
        R.IsConstRescaledLevelWithPoints U φ (fun (_ : Unit) y ↦ ∃ a, z a = y)
          (fun _ wQ m' ↦ wQ = q ∧ m' = m) (fun _ Z ↦ Z = range z) X := by
  rcases subsingleton_or_nontrivial s with hs | hs
  · -- A single tree, with its root pinned at `w₀`.
    obtain ⟨a⟩ := ‹Nonempty s›
    have ha (b : s) : b = a := Subsingleton.elim b a
    refine ⟨id, strictMono_id, (S a).recenter w₀, V a, fun b ↦ ha b ▸ Embedding.refl _,
      (isStableAttached_recenter_iff w₀).2 (hS a),
      hasSameSpheres_comp_of_injective (Sigma.uncurry V) sigma_mk_injective fun ⟨b, j⟩ _ ↦ ?_,
      fun X ↦ .inl ⟨a, X, rfl⟩, fun b ↦ ?_, .inl ⟨hs, a, fun X ↦ ⟨X, rfl⟩⟩,
      fun X ↦ .inl ⟨a, X, rfl⟩⟩
    · obtain rfl := ha b
      exact ⟨j, rfl⟩
    · obtain rfl := ha b
      exact (isFullSubtreeEmbedding_recenter_iff _).1 (.refl _ _)
  · -- Several trees replace the leaves of the tree of rescaled differences of their points.
    have := Fintype.ofFinite s
    obtain ⟨φ, hφ, P, e, c, ε, h, hst, -, hlev, hsame⟩ :=
      exists_isRescalingTree_isStableAttached_replaceLeaves hz hq w₀ hS
    have hR := isReplaceLeavesEmbedding_replaceLeaves P e h.apply_ne_root h.parent_ne_some_apply
      S V m
    refine ⟨φ, hφ, _, _, _, hst, hsame, fun X ↦ ?_, hR.inr, .inr ⟨hs, P, e, c, ε, h, _, hR⟩,
      hR.exists_eq_or_isConstRescaledLevelWithPoints h (s := ()) (fun a ↦ ⟨a, rfl⟩) ⟨rfl, rfl⟩
        rfl⟩
    rcases hlev X with ⟨-, -, -, hX⟩ | ⟨a, j, -, hX⟩
    exacts [.inr hX, .inl ⟨a, j, hX⟩]

end SymplecticGeometry.Floer.BubbleLevelTree

end
