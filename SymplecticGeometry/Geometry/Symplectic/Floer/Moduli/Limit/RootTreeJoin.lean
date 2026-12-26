/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CollidingNodes
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeReplaceLeaves
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootNodeValue

/-!
# The trees of the root components at a point where the limit cylinder does not bubble

Let `v a ν`, for `a` in a finite type `s`, be distinct sphere components of Floer trajectories
`x ν` without parent, attached to the cylinders `j ν` at points whose coordinates, shifted by
`τ ν`, tend to a point `(s₀, t₁)` at which the limit `w` of the shifted cylinders does not
bubble. Each component comes with the merged tree of its limit and of the limits of its
descendants, as `Trajectory.exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`
(`SphereBubbleTree/Forest.lean`) gives it, or has a total energy `0` over its descendants and no
tree. This file joins these trees into one tree of spheres rooted at `(s₀, t₁)`.

* With no component that has a tree, every total energy is `0` and there is no tree.
* A single component with a tree gives its own tree, pinned at `(s₀, t₁)`
  (`SymplecticGeometry.Floer.BubbleLevelTree.recenter`): its root sphere takes at `∞` the value
  `w (s₀, t₁)` by `Trajectory.SphereBubbleTreeLimit.w₀_infty_eq_of_parent_eq_none`.
* Several components with a tree come, along a subsequence, with the tree `P` of rescaled
  differences of their shifted attachment points that
  `Trajectory.exists_strictMono_bubbleLevelTree_of_parent_eq_none` (`CollidingNodes.lean`)
  gives; its leaves are the components. Put the constant sphere at `w (s₀, t₁)` on every
  constant level of `P`, and replace each leaf by the tree of its component
  (`SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves`). Every root sphere takes the value
  `w (s₀, t₁)` at `∞`, so the spheres stay attached; every constant level of `P` has at least two
  children (`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.two_le_natCard`), and no
  level loses children, so the new tree is as stable as the trees of the components; and the
  constant levels add nothing to a sum, such as the energy, of a function that vanishes on
  constant maps (`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.exists_replaceLeaves`).

The components whose total energy is `0` are left out. The trees are data of the limits, so the
statement does not mention the subsequence along which `P` is found. This is the cylinder
version of the children of a sphere component that meet at a point of its limit that does not
bubble (`BubbleTreeHang/Levels.lean`), without a level below the constant levels.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.exists_replaceLeaves`: the leaves of
  a tree of rescaled differences replaced by trees of spheres whose roots take one value at `∞`,
  the constant levels carrying the constant sphere at that value.
* `SymplecticGeometry.Floer.Trajectory.exists_bubbleLevelTree_or_forall_eq_zero_of_parent_eq_none`:
  the trees of the root components at a point that does not bubble, joined into one tree, or
  every component has total energy `0`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology TauCeti NodalGluing
open scoped Manifold

namespace SymplecticGeometry.Floer

namespace BubbleLevelTree

variable {w₀ w₁ : ℝ × ℝ} {s : Type} {M : Type*}

/-- **The leaves of a tree of rescaled differences, replaced by trees of spheres.** Let `P` be a
tree of rescaled differences whose leaves are the elements of a finite type `s`, and let each
`a : s` come with a tree `S a` of attached spheres `V a` whose root sphere takes the value `m` at
`∞`. Then there is a tree `R`, with its root at the same point as `P`, and spheres `U` on it, such
that

* the spheres `U` are attached, and the root sphere is the constant map at `m`;
* every sphere of `R` is the constant map at `m` or a sphere `V a j`;
* a level of `R` with a constant sphere has at least two children when this holds on every `S a`;
* the sum over the spheres of `R` of a function that vanishes on constant maps is the sum of its
  sums over the spheres of the `S a`.

It is `P` with each leaf `a` replaced by `S a` (`replaceLeaves`), with the constant sphere at `m`
on the constant levels of `P`. -/
theorem IsRescalingTree.exists_replaceLeaves [Fintype s] {P : BubbleLevelTree w₀}
    {z : s → ℕ → ℝ × ℝ} {q : ℝ × ℝ} {φ : ℕ → ℕ} {e : s ↪ P.ι} {c : P.ι → ℕ → ℝ × ℝ}
    {ε : P.ι → ℕ → ℝ} (hP : P.IsRescalingTree z q φ e c ε) {S : s → BubbleLevelTree w₁}
    {V : ∀ a, (S a).ι → OnePoint ℂ → M} (hV : ∀ a, (S a).IsAttached (V a)) {m : M}
    (hm : ∀ a, V a (S a).root ∞ = m) :
    ∃ (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M),
      R.IsAttached U ∧ U R.root = (fun _ ↦ m) ∧ (∀ x, U x = (fun _ ↦ m) ∨ ∃ a j, U x = V a j) ∧
      ((∀ a j, (∀ z z', V a j z = V a j z') → 2 ≤ Nat.card {r // (S a).parent r = Option.some j}) →
        ∀ x, (∀ z z', U x z = U x z') → 2 ≤ Nat.card {r // R.parent r = Option.some x}) ∧
      ∀ {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β), (∀ m, f (fun _ ↦ m) = 0) →
        ∑ x, f (U x) = ∑ a, ∑ j, f (V a j) := by
  have hl : ∀ a, e a ≠ P.root := fun a h ↦ hP.root_notMem_range ⟨a, h⟩
  refine ⟨P.replaceLeaves e hl hP.parent_ne_some_apply S,
    replaceLeavesSphere (fun _ _ ↦ m) V,
    isAttached_replaceLeavesSphere (P.isAttached_const m) hV hm, replaceLeavesSphere_root _ _,
    fun x ↦ ?_, fun hS x hx ↦ two_le_natCard_replaceLeaves_of_replaceLeavesSphere_eq x
      (fun i hi _ _ ↦ hP.two_le_natCard hi) hS hx, fun f hf ↦ ?_⟩
  · induction x using replaceLeaves_induction with
    | inl i hi => exact .inl (replaceLeavesSphere_replaceLeavesInl _ _ i hi)
    | inr a j => exact .inr ⟨a, j, replaceLeavesSphere_replaceLeavesInr _ _ a j⟩
  · simpa [hf] using sum_replaceLeavesSphere_add_sum (l := e) (hl := hl)
      (hleaf := hP.parent_ne_some_apply) f (fun _ _ ↦ m) V

end BubbleLevelTree

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {F : Type*} [NormedAddCommGroup F] {n : ℕ} {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)} {s : Type} [Fintype s]
  {v : s → ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : s → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ} {δ η : s → ℝ}

namespace Trajectory

/-- **The trees of the root components at a point that does not bubble, joined.** Let `v a k`,
for `a` in a finite type `s`, be distinct components of `x k` without parent, all attached to the
cylinder `j k`, at points whose coordinates `(s_{a,k}, t_{a,k})` satisfy `s_{a,k} - τ k → s₀` and
`t_{a,k} → t₀`. Read `v a k` through `g a k`, which takes `∞` to the node of `v a k` toward the
cylinder, with a limit `L a` that does not bubble at `∞`. Let the shifted cylinders
`(s, t) ↦ (x k).cylinderMap (j k) (τ k + s, t)` converge to `w` off the translates `Z + (0, m)`
of a finite set `Z`, locally uniformly after the continuous injective map `e`, and let `(s₀, t₁)`
not be such a translate, for a lift `t₁ ∈ ℝ` of `t₀`.

Let `Q` be a property of maps that every constant map has, such as being smooth and
pseudoholomorphic, `f` a function on maps that vanishes on constant maps, such as the energy, and
suppose that every component `a` has a value `E a` such that either there are a tree with
attached spheres `U`, whose root sphere takes the value `(L a).w₀ ∞` at `∞`, on which every level
with a constant sphere has at least two children, whose spheres have the property `Q`, and over
whose spheres `f` adds up to `E a`; or `E a = 0`.

Then either there are a tree `R` rooted at `(s₀, t₁)` with attached spheres `U`, whose root
sphere takes the value `w (s₀, t₁)` at `∞`, on which every level with a constant sphere has at
least two children, whose spheres have the property `Q`, and over whose spheres `f` adds up to
`∑ a, E a`; or `E a = 0` for every `a`. -/
theorem exists_bubbleLevelTree_or_forall_eq_zero_of_parent_eq_none
    (L : ∀ a, SphereBubbleTreeLimit e (δ a) (η a) x (v a) (g a))
    (hL : ∀ a, (0 : ℝ × ℝ) ∉ (L a).atInfty.Z)
    (hg : ∀ a k, g a k ∞ = (flagPoint (x k).domain.data ((x k).domain.parentDart (v a k))).2)
    (hv : ∀ k, Injective (v · k)) (hroot : ∀ a k, (x k).domain.parent (v a k) = none)
    {j : ∀ k, Fin ((x k).domain.length + 1)} (hj : ∀ a k, (x k).domain.attachedIndex (v a k) = j k)
    {τ : ℕ → ℝ} {s₀ : ℝ} {t₀ : AddCircle (1 : ℝ)}
    (hs₀ : ∀ a, Tendsto (fun k ↦ (cylinderCoord ((x k).domain.attachmentPoint (v a k))).1 - τ k)
      atTop (𝓝 s₀))
    (ht₀ : ∀ a, Tendsto (fun k ↦ (cylinderCoord ((x k).domain.attachmentPoint (v a k))).2) atTop
      (𝓝 t₀))
    (he : Continuous e) (he_inj : Injective e) {Z : Finset (ℝ × ℝ)} {w : ℝ × ℝ → M}
    (hw : TendstoLocallyUniformlyOn
      (fun k ↦ e ∘ fun y : ℝ × ℝ ↦ (x k).cylinderMap (j k) (τ k + y.1, y.2)) (e ∘ w) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    {t₁ : ℝ} (ht₁ : (t₁ : AddCircle (1 : ℝ)) = t₀) (hZ : (s₀, Int.fract t₁) ∉ Z)
    {Q : (OnePoint ℂ → M) → Prop} (hQ : ∀ m, Q fun _ ↦ m) {B : Type*} [AddCommMonoid B]
    {f : (OnePoint ℂ → M) → B} (hf : ∀ m, f (fun _ ↦ m) = 0) {E : s → B}
    (hS : ∀ a, (∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
        R.IsAttached U ∧ U R.root ∞ = (L a).w₀ ∞ ∧
        (∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}) ∧
        (∀ X, Q (U X)) ∧ ∑ X, f (U X) = E a) ∨ E a = 0) :
    (∃ (R : BubbleLevelTree (s₀, t₁)) (U : R.ι → OnePoint ℂ → M),
        R.IsAttached U ∧ U R.root ∞ = w (s₀, t₁) ∧
        (∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}) ∧
        (∀ X, Q (U X)) ∧ ∑ X, f (U X) = ∑ a, E a) ∨ ∀ a, E a = 0 := by
  classical
  -- The components that have a tree; the others add `0` to the sum.
  set P : s → Prop := fun a ↦ ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
    R.IsAttached U ∧ U R.root ∞ = (L a).w₀ ∞ ∧
    (∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}) ∧
    (∀ X, Q (U X)) ∧ ∑ X, f (U X) = E a
  have hsum : ∑ a, E a = ∑ a : {a // P a}, E a := by
    rw [← Fintype.sum_subtype_add_sum_subtype P E,
      Fintype.sum_eq_zero (fun a : {a // ¬P a} ↦ E a) fun a ↦ (hS a).resolve_left a.property,
      add_zero]
  -- The value of the limit cylinder at `(s₀, t₁)` is that of every limit sphere at `∞`.
  have hw₀ (a : s) : (L a).w₀ ∞ = w (s₀, t₁) :=
    (L a).w₀_infty_eq_of_parent_eq_none (hL a) (hg a) (hroot a) (hj a) (hs₀ a) (ht₀ a) he he_inj
      hw ht₁ hZ
  choose S V hV hVr hVS hVQ hVsum using fun a : {a // P a} ↦ a.property
  rcases isEmpty_or_nonempty {a // P a} with h0 | ⟨⟨a, ha⟩⟩
  · -- No component has a tree.
    exact .inr fun a ↦ (hS a).resolve_left fun h ↦ h0.false ⟨a, h⟩
  rcases subsingleton_or_nontrivial {a // P a} with hsub | hnt
  · -- One component has a tree: it is the joined tree.
    refine .inl ⟨(S ⟨a, ha⟩).recenter (s₀, t₁), V ⟨a, ha⟩,
      (BubbleLevelTree.isAttached_recenter_iff ..).2 (hV _), (hVr _).trans (hw₀ a), hVS _,
      hVQ _, ?_⟩
    rw [hsum, Fintype.sum_subsingleton (fun b : {a // P a} ↦ E b) ⟨a, ha⟩]
    exact hVsum _
  · -- Several components have a tree: hang them below the tree of rescaled differences.
    obtain ⟨y, -, φ, -, T, ι, c, ε, hT, -⟩ :=
      exists_strictMono_bubbleLevelTree_of_parent_eq_none (s := {a // P a})
        (fun a ↦ L a.val) (fun a ↦ hL a.val) (fun a ↦ hg a.val) (fun k ↦ (hv k).comp
          Subtype.val_injective) (fun a ↦ hroot a.val) (fun a ↦ hj a.val) (fun a ↦ hs₀ a.val)
        (fun a ↦ ht₀ a.val) he he_inj hw ht₁ hZ
    obtain ⟨R, U, hUA, hUr, hU, hUS, hUf⟩ :=
      hT.exists_replaceLeaves hV (m := w (s₀, t₁)) fun a ↦ (hVr a).trans (hw₀ a.val)
    refine .inl ⟨R, U, hUA, by rw [hUr], hUS hVS, fun X ↦ ?_, ?_⟩
    · obtain h | ⟨a, j, h⟩ := hU X <;> rw [h]
      exacts [hQ _, hVQ a j]
    · rw [hUf f hf, hsum]
      exact Finset.sum_congr rfl fun a _ ↦ hVsum a

end Trajectory

end SymplecticGeometry.Floer

end
