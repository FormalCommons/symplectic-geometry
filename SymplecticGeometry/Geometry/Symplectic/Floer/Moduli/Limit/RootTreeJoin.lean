/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeStable
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootNodeValue
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ReplaceLeavesEmbedding
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CollidingNodes

/-!
# The trees of the root components at a point where the limit cylinder does not bubble

Let `v a ν`, for `a` in a finite type `s`, be distinct sphere components of Floer trajectories
`x ν` without parent, attached to the cylinders `j ν` at points whose coordinates, shifted by
`τ ν`, tend to a point `(s₀, t₁)` at which the limit `w` of the shifted cylinders does not bubble.
Each component comes with the merged tree of its limit and of the limits of its descendants, as
`Trajectory.exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`
(`SphereBubbleTree/Forest.lean`) gives it, or has no tree, and then every sphere of its
descendants is constant.
This file joins these trees into one tree of spheres rooted at `(s₀, t₁)`, built from the sequence.

The root sphere of each of these trees takes at `∞` the value `w (s₀, t₁)`
(`Trajectory.SphereBubbleTreeLimit.w₀_infty_eq_of_parent_eq_none`). A single tree is pinned at
`(s₀, t₁)` (`SymplecticGeometry.Floer.BubbleLevelTree.recenter`). When there are several, the
shifted attachment points of their components come together at `(s₀, t₁)`, and the speeds at
which they do so arrange, along a subsequence, into a tree of rescaled differences
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`), given by
`Trajectory.exists_strictMono_bubbleLevelTree_of_parent_eq_none` (`CollidingNodes.lean`). Its
leaves are the components; they are replaced by the trees of the components
(`SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves`), as
`SymplecticGeometry.Floer.BubbleLevelTree.hang` does at a point of a level where several points
meet, and its other levels carry the constant map at `w (s₀, t₁)`: these are the ghost spheres of
the limit at `(s₀, t₁)` (McDuff–Salamon, proof of Theorem 5.3.1). So every level of the joined
tree is a level of the tree of one component, with its sphere, or a constant level of a tree of
rescaled differences of the shifted attachment points.

The components without a tree, all of whose spheres are constant, are left out, of the tree of
rescaled differences too; if every component is, there is no tree.

The spheres themselves are kept track of: each component comes with a family of spheres `W a`,
such as the spheres of the fixed trees of the component and its descendants, whose non-constant
spheres are those of its tree, or which are all constant when it has no tree. The non-constant
spheres of the joined tree are then those of all the families `W a` together. This
identification is `SymplecticGeometry.Floer.HasSameSpheres` (`SphereSum.lean`). It gives the
sum over the spheres of the joined tree of every function that vanishes on constant maps, such as
the energy or the spherical class, all on the same tree
(`SymplecticGeometry.Floer.HasSameSpheres.hasSphereSum`).

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_bubbleLevelTree_or_forall_const_of_parent_eq_none`:
  the trees of the root components at a point that does not bubble, joined along a subsequence
  through the tree of rescaled differences of their shifted attachment points into one tree that
  carries the non-constant spheres of the given families, or the family of every component is
  constant.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology TauCeti NodalGluing
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {F : Type*} [NormedAddCommGroup F] {n : ℕ} {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)} {s : Type} [Finite s]
  {v : s → ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : s → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ} {δ η : s → ℝ}

namespace Trajectory

/-- **The trees of the root components at a point that does not bubble, joined through the tree
of rescaled differences of their attachment points.** Let `v a k`, for `a` in a finite type `s`,
be distinct components of `x k` without parent, all attached to the cylinder `j k`, at points
whose coordinates `(s_{a,k}, t_{a,k})` satisfy `s_{a,k} - τ k → s₀` and `t_{a,k} → t₀`. Read
`v a k` through `g a k`, which takes `∞` to the node of `v a k` toward the cylinder, with a limit
`L a` that does not bubble at `∞`. Let the shifted cylinders
`(s, t) ↦ (x k).cylinderMap (j k) (τ k + s, t)` converge to `w` off the translates `Z + (0, m)`
of a finite set `Z`, locally uniformly after the continuous injective map `e`, and let `(s₀, t₁)`
not be such a translate, for a lift `t₁ ∈ ℝ` of `t₀`.

Let `Q` be a property of maps that every constant map has, such as being smooth and
pseudoholomorphic. Suppose that every component `a` has a family of spheres `W a` such that
either there are a tree with attached spheres, whose root sphere takes the value `(L a).w₀ ∞`
at `∞`, on which every level with a constant sphere has at least two children, whose spheres have
the property `Q`, and whose non-constant spheres correspond one to one, maps included, to those
of `W a` (`HasSameSpheres`); or every sphere of `W a` is constant.

Then either, for every `a`, every sphere of `W a` is constant; or there are:

* a set `κ` of components, each with such a tree `S a` with spheres `V a`, every component
  outside `κ` having only constant spheres in `W a`;
* a tree `R` rooted at `(s₀, t₁)` with attached spheres `U`, whose root sphere takes the value
  `w (s₀, t₁)` at `∞`, on which every level with a constant sphere has at least two children,
  whose spheres have the property `Q`, whose non-constant spheres correspond one to one, maps
  included, to those of all the families `W a` together, and in which each `S a` is a full
  subtree, with its spheres, through `ιS a` (`IsFullSubtreeEmbedding`);

such that either `κ` has at most one element and every level of `R` is a level of the tree `S a`
of one component `a`; or `κ` has at least two elements, and there are lifts `y a k ∈ ℝ × ℝ` of
the shifted coordinates `(s_{a,k} - τ k, t_{a,k})` of the components in `κ`, a subsequence `φ`,
and a tree `P` of rescaled differences of the points `y a` along `φ`, tending to `(s₀, t₁)`
(`BubbleLevelTree.IsRescalingTree`), such that `R` is `P` with the leaf of each `a` replaced by
`S a` (`BubbleLevelTree.IsReplaceLeavesEmbedding`): the levels of `P` other than its leaves embed
in `R` through `ιP` with the constant sphere at `w (s₀, t₁)`, the root of `P` going to the root of
`R`, a child to a child, with the bubbling points; the root of each `S a` takes the place of the
leaf of `a` in `P`; the images of the trees `S a` meet neither each other nor those of the levels
of `P`; and every level of `R` is a level of some `S a` or of `P`.

The components outside `κ` are left out of `P` as well. All the spheres that they and their
descendants leave in the limit are constant, so they add no sphere that the identification of
non-constant spheres needs; kept as leaves of `P`, they would carry constant spheres without
children, and the tree would not be stable. -/
theorem exists_bubbleLevelTree_or_forall_const_of_parent_eq_none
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
    {Q : (OnePoint ℂ → M) → Prop} (hQ : ∀ m, Q fun _ ↦ m)
    {α : s → Type*} {W : (a : s) → α a → OnePoint ℂ → M}
    (hS : ∀ a, (∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
        R.IsStableAttached U ((L a).w₀ ∞) ∧ (∀ X, Q (U X)) ∧ HasSameSpheres U (W a)) ∨
      ∀ y, ∃ m, W a y = fun _ ↦ m) :
    (∃ (κ : Set s) (S : κ → BubbleLevelTree 0) (V : ∀ a, (S a).ι → OnePoint ℂ → M),
      (∀ a, (S a).IsStableAttached (V a) ((L a).w₀ ∞) ∧ (∀ X, Q (V a X)) ∧
        HasSameSpheres (V a) (W a)) ∧
      (∀ a ∉ κ, ∀ y, ∃ m, W a y = fun _ ↦ m) ∧
      ∃ (R : BubbleLevelTree (s₀, t₁)) (U : R.ι → OnePoint ℂ → M) (ιS : ∀ a, (S a).ι ↪ R.ι),
      R.IsStableAttached U (w (s₀, t₁)) ∧ (∀ X, Q (U X)) ∧ HasSameSpheres U (Sigma.uncurry W) ∧
      (∀ a, R.IsFullSubtreeEmbedding U (S a) (V a) (ιS a)) ∧
      ((Subsingleton κ ∧ ∃ a, ∀ X, ∃ i, X = ιS a i) ∨
        Nontrivial κ ∧ ∃ y : κ → ℕ → ℝ × ℝ,
          (∀ a k, (y a k).1 = (cylinderCoord ((x k).domain.attachmentPoint (v a k))).1 - τ k ∧
            ((y a k).2 : AddCircle (1 : ℝ)) =
              (cylinderCoord ((x k).domain.attachmentPoint (v a k))).2) ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∃ (P : BubbleLevelTree (s₀, t₁)) (ι : κ ↪ P.ι) (c : P.ι → ℕ → ℝ × ℝ)
            (ε : P.ι → ℕ → ℝ), P.IsRescalingTree y (s₀, t₁) φ ι c ε ∧
          ∃ ιP, R.IsReplaceLeavesEmbedding U P ι (w (s₀, t₁)) V ιS ιP)) ∨
      ∀ a y, ∃ m, W a y = fun _ ↦ m := by
  classical
  -- The components that have a tree.
  set κ : Set s := {a | ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
    R.IsStableAttached U ((L a).w₀ ∞) ∧ (∀ X, Q (U X)) ∧ HasSameSpheres U (W a)}
  -- The value of the limit cylinder at `(s₀, t₁)` is that of every limit sphere at `∞`.
  have hw₀ (a : s) : (L a).w₀ ∞ = w (s₀, t₁) :=
    (L a).w₀_infty_eq_of_parent_eq_none (hL a) (hg a) (hroot a) (hj a) (hs₀ a) (ht₀ a) he he_inj
      hw ht₁ hZ
  choose S V hV hVQ hVW using fun a : κ ↦ a.property
  have hconst (a : s) (ha : a ∉ κ) : ∀ y, ∃ m, W a y = fun _ ↦ m := (hS a).resolve_left ha
  rcases isEmpty_or_nonempty κ with h0 | ⟨⟨a₀⟩⟩
  · -- No component has a tree.
    exact .inr fun a ↦ hconst a fun h ↦ h0.false ⟨a, h⟩
  have hSW : HasSameSpheres (Sigma.uncurry V) (Sigma.uncurry W) :=
    (HasSameSpheres.sigma hVW).trans (hasSameSpheres_sigma_subtype_of_forall_const W hconst)
  have hVm (a : κ) : (S a).IsStableAttached (V a) (w (s₀, t₁)) :=
    ⟨(hV a).isAttached, (hV a).apply_root_infty.trans (hw₀ a.val), (hV a).isStable⟩
  rcases subsingleton_or_nontrivial κ with hκ1 | hκ2
  · -- A single tree is pinned at `(s₀, t₁)`.
    refine .inl ⟨κ, fun _ ↦ S a₀, fun _ ↦ V a₀, fun a ↦ ?_, hconst, (S a₀).recenter (s₀, t₁),
      V a₀, fun _ ↦ Embedding.refl _, (BubbleLevelTree.isStableAttached_recenter_iff _).2 (hVm a₀),
      hVQ a₀, ?_, fun _ ↦ (BubbleLevelTree.isFullSubtreeEmbedding_recenter_iff _).1 (.refl _ _),
      .inl ⟨hκ1, a₀, fun X ↦ ⟨X, rfl⟩⟩⟩
    · obtain rfl := Subsingleton.elim a a₀
      exact ⟨hV a, hVQ a, hVW a⟩
    · refine (hasSameSpheres_comp_of_injective (Sigma.uncurry V) sigma_mk_injective ?_).trans hSW
      rintro ⟨a, i⟩ -
      obtain rfl := Subsingleton.elim a a₀
      exact ⟨i, rfl⟩
  · -- Several trees replace the leaves of the tree of rescaled differences of their points.
    obtain ⟨y, hy, φ, hφ, P, ι, c, ε, hP, -⟩ := exists_strictMono_bubbleLevelTree_of_parent_eq_none
      (s := κ) (v := fun a ↦ v a) (fun a ↦ L a) (fun a ↦ hL a) (fun a ↦ hg a)
      (fun k ↦ (hv k).comp Subtype.val_injective) (fun a ↦ hroot a) (fun a ↦ hj a)
      (fun a ↦ hs₀ a) (fun a ↦ ht₀ a) he he_inj hw ht₁ hZ
    have := Fintype.ofFinite κ
    have hl (a : κ) : ι a ≠ P.root := fun h ↦ hP.root_notMem_range ⟨a, h⟩
    have hR := BubbleLevelTree.isReplaceLeavesEmbedding_replaceLeaves P ι hl
      hP.parent_ne_some_apply S V (w (s₀, t₁)) fun _ ↦ hP.two_le_natCard
    refine .inl ⟨κ, S, V, fun a ↦ ⟨hV a, hVQ a, hVW a⟩, hconst, _, _, _,
      ⟨BubbleLevelTree.isAttached_replaceLeavesSphere (BubbleLevelTree.isAttached_const P _)
        (fun a ↦ (hVm a).isAttached) fun a ↦ (hVm a).apply_root_infty,
        by rw [BubbleLevelTree.replaceLeavesSphere_root],
        ⟨fun X hX ↦ BubbleLevelTree.two_le_natCard_replaceLeaves_of_replaceLeavesSphere_eq X
          (fun _ hi _ _ ↦ hP.two_le_natCard hi) (fun a ↦ (hVm a).isStable) hX⟩⟩,
      fun X ↦ ?_, ?_, hR.inr, .inr ⟨hκ2, y, hy, φ, hφ, P, ι, c, ε, hP, _, hR⟩⟩
    · -- `Q` passes to the joined tree: each of its spheres is constant or a sphere of a component.
      rcases hR.exists_eq X with ⟨a, i, rfl⟩ | ⟨p, rfl⟩
      · rw [(hR.inr a).sphere_eq]
        exact hVQ a i
      · rw [hR.sphere_eq]
        exact hQ _
    · -- The constant levels carry constant spheres, so only the spheres of the `S a` count.
      refine ((BubbleLevelTree.hasSameSpheres_replaceLeavesSphere _ V).trans
        (hasSameSpheres_comp_of_injective _ Sum.inr_injective fun z hz ↦ ?_).symm).trans hSW
      rcases z with z | z
      exacts [(hz _ rfl).elim, ⟨z, rfl⟩]

end Trajectory

end SymplecticGeometry.Floer

end
