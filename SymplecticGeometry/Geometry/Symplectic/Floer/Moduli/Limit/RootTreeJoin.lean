/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootNodeValue
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeJoin

/-!
# The trees of the root components at a point where the limit cylinder does not bubble

Let `v a ν`, for `a` in a finite type `s`, be sphere components of Floer trajectories `x ν`
without parent, attached to the cylinders `j ν` at points whose coordinates, shifted by `τ ν`,
tend to a point `(s₀, t₁)` at which the limit `w` of the shifted cylinders does not bubble. Each
component comes with the merged tree of its limit and of the limits of its descendants, as
`Trajectory.exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`
(`SphereBubbleTree/Forest.lean`) gives it, or has a total energy `0` over its descendants and no
tree. This file joins these trees into one tree of spheres rooted at `(s₀, t₁)`.

The root sphere of each of these trees takes at `∞` the value `w (s₀, t₁)`
(`Trajectory.SphereBubbleTreeLimit.w₀_infty_eq_of_parent_eq_none`). So they form a family whose
roots agree at `∞`, which
`SymplecticGeometry.Floer.BubbleLevelTree.exists_isAttached_sum_eq_sum_sum`
(`BubbleTreeJoin.lean`) makes into one tree; that tree is then pinned at `(s₀, t₁)`
(`SymplecticGeometry.Floer.BubbleLevelTree.recenter`). A property of spheres that constant maps
have passes to it by `SymplecticGeometry.Floer.BubbleLevelTree.forall_of_forall_sum_eq_sum_sum`.
The components whose total energy is `0` are left out; if every component is, there is no tree.
`SphereBubbleTree/AllChildren.lean` joins the trees of the children of a sphere component in
the same way.

## Main results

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

universe u

namespace SymplecticGeometry.Floer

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
for `a` in a finite type `s`, be components of `x k` without parent, all attached to the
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
    (hroot : ∀ a k, (x k).domain.parent (v a k) = none)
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
    {Q : (OnePoint ℂ → M) → Prop} (hQ : ∀ m, Q fun _ ↦ m) {B : Type u} [AddCommMonoid B]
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
  rcases isEmpty_or_nonempty {a // P a} with h0 | _
  · -- No component has a tree.
    exact .inr fun a ↦ (hS a).resolve_left fun h ↦ h0.false ⟨a, h⟩
  -- The trees of the components join into one tree, pinned at `(s₀, t₁)`.
  obtain ⟨R, U, hUr, hUA, hUS, hUf⟩ := BubbleLevelTree.exists_isAttached_sum_eq_sum_sum S
    (w (s₀, t₁)) hV (fun a ↦ (hVr a).trans (hw₀ a.val)) hVS
  refine .inl ⟨R.recenter (s₀, t₁), U, (BubbleLevelTree.isAttached_recenter_iff ..).2 hUA, hUr,
    hUS, fun X ↦ ?_, ?_⟩
  · -- `Q` passes to the joined tree. The sums of `hUf` live in the universe of `B`, so count in
    -- `ULift ℕ` and come down to `ℕ` through `AddEquiv.ulift`, which is `ULift.down`.
    have hdown {ι : Type} (t : Finset ι) (g : ι → ULift.{u} ℕ) :
        (∑ i ∈ t, g i).down = ∑ i ∈ t, (g i).down :=
      map_sum AddEquiv.ulift g t
    refine BubbleLevelTree.forall_of_forall_sum_eq_sum_sum (C := range fun m _ ↦ m)
      (fun G hG ↦ ?_) (by rintro _ ⟨m, rfl⟩; exact hQ m) hVQ X
    simpa only [hdown] using congrArg ULift.down (hUf (β := ULift.{u} ℕ) (fun w ↦ ULift.up (G w))
      fun m ↦ ULift.ext (hG _ (mem_range_self m)))
  · rw [hUf f hf, hsum]
    exact Finset.sum_congr rfl fun a _ ↦ hVsum a

end Trajectory

end SymplecticGeometry.Floer

end
