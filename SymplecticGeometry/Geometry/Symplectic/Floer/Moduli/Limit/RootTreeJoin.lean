/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeStable
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootNodeValue
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeJoin

/-!
# The trees of the root components at a point where the limit cylinder does not bubble

Let `v a ν`, for `a` in a finite type `s`, be sphere components of Floer trajectories `x ν`
without parent, attached to the cylinders `j ν` at points whose coordinates, shifted by `τ ν`,
tend to a point `(s₀, t₁)` at which the limit `w` of the shifted cylinders does not bubble. Each
component comes with the merged tree of its limit and of the limits of its descendants, as
`Trajectory.exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`
(`SphereBubbleTree/Forest.lean`) gives it, or has no tree, and then every sum over its
descendants of a function that vanishes on constant maps, such as the energy, is `0`.
This file joins these trees into one tree of spheres rooted at `(s₀, t₁)`.

The root sphere of each of these trees takes at `∞` the value `w (s₀, t₁)`
(`Trajectory.SphereBubbleTreeLimit.w₀_infty_eq_of_parent_eq_none`). So they form a family whose
roots agree at `∞`, which
`SymplecticGeometry.Floer.BubbleLevelTree.exists_isStableAttached_sum_eq_sum_sum`
(`BubbleTreeJoin.lean`) makes into one tree; that tree is then pinned at `(s₀, t₁)`
(`SymplecticGeometry.Floer.BubbleLevelTree.recenter`). Each sphere of that tree is constant or a
sphere of one of the trees, so a property of spheres that constant maps have passes to it, and
the sum over its spheres of any function that vanishes on constant maps is the sum of its sums
over the trees. This holds for all such functions at once, on the same tree, so that the energy
and the spherical class can be read off one tree. The components without a tree, over whose
descendants every such sum is `0`, are left out; if every component is, there is no tree.
`SphereBubbleTree/AllChildren.lean` joins the trees of the children of a sphere component in
the same way.

Besides the sums, the spheres themselves are kept track of: each component comes with a family
of spheres `W a`, such as the spheres of the fixed trees of the component and its descendants,
whose non-constant spheres are those of its tree, or which are all constant when it has no tree.
The non-constant spheres of the joined tree are then those of all the families `W a` together.

The sums are stated through `SymplecticGeometry.Floer.HasSphereSum` (`SphereSum.lean`), and the
statement that every such sum of a component is `0` is `HasSphereSum` over the empty family. The
identification of the non-constant spheres is `SymplecticGeometry.Floer.HasSameSpheres`, also in
`SphereSum.lean`.

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_bubbleLevelTree_or_forall_eq_zero_of_parent_eq_none`:
  the trees of the root components at a point that does not bubble, joined into one tree that
  carries the sums of every function vanishing on constant maps and the non-constant spheres of
  the given families, or every such sum of every component is `0` and its family is constant.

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
pseudoholomorphic. Suppose that every component `a` has a family of spheres `W a` and a value
`D a f` for every function `f` on maps with values in an additive commutative monoid, such that
either there are a tree with attached spheres `U`, whose root sphere takes the value `(L a).w₀ ∞`
at `∞`, on which every level with a constant sphere has at least two children, whose spheres have
the property `Q`, whose non-constant spheres correspond one to one, maps included, to those of
`W a` (`HasSameSpheres`), and over whose spheres every `f` that vanishes on constant maps, such as
the energy or the spherical class, adds up to `D a f`; or every sphere of `W a` is constant and
`D a f = 0` for every such `f`.

Then either there are a single tree `R` rooted at `(s₀, t₁)` with attached spheres `U`, whose root
sphere takes the value `w (s₀, t₁)` at `∞`, on which every level with a constant sphere has at
least two children, whose spheres have the property `Q`, whose non-constant spheres correspond
one to one, maps included, to those of all the families `W a` together, and over whose spheres
every `f` that vanishes on constant maps adds up to `∑ a, D a f`; or, for every `a`, every sphere
of `W a` is constant and `D a f = 0` for every such `f`. -/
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
    {Q : (OnePoint ℂ → M) → Prop} (hQ : ∀ m, Q fun _ ↦ m)
    {D : s → ∀ {B : Type u} [AddCommMonoid B], ((OnePoint ℂ → M) → B) → B}
    {α : s → Type*} {W : (a : s) → α a → OnePoint ℂ → M}
    (hS : ∀ a, (∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
        R.IsStableAttached U ((L a).w₀ ∞) ∧ (∀ X, Q (U X)) ∧ HasSameSpheres U (W a) ∧
          HasSphereSum U (D a)) ∨
      (∀ y, ∃ m, W a y = fun _ ↦ m) ∧ HasSphereSum (Empty.elim : Empty → OnePoint ℂ → M) (D a)) :
    (∃ (R : BubbleLevelTree (s₀, t₁)) (U : R.ι → OnePoint ℂ → M),
        R.IsStableAttached U (w (s₀, t₁)) ∧ (∀ X, Q (U X)) ∧
        HasSameSpheres U (Sigma.uncurry W) ∧ HasSphereSum U fun f ↦ ∑ a, D a f) ∨
      ∀ a, (∀ y, ∃ m, W a y = fun _ ↦ m) ∧
        HasSphereSum (Empty.elim : Empty → OnePoint ℂ → M) (D a) := by
  classical
  -- The components that have a tree.
  set P : s → Prop := fun a ↦ ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
    R.IsStableAttached U ((L a).w₀ ∞) ∧ (∀ X, Q (U X)) ∧ HasSameSpheres U (W a) ∧
      HasSphereSum U (D a)
  -- The value of the limit cylinder at `(s₀, t₁)` is that of every limit sphere at `∞`.
  have hw₀ (a : s) : (L a).w₀ ∞ = w (s₀, t₁) :=
    (L a).w₀_infty_eq_of_parent_eq_none (hL a) (hg a) (hroot a) (hj a) (hs₀ a) (ht₀ a) he he_inj
      hw ht₁ hZ
  choose S V hV hVQ hVW hVsum using fun a : {a // P a} ↦ a.property
  rcases isEmpty_or_nonempty {a // P a} with h0 | _
  · -- No component has a tree.
    exact .inr fun a ↦ (hS a).resolve_left fun h ↦ h0.false ⟨a, h⟩
  -- The trees of the components join into one tree, pinned at `(s₀, t₁)`.
  obtain ⟨R, U, hU, hUV, hUW, hUf⟩ := BubbleLevelTree.exists_isStableAttached_sum_eq_sum_sum S
    (w (s₀, t₁)) fun a ↦ ⟨(hV a).isAttached, (hV a).apply_root_infty.trans (hw₀ a.val),
      (hV a).isStable⟩
  refine .inl ⟨R.recenter (s₀, t₁), U, (BubbleLevelTree.isStableAttached_recenter_iff _).2 hU,
    fun X ↦ ?_, ?_, hasSphereSum_iff.2 fun f hf ↦ ?_⟩
  · -- `Q` passes to the joined tree: each of its spheres is constant or a sphere of a component.
    obtain h | ⟨a, j, h⟩ := hUV X <;> rw [h]
    exacts [hQ _, hVQ a j]
  · -- The non-constant spheres of the joined tree are those of the trees of the components, so
    -- those of the families `W a` of the components with a tree; the other families are constant.
    refine hUW.trans ((HasSameSpheres.sigma hVW).trans ?_)
    refine (hasSameSpheres_sumElim_of_forall_const _ ?_).symm.trans
      (hasSameSpheres_sumElim_sigma_subtype W P)
    rintro ⟨a, y⟩
    exact ((hS a).resolve_left a.property).1 y
  · -- Every sum over the joined tree is the sum of the sums over the trees of the components;
    -- the components without a tree add `0`.
    rw [hUf.sum_eq f hf, ← Fintype.sum_subtype_add_sum_subtype P fun a ↦ D a f,
      Fintype.sum_eq_zero (fun a : {a // ¬P a} ↦ D a f)
        fun a ↦ ((hS a).resolve_left a.property).2.eq_zero_of_isEmpty f hf, add_zero]
    exact Finset.sum_congr rfl fun a _ ↦ (hVsum a).sum_eq f hf

end Trajectory

end SymplecticGeometry.Floer

end
