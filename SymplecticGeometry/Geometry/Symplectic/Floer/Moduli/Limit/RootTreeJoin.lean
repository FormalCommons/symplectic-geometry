/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeLevelSources
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeStable
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootNodeValue
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RescalingTreeJoin
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Topology.Circle.AddCircle

/-!
# The trees of the root components at a point where the limit cylinder does not bubble

Let `v a ν`, for `a` in a finite type `s`, be distinct sphere components of Floer trajectories
`x ν` without parent, attached to the cylinders `j ν` at points whose coordinates, shifted by
`τ ν`, are given lifts `y a ν ∈ ℝ × ℝ` that tend to a point `(s₀, t₁)` at which the limit `w` of
the shifted cylinders does not bubble. The components with a property `P` come with given trees,
such as the merged tree of the limit of the component and of the limits of its descendants that
`Trajectory.exists_pos_forall_exists_strictMono_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`
(`SphereBubbleTree/Forest.lean`) gives; for the others every sphere of the family `W a` below
is constant. This file joins the given trees into one tree of spheres rooted at `(s₀, t₁)`, built
from the sequence, in which each given tree is a full subtree, and says where every level of the
joined tree comes from.

The root sphere of each of these trees takes at `∞` the value `w (s₀, t₁)`
(`Trajectory.SphereBubbleTreeLimit.w₀_infty_eq_of_parent_eq_none`). The lifts of the shifted
attachment points of distinct components are distinct
(`TrajectoryDomain.injective_of_cylinderCoord_attachmentPoint_eq`, `Trajectory/Coordinates.lean`),
and
`SymplecticGeometry.Floer.BubbleLevelTree.exists_isStableAttached_isFullSubtreeEmbedding`
(`RescalingTreeJoin.lean`) joins the trees. A single tree is pinned at `(s₀, t₁)`
(`SymplecticGeometry.Floer.BubbleLevelTree.recenter`). When there are several, the speeds at
which the points come together arrange, along a subsequence, into a tree of rescaled differences
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`). Its
leaves are the components; they are replaced by the trees of the components
(`SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves`), as
`SymplecticGeometry.Floer.BubbleLevelTree.hang` does at a point of a level where several points
meet, and its other levels carry the constant map at `w (s₀, t₁)`: these are the ghost spheres of
the limit at `(s₀, t₁)` (McDuff–Salamon, proof of Theorem 5.3.1). So every level of the joined
tree is a level of the tree of one component, with its sphere, or a constant level of a tree of
rescaled differences whose points are exactly the lifts `y a` of the components with a tree, as
the join states; the theorems record that every such lift is a point of that tree
(`SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevelWithPoints`,
`BubbleTreeLevelSources.lean`).

The components without a tree, all of whose spheres are constant, are left out, of the tree of
rescaled differences too; the theorem asks that at least one component has a tree.

The spheres themselves are kept track of: each component comes with a family of spheres `W a`,
such as the spheres of the fixed trees of the component and its descendants, whose non-constant
spheres are those of its tree, or which are all constant when it has no tree. The non-constant
spheres of the joined tree are then those of all the families `W a` together. This
identification is `SymplecticGeometry.Floer.HasSameSpheres` (`SphereSum.lean`). It gives the
sum over the spheres of the joined tree of every function that vanishes on constant maps, such as
the energy or the spherical class, all on the same tree
(`SymplecticGeometry.Floer.HasSameSpheres.hasSphereSum`).

The point `(s₀, t₁)` has infinitely many lifts `(s₀, t₁ + m)`, `m` an integer, at which the
same components meet. The trees are joined once, at `(s₀, t₁)`, and the joined tree serves every
lift: pinned at the lift (`SymplecticGeometry.Floer.BubbleLevelTree.recenter`), with its constant
levels carried to the lifts `y a` translated by the same integer
(`SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevelWithPoints.add_const`), so that
one subsequence serves all the lifts.

## Main results

* `Trajectory.exists_bubbleLevelTree_isConstRescaledLevel_of_parent_eq_none`: given trees of
  the root components at a point that does not bubble, joined along a subsequence into one tree
  that carries the non-constant spheres of the given families and contains each given tree as a
  full subtree, every level of which is a level of a given tree or a constant level of a tree of
  rescaled differences of the given lifts, which has each of these lifts as a point, with the
  constant sphere at the value of the limit cylinder at its base point.
* `Trajectory.exists_strictMono_forall_bubbleLevelTree_isConstRescaledLevel_add_of_parent_eq_none`:
  the same at every lift of the point at once, along one refinement of a given subsequence along
  which the levels of the given trees are accounted for.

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

/-- **The given trees of the root components at a point that does not bubble, joined, with the
source of every level.** Let `v a k`, for `a` in a finite type `s`, be distinct components of `x k`
without parent, all attached to the cylinder `j k`, at points with coordinates
`(τ k + (y a k).1, (y a k).2)`, for points `y a k ∈ ℝ × ℝ` that tend to `(s₀, t₁)`
(`TrajectoryDomain.IsAttachmentLift`). Read `v a k`
through `g a k`, which takes `∞` to the node of `v a k` toward the cylinder, with a limit `L a`
that does not bubble at `∞`. Let the shifted cylinders
`(s, t) ↦ (x k).cylinderMap (j k) (τ k + s, t)` converge to `w` off the translates `Z + (0, m)`
of a finite set `Z`, locally uniformly after the continuous injective map `e`, and let `(s₀, t₁)`
not be such a translate.

Let `Q` be a property of maps that every constant map has, such as being smooth and
pseudoholomorphic, and let every component `a` have a family of spheres `W a`. Let `P` be a
property of the components, at least one of which has it. Each component `a` with `P a` has a
tree `S a` with attached spheres `V a`, whose root sphere takes the value `(L a).w₀ ∞` at `∞`, on
which every level with a constant sphere has at least two children, whose spheres have the
property `Q`, and whose non-constant spheres correspond one to one, maps included, to those of
`W a` (`HasSameSpheres`); for each component without `P`, every sphere of `W a` is constant.

Then there are a strictly increasing `φ` and a tree `R` rooted at `(s₀, t₁)` with attached spheres
`U`, whose root sphere takes the value `w (s₀, t₁)` at `∞`, on which every level with a constant
sphere has at least two children, whose spheres have the property `Q`, whose non-constant spheres
correspond one to one, maps included, to those of all the families `W a` together, and in which
each `S a` is a full subtree, with its spheres, through `ιS a` (`IsFullSubtreeEmbedding`), such
that every level of `R` is the image of a level of some `S a`, or a constant level of a tree of
rescaled differences along `φ` whose points are among the `y a` with `P a` and include every
such `y a` (`BubbleLevelTree.IsConstRescaledLevelWithPoints`), whose constant sphere takes the
value of `w` at the base point of that tree.

In the proof, a single tree `S a` is pinned at `(s₀, t₁)`; when at least two components have
`P`, `R` is the tree of rescaled differences of their points `y a` with its leaves replaced by
the trees `S a`
(`BubbleLevelTree.exists_isStableAttached_isFullSubtreeEmbedding`). The components without `P`
are left out of it: kept as leaves, they would carry constant spheres without children, and the
tree would not be stable. -/
theorem exists_bubbleLevelTree_isConstRescaledLevel_of_parent_eq_none
    (L : ∀ a, SphereBubbleTreeLimit e (δ a) (η a) x (v a) (g a))
    (hL : ∀ a, (0 : ℝ × ℝ) ∉ (L a).atInfty.Z)
    (hg : ∀ a k, g a k ∞ = (flagPoint (x k).domain.data ((x k).domain.parentDart (v a k))).2)
    (hv : ∀ k, Injective (v · k)) (hroot : ∀ a k, (x k).domain.parent (v a k) = none)
    {j : ∀ k, Fin ((x k).domain.length + 1)} (hj : ∀ a k, (x k).domain.attachedIndex (v a k) = j k)
    {τ : ℕ → ℝ} {y : s → ℕ → ℝ × ℝ} {s₀ t₁ : ℝ}
    (hy : ∀ a, TrajectoryDomain.IsAttachmentLift (fun k ↦ (x k).domain) (v a) τ (s₀, t₁) (y a))
    (he : Continuous e) (he_inj : Injective e) {Z : Finset (ℝ × ℝ)} {w : ℝ × ℝ → M}
    (hw : TendstoLocallyUniformlyOn
      (fun k ↦ e ∘ fun y : ℝ × ℝ ↦ (x k).cylinderMap (j k) (τ k + y.1, y.2)) (e ∘ w) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hZ : (s₀, Int.fract t₁) ∉ Z) {Q : (OnePoint ℂ → M) → Prop} (hQ : ∀ m, Q fun _ ↦ m)
    {α : s → Type*} {W : (a : s) → α a → OnePoint ℂ → M} {P : s → Prop} (hP : ∃ a, P a)
    {S : {a // P a} → BubbleLevelTree 0} {V : ∀ a, (S a).ι → OnePoint ℂ → M}
    (hS : ∀ a, (S a).IsStableAttached (V a) ((L a).w₀ ∞) ∧ (∀ X, Q (V a X)) ∧
      HasSameSpheres (V a) (W a))
    (hS0 : ∀ a, ¬P a → ∀ c, ∃ m, W a c = fun _ ↦ m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (R : BubbleLevelTree (s₀, t₁)) (U : R.ι → OnePoint ℂ → M) (ιS : ∀ a, (S a).ι ↪ R.ι),
      R.IsStableAttached U (w (s₀, t₁)) ∧ (∀ X, Q (U X)) ∧ HasSameSpheres U (Sigma.uncurry W) ∧
      (∀ a, R.IsFullSubtreeEmbedding U (S a) (V a) (ιS a)) ∧
      ∀ X, (∃ a c, ιS a c = X) ∨
        R.IsConstRescaledLevelWithPoints U φ (fun (_ : Unit) z ↦ ∃ a, P a ∧ y a = z)
          (fun _ wQ m ↦ m = w wQ) (fun _ Z ↦ ∀ a, P a → y a ∈ Z) X := by
  classical
  -- The value of the limit cylinder at `(s₀, t₁)` is that of every limit sphere at `∞`.
  have hw₀ (a : s) : (L a).w₀ ∞ = w (s₀, t₁) :=
    (L a).w₀_infty_eq_of_parent_eq_none (hL a) (hg a) (hroot a) (hj a)
      (hy a).tendsto_cylinderCoord_fst_sub (hy a).tendsto_cylinderCoord_snd he he_inj hw rfl hZ
  have : Nonempty {a // P a} := let ⟨a, ha⟩ := hP; ⟨⟨a, ha⟩⟩
  have hSW : HasSameSpheres (Sigma.uncurry V) (Sigma.uncurry W) :=
    (HasSameSpheres.sigma fun a ↦ (hS a).2.2).trans
      (hasSameSpheres_sigma_subtype_of_forall_const W hS0)
  have hVm (a : {a // P a}) : (S a).IsStableAttached (V a) (w (s₀, t₁)) :=
    ⟨(hS a).1.isAttached, (hS a).1.apply_root_infty.trans (hw₀ a.val), (hS a).1.isStable⟩
  -- The points `y a` of distinct components are distinct.
  have hinj (k : ℕ) : Injective fun a : {a // P a} ↦ y a k :=
    (x k).domain.injective_of_cylinderCoord_attachmentPoint_eq
      (a := fun a : {a // P a} ↦ v a k) ((hv k).comp Subtype.val_injective) (fun a ↦ hroot a k)
      (fun a ↦ hj a k) fun a ↦ (hy a).cylinderCoord_eq k
  -- A single tree is pinned at `(s₀, t₁)`; several trees replace the leaves of the tree of
  -- rescaled differences of their points, whose other levels are constant levels.
  obtain ⟨φ, hφ, R, U, ιS, hR, hsame, hlev, hfull, -, hcov⟩ :=
    BubbleLevelTree.exists_isStableAttached_isFullSubtreeEmbedding (.of_forall hinj)
      (fun a ↦ (hy a).tendsto) (s₀, t₁) hVm
  refine ⟨φ, hφ, R, U, ιS, hR, fun X ↦ ?_, hsame.trans hSW, hfull, fun X ↦ ?_⟩
  · -- `Q` passes to the joined tree: each of its spheres is a sphere of a component or constant.
    rcases hlev X with ⟨a, i, h⟩ | h <;> rw [h]
    exacts [(hS a).2.1 i, hQ _]
  · -- The points of the tree of rescaled differences are all the `y a` with `P a`.
    exact (hcov X).imp_right
      (·.mono id (fun _ _ ⟨a, h⟩ ↦ ⟨a.val, a.property, h⟩) (fun _ _ _ ⟨hq, hm⟩ ↦ hq ▸ hm)
        fun _ _ hZ a ha ↦ by subst hZ; exact ⟨⟨a, ha⟩, rfl⟩)

/-- **The given trees of the root components joined at every lift of a point that does not
bubble, along one refinement.** Take the setting of
`exists_bubbleLevelTree_isConstRescaledLevel_of_parent_eq_none`, with `w` of period `1` in its
second coordinate, and let every level `X` of a given tree `S a` satisfy `Q' a X` or be a
constant level of a tree of rescaled differences along a strictly increasing `Ψ` with points from
the sources `Y a`. Then there is one strictly increasing `φ` such that at every lift `z` of the
point, that is with `z.1 = s₀` and `z.2` equal to `t₁` modulo `1`, there is a tree `R` rooted at
`z` as in that theorem, whose root sphere takes the value `w z` at `∞`, in which each `S a` is a
full subtree, and every level of which is the image of a level `c` of some `S a` with `Q' a c`,
or a constant level of a tree of rescaled differences along `Ψ ∘ φ` whose points are among the
lifts `y a + (z - (s₀, t₁))` with `P a` and include every such lift, and whose constant sphere
then takes the value of `w` at the base point of that tree, or come from the sources `Y a`.

The trees are joined once, at `(s₀, t₁)`, from the data read along `Ψ`
(`SphereBubbleTreeLimit.compStrictMono`); the joined tree is pinned at `z`
(`BubbleLevelTree.recenter`), and the constant levels of its tree of rescaled differences are
carried to the translated lifts (`BubbleLevelTree.IsConstRescaledLevelWithPoints.add_const`),
where `w` takes the same values by its periodicity, and back to the indexing of `x`
(`BubbleLevelTree.IsConstRescaledLevelWithPoints.of_comp`); a lift read along `Ψ` comes from
only one component, since the lifts of distinct components are distinct. -/
theorem exists_strictMono_forall_bubbleLevelTree_isConstRescaledLevel_add_of_parent_eq_none
    (L : ∀ a, SphereBubbleTreeLimit e (δ a) (η a) x (v a) (g a))
    (hL : ∀ a, (0 : ℝ × ℝ) ∉ (L a).atInfty.Z)
    (hg : ∀ a k, g a k ∞ = (flagPoint (x k).domain.data ((x k).domain.parentDart (v a k))).2)
    (hv : ∀ k, Injective (v · k)) (hroot : ∀ a k, (x k).domain.parent (v a k) = none)
    {j : ∀ k, Fin ((x k).domain.length + 1)} (hj : ∀ a k, (x k).domain.attachedIndex (v a k) = j k)
    {τ : ℕ → ℝ} {y : s → ℕ → ℝ × ℝ} {s₀ t₁ : ℝ}
    (hy : ∀ a, TrajectoryDomain.IsAttachmentLift (fun k ↦ (x k).domain) (v a) τ (s₀, t₁) (y a))
    (he : Continuous e) (he_inj : Injective e) {Z : Finset (ℝ × ℝ)} {w : ℝ × ℝ → M}
    (hw : TendstoLocallyUniformlyOn
      (fun k ↦ e ∘ fun y : ℝ × ℝ ↦ (x k).cylinderMap (j k) (τ k + y.1, y.2)) (e ∘ w) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hZ : (s₀, Int.fract t₁) ∉ Z) (hper : ∀ s t, w (s, t + 1) = w (s, t))
    {Q : (OnePoint ℂ → M) → Prop} (hQ : ∀ m, Q fun _ ↦ m)
    {α : s → Type*} {W : (a : s) → α a → OnePoint ℂ → M} {P : s → Prop} (hP : ∃ a, P a)
    {S : {a // P a} → BubbleLevelTree 0} {V : ∀ a, (S a).ι → OnePoint ℂ → M}
    {Ψ : ℕ → ℕ} (hΨ : StrictMono Ψ) {Q' : ∀ a, (S a).ι → Prop} {ρ : {a // P a} → Type*}
    {Y : ∀ a, ρ a → (ℕ → ℝ × ℝ) → Prop}
    (hS : ∀ a, (S a).IsStableAttached (V a) ((L a).w₀ ∞) ∧ (∀ X, Q (V a X)) ∧
      HasSameSpheres (V a) (W a) ∧
        ∀ X, Q' a X ∨ (S a).IsConstRescaledLevel (V a) Ψ (Y a) (fun _ _ _ ↦ True) X)
    (hS0 : ∀ a, ¬P a → ∀ c, ∃ m, W a c = fun _ ↦ m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z : ℝ × ℝ, z.1 = s₀ → (z.2 : AddCircle (1 : ℝ)) = t₁ →
      ∃ (R : BubbleLevelTree z) (U : R.ι → OnePoint ℂ → M) (ιS : ∀ a, (S a).ι ↪ R.ι),
      R.IsStableAttached U (w z) ∧ (∀ X, Q (U X)) ∧ HasSameSpheres U (Sigma.uncurry W) ∧
      (∀ a, R.IsFullSubtreeEmbedding U (S a) (V a) (ιS a)) ∧
      ∀ X, (∃ a c, Q' a c ∧ ιS a c = X) ∨
        R.IsConstRescaledLevelWithPoints U (Ψ ∘ φ) (Sum.elim
          (fun (_ : Unit) z' ↦ ∃ a, P a ∧ (fun k ↦ y a k + (z - (s₀, t₁))) = z')
          fun r : Σ a, ρ a ↦ Y r.1 r.2)
          (Sum.elim (fun (_ : Unit) wQ m ↦ m = w wQ) fun _ _ _ ↦ True)
          (Sum.elim (fun (_ : Unit) Z ↦ ∀ a, P a → (fun k ↦ y a k + (z - (s₀, t₁))) ∈ Z)
            fun _ _ ↦ True) X := by
  classical
  have hΨ' : Tendsto Ψ atTop atTop := hΨ.tendsto_atTop
  obtain ⟨φ, hφ, R₀, U, ιS, hR, hUQ, hUW, hfull, hcov⟩ :=
    exists_bubbleLevelTree_isConstRescaledLevel_of_parent_eq_none (x := fun k ↦ x (Ψ k))
      (v := fun a k ↦ v a (Ψ k)) (g := fun a k ↦ g a (Ψ k)) (fun a ↦ (L a).compStrictMono hΨ)
      (fun a ↦ by simpa using hL a) (fun a k ↦ hg a (Ψ k)) (fun k ↦ hv (Ψ k))
      (fun a k ↦ hroot a (Ψ k)) (j := fun k ↦ j (Ψ k)) (fun a k ↦ hj a (Ψ k))
      (τ := fun k ↦ τ (Ψ k)) (y := fun a k ↦ y a (Ψ k)) (fun a ↦ (hy a).comp_strictMono hΨ) he
      he_inj (hw.comp_tendsto hΨ') hZ hQ hP
      (fun a ↦ ⟨by simpa only [SphereBubbleTreeLimit.compStrictMono_w₀] using (hS a).1,
        (hS a).2.1, (hS a).2.2.1⟩) hS0
  refine ⟨φ, hφ, fun z hz₁ hz₂ ↦ ?_⟩
  -- `z` is `(s₀, t₁)` translated by an integer `n` in the second coordinate.
  obtain ⟨n, hn⟩ := UnitAddCircle.coe_eq_coe_iff.1 hz₂
  -- `w` takes the same value at points that differ by `z - (s₀, t₁)`.
  have hwv (p : ℝ × ℝ) : w (p + (z - (s₀, t₁))) = w p := by
    obtain ⟨p₁, p₂⟩ := p
    rw [← Function.apply_add_int_mul_of_periodic hper n p₁ p₂, mul_one, ← hn, ← hz₁]
    exact congrArg w (Prod.ext (by simp) (by simp))
  have hwz : w (s₀, t₁) = w z := by rw [← hwv, add_sub_cancel]
  refine ⟨R₀.recenter z, U, ιS, (BubbleLevelTree.isStableAttached_recenter_iff z).2
    ⟨hR.isAttached, hR.apply_root_infty.trans hwz, hR.isStable⟩, hUQ, hUW,
    fun a ↦ (BubbleLevelTree.isFullSubtreeEmbedding_recenter_left_iff z).2 (hfull a),
    fun X ↦ ?_⟩
  rcases hcov X with ⟨a, c, rfl⟩ | hX
  · -- A level of a given tree: one that the tree accounts for itself, or a constant level of a
    -- tree of rescaled differences of its own, carried into the joined tree.
    rcases (hS a).2.2.2 c with hc | hc
    · exact .inl ⟨a, c, hc, rfl⟩
    · have hc' := (BubbleLevelTree.isConstRescaledLevelWithPoints_true_iff.2
        hc).map_isFullSubtreeEmbedding (hfull a)
      exact .inr ((BubbleLevelTree.isConstRescaledLevelWithPoints_recenter_iff z).2
        ((hc'.comp_strictMono hφ).mono (fun r ↦ Sum.inr ⟨a, r⟩) (fun _ _ h ↦ h)
          (fun _ _ _ _ ↦ trivial) fun _ _ _ ↦ trivial))
  · -- A constant level of the tree of rescaled differences of the lifts read along `Ψ`: the
    -- same level for the translated lifts, read along `x`. A lift read along `Ψ` is that of one
    -- component only, so it lifts back to the indexing of `x` as the lift of that component.
    have hinj (k : ℕ) : Injective fun a : {a // P a} ↦ y a k :=
      (x k).domain.injective_of_cylinderCoord_attachmentPoint_eq
        (a := fun a : {a // P a} ↦ v a k) ((hv k).comp Subtype.val_injective) (fun a ↦ hroot a k)
        (fun a ↦ hj a k) fun a ↦ (hy a).cylinderCoord_eq k
    let Lf : (ℕ → ℝ × ℝ) → ℕ → ℝ × ℝ := fun z' ↦
      if h : ∃ a, P a ∧ (fun k ↦ y a (Ψ k) + (z - (s₀, t₁))) = z' then
        fun k ↦ y h.choose k + (z - (s₀, t₁)) else z'
    have hLf (z' : ℕ → ℝ × ℝ) (h : ∃ a, P a ∧ (fun k ↦ y a (Ψ k) + (z - (s₀, t₁))) = z') :
        ∃ a, P a ∧ (fun k ↦ y a (Ψ k) + (z - (s₀, t₁))) = z' ∧
          Lf z' = fun k ↦ y a k + (z - (s₀, t₁)) :=
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2, dite_eq_left h⟩
    have hLa (a : s) (ha : P a) :
        Lf (fun k ↦ y a (Ψ k) + (z - (s₀, t₁))) = fun k ↦ y a k + (z - (s₀, t₁)) := by
      obtain ⟨b, hb, hba, hL⟩ := hLf _ ⟨a, ha, rfl⟩
      obtain rfl : b = a := congrArg Subtype.val
        (hinj (Ψ 0) (show y b (Ψ 0) = y a (Ψ 0) by simpa using congrFun hba 0) :
          (⟨b, hb⟩ : {a // P a}) = ⟨a, ha⟩)
      exact hL
    exact .inr ((BubbleLevelTree.isConstRescaledLevelWithPoints_recenter_iff z).2
      ((hX.add_const id (z - (s₀, t₁))
        (Y' := fun (_ : Unit) z' ↦ ∃ a, P a ∧ (fun k ↦ y a (Ψ k) + (z - (s₀, t₁))) = z')
        (V' := fun _ wQ m ↦ m = w wQ)
        (A' := fun _ Z ↦ ∀ a, P a → (fun k ↦ y a (Ψ k) + (z - (s₀, t₁))) ∈ Z)
        (fun _ _ ⟨a, ha, h⟩ ↦ ⟨a, ha, h ▸ rfl⟩) (fun _ _ _ hm ↦ hm.trans (hwv _).symm)
        fun _ _ hZ a ha ↦ mem_image_of_mem _ (hZ a ha)).of_comp hΨ.injective
        (fun _ ↦ Sum.inl ()) (fun _ ↦ Lf)
        (fun _ z' hz' ↦ by
          obtain ⟨a, ha, h, hL⟩ := hLf z' hz'
          refine ⟨?_, ?_⟩ <;> simp only [hL]
          exacts [h.symm, ⟨a, ha, rfl⟩])
        (fun _ _ _ hm ↦ hm) fun _ _ hZ a ha ↦ ⟨_, hZ a ha, hLa a ha⟩))

end Trajectory

end SymplecticGeometry.Floer

end
