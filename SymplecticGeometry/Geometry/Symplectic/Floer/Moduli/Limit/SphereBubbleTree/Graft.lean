/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEmbedding
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeGraft
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.InvChart

/-!
# The tree of spheres of one sphere component's limit, with its trees at the bubbling points

Let `L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit e δ η x v g` be the limit of
reparametrized sphere components of Floer trajectories, with limit sphere `L.w₀`, and suppose that
it does not bubble at `∞`: `(0 : ℝ × ℝ) ∉ L.atInfty.Z`. Each bubbling point of `L.affine` in the
disc of radius `L.r`, and of `L.atInfty` in the disc of radius `L.r⁻¹`, carries a balanced,
stable tree of spheres `S`, attached to each other and, at the root, to the limit sphere
(`SymplecticGeometry.Floer.ChartBubbleTreeLimit.hasAttachedBubbleTree`); the other bubbling points
carry no mass (`SymplecticGeometry.Floer.ChartBubbleTreeLimit.support_subset`).

This file merges them into one rooted tree of bubble levels
`SymplecticGeometry.Floer.BubbleLevelTree 0`, with spheres: its root carries `L.w₀`, and each tree
`S`, pinned at its point (`SymplecticGeometry.Floer.BubbleLevelTree.recenter`), is grafted onto
the root (`SymplecticGeometry.Floer.BubbleLevelTree.graft`) at the coordinate of its point in the
affine chart: a point `z` of the affine chart at `z`, and a point `z ≠ 0` of the chart at `∞` at
`1 / z`. The points of the two charts lie on either side of the circle of radius `L.r`, so the
grafts are at distinct points.

The children of the component, which `L` does not see, are placed afterwards; so the root level
of this tree may be constant with fewer than two children, and only its other levels are shown to
be stable.

## Main definitions

* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsTreeAt`: a tree of spheres at a
  bubbling point of one chart of `L`, with an embedding of its levels, is a tree of `L` at that
  point hanging from the root of a tree of bubble levels with spheres.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf`: a tree of
  bubble levels with spheres is the tree of spheres of `L` with its trees at the bubbling points.

## Main results

* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree`: the tree
  of spheres of `L` with its trees at the bubbling points (`IsBubbleLevelTreeOf`): its spheres
  are smooth, pseudoholomorphic and attached, its root sphere is `L.w₀`, every other level with
  a constant sphere has at least two children, the sum of the energies of its spheres is the
  limit of the energies of the components, and each tree at a bubbling point is a subtree hanging
  from the root at that point, with the same spheres, and with its root sphere taking at `∞` the
  value of the limit sphere at that point; so the limits at their nodes of the children in the
  root neck of such a tree, which
  `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_parent_eq_some`
  (`ChildNeck.lean`) gives as that value of the root sphere, are values of the limit sphere.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsTreeAt.compStrictMono`: such a
  tree at a bubbling point, read along a subsequence, is one of `L` taken along it, with the same
  embedding.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf.compStrictMono`:
  such a tree, with the same spheres, is still one of `L` taken along a subsequence
  (`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.compStrictMono`), with each tree at
  a bubbling point read along it and kept with its embedding.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_eq`: for a
  tree as `exists_bubbleLevelTree` gives, with a choice of its trees at the bubbling points of
  both charts, a sum over its spheres, such as of their energies or of their classes, is the term
  of `L.w₀` plus the sums over the spheres of these trees, since every level other than the root
  is the image of exactly one level of one of them
  (`SymplecticGeometry.Floer.BubbleLevelTree.bijective_optionElim_sigma`).
* The trees that `exists_bubbleLevelTree` hangs at distinct bubbling points occupy disjoint sets
  of levels, none of them the root. Each of them avoids the root by
  `SymplecticGeometry.Floer.BubbleLevelTree.apply_ne_root`; that two of them share no level is
  `SymplecticGeometry.Floer.BubbleLevelTree.apply_ne_apply_of_w_ne` in each pair of charts:
  - `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.eq_of_apply_eq_of_w_eq`: two
    trees hanging from one level at points `z` and `z'` share a level only if `z = z'`;
  - `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.eq_of_apply_eq_of_w_eq_inv`: two
    trees hanging from one level at the points `1 / z` and `1 / z'` share a level only if
    `z = z'`;
  - `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.apply_ne_apply_of_w_eq_inv`: two
    trees hanging from one level, at a point `z` with `|z| < r` and at the point `1 / z'` for a
    point `z' ≠ 0` with `|z'| < r⁻¹`, share no level, since these points of the Riemann sphere
    differ (`OnePoint.coe_ne_invChart_symm_of_norm_le_of_norm_lt`).
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.injective_sumElim_sigma`: so the
  levels of the trees hanging from one level of `T` at such points, in both charts, map
  injectively into those of `T`;
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.root_notMem_range_sumElim_sigma`:
  and the root of `T` is the image of none of their levels.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Metric Set TauCeti
open scoped Manifold OnePoint TauCeti.ComplexManifold
open SymplecticGeometry (complexCurveOrientation)

namespace SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {δ η : ℝ} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)}
  {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}

/-- The points of the grafts are distinct: a point `z` with `|z| < r` of the affine chart differs
from the coordinate `1 / z'` of a point `z' ≠ 0` with `|z'| < r⁻¹` of the chart at `∞`
(`OnePoint.coe_ne_invChart_symm_of_norm_le_of_norm_lt`), and both coordinate maps are
injective. -/
private theorem injective_sumElim_inv {s t : Finset (ℝ × ℝ)} {r : ℝ}
    (hs : ∀ z ∈ s, ‖equivRealProdCLM.symm z‖ < r) (ht : ∀ z ∈ t, ‖equivRealProdCLM.symm z‖ < r⁻¹)
    (ht0 : ∀ z ∈ t, equivRealProdCLM.symm z ≠ 0) :
    (Sum.elim (fun z : s ↦ z.val)
      fun z : t ↦ equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹).Injective := by
  refine Function.Injective.sumElim Subtype.val_injective
    (fun z z' h ↦ Subtype.ext (equivRealProdCLM.symm.injective ?_)) fun z z' h ↦
      OnePoint.coe_ne_invChart_symm_of_norm_le_of_norm_lt (hs z z.property).le
        (ht z' z'.property) ?_
  · simpa only [ContinuousLinearEquiv.symm_apply_apply, inv_inj] using
      congrArg equivRealProdCLM.symm h
  · rw [OnePoint.invChart_symm_of_ne_zero (ht0 z' z'.property), OnePoint.coe_eq_coe, h,
      ContinuousLinearEquiv.symm_apply_apply]

variable {w₀ w₁ w₂ : ℝ × ℝ} {T : BubbleLevelTree w₀} {S : BubbleLevelTree w₁}
  {S' : BubbleLevelTree w₂} {f : S.ι → T.ι} {f' : S'.ι → T.ι} {a : T.ι}

/-- **The trees at bubbling points of the affine chart are disjoint.** Let `f` and `f'` be maps
from the levels of trees `S` and `S'` to those of `T`, each sending the parent of a level to the
parent of its image, and the roots of `S` and `S'` to children of one level of `T`, found at the
points `z` and `z'`. If a level of `S` and a level of `S'` have the same image, then `z = z'`.
This is the case of the trees that `exists_bubbleLevelTree` hangs at two bubbling points of
`L.affine`. -/
theorem eq_of_apply_eq_of_w_eq (hf : ∀ j i, S.parent j = some i → T.parent (f j) = some (f i))
    (hf' : ∀ j i, S'.parent j = some i → T.parent (f' j) = some (f' i))
    (hroot : T.parent (f S.root) = some a) (hroot' : T.parent (f' S'.root) = some a)
    {z z' : ℝ × ℝ} (hw : T.w (f S.root) = z) (hw' : T.w (f' S'.root) = z') {i : S.ι}
    {i' : S'.ι} (h : f i = f' i') : z = z' := by
  by_contra hzz'
  exact T.apply_ne_apply_of_w_ne hf hf' hroot hroot' (by rwa [hw, hw']) i i' h

/-- **The trees at bubbling points of the chart at `∞` are disjoint.** Let `f` and `f'` be maps
from the levels of trees `S` and `S'` to those of `T`, each sending the parent of a level to the
parent of its image, and the roots of `S` and `S'` to children of one level of `T`, found at the
coordinates `1 / z` and `1 / z'` of points `z` and `z'` of the chart at `∞`. If a level of `S` and
a level of `S'` have the same image, then `z = z'`. This is the case of the trees that
`exists_bubbleLevelTree` hangs at two bubbling points of `L.atInfty`. -/
theorem eq_of_apply_eq_of_w_eq_inv
    (hf : ∀ j i, S.parent j = some i → T.parent (f j) = some (f i))
    (hf' : ∀ j i, S'.parent j = some i → T.parent (f' j) = some (f' i))
    (hroot : T.parent (f S.root) = some a) (hroot' : T.parent (f' S'.root) = some a)
    {z z' : ℝ × ℝ} (hw : T.w (f S.root) = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹)
    (hw' : T.w (f' S'.root) = equivRealProdCLM (equivRealProdCLM.symm z')⁻¹) {i : S.ι}
    {i' : S'.ι} (h : f i = f' i') : z = z' := by
  by_contra hzz'
  refine T.apply_ne_apply_of_w_ne hf hf' hroot hroot' ?_ i i' h
  rwa [hw, hw', Ne, equivRealProdCLM.injective.eq_iff, inv_inj,
    equivRealProdCLM.symm.injective.eq_iff]

/-- **The trees at bubbling points of the two charts are disjoint.** Let `f` and `f'` be maps
from the levels of trees `S` and `S'` to those of `T`, each sending the parent of a level to the
parent of its image, and the roots of `S` and `S'` to children of one level of `T`, found at a
point `z` with `|z| < r` and at the coordinate `1 / z'` of a point `z' ≠ 0` with `|z'| < r⁻¹`.
Then no level of `S` has the same image as a level of `S'`. This is the case of the trees that
`exists_bubbleLevelTree` hangs at a bubbling point of `L.affine` and at one of `L.atInfty`. -/
theorem apply_ne_apply_of_w_eq_inv
    (hf : ∀ j i, S.parent j = some i → T.parent (f j) = some (f i))
    (hf' : ∀ j i, S'.parent j = some i → T.parent (f' j) = some (f' i))
    (hroot : T.parent (f S.root) = some a) (hroot' : T.parent (f' S'.root) = some a)
    {z z' : ℝ × ℝ} {r : ℝ} (hz : ‖equivRealProdCLM.symm z‖ < r)
    (hz' : ‖equivRealProdCLM.symm z'‖ < r⁻¹) (hz0 : equivRealProdCLM.symm z' ≠ 0)
    (hw : T.w (f S.root) = z)
    (hw' : T.w (f' S'.root) = equivRealProdCLM (equivRealProdCLM.symm z')⁻¹)
    (i : S.ι) (i' : S'.ι) : f i ≠ f' i' := by
  refine T.apply_ne_apply_of_w_ne hf hf' hroot hroot' (fun h ↦
    OnePoint.coe_ne_invChart_symm_of_norm_le_of_norm_lt hz.le hz' ?_) i i'
  rw [OnePoint.invChart_symm_of_ne_zero hz0, OnePoint.coe_eq_coe, ← hw, h, hw',
    ContinuousLinearEquiv.symm_apply_apply]

section Levels

open Function

variable {A B : Type*} {wA : A → ℝ × ℝ} {wB : B → ℝ × ℝ}
  {SA : (z : A) → BubbleLevelTree (wA z)}
  {SB : (z : B) → BubbleLevelTree (wB z)} {fA : ∀ z, (SA z).ι → T.ι} {fB : ∀ z, (SB z).ι → T.ι}

/-- **The trees at the bubbling points of both charts map injectively into `T`.** Let `fA z` and
`fB z` be injective maps from the levels of trees `SA z` and `SB z` to those of `T`, each sending
the parent of a level to the parent of its image, and the roots to children of one level of `T`:
the root of `SA z` at the point `zA z`, with `|zA z| < r` and `zA` injective, and the root of
`SB z` at the coordinate `1 / zB z` of a point `zB z ≠ 0`, with `|zB z| < r⁻¹` and `zB`
injective. Then the map from the levels of all these trees to those of `T` is injective. -/
theorem injective_sumElim_sigma (hfA : ∀ z, Injective (fA z)) (hfB : ∀ z, Injective (fB z))
    (hpA : ∀ z j i, (SA z).parent j = some i → T.parent (fA z j) = some (fA z i))
    (hpB : ∀ z j i, (SB z).parent j = some i → T.parent (fB z j) = some (fB z i))
    (hrA : ∀ z, T.parent (fA z (SA z).root) = some a)
    (hrB : ∀ z, T.parent (fB z (SB z).root) = some a) {zA : A → ℝ × ℝ} {zB : B → ℝ × ℝ}
    (hzA : Injective zA) (hzB : Injective zB) {r : ℝ}
    (hzAr : ∀ z, ‖equivRealProdCLM.symm (zA z)‖ < r)
    (hzBr : ∀ z, ‖equivRealProdCLM.symm (zB z)‖ < r⁻¹)
    (hzB0 : ∀ z, equivRealProdCLM.symm (zB z) ≠ 0)
    (hwA : ∀ z, T.w (fA z (SA z).root) = zA z)
    (hwB : ∀ z, T.w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm (zB z))⁻¹) :
    Injective (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2) := by
  refine Injective.sumElim ?_ ?_ fun x x' h ↦ ?_
  · rintro ⟨z, i⟩ ⟨z', i'⟩ h
    obtain rfl := hzA (eq_of_apply_eq_of_w_eq (hpA z) (hpA z') (hrA z) (hrA z') (hwA z)
      (hwA z') h)
    exact congrArg (Sigma.mk z) (hfA z h)
  · rintro ⟨z, i⟩ ⟨z', i'⟩ h
    obtain rfl := hzB (eq_of_apply_eq_of_w_eq_inv (hpB z) (hpB z') (hrB z) (hrB z') (hwB z)
      (hwB z') h)
    exact congrArg (Sigma.mk z) (hfB z h)
  · exact apply_ne_apply_of_w_eq_inv (hpA x.1) (hpB x'.1) (hrA x.1) (hrB x'.1) (hzAr x.1)
      (hzBr x'.1) (hzB0 x'.1) (hwA x.1) (hwB x'.1) x.2 x'.2 h

/-- **The trees hanging from a level of `T` avoid its root.** If maps `fA z` and `fB z` from the
levels of trees `SA z` and `SB z` to those of `T` send the parent of each level to the parent of
its image, and the roots to levels with a parent, then the root of `T` is the image of no level
of these trees. -/
theorem root_notMem_range_sumElim_sigma
    (hpA : ∀ z j i, (SA z).parent j = some i → T.parent (fA z j) = some (fA z i))
    (hpB : ∀ z j i, (SB z).parent j = some i → T.parent (fB z j) = some (fB z i))
    (hrA : ∀ z, T.parent (fA z (SA z).root) = some a)
    (hrB : ∀ z, T.parent (fB z (SB z).root) = some a) :
    T.root ∉ range (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2) := by
  rintro ⟨x | x, hx⟩
  exacts [T.apply_ne_root (SA x.1) (hpA x.1) (hrA x.1) x.2 hx,
    T.apply_ne_root (SB x.1) (hpB x.1) (hrB x.1) x.2 hx]

end Levels

/-- **A tree of spheres of `L` at a bubbling point, with its embedding.** Let `S` be a tree of
spheres at a point `z` of one chart of the `SphereBubbleTreeLimit` `L`, read through
`c : ℂ → OnePoint ℂ` (the inclusion of `ℂ` for `L.affine`, `OnePoint.invChart.symm` for
`L.atInfty`), and `f` an embedding of its levels into those of a rooted tree of bubble levels `T`,
pinned at `0`, with spheres `u`. Then `S`, with `f`, is a tree of `L` at `z` hanging from the root
of `T` at the point `p` of the affine chart when:

* `S` is balanced for `η`, stable, and its spheres are attached to each other;
* its root sphere takes at `∞` the value of `L.w₀` at the point `c z` of the Riemann sphere;
* `f` makes `S` a full subtree of `T` with the spheres of `S` (`IsFullSubtreeEmbedding`);
* `f` sends the root of `S` to a child of the root of `T` found at `p`.

For `L.affine`, `p` is `z`; for `L.atInfty`, `p` is the point `1 / z` of the affine chart. -/
structure IsTreeAt (L : SphereBubbleTreeLimit e δ η x v g) (T : BubbleLevelTree 0)
    (u : T.ι → OnePoint ℂ → M) (c : ℂ → OnePoint ℂ) (p : ℝ × ℝ) {z : ℝ × ℝ} {m : ℝ}
    (S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
      (fun k y ↦ (x k).sphereMap (v k).property (g k (c (equivRealProdCLM.symm y))))
      (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z m)
    (f : S.ι ↪ T.ι) : Prop where
  /-- The tree is balanced for `η`. -/
  isBalanced : S.IsBalanced η
  /-- The tree is stable. -/
  isStable : S.IsStable
  /-- The spheres of the tree are attached to each other. -/
  isAttached : S.IsAttached S.sphere
  /-- The root sphere takes at `∞` the value of the limit sphere at the bubbling point. -/
  sphere_root_infty : S.sphere S.root ∞ = L.w₀ (c (equivRealProdCLM.symm z))
  /-- The tree is a full subtree of `T`, with its spheres. -/
  isFullSubtreeEmbedding : T.IsFullSubtreeEmbedding u S.toBubbleLevelTree S.sphere f
  /-- The root of the tree is sent to a child of the root of `T`. -/
  parent_root : T.parent (f S.root) = some T.root
  /-- The root of the tree is sent to a level found at `p`. -/
  w_root : T.w (f S.root) = p

/-- **A tree of `L` at a bubbling point stays one along a subsequence.** If `S`, with the
embedding `f`, is a tree of `L` at a bubbling point (`IsTreeAt`), then `S` read along a strictly
increasing `χ` (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`), with the same
embedding, is one of `L` taken along `χ` (`SphereBubbleTreeLimit.compStrictMono`). -/
theorem IsTreeAt.compStrictMono {L : SphereBubbleTreeLimit e δ η x v g} {T : BubbleLevelTree 0}
    {u : T.ι → OnePoint ℂ → M} {c : ℂ → OnePoint ℂ} {p z : ℝ × ℝ} {m : ℝ}
    {S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
      (fun k y ↦ (x k).sphereMap (v k).property (g k (c (equivRealProdCLM.symm y))))
      (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z m}
    {f : S.ι ↪ T.ι} (h : L.IsTreeAt T u c p S f) {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    (L.compStrictMono hχ).IsTreeAt T u c p
      (S.compStrictMono hχ (IsConvergentRoot.comp_strictMono hχ)) f := by
  obtain ⟨hb', hs', ha', hr'⟩ := S.isBalanced_and_isStable_and_isAttached_compStrictMono hχ
    (IsConvergentRoot.comp_strictMono hχ) h.isBalanced h.isStable h.isAttached
  exact ⟨hb', hs', ha', (congrFun hr' ∞).trans h.sphere_root_infty, h.isFullSubtreeEmbedding,
    h.parent_root, h.w_root⟩

/-- A rooted tree of bubble levels `T`, pinned at `0`, with spheres `u a` of its levels, is a tree
of spheres of the `SphereBubbleTreeLimit` `L` with its trees at the bubbling points when:

* the root sphere is `L.w₀`;
* the spheres are smooth, pseudoholomorphic for `σ.J L.b₀`, and attached;
* every level other than the root whose sphere is constant has at least two children;
* the energies of the spheres sum to the energy of `L.w₀` plus the masses of the bubbling points
  of `L.affine` and `L.atInfty`;
* every child of the root is found at a bubbling point `z` of `L.affine` with `|z| < L.r`, or at
  the point `1 / z` of the affine chart for a bubbling point `z` of `L.atInfty` with
  `|z| < L.r⁻¹`;
* every bubbling point `z` of `L.affine` with `|z| < L.r` carries a tree of spheres `S` with an
  embedding `f` of its levels into those of `T` that is a tree of `L` at `z` hanging from the
  root of `T` at `z` (`IsTreeAt`, for the inclusion of `ℂ` in the Riemann sphere);
* likewise every bubbling point `z` of `L.atInfty` with `|z| < L.r⁻¹`, for the chart
  `OnePoint.invChart.symm`, its tree hanging from the root of `T` at the point `1 / z` of the
  affine chart.

Each `S`, with `L.affine` or `L.atInfty`, is in the form that
`Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_parent_eq_some` takes, with the
chart `c` there the inclusion of `ℂ` (the identity of `GL (Fin 2) ℂ`) for `L.affine`, and
`OnePoint.invChart.symm` (`OnePoint.invChart_symm_eq_smul`) for `L.atInfty`. -/
structure IsBubbleLevelTreeOf (L : SphereBubbleTreeLimit e δ η x v g) (T : BubbleLevelTree 0)
    (u : T.ι → OnePoint ℂ → M) : Prop where
  /-- The root sphere is the limit sphere. -/
  sphere_root : u T.root = L.w₀
  /-- The spheres are smooth. -/
  contMDiff (a : T.ι) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (u a)
  /-- The spheres are pseudoholomorphic for `σ.J L.b₀`. -/
  isPseudoholomorphic (a : T.ι) :
    IsPseudoholomorphic OnePoint.almostComplexStructure
      (σ.J L.b₀) (u a)
  /-- The spheres are attached. -/
  isAttached : T.IsAttached u
  /-- Every level other than the root with a constant sphere has at least two children. -/
  two_le_natCard (a : T.ι) : a ≠ T.root → (∀ z z', u a z = u a z') →
    2 ≤ Nat.card {b // T.parent b = some a}
  /-- The energies of the spheres sum to the energy of the limit sphere plus the masses of the
  bubbling points of both charts. -/
  sum_energy : ∑ a, ω.energy (σ.J L.b₀)
      OnePoint.almostComplexStructure
      (complexCurveOrientation ℂ (OnePoint ℂ)) (u a) = L.totalEnergy
  /-- Every child of the root is found at a bubbling point of the affine chart in the disc of
  radius `L.r`, or at `1 / z` for a bubbling point `z` of the chart at `∞` in the disc of radius
  `L.r⁻¹`. -/
  w_of_parent_eq_some_root (c : T.ι) : T.parent c = some T.root →
    (∃ z ∈ L.affine.bubblingZ, T.w c = z) ∨
      ∃ z ∈ L.atInfty.bubblingZ, T.w c = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹
  /-- Every bubbling point `z` of the affine chart in the disc of radius `L.r` carries a tree of
  `L` at `z`, hanging from the root of `T` at `z`. -/
  exists_affine (z : ℝ × ℝ) : z ∈ L.affine.bubblingZ →
    ∃ (S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property (g k (equivRealProdCLM.symm y)))
        (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.affine.m z)) (f : S.ι ↪ T.ι),
      L.IsTreeAt T u (↑) z S f
  /-- Every bubbling point `z` of the chart at `∞` in the disc of radius `L.r⁻¹` carries a tree of
  `L` at `z`, hanging from the root of `T` at the point `1 / z` of the affine chart. -/
  exists_atInfty (z : ℝ × ℝ) : z ∈ L.atInfty.bubblingZ →
    ∃ (S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property
          (g k (OnePoint.invChart.symm (equivRealProdCLM.symm y))))
        (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.atInfty.m z)) (f : S.ι ↪ T.ι),
      L.IsTreeAt T u OnePoint.invChart.symm (equivRealProdCLM (equivRealProdCLM.symm z)⁻¹) S f

/-- **A tree of spheres of `L` stays one along a subsequence.** If `T`, with the spheres `u`, is a
tree of spheres of `L` with its trees at the bubbling points, then it is one of `L` taken along a
strictly increasing `χ` (`SphereBubbleTreeLimit.compStrictMono`), with the same spheres: the limit
sphere, the bubbling points and the total energy do not change, and each tree at a bubbling point,
read along `χ` (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`), keeps its levels, its
spheres and its embedding into `T`. -/
theorem IsBubbleLevelTreeOf.compStrictMono {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} (hT : L.IsBubbleLevelTreeOf T u)
    {χ : ℕ → ℕ} (hχ : StrictMono χ) : (L.compStrictMono hχ).IsBubbleLevelTreeOf T u where
  sphere_root := by rw [compStrictMono_w₀]; exact hT.sphere_root
  contMDiff := hT.contMDiff
  isPseudoholomorphic := by rw [compStrictMono_b₀]; exact hT.isPseudoholomorphic
  isAttached := hT.isAttached
  two_le_natCard := hT.two_le_natCard
  sum_energy := by rw [compStrictMono_b₀, compStrictMono_totalEnergy]; exact hT.sum_energy
  w_of_parent_eq_some_root c hc := by
    simpa only [compStrictMono_b₀, compStrictMono_w₀, compStrictMono_r, compStrictMono_affine,
      compStrictMono_atInfty, ChartBubbleTreeLimit.compStrictMono_bubblingZ] using
      hT.w_of_parent_eq_some_root c hc
  exists_affine z hz := by
    simp only [compStrictMono_b₀, compStrictMono_w₀, compStrictMono_r, compStrictMono_affine,
      ChartBubbleTreeLimit.compStrictMono_bubblingZ, ChartBubbleTreeLimit.compStrictMono_m] at hz ⊢
    obtain ⟨S, f, h⟩ := hT.exists_affine z hz
    exact ⟨S.compStrictMono hχ (IsConvergentRoot.comp_strictMono hχ), f, h.compStrictMono hχ⟩
  exists_atInfty z hz := by
    simp only [compStrictMono_b₀, compStrictMono_w₀, compStrictMono_r, compStrictMono_atInfty,
      ChartBubbleTreeLimit.compStrictMono_bubblingZ, ChartBubbleTreeLimit.compStrictMono_m] at hz ⊢
    obtain ⟨S, f, h⟩ := hT.exists_atInfty z hz
    exact ⟨S.compStrictMono hχ (IsConvergentRoot.comp_strictMono hχ), f, h.compStrictMono hχ⟩

/-- **The tree of spheres of a sphere component's limit, with its trees at the bubbling points.**
Let `L` be a `SphereBubbleTreeLimit` that does not bubble at `∞`. There are a rooted tree of bubble
levels `T`, pinned at `0`, and spheres `u` of its levels that form a tree of `L` with its trees at
the bubbling points (`IsBubbleLevelTreeOf`). The total energy of these spheres, in
`IsBubbleLevelTreeOf.sum_energy`, is the limit of the energies of the components
(`SphereBubbleTreeLimit.tendsto_sphereEnergy_totalEnergy`). -/
theorem exists_bubbleLevelTree (L : SphereBubbleTreeLimit e δ η x v g)
    (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) :
    ∃ (T : BubbleLevelTree 0) (u : T.ι → OnePoint ℂ → M), L.IsBubbleLevelTreeOf T u := by
  classical
  -- The bubbling points that carry a tree, in each chart.
  set A := L.affine.bubblingZ
  set B := L.atInfty.bubblingZ
  have hB0 (z : B) : equivRealProdCLM.symm z.val ≠ 0 :=
    equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ hL z.property
  choose SA hSA using fun z : A ↦
    hasAttachedBubbleTree_iff.1
      (ChartBubbleTreeLimit.hasAttachedBubbleTree_of_mem_bubblingZ z.property)
  choose SB hSB using fun z : B ↦
    hasAttachedBubbleTree_iff.1
      (ChartBubbleTreeLimit.hasAttachedBubbleTree_of_mem_bubblingZ z.property)
  -- The points of the grafts, in the affine chart, and the trees grafted there.
  let pt : A ⊕ B → ℝ × ℝ :=
    Sum.elim (fun z ↦ z.val) fun z ↦ equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹
  have hpt : pt.Injective := injective_sumElim_inv
    (fun _ ↦ ChartBubbleTreeLimit.norm_lt_of_mem_bubblingZ)
    (fun _ ↦ ChartBubbleTreeLimit.norm_lt_of_mem_bubblingZ)
    fun z hz ↦ hB0 ⟨z, hz⟩
  let S : (k : A ⊕ B) → BubbleLevelTree (pt k) := fun k ↦
    match k with
    | .inl z => (SA z).toBubbleLevelTree.recenter _
    | .inr z => (SB z).toBubbleLevelTree.recenter _
  let w : (k : A ⊕ B) → (S k).ι → OnePoint ℂ → M := fun k ↦
    match k with
    | .inl z => (SA z).sphere
    | .inr z => (SB z).sphere
  let T := (BubbleLevelTree.single 0).graft (fun _ ↦ ()) pt S (fun _ _ _ h ↦ hpt h)
    (fun _ _ h ↦ by simp at h)
  let u := BubbleLevelTree.graftSphere (T := BubbleLevelTree.single 0) (site := fun _ ↦ ())
    (hpt := fun _ _ _ h ↦ hpt h) (hw := fun _ _ h ↦ by simp at h) (fun _ ↦ L.w₀) w
  -- Each tree at a bubbling point is a full subtree of `T`; its root hangs from the root of `T`
  -- (`graft_parent_graftInr_root`).
  have hsub (k : A ⊕ B) := BubbleLevelTree.isFullSubtreeEmbedding_graftInr
    (T := BubbleLevelTree.single 0) (pt := pt) (S := S) (site := fun _ ↦ ())
    (hpt := fun _ _ _ h ↦ hpt h) (hw := fun _ _ h ↦ by simp at h) (fun _ ↦ L.w₀) w k
  refine ⟨T, u, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [u, T]
  · refine BubbleLevelTree.forall_graftSphere_of_forall (fun _ ↦ L.contMDiff) fun k j ↦ ?_
    rcases k with z | z
    exacts [(SA z).contMDiff_sphere j, (SB z).contMDiff_sphere j]
  · refine BubbleLevelTree.forall_graftSphere_of_forall (fun _ ↦ L.isPseudoholomorphic)
      fun k j ↦ ?_
    rcases k with z | z
    exacts [(SA z).isPseudoholomorphic_sphere j, (SB z).isPseudoholomorphic_sphere j]
  · refine BubbleLevelTree.isAttached_graftSphere
      (BubbleLevelTree.isAttached_iff.2 fun _ _ h ↦ by simp at h) (fun k ↦ ?_) (fun k ↦ ?_)
    · rcases k with z | z
      · exact (BubbleLevelTree.isAttached_recenter_iff _ _).2 (hSA z).2.2.1
      · exact (BubbleLevelTree.isAttached_recenter_iff _ _).2 (hSB z).2.2.1
    · rcases k with z | z
      · simpa [w, S, pt] using (hSA z).2.2.2
      · have h := (hSB z).2.2.2
        rw [OnePoint.invChart_symm_of_ne_zero (hB0 z)] at h
        simpa only [w, S, pt, Sum.elim_inr, ContinuousLinearEquiv.symm_apply_apply] using h
  · -- The only level of `single 0` grafts to the root of `T`, which the claim leaves out.
    refine fun a ha hu ↦ BubbleLevelTree.two_le_natCard_graft_of_graftSphere_eq a
      (fun _ hi _ ↦ absurd (hi ▸ by simp [T]) ha) (fun k ↦ ?_) hu
    rcases k with z | z
    · exact (BubbleLevelTree.isStable_recenter_iff _).2 ((SA z).isStable_sphere (hSA z).2.1)
    · exact (BubbleLevelTree.isStable_recenter_iff _).2 ((SB z).isStable_sphere (hSB z).2.1)
  · rw [totalEnergy_def, BubbleLevelTree.sum_graftSphere, Fintype.sum_sum_type,
      ← L.affine.sum_bubblingZ_m, ← L.atInfty.sum_bubblingZ_m, ← Finset.sum_coe_sort A,
      ← Finset.sum_coe_sort B]
    simp only [Finset.univ_unique, Finset.sum_singleton, w]
    congr 2
    · exact Finset.sum_congr rfl fun z _ ↦ (SA z).eq_sum_energy.symm
    · exact Finset.sum_congr rfl fun z _ ↦ (SB z).eq_sum_energy.symm
  · -- The root of `single 0` has no children, so those of the root of `T` are the grafted roots.
    intro c hc
    simp only [T, BubbleLevelTree.graft_root] at hc
    obtain ⟨i, -, hi⟩ | ⟨k, -, rfl⟩ := BubbleLevelTree.graft_parent_eq_some_graftInl_iff.1 hc
    · simp at hi
    rcases k with z | z
    · exact .inl ⟨z.val, z.property, (BubbleLevelTree.graft_w_graftInr ..).trans (S _).w_root⟩
    · exact .inr ⟨z.val, z.property, (BubbleLevelTree.graft_w_graftInr ..).trans (S _).w_root⟩
  · intro z hzA
    have h := (BubbleLevelTree.isFullSubtreeEmbedding_recenter_iff _).1 (hsub (.inl ⟨z, hzA⟩))
    exact ⟨SA ⟨z, hzA⟩, _, (hSA _).1, (hSA _).2.1, (hSA _).2.2.1, (hSA _).2.2.2, h,
      (BubbleLevelTree.graft_parent_graftInr_root ..).trans
        (congrArg some (BubbleLevelTree.graft_root ..).symm),
      (BubbleLevelTree.graft_w_graftInr ..).trans (S _).w_root⟩
  · intro z hzB
    have h := (BubbleLevelTree.isFullSubtreeEmbedding_recenter_iff _).1 (hsub (.inr ⟨z, hzB⟩))
    exact ⟨SB ⟨z, hzB⟩, _, (hSB _).1, (hSB _).2.1, (hSB _).2.2.1, (hSB _).2.2.2, h,
      (BubbleLevelTree.graft_parent_graftInr_root ..).trans
        (congrArg some (BubbleLevelTree.graft_root ..).symm),
      (BubbleLevelTree.graft_w_graftInr ..).trans (S _).w_root⟩

/-- **The levels of the tree of `L` are its root and the trees at the bubbling points.** Let `T`,
with spheres `u`, be a tree of spheres of a `SphereBubbleTreeLimit` `L` that does not bubble at
`∞`, with its trees at the bubbling points (`IsBubbleLevelTreeOf`). Choose, for every bubbling
point `z` of `L.affine` with `|z| < L.r`, a tree of spheres `SA z` and an embedding `fA z` of its
levels as in `IsBubbleLevelTreeOf.exists_affine`, and likewise `SB z` and `fB z` for every
bubbling point `z` of `L.atInfty` with `|z| < L.r⁻¹`, as in `IsBubbleLevelTreeOf.exists_atInfty`.
Then, for every function `φ` of spheres into an additive commutative monoid, the sum of `φ` over
the spheres of `T` is its value at `L.w₀` plus its sums over the spheres of the trees `SA z` and
`SB z`. -/
theorem IsBubbleLevelTreeOf.sum_eq {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} (hT : L.IsBubbleLevelTreeOf T u)
    (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z)
    (SA : (z : L.affine.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property (g k (equivRealProdCLM.symm y)))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val))
    (fA : ∀ z, (SA z).ι ↪ T.ι)
    (hfA : ∀ z, T.IsFullSubtreeEmbedding u (SA z).toBubbleLevelTree (SA z).sphere (fA z))
    (hrA : ∀ z, T.parent (fA z (SA z).root) = some T.root)
    (hwA : ∀ z, T.w (fA z (SA z).root) = z.val)
    (SB : (z : L.atInfty.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property
          (g k (OnePoint.invChart.symm (equivRealProdCLM.symm y))))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val))
    (fB : ∀ z, (SB z).ι ↪ T.ι)
    (hfB : ∀ z, T.IsFullSubtreeEmbedding u (SB z).toBubbleLevelTree (SB z).sphere (fB z))
    (hrB : ∀ z, T.parent (fB z (SB z).root) = some T.root)
    (hwB : ∀ z, T.w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹)
    {β : Type*} [AddCommMonoid β] (φ : (OnePoint ℂ → M) → β) :
    ∑ a, φ (u a) =
      φ L.w₀ + (∑ z, ∑ j, φ ((SA z).sphere j) + ∑ z, ∑ j, φ ((SB z).sphere j)) := by
  -- The trees of both charts, as one family.
  let κ := L.affine.bubblingZ ⊕ L.atInfty.bubblingZ
  let S : (k : κ) → BubbleLevelTree (Sum.elim Subtype.val Subtype.val k) := fun k ↦
    match k with
    | .inl z => (SA z).toBubbleLevelTree
    | .inr z => (SB z).toBubbleLevelTree
  let V : (k : κ) → (S k).ι → OnePoint ℂ → M := fun k ↦
    match k with
    | .inl z => (SA z).sphere
    | .inr z => (SB z).sphere
  let f : (k : κ) → (S k).ι ↪ T.ι := fun k ↦
    match k with
    | .inl z => fA z
    | .inr z => fB z
  have hf (k : κ) : T.IsFullSubtreeEmbedding u (S k) (V k) (f k) := by
    rcases k with z | z
    exacts [hfA z, hfB z]
  have hr (k : κ) : T.parent (f k (S k).root) = some T.root := by
    rcases k with z | z
    exacts [hrA z, hrB z]
  -- The roots of the trees hang from the root of `T` at distinct points.
  have hinj : Function.Injective fun k ↦ f k (S k).root := by
    have h := injective_sumElim_sigma (fun z ↦ (fA z).injective) (fun z ↦ (fB z).injective)
      (fun z ↦ (hfA z).parent_eq) (fun z ↦ (hfB z).parent_eq) hrA hrB Subtype.val_injective
      Subtype.val_injective (fun z ↦ ChartBubbleTreeLimit.norm_lt_of_mem_bubblingZ z.property)
      (fun z ↦ ChartBubbleTreeLimit.norm_lt_of_mem_bubblingZ z.property)
      (fun z ↦ equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ hL z.property) hwA hwB
    rintro (z | z) (z' | z') hzz
    · cases (h (a₁ := .inl ⟨z, _⟩) (a₂ := .inl ⟨z', _⟩) hzz); rfl
    · cases h (a₁ := .inl ⟨z, _⟩) (a₂ := .inr ⟨z', _⟩) hzz
    · cases h (a₁ := .inr ⟨z, _⟩) (a₂ := .inl ⟨z', _⟩) hzz
    · cases (h (a₁ := .inr ⟨z, _⟩) (a₂ := .inr ⟨z', _⟩) hzz); rfl
  -- Every child of the root is the root of one of the trees, found at the same point.
  have hcov (c : T.ι) (hc : T.parent c = some T.root) : ∃ k, f k (S k).root = c := by
    rcases hT.w_of_parent_eq_some_root c hc with ⟨z, hz, hw⟩ | ⟨z, hz, hw⟩
    · exact ⟨.inl ⟨z, hz⟩,
        T.injOn_w T.root (hrA _) hc ((hwA _).trans hw.symm)⟩
    · exact ⟨.inr ⟨z, hz⟩,
        T.injOn_w T.root (hrB _) hc ((hwB _).trans hw.symm)⟩
  rw [BubbleLevelTree.sum_eq_add_sum_sum_of_isFullSubtreeEmbedding hf hr hinj hcov φ,
    hT.sphere_root, Fintype.sum_sum_type]

end SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

end
