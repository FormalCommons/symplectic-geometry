/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEmbedding
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeGraft
import TauCeti.Analysis.Normed.Field.Inversion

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
    point `z' ≠ 0` with `|z'| < r⁻¹`, share no level, since inversion maps the
    punctured disc of radius `r⁻¹` outside the closed disc of radius `r`
    (`TauCeti.mapsTo_inv_ball_diff_singleton_compl_closedBall`).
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
(`TauCeti.mapsTo_inv_ball_diff_singleton_compl_closedBall`), and both coordinate maps are
injective. -/
private theorem injective_sumElim_inv {s t : Finset (ℝ × ℝ)} {r : ℝ}
    (hs : ∀ z ∈ s, ‖equivRealProdCLM.symm z‖ < r) (ht : ∀ z ∈ t, ‖equivRealProdCLM.symm z‖ < r⁻¹)
    (ht0 : ∀ z ∈ t, equivRealProdCLM.symm z ≠ 0) :
    (Sum.elim (fun z : s ↦ z.val)
      fun z : t ↦ equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹).Injective := by
  refine Function.Injective.sumElim Subtype.val_injective
    (fun z z' h ↦ Subtype.ext (equivRealProdCLM.symm.injective ?_)) fun z z' h ↦
      mapsTo_inv_ball_diff_singleton_compl_closedBall r
        ⟨mem_ball_zero_iff.2 (ht z' z'.property), ht0 z' z'.property⟩ ?_
  · simpa only [ContinuousLinearEquiv.symm_apply_apply, inv_inj] using
      congrArg equivRealProdCLM.symm h
  · have h' : equivRealProdCLM.symm z.val = (equivRealProdCLM.symm z'.val)⁻¹ := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using congrArg equivRealProdCLM.symm h
    simpa only [mem_closedBall_zero_iff, ← h'] using (hs z z.property).le

variable {w₀ w₁ w₂ : ℝ × ℝ} {T : BubbleLevelTree w₀} {S : BubbleLevelTree w₁}
  {S' : BubbleLevelTree w₂} {f : S.ι → T.ι} {f' : S'.ι → T.ι} {a : T.ι}

/-- **The trees at bubbling points of the affine chart are disjoint.** Let `f` and `f'` be maps
from the levels of trees `S` and `S'` to those of `T`, each sending the parent of a level to the
parent of its image, and the roots of `S` and `S'` to children of one level of `T`, found at the
points `z` and `z'`. If a level of `S` and a level of `S'` have the same image, then `z = z'`.
This is the case of the trees that `exists_bubbleLevelTree` hangs at two bubbling points of
`L.affine`. -/
theorem eq_of_apply_eq_of_w_eq (hf : ∀ i j, S.parent j = some i → T.parent (f j) = some (f i))
    (hf' : ∀ i j, S'.parent j = some i → T.parent (f' j) = some (f' i))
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
    (hf : ∀ i j, S.parent j = some i → T.parent (f j) = some (f i))
    (hf' : ∀ i j, S'.parent j = some i → T.parent (f' j) = some (f' i))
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
    (hf : ∀ i j, S.parent j = some i → T.parent (f j) = some (f i))
    (hf' : ∀ i j, S'.parent j = some i → T.parent (f' j) = some (f' i))
    (hroot : T.parent (f S.root) = some a) (hroot' : T.parent (f' S'.root) = some a)
    {z z' : ℝ × ℝ} {r : ℝ} (hz : ‖equivRealProdCLM.symm z‖ < r)
    (hz' : ‖equivRealProdCLM.symm z'‖ < r⁻¹) (hz0 : equivRealProdCLM.symm z' ≠ 0)
    (hw : T.w (f S.root) = z)
    (hw' : T.w (f' S'.root) = equivRealProdCLM (equivRealProdCLM.symm z')⁻¹)
    (i : S.ι) (i' : S'.ι) : f i ≠ f' i' := by
  refine T.apply_ne_apply_of_w_ne hf hf' hroot hroot' (fun h ↦
    mapsTo_inv_ball_diff_singleton_compl_closedBall r ⟨mem_ball_zero_iff.2 hz', hz0⟩ ?_) i i'
  have h' : equivRealProdCLM.symm z = (equivRealProdCLM.symm z')⁻¹ := by
    simpa only [hw, hw', ContinuousLinearEquiv.symm_apply_apply] using
      congrArg equivRealProdCLM.symm h
  simpa only [mem_closedBall_zero_iff, ← h'] using hz.le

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
    (hpA : ∀ z i j, (SA z).parent j = some i → T.parent (fA z j) = some (fA z i))
    (hpB : ∀ z i j, (SB z).parent j = some i → T.parent (fB z j) = some (fB z i))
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
    (hpA : ∀ z i j, (SA z).parent j = some i → T.parent (fA z j) = some (fA z i))
    (hpB : ∀ z i j, (SB z).parent j = some i → T.parent (fB z j) = some (fB z i))
    (hrA : ∀ z, T.parent (fA z (SA z).root) = some a)
    (hrB : ∀ z, T.parent (fB z (SB z).root) = some a) :
    T.root ∉ range (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2) := by
  rintro ⟨x | x, hx⟩
  exacts [T.apply_ne_root (SA x.1) (hpA x.1) (hrA x.1) x.2 hx,
    T.apply_ne_root (SB x.1) (hpB x.1) (hrB x.1) x.2 hx]

end Levels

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
* every bubbling point `z` of `L.affine` with `|z| < L.r` carries a balanced, stable tree of
  spheres `S`, attached to each other, whose root sphere takes at `∞` the value of `L.w₀` at `z`,
  and which is a full subtree of `T` with the spheres of `S` (`IsFullSubtreeEmbedding`), by an
  embedding `f` of its levels that sends the root of `S` to a child of the root of `T` found at
  `z`;
* likewise every bubbling point `z` of `L.atInfty` with `|z| < L.r⁻¹`, whose root sphere takes at
  `∞` the value of `L.w₀` at the point `OnePoint.invChart.symm z`, and whose tree hangs from the
  root of `T` at the point `1 / z` of the affine chart.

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
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (σ.J L.b₀) (u a)
  /-- The spheres are attached. -/
  isAttached : T.IsAttached u
  /-- Every level other than the root with a constant sphere has at least two children. -/
  two_le_natCard (a : T.ι) : a ≠ T.root → (∀ z z', u a z = u a z') →
    2 ≤ Nat.card {b // T.parent b = some a}
  /-- The energies of the spheres sum to the energy of the limit sphere plus the masses of the
  bubbling points of both charts. -/
  sum_energy : ∑ a, ω.energy (σ.J L.b₀)
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (complexCurveOrientation ℂ (OnePoint ℂ)) (u a) =
    ω.energy (σ.J L.b₀) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (complexCurveOrientation ℂ (OnePoint ℂ)) L.w₀ +
      ((∑ z ∈ L.affine.Z, L.affine.m z) + ∑ z ∈ L.atInfty.Z, L.atInfty.m z)
  /-- Every child of the root is found at a bubbling point of the affine chart in the disc of
  radius `L.r`, or at `1 / z` for a bubbling point `z` of the chart at `∞` in the disc of radius
  `L.r⁻¹`. -/
  w_of_parent_eq_some_root (c : T.ι) : T.parent c = some T.root →
    (∃ z ∈ L.affine.Z, ‖equivRealProdCLM.symm z‖ < L.r ∧ T.w c = z) ∨
      ∃ z ∈ L.atInfty.Z, ‖equivRealProdCLM.symm z‖ < L.r⁻¹ ∧
        T.w c = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹
  /-- Every bubbling point `z` of the affine chart in the disc of radius `L.r` carries a balanced,
  stable tree of attached spheres, a full subtree of `T` hanging from the root at `z`. -/
  exists_affine (z : ℝ × ℝ) : z ∈ L.affine.Z → ‖equivRealProdCLM.symm z‖ < L.r →
    ∃ S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property (g k (equivRealProdCLM.symm y)))
        (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.affine.m z),
      S.IsBalanced η ∧ S.IsStable ∧ S.IsAttached S.sphere ∧
      S.sphere S.root ∞ = L.w₀ (equivRealProdCLM.symm z) ∧
      ∃ f : S.ι ↪ T.ι, T.IsFullSubtreeEmbedding u S.toBubbleLevelTree S.sphere f ∧
        T.parent (f S.root) = some T.root ∧ T.w (f S.root) = z
  /-- Every bubbling point `z` of the chart at `∞` in the disc of radius `L.r⁻¹` carries a
  balanced, stable tree of attached spheres, a full subtree of `T` hanging from the root at the
  point `1 / z` of the affine chart. -/
  exists_atInfty (z : ℝ × ℝ) : z ∈ L.atInfty.Z → ‖equivRealProdCLM.symm z‖ < L.r⁻¹ →
    ∃ S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property
          (g k (OnePoint.invChart.symm (equivRealProdCLM.symm y))))
        (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.atInfty.m z),
      S.IsBalanced η ∧ S.IsStable ∧ S.IsAttached S.sphere ∧
      S.sphere S.root ∞ = L.w₀ (OnePoint.invChart.symm (equivRealProdCLM.symm z)) ∧
      ∃ f : S.ι ↪ T.ι, T.IsFullSubtreeEmbedding u S.toBubbleLevelTree S.sphere f ∧
        T.parent (f S.root) = some T.root ∧
        T.w (f S.root) = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹

/-- **The tree of spheres of a sphere component's limit, with its trees at the bubbling points.**
Let `L` be a `SphereBubbleTreeLimit` that does not bubble at `∞`. There are a rooted tree of bubble
levels `T`, pinned at `0`, and spheres `u` of its levels that form a tree of `L` with its trees at
the bubbling points (`IsBubbleLevelTreeOf`). The total energy of these spheres, in
`IsBubbleLevelTreeOf.sum_energy`, is the limit of the energies of the components
(`SphereBubbleTreeLimit.tendsto_sphereEnergy`). -/
theorem exists_bubbleLevelTree (L : SphereBubbleTreeLimit e δ η x v g)
    (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) :
    ∃ (T : BubbleLevelTree 0) (u : T.ι → OnePoint ℂ → M), L.IsBubbleLevelTreeOf T u := by
  classical
  -- The bubbling points that carry a tree, in each chart.
  set A := L.affine.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < L.r with hA
  set B := L.atInfty.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < L.r⁻¹ with hB
  have hAZ (z : A) : z.val ∈ L.affine.Z := (Finset.mem_filter.1 z.property).1
  have hAr (z : A) : equivRealProdCLM.symm z.val ∈ ball (0 : ℂ) L.r :=
    mem_ball_zero_iff.2 (Finset.mem_filter.1 z.property).2
  have hBZ (z : B) : z.val ∈ L.atInfty.Z := (Finset.mem_filter.1 z.property).1
  have hBr (z : B) : equivRealProdCLM.symm z.val ∈ ball (0 : ℂ) L.r⁻¹ :=
    mem_ball_zero_iff.2 (Finset.mem_filter.1 z.property).2
  have hB0 (z : B) : equivRealProdCLM.symm z.val ≠ 0 :=
    equivRealProdCLM.symm.map_ne_zero_iff.2 (ne_of_mem_of_not_mem (hBZ z) hL)
  choose SA hSA using fun z : A ↦
    hasAttachedBubbleTree_iff.1 (L.affine.hasAttachedBubbleTree z.val (hAZ z) (hAr z))
  choose SB hSB using fun z : B ↦
    hasAttachedBubbleTree_iff.1 (L.atInfty.hasAttachedBubbleTree z.val (hBZ z) (hBr z))
  -- The points of the grafts, in the affine chart, and the trees grafted there.
  let pt : A ⊕ B → ℝ × ℝ :=
    Sum.elim (fun z ↦ z.val) fun z ↦ equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹
  have hpt : pt.Injective := injective_sumElim_inv
    (fun z hz ↦ (Finset.mem_filter.1 hz).2) (fun z hz ↦ (Finset.mem_filter.1 hz).2)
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
  · intro a ha hu
    induction a using BubbleLevelTree.graft_induction with
    | inl a => exact absurd (by simp [T]) ha
    | inr k j =>
      refine le_trans ?_
        (BubbleLevelTree.natCard_parent_eq_some_le_natCard_graft_inr _ _ _ _ _ _ k j)
      rcases k with z | z
      · exact (SA z).two_le_natCard_of_sphere_eq j ((hSA z).2.1.two_le_card j)
          (by simpa [u, w] using hu)
      · exact (SB z).two_le_natCard_of_sphere_eq j ((hSB z).2.1.two_le_card j)
          (by simpa [u, w] using hu)
  · rw [BubbleLevelTree.sum_graftSphere, Fintype.sum_sum_type,
      ← L.affine.sum_filter_norm_lt_eq_sum, ← L.atInfty.sum_filter_norm_lt_eq_sum, ← hA, ← hB,
      ← Finset.sum_coe_sort A, ← Finset.sum_coe_sort B]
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
    · exact .inl ⟨z.val, hAZ z, (Finset.mem_filter.1 z.property).2,
        (BubbleLevelTree.graft_w_graftInr ..).trans (S _).w_root⟩
    · exact .inr ⟨z.val, hBZ z, (Finset.mem_filter.1 z.property).2,
        (BubbleLevelTree.graft_w_graftInr ..).trans (S _).w_root⟩
  · intro z hz hzr
    have hzA : z ∈ A := Finset.mem_filter.2 ⟨hz, hzr⟩
    have h := (BubbleLevelTree.isFullSubtreeEmbedding_recenter_iff _).1 (hsub (.inl ⟨z, hzA⟩))
    exact ⟨SA ⟨z, hzA⟩, (hSA _).1, (hSA _).2.1, (hSA _).2.2.1, (hSA _).2.2.2, _, h,
      (BubbleLevelTree.graft_parent_graftInr_root ..).trans
        (congrArg some (BubbleLevelTree.graft_root ..).symm),
      (BubbleLevelTree.graft_w_graftInr ..).trans (S _).w_root⟩
  · intro z hz hzr
    have hzB : z ∈ B := Finset.mem_filter.2 ⟨hz, hzr⟩
    have h := (BubbleLevelTree.isFullSubtreeEmbedding_recenter_iff _).1 (hsub (.inr ⟨z, hzB⟩))
    exact ⟨SB ⟨z, hzB⟩, (hSB _).1, (hSB _).2.1, (hSB _).2.2.1, (hSB _).2.2.2, _, h,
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
    (SA : (z : L.affine.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < L.r) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property (g k (equivRealProdCLM.symm y)))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val))
    (fA : ∀ z, (SA z).ι ↪ T.ι)
    (hfA : ∀ z, T.IsFullSubtreeEmbedding u (SA z).toBubbleLevelTree (SA z).sphere (fA z))
    (hrA : ∀ z, T.parent (fA z (SA z).root) = some T.root)
    (hwA : ∀ z, T.w (fA z (SA z).root) = z.val)
    (SB : (z : L.atInfty.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < L.r⁻¹) →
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
  have hpA z i j (h : (SA z).parent j = some i) := (hfA z).parent_eq j i h
  have hpB z i j (h : (SB z).parent j = some i) := (hfB z).parent_eq j i h
  have hAr (z : L.affine.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < L.r) :
      ‖equivRealProdCLM.symm z.val‖ < L.r :=
    (Finset.mem_filter.1 z.property).2
  have hBr (z : L.atInfty.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < L.r⁻¹) :
      ‖equivRealProdCLM.symm z.val‖ < L.r⁻¹ :=
    (Finset.mem_filter.1 z.property).2
  have hB0 (z : L.atInfty.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < L.r⁻¹) :
      equivRealProdCLM.symm z.val ≠ 0 :=
    equivRealProdCLM.symm.map_ne_zero_iff.2
      (ne_of_mem_of_not_mem (Finset.mem_filter.1 z.property).1 hL)
  -- The trees of both charts, as one family.
  let κ := (L.affine.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < L.r) ⊕
    (L.atInfty.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < L.r⁻¹)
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
    have h := injective_sumElim_sigma (fun z ↦ (fA z).injective) (fun z ↦ (fB z).injective) hpA
      hpB hrA hrB Subtype.val_injective Subtype.val_injective hAr hBr hB0 hwA hwB
    rintro (z | z) (z' | z') hzz
    · cases (h (a₁ := .inl ⟨z, _⟩) (a₂ := .inl ⟨z', _⟩) hzz); rfl
    · cases h (a₁ := .inl ⟨z, _⟩) (a₂ := .inr ⟨z', _⟩) hzz
    · cases h (a₁ := .inr ⟨z, _⟩) (a₂ := .inl ⟨z', _⟩) hzz
    · cases (h (a₁ := .inr ⟨z, _⟩) (a₂ := .inr ⟨z', _⟩) hzz); rfl
  -- Every child of the root is the root of one of the trees, found at the same point.
  have hcov (c : T.ι) (hc : T.parent c = some T.root) : ∃ k, f k (S k).root = c := by
    rcases hT.w_of_parent_eq_some_root c hc with ⟨z, hz, hzr, hw⟩ | ⟨z, hz, hzr, hw⟩
    · exact ⟨.inl ⟨z, Finset.mem_filter.2 ⟨hz, hzr⟩⟩,
        T.injOn_w T.root (hrA _) hc ((hwA _).trans hw.symm)⟩
    · exact ⟨.inr ⟨z, Finset.mem_filter.2 ⟨hz, hzr⟩⟩,
        T.injOn_w T.root (hrB _) hc ((hwB _).trans hw.symm)⟩
  rw [BubbleLevelTree.sum_eq_add_sum_sum_of_isFullSubtreeEmbedding hf hr hinj hcov φ,
    hT.sphere_root, Fintype.sum_sum_type]

end SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

end
