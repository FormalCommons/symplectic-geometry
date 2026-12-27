/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingPointRootComponents
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.SimplexPoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.Contract
import SymplecticGeometry.Geometry.Symplectic.JHolomorphic.Energy.Surface

/-!
# The trees of the root components hung on the tree of a bubbling point of the limit cylinder

Let `T` be the stable, balanced, attached tree of spheres of shifted cylinders `u_k` at a
bubbling point `z` of their limit `v`, as the theorem
`exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap`
(`CylinderBubbleTree/Sphere.lean`) gives it, and let finitely many root components `a l`, pairwise
distinct at each step, be attached to the cylinders at shifted points `y l k → z`. Let each
component come with a limit `L l` and, as
`Trajectory.exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`
(`SphereBubbleTree/Forest.lean`) gives it, with the energies of
`Trajectory.sum_isAncestor_sum_energy_eq_sum_totalEnergy`, either a stable tree of attached,
smooth, `σ.J (L l).b₀`-holomorphic spheres whose root sphere takes at `∞` the limit `q l` of the
component at its node, with total energy `E l` and sums `Φ l f` of the functions `f` that vanish
on constant maps, or `E l = 0` and `Φ l f = 0`. This file puts `T` and these trees into one tree
of spheres, rooted at `z`.

## The components in the neck at the root

The components whose readings at the root of `T` tend to `∞` lie in the neck between the limit
cylinder and the root of `T`, which is not a neck above a level of `T`. They are handled on the
tree `T.addRoot z` (`BubbleTreeAddRoot.lean`), which has a new root level with the constant
sphere `T.sphere T.root ∞` above the root of `T`: on it, they lie in the neck above the old root.
`Trajectory.exists_pos_forall_exists_strictMono_isLevelData_isNeckData_addRoot`
(`BubblingPointRootComponents.lean`) gives the level data and the neck data of all the components
on that tree. The components without a tree, whose total energy is `0`, are left out of these
data (`BubbleLevelTree.IsLevelData.comp_injective`, `BubbleLevelTree.IsNeckData.comp_injective`).

`BubbleLevelTree.exists_isAttached_sum_eq_of_isLevelData_isNeckData`
(`BubbleTreeHang/Contract.lean`) then hangs the trees of the components on the levels and in the
necks of `T.addRoot z`, as
`Trajectory.exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees`
(`SphereBubbleTree/ChildTrees.lean`) does for the children of a sphere component. Every level of
the result but its root is stable, since `T` is stable; the new root, whose sphere is constant, is
stable when it has at least two children, and is otherwise erased by a contraction, as in the
proof of `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children`
(`SphereBubbleTree/Merge.lean`).

## The almost complex structures and the energies

The trees of the components are for the structure `σ.J (L l).b₀`, and `T` for
`σ.J (ℓ.curve z.1)`; these agree by
`Trajectory.SphereBubbleTreeLimit.b₀_eq_curve_of_cylinderCoord_eq`
(`SphereBubbleTree/SimplexPoint.lean`). The energies of the spheres of `T` add up to the mass
`m z` by the field `eq_sum_energy` of `TauCeti.SmoothTwoForm.BubbleTreeSpheres`
(`BubbleTreeEnergy.lean`).

The hanging and the contraction keep every sphere of `T` and of the trees of the components, and
add or erase only constant ones, so the sum over the new tree of a function that vanishes on
constant maps is its sum over `T` plus `∑ l, Φ l f`. The energy is such a function
(`SmoothTwoForm.energy_const`), and `Φ l` takes the value `E l` at it, which gives the energy sum.

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none`:
  the tree of a bubbling point of the limit cylinder with the trees of the root components that
  fall at it, in one stable tree of attached, smooth, pseudoholomorphic spheres whose energies add
  up to the mass of the bubbling point plus the energies of the trees of the components, and
  over whose spheres a function that vanishes on constant maps sums to its sum over the spheres
  of the tree of the bubbling point plus its sums over the trees of the components.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)
open SymplecticGeometry (complexCurveOrientation IsConvergentRoot)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

namespace SymplecticGeometry.Floer

namespace Trajectory

open MeasureTheory Metric TauCeti NodalGluing
open scoped Manifold TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

open Classical in
/-- The sum of `E` over a finite type split into a set `r` and the sets `s` and `t` that cover
its complement disjointly, when `E` vanishes off `P`: the sum over the elements of `s` that
satisfy `P`, plus the sum over those of `t ⊕ r`. -/
private theorem sum_subtype_add_sum_subtype_eq_sum {κ : Type} [Fintype κ] {r : Set κ}
    {s t : Set {l // l ∉ r}} (hdisj : Disjoint s t) (hst : ∀ l, l ∈ s ∨ l ∈ t) {P : κ → Prop}
    {β : Type*} [AddCommMonoid β] {E : κ → β} (h0 : ∀ l, ¬P l → E l = 0) :
    ∑ b : {b : ↑s // P b.val.val}, E b.val.val.val +
        ∑ a : {a : ↑t ⊕ ↑r // P (Sum.elim (fun a ↦ a.val.val) (fun a ↦ a.val) a)},
          E (Sum.elim (fun a ↦ a.val.val) (fun a ↦ a.val) a.val) =
      ∑ l, E l := by
  set ιn : ↑t ⊕ ↑r → κ := Sum.elim (fun a ↦ a.val.val) fun a ↦ a.val
  have h1 : ∑ b : {b : ↑s // P b.val.val}, E b.val.val.val = ∑ b : ↑s, E b.val.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun b : ↑s ↦ P b.val.val) (fun b ↦ E b.val.val),
      Fintype.sum_eq_zero (fun b : {b : ↑s // ¬P b.val.val} ↦ E b.val.val.val)
        (fun b ↦ h0 _ b.property), add_zero]
  have h2 : ∑ a : {a : ↑t ⊕ ↑r // P (ιn a)}, E (ιn a.val) =
      ∑ a : ↑t, E a.val.val + ∑ l : ↑r, E l.val := by
    have : ∑ a : ↑t ⊕ ↑r, E (ιn a) = ∑ a : {a : ↑t ⊕ ↑r // P (ιn a)}, E (ιn a.val) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun a ↦ P (ιn a)) (fun a ↦ E (ιn a)),
        Fintype.sum_eq_zero (fun a : {a // ¬P (ιn a)} ↦ E (ιn a.val)) (fun a ↦ h0 _ a.property),
        add_zero]
    rw [← this, Fintype.sum_sum_type]
    rfl
  have h3 : ∑ l : {l // l ∉ r}, E l = ∑ b : ↑s, E b.val + ∑ a : ↑t, E a.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ s) (fun l : {l // l ∉ r} ↦ E l)]
    congr 1
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun l ↦
      ⟨fun h ↦ (hst l).resolve_left h, fun h h' ↦ Set.disjoint_left.1 hdisj h' h⟩) _ _
      fun _ ↦ rfl
  rw [h1, h2, ← Fintype.sum_subtype_add_sum_subtype (· ∈ r) E, h3]
  abel

/-- **The tree of a bubbling point of the limit cylinder, with the trees of the root components
that fall at it.** Take the setting of
`exists_pos_forall_exists_strictMono_isLevelData_isNeckData_addRoot`: shifted cylinder maps
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` that converge to `v` off the translates of `Z`,
and assume moreover that the points `(x k).flowLine (i k) (c k)` tend to `ℓ 0`. There is
`η₁ > 0` with the following property.

Let `η < η₁`, `χ` a subsequence, `z ∈ Z` and `T` a tree of spheres of the rescalings of
`u_{χ k}` at `z`, balanced for `η`, stable and with attached spheres. Let `a l k`, for `l` in a
finite type, be sphere components of `x k` with no parent, pairwise distinct for each `k`,
attached to the cylinder `i k` at points with the coordinates `(c_k + s, t)` for some
`y l k = (s, t')` with `t` the class of `t'`, where `y l k → z`, and whose values at their node
toward the cylinder tend to `q l`. Let `L l` be a limit of the components `a l (χ k)`, and let each
component either have a tree of attached, smooth, `σ.J (L l).b₀`-holomorphic spheres whose root
sphere takes the value `q l` at `∞`, on which every level with a constant sphere has at least two
children, whose energies add up to `E l`, and over whose spheres every function `f` that vanishes
on constant maps sums to `Φ l f`; or have `E l = 0` and `Φ l f = 0` for every such `f`.

Then there is a tree rooted at `z` of attached, smooth, `σ.J (ℓ.curve z.1)`-holomorphic spheres,
whose root sphere takes at `∞` the value of the root sphere of `T`, that is, the limit of `v` at
`z`, on which every level with a constant sphere has at least two children, and whose energies add
up to `m z + ∑ l, E l`. Moreover, for every function `f` on maps `OnePoint ℂ → M`, with values in
an additive commutative monoid, that vanishes on constant maps, the sum of `f` over its spheres is
the sum of `f` over the spheres of `T` plus `∑ l, Φ l f`. -/
theorem exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)}
    {x : (k : ℕ) → Trajectory σ γx (γy k) (β k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ} {ℓ : SimplexFlowLine n}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hℓ : Tendsto (fun k ↦ (x k).flowLine (i k) (c k)) atTop (𝓝 (ℓ 0)))
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y)))
    (hv : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      Tendsto (fun k ↦ (x k).cylinderMap (i k) (c k + y.1, y.2)) atTop (𝓝 (v y))) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
      T.IsBalanced η → T.IsStable → T.IsAttached T.sphere →
      ∀ ⦃κ : Type⦄ [Fintype κ] ⦃a : κ → ∀ k, {v // v ∉ range (x k).domain.cylinders}⦄,
      (∀ k, Injective (a · k)) →
      (∀ l k, (x k).domain.parent (a l k) = none) →
      (∀ l k, (x k).domain.attachedIndex (a l k) = i k) →
      ∀ ⦃y : κ → ℕ → ℝ × ℝ⦄, (∀ l k, OnePoint.cylinderCoord
        ((x k).domain.attachmentPoint (a l k)) =
          (c k + (y l k).1, ((y l k).2 : AddCircle (1 : ℝ)))) →
      (∀ l, Tendsto (y l) atTop (𝓝 z)) →
      ∀ ⦃q : κ → M⦄, (∀ l, Tendsto (fun k ↦ (x k).sphereMap (a l k).property
        (flagPoint (x k).domain.data ((x k).domain.parentDart (a l k))).2) atTop (𝓝 (q l))) →
      ∀ ⦃δ : ℝ⦄ ⦃η' : κ → ℝ⦄ ⦃g : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄
        (L : ∀ l, SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun k ↦ γy (χ k))
          (β := fun k ↦ β (χ k)) e δ (η' l) (fun k ↦ x (χ k)) (fun k ↦ a l (χ k)) (g l))
        ⦃E : κ → ℝ⦄ ⦃Φ : κ → ∀ {γ : Type} [AddCommMonoid γ], ((OnePoint ℂ → M) → γ) → γ⦄,
      (∀ l, (∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
          R.IsAttached U ∧ U R.root ∞ = q l ∧
          (∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}) ∧
          (∀ X, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U X)) ∧
          (∀ X, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (σ.J (L l).b₀) (U X)) ∧
          ∑ X, ω.energy (σ.J (L l).b₀)
              (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
              (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) = E l ∧
          ∀ {γ : Type} [AddCommMonoid γ] (f : (OnePoint ℂ → M) → γ),
            (∀ m, f (fun _ ↦ m) = 0) → ∑ X, f (U X) = Φ l f) ∨
        (E l = 0 ∧ ∀ {γ : Type} [AddCommMonoid γ] (f : (OnePoint ℂ → M) → γ),
            (∀ m, f (fun _ ↦ m) = 0) → Φ l f = 0)) →
      ∃ (R : BubbleLevelTree z) (U : R.ι → OnePoint ℂ → M),
        R.IsAttached U ∧ U R.root ∞ = T.sphere T.root ∞ ∧
        (∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}) ∧
        (∀ X, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U X)) ∧
        (∀ X, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (σ.J (ℓ.curve z.1)) (U X)) ∧
        ∑ X, ω.energy (σ.J (ℓ.curve z.1))
            (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) = m z + ∑ l, E l ∧
        ∀ {γ : Type} [AddCommMonoid γ] (f : (OnePoint ℂ → M) → γ), (∀ m, f (fun _ ↦ m) = 0) →
          ∑ X, f (U X) = ∑ X, f (T.sphere X) + ∑ l, Φ l f := by
  classical
  obtain ⟨η₁, hη₁, H⟩ :=
    exists_pos_forall_exists_strictMono_isLevelData_isNeckData_addRoot he he_inj hZ hvper hvint
      hm hv
  refine ⟨η₁, hη₁, fun η hη χ hχ z hz T hTb hTs hTa κ _ a ha hpar hidx y hy hyz q hq δ η' g L E
    Φ hS ↦ ?_⟩
  obtain ⟨φ, -, r, -, s, t, hdisj, hst, ⟨j, q', hj⟩, n', m', p', -, hpar', hval, hneck⟩ :=
    (H hη hχ hz T hTb hTa).2 ha hpar hidx hy hyz hq
  -- The trees of the components are for the structure of the limit cylinder at `z`.
  have hb₀ (l : κ) : (L l).b₀ = ℓ.curve z.1 :=
    (L l).b₀_eq_curve_of_cylinderCoord_eq hχ.tendsto_atTop (hidx l) (hy l) (hyz l) hℓ
  -- The components that have a tree; the others add `0` to the sum.
  set P : κ → Prop := fun l ↦ ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
    R.IsAttached U ∧ U R.root ∞ = q l ∧
    (∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}) ∧
    (∀ X, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U X)) ∧
    (∀ X, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (σ.J (L l).b₀) (U X)) ∧
    ∑ X, ω.energy (σ.J (L l).b₀) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) = E l ∧
    ∀ {γ : Type} [AddCommMonoid γ] (f : (OnePoint ℂ → M) → γ),
      (∀ m, f (fun _ ↦ m) = 0) → ∑ X, f (U X) = Φ l f
  choose S V hV hVr hVS hVs hVJ _ hVΦ using fun l : {l // P l} ↦ l.property
  let ιn : ↑t ⊕ ↑r → κ := Sum.elim (fun a ↦ a.val.val) fun a ↦ a.val
  -- The level data and the neck data of the components that have a tree.
  have hl := hj.comp_injective (f := fun b : {b : ↑s // P b.val.val} ↦ b.val)
    Subtype.val_injective
  have hVr' : (fun b : {b : ↑s // P b.val.val} ↦ q b.val.val.val) =
      fun b ↦ V ⟨_, b.property⟩ (S ⟨_, b.property⟩).root ∞ :=
    funext fun b ↦ (hVr ⟨_, b.property⟩).symm
  rw [hVr'] at hl
  -- Every level of `T.addRoot z` but its root is stable, since `T` is.
  have hstabT : ∀ a, a ≠ (T.addRoot z).root →
      (∀ w w', T.addRootSphere z T.sphere a w = T.addRootSphere z T.sphere a w') →
      2 ≤ Nat.card {c // (T.addRoot z).parent c = Option.some a} :=
    fun a ha hc ↦ BubbleLevelTree.two_le_natCard_graft_of_graftSphere_eq a
      (fun _ hi _ ↦ absurd (hi ▸ BubbleLevelTree.graft_root ..).symm ha)
      (fun _ b hb ↦ T.two_le_natCard_of_sphere_eq b
        (SmoothTwoForm.BubbleTreeLevels.isStable_iff.1 hTs b) hb)
      (BubbleLevelTree.addRootSphere_def (T := T.toBubbleLevelTree) z T.sphere ▸ hc)
  obtain ⟨R, U, hUA, hUr, hUS, hUV, hUsum⟩ :=
    BubbleLevelTree.exists_isAttached_sum_eq_of_isLevelData_isNeckData (T.addRoot z)
      (BubbleLevelTree.isAttached_addRootSphere _ z hTa) hstabT
      ⟨_, BubbleLevelTree.addRootEmb_ne_root _ z T.root⟩ _ (fun b ↦ hV _) hl (fun b ↦ hVS _)
      _ (hneck.comp_injective (f := fun a : {a : ↑t ⊕ ↑r // P (ιn a)} ↦ a.val)
        Subtype.val_injective)
      (fun a h ↦ by
        have := hpar' a.val
        rw [h, BubbleLevelTree.parent_root] at this
        exact Option.some_ne_none _ this.symm)
      (N := fun a ↦ S ⟨_, a.property⟩) (W := fun a ↦ V ⟨_, a.property⟩) (fun a ↦ hV _)
      (fun a ↦ (hVr _).trans (hval a.val).symm) (fun a ↦ hVS _)
  -- Each sphere of the new tree is constant, one of `T`, or one of the trees of the components.
  have hreg (X : R.ι) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U X) ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (σ.J (ℓ.curve z.1)) (U X) := by
    obtain ⟨w, h⟩ | ⟨a, h⟩ | ⟨b, k, h⟩ | ⟨a, k, h⟩ := hUV X <;> rw [h]
    · exact ⟨contMDiff_const, isPseudoholomorphic_const _ _ w⟩
    · obtain rfl | ⟨b, rfl⟩ := BubbleLevelTree.eq_root_or_exists_addRootEmb_eq _ z a
      · rw [BubbleLevelTree.addRootSphere_root]
        exact ⟨contMDiff_const, isPseudoholomorphic_const _ _ _⟩
      · rw [BubbleLevelTree.addRootSphere_addRootEmb]
        exact ⟨T.contMDiff_sphere b, T.isPseudoholomorphic_sphere b⟩
    · exact ⟨hVs _ k, hb₀ _ ▸ hVJ _ k⟩
    · exact ⟨hVs _ k, hb₀ _ ▸ hVJ _ k⟩
  -- A sum over the new tree of a function that vanishes on constant maps splits over the pieces.
  have hsum {γ : Type} [AddCommMonoid γ] (f : (OnePoint ℂ → M) → γ)
      (hf : ∀ m, f (fun _ ↦ m) = 0) : ∑ X, f (U X) = ∑ X, f (T.sphere X) + ∑ l, Φ l f := by
    rw [hUsum.sum_eq f hf,
      (BubbleLevelTree.hasSphereSum_addRootSphere _ _ _).sum_eq f hf, add_assoc]
    simp only [fun l ↦ hVΦ l f hf]
    exact congrArg (_ + ·) (sum_subtype_add_sum_subtype_eq_sum hdisj hst
      fun l hl ↦ ((hS l).resolve_left hl).2 f hf)
  set En : (OnePoint ℂ → M) → ℝ := ω.energy (σ.J (ℓ.curve z.1))
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
    (complexCurveOrientation ℂ (OnePoint ℂ))
  -- The value of `Φ l` at the energy is `E l`.
  have hE (l : κ) : Φ l En = E l := by
    rcases hS l with ⟨R, U, -, -, -, -, -, hU, hUΦ⟩ | ⟨h0, hΦ0⟩
    · rw [← hUΦ En SmoothTwoForm.energy_const, ← hU, hb₀]
    · rw [hΦ0 En SmoothTwoForm.energy_const, h0]
  refine ⟨R, U, hUA, by rw [hUr, BubbleLevelTree.addRootSphere_root], hUS, fun X ↦ (hreg X).1,
    fun X ↦ (hreg X).2, ?_, hsum⟩
  rw [hsum En SmoothTwoForm.energy_const, ← T.eq_sum_energy]
  simp only [hE]

end Trajectory

end SymplecticGeometry.Floer

end
