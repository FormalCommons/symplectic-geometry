/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreePseudoholomorphic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeLevelSources
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingPointRootComponents
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.SimplexPoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.AddRoot
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.Contract

/-!
# The trees of the root components hung on the tree of a bubbling point of the limit cylinder

Let `T` be the stable, balanced, attached tree of spheres of shifted cylinders `u_k` at a
bubbling point `z` of their limit `v`, as the theorem
`exists_pos_forall_le_exists_strictMono_isAttachedChildBubbleTree_and_spheres_cylinderMap`
(`CylinderBubbleTree/Sphere.lean`) gives it, and let finitely many root components `a l`, pairwise
distinct at each step, be attached to the cylinders at shifted points `y l k → z`. Let each
component come with a limit `L l` and, as
`Trajectory.exists_pos_forall_exists_strictMono_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`
(`SphereBubbleTree/Forest.lean`) gives it, either a stable tree of attached, smooth,
`σ.J (L l).b₀`-holomorphic spheres whose root sphere takes at `∞` the limit `q l` of the component
at its node, with sums `Φ l f` of the functions `f` that vanish on constant maps, or `Φ l f = 0`
for all such `f`. This file puts `T` and these trees into one tree of spheres, rooted at `z`.

## The components in the neck at the root

The components whose readings at the root of `T` tend to `∞` lie in the neck between the limit
cylinder and the root of `T`, which is not a neck above a level of `T`. They are handled on the
tree `T.addRoot z` (`BubbleTreeAddRoot.lean`), which has a new root level with the constant
sphere `T.sphere T.root ∞` above the root of `T`: on it, they lie in the neck above the old root.
`Trajectory.exists_pos_forall_exists_strictMono_isLevelData_isNeckData_addRoot`
(`BubblingPointRootComponents.lean`) gives the level data and the neck data of all the components
on that tree. The components without a tree, whose total energy is `0`, are left out of these
data (`BubbleLevelTree.IsLevelData.comp_injective`, `BubbleLevelTree.IsNeckData.comp_injective`).

`BubbleLevelTree.exists_isStableAttached_hasSameSpheres_of_isLevelData_isNeckData`
(`BubbleTreeHang/Contract.lean`) then hangs the trees of the components on the levels and in the
necks of `T.addRoot z`, as
`Trajectory.exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees`
(`SphereBubbleTree/ChildTrees.lean`) does for the children of a sphere component. Every level of
the result but its root is stable, since `T` is stable. The new root has a constant sphere and one
child, and no level data sit on it, so it still has at most one child after the hanging and is
erased by a contraction, as in the proof of
`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children`
(`SphereBubbleTree/Merge.lean`). Every level of `T` thus survives, and the account of where each
level comes from that the hanging gives is restated in terms of `T`, the trees of the components
and the points of the components read at the levels of `T`, along the composite subsequence
(`BubbleLevelTree.IsRescalingTree.of_comp`).

## The almost complex structures and the energies

The trees of the components are for the structure `σ.J (L l).b₀`, and `T` for
`σ.J (ℓ.curve z.1)`; these agree by
`Trajectory.SphereBubbleTreeLimit.b₀_eq_curve_of_isAttachmentLift`
(`SphereBubbleTree/SimplexPoint.lean`). The energies of the spheres of `T` add up to the mass
`m z` by the field `eq_sum_energy` of `TauCeti.SmoothTwoForm.BubbleTreeSpheres`
(`BubbleTreeEnergy.lean`).

The hanging and the contraction keep every sphere of `T` and of the trees of the components, and
add or erase only constant ones, so the sum over the new tree of a function that vanishes on
constant maps is its sum over `T` plus `∑ l, Φ l f`. The energy is such a function
(`SmoothTwoForm.energy_const`), so the energies of the new tree add up to `m z` plus the values of
the `Φ l` at the energy.

The spheres themselves are kept track of too. Each component comes with a family of spheres
`W l`, such as the spheres of the fixed trees of the component and its descendants, whose
non-constant spheres are those of its tree, or which are all constant when it has no tree. The
non-constant spheres of the new tree are then those of `T` together with those of all the
families `W l`.

These sums are stated through `SymplecticGeometry.Floer.HasSphereSum` (`SphereSum.lean`), and the
statement that every such sum of a component is `0` is `HasSphereSum` over the empty family; the
energies are read off them by `SymplecticGeometry.Floer.HasSphereSum.sum_energy`. The
identification of the non-constant spheres is `SymplecticGeometry.Floer.HasSameSpheres`, also in
`SphereSum.lean`.

## Main definitions

* `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckPoint`: the readings of moving points at a
  level of a tree of levels, and the centre of a level with the moving points read at its parent
  whose readings at that level diverge along a given subsequence, as the sources of the trees of
  rescaled differences at a level or in a neck.
* `TauCeti.SmoothTwoForm.BubbleTreeSpheres.IsLevelOrNeckValue`: the value of the constant sphere of
  a ghost level from such a source, from the sphere of the level at a base point that is not a
  bubbling point of the level, or the point at `∞` of the sphere below the neck, with the
  attaching point of that sphere as base point.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.HasNeckCentre`: the relation between such a source
  and a set of points that says, for a neck, that its centre is in the set.
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.HasPlacedLifts`: the relation between such a source
  and a set of points that says, moreover, that the set holds every lift of a component with a
  tree that tends, along some further subsequence, to the place of the source, that is, to the
  limit of the points of the set at a level, or to the attaching point in a neck, with readings
  diverging at the level below the neck.

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none`:
  the tree of a bubbling point of the limit cylinder with the trees of the root components that
  fall at it, in one stable tree of attached, smooth, pseudoholomorphic spheres whose energies add
  up to the mass of the bubbling point plus the values at the energy of the sums `Φ l`, whose
  non-constant spheres are those of the tree of the bubbling point and of the given families of
  the components, and over whose spheres a function that vanishes on constant maps sums to its
  sum over the spheres of the tree of the bubbling point plus its sums over the trees of the
  components; along a subsequence, each of its levels is a level of the tree of the bubbling
  point, a level of the tree of a component, or a constant level of a tree of rescaled differences
  of the points of the components at a level or in a neck of the tree of the bubbling point; each
  such tree is indexed by every component with a tree whose points tend, along some further
  subsequence, to the place of that level or neck.
* `Trajectory.exists_pos_forall_exists_bubbleLevelTree_isConstRescaledLevel_of_parent_eq_none`:
  the same tree, with the last claim stated for each level on its own: a level of the tree of the
  bubbling point with its sphere, a level of the tree of a component, or a level that
  `BubbleLevelTree.IsConstRescaledLevelWithPoints` describes (`BubbleTreeLevelSources.lean`),
  with the readings at a level, or the centre and the points in a neck, of the tree of the
  bubbling point as its sources, the readings of the latter at the level below the neck diverging
  along the subsequence, and the value of its constant sphere: that of the sphere of the level at
  the base point of the tree of rescaled differences, a point that is not a bubbling point of the
  level, or, for the neck above the level `n`, that of the sphere of the level `n` at `∞`, the
  base point being then the point `T.w n` at which `n` is attached; the points of the witnessing
  tree include the centre `T.s' n` for such a neck, and, for either kind of source, every point
  of a component with a tree that tends, along some further subsequence, to the place of that
  level or neck.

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

namespace TauCeti.SmoothTwoForm.BubbleTreeLevels

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [NormedAddCommGroup F] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M} {e : M → F}
  {u : ℕ → ℝ × ℝ → M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ}
  {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ} (T : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)
  {κ : Type*}

/-- **The points of moving points `y l` at a level or in a neck of a tree of levels.** For a
level `c` of `T` (the source `Sum.inl c`), the sequence `w` is the reading
`ν ↦ T.levelCoord c ν (y l ν)` at `c` of one of the sequences `y l`. For the neck above a level
`n` of `T` (the source `Sum.inr n`), it is the centre `T.s' n` of `n`, or one of the `y l` read at
the parent of `n`, or `y l` itself when `n` is the root, whose readings
`T.levelCoord n (φ ν) (y l (φ ν))` at `n` tend to infinity in norm along the subsequence `φ`. -/
def IsLevelOrNeckPoint (y : κ → ℕ → ℝ × ℝ) (φ : ℕ → ℕ) : T.ι ⊕ T.ι → (ℕ → ℝ × ℝ) → Prop :=
  Sum.elim (fun c w ↦ ∃ l, w = fun ν ↦ T.levelCoord c ν (y l ν))
    fun n w ↦ w = T.s' n ∨ ∃ l, (w = fun ν ↦
      (T.parent n).elim (y l ν) fun c ↦ T.levelCoord c ν (y l ν)) ∧
        Tendsto (fun ν ↦ ‖T.levelCoord n (φ ν) (y l (φ ν))‖) atTop atTop

variable {T}

@[simp]
theorem isLevelOrNeckPoint_inl_iff {y : κ → ℕ → ℝ × ℝ} {φ : ℕ → ℕ} {c : T.ι}
    {w : ℕ → ℝ × ℝ} :
    T.IsLevelOrNeckPoint y φ (.inl c) w ↔ ∃ l, w = fun ν ↦ T.levelCoord c ν (y l ν) :=
  Iff.rfl

@[simp]
theorem isLevelOrNeckPoint_inr_iff {y : κ → ℕ → ℝ × ℝ} {φ : ℕ → ℕ} {n : T.ι}
    {w : ℕ → ℝ × ℝ} :
    T.IsLevelOrNeckPoint y φ (.inr n) w ↔
      w = T.s' n ∨ ∃ l, (w = fun ν ↦ (T.parent n).elim (y l ν) fun c ↦ T.levelCoord c ν (y l ν)) ∧
        Tendsto (fun ν ↦ ‖T.levelCoord n (φ ν) (y l (φ ν))‖) atTop atTop :=
  Iff.rfl

/-- **Along a further subsequence.** A point of the moving points `y l` at a level or in a neck
of `T` for the subsequence `φ` is one for `φ ∘ ψ`, for every `ψ` that tends to infinity. -/
theorem IsLevelOrNeckPoint.comp_tendsto {y : κ → ℕ → ℝ × ℝ} {φ ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) {s : T.ι ⊕ T.ι} {w : ℕ → ℝ × ℝ}
    (h : T.IsLevelOrNeckPoint y φ s w) : T.IsLevelOrNeckPoint y (φ ∘ ψ) s w := by
  rcases s with c | n
  · exact h
  · rcases h with h | ⟨l, hw, hl⟩
    · exact .inl h
    · exact .inr ⟨l, hw, hl.comp hψ⟩

/-- **Along a subsequence.** A point of the moving points `y l ∘ χ` at a level or in a neck of `T`
read along `χ`, for the subsequence `φ`, is a point of the `y l` at that level or in that neck of
`T`, for the subsequence `χ ∘ φ`, read along `χ`. -/
theorem IsLevelOrNeckPoint.of_compStrictMono {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    {y : κ → ℕ → ℝ × ℝ} {φ : ℕ → ℕ} {s : T.ι ⊕ T.ι} {w : ℕ → ℝ × ℝ}
    (h : (T.compStrictMono hχ hP).IsLevelOrNeckPoint (fun l ν ↦ y l (χ ν)) φ s w) :
    ∃ w', w = (fun ν ↦ w' (χ ν)) ∧ T.IsLevelOrNeckPoint y (χ ∘ φ) s w' := by
  rcases s with c | n
  · obtain ⟨l, rfl⟩ := isLevelOrNeckPoint_inl_iff.1 h
    exact ⟨fun ν ↦ T.levelCoord c ν (y l ν), by simp only [levelCoord_compStrictMono],
      isLevelOrNeckPoint_inl_iff.2 ⟨l, rfl⟩⟩
  · rcases isLevelOrNeckPoint_inr_iff.1 h with rfl | ⟨l, rfl, hl⟩
    · exact ⟨T.s' n, T.compStrictMono_s' hχ hP n, isLevelOrNeckPoint_inr_iff.2 (.inl rfl)⟩
    · refine ⟨fun ν ↦ (T.parent n).elim (y l ν) fun c ↦ T.levelCoord c ν (y l ν), by simp,
        isLevelOrNeckPoint_inr_iff.2 (.inr ⟨l, rfl, ?_⟩)⟩
      simpa only [levelCoord_compStrictMono, comp_apply] using hl

/-- **Read along a subsequence.** A point `w` of the moving points `y l` at a level or in a neck
of `T`, for the subsequence `χ ∘ φ`, gives, read along a strictly increasing `χ`, a point of the
moving points `y l ∘ χ` at that level or in that neck of `T` read along `χ`, for the subsequence
`φ`; `IsLevelOrNeckPoint.of_compStrictMono` goes the other way. -/
theorem IsLevelOrNeckPoint.compStrictMono {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    {y : κ → ℕ → ℝ × ℝ} {φ : ℕ → ℕ} {s : T.ι ⊕ T.ι} {w : ℕ → ℝ × ℝ}
    (h : T.IsLevelOrNeckPoint y (χ ∘ φ) s w) :
    (T.compStrictMono hχ hP).IsLevelOrNeckPoint (fun l ν ↦ y l (χ ν)) φ s fun ν ↦ w (χ ν) := by
  rcases s with c | n
  · obtain ⟨l, rfl⟩ := h
    exact ⟨l, by simp⟩
  · rcases h with rfl | ⟨l, rfl, hl⟩
    · exact .inl (T.compStrictMono_s' hχ hP n).symm
    · exact .inr ⟨l, by simp, by simpa only [levelCoord_compStrictMono, comp_apply] using hl⟩

/-- **Distinct moving points have distinct readings.** If the scales of a level `c` are eventually
nonzero, `χ` tends to infinity and the points `y l ν` are distinct for distinct `l` at every
step, then distinct indices `l` give distinct readings `fun ν ↦ T.levelCoord c (χ ν) (y l (χ ν))`
at `c` along `χ`. -/
theorem injective_levelCoord_comp {c : T.ι} (hε : ∀ᶠ k in atTop, T.ε c k ≠ 0) {χ : ℕ → ℕ}
    (hχ : Tendsto χ atTop atTop) {y : κ → ℕ → ℝ × ℝ} (hy : ∀ ν, Injective (y · ν)) :
    Injective fun l ν ↦ T.levelCoord c (χ ν) (y l (χ ν)) := fun l l' h ↦ by
  obtain ⟨ν, hν⟩ := (hχ.eventually (T.eventually_injective_levelCoord hε)).exists
  exact hy (χ ν) (hν (congrFun h ν))

/-- **Distinct moving points have distinct readings in a neck.** The same as
`injective_levelCoord_comp` for the readings at the parent of a level `n`, or the points
themselves when `n` is the root. -/
theorem injective_parent_elim_levelCoord_comp {n : T.ι}
    (hε : ∀ c, T.parent n = Option.some c → ∀ᶠ k in atTop, T.ε c k ≠ 0) {χ : ℕ → ℕ}
    (hχ : Tendsto χ atTop atTop) {y : κ → ℕ → ℝ × ℝ} (hy : ∀ ν, Injective (y · ν)) :
    Injective fun l ν ↦ (T.parent n).elim (y l (χ ν)) fun c ↦ T.levelCoord c (χ ν) (y l (χ ν)) :=
  fun l l' h ↦ by
    rcases hpar : T.parent n with _ | c
    · simp only [hpar, Option.elim_none] at h
      exact hy (χ 0) (congrFun h 0)
    · simp only [hpar, Option.elim_some] at h
      exact injective_levelCoord_comp (hε c hpar) hχ hy h

/-- **One lift for all the points read along a subsequence, fixing the centres and the lifts.**
There is a map `L` that lifts every point `w` of the moving points `y l ∘ χ` at a level or in a
neck of `T` read along a strictly increasing `χ`, for the subsequence `φ`, to a point `L s w` of
the `y l` at that level or in that neck of `T`, for the subsequence `χ ∘ φ`, whose reading along
`χ` is `w`, and that moreover

* sends the reading `fun ν ↦ T.s' n (χ ν)` of the centre of the neck above a level `n` back to
  `T.s' n`;
* sends the reading along `χ` of the reading `fun ν ↦ T.levelCoord c ν (y l ν)` at a level `c`
  back to it, when distinct indices `l` give distinct such readings along `χ`;
* sends the reading along `χ` of `y l` read at the parent of a level `n` (or of `y l` itself when
  `n` is the root) back to it, when distinct indices give distinct such readings along `χ` and
  this one is not the reading of the centre of `n`.

These three are what `HasPlacedLifts.of_compStrictMono` asks. -/
theorem exists_lift_isLevelOrNeckPoint_compStrictMono {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    (y : κ → ℕ → ℝ × ℝ) (φ : ℕ → ℕ) :
    ∃ L : T.ι ⊕ T.ι → (ℕ → ℝ × ℝ) → ℕ → ℝ × ℝ,
      (∀ s w, (T.compStrictMono hχ hP).IsLevelOrNeckPoint (fun l ν ↦ y l (χ ν)) φ s w →
        w = (fun ν ↦ L s w (χ ν)) ∧ T.IsLevelOrNeckPoint y (χ ∘ φ) s (L s w)) ∧
      (∀ n, L (.inr n) (fun ν ↦ T.s' n (χ ν)) = T.s' n) ∧
      (∀ c, Injective (fun l ν ↦ T.levelCoord c (χ ν) (y l (χ ν))) → ∀ l,
        L (.inl c) (fun ν ↦ T.levelCoord c (χ ν) (y l (χ ν))) =
          fun ν ↦ T.levelCoord c ν (y l ν)) ∧
      ∀ n, Injective (fun l ν ↦ (T.parent n).elim (y l (χ ν)) fun c ↦
          T.levelCoord c (χ ν) (y l (χ ν))) → ∀ l,
        (fun ν ↦ (T.parent n).elim (y l (χ ν)) fun c ↦ T.levelCoord c (χ ν) (y l (χ ν))) ≠
          (fun ν ↦ T.s' n (χ ν)) →
        L (.inr n) (fun ν ↦ (T.parent n).elim (y l (χ ν)) fun c ↦
            T.levelCoord c (χ ν) (y l (χ ν))) =
          fun ν ↦ (T.parent n).elim (y l ν) fun c ↦ T.levelCoord c ν (y l ν) := by
  classical
  -- A reading at a level goes to the lift of an index that has it.
  obtain ⟨Lc, hLc⟩ : ∃ Lc : T.ι → (ℕ → ℝ × ℝ) → ℕ → ℝ × ℝ, ∀ c w,
      (∃ l, w = fun ν ↦ T.levelCoord c (χ ν) (y l (χ ν))) →
      ∃ l, (w = fun ν ↦ T.levelCoord c (χ ν) (y l (χ ν))) ∧
        Lc c w = fun ν ↦ T.levelCoord c ν (y l ν) :=
    ⟨fun c ↦ extend (fun l ν ↦ T.levelCoord c (χ ν) (y l (χ ν)))
      (fun l ν ↦ T.levelCoord c ν (y l ν)) id, fun c w ⟨l, hl⟩ ↦ by
        have h : ∃ l, (fun ν ↦ T.levelCoord c (χ ν) (y l (χ ν))) = w := ⟨l, hl.symm⟩
        dsimp only
        rw [extend_def, dite_eq_left_of_eq_true (eq_true h)]
        exact ⟨_, h.choose_spec.symm, rfl⟩⟩
  -- In a neck, the reading of the centre goes to the centre; another reading goes to the lift of
  -- an index that has it, chosen among the indices whose readings diverge at `n` if there is one.
  obtain ⟨Ln, hLs, hLn⟩ : ∃ Ln : T.ι → (ℕ → ℝ × ℝ) → ℕ → ℝ × ℝ,
      (∀ n, Ln n (fun ν ↦ T.s' n (χ ν)) = T.s' n) ∧ ∀ n w, w ≠ (fun ν ↦ T.s' n (χ ν)) →
      (∃ l, w = fun ν ↦ (T.parent n).elim (y l (χ ν)) fun c ↦ T.levelCoord c (χ ν) (y l (χ ν))) →
      ∃ l, (w = fun ν ↦ (T.parent n).elim (y l (χ ν)) fun c ↦
          T.levelCoord c (χ ν) (y l (χ ν))) ∧
        ((∃ l', (w = fun ν ↦ (T.parent n).elim (y l' (χ ν)) fun c ↦
          T.levelCoord c (χ ν) (y l' (χ ν))) ∧
          Tendsto (fun ν ↦ ‖T.levelCoord n (χ (φ ν)) (y l' (χ (φ ν)))‖) atTop atTop) →
          Tendsto (fun ν ↦ ‖T.levelCoord n (χ (φ ν)) (y l (χ (φ ν)))‖) atTop atTop) ∧
        Ln n w = fun ν ↦ (T.parent n).elim (y l ν) fun c ↦ T.levelCoord c ν (y l ν) := by
    refine ⟨fun n w ↦ if w = (fun ν ↦ T.s' n (χ ν)) then T.s' n else
      extend
        (fun (l : {l // Tendsto (fun ν ↦ ‖T.levelCoord n (χ (φ ν)) (y l (χ (φ ν)))‖)
            atTop atTop}) ν ↦ (T.parent n).elim (y l.val (χ ν)) fun c ↦
          T.levelCoord c (χ ν) (y l.val (χ ν)))
        (fun l ν ↦ (T.parent n).elim (y l.val ν) fun c ↦ T.levelCoord c ν (y l.val ν))
        (extend (fun l ν ↦ (T.parent n).elim (y l (χ ν)) fun c ↦
            T.levelCoord c (χ ν) (y l (χ ν)))
          (fun l ν ↦ (T.parent n).elim (y l ν) fun c ↦ T.levelCoord c ν (y l ν)) id) w,
      fun n ↦ ite_eq_left_of_eq_true _ _ (eq_true rfl), fun n w hc ⟨l, hl⟩ ↦ ?_⟩
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    by_cases h : ∃ l : {l // Tendsto (fun ν ↦ ‖T.levelCoord n (χ (φ ν)) (y l (χ (φ ν)))‖)
        atTop atTop}, (fun ν ↦ (T.parent n).elim (y l.val (χ ν)) fun c ↦
          T.levelCoord c (χ ν) (y l.val (χ ν))) = w
    · rw [extend_def, dite_eq_left_of_eq_true (eq_true h)]
      exact ⟨_, h.choose_spec.symm, fun _ ↦ h.choose.property, rfl⟩
    · have h' : ∃ l, (fun ν ↦ (T.parent n).elim (y l (χ ν)) fun c ↦
          T.levelCoord c (χ ν) (y l (χ ν))) = w := ⟨l, hl.symm⟩
      rw [extend_apply' _ _ _ h, extend_def, dite_eq_left_of_eq_true (eq_true h')]
      exact ⟨_, h'.choose_spec.symm, fun ⟨l', hl', hd⟩ ↦ (h ⟨⟨l', hd⟩, hl'.symm⟩).elim, rfl⟩
  refine ⟨Sum.elim Lc Ln, ?_, hLs, fun c hinj l ↦ ?_, fun n hinj l hne ↦ ?_⟩
  -- The two `change`s below read `Sum.elim Lc Ln` at a source as `Lc` or `Ln`: the sources are
  -- typed as those of `T.compStrictMono hχ hP`, so `Sum.elim_inl` does not rewrite there.
  · have hinl (c : T.ι) w
        (hw : (T.compStrictMono hχ hP).IsLevelOrNeckPoint (fun l ν ↦ y l (χ ν)) φ (.inl c) w) :
        (w = fun ν ↦ Lc c w (χ ν)) ∧ T.IsLevelOrNeckPoint y (χ ∘ φ) (.inl c) (Lc c w) := by
      obtain ⟨l, hl⟩ := isLevelOrNeckPoint_inl_iff.1 hw
      obtain ⟨l', hl', hL⟩ :=
        hLc c w ⟨l, hl.trans (funext fun ν ↦ levelCoord_compStrictMono ..)⟩
      rw [hL]
      exact ⟨hl', isLevelOrNeckPoint_inl_iff.2 ⟨_, rfl⟩⟩
    have hinr (n : T.ι) w
        (hw : (T.compStrictMono hχ hP).IsLevelOrNeckPoint (fun l ν ↦ y l (χ ν)) φ (.inr n) w) :
        (w = fun ν ↦ Ln n w (χ ν)) ∧ T.IsLevelOrNeckPoint y (χ ∘ φ) (.inr n) (Ln n w) := by
      rcases isLevelOrNeckPoint_inr_iff.1 hw with hw' | ⟨l, hl, hd⟩
      · rw [compStrictMono_s', comp_def] at hw'
        subst hw'
        rw [hLs]
        exact ⟨rfl, isLevelOrNeckPoint_inr_iff.2 (.inl rfl)⟩
      · simp only [levelCoord_compStrictMono, compStrictMono_toBubbleLevelTree] at hl hd
        by_cases hc : w = fun ν ↦ T.s' n (χ ν)
        · subst hc
          rw [hLs]
          exact ⟨rfl, isLevelOrNeckPoint_inr_iff.2 (.inl rfl)⟩
        · obtain ⟨l', hl', hd', hL⟩ := hLn n w hc ⟨l, hl⟩
          rw [hL]
          exact ⟨hl', isLevelOrNeckPoint_inr_iff.2 (.inr ⟨_, rfl, hd' ⟨l, hl, hd⟩⟩)⟩
    rintro (c | n) w hw
    exacts [hinl c w hw, hinr n w hw]
  · obtain ⟨l', hl', hL⟩ := hLc c _ ⟨l, rfl⟩
    change Lc c _ = _
    rw [hL, ← hinj hl']
  · obtain ⟨l', hl', -, hL⟩ := hLn n _ hne ⟨l, rfl⟩
    change Ln n _ = _
    rw [hL, ← hinj hl']

variable (T) in
/-- **The centre of a neck among a set of points.** A relation between the sources of
`IsLevelOrNeckPoint` and sets `Z` of sequences of points: for a level `c` of `T` (the source
`Sum.inl c`) it always holds, and for the neck above a level `n` of `T` (the source `Sum.inr n`)
it says that the centre `T.s' n` of `n` is in `Z`. It is the relation on the set of points of
the witnessing tree in `BubbleLevelTree.IsConstRescaledLevelWithPoints` for the ghost levels of
a tree of a bubbling point. -/
def HasNeckCentre : T.ι ⊕ T.ι → Set (ℕ → ℝ × ℝ) → Prop :=
  Sum.elim (fun _ _ ↦ True) fun n Z ↦ T.s' n ∈ Z

@[simp]
theorem hasNeckCentre_inl_iff {c : T.ι} {Z : Set (ℕ → ℝ × ℝ)} :
    T.HasNeckCentre (.inl c) Z ↔ True :=
  Iff.rfl

@[simp]
theorem hasNeckCentre_inr_iff {n : T.ι} {Z : Set (ℕ → ℝ × ℝ)} :
    T.HasNeckCentre (.inr n) Z ↔ T.s' n ∈ Z :=
  Iff.rfl

/-- **A larger set of points.** A set that contains a set with the centre of a neck has it too. -/
theorem HasNeckCentre.mono {s : T.ι ⊕ T.ι} {Z Z' : Set (ℕ → ℝ × ℝ)} (h : T.HasNeckCentre s Z)
    (hZ : Z ⊆ Z') : T.HasNeckCentre s Z' := by
  rcases s with c | n
  · trivial
  · exact hZ h

/-- **The points in a neck, with its centre among them.** Let `zQ` be an injective family of
points of the moving points `y l` in the neck above a level `n` of `T` (`IsLevelOrNeckPoint`),
with the centre `T.s' n` among them (`HasNeckCentre`). Then `zQ a₀ = T.s' n` for some `a₀`, and
every other `zQ a` is the reading of some `y l` at the parent of `n` (or `y l` itself when `n` is
the root), whose readings at `n` tend to infinity in norm along `φ`. -/
theorem exists_eq_s'_forall_ne_of_isLevelOrNeckPoint_inr {s : Type*} {zQ : s → ℕ → ℝ × ℝ}
    (hz : Injective zQ) {y : κ → ℕ → ℝ × ℝ} {φ : ℕ → ℕ} {n : T.ι}
    (hy : ∀ a, T.IsLevelOrNeckPoint y φ (.inr n) (zQ a))
    (hc : T.HasNeckCentre (.inr n) (range zQ)) :
    ∃ a₀, zQ a₀ = T.s' n ∧ ∀ a ≠ a₀, ∃ l,
      (zQ a = fun ν ↦ (T.parent n).elim (y l ν) fun c ↦ T.levelCoord c ν (y l ν)) ∧
        Tendsto (fun ν ↦ ‖T.levelCoord n (φ ν) (y l (φ ν))‖) atTop atTop := by
  obtain ⟨a₀, ha₀⟩ := hasNeckCentre_inr_iff.1 hc
  refine ⟨a₀, ha₀, fun a ha ↦ ?_⟩
  rcases isLevelOrNeckPoint_inr_iff.1 (hy a) with hs | hl
  · exact absurd (hz (hs.trans ha₀.symm)) ha
  · exact hl

/-- **Along a subsequence.** The tree of levels read along a strictly increasing `χ` has the
centres `T.s' n ∘ χ` (`compStrictMono_s'`), so a set `Z` has the centre of a neck of it exactly
when the set of the sequences whose readings along `χ` lie in `Z` has the centre of that neck
of `T`. -/
theorem hasNeckCentre_compStrictMono_iff {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    {s : T.ι ⊕ T.ι} {Z : Set (ℕ → ℝ × ℝ)} :
    (T.compStrictMono hχ hP).HasNeckCentre s Z ↔
      T.HasNeckCentre s ((fun w ν ↦ w (χ ν)) ⁻¹' Z) := by
  rcases s with c | n
  · exact Iff.rfl
  · refine (hasNeckCentre_inr_iff (T := T.compStrictMono hχ hP)).trans ?_
    rw [compStrictMono_s', hasNeckCentre_inr_iff, mem_preimage]
    rfl

/-- **Read along a subsequence.** If a set `Z` has the centre of a neck of `T`, then the
readings along a strictly increasing `χ` of the sequences of `Z` have the centre of that neck of
the tree of levels read along `χ`; `HasNeckCentre.of_compStrictMono` goes the other way. -/
theorem HasNeckCentre.compStrictMono {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    {s : T.ι ⊕ T.ι} {Z : Set (ℕ → ℝ × ℝ)} (h : T.HasNeckCentre s Z) :
    (T.compStrictMono hχ hP).HasNeckCentre s ((fun w ν ↦ w (χ ν)) '' Z) :=
  (hasNeckCentre_compStrictMono_iff hχ hP).2 (h.mono (subset_preimage_image _ _))

/-- **Lifted from a subsequence.** If a set `Z` has the centre of a neck of the tree of levels
read along a strictly increasing `χ`, and a map `L` of sequences sends the reading
`fun ν ↦ T.s' n (χ ν)` of the centre of that neck back to `T.s' n`, then the image `L '' Z` has
the centre of that neck of `T`. This is the relation on the sets of points that
`BubbleLevelTree.IsConstRescaledLevelWithPoints.of_comp` asks for, with `L` the lift of
the points. -/
theorem HasNeckCentre.of_compStrictMono {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    {s : T.ι ⊕ T.ι} {Z : Set (ℕ → ℝ × ℝ)} (h : (T.compStrictMono hχ hP).HasNeckCentre s Z)
    {L : (ℕ → ℝ × ℝ) → ℕ → ℝ × ℝ} (hL : ∀ n, s = .inr n → L (fun ν ↦ T.s' n (χ ν)) = T.s' n) :
    T.HasNeckCentre s (L '' Z) := by
  rcases s with c | n
  · trivial
  · have h' := hasNeckCentre_inr_iff.1 h
    rw [compStrictMono_s'] at h'
    exact ⟨_, h', hL n rfl⟩

variable (T) in
/-- **The centre of a neck and the placed lifts among a set of points.** A relation between the
sources of `IsLevelOrNeckPoint` and sets `Z` of sequences of points, for moving points `y l`, a
predicate `p` on their indices and a subsequence `φ`:

* for a level `c` of `T` (the source `Sum.inl c`): for every `l` with `p l` and every strictly
  increasing `ψ`, if along `φ ∘ ψ` the readings `T.levelCoord c ν (y l ν)` at `c` tend to the
  same limit as some sequence of `Z`, then the reading `fun ν ↦ T.levelCoord c ν (y l ν)` is in
  `Z`;
* for the neck above a level `n` of `T` (the source `Sum.inr n`): the centre `T.s' n` is in `Z`,
  and for every `l` with `p l` and every strictly increasing `ψ`, if along `φ ∘ ψ` the points
  `y l`, read at the parent of `n` (or `y l` itself when `n` is the root), tend to `T.w n` and
  their readings at `n` tend to infinity in norm, then `y l` read at the parent of `n` is in `Z`.

So a nonempty set `Z` of sequences that all tend to one point along `φ` holds every such lift
that tends there too. Quantifying over `ψ` keeps the relation along every further subsequence of `φ`
(`HasPlacedLifts.comp_strictMono`). It is the relation on the set of points of the witnessing
tree in `BubbleLevelTree.IsConstRescaledLevelWithPoints` for the ghost levels of a tree of a
bubbling point, and it implies `HasNeckCentre` (`HasPlacedLifts.hasNeckCentre`). -/
def HasPlacedLifts (y : κ → ℕ → ℝ × ℝ) (p : κ → Prop) (φ : ℕ → ℕ) :
    T.ι ⊕ T.ι → Set (ℕ → ℝ × ℝ) → Prop :=
  Sum.elim
    (fun c Z ↦ ∀ l, p l → ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ z ∈ Z, ∀ w : ℝ × ℝ,
      Tendsto (fun ν ↦ z (φ (ψ ν))) atTop (𝓝 w) →
      Tendsto (fun ν ↦ T.levelCoord c (φ (ψ ν)) (y l (φ (ψ ν)))) atTop (𝓝 w) →
      (fun ν ↦ T.levelCoord c ν (y l ν)) ∈ Z)
    fun n Z ↦ T.s' n ∈ Z ∧ ∀ l, p l → ∀ ψ : ℕ → ℕ, StrictMono ψ →
      Tendsto (fun ν ↦ (T.parent n).elim (y l (φ (ψ ν))) fun c ↦
        T.levelCoord c (φ (ψ ν)) (y l (φ (ψ ν)))) atTop (𝓝 (T.w n)) →
      Tendsto (fun ν ↦ ‖T.levelCoord n (φ (ψ ν)) (y l (φ (ψ ν)))‖) atTop atTop →
      (fun ν ↦ (T.parent n).elim (y l ν) fun c ↦ T.levelCoord c ν (y l ν)) ∈ Z

section HasPlacedLifts

variable {y : κ → ℕ → ℝ × ℝ} {p : κ → Prop} {φ : ℕ → ℕ}

@[simp]
theorem hasPlacedLifts_inl_iff {c : T.ι} {Z : Set (ℕ → ℝ × ℝ)} :
    T.HasPlacedLifts y p φ (.inl c) Z ↔ ∀ l, p l → ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ z ∈ Z,
      ∀ w : ℝ × ℝ, Tendsto (fun ν ↦ z (φ (ψ ν))) atTop (𝓝 w) →
      Tendsto (fun ν ↦ T.levelCoord c (φ (ψ ν)) (y l (φ (ψ ν)))) atTop (𝓝 w) →
      (fun ν ↦ T.levelCoord c ν (y l ν)) ∈ Z :=
  Iff.rfl

@[simp]
theorem hasPlacedLifts_inr_iff {n : T.ι} {Z : Set (ℕ → ℝ × ℝ)} :
    T.HasPlacedLifts y p φ (.inr n) Z ↔ T.s' n ∈ Z ∧ ∀ l, p l → ∀ ψ : ℕ → ℕ, StrictMono ψ →
      Tendsto (fun ν ↦ (T.parent n).elim (y l (φ (ψ ν))) fun c ↦
        T.levelCoord c (φ (ψ ν)) (y l (φ (ψ ν)))) atTop (𝓝 (T.w n)) →
      Tendsto (fun ν ↦ ‖T.levelCoord n (φ (ψ ν)) (y l (φ (ψ ν)))‖) atTop atTop →
      (fun ν ↦ (T.parent n).elim (y l ν) fun c ↦ T.levelCoord c ν (y l ν)) ∈ Z :=
  Iff.rfl

/-- **The centre of a neck.** A set with the placed lifts of a source has the centre of the neck
when the source is a neck. -/
theorem HasPlacedLifts.hasNeckCentre {s : T.ι ⊕ T.ι} {Z : Set (ℕ → ℝ × ℝ)}
    (h : T.HasPlacedLifts y p φ s Z) : T.HasNeckCentre s Z := by
  rcases s with c | n
  · trivial
  · exact h.1

/-- **A lift placed at a level.** If a set `Z` has the placed lifts at a level `c`, and the
readings at `c` of `y l`, with `p l`, tend along `φ` to the limit along `φ` of some sequence of
`Z`, then the reading `fun ν ↦ T.levelCoord c ν (y l ν)` is in `Z`. -/
theorem HasPlacedLifts.mem_of_tendsto_inl {c : T.ι} {Z : Set (ℕ → ℝ × ℝ)}
    (h : T.HasPlacedLifts y p φ (.inl c) Z) {l : κ} (hl : p l) {z : ℕ → ℝ × ℝ} (hz : z ∈ Z)
    {w : ℝ × ℝ} (hzw : Tendsto (fun ν ↦ z (φ ν)) atTop (𝓝 w))
    (hlw : Tendsto (fun ν ↦ T.levelCoord c (φ ν) (y l (φ ν))) atTop (𝓝 w)) :
    (fun ν ↦ T.levelCoord c ν (y l ν)) ∈ Z :=
  h l hl id strictMono_id z hz w hzw hlw

/-- **A lift placed in a neck.** If a set `Z` has the placed lifts in the neck above a level `n`,
and `y l`, with `p l`, read at the parent of `n` (or `y l` itself when `n` is the root), tends
along `φ` to `T.w n` while its readings at `n` tend to infinity in norm, then `y l` read at the
parent of `n` is in `Z`. -/
theorem HasPlacedLifts.mem_of_tendsto_inr {n : T.ι} {Z : Set (ℕ → ℝ × ℝ)}
    (h : T.HasPlacedLifts y p φ (.inr n) Z) {l : κ} (hl : p l)
    (hlw : Tendsto (fun ν ↦ (T.parent n).elim (y l (φ ν)) fun c ↦
      T.levelCoord c (φ ν) (y l (φ ν))) atTop (𝓝 (T.w n)))
    (hld : Tendsto (fun ν ↦ ‖T.levelCoord n (φ ν) (y l (φ ν))‖) atTop atTop) :
    (fun ν ↦ (T.parent n).elim (y l ν) fun c ↦ T.levelCoord c ν (y l ν)) ∈ Z :=
  h.2 l hl id strictMono_id hlw hld

/-- **Fewer indices.** The relation for a predicate `p` gives the relation for every predicate
`p'` that implies `p`. -/
theorem HasPlacedLifts.mono {p' : κ → Prop} (hp : ∀ l, p' l → p l) {s : T.ι ⊕ T.ι}
    {Z : Set (ℕ → ℝ × ℝ)} (h : T.HasPlacedLifts y p φ s Z) : T.HasPlacedLifts y p' φ s Z := by
  rcases s with c | n
  · exact fun l hl ↦ h l (hp l hl)
  · exact ⟨h.1, fun l hl ↦ h.2 l (hp l hl)⟩

/-- **Along a further subsequence.** The relation for the subsequence `φ` gives the relation for
`φ ∘ ψ`, for every strictly increasing `ψ`, with the same set of points. -/
theorem HasPlacedLifts.comp_strictMono {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {s : T.ι ⊕ T.ι}
    {Z : Set (ℕ → ℝ × ℝ)} (h : T.HasPlacedLifts y p φ s Z) :
    T.HasPlacedLifts y p (φ ∘ ψ) s Z := by
  rcases s with c | n
  · exact fun l hl ψ' hψ' ↦ h l hl (ψ ∘ ψ') (hψ.comp hψ')
  · exact ⟨h.1, fun l hl ψ' hψ' ↦ h.2 l hl (ψ ∘ ψ') (hψ.comp hψ')⟩

/-- **Along a subsequence.** The tree of levels read along a strictly increasing `χ` has the
levels `T.levelCoord c (χ ν)` and the centres `T.s' n ∘ χ`, so a set `Z` has the placed lifts of
the moving points `y l ∘ χ` at a source of it, for the subsequence `φ`, exactly when the set of
the sequences whose readings along `χ` lie in `Z` has the placed lifts of the moving points `y l`
at that source of `T`, for the subsequence `χ ∘ φ`. -/
theorem hasPlacedLifts_compStrictMono_iff {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    {s : T.ι ⊕ T.ι} {Z : Set (ℕ → ℝ × ℝ)} :
    (T.compStrictMono hχ hP).HasPlacedLifts (fun l ν ↦ y l (χ ν)) p φ s Z ↔
      T.HasPlacedLifts y p (χ ∘ φ) s ((fun w ν ↦ w (χ ν)) ⁻¹' Z) := by
  rcases s with c | n
  · refine ⟨fun h l hl ψ hψ z hz w hzw hlw ↦ ?_, fun h l hl ψ hψ z hz w hzw hlw ↦ ?_⟩
    · have h' := h l hl ψ hψ _ hz w hzw
      simp only [levelCoord_compStrictMono] at h'
      exact h' hlw
    · have hz' (ν : ℕ) : extend χ z 0 (χ ν) = z ν := hχ.injective.extend_apply z 0 ν
      simp only [levelCoord_compStrictMono] at hlw ⊢
      refine h l hl ψ hψ (extend χ z 0) ?_ w ?_ hlw
      · simpa only [mem_preimage, hz'] using hz
      · simpa only [comp_apply, hz'] using hzw
  · refine and_congr ?_ (forall₂_congr fun l _ ↦ forall₂_congr fun ψ _ ↦ ?_)
    · rw [compStrictMono_s', mem_preimage, comp_def]
    · simp only [levelCoord_compStrictMono, compStrictMono_toBubbleLevelTree, mem_preimage,
        comp_apply]

/-- **Read along a subsequence.** If a set `Z` has the placed lifts of the moving points `y l` at
a source of `T`, for the subsequence `χ ∘ φ`, then the readings along a strictly increasing `χ`
of the sequences of `Z` have the placed lifts of the moving points `y l ∘ χ` at that source of
the tree of levels read along `χ`, for the subsequence `φ`. -/
theorem HasPlacedLifts.compStrictMono {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    {s : T.ι ⊕ T.ι} {Z : Set (ℕ → ℝ × ℝ)} (h : T.HasPlacedLifts y p (χ ∘ φ) s Z) :
    (T.compStrictMono hχ hP).HasPlacedLifts (fun l ν ↦ y l (χ ν)) p φ s
      ((fun w ν ↦ w (χ ν)) '' Z) := by
  rcases s with c | n
  · rintro l hl ψ hψ _ ⟨z, hz, rfl⟩ w hzw hlw
    simp only [levelCoord_compStrictMono] at hlw ⊢
    exact ⟨_, h l hl ψ hψ z hz w hzw hlw, rfl⟩
  · refine ⟨⟨T.s' n, h.1, (T.compStrictMono_s' hχ hP n).symm⟩, fun l hl ψ hψ hlw hld ↦ ?_⟩
    simp only [levelCoord_compStrictMono, compStrictMono_toBubbleLevelTree] at hlw hld ⊢
    exact ⟨_, h.2 l hl ψ hψ hlw hld, rfl⟩

/-- **Back from a subsequence.** Let a set `Z` have the placed lifts of the moving points `y l ∘ χ`
at a source of the tree of levels read along a strictly increasing `χ`, for the subsequence `φ`,
and let `L` lift every sequence of `Z` to a sequence whose reading along `χ` it is. If `L` sends
the reading along `χ` of the centre of a neck to the centre, and the reading along `χ` of the lift
of `y l`, for `p l`, at a level or in a neck back to that lift (in a neck, when it is not the
reading of the centre), then the lifts `L '' Z` have the placed lifts of the moving points `y l`
at that source of `T`, for the subsequence `χ ∘ φ`. The hypothesis `hroot` says that the centre
of a level without parent reads `0` at that level; it excludes, with
`levelCoord_eq_zero_of_parent_eq_some`, that a lift in a neck reads as the centre of the neck. -/
theorem HasPlacedLifts.of_compStrictMono {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    {s : T.ι ⊕ T.ι} {Z : Set (ℕ → ℝ × ℝ)}
    (h : (T.compStrictMono hχ hP).HasPlacedLifts (fun l ν ↦ y l (χ ν)) p φ s Z)
    (hroot : ∀ n, T.parent n = none → ∀ k, T.levelCoord n k (T.s' n k) = 0)
    {L : (ℕ → ℝ × ℝ) → ℕ → ℝ × ℝ} (hZ : ∀ w ∈ Z, w = fun ν ↦ L w (χ ν))
    (hLs : ∀ n, s = .inr n → L (fun ν ↦ T.s' n (χ ν)) = T.s' n)
    (hLc : ∀ c, s = .inl c → ∀ l, p l →
      L (fun ν ↦ T.levelCoord c (χ ν) (y l (χ ν))) = fun ν ↦ T.levelCoord c ν (y l ν))
    (hLn : ∀ n, s = .inr n → ∀ l, p l →
      (fun ν ↦ (T.parent n).elim (y l (χ ν)) fun c ↦ T.levelCoord c (χ ν) (y l (χ ν))) ≠
        (fun ν ↦ T.s' n (χ ν)) →
      L (fun ν ↦ (T.parent n).elim (y l (χ ν)) fun c ↦ T.levelCoord c (χ ν) (y l (χ ν))) =
        fun ν ↦ (T.parent n).elim (y l ν) fun c ↦ T.levelCoord c ν (y l ν)) :
    T.HasPlacedLifts y p (χ ∘ φ) s (L '' Z) := by
  rcases s with c | n
  · rintro l hl ψ hψ _ ⟨z, hz, rfl⟩ w hzw hlw
    have hz' : Tendsto (fun ν ↦ z (φ (ψ ν))) atTop (𝓝 w) := by
      convert hzw using 2 with ν
      exact congrFun (hZ z hz) _
    have h' := h l hl ψ hψ z hz w hz'
      (by simpa only [levelCoord_compStrictMono, comp_apply] using hlw)
    simp only [levelCoord_compStrictMono] at h'
    exact ⟨_, h', hLc c rfl l hl⟩
  · refine ⟨h.hasNeckCentre.of_compStrictMono hχ hP hLs, fun l hl ψ hψ hlw hld ↦ ?_⟩
    have h' := h.2 l hl ψ hψ
      (by simpa only [levelCoord_compStrictMono, compStrictMono_toBubbleLevelTree, comp_apply]
        using hlw)
      (by simpa only [levelCoord_compStrictMono, comp_apply] using hld)
    simp only [levelCoord_compStrictMono, compStrictMono_toBubbleLevelTree] at h'
    refine ⟨_, h', hLn n rfl l hl fun heq ↦ ?_⟩
    -- A lift that reads as the centre of `n` reads `0` at `n`, so it does not diverge there.
    obtain ⟨ν, hν⟩ := (hld.eventually_gt_atTop 0).exists
    have hk := congrFun heq (φ (ψ ν))
    have h0 : T.levelCoord n (χ (φ (ψ ν))) (y l (χ (φ (ψ ν)))) = 0 := by
      rcases hpar : T.parent n with _ | c
      · rw [hpar] at hk
        simp only [Option.elim_none] at hk
        rw [hk]
        exact hroot n hpar _
      · rw [hpar] at hk
        exact levelCoord_eq_zero_of_parent_eq_some T hpar hk
    simp only [comp_apply, h0, norm_zero, lt_self_iff_false] at hν

end HasPlacedLifts

/-- A step of `Trajectory.exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none`: let the
points `Y l` whose readings at the root of `T` diverge along `φ ∘ ψ`, for some strictly increasing
`ψ`, be in `r`, and let those whose readings along `φ ∘ ψ` at the parent `p` of a level `o` tend
to `T.w o` and at `o` diverge be in `t`, with `n' a = o`. Then a point `Y l` whose readings
along `φ ∘ ψ` at the parent of `o`, or `Y l` itself when `o` is the root, tend to `T.w o`, and
whose readings at `o` diverge, is indexed by some `a` of `t ⊕ r` placed above `o`. -/
private theorem exists_sum_elim_eq_of_tendsto {r : Set κ} {t : Set {l // l ∉ r}} {n' : t → T.ι}
    {Y : κ → ℕ → ℝ × ℝ} {φ : ℕ → ℕ}
    (hroot : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ l,
      Tendsto (fun ν ↦ ‖T.levelCoord T.root (φ (ψ ν)) (Y l (φ (ψ ν)))‖) atTop atTop → l ∈ r)
    (hneck : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ l (o p : T.ι), T.parent o = Option.some p →
      Tendsto (fun ν ↦ T.levelCoord p (φ (ψ ν)) (Y l (φ (ψ ν)))) atTop (𝓝 (T.w o)) →
      Tendsto (fun ν ↦ ‖T.levelCoord o (φ (ψ ν)) (Y l (φ (ψ ν)))‖) atTop atTop →
      ∃ (hl : l ∉ r) (ht : ⟨l, hl⟩ ∈ t), n' ⟨_, ht⟩ = o)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {l : κ} {o : T.ι}
    (hp : Tendsto (fun ν ↦ (T.parent o).elim (Y l (φ (ψ ν))) fun j ↦
      T.levelCoord j (φ (ψ ν)) (Y l (φ (ψ ν)))) atTop (𝓝 (T.w o)))
    (hd : Tendsto (fun ν ↦ ‖T.levelCoord o (φ (ψ ν)) (Y l (φ (ψ ν)))‖) atTop atTop) :
    ∃ a : t ⊕ r, Sum.elim (fun a ↦ a.val.val) (fun a ↦ a.val) a = l ∧
      Sum.elim n' (fun _ ↦ T.root) a = o := by
  rcases hpo : T.parent o with _ | p
  · obtain rfl := (T.parent_eq_none_iff _).1 hpo
    exact ⟨.inr ⟨l, hroot ψ hψ l hd⟩, rfl, rfl⟩
  · rw [hpo] at hp
    obtain ⟨hl, ht, rfl⟩ := hneck ψ hψ l o p hpo hp hd
    exact ⟨.inl ⟨⟨l, hl⟩, ht⟩, rfl, rfl⟩

end TauCeti.SmoothTwoForm.BubbleTreeLevels

namespace TauCeti.SmoothTwoForm.BubbleTreeSpheres

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [NormedAddCommGroup F] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M} {e : M → F}
  {u : ℕ → ℝ × ℝ → M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ}
  {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ} (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)

/-- **The value of the constant sphere of a ghost level from a level or a neck of a tree of
spheres.** The relation says that the point `x` is, for a level `c` of `T` (the source
`Sum.inl c`), the value of `T.sphere c` at the base point `wQ`, read in `ℂ` through
`equivRealProdCLM.symm`, with `wQ` not a bubbling point of `c` (`wQ ∉ T.Z c`), and for the neck
above a level `n` of `T` (the source `Sum.inr n`), the value `T.sphere n ∞`, with `wQ` the
point `T.w n` at which `n` is attached: a bubbling point of the parent of `n`, or `w₀` when `n`
is the root. The sources are those of
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckPoint`. -/
def IsLevelOrNeckValue (s : T.ι ⊕ T.ι) (wQ : ℝ × ℝ) (x : M) : Prop :=
  s.elim (fun c ↦ x = T.sphere c (equivRealProdCLM.symm wQ : ℂ) ∧ wQ ∉ T.Z c)
    fun n ↦ wQ = T.w n ∧ x = T.sphere n ∞

variable {T}

@[simp]
theorem isLevelOrNeckValue_inl_iff {c : T.ι} {wQ : ℝ × ℝ} {x : M} :
    T.IsLevelOrNeckValue (.inl c) wQ x ↔
      x = T.sphere c (equivRealProdCLM.symm wQ : ℂ) ∧ wQ ∉ T.Z c :=
  Iff.rfl

@[simp]
theorem isLevelOrNeckValue_inr_iff {n : T.ι} {wQ : ℝ × ℝ} {x : M} :
    T.IsLevelOrNeckValue (.inr n) wQ x ↔ wQ = T.w n ∧ x = T.sphere n ∞ :=
  Iff.rfl

/-- **Along a subsequence.** The tree of spheres read along a strictly increasing `χ` has the
spheres of `T`, so the values of the constant spheres of its ghost levels are those of `T`. -/
@[simp]
theorem isLevelOrNeckValue_compStrictMono_iff {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    {s : T.ι ⊕ T.ι} {wQ : ℝ × ℝ} {x : M} :
    (T.compStrictMono hχ hP).IsLevelOrNeckValue s wQ x ↔ T.IsLevelOrNeckValue s wQ x :=
  Iff.rfl

end TauCeti.SmoothTwoForm.BubbleTreeSpheres

namespace SymplecticGeometry.Floer

namespace Trajectory

open MeasureTheory Metric TauCeti NodalGluing
open SmoothTwoForm.BubbleTreeLevels (isLevelOrNeckPoint_inl_iff isLevelOrNeckPoint_inr_iff
  hasPlacedLifts_inr_iff)
open SmoothTwoForm.BubbleTreeSpheres (isLevelOrNeckValue_inl_iff isLevelOrNeckValue_inr_iff)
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

omit [TopologicalSpace M] [CompactSpace M] in
open Classical in
/-- The non-constant spheres of families `W l`, for `l` in a type split into a set `r`
and the sets `s` and `t` that cover its complement disjointly, when every sphere of `W l` is
constant unless `P l`: those of the families `W l` with `l ∈ s` and `P l`, together with those
of the families `W l` with `l` in `t ⊕ r` and `P l`. The counterpart for spheres of
`sum_subtype_add_sum_subtype_eq_sum`. -/
private theorem hasSameSpheres_sumElim_sigma_subtype_sum {κ : Type} {r : Set κ}
    {s t : Set {l // l ∉ r}} (hdisj : Disjoint s t) (hst : ∀ l, l ∈ s ∨ l ∈ t) {P : κ → Prop}
    {α : κ → Type*} {W : (l : κ) → α l → OnePoint ℂ → M}
    (h0 : ∀ l, ¬P l → ∀ y, ∃ m, W l y = fun _ ↦ m) :
    HasSameSpheres (Sum.elim (Sigma.uncurry fun b : {b : ↑s // P b.val.val} ↦ W b.val.val.val)
      (Sigma.uncurry fun a : {a : ↑t ⊕ ↑r // P (Sum.elim (fun a ↦ a.val.val) (fun a ↦ a.val) a)} ↦
        W (Sum.elim (fun a ↦ a.val.val) (fun a ↦ a.val) a.val))) (Sigma.uncurry W) := by
  set ιn : ↑t ⊕ ↑r → κ := Sum.elim (fun a ↦ a.val.val) fun a ↦ a.val
  -- Adding back the constant families of the indices without `P`.
  have h1 : HasSameSpheres (Sigma.uncurry fun b : {b : ↑s // P b.val.val} ↦ W b.val.val.val)
      (Sigma.uncurry fun b : ↑s ↦ W b.val.val) :=
    hasSameSpheres_sigma_subtype_of_forall_const (fun b : ↑s ↦ W b.val.val) fun _ hb ↦ h0 _ hb
  have h2 : HasSameSpheres (Sigma.uncurry fun a : {a : ↑t ⊕ ↑r // P (ιn a)} ↦ W (ιn a.val))
      (Sum.elim (Sigma.uncurry fun a : ↑t ↦ W a.val.val) (Sigma.uncurry fun a : ↑r ↦ W a.val)) :=
    (hasSameSpheres_sigma_subtype_of_forall_const (fun a ↦ W (ιn a)) fun _ ha ↦ h0 _ ha).trans
      (hasSameSpheres_sumElim_sigma_equiv (fun a ↦ W (ιn a)) (Equiv.refl _)).symm
  -- `s ⊕ t` is the complement of `r`, and `r` with its complement is everything.
  let e₁ : ↑s ⊕ ↑t ≃ {l // l ∉ r} := (Equiv.sumCongr (Equiv.refl _)
    (Equiv.subtypeEquivRight fun l ↦ ⟨fun h h' ↦ Set.disjoint_left.1 hdisj h' h,
      fun h ↦ (hst l).resolve_left h⟩)).trans (Equiv.sumCompl (· ∈ s))
  exact (h1.sumElim h2).trans ((hasSameSpheres_sumElim_assoc _ _ _).symm.trans
    (((hasSameSpheres_sumElim_sigma_equiv (fun l : {l // l ∉ r} ↦ W l.val) e₁).sumElim .rfl).trans
      (hasSameSpheres_sumElim_sigma_equiv W ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ r))))))

omit [TopologicalSpace M] [CompactSpace M] in
open Classical in
/-- The non-constant spheres and the sums of spheres `U` whose non-constant spheres are those of
`u₀` and of trees `V l`, for the `l` with `P l` in a type split into a set `r` and the sets
`s` and `t` that cover its complement disjointly, given through `s` and through `t ⊕ r`: when
the non-constant spheres of `u₀` are those of `u`, those of each `V l` are those of `W l`, and
the sums over `V l` are `Φ l`, while for the `l` without `P l` the spheres `W l` are
constant and `Φ l` is `0`, the non-constant spheres of `U` are those of `u` and of the
families `W l`, and a function that vanishes on constant maps sums over `U` to its sum over `u`
plus `∑ l, Φ l f`. -/
private theorem hasSameSpheres_hasSphereSum_of_disjoint {κ : Type} [Fintype κ] {r : Set κ}
    {s t : Set {l // l ∉ r}} (hdisj : Disjoint s t) (hst : ∀ l, l ∈ s ∨ l ∈ t) {P : κ → Prop}
    {α : κ → Type*} {W : (l : κ) → α l → OnePoint ℂ → M}
    {Φ : κ → ∀ {γ : Type} [AddCommMonoid γ], ((OnePoint ℂ → M) → γ) → γ}
    {S : {l // P l} → BubbleLevelTree 0} {V : ∀ l, (S l).ι → OnePoint ℂ → M}
    (hVW : ∀ l, HasSameSpheres (V l) (W l)) (hVΦ : ∀ l, HasSphereSum (V l) (Φ l))
    (hS0 : ∀ l, ¬P l → (∀ y, ∃ m, W l y = fun _ ↦ m) ∧
      HasSphereSum (Empty.elim : Empty → OnePoint ℂ → M) (Φ l))
    {ι₀ ι : Type} [Finite ι₀] [Fintype ι] {u₀ : ι₀ → OnePoint ℂ → M} {u : ι → OnePoint ℂ → M}
    (h₀ : HasSameSpheres u₀ u) {ιU : Type} [Fintype ιU] {U : ιU → OnePoint ℂ → M}
    (hU : HasSameSpheres U (Sum.elim (Sum.elim u₀
      (Sigma.uncurry fun b : {b : ↑s // P b.val.val} ↦ V ⟨_, b.property⟩))
      (Sigma.uncurry fun a : {a : ↑t ⊕ ↑r // P (Sum.elim (fun a ↦ a.val.val) (fun a ↦ a.val) a)} ↦
        V ⟨_, a.property⟩))) :
    HasSameSpheres U (Sum.elim u (Sigma.uncurry W)) ∧
      HasSphereSum U fun f ↦ ∑ X, f (u X) + ∑ l, Φ l f := by
  have := Fintype.ofFinite ι₀
  refine ⟨hU.trans ((hasSameSpheres_sumElim_assoc _ _ _).trans (h₀.sumElim
    (((HasSameSpheres.sigma fun b ↦ hVW ⟨_, b.property⟩).sumElim
      (HasSameSpheres.sigma fun a ↦ hVW ⟨_, a.property⟩)).trans
      (hasSameSpheres_sumElim_sigma_subtype_sum hdisj hst fun l hl ↦ (hS0 l hl).1)))),
    hasSphereSum_iff.2 fun f hf ↦ ?_⟩
  rw [hU.hasSphereSum.sum_eq f hf]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma, Sigma.uncurry]
  rw [h₀.hasSphereSum.sum_eq f hf, add_assoc]
  simp only [fun l ↦ (hVΦ l).sum_eq f hf]
  exact congrArg (_ + ·) (sum_subtype_add_sum_subtype_eq_sum hdisj hst
    fun l hl ↦ (hS0 l hl).2.eq_zero_of_isEmpty f hf)

omit [TopologicalSpace M] [CompactSpace M] in
/-- Full subtree embeddings of trees `S l`, for `l` in a type split into a set `r` and the
sets `s` and `t` that cover its complement disjointly, given through `s` and through
`t ⊕ r`: the same embeddings, indexed by the `l` themselves. -/
private theorem exists_forall_isFullSubtreeEmbedding_of_disjoint {κ : Type} {r : Set κ}
    {s t : Set {l // l ∉ r}} (hdisj : Disjoint s t) (hst : ∀ l, l ∈ s ∨ l ∈ t) {P : κ → Prop}
    {w₀ : ℝ × ℝ} {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M}
    {S : {l // P l} → BubbleLevelTree 0} {V : ∀ l, (S l).ι → OnePoint ℂ → M}
    (ιS : ∀ b : {b : ↑s // P b.val.val}, (S ⟨_, b.property⟩).ι ↪ R.ι)
    (hιS : ∀ b, R.IsFullSubtreeEmbedding U (S ⟨_, b.property⟩) (V ⟨_, b.property⟩) (ιS b))
    (ιN : ∀ a : {a : ↑t ⊕ ↑r // P (Sum.elim (fun a ↦ a.val.val) (fun a ↦ a.val) a)},
      (S ⟨_, a.property⟩).ι ↪ R.ι)
    (hιN : ∀ a, R.IsFullSubtreeEmbedding U (S ⟨_, a.property⟩) (V ⟨_, a.property⟩) (ιN a)) :
    ∃ ι : ∀ l, (S l).ι ↪ R.ι, (∀ l, R.IsFullSubtreeEmbedding U (S l) (V l) (ι l)) ∧
      (∀ b j, ∃ j', ι ⟨_, b.property⟩ j' = ιS b j) ∧
      ∀ a j, ∃ j', ι ⟨_, a.property⟩ j' = ιN a j := by
  let ιn : ↑t ⊕ ↑r → κ := Sum.elim (fun a ↦ a.val.val) fun a ↦ a.val
  have H (l : {l // P l}) : ∃ ι : (S l).ι ↪ R.ι, R.IsFullSubtreeEmbedding U (S l) (V l) ι ∧
      (∀ b : {b : ↑s // P b.val.val}, b.val.val.val = l.val → ∀ j₀, ∃ j', ι j' = ιS b j₀) ∧
      ∀ a : {a : ↑t ⊕ ↑r // P (ιn a)}, ιn a.val = l.val → ∀ j₀, ∃ j', ι j' = ιN a j₀ := by
    obtain ⟨l, hl⟩ := l
    by_cases hr : l ∈ r
    · refine ⟨ιN ⟨.inr ⟨l, hr⟩, hl⟩, hιN ⟨.inr ⟨l, hr⟩, hl⟩,
        fun b hb ↦ (b.val.val.property (hb ▸ hr)).elim, fun a ha j₀ ↦ ?_⟩
      obtain rfl : a = ⟨.inr ⟨l, hr⟩, hl⟩ := by
        obtain ⟨a | a, ha'⟩ := a
        · simp only [ιn, Sum.elim_inl] at ha
          exact (a.val.property (ha ▸ hr)).elim
        · simp only [ιn, Sum.elim_inr] at ha
          exact Subtype.ext (congrArg Sum.inr (Subtype.ext ha))
      exact ⟨j₀, rfl⟩
    rcases hst ⟨l, hr⟩ with hs | ht
    · refine ⟨ιS ⟨⟨⟨l, hr⟩, hs⟩, hl⟩, hιS ⟨⟨⟨l, hr⟩, hs⟩, hl⟩, fun b hb j₀ ↦ ?_,
        fun a ha ↦ ?_⟩
      · obtain rfl : b = ⟨⟨⟨l, hr⟩, hs⟩, hl⟩ := Subtype.ext (Subtype.ext (Subtype.ext hb))
        exact ⟨j₀, rfl⟩
      · obtain ⟨a | a, ha'⟩ := a
        · simp only [ιn, Sum.elim_inl] at ha
          exact (Set.disjoint_left.1 hdisj hs ((Subtype.ext ha : a.val = ⟨l, hr⟩) ▸
            a.property)).elim
        · simp only [ιn, Sum.elim_inr] at ha
          exact (hr (ha ▸ a.property)).elim
    · refine ⟨ιN ⟨.inl ⟨⟨l, hr⟩, ht⟩, hl⟩, hιN ⟨.inl ⟨⟨l, hr⟩, ht⟩, hl⟩, fun b hb ↦ ?_,
        fun a ha j₀ ↦ ?_⟩
      · exact (Set.disjoint_left.1 hdisj ((Subtype.ext hb : b.val.val = ⟨l, hr⟩) ▸
          b.val.property) ht).elim
      · obtain rfl : a = ⟨.inl ⟨⟨l, hr⟩, ht⟩, hl⟩ := by
          obtain ⟨a | a, ha'⟩ := a
          · simp only [ιn, Sum.elim_inl] at ha
            exact Subtype.ext (congrArg Sum.inl (Subtype.ext (Subtype.ext ha)))
          · simp only [ιn, Sum.elim_inr] at ha
            exact (hr (ha ▸ a.property)).elim
        exact ⟨j₀, rfl⟩
  choose ι hι h1 h2 using H
  exact ⟨ι, hι, fun b ↦ h1 _ b rfl, fun a ↦ h2 _ a rfl⟩

/-- A step of `exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none`: the data `b` of a
cluster, all on images `T.addRootEmb w₁ (j b)` of levels of `T` that equal `k.1`, lie on one
level of `T`, whose image is `k.1`, since `T.addRootEmb w₁` is injective. -/
private theorem exists_addRootEmb_eq_forall_eq {w w₁ : ℝ × ℝ} {T : BubbleLevelTree w}
    {B X : Type*} {j : B → T.ι} {q : B → X} (k : (T.addRoot w₁).ι × X)
    (hk : Nonempty {b // T.addRootEmb w₁ (j b) = k.1 ∧ q b = k.2}) :
    ∃ a, T.addRootEmb w₁ a = k.1 ∧
      ∀ b : {b // T.addRootEmb w₁ (j b) = k.1 ∧ q b = k.2}, j b.val = a := by
  obtain ⟨⟨b, hb, -⟩⟩ := hk
  exact ⟨j b, hb, fun b' ↦ (T.addRootEmb w₁).injective (b'.property.1.trans hb.symm)⟩

-- The setting of the two theorems below: shifted cylinder maps that converge off a finite set.
variable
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
    Tendsto (fun k ↦ (x k).cylinderMap (i k) (c k + y.1, y.2)) atTop (𝓝 (v y)))
include he he_inj hℓ hZ hvper hvint hm hv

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
`y l k = (s, t')` with `t` the class of `t'`, where `y l k → z`
(`TrajectoryDomain.IsAttachmentLift`), and whose values at their node toward the cylinder tend to
`q l`. Let `L l` be a limit of the components `a l (χ k)`, and let
`P` be a predicate on the components. Let each component `l` with `P l` have a tree `S l` of
attached, smooth, `σ.J (L l).b₀`-holomorphic spheres `V l` whose root sphere takes the value
`q l` at `∞`, on which every level with a constant sphere has at least two children, whose
non-constant spheres correspond one to one, maps included, to those of a given family `W l`
(`HasSameSpheres`), and over whose spheres every function `f` that vanishes on constant maps sums
to `Φ l f`; and let each other component have only constant spheres in `W l` and `Φ l f = 0` for
every such `f`.

Then there is a tree rooted at `z` of attached, smooth, `σ.J (ℓ.curve z.1)`-holomorphic spheres,
whose root sphere takes at `∞` the value of the root sphere of `T`, that is, the limit of `v` at
`z`, on which every level with a constant sphere has at least two children
(`BubbleLevelTree.IsStablePseudoholomorphic`), whose energies add up to `m z + ∑ l, Φ l En`, where
`En` is the energy for `σ.J (ℓ.curve z.1)`, and whose non-constant spheres correspond one to one,
maps included, to those of `T` together with those of all the families `W l`. Moreover, for every
function `f` on maps `OnePoint ℂ → M`, with values in an additive commutative monoid, that
vanishes on constant maps, the sum of `f` over its spheres is the sum of `f` over the spheres of
`T` plus `∑ l, Φ l f`.

Finally, along a subsequence `φ`, every level of this tree comes from `T`, from a tree `S l`, or
from a tree of rescaled differences (`BubbleLevelTree.IsRescalingTree`) along `φ`, which stays one
along every further subsequence (`BubbleLevelTree.IsRescalingTree.comp_strictMono`):

* the new root of `T.addRoot z` is contracted, since its sphere is constant, it has one child and
  no level data sit on it; so every level `j` of `T` is a level `ιT j`, with the sphere
  `T.sphere j`;
* each `S l` is a full subtree with its spheres `V l`, through `ιS l`
  (`BubbleLevelTree.IsFullSubtreeEmbedding`);
* for each `k` of `K₁`, the non-leaf levels of a tree `P₁ k`, pinned at a point `w₁ k`, of
  rescaled differences of the readings `T.levelCoord (j₁ k) ν (y l (χ ν))` at a level `j₁ k` of
  `T` of the points of the components `l = l₁ k b`, go in by `ι₁ k`, injectively, keeping parents
  and placing the special points of the images, the level `ρ₁ k b` taking the place of the leaf
  `e₁ k b` (`BubbleLevelTree.IsPlacedConstLevelsMap`), with the constant sphere at the value of
  `T.sphere (j₁ k)` at `w₁ k`, where `w₁ k` is not a bubbling point of `j₁ k`
  (`w₁ k ∉ T.Z (j₁ k)`), since it is the limit of level data on `j₁ k`
  (`BubbleLevelTree.IsLevelData.w_ne`); the indices `l₁ k b` run over all the components `l`
  with `P l` whose readings at `j₁ k` tend to `w₁ k` along `φ ∘ ψ` for some strictly
  increasing `ψ`;
* for each `k` of `K₂`, the non-leaf levels of a tree `P₂ k`, pinned at `T.w (n₂ k)`, of rescaled
  differences of the centre `T.s' (n₂ k) ν` of a level `n₂ k` of `T` and of the points
  `y l (χ ν)` of the components `l = l₂ k b`, read at the parent of `n₂ k` or, if `n₂ k` is the
  root of `T`, on the cylinder itself, go in by `ι₂ k` in the same way, the levels `ρ₂ k x` taking
  the places of the leaves, with the constant sphere at the value of `T.sphere (n₂ k)` at `∞`; the
  readings `T.levelCoord (n₂ k) ν (y l (χ ν))` at `n₂ k` of the points of these components tend
  to `∞` along `φ`; and the indices `l₂ k b` run over all the components `l` with `P l` whose
  points, read at the parent of `n₂ k` or on the cylinder when `n₂ k` is the root, tend to
  `T.w (n₂ k)` along `φ ∘ ψ` for some strictly increasing `ψ`, and whose readings at `n₂ k`
  tend to `∞` in norm along `φ ∘ ψ`;
* every level is in the image of `ιT`, of some `ιS l`, of some `ι₁ k` or of some `ι₂ k`. -/
theorem exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
      T.IsBalancedStableAttached η →
      ∀ ⦃κ : Type⦄ [Fintype κ] ⦃a : κ → ∀ k, {v // v ∉ range (x k).domain.cylinders}⦄,
      (∀ k, Injective (a · k)) →
      (∀ l k, (x k).domain.parent (a l k) = none) →
      (∀ l k, (x k).domain.attachedIndex (a l k) = i k) →
      ∀ ⦃y : κ → ℕ → ℝ × ℝ⦄,
      (∀ l, TrajectoryDomain.IsAttachmentLift (fun k ↦ (x k).domain) (a l) c z (y l)) →
      ∀ ⦃q : κ → M⦄, (∀ l, Tendsto (fun k ↦ (x k).sphereMap (a l k).property
        (flagPoint (x k).domain.data ((x k).domain.parentDart (a l k))).2) atTop (𝓝 (q l))) →
      ∀ ⦃δ : ℝ⦄ ⦃η' : κ → ℝ⦄ ⦃g : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄
        (L : ∀ l, SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun k ↦ γy (χ k))
          (β := fun k ↦ β (χ k)) e δ (η' l) (fun k ↦ x (χ k)) (fun k ↦ a l (χ k)) (g l))
        ⦃Φ : κ → ∀ {γ : Type} [AddCommMonoid γ], ((OnePoint ℂ → M) → γ) → γ⦄
        ⦃α : κ → Type*⦄ ⦃W : (l : κ) → α l → OnePoint ℂ → M⦄ ⦃P : κ → Prop⦄
        ⦃S : {l // P l} → BubbleLevelTree 0⦄ ⦃V : ∀ l, (S l).ι → OnePoint ℂ → M⦄,
      (∀ l, (S l).IsStablePseudoholomorphic (σ.J (L l).b₀) (V l) (q l) ∧
        HasSameSpheres (V l) (W l) ∧ HasSphereSum (V l) (Φ l)) →
      (∀ l, ¬P l → (∀ y, ∃ m, W l y = fun _ ↦ m) ∧
        HasSphereSum (Empty.elim : Empty → OnePoint ℂ → M) (Φ l)) →
      ∃ (R : BubbleLevelTree z) (U : R.ι → OnePoint ℂ → M),
        R.IsStablePseudoholomorphic (σ.J (ℓ.curve z.1)) U (T.sphere T.root ∞) ∧
        ∑ X, ω.energy (σ.J (ℓ.curve z.1))
            OnePoint.almostComplexStructure
            (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
          m z + ∑ l, Φ l (ω.energy (σ.J (ℓ.curve z.1))
            OnePoint.almostComplexStructure
            (complexCurveOrientation ℂ (OnePoint ℂ))) ∧
        HasSameSpheres U (Sum.elim T.sphere (Sigma.uncurry W)) ∧
        (HasSphereSum U fun f ↦ ∑ X, f (T.sphere X) + ∑ l, Φ l f) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (ιT : T.ι ↪ R.ι) (ιS : ∀ l, (S l).ι ↪ R.ι)
          (K₁ : Type) (j₁ : K₁ → T.ι) (w₁ : K₁ → ℝ × ℝ) (A₁ : K₁ → Type) (l₁ : ∀ k, A₁ k → κ)
          (P₁ : ∀ k, BubbleLevelTree (w₁ k)) (e₁ : ∀ k, A₁ k ↪ (P₁ k).ι)
          (c₁ : ∀ k, (P₁ k).ι → ℕ → ℝ × ℝ) (ε₁ : ∀ k, (P₁ k).ι → ℕ → ℝ)
          (ι₁ : ∀ k, {x // x ∉ range (e₁ k)} → R.ι) (ρ₁ : ∀ k, A₁ k → R.ι)
          (K₂ : Type) (n₂ : K₂ → T.ι) (w₂ : K₂ → ℝ × ℝ) (A₂ : K₂ → Type) (l₂ : ∀ k, A₂ k → κ)
          (P₂ : ∀ k, BubbleLevelTree (w₂ k)) (e₂ : ∀ k, Option (A₂ k) ↪ (P₂ k).ι)
          (c₂ : ∀ k, (P₂ k).ι → ℕ → ℝ × ℝ) (ε₂ : ∀ k, (P₂ k).ι → ℕ → ℝ)
          (ι₂ : ∀ k, {x // x ∉ range (e₂ k)} → R.ι) (ρ₂ : ∀ k, Option (A₂ k) → R.ι),
          (∀ j, U (ιT j) = T.sphere j) ∧
          (∀ l, R.IsFullSubtreeEmbedding U (S l) (V l) (ιS l)) ∧
          (∀ k, w₁ k ∉ T.Z (j₁ k)) ∧
          (∀ k, (P₁ k).IsRescalingTree (fun b ν ↦ T.levelCoord (j₁ k) ν (y (l₁ k b) (χ ν)))
              (w₁ k) φ (e₁ k) (c₁ k) (ε₁ k) ∧
            ∃ B, R.IsPlacedConstLevelsMap U (P₁ k) (e₁ k) B
              (T.sphere (j₁ k) (equivRealProdCLM.symm (w₁ k) : ℂ)) (ρ₁ k) (ι₁ k)) ∧
          (∀ k (ψ : ℕ → ℕ), StrictMono ψ → ∀ l, P l →
            Tendsto (fun ν ↦ T.levelCoord (j₁ k) (φ (ψ ν)) (y l (χ (φ (ψ ν))))) atTop
              (𝓝 (w₁ k)) →
            ∃ b, l₁ k b = l) ∧
          (∀ k, w₂ k = T.w (n₂ k)) ∧
          (∀ k, (P₂ k).IsRescalingTree (fun x ν ↦ x.elim (T.s' (n₂ k) ν) fun b ↦
                (T.parent (n₂ k)).elim (y (l₂ k b) (χ ν)) fun j ↦
                  T.levelCoord j ν (y (l₂ k b) (χ ν)))
              (T.w (n₂ k)) φ (e₂ k) (c₂ k) (ε₂ k) ∧
            ∃ B, R.IsPlacedConstLevelsMap U (P₂ k) (e₂ k) B (T.sphere (n₂ k) ∞) (ρ₂ k)
              (ι₂ k)) ∧
          (∀ k b, Tendsto (fun ν ↦ ‖T.levelCoord (n₂ k) (φ ν) (y (l₂ k b) (χ (φ ν)))‖) atTop
            atTop) ∧
          (∀ k (ψ : ℕ → ℕ), StrictMono ψ → ∀ l, P l →
            Tendsto (fun ν ↦ (T.parent (n₂ k)).elim (y l (χ (φ (ψ ν)))) fun j ↦
              T.levelCoord j (φ (ψ ν)) (y l (χ (φ (ψ ν))))) atTop (𝓝 (T.w (n₂ k))) →
            Tendsto (fun ν ↦ ‖T.levelCoord (n₂ k) (φ (ψ ν)) (y l (χ (φ (ψ ν))))‖) atTop atTop →
            ∃ b, l₂ k b = l) ∧
          ∀ X, (∃ j, ιT j = X) ∨ (∃ l j, ιS l j = X) ∨ (∃ k x, ι₁ k x = X) ∨
            ∃ k x, ι₂ k x = X := by
  classical
  obtain ⟨η₁, hη₁, H⟩ :=
    exists_pos_forall_exists_strictMono_isLevelData_isNeckData_addRoot he he_inj hZ hvper hvint
      hm hv
  refine ⟨η₁, hη₁, fun η hη χ hχ z hz T hT κ _ a ha hpar hidx y hy q hq δ η' g L Φ
    α W P S V hS hS0 ↦ ?_⟩
  -- The components, given for every `k`, are taken along `χ`.
  have H' := (H hη hχ hz T hT.isBalanced hT.isAttached).2
  obtain ⟨φ₁, hφ₁, r, -, hroot, s, t, hdisj, hst, ⟨j, q', hj, hlev⟩, n', m', p', hp', hpar',
      hval, hneck, hdiv, hnsort⟩ :=
    H' (a := fun l k ↦ a l (χ k)) (fun k ↦ ha (χ k))
      (fun l k ↦ hpar l (χ k)) (fun l k ↦ hidx l (χ k)) (y := fun l k ↦ y l (χ k))
      (fun l ↦ (hy l).comp_strictMono hχ) (fun l ↦ (hq l).comp hχ.tendsto_atTop)
  -- The trees of the components are for the structure of the limit cylinder at `z`.
  have hb₀ (l : κ) : (L l).b₀ = ℓ.curve z.1 :=
    (L l).b₀_eq_curve_of_isAttachmentLift hχ.tendsto_atTop (hidx l) (hy l) hℓ
  choose hV hVW hVΦ using hS
  let ιn : ↑t ⊕ ↑r → κ := Sum.elim (fun a ↦ a.val.val) fun a ↦ a.val
  -- The level data and the neck data of the components that have a tree.
  have hl := hj.comp_injective (f := fun b : {b : ↑s // P b.val.val} ↦ b.val)
    Subtype.val_injective
  have hVr' : (fun b : {b : ↑s // P b.val.val} ↦ q b.val.val.val) =
      fun b ↦ V ⟨_, b.property⟩ (S ⟨_, b.property⟩).root ∞ :=
    funext fun b ↦ (hV ⟨_, b.property⟩).apply_root_infty.symm
  rw [hVr'] at hl
  obtain ⟨R, U, ⟨hUA, hUr, hUS⟩, hUV, hUW, φ₂, hφ₂, D, ιT, ιS, ιN, Pc, eP, cP, εP, ιP, ρP, wn,
      Rn, en, cn, εn, ιR, ρn, hD, hDr, hιT, hιS, hιN, hP, hwn, hRn, hcov, hPc, -, hRc, -⟩ :=
    BubbleLevelTree.exists_isStableAttached_hasSameSpheres_of_isLevelData_isNeckData (T.addRoot z)
      (BubbleLevelTree.isAttached_addRootSphere _ z hT.isAttached)
      (fun _ ↦ T.two_le_natCard_addRoot_of_addRootSphere_eq z (T.isStable_sphere hT.isStable))
      ⟨_, BubbleLevelTree.addRootEmb_ne_root _ z T.root⟩ _ (fun b ↦ (hV _).isAttached) hl
      (fun b ↦ (hV _).isStable)
      _ (hneck.comp_injective (f := fun a : {a : ↑t ⊕ ↑r // P (ιn a)} ↦ a.val)
        Subtype.val_injective)
      (fun a ↦ BubbleLevelTree.ne_root_of_parent_eq_some _ (hpar' a.val))
      (N := fun a ↦ S ⟨_, a.property⟩) (W := fun a ↦ V ⟨_, a.property⟩)
      fun a ↦ ⟨(hV _).isAttached, (hV _).apply_root_infty.trans (hval a.val).symm,
        (hV _).isStable⟩
  -- Each sphere of the new tree is constant, one of `T`, or one of the trees of the components.
  have hreg (X : R.ι) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U X) ∧
      IsPseudoholomorphic OnePoint.almostComplexStructure
        (σ.J (ℓ.curve z.1)) (U X) := by
    obtain ⟨w, h⟩ | ⟨a, h⟩ | ⟨b, k, h⟩ | ⟨a, k, h⟩ := hUV X <;> rw [h]
    · exact ⟨contMDiff_const, isPseudoholomorphic_const _ _ w⟩
    · obtain rfl | ⟨b, rfl⟩ := BubbleLevelTree.eq_root_or_exists_addRootEmb_eq _ z a
      · rw [BubbleLevelTree.addRootSphere_root]
        exact ⟨contMDiff_const, isPseudoholomorphic_const _ _ _⟩
      · rw [BubbleLevelTree.addRootSphere_addRootEmb]
        exact ⟨T.contMDiff_sphere b, T.isPseudoholomorphic_sphere b⟩
    all_goals exact ⟨(hV _).contMDiff k, hb₀ _ ▸ (hV _).isPseudoholomorphic k⟩
  -- The non-constant spheres of the new tree are those of `T` and of the families `W l`, and a
  -- sum over it of a function that vanishes on constant maps splits over the pieces.
  obtain ⟨hsame, hsum⟩ := hasSameSpheres_hasSphereSum_of_disjoint hdisj hst hVW hVΦ hS0
    (T.hasSameSpheres_addRootSphere z T.sphere) hUW
  -- The new root of `T.addRoot z` is contracted: its sphere is constant, it has one child, and
  -- no level data sit on it. So every level of `T` embeds into `R`.
  have hrD : (T.addRoot z).root ∉ D :=
    hDr (fun _ _ ↦ by rw [BubbleLevelTree.addRootSphere_root])
      (BubbleLevelTree.natCard_addRoot_parent_eq_some_root _ z).le
      fun _ ↦ BubbleLevelTree.addRootEmb_ne_root _ z _
  have hDT (j₀ : T.ι) : T.addRootEmb z j₀ ∈ D :=
    by_contra fun h ↦ BubbleLevelTree.addRootEmb_ne_root _ z j₀ (hD _ h).1
  let ιT' : T.ι ↪ R.ι := ((T.addRootEmb z).codRestrict D hDT).trans ιT
  -- Each tree of a component is a full subtree of `R`, whether its component lies on a level
  -- (`s`), in a neck above a level of `T` (`t`) or in the neck above the old root (`r`).
  obtain ⟨ιS', hιS', hcovS, hcovN⟩ :=
    exists_forall_isFullSubtreeEmbedding_of_disjoint hdisj hst ιS hιS ιN hιN
  -- The level of `T` at which the components of a cluster of level data meet: the level of any
  -- one of them, since `T.addRootEmb z` is injective.
  choose j₁ hj₁ hj₁' using fun k : {k : (T.addRoot z).ι × (ℝ × ℝ) // 1 < Nat.card
      {b : {b : ↑s // P b.val.val} // T.addRootEmb z (j b.val) = k.1 ∧ q' b.val = k.2}} ↦
    exists_addRootEmb_eq_forall_eq _ (Nat.card_pos_iff.1 k.prop.le).1
  -- The limit `k.val.2` of a cluster of level data is not a bubbling point of its level.
  have hw₁Z : ∀ k, (Subtype.val k).2 ∉ T.Z (j₁ k) := fun k hk ↦
    (Nat.card_pos_iff.1 k.prop.le).1.elim fun b ↦ (T.surjOn_w (j₁ k) hk).elim
      fun j' ⟨hj', hw⟩ ↦ hl.w_ne_of_addRoot (by rw [hj₁' k b]) hj' (hw.trans b.property.2.symm)
  -- The levels of `T` above which the neck data sit, and the parents of those of `t`.
  let n₂ (a : ↑t ⊕ ↑r) : T.ι := Sum.elim n' (fun _ ↦ T.root) a
  have hn₂ (a : ↑t ⊕ ↑r) : Sum.elim (fun a ↦ T.addRootEmb z (n' a))
      (fun _ : r ↦ T.addRootEmb z T.root) a = T.addRootEmb z (n₂ a) := by cases a <;> rfl
  have hm' (a : t) : T.parent (n' a) = Option.some (m' a) :=
    (BubbleLevelTree.addRoot_parent_addRootEmb_eq_some_addRootEmb_iff _ z).1 (hpar' (.inl a))
  -- The points of a neck, read at the parent of its level, or on the cylinder at the old root.
  have hzn (a : ↑t ⊕ ↑r) (ν : ℕ) :
      Sum.elim (fun (a : t) ν ↦ T.levelCoord (m' a) (φ₁ ν) (y a.val.val (χ (φ₁ ν))))
        (fun (l : r) ν ↦ y l.val (χ (φ₁ ν))) a ν =
      (T.parent (n₂ a)).elim (y (ιn a) (χ (φ₁ ν))) fun j₀ ↦
        T.levelCoord j₀ (φ₁ ν) (y (ιn a) (χ (φ₁ ν))) := by
    rcases a with a | a
    · simp only [Sum.elim_inl, n₂, hm' a, Option.elim_some, ιn]
    · simp only [Sum.elim_inr, n₂, BubbleLevelTree.parent_root, Option.elim_none, ιn]
  refine ⟨R, U, ⟨⟨hUA, by rw [hUr, BubbleLevelTree.addRootSphere_root], hUS⟩,
    fun X ↦ (hreg X).1, fun X ↦ (hreg X).2⟩, ?_, hsame, hsum, φ₁ ∘ φ₂, hφ₁.comp hφ₂, ιT', ιS',
    _, j₁, _, _, fun k b ↦ b.val.val.val.val, Pc, eP, fun k i ν ↦ cP k i (invFun φ₁ ν),
    fun k i ν ↦ εP k i (invFun φ₁ ν), ιP, ρP, _, fun a ↦ n₂ a.val, wn, _,
    fun k a ↦ ιn a.val.val, Rn, en, fun k i ν ↦ cn k i (invFun φ₁ ν),
    fun k i ν ↦ εn k i (invFun φ₁ ν), ιR, ρn, fun j₀ ↦ ?_, hιS', hw₁Z, fun k ↦ ⟨?_, ?_⟩,
    fun k ψ hψ l hl hld ↦ ?_, fun k ↦ ?_, fun k ↦ ⟨?_, ?_⟩, fun k b ↦ ?_,
    fun k ψ hψ l hl hlp hld ↦ ?_, fun X ↦ ?_⟩
  · rw [hsum.sum_energy, ← T.eq_sum_energy]
  · exact (hιT _).trans (BubbleLevelTree.addRootSphere_addRootEmb _ _ _ _)
  · refine BubbleLevelTree.IsRescalingTree.of_comp hφ₁.injective ?_
    convert hP k using 2 with b ν
    rw [hj₁' k b]
  · exact ⟨_, by simpa only [← hj₁ k, BubbleLevelTree.addRootSphere_addRootEmb] using hPc k⟩
  · -- A component with a tree whose readings at `j₁ k` tend to `w₁ k` is one of the level data
    -- of the cluster of `k`.
    obtain ⟨hl', hs, hjo, hqw⟩ := hlev (φ₂ ∘ ψ) (hφ₂.comp hψ) l (j₁ k) _ (hw₁Z k) hld
    exact ⟨⟨⟨⟨⟨l, hl'⟩, hs⟩, hl⟩, (congrArg (T.addRootEmb z) hjo).trans (hj₁ k), hqw⟩, rfl⟩
  · rw [hwn, hn₂, BubbleLevelTree.addRoot_w_addRootEmb]
  · refine BubbleLevelTree.IsRescalingTree.of_comp hφ₁.injective ?_
    have h := hRn k
    rw [show (T.addRoot z).w (Sum.elim (fun a ↦ T.addRootEmb z (n' a)) (fun _ : r ↦
      T.addRootEmb z T.root) k.val) = T.w (n₂ k.val) by rw [hn₂, T.addRoot_w_addRootEmb]] at h
    convert h using 2 with x ν
    rcases x with _ | ⟨a', ha'⟩
    · simp only [Option.elim_none, hn₂, hp']
    · have h : n₂ a'.val = n₂ k.val :=
        (T.addRootEmb z).injective (by rw [← hn₂, ← hn₂]; exact ha')
      simp only [Option.elim_some]
      funext ν
      rw [hzn, h]
  · exact ⟨_, by
      simpa only [hn₂, BubbleLevelTree.addRootSphere_addRootEmb] using hRc k _ (hpar' k.val)⟩
  · -- The points of `b` are in the neck above the level of `k`.
    have h : n₂ b.val.val = n₂ k.val :=
      (T.addRootEmb z).injective (by rw [← hn₂, ← hn₂]; exact b.property)
    simp only [← h]
    exact (hdiv b.val.val).comp hφ₂.tendsto_atTop
  · -- A component with a tree in the neck above `n₂ k` is one of the neck data of `k`: in `r`
    -- when `n₂ k` is the root of `T`, in `t` otherwise.
    obtain ⟨a, rfl, ha⟩ := T.exists_sum_elim_eq_of_tendsto (Y := fun l k ↦ y l (χ k))
      (o := n₂ k.val) hroot hnsort (hφ₂.comp hψ) hlp hld
    exact ⟨⟨⟨a, hl⟩, (hn₂ _).trans ((congrArg (T.addRootEmb z) ha).trans (hn₂ _).symm)⟩, rfl⟩
  · rcases hcov X with ⟨a, rfl⟩ | ⟨b, j₀, rfl⟩ | ⟨a, j₀, rfl⟩ | ⟨k, x, rfl⟩ | ⟨k, x, rfl⟩
    · obtain h | ⟨j₀, hj₀⟩ := BubbleLevelTree.eq_root_or_exists_addRootEmb_eq _ z a.val
      · exact (hrD (h ▸ a.property)).elim
      · exact .inl ⟨j₀, congrArg ιT (Subtype.ext hj₀)⟩
    · obtain ⟨j', hj'⟩ := hcovS b j₀
      exact .inr (.inl ⟨_, j', hj'⟩)
    · obtain ⟨j', hj'⟩ := hcovN a j₀
      exact .inr (.inl ⟨_, j', hj'⟩)
    · exact .inr (.inr (.inl ⟨k, x, rfl⟩))
    · exact .inr (.inr (.inr ⟨k, x, rfl⟩))

/-- **The tree of a bubbling point of the limit cylinder, with the source of each level.** The
setting and the first part of the conclusion are those of
`exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none`. Its last part is said here level by
level: along a strictly increasing `φ`, every level `X` of the tree `R` is

* `ιT c` for a level `c` of `T`, with the sphere `T.sphere c`;
* `ιS l c` for a level `c` of the tree `S l` of a component `l` with `P l`, the trees `S l` being
  full subtrees of `R` through `ιS l` (`BubbleLevelTree.IsFullSubtreeEmbedding`);
* or a constant level of a tree of rescaled differences along `φ` whose set of points is
  recorded (`BubbleLevelTree.IsConstRescaledLevelWithPoints`), whose points come from one source
  of two kinds
  (`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckPoint`): for a
  level `c` of `T` (`Sum.inl c`), the readings `ν ↦ T.levelCoord c ν (y l (χ ν))` at `c` of the
  points of components `l`; for the neck above a level `n` of `T` (`Sum.inr n`), the centres
  `T.s' n` of `n` and the points `y l (χ ν)` of components `l`, read at the parent of `n`, or on
  the cylinder itself when `n` is the root of `T`, whose readings
  `T.levelCoord n (φ ν) (y l (χ (φ ν)))` at `n` tend to infinity in norm. Its constant sphere
  takes the value of `T.sphere c` at the base point `wQ` of its tree of rescaled differences,
  read in `ℂ` through `equivRealProdCLM.symm`, for the source `Sum.inl c`, where `wQ` is
  moreover not a bubbling point of `c` (`wQ ∉ T.Z c`), and the value `T.sphere n ∞` for the
  source `Sum.inr n`, where `wQ` is then the attaching point `T.w n` of `n`
  (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.IsLevelOrNeckValue`). The set of points of the
  witnessing tree has the placed lifts of its source
  (`TauCeti.SmoothTwoForm.BubbleTreeLevels.HasPlacedLifts`): for the source `Sum.inl c`, the
  reading at `c` of every `y l ∘ χ` with `P l` whose readings tend, along `φ ∘ ψ` for some
  strictly increasing `ψ`, to the limit of one of the points; for the source `Sum.inr n`, the
  centre `T.s' n`, and every `y l ∘ χ` with `P l`, read at the parent of `n` or on the cylinder
  when `n` is the root, that tends to `T.w n` along some such `φ ∘ ψ` while its readings at `n`
  tend to infinity in norm.

A level of the third kind stays one along every further subsequence of `φ`
(`BubbleLevelTree.IsConstRescaledLevelWithPoints.comp_strictMono`), and its points in a neck
keep the divergence along it
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckPoint.comp_tendsto`). -/
theorem exists_pos_forall_exists_bubbleLevelTree_isConstRescaledLevel_of_parent_eq_none :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
      T.IsBalancedStableAttached η →
      ∀ ⦃κ : Type⦄ [Fintype κ] ⦃a : κ → ∀ k, {v // v ∉ range (x k).domain.cylinders}⦄,
      (∀ k, Injective (a · k)) →
      (∀ l k, (x k).domain.parent (a l k) = none) →
      (∀ l k, (x k).domain.attachedIndex (a l k) = i k) →
      ∀ ⦃y : κ → ℕ → ℝ × ℝ⦄,
      (∀ l, TrajectoryDomain.IsAttachmentLift (fun k ↦ (x k).domain) (a l) c z (y l)) →
      ∀ ⦃q : κ → M⦄, (∀ l, Tendsto (fun k ↦ (x k).sphereMap (a l k).property
        (flagPoint (x k).domain.data ((x k).domain.parentDart (a l k))).2) atTop (𝓝 (q l))) →
      ∀ ⦃δ : ℝ⦄ ⦃η' : κ → ℝ⦄ ⦃g : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄
        (L : ∀ l, SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun k ↦ γy (χ k))
          (β := fun k ↦ β (χ k)) e δ (η' l) (fun k ↦ x (χ k)) (fun k ↦ a l (χ k)) (g l))
        ⦃Φ : κ → ∀ {γ : Type} [AddCommMonoid γ], ((OnePoint ℂ → M) → γ) → γ⦄
        ⦃α : κ → Type*⦄ ⦃W : (l : κ) → α l → OnePoint ℂ → M⦄ ⦃P : κ → Prop⦄
        ⦃S : {l // P l} → BubbleLevelTree 0⦄ ⦃V : ∀ l, (S l).ι → OnePoint ℂ → M⦄,
      (∀ l, (S l).IsStablePseudoholomorphic (σ.J (L l).b₀) (V l) (q l) ∧
        HasSameSpheres (V l) (W l) ∧ HasSphereSum (V l) (Φ l)) →
      (∀ l, ¬P l → (∀ y, ∃ m, W l y = fun _ ↦ m) ∧
        HasSphereSum (Empty.elim : Empty → OnePoint ℂ → M) (Φ l)) →
      ∃ (R : BubbleLevelTree z) (U : R.ι → OnePoint ℂ → M),
        R.IsStablePseudoholomorphic (σ.J (ℓ.curve z.1)) U (T.sphere T.root ∞) ∧
        ∑ X, ω.energy (σ.J (ℓ.curve z.1))
            OnePoint.almostComplexStructure
            (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
          m z + ∑ l, Φ l (ω.energy (σ.J (ℓ.curve z.1))
            OnePoint.almostComplexStructure
            (complexCurveOrientation ℂ (OnePoint ℂ))) ∧
        HasSameSpheres U (Sum.elim T.sphere (Sigma.uncurry W)) ∧
        (HasSphereSum U fun f ↦ ∑ X, f (T.sphere X) + ∑ l, Φ l f) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (ιT : T.ι ↪ R.ι) (ιS : ∀ l, (S l).ι ↪ R.ι),
          (∀ j, U (ιT j) = T.sphere j) ∧
          (∀ l, R.IsFullSubtreeEmbedding U (S l) (V l) (ιS l)) ∧
          ∀ X, (∃ j, ιT j = X) ∨ (∃ l j, ιS l j = X) ∨
            R.IsConstRescaledLevelWithPoints U φ (T.IsLevelOrNeckPoint (fun l ν ↦ y l (χ ν)) φ)
              T.IsLevelOrNeckValue (T.HasPlacedLifts (fun l ν ↦ y l (χ ν)) P φ) X := by
  obtain ⟨η₁, hη₁, H⟩ :=
    exists_pos_forall_exists_bubbleLevelTree_of_parent_eq_none he he_inj hℓ hZ hvper hvint hm hv
  refine ⟨η₁, hη₁, fun η hη χ hχ z hz T hT κ _ a ha hpar hidx y hy q hq δ η' g L Φ
    α W P S V hS hS0 ↦ ?_⟩
  obtain ⟨R, U, hR, hEn, hsame, hsum, φ, hφ, ιT, ιS, _, j₁, _, _, l₁, _, _, _, _, ι₁, _, _, n₂, _,
      _, l₂, _, _, _, _, ι₂, _, hιT, hιS, hw₁, h₁, hc₁, hw₂, h₂, hdiv, hc₂, hcov⟩ :=
    H hη hχ hz T hT ha hpar hidx hy hq L hS hS0
  refine ⟨R, U, hR, hEn, hsame, hsum, φ, hφ, ιT, ιS, hιT, hιS, fun X ↦ ?_⟩
  rcases hcov X with h | h | ⟨k, x, rfl⟩ | ⟨k, x, rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨hQ, B, hB⟩ := h₁ k
    -- A lift with `P` whose readings share the limit of a point of the tree tends to `w₁ k`, the
    -- limit of all the points, so it is one of the points.
    have hA : T.HasPlacedLifts (fun l ν ↦ y l (χ ν)) P φ (.inl (j₁ k))
        (range fun b ν ↦ T.levelCoord (j₁ k) ν (y (l₁ k b) (χ ν))) := by
      rintro l hl ψ hψ _ ⟨b, rfl⟩ w hbw hlw
      rw [tendsto_nhds_unique hbw ((hQ.tendsto_apply b).comp hψ.tendsto_atTop)] at hlw
      obtain ⟨b', rfl⟩ := hc₁ k ψ hψ l hl hlw
      exact ⟨b', rfl⟩
    exact .inr (.inr (hB.isConstRescaledLevelWithPoints hQ (s := .inl (j₁ k))
      (fun b ↦ isLevelOrNeckPoint_inl_iff.2 ⟨l₁ k b, rfl⟩)
      (isLevelOrNeckValue_inl_iff.2 ⟨rfl, hw₁ k⟩) hA x))
  · obtain ⟨hQ, B, hB⟩ := h₂ k
    rw [← hw₂ k] at hQ
    -- The points are indexed by `Option _`, the index `none` giving the centre `T.s' (n₂ k)`.
    refine .inr (.inr (hB.isConstRescaledLevelWithPoints hQ (s := .inr (n₂ k))
      (fun b ↦ ?_) (isLevelOrNeckValue_inr_iff.2 ⟨hw₂ k, rfl⟩)
      (hasPlacedLifts_inr_iff.2 ⟨mem_range_self none, fun l hl ψ hψ hlw hld ↦ ?_⟩) x))
    swap
    · obtain ⟨b, rfl⟩ := hc₂ k ψ hψ l hl hlw hld
      exact ⟨Option.some b, rfl⟩
    rcases b with _ | b
    · exact isLevelOrNeckPoint_inr_iff.2 (.inl rfl)
    · exact isLevelOrNeckPoint_inr_iff.2 (.inr ⟨l₂ k b, rfl, hdiv k b⟩)

end Trajectory

end SymplecticGeometry.Floer

end
