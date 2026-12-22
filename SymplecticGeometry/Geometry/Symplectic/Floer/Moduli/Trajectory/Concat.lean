/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Clutch
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Basic

/-!
# The concatenation of two trajectory domains, and chains of cylinders

For trajectory domains `D₁` and `D₂`, the concatenation `D₁.concat D₂` is the trajectory domain
obtained by gluing the mark `x⁺` of `D₁` to the mark `x⁻` of `D₂` at a new node, and keeping the
mark `x⁻` of `D₁` and the mark `x⁺` of `D₂` as its two marks. It is built from the clutching
`SymplecticGeometry.StableCurve.TreeCurve.clutch` of the two trees of spheres, after relabelling
the marks of each by `SymplecticGeometry.StableCurve.TreeCurve.reindex` so that the glued mark is
`none`. Its components are those of `D₁` and of `D₂`, through the maps
`SymplecticGeometry.Floer.TrajectoryDomain.concatInl` and
`SymplecticGeometry.Floer.TrajectoryDomain.concatInr`, which together form the equivalence
`SymplecticGeometry.Floer.TrajectoryDomain.concatEquiv` from `D₁.V ⊕ D₂.V`. The concatenation is
not reducible and its API is stated through these maps, so that `simp` applies it to nested
concatenations such as `(D₁.concat D₂).concat D₃`.

The components between the two marks of the concatenation are those between the marks of `D₁`
and those between the marks of `D₂`
(`TauCeti.NodalGluing.isBetween_serreGraph_clutch_inl_inr_iff`, in `NodalGluing/Clutching.lean`),
and the marks project onto them as in `D₁` and `D₂`
(`SymplecticGeometry.StableCurve.TreeCurve.pointToward_clutch_inl_inl` and its siblings), which
makes the concatenation a trajectory domain. Its cylinders are the cylinders of `D₁` followed by
those of `D₂`, and the new node joins the last cylinder of `D₁` to the first of `D₂`, so that its
length is `D₁.length + D₂.length + 1`. A component of `D₁` or of `D₂` stays attached to the same
cylinder, at the same point.

Concatenating copies of `single` one after the other gives the chain of `k + 1` cylinders
`SymplecticGeometry.Floer.TrajectoryDomain.chain`, a trajectory domain whose components are all
cylinders.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.concat`: the concatenation of two trajectory domains.
* `SymplecticGeometry.Floer.TrajectoryDomain.concatEquiv`,
  `SymplecticGeometry.Floer.TrajectoryDomain.concatInl`,
  `SymplecticGeometry.Floer.TrajectoryDomain.concatInr`: its components, as those of `D₁` and of
  `D₂`.
* `SymplecticGeometry.Floer.TrajectoryDomain.chain`: the chain of `k + 1` cylinders, with no
  spheres.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.marking_point_concat_zero`,
  `SymplecticGeometry.Floer.TrajectoryDomain.marking_point_concat_one`: the marks of the
  concatenation are the mark `x⁻` of `D₁` and the mark `x⁺` of `D₂`.
* `SymplecticGeometry.Floer.TrajectoryDomain.length_concat`: the length of the concatenation is
  `D₁.length + D₂.length + 1`.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_concat`,
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_concat_castAdd`,
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_concat_natAdd`: the cylinders of the
  concatenation are those of `D₁` followed by those of `D₂`.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex_concatInl`,
  `SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex_concatInr`,
  `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_concatInl`,
  `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_concatInr`: the cylinder and the
  point to which a component is attached.
* `SymplecticGeometry.Floer.TrajectoryDomain.length_chain`,
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_chain_bijective`: the chain of `k + 1`
  cylinders has length `k`, and each of its components is a cylinder.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the domains of Floer trajectories.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for the clutching of trees of spheres.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D₁ D₂ : TrajectoryDomain)

/-- **The concatenation of two trajectory domains.** The trajectory domain obtained from `D₁` and
`D₂` by gluing the mark `x⁺` of `D₁` to the mark `x⁻` of `D₂` at a new node; its marks `x⁻` and
`x⁺` are the mark `x⁻` of `D₁` and the mark `x⁺` of `D₂`, and its components are those of `D₁`
and of `D₂` (`concatEquiv`). Its tree of spheres is the clutching of `D₁`, with its marks `x⁻`
and `x⁺` relabelled `some 0` and `none`, and of `D₂`, with its marks `x⁻` and `x⁺` relabelled
`none` and `some 0`, whose marks `.inl 0` and `.inr 0` are then relabelled `0` and `1`. -/
def concat : TrajectoryDomain :=
  let T := ((D₁.toTreeCurve.reindex finSuccEquivLast.symm.toEmbedding).clutch
      (D₂.toTreeCurve.reindex (finSuccEquiv 1).symm.toEmbedding)).reindex
      (finSumFinEquiv (m := 1) (n := 1)).symm.toEmbedding
  have key : ∀ v, (serreGraph T.data).IsBetween (T.marking.point 0).1 v (T.marking.point 1).1 →
      T.pointToward v 0 = ((0 : ℂ) : OnePoint ℂ) ∧ T.pointToward v 1 = ∞ := by
    intro v hv
    have e0 : (finSumFinEquiv (m := 1) (n := 1)).symm.toEmbedding 0 = .inl 0 := rfl
    have e1 : (finSumFinEquiv (m := 1) (n := 1)).symm.toEmbedding 1 = .inr 0 := rfl
    have f0 : finSuccEquivLast.symm.toEmbedding (some (0 : Fin 1)) = 0 := rfl
    have f1 : finSuccEquivLast.symm.toEmbedding (none : Option (Fin 1)) = 1 := rfl
    have g0 : (finSuccEquiv 1).symm.toEmbedding none = 0 := rfl
    have g1 : (finSuccEquiv 1).symm.toEmbedding (some 0) = 1 := rfl
    rw [TreeCurve.marking_point_reindex, TreeCurve.marking_point_reindex, e0, e1,
      TreeCurve.fst_marking_point_clutch_inl, TreeCurve.fst_marking_point_clutch_inr,
      TreeCurve.marking_point_reindex, TreeCurve.marking_point_reindex, f0, g1] at hv
    rcases (isBetween_serreGraph_clutch_inl_inr_iff D₁.isTree D₂.isTree).1 hv with
      ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have h := congrArg Sigma.fst
        (TreeCurve.marking_point_reindex D₁.toTreeCurve finSuccEquivLast.symm.toEmbedding none)
      rw [f1] at h
      rw [h] at hy
      exact ⟨(TreeCurve.pointToward_reindex _ _ _ _).trans <|
          (TreeCurve.pointToward_clutch_inl_inl _ _ y 0).trans <|
          (TreeCurve.pointToward_reindex _ _ _ _).trans (D₁.pointToward_zero_of_isBetween y hy),
        (TreeCurve.pointToward_reindex _ _ _ _).trans <|
          (TreeCurve.pointToward_clutch_inl_inr _ _ y 0).trans <|
          (TreeCurve.pointToward_reindex _ _ _ _).trans (D₁.pointToward_one_of_isBetween y hy)⟩
    · have h := congrArg Sigma.fst
        (TreeCurve.marking_point_reindex D₂.toTreeCurve (finSuccEquiv 1).symm.toEmbedding none)
      rw [g0] at h
      rw [h] at hy
      exact ⟨(TreeCurve.pointToward_reindex _ _ _ _).trans <|
          (TreeCurve.pointToward_clutch_inr_inl _ _ y 0).trans <|
          (TreeCurve.pointToward_reindex _ _ _ _).trans (D₂.pointToward_zero_of_isBetween y hy),
        (TreeCurve.pointToward_reindex _ _ _ _).trans <|
          (TreeCurve.pointToward_clutch_inr_inr _ _ y 0).trans <|
          (TreeCurve.pointToward_reindex _ _ _ _).trans (D₂.pointToward_one_of_isBetween y hy)⟩
  { toTreeCurve := T
    pointToward_zero_of_isBetween := fun v hv ↦ (key v hv).1
    pointToward_one_of_isBetween := fun v hv ↦ (key v hv).2 }

/-- The tree of spheres of the concatenation. -/
theorem toTreeCurve_concat : (D₁.concat D₂).toTreeCurve =
    ((D₁.toTreeCurve.reindex finSuccEquivLast.symm.toEmbedding).clutch
      (D₂.toTreeCurve.reindex (finSuccEquiv 1).symm.toEmbedding)).reindex
      (finSumFinEquiv (m := 1) (n := 1)).symm.toEmbedding :=
  (rfl)

/-! ### The components -/

/-- **The components of a concatenation** are those of `D₁` and those of `D₂`. -/
def concatEquiv : D₁.V ⊕ D₂.V ≃ (D₁.concat D₂).V :=
  Equiv.refl _

/-- A component of `D₁`, as a component of the concatenation. -/
def concatInl (v : D₁.V) : (D₁.concat D₂).V :=
  D₁.concatEquiv D₂ (.inl v)

/-- A component of `D₂`, as a component of the concatenation. -/
def concatInr (v : D₂.V) : (D₁.concat D₂).V :=
  D₁.concatEquiv D₂ (.inr v)

@[simp]
theorem concatEquiv_inl (v : D₁.V) : D₁.concatEquiv D₂ (.inl v) = D₁.concatInl D₂ v :=
  (rfl)

@[simp]
theorem concatEquiv_inr (v : D₂.V) : D₁.concatEquiv D₂ (.inr v) = D₁.concatInr D₂ v :=
  (rfl)

theorem concatInl_injective : Function.Injective (D₁.concatInl D₂) :=
  (D₁.concatEquiv D₂).injective.comp Sum.inl_injective

theorem concatInr_injective : Function.Injective (D₁.concatInr D₂) :=
  (D₁.concatEquiv D₂).injective.comp Sum.inr_injective

@[simp]
theorem concatInl_inj {v w : D₁.V} : D₁.concatInl D₂ v = D₁.concatInl D₂ w ↔ v = w :=
  (D₁.concatInl_injective D₂).eq_iff

@[simp]
theorem concatInr_inj {v w : D₂.V} : D₁.concatInr D₂ v = D₁.concatInr D₂ w ↔ v = w :=
  (D₁.concatInr_injective D₂).eq_iff

/-- A component of `D₁` is not a component of `D₂` in the concatenation. -/
@[simp]
theorem concatInl_ne_concatInr (v : D₁.V) (w : D₂.V) : D₁.concatInl D₂ v ≠ D₁.concatInr D₂ w :=
  fun h ↦ Sum.inl_ne_inr ((D₁.concatEquiv D₂).injective h)

/-- Every component of the concatenation is a component of `D₁` or one of `D₂`. -/
theorem concatInl_or_concatInr (v : (D₁.concat D₂).V) :
    (∃ w, D₁.concatInl D₂ w = v) ∨ ∃ w, D₁.concatInr D₂ w = v := by
  obtain ⟨w | w, rfl⟩ := (D₁.concatEquiv D₂).surjective v
  · exact .inl ⟨w, rfl⟩
  · exact .inr ⟨w, rfl⟩

/-- A component of `D₁` in the concatenation is the component `.inl` of the clutching. This
unfolds `concatInl`, for the proofs below that go through the clutching. -/
private theorem concatInl_eq_inl (v : D₁.V) :
    D₁.concatInl D₂ v = (Sum.inl v : (D₁.concat D₂).V) :=
  (rfl)

/-- A component of `D₂` in the concatenation is the component `.inr` of the clutching. -/
private theorem concatInr_eq_inr (v : D₂.V) :
    D₁.concatInr D₂ v = (Sum.inr v : (D₁.concat D₂).V) :=
  (rfl)

/-! ### The marks -/

/-- In `D₁`, relabelled for the clutching, the glued mark `none` is the mark `x⁺`. -/
private theorem marking_point_reindex_none_left :
    (D₁.toTreeCurve.reindex finSuccEquivLast.symm.toEmbedding).marking.point none =
      D₁.marking.point 1 :=
  TreeCurve.marking_point_reindex _ _ none

/-- In `D₂`, relabelled for the clutching, the glued mark `none` is the mark `x⁻`. -/
private theorem marking_point_reindex_none_right :
    (D₂.toTreeCurve.reindex (finSuccEquiv 1).symm.toEmbedding).marking.point none =
      D₂.marking.point 0 :=
  TreeCurve.marking_point_reindex _ _ none

/-- **The mark `x⁻` of the concatenation is the mark `x⁻` of `D₁`.** -/
@[simp]
theorem marking_point_concat_zero :
    (D₁.concat D₂).marking.point 0 =
      ⟨D₁.concatInl D₂ (D₁.marking.point 0).1, (D₁.marking.point 0).2⟩ := by
  refine (TreeCurve.marking_point_reindex _ _ 0).trans (Sigma.ext ?_ (heq_of_eq ?_))
  · exact (TreeCurve.fst_marking_point_clutch_inl _ _ 0).trans
      (congrArg (fun x : (Σ _ : D₁.V, OnePoint ℂ) ↦ D₁.concatInl D₂ x.1)
        (TreeCurve.marking_point_reindex D₁.toTreeCurve finSuccEquivLast.symm.toEmbedding (some 0)))
  · exact (TreeCurve.snd_marking_point_clutch_inl _ _ 0).trans
      (congrArg Sigma.snd
        (TreeCurve.marking_point_reindex D₁.toTreeCurve finSuccEquivLast.symm.toEmbedding (some 0)))

/-- **The mark `x⁺` of the concatenation is the mark `x⁺` of `D₂`.** -/
@[simp]
theorem marking_point_concat_one :
    (D₁.concat D₂).marking.point 1 =
      ⟨D₁.concatInr D₂ (D₂.marking.point 1).1, (D₂.marking.point 1).2⟩ := by
  refine (TreeCurve.marking_point_reindex _ _ 1).trans (Sigma.ext ?_ (heq_of_eq ?_))
  · exact (TreeCurve.fst_marking_point_clutch_inr _ _ 0).trans
      (congrArg (fun x : (Σ _ : D₂.V, OnePoint ℂ) ↦ D₁.concatInr D₂ x.1)
        (TreeCurve.marking_point_reindex D₂.toTreeCurve (finSuccEquiv 1).symm.toEmbedding (some 0)))
  · exact (TreeCurve.snd_marking_point_clutch_inr _ _ 0).trans
      (congrArg Sigma.snd
        (TreeCurve.marking_point_reindex D₂.toTreeCurve (finSuccEquiv 1).symm.toEmbedding (some 0)))

/-! ### The length and the cylinders -/

/-- **The length of a concatenation.** The cylinders of `D₁` and of `D₂` are joined by one more
node. -/
@[simp]
theorem length_concat : (D₁.concat D₂).length = D₁.length + D₂.length + 1 := by
  rw [length_def, marking_point_concat_zero, marking_point_concat_one, concatInl_eq_inl,
    concatInr_eq_inr]
  refine (dist_serreGraph_clutch_inl_inr D₁.isTree D₂.isTree _ _).trans ?_
  rw [marking_point_reindex_none_left, marking_point_reindex_none_right, length_def, length_def]
  -- The relabelled trees have the gluing data of `D₁` and `D₂` (`TreeCurve.data_reindex`), which
  -- `rw` cannot use, as the components are typed by it.
  exact Nat.add_right_comm _ _ _

/-- The number of cylinders of a concatenation is the sum of the numbers of cylinders of the two
pieces. -/
theorem length_concat_add_one :
    (D₁.concat D₂).length + 1 = D₁.length + 1 + (D₂.length + 1) := by
  rw [length_concat]
  lia

/-- **The cylinders of `D₁` come first.** The `i`-th cylinder of `D₁` is the `i`-th cylinder of
the concatenation. -/
@[simp]
theorem cylinders_concat_castAdd (i : Fin (D₁.length + 1)) :
    (D₁.concat D₂).cylinders
        (Fin.cast (length_concat_add_one D₁ D₂).symm (Fin.castAdd (D₂.length + 1) i)) =
      D₁.concatInl D₂ (D₁.cylinders i) := by
  refine cylinders_eq_of_isBetween _ ?_ ?_
  · rw [marking_point_concat_zero, marking_point_concat_one, concatInl_eq_inl, concatInl_eq_inl,
      concatInr_eq_inr]
    refine (isBetween_serreGraph_clutch_inl_inr_iff D₁.isTree D₂.isTree).2 (.inl ⟨_, ?_, rfl⟩)
    rw [marking_point_reindex_none_left]
    exact D₁.isBetween_cylinders i
  · rw [marking_point_concat_zero, Fin.val_cast, Fin.val_castAdd, concatInl_eq_inl,
      concatInl_eq_inl]
    -- As in `length_concat`, the relabelled tree has the gluing data of `D₁`.
    exact (dist_serreGraph_clutch_inl_inl D₁.isTree.isAcyclic D₂.isTree.isAcyclic
      (D₁.isTree.nonempty_path _ _)).trans
      (D₁.dist_cylinders i)

/-- **The cylinders of `D₂` come next.** The `j`-th cylinder of `D₂` is the cylinder of index
`D₁.length + 1 + j` of the concatenation. -/
@[simp]
theorem cylinders_concat_natAdd (j : Fin (D₂.length + 1)) :
    (D₁.concat D₂).cylinders
        (Fin.cast (length_concat_add_one D₁ D₂).symm (Fin.natAdd (D₁.length + 1) j)) =
      D₁.concatInr D₂ (D₂.cylinders j) := by
  refine cylinders_eq_of_isBetween _ ?_ ?_
  · rw [marking_point_concat_zero, marking_point_concat_one, concatInl_eq_inl, concatInr_eq_inr,
      concatInr_eq_inr]
    refine (isBetween_serreGraph_clutch_inl_inr_iff D₁.isTree D₂.isTree).2 (.inr ⟨_, ?_, rfl⟩)
    rw [marking_point_reindex_none_right]
    exact D₂.isBetween_cylinders j
  · rw [marking_point_concat_zero, Fin.val_cast, Fin.val_natAdd, concatInl_eq_inl,
      concatInr_eq_inr]
    refine (dist_serreGraph_clutch_inl_inr D₁.isTree D₂.isTree _ _).trans ?_
    rw [marking_point_reindex_none_left, marking_point_reindex_none_right, length_def]
    -- As in `length_concat`, the relabelled trees have the gluing data of `D₁` and `D₂`.
    exact congrArg (_ + 1 + ·) (D₂.dist_cylinders j)

/-- **The cylinders of a concatenation**: those of `D₁`, followed by those of `D₂`. The
cylinder `k` of the concatenation is read on the cylinders of the two pieces through the cast of
`k` by `length_concat_add_one`. -/
theorem cylinders_concat (k : Fin ((D₁.concat D₂).length + 1)) :
    (D₁.concat D₂).cylinders k =
      Fin.append (fun i ↦ D₁.concatInl D₂ (D₁.cylinders i))
        (fun j ↦ D₁.concatInr D₂ (D₂.cylinders j)) (k.cast (length_concat_add_one D₁ D₂)) := by
  obtain ⟨k, rfl⟩ := (finCongr (length_concat_add_one D₁ D₂).symm).surjective k
  rw [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · rw [cylinders_concat_castAdd, Fin.append_left]
  · rw [cylinders_concat_natAdd, Fin.append_right]

/-! ### The cylinder and the point to which a component is attached -/

/-- A component of `D₁` is attached in the concatenation to the same cylinder as in `D₁`. -/
@[simp]
theorem attachedCylinder_concatInl (v : D₁.V) :
    (D₁.concat D₂).attachedCylinder (D₁.concatInl D₂ v) =
      D₁.concatInl D₂ (D₁.attachedCylinder v) := by
  refine attachedCylinder_eq_of_isBetween _ ?_ ?_ ?_
  · rw [marking_point_concat_zero, marking_point_concat_one, concatInl_eq_inl, concatInl_eq_inl,
      concatInr_eq_inr]
    refine (isBetween_serreGraph_clutch_inl_inr_iff D₁.isTree D₂.isTree).2 (.inl ⟨_, ?_, rfl⟩)
    rw [marking_point_reindex_none_left]
    exact D₁.isBetween_attachedCylinder v
  · rw [marking_point_concat_zero, concatInl_eq_inl, concatInl_eq_inl, concatInl_eq_inl]
    exact (isBetween_serreGraph_clutch_inl_inl_iff D₁.isTree.isAcyclic D₂.isTree.isAcyclic
      (D₁.isTree.nonempty_path _ _)).2
      ⟨_, D₁.isBetween_fst_marking_attachedCylinder v 0, rfl⟩
  · rw [marking_point_concat_one, concatInl_eq_inl, concatInl_eq_inl, concatInr_eq_inr]
    refine (isBetween_serreGraph_clutch_inr_inl_iff D₁.isTree D₂.isTree).2 (.inr ⟨_, ?_, rfl⟩)
    rw [marking_point_reindex_none_left]
    exact D₁.isBetween_fst_marking_attachedCylinder v 1

/-- A component of `D₂` is attached in the concatenation to the same cylinder as in `D₂`. -/
@[simp]
theorem attachedCylinder_concatInr (v : D₂.V) :
    (D₁.concat D₂).attachedCylinder (D₁.concatInr D₂ v) =
      D₁.concatInr D₂ (D₂.attachedCylinder v) := by
  refine attachedCylinder_eq_of_isBetween _ ?_ ?_ ?_
  · rw [marking_point_concat_zero, marking_point_concat_one, concatInl_eq_inl, concatInr_eq_inr,
      concatInr_eq_inr]
    refine (isBetween_serreGraph_clutch_inl_inr_iff D₁.isTree D₂.isTree).2 (.inr ⟨_, ?_, rfl⟩)
    rw [marking_point_reindex_none_right]
    exact D₂.isBetween_attachedCylinder v
  · rw [marking_point_concat_zero, concatInl_eq_inl, concatInr_eq_inr, concatInr_eq_inr]
    refine (isBetween_serreGraph_clutch_inl_inr_iff D₁.isTree D₂.isTree).2 (.inr ⟨_, ?_, rfl⟩)
    rw [marking_point_reindex_none_right]
    exact D₂.isBetween_fst_marking_attachedCylinder v 0
  · rw [marking_point_concat_one, concatInr_eq_inr, concatInr_eq_inr, concatInr_eq_inr]
    exact (isBetween_serreGraph_clutch_inr_inr_iff D₁.isTree.isAcyclic D₂.isTree.isAcyclic
      (D₂.isTree.nonempty_path _ _)).2
      ⟨_, D₂.isBetween_fst_marking_attachedCylinder v 1, rfl⟩

/-- **The index of the cylinder to which a component of `D₁` is attached** in the concatenation
is its index in `D₁`. -/
@[simp]
theorem attachedIndex_concatInl (v : D₁.V) :
    (D₁.concat D₂).attachedIndex (D₁.concatInl D₂ v) =
      Fin.cast (length_concat_add_one D₁ D₂).symm (Fin.castAdd (D₂.length + 1)
        (D₁.attachedIndex v)) := by
  rw [attachedIndex_eq_iff, cylinders_concat_castAdd, attachedCylinder_concatInl,
    cylinders_attachedIndex]

/-- **The index of the cylinder to which a component of `D₂` is attached** in the concatenation
is `D₁.length + 1` plus its index in `D₂`. -/
@[simp]
theorem attachedIndex_concatInr (v : D₂.V) :
    (D₁.concat D₂).attachedIndex (D₁.concatInr D₂ v) =
      Fin.cast (length_concat_add_one D₁ D₂).symm (Fin.natAdd (D₁.length + 1)
        (D₂.attachedIndex v)) := by
  rw [attachedIndex_eq_iff, cylinders_concat_natAdd, attachedCylinder_concatInr,
    cylinders_attachedIndex]

/-- Between components of `D₁`, the flag points of the concatenation are those of `D₁`. -/
@[simp]
theorem flagPointToward_concatInl_concatInl (u w : D₁.V) :
    (D₁.concat D₂).flagPointToward (D₁.concatInl D₂ u) (D₁.concatInl D₂ w) =
      D₁.flagPointToward u w := by
  rw [concatInl_eq_inl, concatInl_eq_inl]
  exact (TreeCurve.flagPointToward_reindex
    ((D₁.toTreeCurve.reindex finSuccEquivLast.symm.toEmbedding).clutch
      (D₂.toTreeCurve.reindex (finSuccEquiv 1).symm.toEmbedding))
      (finSumFinEquiv (m := 1) (n := 1)).symm.toEmbedding (.inl u) (.inl w)).trans <|
    (TreeCurve.flagPointToward_clutch_inl_inl _ _ u w).trans
      (TreeCurve.flagPointToward_reindex _ _ _ _)

/-- Between components of `D₂`, the flag points of the concatenation are those of `D₂`. -/
@[simp]
theorem flagPointToward_concatInr_concatInr (u w : D₂.V) :
    (D₁.concat D₂).flagPointToward (D₁.concatInr D₂ u) (D₁.concatInr D₂ w) =
      D₂.flagPointToward u w := by
  rw [concatInr_eq_inr, concatInr_eq_inr]
  exact (TreeCurve.flagPointToward_reindex
    ((D₁.toTreeCurve.reindex finSuccEquivLast.symm.toEmbedding).clutch
      (D₂.toTreeCurve.reindex (finSuccEquiv 1).symm.toEmbedding))
      (finSumFinEquiv (m := 1) (n := 1)).symm.toEmbedding (.inr u) (.inr w)).trans <|
    (TreeCurve.flagPointToward_clutch_inr_inr _ _ u w).trans
      (TreeCurve.flagPointToward_reindex _ _ _ _)

/-- **A component of `D₁` is attached at the same point** in the concatenation as in `D₁`. -/
@[simp]
theorem attachmentPoint_concatInl (v : D₁.V) :
    (D₁.concat D₂).attachmentPoint (D₁.concatInl D₂ v) = D₁.attachmentPoint v := by
  rw [attachmentPoint_def, attachmentPoint_def, attachedCylinder_concatInl,
    flagPointToward_concatInl_concatInl]

/-- **A component of `D₂` is attached at the same point** in the concatenation as in `D₂`. -/
@[simp]
theorem attachmentPoint_concatInr (v : D₂.V) :
    (D₁.concat D₂).attachmentPoint (D₁.concatInr D₂ v) = D₂.attachmentPoint v := by
  rw [attachmentPoint_def, attachmentPoint_def, attachedCylinder_concatInr,
    flagPointToward_concatInr_concatInr]

/-! ### The chain of cylinders -/

/-- **The chain of `k + 1` cylinders**: the trajectory domain with `k + 1` components, all of them
cylinders (`cylinders_chain_bijective`), joined in a row by `k` nodes. It is `single` for `k = 0`,
and the concatenation of the chain of `k` with `single` for `k + 1`. -/
def chain : ℕ → TrajectoryDomain
  | 0 => single
  | k + 1 => (chain k).concat single

@[simp]
theorem chain_zero : chain 0 = single :=
  (rfl)

theorem chain_succ (k : ℕ) : chain (k + 1) = (chain k).concat single :=
  (rfl)

/-- **The chain of `k + 1` cylinders has length `k`.** -/
@[simp]
theorem length_chain (k : ℕ) : (chain k).length = k := by
  induction k with
  | zero => rw [chain_zero, length_single]
  | succ k ih => rw [chain_succ, length_concat, ih, length_single]

/-- **Every component of the chain of cylinders is a cylinder**: the cylinders of `chain k` are a
bijection from their indices onto its components. -/
theorem cylinders_chain_bijective (k : ℕ) : Function.Bijective (chain k).cylinders := by
  refine ⟨cylinders_injective _, ?_⟩
  induction k with
  | zero => exact fun v ↦ ⟨0, Subsingleton.elim (α := single.V) _ _⟩
  | succ k ih =>
    intro v
    rcases concatInl_or_concatInr (chain k) single v with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨i, rfl⟩ := ih w
      exact ⟨_, cylinders_concat_castAdd _ _ i⟩
    · exact ⟨_, (cylinders_concat_natAdd _ _ 0).trans
        (congrArg _ (Subsingleton.elim (α := single.V) _ _))⟩

end TrajectoryDomain

end SymplecticGeometry.Floer

end
