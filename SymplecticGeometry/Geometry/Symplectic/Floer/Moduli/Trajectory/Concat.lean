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
(`SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inl_inr_iff`),
and the marks project onto them as in `D₁` and `D₂`
(`SymplecticGeometry.StableCurve.TreeCurve.pointToward_clutch_inl_inl` and its siblings), which
makes the concatenation a trajectory domain. Its cylinders are the cylinders of `D₁` followed by
those of `D₂`, and the new node joins the last cylinder of `D₁` to the first of `D₂`, so that its
length is `D₁.length + D₂.length + 1`. A component of `D₁` or of `D₂` stays attached to the same
cylinder, at the same point.

The glued curves of `D₁` and of `D₂` embed in that of the concatenation by Tau Ceti's inclusions
`TauCeti.NodalGluing.inlClutchMap` and `TauCeti.NodalGluing.inrClutchMap` of the two curves of a
clutching, and they meet only at the new node. That node is the image of the mark `x⁺` of `D₁`
and of the mark `x⁻` of `D₂`, which are punctures, so the punctured domain of the concatenation
is the disjoint union of the images of the punctured domains of `D₁` and of `D₂`.

Concatenating copies of `single` one after the other gives the chain of `k + 1` cylinders
`SymplecticGeometry.Floer.TrajectoryDomain.chain`, a trajectory domain whose components are all
cylinders.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.concat`: the concatenation of two trajectory domains.
* `SymplecticGeometry.Floer.TrajectoryDomain.concatEquiv`,
  `SymplecticGeometry.Floer.TrajectoryDomain.concatInl`,
  `SymplecticGeometry.Floer.TrajectoryDomain.concatInr`: its components, as those of `D₁` and of
  `D₂`.
* `SymplecticGeometry.Floer.TrajectoryDomain.concatInlMap`,
  `SymplecticGeometry.Floer.TrajectoryDomain.concatInrMap`: the glued curves of `D₁` and of `D₂`
  in that of the concatenation.
* `SymplecticGeometry.Floer.TrajectoryDomain.concatInlPunctured`,
  `SymplecticGeometry.Floer.TrajectoryDomain.concatInrPunctured`: their restrictions to the
  punctured domains.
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
* `SymplecticGeometry.Floer.TrajectoryDomain.isEmbedding_concatInlPunctured`,
  `SymplecticGeometry.Floer.TrajectoryDomain.isEmbedding_concatInrPunctured`,
  `range_concatInlPunctured_union_range_concatInrPunctured` and
  `disjoint_range_concatInlPunctured_range_concatInrPunctured` (in the same namespace):
  the punctured domains of `D₁` and of `D₂` embed in that of the concatenation, which is the
  disjoint union of their images.
* `SymplecticGeometry.Floer.TrajectoryDomain.length_chain`,
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_chain_bijective`: the chain of `k + 1`
  cylinders has length `k`, and each of its components is a cylinder; so its components are
  indexed by `Fin (k + 1)` (`SymplecticGeometry.Floer.TrajectoryDomain.chainCylindersEquiv`).

## Implementation notes

In `simp` normal form, a point of the punctured domain of `D₁` or of `D₂`, sent by
`concatInlPunctured` or `concatInrPunctured` and seen in the glued curve, is its image under
`concatInlMap` or `concatInrMap`: `coe_concatInlPunctured` and `coe_concatInrPunctured` are
simp lemmas, as are the `coe_*` lemmas of the restricted maps of `Trajectory/AttachTree/Basic.lean`.
The points `cylinderPoint` and `spherePoint` stay as they are, since their API is stated on
them (`coe_cylinderPoint` and `coe_spherePoint` in `Trajectory/Coordinates.lean` are not simp
lemmas). Likewise the simp lemmas `range_concatInlPunctured` and `range_concatInrPunctured` turn
membership in the range of `concatInlPunctured` or `concatInrPunctured` into membership of the
underlying point in the image of `D₁.punctured` under `concatInlMap`, or of `D₂.punctured` under
`concatInrMap`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the domains of Floer trajectories.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for the clutching of trees of spheres.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve Topology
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
    rcases (TreeCurve.isBetween_serreGraph_clutch_inl_inr_iff _ _).1 hv with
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
  refine (TreeCurve.dist_serreGraph_clutch_inl_inr _ _ _ _).trans ?_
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
    refine (TreeCurve.isBetween_serreGraph_clutch_inl_inl_inr_iff _ _).2 ?_
    rw [marking_point_reindex_none_left]
    exact D₁.isBetween_cylinders i
  · rw [marking_point_concat_zero, Fin.val_cast, Fin.val_castAdd, concatInl_eq_inl,
      concatInl_eq_inl]
    -- As in `length_concat`, the relabelled tree has the gluing data of `D₁`.
    exact (TreeCurve.dist_serreGraph_clutch_inl_inl _ _ _ _).trans (D₁.dist_cylinders i)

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
    refine (TreeCurve.isBetween_serreGraph_clutch_inl_inr_inr_iff _ _).2 ?_
    rw [marking_point_reindex_none_right]
    exact D₂.isBetween_cylinders j
  · rw [marking_point_concat_zero, Fin.val_cast, Fin.val_natAdd, concatInl_eq_inl,
      concatInr_eq_inr]
    refine (TreeCurve.dist_serreGraph_clutch_inl_inr _ _ _ _).trans ?_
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
    refine (TreeCurve.isBetween_serreGraph_clutch_inl_inl_inr_iff _ _).2 ?_
    rw [marking_point_reindex_none_left]
    exact D₁.isBetween_attachedCylinder v
  · rw [marking_point_concat_zero, concatInl_eq_inl, concatInl_eq_inl, concatInl_eq_inl]
    exact (TreeCurve.isBetween_serreGraph_clutch_inl_inl_inl_iff _ _).2
      (D₁.isBetween_fst_marking_attachedCylinder v 0)
  · rw [marking_point_concat_one, concatInl_eq_inl, concatInl_eq_inl, concatInr_eq_inr]
    refine (TreeCurve.isBetween_serreGraph_clutch_inr_inl_inl_iff _ _).2 ?_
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
    refine (TreeCurve.isBetween_serreGraph_clutch_inl_inr_inr_iff _ _).2 ?_
    rw [marking_point_reindex_none_right]
    exact D₂.isBetween_attachedCylinder v
  · rw [marking_point_concat_zero, concatInl_eq_inl, concatInr_eq_inr, concatInr_eq_inr]
    refine (TreeCurve.isBetween_serreGraph_clutch_inl_inr_inr_iff _ _).2 ?_
    rw [marking_point_reindex_none_right]
    exact D₂.isBetween_fst_marking_attachedCylinder v 0
  · rw [marking_point_concat_one, concatInr_eq_inr, concatInr_eq_inr, concatInr_eq_inr]
    exact (TreeCurve.isBetween_serreGraph_clutch_inr_inr_inr_iff _ _).2
      (D₂.isBetween_fst_marking_attachedCylinder v 1)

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

/-! ### The glued curves of the two pieces -/

/-- A component of `D₁` is a cylinder of the concatenation exactly when it is a cylinder of
`D₁`. -/
theorem concatInl_mem_range_cylinders_iff {v : D₁.V} :
    D₁.concatInl D₂ v ∈ range (D₁.concat D₂).cylinders ↔ v ∈ range D₁.cylinders := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨_, (cylinders_concat_castAdd D₁ D₂ i).trans ?_⟩⟩
  · obtain ⟨k, rfl⟩ := (finCongr (length_concat_add_one D₁ D₂).symm).surjective k
    rw [finCongr_apply] at hk
    induction k using Fin.addCases with
    | left i =>
      exact ⟨i, D₁.concatInl_injective D₂ ((cylinders_concat_castAdd D₁ D₂ i).symm.trans hk)⟩
    | right j =>
      exact (D₁.concatInl_ne_concatInr D₂ v _
        ((cylinders_concat_natAdd D₁ D₂ j).symm.trans hk).symm).elim
  · rw [hi]

/-- A component of `D₂` is a cylinder of the concatenation exactly when it is a cylinder of
`D₂`. -/
theorem concatInr_mem_range_cylinders_iff {v : D₂.V} :
    D₁.concatInr D₂ v ∈ range (D₁.concat D₂).cylinders ↔ v ∈ range D₂.cylinders := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨_, (cylinders_concat_natAdd D₁ D₂ j).trans ?_⟩⟩
  · obtain ⟨k, rfl⟩ := (finCongr (length_concat_add_one D₁ D₂).symm).surjective k
    rw [finCongr_apply] at hk
    induction k using Fin.addCases with
    | left i =>
      exact (D₁.concatInl_ne_concatInr D₂ _ v
        ((cylinders_concat_castAdd D₁ D₂ i).symm.trans hk)).elim
    | right j =>
      exact ⟨j, D₁.concatInr_injective D₂ ((cylinders_concat_natAdd D₁ D₂ j).symm.trans hk)⟩
  · rw [hj]

/-- **The glued curve of `D₁` in that of the concatenation**: Tau Ceti's inclusion
`TauCeti.NodalGluing.inlClutchMap` of the first curve into the clutching. -/
def concatInlMap : GluedCurve D₁.data → GluedCurve (D₁.concat D₂).data :=
  inlClutchMap (X := fun _ ↦ OnePoint ℂ)
    (D₂.toTreeCurve.reindex (finSuccEquiv 1).symm.toEmbedding).data
    (D₁.toTreeCurve.reindex finSuccEquivLast.symm.toEmbedding).marking
    (D₂.toTreeCurve.reindex (finSuccEquiv 1).symm.toEmbedding).marking

/-- **The glued curve of `D₂` in that of the concatenation**: Tau Ceti's inclusion
`TauCeti.NodalGluing.inrClutchMap` of the second curve into the clutching. -/
def concatInrMap : GluedCurve D₂.data → GluedCurve (D₁.concat D₂).data :=
  inrClutchMap (X := fun _ ↦ OnePoint ℂ)
    (D₁.toTreeCurve.reindex finSuccEquivLast.symm.toEmbedding).data
    (D₁.toTreeCurve.reindex finSuccEquivLast.symm.toEmbedding).marking
    (D₂.toTreeCurve.reindex (finSuccEquiv 1).symm.toEmbedding).marking

/-- The class of the point `z` of a component `v` of `D₁` goes to the class of the point `z` of
`v` in the concatenation. -/
@[simp]
theorem concatInlMap_mk (v : D₁.V) (z : OnePoint ℂ) :
    D₁.concatInlMap D₂ (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨D₁.concatInl D₂ v, z⟩ :=
  inlClutchMap_mk _

/-- The class of the point `z` of a component `v` of `D₂` goes to the class of the point `z` of
`v` in the concatenation. -/
@[simp]
theorem concatInrMap_mk (v : D₂.V) (z : OnePoint ℂ) :
    D₁.concatInrMap D₂ (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨D₁.concatInr D₂ v, z⟩ :=
  inrClutchMap_mk _

/-- The glued curve of `D₁` embeds in that of the concatenation. -/
theorem isEmbedding_concatInlMap : IsEmbedding (D₁.concatInlMap D₂) :=
  isEmbedding_inlClutchMap

/-- The glued curve of `D₂` embeds in that of the concatenation. -/
theorem isEmbedding_concatInrMap : IsEmbedding (D₁.concatInrMap D₂) :=
  isEmbedding_inrClutchMap

/-- The glued curve of `D₁` maps continuously into that of the concatenation. -/
@[continuity, fun_prop]
theorem continuous_concatInlMap : Continuous (D₁.concatInlMap D₂) :=
  continuous_inlClutchMap

/-- The glued curve of `D₂` maps continuously into that of the concatenation. -/
@[continuity, fun_prop]
theorem continuous_concatInrMap : Continuous (D₁.concatInrMap D₂) :=
  continuous_inrClutchMap

/-- **The glued curve of a concatenation** is covered by those of the two pieces. -/
theorem range_concatInlMap_union_range_concatInrMap :
    range (D₁.concatInlMap D₂) ∪ range (D₁.concatInrMap D₂) = univ :=
  range_inlClutchMap_union_range_inrClutchMap

/-- **The glued curves of the two pieces meet only at the new node**: a point of `D₁` and a point
of `D₂` have the same image in the concatenation exactly when they are the mark `x⁺` of `D₁` and
the mark `x⁻` of `D₂`. -/
theorem concatInlMap_eq_concatInrMap_iff (a : GluedCurve D₁.data) (b : GluedCurve D₂.data) :
    D₁.concatInlMap D₂ a = D₁.concatInrMap D₂ b ↔
      a = Quotient.mk _ (D₁.marking.point 1) ∧ b = Quotient.mk _ (D₂.marking.point 0) := by
  rw [← marking_point_reindex_none_left, ← marking_point_reindex_none_right]
  exact inlClutchMap_eq_inrClutchMap_iff (X := fun _ ↦ OnePoint ℂ)
    (m₁ := (D₁.toTreeCurve.reindex finSuccEquivLast.symm.toEmbedding).marking)
    (m₂ := (D₂.toTreeCurve.reindex (finSuccEquiv 1).symm.toEmbedding).marking) a b

/-- A point of the glued curve of `D₁` goes into the punctured domain of the concatenation exactly
when it lies in the punctured domain of `D₁`. -/
@[simp]
theorem concatInlMap_mem_punctured_iff {a : GluedCurve D₁.data} :
    D₁.concatInlMap D₂ a ∈ (D₁.concat D₂).punctured ↔ a ∈ D₁.punctured := by
  induction a using Quotient.inductionOn with | _ x => ?_
  rw [concatInlMap_mk, mk_sigma_mem_punctured_iff, mk_sigma_mem_punctured_iff,
    concatInl_mem_range_cylinders_iff]

/-- A point of the glued curve of `D₂` goes into the punctured domain of the concatenation exactly
when it lies in the punctured domain of `D₂`. -/
@[simp]
theorem concatInrMap_mem_punctured_iff {b : GluedCurve D₂.data} :
    D₁.concatInrMap D₂ b ∈ (D₁.concat D₂).punctured ↔ b ∈ D₂.punctured := by
  induction b using Quotient.inductionOn with | _ x => ?_
  rw [concatInrMap_mk, mk_sigma_mem_punctured_iff, mk_sigma_mem_punctured_iff,
    concatInr_mem_range_cylinders_iff]

/-! ### The punctured domains of the two pieces -/

/-- **The punctured domain of `D₁` in that of the concatenation**: the restriction of
`concatInlMap` (`concatInlMap_mem_punctured_iff`). -/
def concatInlPunctured : D₁.punctured → (D₁.concat D₂).punctured :=
  MapsTo.restrict (D₁.concatInlMap D₂) _ _ fun _ ↦ (D₁.concatInlMap_mem_punctured_iff D₂).2

/-- **The punctured domain of `D₂` in that of the concatenation**: the restriction of
`concatInrMap` (`concatInrMap_mem_punctured_iff`). -/
def concatInrPunctured : D₂.punctured → (D₁.concat D₂).punctured :=
  MapsTo.restrict (D₁.concatInrMap D₂) _ _ fun _ ↦ (D₁.concatInrMap_mem_punctured_iff D₂).2

/-- The map of punctured domains from `D₁` acts as `concatInlMap`. -/
@[simp]
theorem coe_concatInlPunctured (a : D₁.punctured) :
    (D₁.concatInlPunctured D₂ a : GluedCurve (D₁.concat D₂).data) = D₁.concatInlMap D₂ a :=
  (rfl)

/-- The map of punctured domains from `D₂` acts as `concatInrMap`. -/
@[simp]
theorem coe_concatInrPunctured (b : D₂.punctured) :
    (D₁.concatInrPunctured D₂ b : GluedCurve (D₁.concat D₂).data) = D₁.concatInrMap D₂ b :=
  (rfl)

/-- The map of punctured domains from `D₁`, on the class of the point `z` of a component `v`. -/
theorem coe_concatInlPunctured_mk (v : D₁.V) (z : OnePoint ℂ)
    (h : Quotient.mk (gluedRelSetoid D₁.data) ⟨v, z⟩ ∈ D₁.punctured) :
    (D₁.concatInlPunctured D₂ ⟨_, h⟩ : GluedCurve (D₁.concat D₂).data) =
      Quotient.mk _ ⟨D₁.concatInl D₂ v, z⟩ := by
  rw [coe_concatInlPunctured, concatInlMap_mk]

/-- The map of punctured domains from `D₂`, on the class of the point `z` of a component `v`. -/
theorem coe_concatInrPunctured_mk (v : D₂.V) (z : OnePoint ℂ)
    (h : Quotient.mk (gluedRelSetoid D₂.data) ⟨v, z⟩ ∈ D₂.punctured) :
    (D₁.concatInrPunctured D₂ ⟨_, h⟩ : GluedCurve (D₁.concat D₂).data) =
      Quotient.mk _ ⟨D₁.concatInr D₂ v, z⟩ := by
  rw [coe_concatInrPunctured, concatInrMap_mk]

/-- The punctured domain of `D₁` embeds in that of the concatenation. -/
theorem isEmbedding_concatInlPunctured : IsEmbedding (D₁.concatInlPunctured D₂) :=
  (D₁.isEmbedding_concatInlMap D₂).restrict _

/-- The punctured domain of `D₂` embeds in that of the concatenation. -/
theorem isEmbedding_concatInrPunctured : IsEmbedding (D₁.concatInrPunctured D₂) :=
  (D₁.isEmbedding_concatInrMap D₂).restrict _

/-- The map of punctured domains from `D₁` is continuous. -/
@[continuity, fun_prop]
theorem continuous_concatInlPunctured : Continuous (D₁.concatInlPunctured D₂) :=
  (D₁.isEmbedding_concatInlPunctured D₂).continuous

/-- The map of punctured domains from `D₂` is continuous. -/
@[continuity, fun_prop]
theorem continuous_concatInrPunctured : Continuous (D₁.concatInrPunctured D₂) :=
  (D₁.isEmbedding_concatInrPunctured D₂).continuous

/-- The image of the punctured domain of `D₁` in that of the concatenation is the preimage of the
image of `D₁.punctured` under `concatInlMap`. -/
@[simp]
theorem range_concatInlPunctured :
    range (D₁.concatInlPunctured D₂) = Subtype.val ⁻¹' (D₁.concatInlMap D₂ '' D₁.punctured) :=
  MapsTo.range_restrict _ _ _ _

/-- The image of the punctured domain of `D₂` in that of the concatenation is the preimage of the
image of `D₂.punctured` under `concatInrMap`. -/
@[simp]
theorem range_concatInrPunctured :
    range (D₁.concatInrPunctured D₂) = Subtype.val ⁻¹' (D₁.concatInrMap D₂ '' D₂.punctured) :=
  MapsTo.range_restrict _ _ _ _

/-- **The punctured domain of a concatenation** is covered by those of the two pieces. -/
theorem range_concatInlPunctured_union_range_concatInrPunctured :
    range (D₁.concatInlPunctured D₂) ∪ range (D₁.concatInrPunctured D₂) = univ := by
  rw [range_concatInlPunctured, range_concatInrPunctured, ← preimage_union]
  refine preimage_val_eq_univ_of_subset fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ :=
    (D₁.range_concatInlMap_union_range_concatInrMap D₂).ge (mem_univ x)
  exacts [.inl ⟨a, (D₁.concatInlMap_mem_punctured_iff D₂).1 hx, rfl⟩,
    .inr ⟨b, (D₁.concatInrMap_mem_punctured_iff D₂).1 hx, rfl⟩]

/-- **The punctured domains of the two pieces do not meet** in the concatenation: they meet only
at the new node, which glues the marks `x⁺` of `D₁` and `x⁻` of `D₂`, and these lie in neither. -/
theorem disjoint_range_concatInlPunctured_range_concatInrPunctured :
    Disjoint (range (D₁.concatInlPunctured D₂)) (range (D₁.concatInrPunctured D₂)) := by
  rw [Set.disjoint_iff]
  rintro _ ⟨⟨⟨a, ha⟩, rfl⟩, b, hb⟩
  have h := congrArg Subtype.val hb
  rw [coe_concatInlPunctured, coe_concatInrPunctured] at h
  obtain ⟨rfl, -⟩ := (D₁.concatInlMap_eq_concatInrMap_iff D₂ a b).1 h.symm
  exact D₁.mk_marking_point_notMem_punctured 1 ha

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

/-- **The cylinders of the chain**, indexed by `Fin (k + 1)`: all components of `chain k` are
cylinders (`cylinders_chain_bijective`). -/
def chainCylindersEquiv (k : ℕ) : Fin (k + 1) ≃ (chain k).V :=
  (finCongr (by rw [length_chain])).trans (Equiv.ofBijective _ (cylinders_chain_bijective k))

theorem chainCylindersEquiv_apply (k : ℕ) (i : Fin (k + 1)) :
    chainCylindersEquiv k i = (chain k).cylinders (Fin.cast (by rw [length_chain]) i) :=
  (rfl)

end TrajectoryDomain

end SymplecticGeometry.Floer

end
