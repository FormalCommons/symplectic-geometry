/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.PointToward

/-!
# The cylinders of the glued trajectory domain

Let `D` be a trajectory domain and `D.glue a t h ha` the glued trajectory domain of
`Glue/Basic.lean`, for parameters `a ≥ 0` at the breaks and `t` at the nodes. Its components are
the classes of components of `D` joined by nodes with nonzero gluing parameter, and its nodes are
the nodes of `D` with vanishing gluing parameter. The gluing parameter of the break `j` is
`a j ^ (2π)`, which vanishes exactly when `a j = 0`.

The branches crossed between two cylinders `i ≤ i'` of `D` are the branches of the breaks `l` with
`i ≤ l < i'` (`TrajectoryDomain.crosses_cylinders_iff`), and the distance between two classes in
the dual tree of the smoothed tree is the number of branches crossed between components of them
whose node has vanishing gluing parameter (`TreeCurve.dist_serreGraph_smoothing`). So the distance
between the classes of the cylinders `i ≤ i'` is the number of breaks `l` with `i ≤ l < i'` and
`a l = 0`. Hence:

* the glued domain has one cylinder less for each glued break: its length is the number of breaks
  with `a j = 0`, that is `D.length` minus the number of breaks with `a j ≠ 0`
  (`TrajectoryDomain.length_glue`);
* the cylinder `i` of `D` lies in the cylinder `TrajectoryDomain.glueCylinderIndex h ha i` of the
  glued domain, the number of breaks `l < i` with `a l = 0`
  (`TrajectoryDomain.cylinders_glue`). This map is monotone and surjective, and sends `i` and
  `i + 1` to the same cylinder exactly when `a i ≠ 0`.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.glueCylinderIndex`: the cylinder of the glued domain
  that contains a cylinder of `D`.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.dist_serreGraph_glue_cylinders`: the distance between
  the classes of two cylinders of `D` in the dual tree of the glued domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.length_glue`: the length of the glued domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_glue`: the cylinder of the glued domain at
  the index `glueCylinderIndex h ha i` is the class of the cylinder `i` of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.monotone_glueCylinderIndex`,
  `SymplecticGeometry.Floer.TrajectoryDomain.glueCylinderIndex_surjective` and
  `SymplecticGeometry.Floer.TrajectoryDomain.glueCylinderIndex_succ_eq_iff`: the map of cylinders
  is monotone and surjective, and joins the cylinders on both sides of the breaks with
  `a j ≠ 0`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Set Finset TauCeti NodalGluing SymplecticGeometry.StableCurve

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D : TrajectoryDomain} {a : Fin D.length → ℝ} {t : D.Flag → ℂ}
  (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) (ha : 0 ≤ a)

/-- The distance in the dual tree of the glued domain between the classes of the cylinders
`i ≤ i'` of `D` is the number of breaks `l` with `i ≤ l < i'` and `a l = 0`. -/
theorem dist_serreGraph_glue_cylinders {i i' : Fin (D.length + 1)} (hii' : i ≤ i') :
    (serreGraph (D.glue a t h ha).data).dist
        ((D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero).symm (D.data.contractClass _ (D.cylinders i)))
        ((D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero).symm (D.data.contractClass _ (D.cylinders i'))) =
      #{l : Fin D.length | i ≤ l.castSucc ∧ l.castSucc < i' ∧ a l = 0} := by
  -- The dual tree of the glued domain is that of the smoothed tree; `refine` sees this through
  -- the exposed body of `TrajectoryDomain.glue`.
  refine (TreeCurve.dist_serreGraph_moveSpecialPoints (eq_of_gluePoint_eq h) _ _).trans ?_
  rw [TreeCurve.dist_serreGraph_smoothing]
  have hs : {e : D.Flag × Bool | (serreGraph D.data).Crosses (D.cylinders i) (D.cylinders i') e ∧
      D.glueParam a t e.1 = 0} = D.breakBranch ''
        ↑({l : Fin D.length | i ≤ l.castSucc ∧ l.castSucc < i' ∧ a l = 0} : Finset _) := by
    ext e
    constructor
    · rintro ⟨hc, hτ⟩
      obtain ⟨l, h1, h2, rfl⟩ := (D.crosses_cylinders_iff hii').1 hc
      refine ⟨l, ?_, rfl⟩
      rw [Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨Finset.mem_univ _, h1, h2,
        (D.glueParam_breakNode_eq_zero_iff t (ha l)).1 (by rwa [breakNode_def])⟩
    · rintro ⟨l, hl, rfl⟩
      rw [Finset.coe_filter, Set.mem_ofPred_eq] at hl
      exact ⟨(D.crosses_cylinders_iff hii').2 ⟨l, hl.2.1, hl.2.2.1, rfl⟩,
        by rw [← breakNode_def]; exact (D.glueParam_breakNode_eq_zero_iff t (ha l)).2 hl.2.2.2⟩
  rw [hs]
  -- The branches of the dual tree are the pairs of a node and a side.
  exact (Set.ncard_image_of_injective _ D.breakBranch_injective).trans (Set.ncard_coe_finset _)

/-- The length of the glued domain is the number of breaks `j` with `a j = 0`. -/
theorem length_glue_eq_card : (D.glue a t h ha).length = #{j | a j = 0} := by
  rw [length_def, fst_marking_point_glue, fst_marking_point_glue, ← cylinders_zero,
    ← cylinders_last, dist_serreGraph_glue_cylinders h ha (Fin.zero_le _)]
  congr 1
  ext l
  simp [Fin.castSucc_lt_last]

/-- **The length of the glued domain** is the length of `D` less the number of glued breaks, the
breaks `j` with `a j ≠ 0`. -/
theorem length_glue : (D.glue a t h ha).length = D.length - #{j | a j ≠ 0} := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun j ↦ a j = 0
  rw [Finset.card_univ, Fintype.card_fin] at this
  rw [length_glue_eq_card]
  simp only [ne_eq]
  omega

/-- **The map of cylinders of the glued domain.** The index of the cylinder of the glued domain
that contains the cylinder `i` of `D`: the number of breaks `l < i` with `a l = 0`. -/
def glueCylinderIndex (i : Fin (D.length + 1)) : Fin ((D.glue a t h ha).length + 1) :=
  ⟨#{l : Fin D.length | l.castSucc < i ∧ a l = 0}, by
    rw [Nat.lt_succ_iff, length_glue_eq_card]
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hl ↦ hl.2)⟩

theorem val_glueCylinderIndex (i : Fin (D.length + 1)) :
    (glueCylinderIndex h ha i : ℕ) = #{l : Fin D.length | l.castSucc < i ∧ a l = 0} :=
  (rfl)

/-- The first cylinder of `D` lies in the first cylinder of the glued domain. -/
@[simp]
theorem glueCylinderIndex_zero : glueCylinderIndex h ha 0 = 0 :=
  Fin.ext <| by simp [val_glueCylinderIndex]

/-- The last cylinder of `D` lies in the last cylinder of the glued domain. -/
@[simp]
theorem glueCylinderIndex_last : glueCylinderIndex h ha (Fin.last _) = Fin.last _ :=
  Fin.ext <| by simp [val_glueCylinderIndex, length_glue_eq_card, Fin.castSucc_lt_last]

/-- The map of cylinders is monotone. -/
theorem monotone_glueCylinderIndex : Monotone (glueCylinderIndex h ha) := fun _ _ hii' ↦ by
  rw [Fin.le_def, val_glueCylinderIndex, val_glueCylinderIndex]
  exact Finset.card_le_card <| Finset.monotone_filter_right _ fun _ _ hl ↦
    ⟨hl.1.trans_le hii', hl.2⟩

/-- Across the break `l`, the map of cylinders goes up by one if the break is not glued,
`a l = 0`, and stays if it is glued. -/
theorem val_glueCylinderIndex_succ (l : Fin D.length) :
    (glueCylinderIndex h ha l.succ : ℕ) =
      glueCylinderIndex h ha l.castSucc + if a l = 0 then 1 else 0 := by
  rw [val_glueCylinderIndex, val_glueCylinderIndex]
  split_ifs with hl
  · rw [← Finset.card_insert_of_notMem (s := {l' : Fin D.length | l'.castSucc < l.castSucc ∧
      a l' = 0}) (a := l) (by simp)]
    congr 1
    ext l'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.val_castSucc, Fin.val_succ]
    grind [Fin.ext_iff]
  · rw [add_zero]
    congr 1
    ext l'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ]
    grind [Fin.ext_iff]

/-- **The map of cylinders joins the cylinders of a glued break.** The cylinders `l` and `l + 1`
of `D` lie in the same cylinder of the glued domain exactly when `a l ≠ 0`. -/
theorem glueCylinderIndex_succ_eq_iff (l : Fin D.length) :
    glueCylinderIndex h ha l.succ = glueCylinderIndex h ha l.castSucc ↔ a l ≠ 0 := by
  rw [Fin.ext_iff, val_glueCylinderIndex_succ]
  split_ifs with hl <;> simp [hl]

/-- **The cylinders of the glued domain.** The cylinder of the glued domain at the index
`glueCylinderIndex h ha i` is the class of the cylinder `i` of `D`. -/
theorem cylinders_glue (i : Fin (D.length + 1)) :
    (D.glue a t h ha).cylinders (glueCylinderIndex h ha i) =
      (D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).symm (D.data.contractClass _ (D.cylinders i)) := by
  refine (D.glue a t h ha).cylinders_eq_of_isBetween ?_ ?_
  · rw [fst_marking_point_glue, fst_marking_point_glue]
    -- The dual tree of the glued domain is that of the smoothed tree; `refine` sees this through
    -- the exposed body of `TrajectoryDomain.glue`.
    refine (TreeCurve.isBetween_serreGraph_moveSpecialPoints_iff (eq_of_gluePoint_eq h)).2 ?_
    exact TreeCurve.isBetween_serreGraph_smoothing_iff.2
      ⟨D.cylinders i, rfl, D.isBetween_cylinders i⟩
  · rw [fst_marking_point_glue, ← cylinders_zero,
      dist_serreGraph_glue_cylinders h ha (Fin.zero_le _), val_glueCylinderIndex]
    simp

/-- **The map of cylinders is surjective**: every cylinder of the glued domain contains a
cylinder of `D`. -/
theorem glueCylinderIndex_surjective : Function.Surjective (glueCylinderIndex h ha) := by
  intro k
  have hk := (D.glue a t h ha).isBetween_cylinders k
  obtain ⟨v, hv⟩ := D.data.contractClass_surjective _ (D.toTreeCurve.smoothingComponentEquiv
    (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero ((D.glue a t h ha).cylinders k))
  have hck : (D.glue a t h ha).cylinders k = (D.toTreeCurve.smoothingComponentEquiv
      (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).symm (D.data.contractClass _ v) :=
    (Equiv.eq_symm_apply _).2 hv.symm
  rw [fst_marking_point_glue, fst_marking_point_glue, hck] at hk
  obtain ⟨v', hv', hb⟩ := TreeCurve.isBetween_serreGraph_smoothing_iff.1
    ((TreeCurve.isBetween_serreGraph_moveSpecialPoints_iff (eq_of_gluePoint_eq h)).1 hk)
  obtain ⟨i, rfl⟩ := D.mem_range_cylinders_iff.2 hb
  exact ⟨i, (D.glue a t h ha).cylinders_injective (by rw [cylinders_glue, hv', hck])⟩

end TrajectoryDomain

end SymplecticGeometry.Floer

end
