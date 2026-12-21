/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Restrict
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# The segment of a trajectory domain between two punctures

For a trajectory domain `D` and punctures `a < b` in `Fin (D.length + 2)`, the segment
`D.segment a b h` is the part of `D` that runs from the puncture `a` to the puncture `b`: its
components are the cylinders `i` with `a ≤ i < b` and the trees of spheres attached to them
(`SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex`), its nodes are the nodes of `D`
between these components, its mark `x⁻` is the point `0` of the cylinder `a` and its mark `x⁺`
the point `∞` of the cylinder `b - 1`. It is a trajectory domain in its own right.

The set of these components is convex in the dual tree. A component is attached to a cylinder of
index at least `i` exactly when the cylinder `i` lies between the component of `x⁻` and it
(`SymplecticGeometry.Floer.TrajectoryDomain.le_attachedIndex_iff`), and to a cylinder of index at
most `j` exactly when the cylinder `j` lies between the component of `x⁺` and it
(`SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex_le_iff`); the components beyond a
component, seen from another, form a convex set
(`TauCeti.SerreGraph.IsAcyclic.isConvex_setOf_isBetween_left`). So the segment is the tree curve
`SymplecticGeometry.StableCurve.TreeCurve.restrict` on this set. The new marks are not node
points of the segment: the only point glued to the point `0` of the cylinder `a`, for `a > 0`, is
the point `∞` of the cylinder `a - 1`, outside the segment, and likewise at the point `∞` of the
cylinder `b - 1` (`SymplecticGeometry.Floer.TrajectoryDomain.mk_eq_mk_cylinders_zero_iff`,
`SymplecticGeometry.Floer.TrajectoryDomain.mk_eq_mk_cylinders_infty_iff`). The cylinders of the
segment are the cylinders of `D` between the two new marks, on which the directions of the marks
are those of `D`.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.segmentSet`: the components of the segment.
* `SymplecticGeometry.Floer.TrajectoryDomain.segmentMarking`: its marks `x⁻` and `x⁺`.
* `SymplecticGeometry.Floer.TrajectoryDomain.segmentTreeCurve`: its tree of spheres, the
  restriction of `D` to these components with these marks.
* `SymplecticGeometry.Floer.TrajectoryDomain.segment`: the segment between two punctures.
* `SymplecticGeometry.Floer.TrajectoryDomain.segmentIncl`: the map of its normalization into
  that of `D`, the identity on each component.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.isConvex_segmentSet`: the components of the segment
  form a convex set of the dual tree.
* `SymplecticGeometry.Floer.TrajectoryDomain.length_segment`: the segment has `b - a` cylinders.
* `SymplecticGeometry.Floer.TrajectoryDomain.isBetween_segment_iff`,
  `SymplecticGeometry.Floer.TrajectoryDomain.dist_segment`: betweenness and distances in the dual
  tree of the segment are those of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_segment`: its cylinder `j` is the cylinder
  `a + j` of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.injective_segmentIncl`,
  `SymplecticGeometry.Floer.TrajectoryDomain.mem_range_segmentIncl_iff`: the map of
  normalizations is injective, with image the points on components of the segment.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the domains of Floer trajectories.
* J.-P. Serre, *Trees*, Chapter I, §2.2, for subtrees.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-! ### The cylinders in their order -/

/-- For `i ≤ j`, the cylinder `i` lies between the component of `x⁻` and the cylinder `j`. -/
theorem isBetween_fst_marking_zero_cylinders_of_le {i j : Fin (D.length + 1)} (hij : i ≤ j) :
    (serreGraph D.data).IsBetween (D.marking.point 0).1 (D.cylinders i) (D.cylinders j) := by
  obtain ⟨x, hx, hxi⟩ := SerreGraph.exists_isBetween_and_dist_eq (n := i)
    (D.isBetween_cylinders j).nonempty_path_left (by rw [dist_cylinders]; exact hij)
  rwa [D.cylinders_eq_of_isBetween ((D.isBetween_cylinders j).trans_left hx) hxi]

/-- For `i ≤ j`, the cylinder `j` lies between the cylinder `i` and the component of `x⁺`. -/
theorem isBetween_cylinders_fst_marking_one_of_le {i j : Fin (D.length + 1)} (hij : i ≤ j) :
    (serreGraph D.data).IsBetween (D.cylinders i) (D.cylinders j) (D.marking.point 1).1 :=
  (D.isBetween_cylinders j).trans_left_right (D.isBetween_fst_marking_zero_cylinders_of_le hij)

/-- For `i ≤ j`, the cylinders `i` and `j` are at distance `j - i`. -/
theorem dist_cylinders_of_le {i j : Fin (D.length + 1)} (hij : i ≤ j) :
    (serreGraph D.data).dist (D.cylinders i) (D.cylinders j) = j - i := by
  have := (D.isBetween_fst_marking_zero_cylinders_of_le hij).dist_add_dist
  rw [dist_cylinders, dist_cylinders] at this
  lia

/-- **A component between two cylinders is a cylinder.** For `i ≤ j`, a component `v` between the
cylinders `i` and `j` is the cylinder `k`, for some `i ≤ k ≤ j` at distance `k - i` from the
cylinder `i`. -/
theorem exists_cylinders_eq_of_isBetween {i j : Fin (D.length + 1)} (hij : i ≤ j) {v : D.V}
    (hv : (serreGraph D.data).IsBetween (D.cylinders i) v (D.cylinders j)) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ (k : ℕ) = i + (serreGraph D.data).dist (D.cylinders i) v ∧
      D.cylinders k = v := by
  have h0 := (D.isBetween_fst_marking_zero_cylinders_of_le hij).trans_right hv
  obtain ⟨⟨k, hk⟩, hkv⟩ := D.mem_range_cylinders_iff.2 ((D.isBetween_cylinders j).trans_left h0)
  have hd := (D.isBetween_fst_marking_zero_cylinders_of_le hij).dist_add_dist
  have hd0 := h0.dist_add_dist
  have hdv := hv.dist_add_dist
  have hk' := D.dist_cylinders ⟨k, hk⟩
  rw [dist_cylinders, dist_cylinders] at hd
  rw [dist_cylinders] at hd0
  rw [hkv] at hk'
  refine ⟨⟨k, hk⟩, Fin.le_def.2 ?_, Fin.le_def.2 ?_, ?_, hkv⟩
  all_goals lia

/-! ### The components attached to the cylinders from `a` to `b - 1` -/

/-- **The components attached at or after a cylinder.** A component is attached to a cylinder of
index at least `i` exactly when the cylinder `i` lies between the component of `x⁻` and it. -/
theorem le_attachedIndex_iff {i : Fin (D.length + 1)} {v : D.V} :
    i ≤ D.attachedIndex v ↔
      (serreGraph D.data).IsBetween (D.marking.point 0).1 (D.cylinders i) v := by
  have hk := D.isBetween_fst_marking_attachedCylinder v
  rw [← cylinders_attachedIndex] at hk
  refine ⟨fun h ↦ (hk 0).trans_left (D.isBetween_fst_marking_zero_cylinders_of_le h),
    fun h ↦ Fin.le_def.2 ?_⟩
  -- Otherwise the path from the component of `x⁺` to `v` through the cylinder `i` would be
  -- shorter than the distance between them.
  have h1 := h.dist_add_dist
  have h2 := (hk 0).dist_add_dist
  have h3 := (hk 1).dist_add_dist
  have h4 := (D.isBetween_cylinders (D.attachedIndex v)).dist_add_dist
  have h5 := (D.isBetween_cylinders i).dist_add_dist
  have h6 := SerreGraph.dist_triangle
    ⟨(D.isBetween_cylinders i).nonempty_path_right.some.reverse⟩ h.nonempty_path_right
  have c1 := (serreGraph D.data).dist_comm (D.marking.point 1).1 (D.cylinders (D.attachedIndex v))
  have c2 := (serreGraph D.data).dist_comm (D.marking.point 1).1 (D.cylinders i)
  rw [dist_cylinders] at h1 h2 h4 h5
  lia

/-- **The components attached at or before a cylinder.** A component is attached to a cylinder of
index at most `j` exactly when the cylinder `j` lies between the component of `x⁺` and it. -/
theorem attachedIndex_le_iff {j : Fin (D.length + 1)} {v : D.V} :
    D.attachedIndex v ≤ j ↔
      (serreGraph D.data).IsBetween (D.marking.point 1).1 (D.cylinders j) v := by
  have hk := D.isBetween_fst_marking_attachedCylinder v
  rw [← cylinders_attachedIndex] at hk
  refine ⟨fun h ↦ (hk 1).trans_left (D.isBetween_cylinders_fst_marking_one_of_le h).symm,
    fun h ↦ Fin.le_def.2 ?_⟩
  -- Otherwise the path from the component of `x⁻` to `v` through the cylinder `j` would be
  -- shorter than the distance between them.
  have h1 := h.dist_add_dist
  have h2 := (hk 0).dist_add_dist
  have h3 := (hk 1).dist_add_dist
  have h4 := (D.isBetween_cylinders (D.attachedIndex v)).dist_add_dist
  have h5 := (D.isBetween_cylinders j).dist_add_dist
  have h6 := SerreGraph.dist_triangle
    (D.isBetween_cylinders j).nonempty_path_left h.nonempty_path_right
  have c1 := (serreGraph D.data).dist_comm (D.marking.point 1).1 (D.cylinders (D.attachedIndex v))
  have c2 := (serreGraph D.data).dist_comm (D.marking.point 1).1 (D.cylinders j)
  rw [dist_cylinders] at h2 h4 h5 h6
  lia

/-- **The components of the segment between the punctures `a` and `b`**: the components attached
to a cylinder `i` with `a ≤ i < b`. -/
def segmentSet (a b : Fin (D.length + 2)) : Set D.V :=
  {v | (a : ℕ) ≤ D.attachedIndex v ∧ (D.attachedIndex v : ℕ) < b}

variable {D} {a b : Fin (D.length + 2)}

/-- A component lies in the segment between `a` and `b` exactly when it is attached to a cylinder
`i` with `a ≤ i < b`. -/
theorem mem_segmentSet_iff {v : D.V} :
    v ∈ D.segmentSet a b ↔ (a : ℕ) ≤ D.attachedIndex v ∧ (D.attachedIndex v : ℕ) < b :=
  .rfl

variable (D a b) in
/-- Membership in the segment is decidable, as two inequalities between indices. -/
instance : DecidablePred (· ∈ D.segmentSet a b) := fun _ ↦
  decidable_of_iff _ mem_segmentSet_iff.symm

/-- The cylinder `i` lies in the segment between `a` and `b` exactly when `a ≤ i < b`. -/
@[simp]
theorem cylinders_mem_segmentSet_iff {i : Fin (D.length + 1)} :
    D.cylinders i ∈ D.segmentSet a b ↔ (a : ℕ) ≤ i ∧ (i : ℕ) < b := by
  rw [mem_segmentSet_iff, attachedIndex_cylinders]

variable (D) in
/-- **The components of the segment form a convex set.** They are the components beyond the
cylinder `a` seen from the component of `x⁻` and beyond the cylinder `b - 1` seen from the
component of `x⁺` (`le_attachedIndex_iff`, `attachedIndex_le_iff`). -/
theorem isConvex_segmentSet (h : a < b) : (serreGraph D.data).IsConvex (D.segmentSet a b) := by
  have := Fin.lt_def.1 h
  have hS : D.segmentSet a b =
      {v | (serreGraph D.data).IsBetween (D.marking.point 0).1
        (D.cylinders (a.castPred (Fin.ne_last_of_lt h))) v} ∩
      {v | (serreGraph D.data).IsBetween (D.marking.point 1).1
        (D.cylinders (b.pred (Fin.ne_zero_of_lt h))) v} := by
    ext v
    have h1 := D.le_attachedIndex_iff (i := a.castPred (Fin.ne_last_of_lt h)) (v := v)
    have h2 := D.attachedIndex_le_iff (j := b.pred (Fin.ne_zero_of_lt h)) (v := v)
    rw [Fin.le_def, Fin.coe_castPred] at h1
    rw [Fin.le_def, Fin.val_pred] at h2
    rw [mem_segmentSet_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨h1.1 h₁, h2.1 (by lia)⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨h1.2 h₁, by have := h2.2 h₂; lia⟩
  rw [hS]
  exact (D.isTree.isAcyclic.isConvex_setOf_isBetween_left _ _).inter
    (D.isTree.isAcyclic.isConvex_setOf_isBetween_left _ _)

/-! ### The marks of the segment -/

/-- The first cylinder of the segment, the cylinder `a`, lies in the segment. -/
theorem cylinders_castPred_mem_segmentSet (h : a < b) :
    D.cylinders (a.castPred (Fin.ne_last_of_lt h)) ∈ D.segmentSet a b := by
  rw [cylinders_mem_segmentSet_iff, Fin.coe_castPred]
  exact ⟨le_rfl, h⟩

/-- The last cylinder of the segment, the cylinder `b - 1`, lies in the segment. -/
theorem cylinders_pred_mem_segmentSet (h : a < b) :
    D.cylinders (b.pred (Fin.ne_zero_of_lt h)) ∈ D.segmentSet a b := by
  have := Fin.lt_def.1 h
  rw [cylinders_mem_segmentSet_iff, Fin.val_pred]
  lia

/-- The two flag points of a node with both ends in the segment lie on components of the
segment. -/
private theorem fst_flagPoint_mem_segmentSet {f : D.Flag} (hf : D.data.fst f ∈ D.segmentSet a b)
    (hf' : D.data.snd f ∈ D.segmentSet a b) (c : Bool) :
    (flagPoint D.data (f, c)).1 ∈ D.segmentSet a b := by
  cases c
  · rwa [flagPoint_false, fstPoint_def]
  · rwa [flagPoint_true, sndPoint_def]

/-- A step of `segmentMarking`: the point `0` of the cylinder `a` is not a flag point of a node
with both ends in the segment. -/
private theorem flagPoint_ne_cylinders_castPred_zero (h : a < b) {f : D.Flag}
    (hf : D.data.fst f ∈ D.segmentSet a b) (hf' : D.data.snd f ∈ D.segmentSet a b) (c : Bool) :
    flagPoint D.data (f, c) ≠
      ⟨D.cylinders (a.castPred (Fin.ne_last_of_lt h)), ((0 : ℂ) : OnePoint ℂ)⟩ := by
  intro hq
  have hm : Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data (f, !c)) =
      Quotient.mk _ ⟨D.cylinders (a.castPred (Fin.ne_last_of_lt h)), ((0 : ℂ) : OnePoint ℂ)⟩ := by
    rw [← hq, mk_eq_mk_flagPoint_iff]
    exact .inr rfl
  rcases D.mk_eq_mk_cylinders_zero_iff.1 hm with h' | ⟨j, hj, h'⟩
  · have := flagPoint_injective D.data (h'.trans hq.symm)
    simp at this
  · -- The other branch of the node is on the cylinder `a - 1`, outside the segment.
    have hmem := fst_flagPoint_mem_segmentSet hf hf' (!c)
    rw [h', cylinders_mem_segmentSet_iff] at hmem
    have := congrArg Fin.val hj
    rw [Fin.val_succ, Fin.coe_castPred] at this
    simp only [Fin.val_castSucc] at hmem
    lia

/-- A step of `segmentMarking`: the point `∞` of the cylinder `b - 1` is not a flag point of a
node with both ends in the segment. -/
private theorem flagPoint_ne_cylinders_pred_infty (h : a < b) {f : D.Flag}
    (hf : D.data.fst f ∈ D.segmentSet a b) (hf' : D.data.snd f ∈ D.segmentSet a b) (c : Bool) :
    flagPoint D.data (f, c) ≠ ⟨D.cylinders (b.pred (Fin.ne_zero_of_lt h)), ∞⟩ := by
  intro hq
  have hm : Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data (f, !c)) =
      Quotient.mk _ ⟨D.cylinders (b.pred (Fin.ne_zero_of_lt h)), ∞⟩ := by
    rw [← hq, mk_eq_mk_flagPoint_iff]
    exact .inr rfl
  rcases D.mk_eq_mk_cylinders_infty_iff.1 hm with h' | ⟨j, hj, h'⟩
  · have := flagPoint_injective D.data (h'.trans hq.symm)
    simp at this
  · -- The other branch of the node is on the cylinder `b`, outside the segment.
    have hmem := fst_flagPoint_mem_segmentSet hf hf' (!c)
    rw [h', cylinders_mem_segmentSet_iff] at hmem
    have := congrArg Fin.val hj
    rw [Fin.val_castSucc, Fin.val_pred] at this
    simp only [Fin.val_succ] at hmem
    have := Fin.lt_def.1 h
    lia

variable (D) in
/-- **The marks of the segment**: `x⁻` is the point `0` of the cylinder `a`, and `x⁺` the point
`∞` of the cylinder `b - 1`. -/
def segmentMarking (h : a < b) : Marking (D.data.restrict (D.segmentSet a b)) (Fin 2) :=
  Marking.ofRestrict
    (![⟨⟨_, D.cylinders_castPred_mem_segmentSet h⟩, ((0 : ℂ) : OnePoint ℂ)⟩,
      ⟨⟨_, D.cylinders_pred_mem_segmentSet h⟩, ∞⟩] : Fin 2 → Σ _ : D.segmentSet a b, OnePoint ℂ)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | simp at hij)
    (by
      intro l f hf hf' c
      fin_cases l
      · exact flagPoint_ne_cylinders_castPred_zero h hf hf' c
      · exact flagPoint_ne_cylinders_pred_infty h hf hf' c)

/-- The mark `x⁻` of the segment is the point `0` of the cylinder `a`. -/
theorem segmentMarking_point_zero (h : a < b) :
    (D.segmentMarking h).point 0 =
      ⟨⟨_, D.cylinders_castPred_mem_segmentSet h⟩, ((0 : ℂ) : OnePoint ℂ)⟩ :=
  congrFun (Marking.point_ofRestrict _ _ _) 0

/-- The mark `x⁺` of the segment is the point `∞` of the cylinder `b - 1`. -/
theorem segmentMarking_point_one (h : a < b) :
    (D.segmentMarking h).point 1 = ⟨⟨_, D.cylinders_pred_mem_segmentSet h⟩, ∞⟩ :=
  congrFun (Marking.point_ofRestrict _ _ _) 1

/-! ### The segment -/

/-- The tree of spheres of the segment: the restriction of `D` to the components of the segment,
with the marks `segmentMarking`. -/
abbrev segmentTreeCurve (h : a < b) : TreeCurve (Fin 2) :=
  D.restrict (D.segmentSet a b) (D.isConvex_segmentSet h)
    ⟨_, D.cylinders_castPred_mem_segmentSet h⟩ (D.segmentMarking h)

/-- A component between the marks of the segment is a cylinder `k` of `D` with `a ≤ k ≤ b - 1`. -/
private theorem exists_cylinders_eq_of_isBetween_segment (h : a < b) {v : D.segmentSet a b}
    (hv : (serreGraph (segmentTreeCurve h).data).IsBetween
      ((segmentTreeCurve h).marking.point 0).1 v ((segmentTreeCurve h).marking.point 1).1) :
    ∃ k, a.castPred (Fin.ne_last_of_lt h) ≤ k ∧ k ≤ b.pred (Fin.ne_zero_of_lt h) ∧
      D.cylinders k = v := by
  replace hv := (isBetween_serreGraph_restrict_iff (D.isConvex_segmentSet h)).1 hv
  rw [segmentMarking_point_zero, segmentMarking_point_one] at hv
  obtain ⟨k, hk₁, hk₂, -, hk⟩ := D.exists_cylinders_eq_of_isBetween
    ((Fin.castPred_le_pred_iff _ _).2 h) hv
  exact ⟨k, hk₁, hk₂, hk⟩

/-- On a cylinder of the segment, `x⁻` lies in the direction of `0`. -/
theorem pointToward_segmentTreeCurve_zero (h : a < b) (v : D.segmentSet a b)
    (hv : (serreGraph (segmentTreeCurve h).data).IsBetween
      ((segmentTreeCurve h).marking.point 0).1 v ((segmentTreeCurve h).marking.point 1).1) :
    (segmentTreeCurve h).pointToward v 0 = ((0 : ℂ) : OnePoint ℂ) := by
  obtain ⟨k, hk₁, -, hk⟩ := exists_cylinders_eq_of_isBetween_segment h hv
  rw [D.pointToward_restrict (D.isConvex_segmentSet h) ⟨_, D.cylinders_castPred_mem_segmentSet h⟩
    (D.segmentMarking h), segmentMarking_point_zero]
  split_ifs with hva
  · rfl
  have hne : a.castPred (Fin.ne_last_of_lt h) ≠ k := by
    rintro rfl
    exact hva (Subtype.ext hk)
  have hk0 : (0 : Fin (D.length + 1)) ≠ k := by
    rintro rfl
    exact hne (le_antisymm hk₁ (Fin.zero_le _))
  have h0 : (D.marking.point 0).1 ≠ D.cylinders k := by
    rw [← cylinders_zero]
    exact D.cylinders_injective.ne hk0
  -- On the cylinder `k`, the cylinder `a` lies in the direction of the component of `x⁻`.
  rw [← hk, ← TreeCurve.flagPointToward_eq_of_isBetween (D.cylinders_injective.ne (Ne.symm hne))
    (D.isBetween_fst_marking_zero_cylinders_of_le hk₁).symm, ← TreeCurve.pointToward_of_fst_ne h0,
    pointToward_cylinders_zero]

/-- On a cylinder of the segment, `x⁺` lies in the direction of `∞`. -/
theorem pointToward_segmentTreeCurve_one (h : a < b) (v : D.segmentSet a b)
    (hv : (serreGraph (segmentTreeCurve h).data).IsBetween
      ((segmentTreeCurve h).marking.point 0).1 v ((segmentTreeCurve h).marking.point 1).1) :
    (segmentTreeCurve h).pointToward v 1 = ∞ := by
  obtain ⟨k, -, hk₂, hk⟩ := exists_cylinders_eq_of_isBetween_segment h hv
  rw [D.pointToward_restrict (D.isConvex_segmentSet h) ⟨_, D.cylinders_castPred_mem_segmentSet h⟩
    (D.segmentMarking h), segmentMarking_point_one]
  split_ifs with hvb
  · rfl
  have hne : b.pred (Fin.ne_zero_of_lt h) ≠ k := by
    rintro rfl
    exact hvb (Subtype.ext hk)
  have hkl : Fin.last D.length ≠ k := by
    rintro rfl
    exact hne (le_antisymm (Fin.le_last _) hk₂)
  have h1 : (D.marking.point 1).1 ≠ D.cylinders k := by
    rw [← cylinders_last]
    exact D.cylinders_injective.ne hkl
  -- On the cylinder `k`, the cylinder `b - 1` lies in the direction of the component of `x⁺`.
  rw [← hk, ← TreeCurve.flagPointToward_eq_of_isBetween (D.cylinders_injective.ne (Ne.symm hne))
    (D.isBetween_cylinders_fst_marking_one_of_le hk₂), ← TreeCurve.pointToward_of_fst_ne h1,
    pointToward_cylinders_one]

variable (D a b) in
/-- **The segment of a trajectory domain between the punctures `a < b`.** The trajectory domain
whose components are the cylinders `i` of `D` with `a ≤ i < b` and the trees of spheres attached
to them, whose nodes are the nodes of `D` between these components, and whose marks `x⁻` and `x⁺`
are the point `0` of the cylinder `a` and the point `∞` of the cylinder `b - 1`. -/
@[expose] def segment (h : a < b) : TrajectoryDomain where
  toTreeCurve := segmentTreeCurve h
  pointToward_zero_of_isBetween := pointToward_segmentTreeCurve_zero h
  pointToward_one_of_isBetween := pointToward_segmentTreeCurve_one h

/-- The tree of spheres of the segment is the restriction of `D` to the components of the
segment, with the marks `segmentMarking`. -/
theorem toTreeCurve_segment (h : a < b) :
    (D.segment a b h).toTreeCurve =
      D.restrict (D.segmentSet a b) (D.isConvex_segmentSet h)
        ⟨_, D.cylinders_castPred_mem_segmentSet h⟩ (D.segmentMarking h) :=
  (rfl)

/-! ### The map of normalizations -/

variable (D a b) in
/-- **The map of normalizations of the segment** into that of `D`: it sends a point of a
component of the segment to the same point of the same component of `D`. -/
def segmentIncl (h : a < b) : (Σ _ : (D.segment a b h).V, OnePoint ℂ) → Σ _ : D.V, OnePoint ℂ :=
  D.restrictIncl (D.segmentSet a b)

/-- The map of normalizations of the segment is that of the restriction of `D` to the components
of the segment. -/
theorem segmentIncl_def (h : a < b) : D.segmentIncl a b h = D.restrictIncl (D.segmentSet a b) :=
  (rfl)

/-- The map of normalizations of the segment is injective. -/
theorem injective_segmentIncl (h : a < b) : Function.Injective (D.segmentIncl a b h) :=
  D.injective_restrictIncl _

/-- **The image of the segment.** A point of the normalization of `D` comes from the segment
between `a` and `b` exactly when its component is attached to a cylinder `i` with
`a ≤ i < b`. -/
theorem mem_range_segmentIncl_iff (h : a < b) {p : Σ _ : D.V, OnePoint ℂ} :
    p ∈ range (D.segmentIncl a b h) ↔
      (a : ℕ) ≤ D.attachedIndex p.1 ∧ (D.attachedIndex p.1 : ℕ) < b :=
  D.mem_range_restrictIncl_iff

/-- The mark `x⁻` of the segment is the point `0` of the cylinder `a`. -/
theorem marking_point_segment_zero (h : a < b) :
    (D.segment a b h).marking.point 0 =
      ⟨⟨_, D.cylinders_castPred_mem_segmentSet h⟩, ((0 : ℂ) : OnePoint ℂ)⟩ :=
  segmentMarking_point_zero h

/-- The mark `x⁺` of the segment is the point `∞` of the cylinder `b - 1`. -/
theorem marking_point_segment_one (h : a < b) :
    (D.segment a b h).marking.point 1 = ⟨⟨_, D.cylinders_pred_mem_segmentSet h⟩, ∞⟩ :=
  segmentMarking_point_one h

/-- The map of normalizations of the segment keeps the component and the position. -/
@[simp]
theorem segmentIncl_mk (h : a < b) (v : D.segmentSet a b) (z : OnePoint ℂ) :
    D.segmentIncl a b h ⟨v, z⟩ = ⟨v.val, z⟩ :=
  D.restrictIncl_mk v z

/-- The map of normalizations of the segment sends the mark `x⁻` of the segment to the point `0`
of the cylinder `a`. -/
theorem segmentIncl_marking_point_zero (h : a < b) :
    D.segmentIncl a b h ((D.segment a b h).marking.point 0) =
      ⟨D.cylinders (a.castPred (Fin.ne_last_of_lt h)), ((0 : ℂ) : OnePoint ℂ)⟩ := by
  rw [marking_point_segment_zero, segmentIncl_mk]

/-- The map of normalizations of the segment sends the mark `x⁺` of the segment to the point `∞`
of the cylinder `b - 1`. -/
theorem segmentIncl_marking_point_one (h : a < b) :
    D.segmentIncl a b h ((D.segment a b h).marking.point 1) =
      ⟨D.cylinders (b.pred (Fin.ne_zero_of_lt h)), ∞⟩ := by
  rw [marking_point_segment_one, segmentIncl_mk]

/-! ### The cylinders of the segment -/

/-- Distances in the dual tree of the segment are those of `D`. -/
theorem dist_segment (h : a < b) (v w : D.segmentSet a b) :
    (serreGraph (D.segment a b h).data).dist v w = (serreGraph D.data).dist v.val w.val :=
  dist_serreGraph_restrict (D.isConvex_segmentSet h) v w

/-- Betweenness in the dual tree of the segment is that of `D`. -/
theorem isBetween_segment_iff (h : a < b) {u v w : D.segmentSet a b} :
    (serreGraph (D.segment a b h).data).IsBetween u v w ↔
      (serreGraph D.data).IsBetween u.val v.val w.val :=
  isBetween_serreGraph_restrict_iff (D.isConvex_segmentSet h)

/-- **The number of nodes between the cylinders of the segment.** The segment between `a` and
`b` has `b - a` cylinders, so `b - a - 1` nodes between them. -/
theorem length_segment (h : a < b) : (D.segment a b h).length = b - a - 1 := by
  have := Fin.lt_def.1 h
  rw [length_def, marking_point_segment_zero, marking_point_segment_one, dist_segment,
    D.dist_cylinders_of_le ((Fin.castPred_le_pred_iff _ _).2 h), Fin.coe_castPred, Fin.val_pred]
  lia

/-- The cylinder `j` of the segment between `a` and `b` has index `a + j < D.length + 1`. -/
theorem val_add_lt_of_lt_length_segment (h : a < b) {j : ℕ}
    (hj : j < (D.segment a b h).length + 1) :
    (a : ℕ) + j < D.length + 1 := by
  have := b.isLt
  rw [length_segment] at hj
  lia

/-- **The cylinders of the segment.** The cylinder `j` of the segment between `a` and `b` is the
cylinder `a + j` of `D`. -/
theorem cylinders_segment (h : a < b) (j : Fin ((D.segment a b h).length + 1)) :
    ((D.segment a b h).cylinders j).val =
      D.cylinders ⟨a + j, D.val_add_lt_of_lt_length_segment h j.isLt⟩ := by
  have hb := (isBetween_segment_iff h).1 ((D.segment a b h).isBetween_cylinders j)
  have hd := (dist_segment h _ _).symm.trans ((D.segment a b h).dist_cylinders j)
  rw [marking_point_segment_zero, marking_point_segment_one] at hb
  rw [marking_point_segment_zero] at hd
  obtain ⟨k, -, -, hk, hkv⟩ :=
    D.exists_cylinders_eq_of_isBetween ((Fin.castPred_le_pred_iff _ _).2 h) hb
  rw [← hkv]
  congr 1
  rw [Fin.ext_iff, hk, hd, Fin.coe_castPred]

end TrajectoryDomain

end SymplecticGeometry.Floer

end
