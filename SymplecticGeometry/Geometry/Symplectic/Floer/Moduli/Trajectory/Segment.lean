/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Restrict
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Iso
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Restrict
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

An isomorphism `e : D ≅ D'` of trajectory domains carries the segment of `D` between `a` and `b`
onto the segment of `D'` between the punctures `a'` and `b'` with the same indices, since it
keeps the index of the cylinder to which each component is attached
(`SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex_vertexEquiv`), and it carries the marks
of the one segment to those of the other, since it keeps the cylinders in order and fixes their
points `0` and `∞`. So it restricts to an isomorphism of the segments, through the restriction of
isomorphisms of nodal curves to a set of components
(`TauCeti.NodalGluing.Iso.restrict`).

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.segmentSet`: the components of the segment.
* `SymplecticGeometry.Floer.TrajectoryDomain.segmentMarking`: its marks `x⁻` and `x⁺`.
* `SymplecticGeometry.Floer.TrajectoryDomain.segmentTreeCurve`: its tree of spheres, the
  restriction of `D` to these components with these marks.
* `SymplecticGeometry.Floer.TrajectoryDomain.segment`: the segment between two punctures.
* `SymplecticGeometry.Floer.TrajectoryDomain.segmentIncl`: the map of its normalization into
  that of `D`, the identity on each component.
* `SymplecticGeometry.Floer.TrajectoryDomain.segmentIso`: the restriction of an isomorphism
  `e : D ≅ D'` of trajectory domains to the segments of `D` and `D'` between punctures with the
  same indices.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.isConvex_segmentSet`: the components of the segment
  form a convex set of the dual tree.
* `SymplecticGeometry.Floer.TrajectoryDomain.length_segment`: the segment has `b - a` cylinders.
* `SymplecticGeometry.Floer.TrajectoryDomain.isBetween_segment_iff`,
  `SymplecticGeometry.Floer.TrajectoryDomain.dist_segment`: betweenness and distances in the dual
  tree of the segment are those of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_segment`: its cylinder `j` is the cylinder
  `a + j` of `D`, and `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_segment_sub`: its
  cylinder `i - a` is the cylinder `i` of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.val_breakNode_segment`: the node of its break `j` is
  the node of the break `a + j` of `D`, and
  `SymplecticGeometry.Floer.TrajectoryDomain.mem_range_breakNode_segment_iff`: its breaks are the
  breaks of `D` among its nodes.
* `SymplecticGeometry.Floer.TrajectoryDomain.exists_segmentIncl_marking_point_eq_specialPoint`:
  its marks sit at special points of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.mk_segmentIncl_mem_punctured`: the map of
  normalizations sends the punctured domain of the segment into that of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.mk_segmentIncl_eq_mk_segmentIncl_iff`: two points
  of the normalization of the segment are glued in `D` exactly when they are glued in the
  segment; `SymplecticGeometry.Floer.TrajectoryDomain.isOpen_setOf_mk_segmentIncl_mem_punctured`:
  the points over the punctured domain of `D` form an open set.
* `SymplecticGeometry.Floer.TrajectoryDomain.injective_segmentIncl`,
  `SymplecticGeometry.Floer.TrajectoryDomain.mem_range_segmentIncl_iff`: the map of
  normalizations is injective, with image the points on components of the segment.
* `SymplecticGeometry.Floer.TrajectoryDomain.segmentMap`: a map on the punctured domain of `D`,
  read on the normalization of the segment through `segmentIncl`
  (`SymplecticGeometry.Floer.TrajectoryDomain.normalizationMap`), with its values on the
  cylinders and the spheres of the segment (`segmentMap_cylinders`, `segmentMap_of_notMem_range`).
* `SymplecticGeometry.Floer.TrajectoryDomain.segmentIncl_segmentIso_apply`: the restriction of
  an isomorphism to a segment agrees with the isomorphism through the maps of normalizations;
  `SymplecticGeometry.Floer.TrajectoryDomain.segmentIso_refl`,
  `SymplecticGeometry.Floer.TrajectoryDomain.segmentIso_symm` and
  `SymplecticGeometry.Floer.TrajectoryDomain.segmentIso_trans`: restriction to a segment
  respects identities, inverses and composites.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the domains of Floer trajectories.
* J.-P. Serre, *Trees*, Chapter I, §2.2, for subtrees.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint Manifold

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-! ### The components attached to the cylinders from `a` to `b - 1` -/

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
    have hmem := forall_fst_flagPoint_mem_iff.2 ⟨hf, hf'⟩ (!c)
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
    have hmem := forall_fst_flagPoint_mem_iff.2 ⟨hf, hf'⟩ (!c)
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

/-- The map of normalizations of the segment sends every point to a component of the segment. -/
theorem fst_segmentIncl_mem_segmentSet (h : a < b) (z : Σ _ : (D.segment a b h).V, OnePoint ℂ) :
    (D.segmentIncl a b h z).1 ∈ D.segmentSet a b :=
  mem_segmentSet_iff.2 ((mem_range_segmentIncl_iff h).1 (mem_range_self z))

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

/-- The map of normalizations of the segment sends a point to the component of `D` that its
component of the segment is. -/
@[simp]
theorem fst_segmentIncl (h : a < b) (w : Σ _ : (D.segment a b h).V, OnePoint ℂ) :
    (D.segmentIncl a b h w).1 = w.1.val :=
  congrArg Sigma.fst (D.segmentIncl_mk h w.1 w.2)

/-- The map of normalizations of the segment keeps the position of a point. -/
@[simp]
theorem snd_segmentIncl (h : a < b) (w : Σ _ : (D.segment a b h).V, OnePoint ℂ) :
    (D.segmentIncl a b h w).2 = w.2 :=
  congrArg Sigma.snd (D.segmentIncl_mk h w.1 w.2)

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

/-- **The marks of the segment sit at special points of `D`.** The mark `x⁻` of the segment is the
point `0` of the cylinder `a` and the mark `x⁺` the point `∞` of the cylinder `b - 1`, both
special points of `D`. -/
theorem exists_segmentIncl_marking_point_eq_specialPoint (h : a < b) (l : Fin 2) :
    ∃ q, D.segmentIncl a b h ((D.segment a b h).marking.point l) =
      D.marking.specialPoint q := by
  fin_cases l
  · have h0 := D.zero_mem_specialPoints_cylinders (a.castPred (Fin.ne_last_of_lt h))
    rw [Marking.specialPoints_eq_preimage_range] at h0
    obtain ⟨q, hq⟩ := h0
    exact ⟨q, (segmentIncl_marking_point_zero h).trans hq.symm⟩
  · have h1 := D.infty_mem_specialPoints_cylinders (b.pred (Fin.ne_zero_of_lt h))
    rw [Marking.specialPoints_eq_preimage_range] at h1
    obtain ⟨q, hq⟩ := h1
    exact ⟨q, (segmentIncl_marking_point_one h).trans hq.symm⟩

/-! ### Maps on the normalization of the segment -/

section segmentMap

variable {Y : Type*}

variable (D a b) in
/-- **A map on the punctured domain, on the normalization of the segment** between `a` and `b`:
`D.normalizationMap u c` after `segmentIncl`. At a point that `segmentIncl` sends into the
punctured domain of `D` it is `u` there, and at the other points it is `c`. -/
def segmentMap (h : a < b) (u : D.punctured → Y) (c : Y) :
    (Σ _ : (D.segment a b h).V, OnePoint ℂ) → Y :=
  D.normalizationMap u c ∘ D.segmentIncl a b h

theorem segmentMap_def (h : a < b) (u : D.punctured → Y) (c : Y) :
    D.segmentMap a b h u c = D.normalizationMap u c ∘ D.segmentIncl a b h :=
  (rfl)

/-- At a point whose image under `segmentIncl` lies in the punctured domain, the map on the
normalization of the segment takes the value of `u` there. -/
theorem segmentMap_of_mem (h : a < b) (u : D.punctured → Y) (c : Y)
    {z : Σ _ : (D.segment a b h).V, OnePoint ℂ}
    (hz : Quotient.mk _ (D.segmentIncl a b h z) ∈ D.punctured) :
    D.segmentMap a b h u c z = u ⟨_, hz⟩ := by
  rw [segmentMap_def, Function.comp_apply, normalizationMap_of_mem]

/-- At a point whose image under `segmentIncl` lies outside the punctured domain, the map on the
normalization of the segment takes the value `c`. -/
theorem segmentMap_of_notMem (h : a < b) (u : D.punctured → Y) (c : Y)
    {z : Σ _ : (D.segment a b h).V, OnePoint ℂ}
    (hz : Quotient.mk _ (D.segmentIncl a b h z) ∉ D.punctured) :
    D.segmentMap a b h u c z = c := by
  rw [segmentMap_def, Function.comp_apply, normalizationMap_of_notMem _ _ _ hz]

/-- On the cylinder `i` of `D`, for `a ≤ i < b`, the map on the normalization of the segment at
the point `Complex.cylinderExp (s, t)` is `u` at the point with coordinates `(s, t)`. -/
theorem segmentMap_cylinders (h : a < b) (u : D.punctured → Y) (c : Y) {i : Fin (D.length + 1)}
    (hi : D.cylinders i ∈ D.segmentSet a b) (p : ℝ × ℝ) :
    D.segmentMap a b h u c ⟨⟨D.cylinders i, hi⟩,
        ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ =
      u (D.cylinderPoint i p) := by
  rw [segmentMap_def, Function.comp_apply]
  exact normalizationMap_eq_of_mk_eq _ u c (by rw [segmentIncl_mk, coe_cylinderPoint])

/-- On a component `v` of the segment that is not a cylinder, the map on the normalization of the
segment at `z` is `u` at the point `z` of `v`. -/
theorem segmentMap_of_notMem_range (h : a < b) (u : D.punctured → Y) (c : Y)
    {v : D.segmentSet a b} (hv : v.val ∉ range D.cylinders) (z : OnePoint ℂ) :
    D.segmentMap a b h u c ⟨v, z⟩ = u (D.spherePoint hv z) := by
  rw [segmentMap_def, Function.comp_apply]
  exact normalizationMap_eq_of_mk_eq _ u c (by rw [segmentIncl_mk, coe_spherePoint])

end segmentMap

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
@[simp]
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
@[simp]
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

/-- **The cylinder `i - a` of the segment** between `a` and `b` is the cylinder `i` of `D`, for
`a ≤ i < b`. -/
theorem cylinders_segment_sub (h : a < b) {i : Fin (D.length + 1)}
    (hi : (a : ℕ) ≤ i ∧ (i : ℕ) < b) :
    ((D.segment a b h).cylinders ⟨i - a, by rw [length_segment]; lia⟩).val = D.cylinders i := by
  rw [cylinders_segment]
  congr 1
  ext
  simp only
  lia

/-- The break `j` of the segment between `a` and `b` has index `a + j < D.length`. -/
theorem val_add_lt_length_of_lt_length_segment (h : a < b) {j : ℕ}
    (hj : j < (D.segment a b h).length) : (a : ℕ) + j < D.length := by
  have := b.isLt
  rw [length_segment] at hj
  lia

/-- **The breaks of the segment.** The node of the break `j` of the segment between `a` and `b`
is, in `D`, the node of the break `a + j`. -/
@[simp]
theorem val_breakNode_segment (h : a < b) (j : Fin (D.segment a b h).length) :
    ((D.segment a b h).breakNode j).val =
      D.breakNode ⟨a + j, D.val_add_lt_length_of_lt_length_segment h j.isLt⟩ := by
  -- The branch of the break `j` of the segment, read in `D` (`serreGraphRestrictHom`); the
  -- Serre graph of the segment is that of the restriction (`toTreeCurve_segment`, by `rfl`).
  set e := (serreGraphRestrictHom D.data (D.segmentSet a b)).mapE
    ((D.segment a b h).breakBranch j) with he
  have hs : (serreGraph D.data).src e =
      D.cylinders (⟨a + j, D.val_add_lt_length_of_lt_length_segment h j.isLt⟩ : Fin _).castSucc :=
    ((serreGraphRestrictHom D.data _).map_src _).trans <|
      (serreGraphRestrictHom_mapV _ _ _).trans <|
      (congrArg Subtype.val ((D.segment a b h).src_breakBranch j)).trans
        (cylinders_segment h _)
  have ht : (serreGraph D.data).tgt e =
      D.cylinders (⟨a + j, D.val_add_lt_length_of_lt_length_segment h j.isLt⟩ : Fin _).succ := by
    refine ((serreGraphRestrictHom D.data _).map_tgt (e := _)).trans <|
      (serreGraphRestrictHom_mapV _ _ _).trans <|
      (congrArg Subtype.val ((D.segment a b h).tgt_breakBranch j)).trans
        ((cylinders_segment h _).trans (congrArg D.cylinders (Fin.ext ?_)))
    simp only [Fin.val_succ]
    lia
  rw [breakNode_def, breakNode_def, ← D.eq_breakBranch_of_src_tgt hs ht, he]
  exact congrArg Prod.fst (serreGraphRestrictHom_mapE _ _ _).symm

/-- A node of the segment between `a` and `b` is the node of a break of the segment exactly when
it is, in `D`, the node of a break of `D`. -/
theorem mem_range_breakNode_segment_iff (h : a < b) {f : (D.segment a b h).Flag} :
    f ∈ range (D.segment a b h).breakNode ↔ f.val ∈ range D.breakNode := by
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨_, (val_breakNode_segment h j).symm.trans (congrArg _ hj)⟩, ?_⟩
  rintro ⟨l, hl⟩
  have hS (c : Bool) : (flagPoint D.data (f.val, c)).1 ∈ D.segmentSet a b :=
    forall_fst_flagPoint_mem_iff.2 f.property c
  -- The ends of the break `l` are the cylinders `l` and `l + 1`, both in the segment.
  have h1 := hS (D.breakBranch l).2
  have h2 := hS (!(D.breakBranch l).2)
  rw [← hl, breakNode_def, ← serreGraph_src, src_breakBranch, cylinders_mem_segmentSet_iff,
    Fin.val_castSucc] at h1
  rw [← hl, breakNode_def, ← serreGraph_tgt, tgt_breakBranch, cylinders_mem_segmentSet_iff,
    Fin.val_succ] at h2
  have hj : (l : ℕ) - a < (D.segment a b h).length := by
    rw [length_segment]
    lia
  refine ⟨⟨l - a, hj⟩, Subtype.ext ?_⟩
  rw [val_breakNode_segment, ← hl]
  congr 1
  ext
  simp only
  lia

/-- A point of the normalization of the segment whose class lies in the punctured domain of the
segment is sent by `segmentIncl` to a point whose class lies in the punctured domain of `D`. -/
theorem mk_segmentIncl_mem_punctured (h : a < b) {z : Σ _ : (D.segment a b h).V, OnePoint ℂ}
    (hz : Quotient.mk _ z ∈ (D.segment a b h).punctured) :
    Quotient.mk _ (D.segmentIncl a b h z) ∈ D.punctured := by
  obtain ⟨v, w⟩ := z
  rw [mk_mem_punctured_iff] at hz ⊢
  -- The components of the segment are the elements of `segmentSet`, which `segmentIncl_mk` takes.
  rw [show D.segmentIncl a b h ⟨v, w⟩ = ⟨v.val, w⟩ from segmentIncl_mk h v w]
  intro i
  -- If the component of `z` is the cylinder `i` of `D`, it is the cylinder `i - a` of the segment.
  have key : v.val = D.cylinders i → ∃ j, v = (D.segment a b h).cylinders j := fun hv ↦ by
    have hi := cylinders_mem_segmentSet_iff.mp (hv ▸ v.property)
    exact ⟨_, Subtype.ext ((cylinders_segment_sub h hi).trans hv.symm).symm⟩
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩ <;>
  · obtain ⟨hv, hw⟩ := Sigma.mk.inj_iff.mp he
    obtain ⟨j, rfl⟩ := key hv
    cases heq_iff_eq.mp hw
    first
      | exact (hz j).1 rfl
      | exact (hz j).2 rfl

/-- **A point of a segment that is not a flag point is none in the domain either**, when its class
lies in the punctured domain of `D`. A node of `D` through such a point joins two components
attached to cylinders of the same index (`attachedIndex_flagPoint_not`), so both lie in the
segment, and the node is a node of the segment. -/
theorem segmentIncl_notMem_flagPointSet (h : a < b) {z : Σ _ : (D.segment a b h).V, OnePoint ℂ}
    (hz : z ∉ flagPointSet (D.segment a b h).data)
    (hp : Quotient.mk _ (D.segmentIncl a b h z) ∈ D.punctured) :
    D.segmentIncl a b h z ∉ flagPointSet D.data := by
  intro hmem
  rw [flagPointSet_eq_range] at hmem
  obtain ⟨p, hpz⟩ := hmem
  have hS (c : Bool) : (flagPoint D.data (p.1, c)).1 ∈ D.segmentSet a b := by
    have hz' : (flagPoint D.data p).1 ∈ D.segmentSet a b :=
      hpz ▸ fst_segmentIncl_mem_segmentSet h z
    rcases Bool.eq_or_eq_not c p.2 with rfl | rfl
    · exact hz'
    · rw [← hpz] at hp
      rw [mem_segmentSet_iff, D.attachedIndex_flagPoint_not hp]
      exact hz'
  -- The data of the segment is the restriction of that of `D` (`toTreeCurve_segment`, by `rfl`).
  refine hz ((mem_flagPointSet_restrict_iff (d := D.data) (S := D.segmentSet a b)).2
    ⟨p, forall_fst_flagPoint_mem_iff.1 hS, ?_⟩)
  rw [hpz, segmentIncl_def, D.restrictIncl_def]


/-- **The gluing of a segment is that of the domain.** Two points of the normalization of the
segment between `a` and `b` have the same class in the glued curve of the domain exactly when
they have the same class in the glued curve of the segment. -/
theorem mk_segmentIncl_eq_mk_segmentIncl_iff (h : a < b)
    {z z' : Σ _ : (D.segment a b h).V, OnePoint ℂ} :
    Quotient.mk (gluedRelSetoid D.data) (D.segmentIncl a b h z) =
        Quotient.mk _ (D.segmentIncl a b h z') ↔
      Quotient.mk (gluedRelSetoid (D.segment a b h).data) z = Quotient.mk _ z' := by
  rw [segmentIncl_def]
  -- the tree of the segment is the restriction of `D` (`toTreeCurve_segment`, which holds by
  -- `rfl`); `z` and `z'` are typed by its components, so no rewrite along it is type-correct
  exact D.mk_restrictIncl_eq_mk_restrictIncl_iff (D.isConvex_segmentSet h)
    ⟨_, D.cylinders_castPred_mem_segmentSet h⟩ (D.segmentMarking h)

/-- The map of normalizations of a segment is continuous. -/
theorem continuous_segmentIncl (h : a < b) : Continuous (D.segmentIncl a b h) := by
  rw [segmentIncl_def]
  exact D.continuous_restrictIncl _

/-- The points of the normalization of a segment whose classes lie in the punctured domain form
an open set. -/
theorem isOpen_setOf_mk_segmentIncl_mem_punctured (h : a < b) :
    IsOpen {z : Σ _ : (D.segment a b h).V, OnePoint ℂ |
      Quotient.mk (gluedRelSetoid D.data) (D.segmentIncl a b h z) ∈ D.punctured} :=
  D.punctured.isOpen.preimage (continuous_quotient_mk'.comp (continuous_segmentIncl h))

/-! ### The restriction of an isomorphism to a segment -/

variable {D' D'' : TrajectoryDomain}

/-- **An isomorphism keeps the segments.** An isomorphism `e` of trajectory domains carries a
component `v` into the segment of `D'` between the punctures `a'` and `b'` exactly when `v` is
attached to a cylinder `i` of `D` with `a' ≤ i < b'`: it keeps the index of the cylinder to which
a component is attached (`attachedIndex_vertexEquiv`). -/
@[simp]
theorem vertexEquiv_mem_segmentSet_iff (e : D.toTreeCurve.Iso D'.toTreeCurve)
    {a' b' : Fin (D'.length + 2)} {v : D.V} :
    e.toIso.vertexEquiv v ∈ D'.segmentSet a' b' ↔
      (a' : ℕ) ≤ D.attachedIndex v ∧ (D.attachedIndex v : ℕ) < b' := by
  rw [mem_segmentSet_iff, attachedIndex_vertexEquiv, val_cylinderIndexEquiv_apply]

/-- The isomorphism of nodal curves of `e`, restricted to the segments between `a` and `b` and
between `a'` and `b'` (`TauCeti.NodalGluing.Iso.restrict`). A step of `segmentIso`. -/
private def segmentNodalIso (e : D.toTreeCurve.Iso D'.toTreeCurve) (h : a < b)
    {a' b' : Fin (D'.length + 2)} (h' : a' < b') (ha : (a' : ℕ) = a) (hb : (b' : ℕ) = b) :
    NodalGluing.Iso 𝓘(ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) (D.segment a b h).data
      (D'.segment a' b' h').data :=
  e.toIso.restrict (D.segmentSet a b) (D'.segmentSet a' b') fun _ ↦ by
    rw [vertexEquiv_mem_segmentSet_iff, ha, hb, mem_segmentSet_iff]

/-- `segmentNodalIso` agrees with `e` through the maps of normalizations of the segments. -/
private theorem segmentIncl_segmentNodalIso_apply (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (h : a < b) {a' b' : Fin (D'.length + 2)} (h' : a' < b') (ha : (a' : ℕ) = a)
    (hb : (b' : ℕ) = b) (x : Σ _ : (D.segment a b h).V, OnePoint ℂ) :
    D'.segmentIncl a' b' h' (segmentNodalIso e h h' ha hb x) = e (D.segmentIncl a b h x) := by
  rw [segmentIncl_def, segmentIncl_def, TreeCurve.restrictIncl_def, TreeCurve.restrictIncl_def]
  -- `segmentNodalIso e h h' ha hb` is `e.toIso.restrict _ _ _` with its source and target read
  -- as the data of the segments, which are the restricted data by definition
  -- (`toTreeCurve_segment`); `rw` does not see the restriction through that reading, so the
  -- lemma is applied as a term.
  exact e.toIso.sigmaMap_restrict_apply _ _ _ x

variable (a b) in
/-- **The restriction of an isomorphism of trajectory domains to a segment.** An isomorphism
`e : D ≅ D'` carries the segment of `D` between the punctures `a < b` onto the segment of `D'`
between the punctures `a' < b'` of the same indices (`vertexEquiv_mem_segmentSet_iff`), and its
marks `x⁻` and `x⁺`, the point `0` of the cylinder `a` and the point `∞` of the cylinder `b - 1`,
to those of the segment of `D'`, since it keeps the cylinders in order and fixes their points `0`
and `∞`. So it restricts to an isomorphism of the trees of spheres of the two segments. Such
punctures of `D'` exist, since `D` and `D'` have the same length (`length_eq_of_iso`). -/
def segmentIso (e : D.toTreeCurve.Iso D'.toTreeCurve) (h : a < b) (a' b' : Fin (D'.length + 2))
    (h' : a' < b') (ha : (a' : ℕ) = a) (hb : (b' : ℕ) = b) :
    (D.segment a b h).toTreeCurve.Iso (D'.segment a' b' h').toTreeCurve :=
  TreeCurve.Iso.mk' (segmentNodalIso e h h' ha hb) <| Fin.forall_fin_two.2
    ⟨D'.injective_segmentIncl h' <| by
      simp [segmentIncl_segmentNodalIso_apply, segmentIncl_marking_point_zero,
        ← AuxiliaryIso.coe_toIso, ← NodalGluing.Iso.mk_componentDiffeomorph_apply,
        componentDiffeomorph_cylinders_zero, vertexEquiv_cylinders,
        D'.cylinders_injective.eq_iff, Fin.ext_iff, ha],
    D'.injective_segmentIncl h' <| by
      simp [segmentIncl_segmentNodalIso_apply, segmentIncl_marking_point_one,
        ← AuxiliaryIso.coe_toIso, ← NodalGluing.Iso.mk_componentDiffeomorph_apply,
        componentDiffeomorph_cylinders_infty, vertexEquiv_cylinders,
        D'.cylinders_injective.eq_iff, Fin.ext_iff, hb]⟩

/-- **The restriction of an isomorphism to a segment agrees with the isomorphism**, through the
maps of normalizations of the two segments. -/
@[simp]
theorem segmentIncl_segmentIso_apply (e : D.toTreeCurve.Iso D'.toTreeCurve) (h : a < b)
    {a' b' : Fin (D'.length + 2)} (h' : a' < b') (ha : (a' : ℕ) = a) (hb : (b' : ℕ) = b)
    (x : Σ _ : (D.segment a b h).V, OnePoint ℂ) :
    D'.segmentIncl a' b' h' (segmentIso a b e h a' b' h' ha hb x) = e (D.segmentIncl a b h x) := by
  rw [segmentIso, TreeCurve.Iso.coe_mk', segmentIncl_segmentNodalIso_apply]

/-- The restriction of an isomorphism to a segment carries a component of the segment to its image
under the isomorphism. -/
@[simp]
theorem coe_vertexEquiv_segmentIso_apply (e : D.toTreeCurve.Iso D'.toTreeCurve) (h : a < b)
    {a' b' : Fin (D'.length + 2)} (h' : a' < b') (ha : (a' : ℕ) = a) (hb : (b' : ℕ) = b)
    (v : (D.segment a b h).V) :
    Subtype.val ((segmentIso a b e h a' b' h' ha hb).toIso.vertexEquiv v) =
      e.toIso.vertexEquiv v.val := by
  rw [segmentIso, TreeCurve.Iso.toIso_mk']
  exact e.toIso.coe_vertexEquiv_restrict_apply _ _ _ v

variable (D) in
/-- **The restriction of the identity to a segment is the identity.** -/
@[simp]
theorem segmentIso_refl (h : a < b) :
    segmentIso a b (AuxiliaryIso.refl _ _ D.toTreeCurve.markingSumEmpty) h a b h rfl rfl =
      AuxiliaryIso.refl _ _ _ :=
  AuxiliaryIso.ext fun x ↦ D.injective_segmentIncl h (by simp)

/-- **The restriction of a composite to a segment is the composite of the restrictions.** -/
theorem segmentIso_trans (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (e' : D'.toTreeCurve.Iso D''.toTreeCurve) (h : a < b) {a' b' : Fin (D'.length + 2)}
    (h' : a' < b') (ha : (a' : ℕ) = a) (hb : (b' : ℕ) = b) {a'' b'' : Fin (D''.length + 2)}
    (h'' : a'' < b'') (ha' : (a'' : ℕ) = a') (hb' : (b'' : ℕ) = b') :
    segmentIso a b (e.trans e') h a'' b'' h'' (ha'.trans ha) (hb'.trans hb) =
      (segmentIso a b e h a' b' h' ha hb).trans (segmentIso a' b' e' h' a'' b'' h'' ha' hb') :=
  AuxiliaryIso.ext fun x ↦ D''.injective_segmentIncl h'' (by simp)

/-- **The restriction of an inverse to a segment is the inverse of the restriction.** -/
@[simp]
theorem segmentIso_symm (e : D.toTreeCurve.Iso D'.toTreeCurve) (h : a < b)
    {a' b' : Fin (D'.length + 2)} (h' : a' < b') (ha : (a : ℕ) = a') (hb : (b : ℕ) = b') :
    segmentIso a' b' e.symm h' a b h ha hb = (segmentIso a b e h a' b' h' ha.symm hb.symm).symm :=
  AuxiliaryIso.ext fun y ↦ EquivLike.injective (segmentIso a b e h a' b' h' ha.symm hb.symm) <|
    D'.injective_segmentIncl h' (by simp)

end TrajectoryDomain

end SymplecticGeometry.Floer

end
