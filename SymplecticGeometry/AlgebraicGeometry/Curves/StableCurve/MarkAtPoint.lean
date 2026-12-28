/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.CrossRatios

/-!
# A new mark at a point of a tree of spheres that is not special

For a tree of spheres `C : TreeCurve L`, a component `v` and a point `z` of its sphere that is
neither a node point nor a mark, `C.markAt v z hz : TreeCurve (Option L)` is the tree of spheres
with the components, nodes and gluing data of `C`, the mark `some l` at the mark `l` of `C`, and
the new mark `none` at `z` on `v`. Its marks are Tau Ceti's marks extended by the library's
`TauCeti.NodalGluing.Marking.optionElim`, and the tree is
`SymplecticGeometry.StableCurve.TreeCurve.withMarking` of these marks. The new mark adds `z` to
the special points of `v` and changes no other special points, so the tree stays stable
(`SymplecticGeometry.StableCurve.TreeCurve.IsStable.markAt`). The projections of the old marks
onto the components do not change, so neither do their cross ratios; the projection of the new
mark onto `v` is `z`, and onto another component `w` it is the flag point on `w` toward `v`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.markAt`: a tree of spheres with a new mark at a point
  that is not special.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.specialPoints_markAt`: the special points of the tree
  with the new mark.
* `SymplecticGeometry.StableCurve.TreeCurve.IsStable.markAt`: a new mark at a point that is not
  special keeps a tree of spheres stable.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_markAt_some`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_markAt_none_self`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_markAt_none_of_ne`: the projections of the
  marks of the tree with the new mark onto its components.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_markAt_eq_iff_congr`: moving the new mark
  within `v`, off the special points, changes no comparison between the projections of the marks.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_markAt_some`: the new mark keeps the cross
  ratios of the old marks.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

universe u

variable {L : Type u} (C : TreeCurve L) (v : C.V) (z : OnePoint ℂ)
  (hz : z ∉ C.marking.specialPoints v)

/-- **A new mark at a point that is not special.** The tree of spheres with the components, nodes
and gluing data of `C`, the mark `some l` at the mark `l` of `C`, and the mark `none` at the point
`z` of the component `v`, which is neither a node point nor a mark of `C`. It is reducible so that
its components and nodes are seen to be those of `C`, also by instances. -/
abbrev markAt : TreeCurve (Option L) :=
  C.withMarking (C.marking.optionElim v z hz)

/-- The new mark `none` is at the point `z` of the component `v`. -/
theorem marking_point_markAt_none : (C.markAt v z hz).marking.point none = ⟨v, z⟩ := by
  rw [marking_withMarking, Marking.point_optionElim_none]

/-- The mark `some l` is at the mark `l` of `C`. -/
theorem marking_point_markAt_some (l : L) :
    (C.markAt v z hz).marking.point (some l) = C.marking.point l := by
  rw [marking_withMarking, Marking.point_optionElim_some]

/-- The flag points of the tree with the new mark are those of `C`. -/
theorem specialPoint_inl_markAt (e : C.Flag × Bool) :
    (C.markAt v z hz).marking.specialPoint (.inl e) = C.marking.specialPoint (.inl e) :=
  (Marking.specialPoint_inl _ e).trans (Marking.specialPoint_inl _ e).symm

/-- The special points of a component of the tree with the new mark are those in `C`, with `z`
added when the component is `v`. -/
theorem specialPoints_markAt (w : C.V) :
    (C.markAt v z hz).marking.specialPoints w =
      C.marking.specialPoints w ∪ Sigma.mk (β := fun _ ↦ OnePoint ℂ) w ⁻¹' {⟨v, z⟩} := by
  rw [marking_withMarking, Marking.specialPoints_optionElim]

/-- On the component `v`, the new mark adds `z` to the special points. -/
theorem specialPoints_markAt_self :
    (C.markAt v z hz).marking.specialPoints v = insert z (C.marking.specialPoints v) := by
  rw [marking_withMarking, Marking.specialPoints_optionElim_self]

/-- On a component other than `v`, the new mark does not change the special points. -/
theorem specialPoints_markAt_of_ne {w : C.V} (hw : w ≠ v) :
    (C.markAt v z hz).marking.specialPoints w = C.marking.specialPoints w := by
  rw [marking_withMarking, Marking.specialPoints_optionElim_of_ne _ _ _ _ hw]

variable {C} in
/-- **A new mark at a point that is not special keeps a tree of spheres stable.** -/
theorem IsStable.markAt [Fintype L] (hC : C.IsStable) : (C.markAt v z hz).IsStable := by
  rw [isStable_iff_forall_two_lt_encard] at hC ⊢
  intro w
  by_cases hw : w = v
  · rw [hw, specialPoints_markAt_self, encard_insert_of_notMem hz]
    exact (hC v).trans_le le_self_add
  · rw [specialPoints_markAt_of_ne C v z hz hw]
    exact hC w

/-! ### Projections and cross ratios -/

section PointToward

/-- **The new mark keeps the projections of the old marks.** The projection of the mark `some l`
onto a component of the tree with the new mark is the projection of the mark `l` of `C`. -/
@[simp]
theorem pointToward_markAt_some (w : C.V) (l : L) :
    (C.markAt v z hz).pointToward w (some l) = C.pointToward w l :=
  pointToward_withMarking_of_point_eq C (C.marking_point_markAt_some v z hz l) w

/-- The projection of the new mark onto the component `v` that carries it is its position `z`. -/
@[simp]
theorem pointToward_markAt_none_self : (C.markAt v z hz).pointToward v none = z := by
  have h := C.marking_point_markAt_none v z hz
  rw [pointToward_of_fst_eq (by rw [h]), h]

/-- The projection of the new mark onto a component `w ≠ v` is the flag point on `w` toward
the component `v` that carries it. -/
theorem pointToward_markAt_none_of_ne {w : C.V} (hw : w ≠ v) :
    (C.markAt v z hz).pointToward w none = C.flagPointToward w v := by
  have h := C.marking_point_markAt_none v z hz
  rw [pointToward_of_fst_ne (by rw [h]; exact hw.symm), h, flagPointToward_withMarking]

/-- The projection of the new mark onto any component `w` is the projection onto `w` of the point
`z` of `v` in the glued curve of `C`. -/
theorem pointToward_markAt_none (w : C.V) :
    (C.markAt v z hz).pointToward w none = C.pointTowardPoint w (Quotient.mk _ ⟨v, z⟩) := by
  obtain rfl | hw := eq_or_ne w v
  · rw [pointToward_markAt_none_self, pointTowardPoint_mk_self]
  · rw [pointToward_markAt_none_of_ne C v z hz hw, pointTowardPoint_mk_of_ne C hw.symm]

/-- Two projections of marks of the tree with a new mark on `v` onto a component agree for one
position of the new mark exactly when they agree for another: the new mark projects onto `v`
to its position, which no old mark projects to, and onto every other component to the flag
point toward `v`. -/
theorem pointToward_markAt_eq_iff_congr {z' : OnePoint ℂ} (hz' : z' ∉ C.marking.specialPoints v)
    (w : C.V) (a b : Option L) :
    (C.markAt v z hz).pointToward w a = (C.markAt v z hz).pointToward w b ↔
      (C.markAt v z' hz').pointToward w a = (C.markAt v z' hz').pointToward w b := by
  by_cases hw : w = v
  · subst hw
    rcases a with _ | a <;> rcases b with _ | b <;>
      simp only [pointToward_markAt_some, pointToward_markAt_none_self]
    · exact iff_of_false (fun h ↦ hz (h ▸ C.pointToward_mem_specialPoints w b))
        (fun h ↦ hz' (h ▸ C.pointToward_mem_specialPoints w b))
    · exact iff_of_false (fun h ↦ hz (h ▸ C.pointToward_mem_specialPoints w a))
        (fun h ↦ hz' (h ▸ C.pointToward_mem_specialPoints w a))
  · rcases a with _ | a <;> rcases b with _ | b <;>
      simp only [pointToward_markAt_some, C.pointToward_markAt_none_of_ne v _ hz hw,
        C.pointToward_markAt_none_of_ne v _ hz' hw]

/-- **The new mark keeps the cross ratios of the old marks.** The cross ratio of a quadruple of
old marks `some ∘ q` in the tree with the new mark is the cross ratio of `q` in `C`. -/
@[simp]
theorem crossRatios_markAt_some (q : Fin 4 ↪ L) :
    (C.markAt v z hz).crossRatios (q.trans Function.Embedding.some) = C.crossRatios q :=
  C.crossRatios_eq_of_pointToward_eq (C' := C.markAt v z hz) id fun w k ↦
    pointToward_markAt_some C v z hz w (q k)

end PointToward

end TreeCurve

end SymplecticGeometry.StableCurve

end
