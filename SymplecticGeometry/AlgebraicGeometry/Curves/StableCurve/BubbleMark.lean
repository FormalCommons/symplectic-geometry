/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Clutch
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget

/-!
# Bubbling off a mark of a tree of spheres

For a tree of spheres `C : TreeCurve L` and a label `i : L`, `C.bubbleMark i : TreeCurve (Option L)`
is `C` with one more component, a sphere glued by a new node to `C` at the mark of `i`, which
carries the mark `some i` at `0` and the new mark `none` at `1`; its node point is `∞`. The other
marks `some j` stay where the marks `j` of `C` are. This is the tree that puts a new mark at the
point of the mark `i` of `C`: the two marks would collide, so a sphere carrying both bubbles off
there.

It is built from the clutching `SymplecticGeometry.StableCurve.TreeCurve.clutch`: relabel the mark
`i` of `C` as `none` (`SymplecticGeometry.StableCurve.TreeCurve.reindex` along Mathlib's
`Equiv.optionSubtypeNe`), clutch it at `none` to the curve of the configuration `0, 1, ∞`
(`SymplecticGeometry.StableCurve.TreeCurve.ofConfig`), and relabel the marks of the clutching by
`Option L` along `SymplecticGeometry.StableCurve.TreeCurve.bubbleMarkEquiv`. Its components are
those of `C`, as `Sum.inl`, and the new component `Sum.inr default`. It is stable when `C` is,
since the clutching of two stable trees is stable and the new component has three special points.

`C.bubbleMark i` is not reducible, so that `simp` rewrites its marks and its nodes by the lemmas of
this file rather than unfolding it into the clutching.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.bubbleMark`: the tree of spheres with a new component
  carrying the mark `i` and the new mark, glued at the mark `i`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.fst_marking_point_bubbleMark_some_of_ne`,
  `SymplecticGeometry.StableCurve.TreeCurve.fst_marking_point_bubbleMark_some_self`,
  `SymplecticGeometry.StableCurve.TreeCurve.fst_marking_point_bubbleMark_none` and their `snd`
  versions: where the marks of `C.bubbleMark i` are.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPoint_bubbleMark_none_false`,
  `SymplecticGeometry.StableCurve.TreeCurve.flagPoint_bubbleMark_none_true`: the new node joins
  the mark `i` of `C` to the point `∞` of the new component.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPoint_bubbleMark_some_inl`: the nodes of `C` stay
  where they are.
* `SymplecticGeometry.StableCurve.TreeCurve.IsStable.bubbleMark`: `C.bubbleMark i` is stable when
  `C` is.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open TauCeti NodalGluing
open scoped OnePoint

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

universe u

variable {L : Type u} [DecidableEq L]

/-- The labels of `C.bubbleMark i` as labels of the clutching it is built from: `none` is the
label `true` of the new component and `some i` its label `false`, and each other `some j` is the
label `j` of `C`. -/
def bubbleMarkEquiv (i : L) : Option L ≃ {j // j ≠ i} ⊕ Bool where
  toFun
    | none => .inr true
    | some j => if h : j = i then .inr false else .inl ⟨j, h⟩
  invFun
    | .inl j => some j.val
    | .inr false => some i
    | .inr true => none
  left_inv := by
    rintro (_ | j)
    · rfl
    · by_cases h : j = i
      · subst h
        simp
      · simp [h]
  right_inv := by
    rintro (⟨j, h⟩ | _ | _)
    · simp [h]
    · simp
    · rfl

/-- The new mark `none` is the label `true` of the new component. -/
@[simp]
theorem bubbleMarkEquiv_none (i : L) : bubbleMarkEquiv i none = .inr true :=
  (rfl)

/-- The mark `some i` is the label `false` of the new component. -/
@[simp]
theorem bubbleMarkEquiv_some_self (i : L) : bubbleMarkEquiv i (some i) = .inr false := by
  simp [bubbleMarkEquiv]

/-- A mark `some j` with `j ≠ i` is the label `j` of `C`. -/
@[simp]
theorem bubbleMarkEquiv_some_of_ne {i j : L} (h : j ≠ i) :
    bubbleMarkEquiv i (some j) = .inl ⟨j, h⟩ := by
  simp [bubbleMarkEquiv, h]

/-- The points of the new component of `C.bubbleMark i`: its node point `∞` for the label `none`
of the clutching, and the marks `0` for `false` and `1` for `true`. -/
def bubbleMarkConfig : Option Bool ↪ OnePoint ℂ where
  toFun
    | none => ∞
    | some false => ((0 : ℂ) : OnePoint ℂ)
    | some true => ((1 : ℂ) : OnePoint ℂ)
  inj' := by
    rintro (_ | _ | _) (_ | _ | _) h <;> simp_all

/-- The node point of the new component is `∞`. -/
@[simp]
theorem bubbleMarkConfig_none : bubbleMarkConfig none = ∞ :=
  (rfl)

/-- The mark `false` of the new component is at `0`. -/
@[simp]
theorem bubbleMarkConfig_some_false : bubbleMarkConfig (some false) = ((0 : ℂ) : OnePoint ℂ) :=
  (rfl)

/-- The mark `true` of the new component is at `1`. -/
@[simp]
theorem bubbleMarkConfig_some_true : bubbleMarkConfig (some true) = ((1 : ℂ) : OnePoint ℂ) :=
  (rfl)
variable (C : TreeCurve L) (i : L)

/-- **Bubbling off a mark.** The tree of spheres `C` with one more component, glued by a new node
`none` at the point `∞` to the mark of `i` of `C`, which carries the mark `some i` at `0` and the
new mark `none` at `1`; each other mark `some j` is the mark `j` of `C`. It is the clutching of `C`,
with its mark `i` relabelled `none`, and the curve of the configuration `0, 1, ∞`, with its marks
relabelled by `Option L`. Its components are those of `C`, as `Sum.inl`, and the new component, as
`Sum.inr`. It is not reducible, so that `simp` stops at its marks and nodes, which the simp lemmas
below then give. -/
@[expose] def bubbleMark : TreeCurve (Option L) :=
  ((C.reindex (Equiv.optionSubtypeNe i).toEmbedding).clutch (ofConfig bubbleMarkConfig)).reindex
    (bubbleMarkEquiv i).toEmbedding

/-- `C.bubbleMark i` is the clutching of `C`, with its mark `i` relabelled `none`, and the curve
of the configuration `0, 1, ∞`, with its marks relabelled by `Option L`. -/
theorem bubbleMark_def : C.bubbleMark i =
    ((C.reindex (Equiv.optionSubtypeNe i).toEmbedding).clutch (ofConfig bubbleMarkConfig)).reindex
      (bubbleMarkEquiv i).toEmbedding :=
  (rfl)

/-! ### The marks -/

/-- The mark `some j` of `C.bubbleMark i`, for `j ≠ i`, lies on the component of the mark `j` of
`C`. -/
@[simp]
theorem fst_marking_point_bubbleMark_some_of_ne {j : L} (h : j ≠ i) :
    ((C.bubbleMark i).marking.point (some j)).1 = .inl (C.marking.point j).1 := by
  -- Not `rw [bubbleMark_def]`: the type of the right side depends on `C.bubbleMark i`.
  delta bubbleMark
  rw [marking_point_reindex, Equiv.coe_toEmbedding,
    bubbleMarkEquiv_some_of_ne h, fst_marking_point_clutch_inl,
    marking_point_reindex, Equiv.coe_toEmbedding, Equiv.optionSubtypeNe_some]

/-- The mark `some j` of `C.bubbleMark i`, for `j ≠ i`, is at the position of the mark `j` of
`C`. -/
@[simp]
theorem snd_marking_point_bubbleMark_some_of_ne {j : L} (h : j ≠ i) :
    ((C.bubbleMark i).marking.point (some j)).2 = (C.marking.point j).2 := by
  rw [bubbleMark_def, marking_point_reindex, Equiv.coe_toEmbedding,
    bubbleMarkEquiv_some_of_ne h, snd_marking_point_clutch_inl,
    marking_point_reindex, Equiv.coe_toEmbedding, Equiv.optionSubtypeNe_some]

/-- The mark `some i` of `C.bubbleMark i` lies on the new component. -/
@[simp]
theorem fst_marking_point_bubbleMark_some_self :
    ((C.bubbleMark i).marking.point (some i)).1 = .inr default := by
  -- Not `rw [bubbleMark_def]`: the type of the right side depends on `C.bubbleMark i`.
  delta bubbleMark
  rw [marking_point_reindex, Equiv.coe_toEmbedding,
    bubbleMarkEquiv_some_self, fst_marking_point_clutch_inr,
    marking_point_ofConfig]

/-- The mark `some i` of `C.bubbleMark i` is at the point `0` of the new component. -/
@[simp]
theorem snd_marking_point_bubbleMark_some_self :
    ((C.bubbleMark i).marking.point (some i)).2 = ((0 : ℂ) : OnePoint ℂ) := by
  rw [bubbleMark_def, marking_point_reindex, Equiv.coe_toEmbedding,
    bubbleMarkEquiv_some_self, snd_marking_point_clutch_inr,
    marking_point_ofConfig, bubbleMarkConfig_some_false]

/-- The new mark `none` of `C.bubbleMark i` lies on the new component. -/
@[simp]
theorem fst_marking_point_bubbleMark_none :
    ((C.bubbleMark i).marking.point none).1 = .inr default := by
  -- Not `rw [bubbleMark_def]`: the type of the right side depends on `C.bubbleMark i`.
  delta bubbleMark
  rw [marking_point_reindex, Equiv.coe_toEmbedding,
    bubbleMarkEquiv_none, fst_marking_point_clutch_inr,
    marking_point_ofConfig]

/-- The new mark `none` of `C.bubbleMark i` is at the point `1` of the new component. -/
@[simp]
theorem snd_marking_point_bubbleMark_none :
    ((C.bubbleMark i).marking.point none).2 = ((1 : ℂ) : OnePoint ℂ) := by
  rw [bubbleMark_def, marking_point_reindex, Equiv.coe_toEmbedding,
    bubbleMarkEquiv_none, snd_marking_point_clutch_inr,
    marking_point_ofConfig, bubbleMarkConfig_some_true]

/-! ### The new node -/

/-- The first point of the new node `none` of `C.bubbleMark i` is the mark of `i` of `C`, on the
image of its component. -/
@[simp]
theorem flagPoint_bubbleMark_none_false :
    flagPoint (C.bubbleMark i).data (none, false) =
      ⟨.inl (C.marking.point i).1, (C.marking.point i).2⟩ := by
  -- `C.bubbleMark i` has the gluing data of the clutching, by the definitions of `bubbleMark`
  -- and of `reindex`.
  refine (flagPoint_clutch_none_false (C.reindex (Equiv.optionSubtypeNe i).toEmbedding)
    (ofConfig bubbleMarkConfig)).trans ?_
  rw [marking_point_reindex, Equiv.coe_toEmbedding, Equiv.optionSubtypeNe_none]
  rfl

/-- The second point of the new node `none` of `C.bubbleMark i` is the point `∞` of the new
component. -/
@[simp]
theorem flagPoint_bubbleMark_none_true :
    flagPoint (C.bubbleMark i).data (none, true) = ⟨.inr default, ∞⟩ := by
  -- `C.bubbleMark i` has the gluing data of the clutching, by the definitions of `bubbleMark`
  -- and of `reindex`.
  refine (flagPoint_clutch_none_true (C.reindex (Equiv.optionSubtypeNe i).toEmbedding)
    (ofConfig bubbleMarkConfig)).trans ?_
  rw [marking_point_ofConfig, bubbleMarkConfig_none]
  rfl

/-- The first point of the new node `none` of `C.bubbleMark i` is the mark of `i` of `C`, on the
image of its component: `flagPoint_bubbleMark_none_false` in the simp normal form that Tau Ceti's
`flagPoint_false` gives. -/
@[simp]
theorem fstPoint_bubbleMark_none :
    fstPoint (C.bubbleMark i).data none =
      ⟨.inl (C.marking.point i).1, (C.marking.point i).2⟩ :=
  (flagPoint_false _ _).symm.trans (flagPoint_bubbleMark_none_false C i)

/-- The second point of the new node `none` of `C.bubbleMark i` is the point `∞` of the new
component: `flagPoint_bubbleMark_none_true` in the simp normal form that Tau Ceti's
`flagPoint_true` gives. -/
@[simp]
theorem sndPoint_bubbleMark_none :
    sndPoint (C.bubbleMark i).data none = ⟨.inr default, ∞⟩ :=
  (flagPoint_true _ _).symm.trans (flagPoint_bubbleMark_none_true C i)

/-! ### The old nodes -/

/-- Each node `f` of `C` is the node `some (.inl f)` of `C.bubbleMark i`, with both its points at
the same positions, on the images of the same components. -/
@[simp]
theorem flagPoint_bubbleMark_some_inl (f : C.Flag) (b : Bool) :
    flagPoint (C.bubbleMark i).data (some (.inl f), b) =
      ⟨.inl (flagPoint C.data (f, b)).1, (flagPoint C.data (f, b)).2⟩ := by
  -- `C.bubbleMark i` has the gluing data of the clutching, by the definitions of `bubbleMark`
  -- and of `reindex`, and `C.reindex _` has that of `C`.
  exact flagPoint_clutch_some_inl (C.reindex (Equiv.optionSubtypeNe i).toEmbedding)
    (ofConfig bubbleMarkConfig) f b

/-- The first point of the node `some (.inl f)` of `C.bubbleMark i` is the first point of the node
`f` of `C`, on the image of its component. -/
@[simp]
theorem fstPoint_bubbleMark_some_inl (f : C.Flag) :
    fstPoint (C.bubbleMark i).data (some (.inl f)) =
      ⟨.inl (fstPoint C.data f).1, (fstPoint C.data f).2⟩ :=
  (flagPoint_false _ _).symm.trans <| (flagPoint_bubbleMark_some_inl C i f false).trans <| by
    rw [flagPoint_false]

/-- The second point of the node `some (.inl f)` of `C.bubbleMark i` is the second point of the
node `f` of `C`, on the image of its component. -/
@[simp]
theorem sndPoint_bubbleMark_some_inl (f : C.Flag) :
    sndPoint (C.bubbleMark i).data (some (.inl f)) =
      ⟨.inl (sndPoint C.data f).1, (sndPoint C.data f).2⟩ :=
  (flagPoint_true _ _).symm.trans <| (flagPoint_bubbleMark_some_inl C i f true).trans <| by
    rw [flagPoint_true]

/-! ### Stability -/

/-- **Bubbling off a mark keeps stability.** If `C` is stable, so is `C.bubbleMark i`: the
components of `C` keep their special points, the mark `i` being replaced by the new node, and the
new component has three special points. -/
theorem IsStable.bubbleMark [Fintype L] {C : TreeCurve L} (hC : C.IsStable) (i : L) :
    (C.bubbleMark i).IsStable := by
  rw [bubbleMark_def, isStable_reindex_equiv_iff]
  refine IsStable.clutch _ _ ((isStable_reindex_equiv_iff C _).2 hC) (isStable_ofConfig _ ?_)
  simp

end TreeCurve

end SymplecticGeometry.StableCurve

end
