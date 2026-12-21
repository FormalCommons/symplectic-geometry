/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Clutch
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget.Components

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
`Option L` along `SymplecticGeometry.StableCurve.TreeCurve.bubbleMarkEquiv`. It is stable when `C`
is, since the clutching of two stable trees is stable and the new component has three special
points.

`C.bubbleMark i` is not reducible, so that `simp` rewrites its marks and its nodes by the lemmas of
this file rather than unfolding it into the clutching. Its components and nodes are named by maps
into `(C.bubbleMark i).V` and `(C.bubbleMark i).Flag`, which are the simp normal form: the
components `C.bubbleMarkComponent i v` of `C` and the new component `C.bubbleMarkNewComponent i`,
the nodes `C.bubbleMarkNode i f` of `C` and the new node `C.bubbleMarkNewNode i`. The terms of the
clutching that they stand for have these types only after unfolding `bubbleMark`, so `simp` could
not compare them, nor rewrite them by Tau Ceti's `flagPoint_false` and `flagPoint_true`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.bubbleMark`: the tree of spheres with a new component
  carrying the mark `i` and the new mark, glued at the mark `i`.
* `SymplecticGeometry.StableCurve.TreeCurve.bubbleMarkComponent`,
  `SymplecticGeometry.StableCurve.TreeCurve.bubbleMarkNewComponent`,
  `SymplecticGeometry.StableCurve.TreeCurve.bubbleMarkNode`,
  `SymplecticGeometry.StableCurve.TreeCurve.bubbleMarkNewNode`: the components and the nodes of
  `C.bubbleMark i`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.range_bubbleMarkComponent`,
  `SymplecticGeometry.StableCurve.TreeCurve.range_bubbleMarkNode`: the components and the nodes of
  `C.bubbleMark i` other than the new ones are those of `C`.
* `SymplecticGeometry.StableCurve.TreeCurve.fst_marking_point_bubbleMark_some_of_ne`,
  `SymplecticGeometry.StableCurve.TreeCurve.fst_marking_point_bubbleMark_some_self`,
  `SymplecticGeometry.StableCurve.TreeCurve.fst_marking_point_bubbleMark_none` and their `snd`
  versions: where the marks of `C.bubbleMark i` are.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPoint_bubbleMarkNewNode_false`,
  `SymplecticGeometry.StableCurve.TreeCurve.flagPoint_bubbleMarkNewNode_true`: the new node joins
  the mark `i` of `C` to the point `∞` of the new component.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPoint_bubbleMarkNode`: the nodes of `C` stay
  where they are.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_bubbleMarkComponent_some`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_bubbleMarkComponent_none`: onto a
  component of `C`, the marks `some j` project as the marks `j` of `C` do, and `none` as the mark
  `i` does.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_bubbleMarkNewComponent_some_self`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_bubbleMarkNewComponent_none`,
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_bubbleMarkNewComponent_some_of_ne`: onto
  the new component, `some i` projects to `0`, `none` to `1`, and the other marks to `∞`.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_bubbleMark_some`: bubbling off a mark
  keeps the cross ratios of the old marks.
* `SymplecticGeometry.StableCurve.TreeCurve.isContractedBy_bubbleMarkNewComponent`,
  `SymplecticGeometry.StableCurve.TreeCurve.contraction_bubbleMark_mk_marking_point_none`: with
  at least three labels, forgetting the new mark contracts the new component, so it sends the
  marks `none` and `some i` to the same point.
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
`bubbleMarkNewNode` at the point `∞` to the mark of `i` of `C`, which carries the mark `some i`
at `0` and the new mark `none` at `1`; each other mark `some j` is the mark `j` of `C`. It is the
clutching of `C`, with its mark `i` relabelled `none`, and the curve of the configuration
`0, 1, ∞`, with its marks relabelled by `Option L`. Its components are those of `C`, as
`bubbleMarkComponent`, and the new component `bubbleMarkNewComponent`; its nodes are those of
`C`, as `bubbleMarkNode`, and the new node `bubbleMarkNewNode`. It is not reducible, so that
`simp` stops at its marks and nodes, which the simp lemmas below then give. -/
@[expose] def bubbleMark : TreeCurve (Option L) :=
  ((C.reindex (Equiv.optionSubtypeNe i).toEmbedding).clutch (ofConfig bubbleMarkConfig)).reindex
    (bubbleMarkEquiv i).toEmbedding

/-- `C.bubbleMark i` is the clutching of `C`, with its mark `i` relabelled `none`, and the curve
of the configuration `0, 1, ∞`, with its marks relabelled by `Option L`. -/
theorem bubbleMark_def : C.bubbleMark i =
    ((C.reindex (Equiv.optionSubtypeNe i).toEmbedding).clutch (ofConfig bubbleMarkConfig)).reindex
      (bubbleMarkEquiv i).toEmbedding :=
  (rfl)

/-! ### The components and the nodes -/

/-- The component of `C.bubbleMark i` that is the component `v` of `C`. -/
def bubbleMarkComponent (v : C.V) : (C.bubbleMark i).V :=
  Sum.inl v

/-- The new component of `C.bubbleMark i`, which carries the marks `some i` and `none`. -/
def bubbleMarkNewComponent : (C.bubbleMark i).V :=
  Sum.inr default

/-- The node of `C.bubbleMark i` that is the node `f` of `C`. -/
def bubbleMarkNode (f : C.Flag) : (C.bubbleMark i).Flag :=
  some (.inl f)

/-- The new node of `C.bubbleMark i`, which joins the mark `i` of `C` to the new component. -/
def bubbleMarkNewNode : (C.bubbleMark i).Flag :=
  none

/-- The component `v` of `C` in `C.bubbleMark i` is the component `Sum.inl v` of the clutching. -/
theorem bubbleMarkComponent_def (v : C.V) : C.bubbleMarkComponent i v = Sum.inl v :=
  (rfl)

/-- The new component of `C.bubbleMark i` is the component of the curve of the configuration
`0, 1, ∞` in the clutching. -/
theorem bubbleMarkNewComponent_def : C.bubbleMarkNewComponent i = Sum.inr default :=
  (rfl)

/-- The node `f` of `C` in `C.bubbleMark i` is the node `some (Sum.inl f)` of the clutching. -/
theorem bubbleMarkNode_def (f : C.Flag) : C.bubbleMarkNode i f = some (.inl f) :=
  (rfl)

/-- The new node of `C.bubbleMark i` is the node `none` of the clutching. -/
theorem bubbleMarkNewNode_def : C.bubbleMarkNewNode i = none :=
  (rfl)

/-- Distinct components of `C` stay distinct in `C.bubbleMark i`. -/
theorem bubbleMarkComponent_injective : Function.Injective (C.bubbleMarkComponent i) :=
  -- The components of `C.bubbleMark i` are those of the clutching, by the definitions of
  -- `bubbleMark` and of `reindex`.
  fun v w h ↦ Sum.inl_injective (by rwa [bubbleMarkComponent_def, bubbleMarkComponent_def] at h)

/-- Two components of `C` are the same component of `C.bubbleMark i` exactly when they are
equal. -/
@[simp]
theorem bubbleMarkComponent_inj {v w : C.V} :
    C.bubbleMarkComponent i v = C.bubbleMarkComponent i w ↔ v = w :=
  (bubbleMarkComponent_injective C i).eq_iff

/-- No component of `C` is the new component of `C.bubbleMark i`. -/
@[simp]
theorem bubbleMarkComponent_ne_bubbleMarkNewComponent (v : C.V) :
    C.bubbleMarkComponent i v ≠ C.bubbleMarkNewComponent i := by
  rw [bubbleMarkComponent_def, bubbleMarkNewComponent_def]
  exact Sum.inl_ne_inr

/-- The new component of `C.bubbleMark i` is not a component of `C`. -/
@[simp]
theorem bubbleMarkNewComponent_ne_bubbleMarkComponent (v : C.V) :
    C.bubbleMarkNewComponent i ≠ C.bubbleMarkComponent i v :=
  (bubbleMarkComponent_ne_bubbleMarkNewComponent C i v).symm

/-- The components of `C.bubbleMark i` other than the new one are those of `C`. -/
theorem range_bubbleMarkComponent :
    Set.range (C.bubbleMarkComponent i) = {C.bubbleMarkNewComponent i}ᶜ := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨v, rfl⟩
    exact bubbleMarkComponent_ne_bubbleMarkNewComponent C i v
  · -- The components of `C.bubbleMark i` are those of the clutching, by the definitions of
    -- `bubbleMark` and of `reindex`, and the curve of a configuration has one component.
    obtain v | u := w
    · exact ⟨v, bubbleMarkComponent_def C i v⟩
    · exact absurd ((congrArg Sum.inr (Subsingleton.elim u default)).trans
        (bubbleMarkNewComponent_def C i).symm) hw

/-- Distinct nodes of `C` stay distinct in `C.bubbleMark i`. -/
theorem bubbleMarkNode_injective : Function.Injective (C.bubbleMarkNode i) :=
  -- The nodes of `C.bubbleMark i` are those of the clutching, by the definitions of
  -- `bubbleMark` and of `reindex`.
  fun f g h ↦ Sum.inl_injective
    (Option.some_injective _ (by rwa [bubbleMarkNode_def, bubbleMarkNode_def] at h))

/-- Two nodes of `C` are the same node of `C.bubbleMark i` exactly when they are equal. -/
@[simp]
theorem bubbleMarkNode_inj {f g : C.Flag} :
    C.bubbleMarkNode i f = C.bubbleMarkNode i g ↔ f = g :=
  (bubbleMarkNode_injective C i).eq_iff

/-- No node of `C` is the new node of `C.bubbleMark i`. -/
@[simp]
theorem bubbleMarkNode_ne_bubbleMarkNewNode (f : C.Flag) :
    C.bubbleMarkNode i f ≠ C.bubbleMarkNewNode i := by
  rw [bubbleMarkNode_def, bubbleMarkNewNode_def]
  exact Option.some_ne_none _

/-- The new node of `C.bubbleMark i` is not a node of `C`. -/
@[simp]
theorem bubbleMarkNewNode_ne_bubbleMarkNode (f : C.Flag) :
    C.bubbleMarkNewNode i ≠ C.bubbleMarkNode i f :=
  (bubbleMarkNode_ne_bubbleMarkNewNode C i f).symm

/-- The nodes of `C.bubbleMark i` other than the new one are those of `C`. -/
theorem range_bubbleMarkNode :
    Set.range (C.bubbleMarkNode i) = {C.bubbleMarkNewNode i}ᶜ := by
  ext g
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨f, rfl⟩
    exact bubbleMarkNode_ne_bubbleMarkNewNode C i f
  · -- The nodes of `C.bubbleMark i` are those of the clutching, by the definitions of
    -- `bubbleMark` and of `reindex`, and the curve of a configuration has no node.
    obtain _ | f | f := g
    · exact absurd (bubbleMarkNewNode_def C i).symm hg
    · exact ⟨f, bubbleMarkNode_def C i f⟩
    · exact isEmptyElim f

/-! ### The marks -/

/-- The mark of `l` of `C.bubbleMark i` is the mark of the clutching that `bubbleMarkEquiv i`
relabels `l` as. -/
theorem marking_point_bubbleMark (l : Option L) :
    (C.bubbleMark i).marking.point l =
      ((C.reindex (Equiv.optionSubtypeNe i).toEmbedding).clutch
        (ofConfig bubbleMarkConfig)).marking.point (bubbleMarkEquiv i l) :=
  -- `C.bubbleMark i` is this clutching with its marks relabelled, by definition.
  marking_point_reindex _ _ l

/-- The mark `some j` of `C.bubbleMark i`, for `j ≠ i`, lies on the component of the mark `j` of
`C`. -/
@[simp]
theorem fst_marking_point_bubbleMark_some_of_ne {j : L} (h : j ≠ i) :
    ((C.bubbleMark i).marking.point (some j)).1 =
      C.bubbleMarkComponent i (C.marking.point j).1 := by
  rw [marking_point_bubbleMark, bubbleMarkComponent_def, bubbleMarkEquiv_some_of_ne h,
    fst_marking_point_clutch_inl,
    marking_point_reindex, Equiv.coe_toEmbedding, Equiv.optionSubtypeNe_some]
  -- The two sides differ only in how the type of the components of `C.reindex _` is written.
  rfl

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
    ((C.bubbleMark i).marking.point (some i)).1 = C.bubbleMarkNewComponent i := by
  rw [marking_point_bubbleMark, bubbleMarkNewComponent_def, bubbleMarkEquiv_some_self,
    fst_marking_point_clutch_inr,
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
    ((C.bubbleMark i).marking.point none).1 = C.bubbleMarkNewComponent i := by
  rw [marking_point_bubbleMark, bubbleMarkNewComponent_def, bubbleMarkEquiv_none,
    fst_marking_point_clutch_inr,
    marking_point_ofConfig]

/-- The new mark `none` of `C.bubbleMark i` is at the point `1` of the new component. -/
@[simp]
theorem snd_marking_point_bubbleMark_none :
    ((C.bubbleMark i).marking.point none).2 = ((1 : ℂ) : OnePoint ℂ) := by
  rw [bubbleMark_def, marking_point_reindex, Equiv.coe_toEmbedding,
    bubbleMarkEquiv_none, snd_marking_point_clutch_inr,
    marking_point_ofConfig, bubbleMarkConfig_some_true]

/-! ### The new node -/

/-- The first point of the new node of `C.bubbleMark i` is the mark of `i` of `C`, on the image of
its component. -/
theorem flagPoint_bubbleMarkNewNode_false :
    flagPoint (C.bubbleMark i).data (C.bubbleMarkNewNode i, false) =
      ⟨C.bubbleMarkComponent i (C.marking.point i).1, (C.marking.point i).2⟩ := by
  rw [bubbleMarkNewNode_def, bubbleMarkComponent_def]
  -- `C.bubbleMark i` has the gluing data of the clutching, by the definitions of `bubbleMark`
  -- and of `reindex`.
  refine (flagPoint_clutch_none_false (C.reindex (Equiv.optionSubtypeNe i).toEmbedding)
    (ofConfig bubbleMarkConfig)).trans ?_
  rw [marking_point_reindex, Equiv.coe_toEmbedding, Equiv.optionSubtypeNe_none]
  rfl

/-- The second point of the new node of `C.bubbleMark i` is the point `∞` of the new
component. -/
theorem flagPoint_bubbleMarkNewNode_true :
    flagPoint (C.bubbleMark i).data (C.bubbleMarkNewNode i, true) =
      ⟨C.bubbleMarkNewComponent i, ∞⟩ := by
  rw [bubbleMarkNewNode_def, bubbleMarkNewComponent_def]
  -- `C.bubbleMark i` has the gluing data of the clutching, by the definitions of `bubbleMark`
  -- and of `reindex`.
  refine (flagPoint_clutch_none_true (C.reindex (Equiv.optionSubtypeNe i).toEmbedding)
    (ofConfig bubbleMarkConfig)).trans ?_
  rw [marking_point_ofConfig, bubbleMarkConfig_none]
  rfl

/-- The first point of the new node of `C.bubbleMark i` is the mark of `i` of `C`, on the image of
its component: `flagPoint_bubbleMarkNewNode_false` in the simp normal form that Tau Ceti's
`flagPoint_false` gives. -/
@[simp]
theorem fstPoint_bubbleMarkNewNode :
    fstPoint (C.bubbleMark i).data (C.bubbleMarkNewNode i) =
      ⟨C.bubbleMarkComponent i (C.marking.point i).1, (C.marking.point i).2⟩ := by
  rw [← flagPoint_false, flagPoint_bubbleMarkNewNode_false]

/-- The second point of the new node of `C.bubbleMark i` is the point `∞` of the new component:
`flagPoint_bubbleMarkNewNode_true` in the simp normal form that Tau Ceti's `flagPoint_true`
gives. -/
@[simp]
theorem sndPoint_bubbleMarkNewNode :
    sndPoint (C.bubbleMark i).data (C.bubbleMarkNewNode i) = ⟨C.bubbleMarkNewComponent i, ∞⟩ := by
  rw [← flagPoint_true, flagPoint_bubbleMarkNewNode_true]

/-! ### The old nodes -/

/-- Each node `f` of `C` is the node `C.bubbleMarkNode i f` of `C.bubbleMark i`, with both its
points at the same positions, on the images of the same components. -/
@[simp]
theorem flagPoint_bubbleMarkNode (f : C.Flag) (b : Bool) :
    flagPoint (C.bubbleMark i).data (C.bubbleMarkNode i f, b) =
      ⟨C.bubbleMarkComponent i (flagPoint C.data (f, b)).1, (flagPoint C.data (f, b)).2⟩ := by
  rw [bubbleMarkNode_def, bubbleMarkComponent_def]
  -- `C.bubbleMark i` has the gluing data of the clutching, by the definitions of `bubbleMark`
  -- and of `reindex`, and `C.reindex _` has that of `C`.
  exact flagPoint_clutch_some_inl (C.reindex (Equiv.optionSubtypeNe i).toEmbedding)
    (ofConfig bubbleMarkConfig) f b

/-- The first point of the node `C.bubbleMarkNode i f` of `C.bubbleMark i` is the first point of
the node `f` of `C`, on the image of its component. -/
@[simp]
theorem fstPoint_bubbleMarkNode (f : C.Flag) :
    fstPoint (C.bubbleMark i).data (C.bubbleMarkNode i f) =
      ⟨C.bubbleMarkComponent i (fstPoint C.data f).1, (fstPoint C.data f).2⟩ := by
  rw [← flagPoint_false, flagPoint_bubbleMarkNode, flagPoint_false]

/-- The second point of the node `C.bubbleMarkNode i f` of `C.bubbleMark i` is the second point of
the node `f` of `C`, on the image of its component. -/
@[simp]
theorem sndPoint_bubbleMarkNode (f : C.Flag) :
    sndPoint (C.bubbleMark i).data (C.bubbleMarkNode i f) =
      ⟨C.bubbleMarkComponent i (sndPoint C.data f).1, (sndPoint C.data f).2⟩ := by
  rw [← flagPoint_true, flagPoint_bubbleMarkNode, flagPoint_true]

/-! ### Projections and cross ratios -/

section PointToward

/-- The projections of the marks of `C.bubbleMark i` onto its components are those of the
clutching, at the labels that `bubbleMarkEquiv i` relabels them as. -/
theorem pointToward_bubbleMark (w : (C.bubbleMark i).V) (l : Option L) :
    (C.bubbleMark i).pointToward w l =
      ((C.reindex (Equiv.optionSubtypeNe i).toEmbedding).clutch
        (ofConfig bubbleMarkConfig)).pointToward w (bubbleMarkEquiv i l) :=
  -- `C.bubbleMark i` is this clutching with its marks relabelled, by definition.
  pointToward_reindex ((C.reindex (Equiv.optionSubtypeNe i).toEmbedding).clutch
    (ofConfig bubbleMarkConfig)) (bubbleMarkEquiv i).toEmbedding w l

/-- **Onto a component of `C`, the new mark projects as the mark of `i`.** The projection of the
new mark `none` of `C.bubbleMark i` onto the component `v` of `C` is the projection of the mark
`i` of `C`. -/
@[simp]
theorem pointToward_bubbleMarkComponent_none (v : C.V) :
    (C.bubbleMark i).pointToward (C.bubbleMarkComponent i v) none = C.pointToward v i := by
  rw [pointToward_bubbleMark, bubbleMarkComponent_def, bubbleMarkEquiv_none]
  -- The components of `C.reindex _` are those of `C`, by the definition of `reindex`.
  refine (pointToward_clutch_inl_inr (C.reindex (Equiv.optionSubtypeNe i).toEmbedding)
    (ofConfig bubbleMarkConfig) v true).trans ?_
  rw [pointToward_reindex, Equiv.coe_toEmbedding, Equiv.optionSubtypeNe_none]

/-- **Onto a component of `C`, the marks `some j` project as in `C`.** The projection of the mark
`some j` of `C.bubbleMark i` onto the component `v` of `C` is the projection of the mark `j` of
`C`; this holds for `j = i` too, since the new component is glued at the mark of `i`. -/
@[simp]
theorem pointToward_bubbleMarkComponent_some (v : C.V) (j : L) :
    (C.bubbleMark i).pointToward (C.bubbleMarkComponent i v) (some j) = C.pointToward v j := by
  rw [pointToward_bubbleMark, bubbleMarkComponent_def]
  by_cases h : j = i
  · subst h
    rw [bubbleMarkEquiv_some_self]
    -- The components of `C.reindex _` are those of `C`, by the definition of `reindex`.
    refine (pointToward_clutch_inl_inr (C.reindex (Equiv.optionSubtypeNe j).toEmbedding)
      (ofConfig bubbleMarkConfig) v false).trans ?_
    rw [pointToward_reindex, Equiv.coe_toEmbedding, Equiv.optionSubtypeNe_none]
  · rw [bubbleMarkEquiv_some_of_ne h]
    -- The components of `C.reindex _` are those of `C`, by the definition of `reindex`.
    refine (pointToward_clutch_inl_inl (C.reindex (Equiv.optionSubtypeNe i).toEmbedding)
      (ofConfig bubbleMarkConfig) v ⟨j, h⟩).trans ?_
    rw [pointToward_reindex, Equiv.coe_toEmbedding, Equiv.optionSubtypeNe_some]

/-- The projection of the mark `some i` onto the new component of `C.bubbleMark i` is its
position `0`. -/
@[simp]
theorem pointToward_bubbleMarkNewComponent_some_self :
    (C.bubbleMark i).pointToward (C.bubbleMarkNewComponent i) (some i) =
      ((0 : ℂ) : OnePoint ℂ) := by
  rw [pointToward_bubbleMark, bubbleMarkNewComponent_def, bubbleMarkEquiv_some_self,
    pointToward_clutch_inr_inr, pointToward_ofConfig, bubbleMarkConfig_some_false]

/-- The projection of the new mark `none` onto the new component of `C.bubbleMark i` is its
position `1`. -/
@[simp]
theorem pointToward_bubbleMarkNewComponent_none :
    (C.bubbleMark i).pointToward (C.bubbleMarkNewComponent i) none = ((1 : ℂ) : OnePoint ℂ) := by
  rw [pointToward_bubbleMark, bubbleMarkNewComponent_def, bubbleMarkEquiv_none,
    pointToward_clutch_inr_inr, pointToward_ofConfig, bubbleMarkConfig_some_true]

/-- The projection of a mark `some j`, for `j ≠ i`, onto the new component of `C.bubbleMark i` is
the node point `∞`, since the mark lies on a component of `C`. -/
@[simp]
theorem pointToward_bubbleMarkNewComponent_some_of_ne {j : L} (h : j ≠ i) :
    (C.bubbleMark i).pointToward (C.bubbleMarkNewComponent i) (some j) = ∞ := by
  rw [pointToward_bubbleMark, bubbleMarkNewComponent_def, bubbleMarkEquiv_some_of_ne h,
    pointToward_clutch_inr_inl, pointToward_ofConfig, bubbleMarkConfig_none]

/-- **Bubbling off a mark keeps the cross ratios of the old marks.** The cross ratio of a
quadruple of old marks `some ∘ q` in `C.bubbleMark i` is the cross ratio of `q` in `C`. -/
@[simp]
theorem crossRatios_bubbleMark_some (q : Fin 4 ↪ L) :
    (C.bubbleMark i).crossRatios (q.trans Function.Embedding.some) = C.crossRatios q :=
  C.crossRatios_eq_of_pointToward_eq (C' := C.bubbleMark i) (C.bubbleMarkComponent i)
    fun v k ↦ pointToward_bubbleMarkComponent_some C i v (q k)

/-- **Forgetting the new mark contracts the new component.** When there are at least three
labels, the new component of `C.bubbleMark i` is contracted by forgetting the mark `none`: the
marks `some j` project onto it at two points only, `0` for `j = i` and `∞` otherwise. -/
theorem isContractedBy_bubbleMarkNewComponent [Fintype L] (h : 3 ≤ Fintype.card L) :
    (C.bubbleMark i).IsContractedBy Function.Embedding.some (C.bubbleMarkNewComponent i) := by
  rw [isContractedBy_iff_not_exists_injective_pointToward _ h]
  rintro ⟨q, hq⟩
  -- Two of the three labels differ from `i`, so their marks both project to `∞`.
  have hne {a b : Fin 3} (hab : a ≠ b) (ha : q a ≠ i) (hb : q b ≠ i) : False :=
    hab <| hq <| by
      simp only [Function.Embedding.some_apply,
        pointToward_bubbleMarkNewComponent_some_of_ne C i ha,
        pointToward_bubbleMarkNewComponent_some_of_ne C i hb]
  by_cases h0 : q 0 = i
  · exact hne (a := 1) (b := 2) (by decide) (fun h1 ↦ by simp [← h0] at h1)
      (fun h2 ↦ by simp [← h0] at h2)
  · by_cases h1 : q 1 = i
    · exact hne (a := 0) (b := 2) (by decide) h0 (fun h2 ↦ by simp [← h1] at h2)
    · exact hne (a := 0) (b := 1) (by decide) h0 h1

/-- **Forgetting the new mark of a bubbled mark joins it to the old mark.** When there are at
least three labels, the contraction that forgets the mark `none` of `C.bubbleMark i` sends the
mark `none` where it sends the mark `some i`: both lie on the new component, which it collapses
to a point (`isContractedBy_bubbleMarkNewComponent`). -/
theorem contraction_bubbleMark_mk_marking_point_none [Fintype L] (h : 3 ≤ Fintype.card L) :
    (C.bubbleMark i).contraction Function.Embedding.some
        (Quotient.mk _ ((C.bubbleMark i).marking.point none)) =
      (C.bubbleMark i).contraction Function.Embedding.some
        (Quotient.mk _ ((C.bubbleMark i).marking.point (some i))) := by
  obtain ⟨y, hy⟩ := (isContractedBy_iff _).1 (C.isContractedBy_bubbleMarkNewComponent i h)
  have hmk (l : Option L)
      (hl : ((C.bubbleMark i).marking.point l).1 = C.bubbleMarkNewComponent i) :
      (C.bubbleMark i).contraction Function.Embedding.some
        (Quotient.mk _ ((C.bubbleMark i).marking.point l)) = y := by
    -- The mark is `⟨(…).1, (…).2⟩` by eta for the sigma type.
    rw [← hy ((C.bubbleMark i).marking.point l).2, ← hl]
  rw [hmk none (fst_marking_point_bubbleMark_none C i),
    hmk (some i) (fst_marking_point_bubbleMark_some_self C i)]
end PointToward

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
