/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Clutching
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.CrossRatios
import SymplecticGeometry.Data.Fin.Tuple.Injective

/-!
# Clutching two trees of spheres at a mark

For trees of spheres `C₁ : TreeCurve (Option L₁)` and `C₂ : TreeCurve (Option L₂)`,
`C₁.clutch C₂ : TreeCurve (L₁ ⊕ L₂)` glues the mark `none` of `C₁` to the mark `none` of `C₂`,
which become the two branches of a new node; the other marks are kept, those of `C₁` labelled by
`.inl` and those of `C₂` by `.inr`. It is Tau Ceti's external clutching
`TauCeti.NodalGluing.FlagPairData.clutch`, and its Serre graph is a tree by
`TauCeti.NodalGluing.isTree_serreGraph_clutch`. The clutching is stable exactly when both trees
are (`SymplecticGeometry.StableCurve.TreeCurve.isStable_clutch_iff`), by Tau Ceti's
`TauCeti.NodalGluing.isStable_dualGraph_clutch_iff`.

Onto a component `v` of `C₁`, a mark of `C₁` projects in the clutching as it does in `C₁`, and a
mark of `C₂` projects where the glued mark `none` projects in `C₁`
(`SymplecticGeometry.StableCurve.TreeCurve.pointToward_clutch_inl_inl`,
`SymplecticGeometry.StableCurve.TreeCurve.pointToward_clutch_inl_inr`): the path from `v` to a
component of `C₂` runs through the glued mark. The same holds on the components of `C₂`. So the
cross ratios of the clutching are read off from those of the two trees:

* a quadruple of labels at most one of which is a label of `C₂` has, in the clutching, the cross
  ratio in `C₁` of the quadruple in which that label is replaced by `none`
  (`SymplecticGeometry.StableCurve.TreeCurve.crossRatios_clutch_of_inl`), and symmetrically
  (`SymplecticGeometry.StableCurve.TreeCurve.crossRatios_clutch_of_inr`);
* a quadruple with two labels of `C₁`, at the positions `k ≠ l`, and two of `C₂` has the cross
  ratio `OnePoint.crossRatioOfPair ℂ k l`
  (`SymplecticGeometry.StableCurve.TreeCurve.crossRatios_clutch_eq_crossRatioOfPair`): on a
  component of `C₁` where the projections of the two labels of `C₁` and of `none` are distinct,
  the two labels of `C₂` are the only coincidence.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.clutch`: two trees of spheres glued at their marks
  `none`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.isStable_clutch_iff`: the clutching is stable exactly
  when both trees are.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPoint_clutch_none_false`,
  `SymplecticGeometry.StableCurve.TreeCurve.flagPoint_clutch_none_true`: the new node joins the two
  glued marks.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPoint_clutch_some_inl`,
  `SymplecticGeometry.StableCurve.TreeCurve.flagPoint_clutch_some_inr`: the nodes of the two trees
  stay where they are.
* `SymplecticGeometry.StableCurve.TreeCurve.specialPoints_clutch_inl`,
  `SymplecticGeometry.StableCurve.TreeCurve.specialPoints_clutch_inr`: a component of `C₁`, or of
  `C₂`, has the same special points in the clutching as in its own tree.
* `SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inl_inl_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inl_inl_inl_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inr_inr_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inr_inr_inr_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inl_inr_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inr_inl_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inl_inl_inr_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inl_inr_inr_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inr_inr_inl_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inr_inl_inl_iff`,
  `SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inl_inr`,
  `SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inr_inl`: between two
  components of one tree lie those between them in that tree, and the path from a component of one
  tree to one of the other runs through the component of the glued mark of the first tree.
* `SymplecticGeometry.StableCurve.TreeCurve.dist_serreGraph_clutch_inl_inl`,
  `SymplecticGeometry.StableCurve.TreeCurve.dist_serreGraph_clutch_inr_inr`: distances between
  components of one tree are the same in the clutching as in that tree.
* `SymplecticGeometry.StableCurve.TreeCurve.dist_serreGraph_clutch_inl_inr`,
  `SymplecticGeometry.StableCurve.TreeCurve.dist_serreGraph_clutch_inr_inl`: from a component of
  one tree to one of the other, the distance is the sum of the distances to the components of the
  glued marks in the two trees, plus one.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPointToward_clutch_inl_inl`,
  `SymplecticGeometry.StableCurve.TreeCurve.flagPointToward_clutch_inr_inr`: between components of
  one tree, the flag points of the clutching are those of that tree.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPointToward_clutch_inl_inr`,
  `SymplecticGeometry.StableCurve.TreeCurve.flagPointToward_clutch_inr_inl`: from a component of
  one tree toward one of the other, the flag point of the clutching is the projection of the glued
  mark in the first tree.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_clutch_of_inl`,
  `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_clutch_of_inr`,
  `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_clutch_eq_crossRatioOfPair`: the cross
  ratios of the clutching.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

universe u v

variable {L₁ : Type u} {L₂ : Type v} (C₁ : TreeCurve (Option L₁)) (C₂ : TreeCurve (Option L₂))

/-- **Two trees of spheres clutched at a mark.** The tree of spheres obtained from `C₁` and `C₂`
by gluing the mark `none` of `C₁` to the mark `none` of `C₂`: its components are those of `C₁` and
of `C₂`, its nodes those of `C₁`, those of `C₂` and the new node `none`, and its marks are the
other marks of `C₁`, labelled by `.inl`, and of `C₂`, labelled by `.inr`. It is reducible so that
its components are seen to be `C₁.V ⊕ C₂.V`, also by instances. -/
abbrev clutch : TreeCurve (L₁ ⊕ L₂) where
  V := C₁.V ⊕ C₂.V
  Flag := Option (C₁.Flag ⊕ C₂.Flag)
  data := C₁.data.clutch (X := fun _ ↦ OnePoint ℂ) C₂.data C₁.marking C₂.marking
  marking := Marking.clutch (X := fun _ ↦ OnePoint ℂ) C₁.marking C₂.marking
  isTree := isTree_serreGraph_clutch _ _ C₁.isTree C₂.isTree

/-- The gluing data of the clutching is Tau Ceti's external clutching. -/
theorem clutch_data :
    (C₁.clutch C₂).data = C₁.data.clutch (X := fun _ ↦ OnePoint ℂ) C₂.data C₁.marking C₂.marking :=
  (rfl)

/-- The marks of the clutching are the marks of Tau Ceti's external clutching. -/
theorem clutch_marking :
    (C₁.clutch C₂).marking = Marking.clutch (X := fun _ ↦ OnePoint ℂ) C₁.marking C₂.marking :=
  (rfl)

/-- The mark of `.inl l` in the clutching lies on the component of the mark of `some l` of `C₁`. -/
theorem fst_marking_point_clutch_inl (l : L₁) :
    ((C₁.clutch C₂).marking.point (.inl l)).1 = .inl (C₁.marking.point (some l)).1 := by
  rw [clutch_marking, Marking.point_clutch_inl]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

/-- The mark of `.inl l` in the clutching is at the position of the mark of `some l` of `C₁`. -/
theorem snd_marking_point_clutch_inl (l : L₁) :
    ((C₁.clutch C₂).marking.point (.inl l)).2 = (C₁.marking.point (some l)).2 := by
  rw [clutch_marking, Marking.point_clutch_inl]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

/-- The mark of `.inr l` in the clutching lies on the component of the mark of `some l` of `C₂`. -/
theorem fst_marking_point_clutch_inr (l : L₂) :
    ((C₁.clutch C₂).marking.point (.inr l)).1 = .inr (C₂.marking.point (some l)).1 := by
  rw [clutch_marking, Marking.point_clutch_inr]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

/-- The mark of `.inr l` in the clutching is at the position of the mark of `some l` of `C₂`. -/
theorem snd_marking_point_clutch_inr (l : L₂) :
    ((C₁.clutch C₂).marking.point (.inr l)).2 = (C₂.marking.point (some l)).2 := by
  rw [clutch_marking, Marking.point_clutch_inr]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

/-! ### The nodes of the clutching

These lemmas are not `@[simp]`: `clutch` is reducible, so `simp` sees through
`(C₁.clutch C₂).data` to Tau Ceti's external clutching, whose own simp lemmas then apply. -/

/-- The first point of the new node `none` of the clutching is the glued mark `none` of `C₁`, on
the image of its component. -/
theorem flagPoint_clutch_none_false :
    flagPoint (C₁.clutch C₂).data (none, false) =
      ⟨.inl (C₁.marking.point none).1, (C₁.marking.point none).2⟩ := by
  rw [clutch_data, NodalGluing.flagPoint_clutch_none_false]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

/-- The second point of the new node `none` of the clutching is the glued mark `none` of `C₂`, on
the image of its component. -/
theorem flagPoint_clutch_none_true :
    flagPoint (C₁.clutch C₂).data (none, true) =
      ⟨.inr (C₂.marking.point none).1, (C₂.marking.point none).2⟩ := by
  rw [clutch_data, NodalGluing.flagPoint_clutch_none_true]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

/-- Each node `f` of `C₁` is the node `some (.inl f)` of the clutching, with both its points at
the same positions, on the images of the same components. -/
theorem flagPoint_clutch_some_inl (f : C₁.Flag) (b : Bool) :
    flagPoint (C₁.clutch C₂).data (some (.inl f), b) =
      ⟨.inl (flagPoint C₁.data (f, b)).1, (flagPoint C₁.data (f, b)).2⟩ := by
  rw [clutch_data, NodalGluing.flagPoint_clutch_some_inl]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

/-- Each node `f` of `C₂` is the node `some (.inr f)` of the clutching, with both its points at
the same positions, on the images of the same components. -/
theorem flagPoint_clutch_some_inr (f : C₂.Flag) (b : Bool) :
    flagPoint (C₁.clutch C₂).data (some (.inr f), b) =
      ⟨.inr (flagPoint C₂.data (f, b)).1, (flagPoint C₂.data (f, b)).2⟩ := by
  rw [clutch_data, NodalGluing.flagPoint_clutch_some_inr]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

/-- **The special points of a component of `C₁` in the clutching** are its special points in
`C₁`: the glued mark `none` becomes a point of the new node. -/
theorem specialPoints_clutch_inl (u : C₁.V) :
    (C₁.clutch C₂).marking.specialPoints (.inl u) = C₁.marking.specialPoints u := by
  rw [clutch_marking, Marking.specialPoints_selfClutch]
  ext x
  simp only [Marking.mem_specialPoints_iff, flagPointSet_sum]
  simpa [Sigma.map, Sigma.ext_iff, Option.exists] using or_congr_right or_comm

/-- **The special points of a component of `C₂` in the clutching** are its special points in
`C₂`: the glued mark `none` becomes a point of the new node. -/
theorem specialPoints_clutch_inr (w : C₂.V) :
    (C₁.clutch C₂).marking.specialPoints (.inr w) = C₂.marking.specialPoints w := by
  rw [clutch_marking, Marking.specialPoints_selfClutch]
  ext x
  simp only [Marking.mem_specialPoints_iff, flagPointSet_sum]
  simpa [Sigma.map, Sigma.ext_iff, Option.exists] using or_congr_right or_comm

/-- **The clutching of two trees of spheres is stable exactly when both trees are.** -/
theorem isStable_clutch_iff [Fintype L₁] [Fintype L₂] :
    (C₁.clutch C₂).IsStable ↔ C₁.IsStable ∧ C₂.IsStable := by
  have h := isStable_dualGraph_clutch_iff (X := fun _ ↦ OnePoint ℂ) (fun _ : C₁.V ↦ 0)
    (fun _ : C₂.V ↦ 0) C₁.marking
    C₂.marking
  rw [Sum.elim_lam_const_lam_const] at h
  rw [isStable_def, isStable_def, isStable_def]
  exact h

/-- The clutching of two stable trees of spheres is stable. -/
theorem IsStable.clutch [Fintype L₁] [Fintype L₂] (h₁ : C₁.IsStable) (h₂ : C₂.IsStable) :
    (C₁.clutch C₂).IsStable :=
  (isStable_clutch_iff C₁ C₂).2 ⟨h₁, h₂⟩


/-! ### The dual tree of the clutching

`clutch` is reducible, so `simp` sees through `(C₁.clutch C₂).data` to Tau Ceti's external
clutching. Tau Ceti's betweenness and distance lemmas for it need tree hypotheses and are not
simp lemmas, so the simp lemmas below are stated with the external clutching on the left, the
form `simp` reaches, and they still apply by `rw` to goals written with `(C₁.clutch C₂).data`. -/

/-- **Between two components of `C₁` lie only components of `C₁`**: in the dual tree of the
clutching, the components between `.inl a` and `.inl b` are the images of those between `a` and
`b` in `C₁`. -/
theorem isBetween_serreGraph_clutch_inl_inl_iff {a b : C₁.V} {y : (C₁.clutch C₂).V} :
    (serreGraph (C₁.clutch C₂).data).IsBetween (.inl a) y (.inl b) ↔
      ∃ x, (serreGraph C₁.data).IsBetween a x b ∧ .inl x = y :=
  NodalGluing.isBetween_serreGraph_clutch_inl_inl_iff (X := fun _ ↦ OnePoint ℂ)
    C₁.isTree.isAcyclic C₂.isTree.isAcyclic (C₁.isTree.nonempty_path _ _)

/-- **Betweenness among components of `C₁`** is the same in the clutching as in `C₁`. -/
@[simp]
theorem isBetween_serreGraph_clutch_inl_inl_inl_iff {a x b : C₁.V} :
    (serreGraph (C₁.data.clutch (X := fun _ ↦ OnePoint ℂ) C₂.data C₁.marking
        C₂.marking)).IsBetween (.inl a) (.inl x) (.inl b) ↔
      (serreGraph C₁.data).IsBetween a x b :=
  NodalGluing.isBetween_serreGraph_clutch_inl_inl_inl_iff (X := fun _ ↦ OnePoint ℂ)
    C₁.isTree.isAcyclic C₂.isTree.isAcyclic (C₁.isTree.nonempty_path _ _)

/-- **Distances between components of `C₁`** are the same in the clutching as in `C₁`. -/
@[simp]
theorem dist_serreGraph_clutch_inl_inl (a b : C₁.V) :
    (serreGraph (C₁.data.clutch (X := fun _ ↦ OnePoint ℂ) C₂.data C₁.marking
        C₂.marking)).dist (.inl a) (.inl b) = (serreGraph C₁.data).dist a b :=
  NodalGluing.dist_serreGraph_clutch_inl_inl (X := fun _ ↦ OnePoint ℂ) C₁.isTree.isAcyclic
    C₂.isTree.isAcyclic (C₁.isTree.nonempty_path a b)

/-- **Between two components of `C₂` lie only components of `C₂`**: in the dual tree of the
clutching, the components between `.inr a` and `.inr b` are the images of those between `a` and
`b` in `C₂`. -/
theorem isBetween_serreGraph_clutch_inr_inr_iff {a b : C₂.V} {y : (C₁.clutch C₂).V} :
    (serreGraph (C₁.clutch C₂).data).IsBetween (.inr a) y (.inr b) ↔
      ∃ x, (serreGraph C₂.data).IsBetween a x b ∧ .inr x = y :=
  NodalGluing.isBetween_serreGraph_clutch_inr_inr_iff (X := fun _ ↦ OnePoint ℂ)
    C₁.isTree.isAcyclic C₂.isTree.isAcyclic (C₂.isTree.nonempty_path _ _)

/-- **Betweenness among components of `C₂`** is the same in the clutching as in `C₂`. -/
@[simp]
theorem isBetween_serreGraph_clutch_inr_inr_inr_iff {a x b : C₂.V} :
    (serreGraph (C₁.data.clutch (X := fun _ ↦ OnePoint ℂ) C₂.data C₁.marking
        C₂.marking)).IsBetween (.inr a) (.inr x) (.inr b) ↔
      (serreGraph C₂.data).IsBetween a x b :=
  NodalGluing.isBetween_serreGraph_clutch_inr_inr_inr_iff (X := fun _ ↦ OnePoint ℂ)
    C₁.isTree.isAcyclic C₂.isTree.isAcyclic (C₂.isTree.nonempty_path _ _)

/-- **Distances between components of `C₂`** are the same in the clutching as in `C₂`. -/
@[simp]
theorem dist_serreGraph_clutch_inr_inr (a b : C₂.V) :
    (serreGraph (C₁.data.clutch (X := fun _ ↦ OnePoint ℂ) C₂.data C₁.marking
        C₂.marking)).dist (.inr a) (.inr b) = (serreGraph C₂.data).dist a b :=
  NodalGluing.dist_serreGraph_clutch_inr_inr (X := fun _ ↦ OnePoint ℂ) C₁.isTree.isAcyclic
    C₂.isTree.isAcyclic (C₂.isTree.nonempty_path a b)

/-- **Between a component of `C₁` and a component of `C₂`** lie, in the dual tree of the
clutching, the images of the components between `a` and the component of the glued mark `none` in
`C₁`, and those of the components between the component of the glued mark `none` and `w` in
`C₂`. -/
theorem isBetween_serreGraph_clutch_inl_inr_iff {a : C₁.V} {w : C₂.V} {y : (C₁.clutch C₂).V} :
    (serreGraph (C₁.clutch C₂).data).IsBetween (.inl a) y (.inr w) ↔
      (∃ x, (serreGraph C₁.data).IsBetween a x (C₁.marking.point none).1 ∧ .inl x = y) ∨
        ∃ x, (serreGraph C₂.data).IsBetween (C₂.marking.point none).1 x w ∧ .inr x = y :=
  NodalGluing.isBetween_serreGraph_clutch_inl_inr_iff (X := fun _ ↦ OnePoint ℂ) C₁.isTree
    C₂.isTree

/-- **Between a component of `C₂` and a component of `C₁`** lie, in the dual tree of the
clutching, the images of the components between `a` and the component of the glued mark `none` in
`C₂`, and those of the components between the component of the glued mark `none` and `w` in
`C₁`. -/
theorem isBetween_serreGraph_clutch_inr_inl_iff {a : C₂.V} {w : C₁.V} {y : (C₁.clutch C₂).V} :
    (serreGraph (C₁.clutch C₂).data).IsBetween (.inr a) y (.inl w) ↔
      (∃ x, (serreGraph C₂.data).IsBetween a x (C₂.marking.point none).1 ∧ .inr x = y) ∨
        ∃ x, (serreGraph C₁.data).IsBetween (C₁.marking.point none).1 x w ∧ .inl x = y :=
  NodalGluing.isBetween_serreGraph_clutch_inr_inl_iff (X := fun _ ↦ OnePoint ℂ) C₁.isTree
    C₂.isTree

/-- A component `x` of `C₁` lies between `.inl a` and a component of `C₂` in the clutching
exactly when it lies between `a` and the component of the glued mark `none` in `C₁`. -/
@[simp]
theorem isBetween_serreGraph_clutch_inl_inl_inr_iff {a x : C₁.V} {w : C₂.V} :
    (serreGraph (C₁.data.clutch (X := fun _ ↦ OnePoint ℂ) C₂.data C₁.marking
        C₂.marking)).IsBetween (.inl a) (.inl x) (.inr w) ↔
      (serreGraph C₁.data).IsBetween a x (C₁.marking.point none).1 :=
  NodalGluing.isBetween_serreGraph_clutch_inl_inl_inr_iff (X := fun _ ↦ OnePoint ℂ) C₁.isTree
    C₂.isTree

/-- A component `x` of `C₂` lies between a component of `C₁` and `.inr w` in the clutching
exactly when it lies between the component of the glued mark `none` and `w` in `C₂`. -/
@[simp]
theorem isBetween_serreGraph_clutch_inl_inr_inr_iff {a : C₁.V} {x w : C₂.V} :
    (serreGraph (C₁.data.clutch (X := fun _ ↦ OnePoint ℂ) C₂.data C₁.marking
        C₂.marking)).IsBetween (.inl a) (.inr x) (.inr w) ↔
      (serreGraph C₂.data).IsBetween (C₂.marking.point none).1 x w :=
  NodalGluing.isBetween_serreGraph_clutch_inl_inr_inr_iff (X := fun _ ↦ OnePoint ℂ) C₁.isTree
    C₂.isTree

/-- A component `x` of `C₂` lies between `.inr a` and a component of `C₁` in the clutching
exactly when it lies between `a` and the component of the glued mark `none` in `C₂`. -/
@[simp]
theorem isBetween_serreGraph_clutch_inr_inr_inl_iff {a x : C₂.V} {w : C₁.V} :
    (serreGraph (C₁.data.clutch (X := fun _ ↦ OnePoint ℂ) C₂.data C₁.marking
        C₂.marking)).IsBetween (.inr a) (.inr x) (.inl w) ↔
      (serreGraph C₂.data).IsBetween a x (C₂.marking.point none).1 :=
  NodalGluing.isBetween_serreGraph_clutch_inr_inr_inl_iff (X := fun _ ↦ OnePoint ℂ) C₁.isTree
    C₂.isTree

/-- A component `x` of `C₁` lies between a component of `C₂` and `.inl w` in the clutching
exactly when it lies between the component of the glued mark `none` and `w` in `C₁`. -/
@[simp]
theorem isBetween_serreGraph_clutch_inr_inl_inl_iff {a : C₂.V} {x w : C₁.V} :
    (serreGraph (C₁.data.clutch (X := fun _ ↦ OnePoint ℂ) C₂.data C₁.marking
        C₂.marking)).IsBetween (.inr a) (.inl x) (.inl w) ↔
      (serreGraph C₁.data).IsBetween (C₁.marking.point none).1 x w :=
  NodalGluing.isBetween_serreGraph_clutch_inr_inl_inl_iff (X := fun _ ↦ OnePoint ℂ) C₁.isTree
    C₂.isTree

/-- **The path from a component of `C₁` to a component of `C₂` runs through the glued mark.** In
the dual tree of the clutching, the component of the mark `none` of `C₁` lies between `.inl a`
and `.inr w`. -/
theorem isBetween_serreGraph_clutch_inl_inr (a : C₁.V) (w : C₂.V) :
    (serreGraph (C₁.clutch C₂).data).IsBetween (.inl a) (.inl (C₁.marking.point none).1)
      (.inr w) :=
  (isBetween_serreGraph_clutch_inl_inl_inr_iff C₁ C₂).2
    (SerreGraph.isBetween_right (C₁.isTree.nonempty_path _ _))

/-- **The path from a component of `C₂` to a component of `C₁` runs through the glued mark.** In
the dual tree of the clutching, the component of the mark `none` of `C₂` lies between `.inr a`
and `.inl w`. -/
theorem isBetween_serreGraph_clutch_inr_inl (a : C₂.V) (w : C₁.V) :
    (serreGraph (C₁.clutch C₂).data).IsBetween (.inr a) (.inr (C₂.marking.point none).1)
      (.inl w) :=
  (isBetween_serreGraph_clutch_inr_inr_inl_iff C₁ C₂).2
    (SerreGraph.isBetween_right (C₂.isTree.nonempty_path _ _))

/-- **Distances from a component of `C₁` to a component of `C₂`**: in the clutching, the distance
from `.inl a` to `.inr w` is the distance from `a` to the component of the glued mark `none` in
`C₁`, plus one for the new node, plus the distance from the component of the glued mark `none` to
`w` in `C₂`. -/
@[simp]
theorem dist_serreGraph_clutch_inl_inr (a : C₁.V) (w : C₂.V) :
    (serreGraph (C₁.data.clutch (X := fun _ ↦ OnePoint ℂ) C₂.data C₁.marking
        C₂.marking)).dist (.inl a) (.inr w) =
      (serreGraph C₁.data).dist a (C₁.marking.point none).1 + 1 +
        (serreGraph C₂.data).dist (C₂.marking.point none).1 w :=
  NodalGluing.dist_serreGraph_clutch_inl_inr (X := fun _ ↦ OnePoint ℂ) C₁.isTree C₂.isTree a w

/-- **Distances from a component of `C₂` to a component of `C₁`**: in the clutching, the distance
from `.inr a` to `.inl w` is the distance from `a` to the component of the glued mark `none` in
`C₂`, plus one for the new node, plus the distance from the component of the glued mark `none` to
`w` in `C₁`. -/
@[simp]
theorem dist_serreGraph_clutch_inr_inl (a : C₂.V) (w : C₁.V) :
    (serreGraph (C₁.data.clutch (X := fun _ ↦ OnePoint ℂ) C₂.data C₁.marking
        C₂.marking)).dist (.inr a) (.inl w) =
      (serreGraph C₂.data).dist a (C₂.marking.point none).1 + 1 +
        (serreGraph C₁.data).dist (C₁.marking.point none).1 w :=
  NodalGluing.dist_serreGraph_clutch_inr_inl (X := fun _ ↦ OnePoint ℂ) C₁.isTree C₂.isTree a w

/-! ### Projections of the marks in the clutching -/

section PointToward

/-- **Between components of `C₁`, the flag points of the clutching are those of `C₁`.** -/
@[simp]
theorem flagPointToward_clutch_inl_inl (u w : C₁.V) :
    (C₁.clutch C₂).flagPointToward (.inl u) (.inl w) = C₁.flagPointToward u w := by
  by_cases huw : u = w
  · rw [huw, flagPointToward_self, flagPointToward_self]
  refine flagPointToward_eq_apply_flagPointToward huw
    (fun e ↦ (some (.inl e.1), e.2)) id (fun e hes _ ↦ ?_)
    (fun _ _ hec ↦ (crosses_serreGraph_clutch_inl_inl_iff C₁.isTree.isAcyclic C₂.isTree.isAcyclic
      (C₁.isTree.nonempty_path _ _)).2 hec)
    (fun e _ _ ↦ ?_)
  · rw [← hes]
    exact serreGraph_src_clutch_some_inl (X := fun _ ↦ OnePoint ℂ)
      (d₂ := C₂.data) C₁.marking C₂.marking e
  · rw [flagPoint_clutch_some_inl]
    -- The two sides agree by eta for the pair `e`.
    rfl

/-- **Between components of `C₂`, the flag points of the clutching are those of `C₂`.** -/
@[simp]
theorem flagPointToward_clutch_inr_inr (u w : C₂.V) :
    (C₁.clutch C₂).flagPointToward (.inr u) (.inr w) = C₂.flagPointToward u w := by
  by_cases huw : u = w
  · rw [huw, flagPointToward_self, flagPointToward_self]
  refine flagPointToward_eq_apply_flagPointToward huw
    (fun e ↦ (some (.inr e.1), e.2)) id (fun e hes _ ↦ ?_)
    (fun _ _ hec ↦ (crosses_serreGraph_clutch_inr_inr_iff C₁.isTree.isAcyclic C₂.isTree.isAcyclic
      (C₂.isTree.nonempty_path _ _)).2 hec)
    (fun e _ _ ↦ ?_)
  · rw [← hes]
    exact serreGraph_src_clutch_some_inr (X := fun _ ↦ OnePoint ℂ)
      (d₁ := C₁.data) C₁.marking C₂.marking e
  · rw [flagPoint_clutch_some_inr]
    -- The two sides agree by eta for the pair `e`.
    rfl

/-- **Onto a component of `C₁`, a mark of `C₁` projects in the clutching as in `C₁`.** -/
@[simp]
theorem pointToward_clutch_inl_inl (v : C₁.V) (l : L₁) :
    (C₁.clutch C₂).pointToward (.inl v) (.inl l) = C₁.pointToward v (some l) := by
  by_cases hv : (C₁.marking.point (some l)).1 = v
  · rw [C₁.pointToward_of_fst_eq hv,
      pointToward_of_fst_eq (by rw [fst_marking_point_clutch_inl, hv]),
      snd_marking_point_clutch_inl]
  rw [C₁.pointToward_of_fst_ne hv, pointToward_of_fst_ne (by
      rwa [fst_marking_point_clutch_inl, Ne, Sum.inl.injEq]),
    fst_marking_point_clutch_inl, flagPointToward_clutch_inl_inl]

/-- **Onto a component of `C₂`, a mark of `C₂` projects in the clutching as in `C₂`.** -/
@[simp]
theorem pointToward_clutch_inr_inr (v : C₂.V) (l : L₂) :
    (C₁.clutch C₂).pointToward (.inr v) (.inr l) = C₂.pointToward v (some l) := by
  by_cases hv : (C₂.marking.point (some l)).1 = v
  · rw [C₂.pointToward_of_fst_eq hv,
      pointToward_of_fst_eq (by rw [fst_marking_point_clutch_inr, hv]),
      snd_marking_point_clutch_inr]
  rw [C₂.pointToward_of_fst_ne hv, pointToward_of_fst_ne (by
      rwa [fst_marking_point_clutch_inr, Ne, Sum.inr.injEq]),
    fst_marking_point_clutch_inr, flagPointToward_clutch_inr_inr]

/-- **From a component of `C₁` toward a component of `C₂`, the flag point of the clutching is
the projection of the glued mark `none` in `C₁`**: the flag point on `v` toward the component of
that mark in `C₁`, or the position of that mark where it lies on `v`. -/
@[simp]
theorem flagPointToward_clutch_inl_inr (v : C₁.V) (w : C₂.V) :
    (C₁.clutch C₂).flagPointToward (.inl v) (.inr w) = C₁.pointToward v none := by
  by_cases hv : (C₁.marking.point none).1 = v
  · have hs : (serreGraph (C₁.clutch C₂).data).src (none, false) = .inl v := by
      rw [serreGraph_src_clutch_none_false, hv]
    rw [C₁.pointToward_of_fst_eq hv,
      flagPointToward_eq_flagPoint hs (crosses_serreGraph_clutch_inl_inr_none C₁.isTree C₂.isTree
        _ _), flagPoint_clutch_none_false]
  rw [C₁.pointToward_of_fst_ne hv, ← flagPointToward_clutch_inl_inl C₁ C₂]
  exact flagPointToward_eq_of_isBetween (by rwa [Ne, Sum.inl.injEq, eq_comm])
    (isBetween_serreGraph_clutch_inl_inr C₁ C₂ v w)

/-- **From a component of `C₂` toward a component of `C₁`, the flag point of the clutching is
the projection of the glued mark `none` in `C₂`**: the flag point on `v` toward the component of
that mark in `C₂`, or the position of that mark where it lies on `v`. -/
@[simp]
theorem flagPointToward_clutch_inr_inl (v : C₂.V) (w : C₁.V) :
    (C₁.clutch C₂).flagPointToward (.inr v) (.inl w) = C₂.pointToward v none := by
  by_cases hv : (C₂.marking.point none).1 = v
  · have hs : (serreGraph (C₁.clutch C₂).data).src (none, true) = .inr v := by
      rw [serreGraph_src_clutch_none_true, hv]
    rw [C₂.pointToward_of_fst_eq hv,
      flagPointToward_eq_flagPoint hs (crosses_serreGraph_clutch_inr_inl_none C₁.isTree C₂.isTree
        _ _), flagPoint_clutch_none_true]
  rw [C₂.pointToward_of_fst_ne hv, ← flagPointToward_clutch_inr_inr C₁ C₂]
  exact flagPointToward_eq_of_isBetween (by rwa [Ne, Sum.inr.injEq, eq_comm])
    (isBetween_serreGraph_clutch_inr_inl C₁ C₂ v w)

/-- **Onto a component of `C₁`, a mark of `C₂` projects in the clutching where the glued mark
`none` projects in `C₁`.** -/
@[simp]
theorem pointToward_clutch_inl_inr (v : C₁.V) (l : L₂) :
    (C₁.clutch C₂).pointToward (.inl v) (.inr l) = C₁.pointToward v none := by
  rw [pointToward_of_fst_ne (by rw [fst_marking_point_clutch_inr]; exact Sum.inr_ne_inl),
    fst_marking_point_clutch_inr, flagPointToward_clutch_inl_inr]

/-- **Onto a component of `C₂`, a mark of `C₁` projects in the clutching where the glued mark
`none` projects in `C₂`.** -/
@[simp]
theorem pointToward_clutch_inr_inl (v : C₂.V) (l : L₁) :
    (C₁.clutch C₂).pointToward (.inr v) (.inl l) = C₂.pointToward v none := by
  rw [pointToward_of_fst_ne (by rw [fst_marking_point_clutch_inl]; exact Sum.inl_ne_inr),
    fst_marking_point_clutch_inl, flagPointToward_clutch_inr_inl]

end PointToward

/-! ### Cross ratios of the clutching -/

section CrossRatios

/-- **Cross ratios of the clutching with at most one label of `C₂`.** Let `q'` be the quadruple of
labels of `C₁` obtained from `q` by sending each `.inl l` to `some l` and a label of `C₂` to
`none`; that it is injective says that at most one label of `q` is a label of `C₂`. Then the cross
ratio of `q` in the clutching is the cross ratio of `q'` in `C₁`. -/
theorem crossRatios_clutch_of_inl {q : Fin 4 ↪ L₁ ⊕ L₂} {q' : Fin 4 ↪ Option L₁}
    (hq : ∀ k, q' k = Sum.elim some (fun _ ↦ none) (q k)) :
    (C₁.clutch C₂).crossRatios q = C₁.crossRatios q' :=
  C₁.crossRatios_eq_of_pointToward_eq Sum.inl fun v k ↦ by
    rw [hq]
    rcases q k with l | l
    · exact pointToward_clutch_inl_inl C₁ C₂ v l
    · exact pointToward_clutch_inl_inr C₁ C₂ v l

/-- **Cross ratios of the clutching with at most one label of `C₁`.** Let `q'` be the quadruple of
labels of `C₂` obtained from `q` by sending each `.inr l` to `some l` and a label of `C₁` to
`none`; that it is injective says that at most one label of `q` is a label of `C₁`. Then the cross
ratio of `q` in the clutching is the cross ratio of `q'` in `C₂`. -/
theorem crossRatios_clutch_of_inr {q : Fin 4 ↪ L₁ ⊕ L₂} {q' : Fin 4 ↪ Option L₂}
    (hq : ∀ k, q' k = Sum.elim (fun _ ↦ none) some (q k)) :
    (C₁.clutch C₂).crossRatios q = C₂.crossRatios q' :=
  C₂.crossRatios_eq_of_pointToward_eq Sum.inr fun v k ↦ by
    rw [hq]
    rcases q k with l | l
    · exact pointToward_clutch_inr_inl C₁ C₂ v l
    · exact pointToward_clutch_inr_inr C₁ C₂ v l

/-- **Cross ratios of the clutching with two labels of each tree.** If the labels of `q` at the
positions `k ≠ l` are labels of `C₁` and the other two are labels of `C₂`, the cross ratio of `q`
in the clutching is `OnePoint.crossRatioOfPair ℂ k l`, which is also its value at the
complementary pair of positions (`OnePoint.crossRatioOfPair_eq_of_pairwise_ne`). -/
theorem crossRatios_clutch_eq_crossRatioOfPair {q : Fin 4 ↪ L₁ ⊕ L₂} {k l : Fin 4} (hkl : k ≠ l)
    {a b : L₁} (hk : q k = .inl a) (hl : q l = .inl b)
    (hr : ∀ m, m ≠ k → m ≠ l → ∃ c, q m = .inr c) :
    (C₁.clutch C₂).crossRatios q = OnePoint.crossRatioOfPair ℂ k l := by
  -- The two other positions.
  have hpos : ∀ k l : Fin 4, k ≠ l → ∃ m n : Fin 4, m ≠ n ∧ m ≠ k ∧ m ≠ l ∧ n ≠ k ∧ n ≠ l ∧
      ∀ i, i = k ∨ i = l ∨ i = m ∨ i = n := by
    decide
  obtain ⟨m, n, hmn, hmk, hml, hnk, hnl, hcover⟩ := hpos k l hkl
  have hab : a ≠ b := fun h ↦ hkl (q.injective (by rw [hk, hl, h]))
  -- A component of `C₁` on which `some a`, `some b` and `none` project to distinct points.
  let t : Fin 3 ↪ Option L₁ :=
    ⟨![some a, some b, none], Fin.injective_three_iff.2 (by simp [hab])⟩
  obtain ⟨v, hv⟩ := C₁.exists_injective_pointToward t
  have h01 : C₁.pointToward v (some a) ≠ C₁.pointToward v (some b) :=
    (Fin.injective_three_iff.1 hv).1
  have h02 : C₁.pointToward v (some a) ≠ C₁.pointToward v none :=
    (Fin.injective_three_iff.1 hv).2.1
  have h12 : C₁.pointToward v (some b) ≠ C₁.pointToward v none :=
    (Fin.injective_three_iff.1 hv).2.2
  have xo (i : Fin 4) (hik : i ≠ k) (hil : i ≠ l) :
      (C₁.clutch C₂).pointToward (.inl v) (q i) = C₁.pointToward v none := by
    obtain ⟨c, hc⟩ := hr i hik hil
    rw [hc, pointToward_clutch_inl_inr]
  -- Away from `m`, the projections are those of `some a`, `some b` and `none`.
  have cls (i : Fin 4) (hi : i ≠ m) :
      (i = k ∧ (C₁.clutch C₂).pointToward (.inl v) (q i) = C₁.pointToward v (some a)) ∨
      (i = l ∧ (C₁.clutch C₂).pointToward (.inl v) (q i) = C₁.pointToward v (some b)) ∨
      (i = n ∧ (C₁.clutch C₂).pointToward (.inl v) (q i) = C₁.pointToward v none) := by
    rcases hcover i with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, by rw [hk, pointToward_clutch_inl_inl]⟩
    · exact .inr (.inl ⟨rfl, by rw [hl, pointToward_clutch_inl_inl]⟩)
    · exact absurd rfl hi
    · exact .inr (.inr ⟨rfl, xo i hnk hnl⟩)
  have hinj : InjOn (fun i ↦ (C₁.clutch C₂).pointToward (.inl v) (q i)) {m}ᶜ := by
    intro i hi j hj hij
    simp only [mem_compl_iff, mem_singleton_iff] at hi hj hij
    rcases cls i hi with ⟨rfl, hi'⟩ | ⟨rfl, hi'⟩ | ⟨rfl, hi'⟩ <;>
      rcases cls j hj with ⟨rfl, hj'⟩ | ⟨rfl, hj'⟩ | ⟨rfl, hj'⟩ <;>
      first
        | rfl
        | (rw [hi', hj'] at hij
           first
             | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h12
             | exact absurd hij.symm h01 | exact absurd hij.symm h02
             | exact absurd hij.symm h12)
  rw [crossRatios_eq_crossRatioExtend hinj.noThreeCoincide,
    OnePoint.crossRatioExtend_eq_crossRatioOfPair hmn (by rw [xo m hmk hml, xo n hnk hnl])
      hinj.noThreeCoincide,
    OnePoint.crossRatioOfPair_eq_of_pairwise_ne hmn hmk hml hnk hnl hkl]

end CrossRatios
end TreeCurve

end SymplecticGeometry.StableCurve

end
