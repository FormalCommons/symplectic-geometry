/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Embedding
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Iso
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Graph.Serre.Leaf
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Logic.Embedding.Option

/-!
# Projections of the marks onto the components of a tree of spheres

For components `u ≠ w` of a tree of spheres, `TreeCurve.flagPointToward u w` is the flag point on
`u` of the branch `TreeCurve.dartToward` out of `u`, which starts the path in the tree from `u` to
`w`: the branch crossed from `u` to `w` as in `TauCeti.SerreGraph.Crosses`. A point `x` of the
glued curve projects onto a component `v`, `TreeCurve.pointTowardPoint v x`: to its position on
`v` when it lies on `v`, and otherwise to the flag point on `v` toward a component that it lies
on. At a node both ends give the same value, since the flag point on either end toward the other
is the point of the node on it. These projections determine the point
(`TreeCurve.eq_of_forall_pointTowardPoint_eq`): a point on `w` that projects onto `w` as a point
on `u ≠ w` does is the node of the branch out of `w` toward `u`, and the other end of that node is
one step closer to `u`. For a label `i`, `TreeCurve.pointToward v i` is the projection of the mark
of `i` onto `v`. Each special point of `v` is a flag point toward another component or the
projection of a mark onto it
(`TreeCurve.exists_flagPointToward_eq_or_exists_pointToward_eq`). Onto a
component that lies between the components of two marks, the projections of these marks are
distinct, so onto the median of the components of three marks
(`TauCeti.SerreGraph.IsTree.existsUnique_isBetween`) the three projections are pairwise distinct.
Three labels see at most one component in this sense (`TreeCurve.eq_of_injective_pointToward`): on
two components `v ≠ w`, every mark projects onto `v` at the flag point of the branch towards `w`
or onto `w` at the flag point of the branch towards `v` (`TreeCurve.pointToward_eq_flagPoint_or`),
so two of three marks would project to the same point on one of them. So the median is the
component `TreeCurve.median` seen by the three labels, which the cross ratios of
`StableCurve/Tree/CrossRatios.lean` use.
The flag points depend only on the gluing data, so the tree `TreeCurve.withMarking C m` with
another marking keeps them, and its projections are computed from the points of `m` and the flag
points of `C`.

An isomorphism `e : C.Iso C'` carries each component `v` onto the component
`e.toIso.vertexEquiv v` by a biholomorphism of the sphere
(`TauCeti.NodalGluing.Iso.componentDiffeomorph`), and the paths in the two trees correspond
(`TauCeti.NodalGluing.Iso.crosses_branchEquiv_iff`). So it carries the projections of the points
of the glued curve onto `v`, and in particular those of the marks, to the projections of their
images onto the image of `v`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.dartToward`: the branch out of a component toward
  another.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPointToward`: the flag point on a component
  toward another.
* `SymplecticGeometry.StableCurve.TreeCurve.pointTowardPoint`: the projection of a point of the
  glued curve onto a component.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward`: the projection of a mark onto a
  component.
* `SymplecticGeometry.StableCurve.TreeCurve.median`: the component seen by three labels.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_eq_flagPoint_iff`: the projection of a mark
  onto a component is the flag point of a branch exactly when the path towards the mark uses it.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPointToward_eq_apply_flagPointToward`: if a
  map of branches into another tree sends each branch out of `u` toward `w` to a branch out of `u'`
  toward `w'`, and its flag point to the new one's up to a map `h` of positions, then `h` carries
  the flag point on `u` toward `w` to the flag point on `u'` toward `w'`.
* `SymplecticGeometry.StableCurve.TreeCurve.isBetween_iff_flagPointToward_ne`: a component lies
  between two others exactly when its flag points toward them differ.
* `TreeCurve.exists_flagPointToward_eq_and_forall_flagPointToward_eq`:
  the components beyond a branch out of `v` include one with a single node, whose flag points
  toward all other components agree.
* `SymplecticGeometry.StableCurve.TreeCurve.eq_of_forall_pointTowardPoint_eq`: a point of the
  glued curve is determined by its projections onto the components.
* `SymplecticGeometry.StableCurve.TreeCurve.three_le_encard_specialPoints_of_injective_pointToward`:
  a component onto which three marks project to pairwise distinct points has at least three
  special points.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_ne_of_isBetween`: projections onto a
  component between two marks are distinct.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_fst_ne`: distinct marks project to
  distinct points of the component of the first.
* `SymplecticGeometry.StableCurve.TreeCurve.injOn_compl_pointToward_median_init`: for four marks,
  the projections of the first three onto the component they see are pairwise distinct.
* `SymplecticGeometry.StableCurve.TreeCurve.median_withMarking_congr`: two markings of the same
  gluing data whose projections coincide alike see the same component.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_eq_flagPoint_or`: for two components
  `v ≠ w`, every mark projects onto `v` at the flag point of the branch towards `w`, or onto `w` at
  the flag point of the branch towards `v`.
* `SymplecticGeometry.StableCurve.TreeCurve.eq_of_injective_pointToward`: three labels see at most
  one component.
* `SymplecticGeometry.StableCurve.TreeCurve.eq_median_iff`, `isBetween_median`: the component
  seen by three labels is the only one, and it is the median of the components of their marks.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.flagPointToward_vertexEquiv`: an isomorphism carries
  the flag point on a component toward another to the flag point on its image toward the image.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.pointTowardPoint_vertexEquiv`: an isomorphism
  carries the projections of the points of the glued curve onto a component to the projections of
  their images onto its image.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.pointToward_vertexEquiv`: an isomorphism carries
  the projections of the marks onto a component to their projections onto its image.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u} {C : TreeCurve L}

/-! ### Projections of the marks onto the components -/

section PointToward

/-- A component `u` other than `w` is the source of a branch on the path in the tree from `u` to
`w`. -/
theorem exists_crosses_of_ne {u w : C.V} (h : u ≠ w) :
    ∃ e, (serreGraph C.data).src e = u ∧ (serreGraph C.data).Crosses u w e := by
  obtain ⟨e, he, hs⟩ := SerreGraph.exists_crosses_of_isBetween
    (SerreGraph.isBetween_left (C.isTree.nonempty_path u w)) h
  exact ⟨e, hs, he⟩

variable (C) in
/-- **The branch toward a component.** For components `u ≠ w`, the branch out of `u` that starts
the path in the tree from `u` to `w` (`src_dartToward`, `crosses_dartToward`); there is only one
(`eq_dartToward`). -/
def dartToward {u w : C.V} (h : u ≠ w) : (serreGraph C.data).E :=
  (exists_crosses_of_ne h).choose

variable (C) in
/-- The definition of the branch toward a component. -/
theorem dartToward_def {u w : C.V} (h : u ≠ w) :
    C.dartToward h = (exists_crosses_of_ne h).choose :=
  (rfl)

/-- The branch toward `w` leaves `u`. -/
@[simp]
theorem src_dartToward {u w : C.V} (h : u ≠ w) : (serreGraph C.data).src (C.dartToward h) = u :=
  (exists_crosses_of_ne h).choose_spec.1

/-- The branch toward `w` lies on the path in the tree from `u` to `w`. -/
theorem crosses_dartToward {u w : C.V} (h : u ≠ w) :
    (serreGraph C.data).Crosses u w (C.dartToward h) :=
  (exists_crosses_of_ne h).choose_spec.2

/-- A branch out of `u` on the path in the tree from `u` to `w` is the branch toward `w`. -/
theorem eq_dartToward {u w : C.V} (h : u ≠ w) {e : (serreGraph C.data).E}
    (hs : (serreGraph C.data).src e = u) (he : (serreGraph C.data).Crosses u w e) :
    e = C.dartToward h :=
  C.isTree.isAcyclic.eq_of_crosses_of_src_eq he (crosses_dartToward h)
    (hs.trans (src_dartToward h).symm)

variable (C)

/-- **The flag point toward a component.** For two components `u ≠ w`, `C.flagPointToward u w`
is the flag point on `u` of the branch `C.dartToward` out of `u` that starts the path in the tree
from `u` to `w` (`flagPoint_dartToward`, `flagPointToward_eq_flagPoint_iff`). For `u = w` there is
no such branch, and its value `∞` carries no meaning. -/
def flagPointToward (u w : C.V) : OnePoint ℂ :=
  if h : u = w then OnePoint.infty else (flagPoint C.data (C.dartToward h)).2

/-- The definition of the flag point toward a component. -/
theorem flagPointToward_def (u w : C.V) : C.flagPointToward u w =
    if h : u = w then OnePoint.infty else (flagPoint C.data (C.dartToward h)).2 :=
  (rfl)

variable {C}

/-- The flag point of the branch toward `w` is the flag point on `u` toward `w`. -/
theorem flagPoint_dartToward {u w : C.V} (h : u ≠ w) :
    (flagPoint C.data (C.dartToward h)).2 = C.flagPointToward u w := by
  rw [flagPointToward_def, dite_eq_right h]

/-- The flag point of the branch toward `w` is the flag point on `u` toward `w`, as a point of the
component `u`. -/
theorem flagPoint_dartToward_eq_mk {u w : C.V} (h : u ≠ w) :
    flagPoint C.data (C.dartToward h) = ⟨u, C.flagPointToward u w⟩ := by
  rw [flagPoint_eq_mk_of_serreGraph_src_eq (src_dartToward h), flagPoint_dartToward h]

/-- If the branch `e` out of `u` lies on the path in the tree from `u` to `w`, the flag point on
`u` toward `w` is the flag point of `e`. -/
theorem flagPointToward_eq_flagPoint {u w : C.V} {e : (serreGraph C.data).E}
    (hu : (serreGraph C.data).src e = u) (he : (serreGraph C.data).Crosses u w e) :
    C.flagPointToward u w = (flagPoint C.data e).2 := by
  have huw : u ≠ w := by
    rintro rfl
    exact SerreGraph.not_crosses_self _ e he
  rw [← flagPoint_dartToward huw, ← eq_dartToward huw hu he]

/-- The target of the branch toward `w` lies between `u` and `w`. -/
theorem isBetween_tgt_dartToward {u w : C.V} (h : u ≠ w) :
    (serreGraph C.data).IsBetween u ((serreGraph C.data).tgt (C.dartToward h)) w :=
  (crosses_dartToward h).isBetween_tgt

/-- The target of the branch toward `w` is one step closer to `w` than `u` is. -/
theorem dist_tgt_dartToward {u w : C.V} (h : u ≠ w) :
    (serreGraph C.data).dist ((serreGraph C.data).tgt (C.dartToward h)) w + 1 =
      (serreGraph C.data).dist u w := by
  have h' := (crosses_dartToward h).dist_src_eq
  rw [src_dartToward] at h'
  exact h'.symm

/-- **The flag point toward a component is characterized by the path in the tree.** For
components `u ≠ w`, the flag point on `u` toward `w` is the flag point of a branch `e` out of `u`
exactly when `e` lies on the path in the tree from `u` to `w`. -/
theorem flagPointToward_eq_flagPoint_iff {u w : C.V} {e : (serreGraph C.data).E}
    (huw : u ≠ w) (hu : (serreGraph C.data).src e = u) :
    C.flagPointToward u w = (flagPoint C.data e).2 ↔ (serreGraph C.data).Crosses u w e := by
  refine ⟨fun h ↦ ?_, flagPointToward_eq_flagPoint hu⟩
  obtain rfl : C.dartToward huw = e := flagPoint_injective C.data <| by
    rw [flagPoint_dartToward_eq_mk huw, flagPoint_eq_mk_of_serreGraph_src_eq hu, h]
  exact crosses_dartToward huw

/-- **The flag point toward a component beyond another.** If a component `a ≠ x` lies between `x`
and `w`, the flag point on `x` toward `w` is the flag point on `x` toward `a`. -/
theorem flagPointToward_eq_of_isBetween {x a w : C.V} (hxa : x ≠ a)
    (h : (serreGraph C.data).IsBetween x a w) : C.flagPointToward x w = C.flagPointToward x a := by
  rw [← flagPoint_dartToward hxa, flagPointToward_eq_flagPoint (src_dartToward hxa)
    (h.crosses_of_crosses_left (crosses_dartToward hxa))]

/-- **Carrying the flag point toward a component to another tree.** Let `u ≠ w` be components of
`C` and `u'`, `w'` components of a tree `C'`. Suppose that a map `g` of branches sends each branch
out of `u` on the path from `u` to `w` to a branch out of `u'` on the path from `u'` to `w'`, whose
flag point is the image under `h` of the flag point of the original branch. Then the flag point on
`u'` toward `w'` is the image under `h` of the flag point on `u` toward `w`. -/
theorem flagPointToward_eq_apply_flagPointToward {L' : Type*} {C' : TreeCurve L'} {u w : C.V}
    {u' w' : C'.V} (huw : u ≠ w) (g : (serreGraph C.data).E → (serreGraph C'.data).E)
    (h : OnePoint ℂ → OnePoint ℂ)
    (hsrc : ∀ e, (serreGraph C.data).src e = u → (serreGraph C.data).Crosses u w e →
      (serreGraph C'.data).src (g e) = u')
    (hcr : ∀ e, (serreGraph C.data).src e = u → (serreGraph C.data).Crosses u w e →
      (serreGraph C'.data).Crosses u' w' (g e))
    (hfp : ∀ e, (serreGraph C.data).src e = u → (serreGraph C.data).Crosses u w e →
      (flagPoint C'.data (g e)).2 = h (flagPoint C.data e).2) :
    C'.flagPointToward u' w' = h (C.flagPointToward u w) := by
  have hs := src_dartToward huw
  have hc := crosses_dartToward huw
  rw [← flagPoint_dartToward huw, flagPointToward_eq_flagPoint (hsrc _ hs hc) (hcr _ hs hc),
    hfp _ hs hc]

/-- The flag point of a component toward itself is the junk value `∞`. -/
@[simp]
theorem flagPointToward_self (u : C.V) : C.flagPointToward u u = OnePoint.infty := by
  rw [flagPointToward_def, dite_eq_left rfl]

/-- **Betweenness read off from flag points.** A component `x`, other than `a` and `b`, lies
between `a` and `b` in the tree exactly when the flag points on `x` toward `a` and toward `b`
differ. -/
theorem isBetween_iff_flagPointToward_ne {a x b : C.V} (hxa : x ≠ a) (hxb : x ≠ b) :
    (serreGraph C.data).IsBetween a x b ↔ C.flagPointToward x a ≠ C.flagPointToward x b := by
  have hs := src_dartToward hxa
  rw [← flagPoint_dartToward hxa, ne_comm, Ne, flagPointToward_eq_flagPoint_iff hxb hs]
  exact C.isTree.isAcyclic.isBetween_iff_not_crosses hs (crosses_dartToward hxa)
    (C.isTree.nonempty_path x b)

/-- **A component away from a node sees both of its ends in the same direction.** For a component
`v` that is neither of the two components joined by the node `f`, the flag point on `v` toward
`C.data.snd f` is the flag point toward `C.data.fst f`. -/
theorem flagPointToward_data_snd_of_ne {v : C.V} {f : C.Flag} (hfst : v ≠ C.data.fst f)
    (hsnd : v ≠ C.data.snd f) :
    C.flagPointToward v (C.data.snd f) = C.flagPointToward v (C.data.fst f) := by
  by_contra h
  have hd := (serreGraph C.data).dist_src_tgt_le_one (f, false)
  rw [serreGraph_src_false, serreGraph_tgt_false] at hd
  exact (((isBetween_iff_flagPointToward_ne hfst hsnd).2 (Ne.symm h)).eq_or_eq_of_dist_le_one
    hd).elim hfst hsnd

/-- **A component away from a branch sees both of its ends in the same direction.** For a
component `u` that is neither the source nor the target of the branch `e`, the flag point on `u`
toward the target of `e` is the flag point toward its source. -/
theorem flagPointToward_tgt_of_ne {u : C.V} {e : (serreGraph C.data).E}
    (hsrc : u ≠ (serreGraph C.data).src e) (htgt : u ≠ (serreGraph C.data).tgt e) :
    C.flagPointToward u ((serreGraph C.data).tgt e) =
      C.flagPointToward u ((serreGraph C.data).src e) := by
  obtain ⟨f, _ | _⟩ := e
  · rw [serreGraph_src_false] at hsrc ⊢
    rw [serreGraph_tgt_false] at htgt ⊢
    exact flagPointToward_data_snd_of_ne hsrc htgt
  · rw [serreGraph_src_true] at hsrc ⊢
    rw [serreGraph_tgt_true] at htgt ⊢
    exact (flagPointToward_data_snd_of_ne htgt hsrc).symm

variable (C) in
/-- **The flag point toward the other end of a branch.** The flag point on the source of a branch
`e` toward its target is the flag point of `e`. -/
theorem flagPointToward_src_tgt (e : (serreGraph C.data).E) :
    C.flagPointToward ((serreGraph C.data).src e) ((serreGraph C.data).tgt e) =
      (flagPoint C.data e).2 :=
  flagPointToward_eq_flagPoint rfl (SerreGraph.crosses_src_tgt (C.isTree.isAcyclic.src_ne_tgt e))

/-- The flag point on the first end of a node toward its second end is the point of the node on
the first end. -/
@[simp]
theorem flagPointToward_data_fst_data_snd (f : C.Flag) :
    C.flagPointToward (C.data.fst f) (C.data.snd f) = (fstPoint C.data f).2 := by
  simpa only [serreGraph_src_false, serreGraph_tgt_false, flagPoint_false] using
    C.flagPointToward_src_tgt (f, false)

/-- The flag point on the second end of a node toward its first end is the point of the node on
the second end. -/
@[simp]
theorem flagPointToward_data_snd_data_fst (f : C.Flag) :
    C.flagPointToward (C.data.snd f) (C.data.fst f) = (sndPoint C.data f).2 := by
  simpa only [serreGraph_src_true, serreGraph_tgt_true, flagPoint_true] using
    C.flagPointToward_src_tgt (f, true)

/-- The two points of a node give the same value of the projection onto a component: the position
on the end that is that component, the point of the node on that end seen from the other one, and
the same flag point toward both ends from any other component. -/
private theorem ite_fstPoint_eq_ite_sndPoint (v : C.V) (f : C.Flag) :
    (if (fstPoint C.data f).1 = v then (fstPoint C.data f).2
      else C.flagPointToward v (fstPoint C.data f).1) =
    if (sndPoint C.data f).1 = v then (sndPoint C.data f).2
      else C.flagPointToward v (sndPoint C.data f).1 := by
  rw [fst_fstPoint, fst_sndPoint]
  by_cases hf : C.data.fst f = v
  · subst hf
    simp only [↓reduceIte, (data_fst_ne_data_snd f).symm, flagPointToward_data_fst_data_snd]
  by_cases hs : C.data.snd f = v
  · subst hs
    simp only [hf, ↓reduceIte, flagPointToward_data_snd_data_fst]
  simp only [hf, hs, ↓reduceIte, flagPointToward_data_snd_of_ne (Ne.symm hf) (Ne.symm hs)]

variable (C)

/-- **The projection of a point of the glued curve onto a component.** For a component `v` and a
point `x` of the glued curve, `C.pointTowardPoint v x` is the position of `x` on `v` when `x` is
the image of a point of `v`, and otherwise the flag point on `v` toward the component of a point
over `x`. At a node both points over it give the same value, so this is well defined. At the mark
of a label `i` it is the projection `C.pointToward v i` of that mark
(`pointTowardPoint_mk_marking_point`). -/
def pointTowardPoint (v : C.V) : GluedCurve C.data → OnePoint ℂ :=
  GluedCurve.lift C.data (fun p ↦ if p.1 = v then p.2 else C.flagPointToward v p.1)
    (ite_fstPoint_eq_ite_sndPoint v)

/-- The projection of the image of a point `p` of the normalization onto a component `v`: the
position `p.2` when `p` lies on `v`, and otherwise the flag point on `v` toward the component of
`p`. -/
theorem pointTowardPoint_mk (v : C.V) (p : Σ _ : C.V, OnePoint ℂ) :
    C.pointTowardPoint v (Quotient.mk _ p) =
      if p.1 = v then p.2 else C.flagPointToward v p.1 :=
  GluedCurve.lift_mk _ _ _ p

/-- The projection onto `v` of the image of a point `z` of `v` is `z`. -/
@[simp]
theorem pointTowardPoint_mk_self (v : C.V) (z : OnePoint ℂ) :
    C.pointTowardPoint v (Quotient.mk _ ⟨v, z⟩) = z := by
  simp only [pointTowardPoint_mk, ↓reduceIte]

/-- The projection onto `v` of the image of a point of a component `w ≠ v` is the flag point on
`v` toward `w`. -/
theorem pointTowardPoint_mk_of_ne {v w : C.V} (h : w ≠ v) (z : OnePoint ℂ) :
    C.pointTowardPoint v (Quotient.mk _ ⟨w, z⟩) = C.flagPointToward v w := by
  simp only [pointTowardPoint_mk, h, ↓reduceIte]

variable {C} in
/-- **A point that projects onto `v` away from the flag points lies on `v`.** If the projection
onto a component `v` of a point `x` of the glued curve is a point `z` of `v` that is not a flag
point, then `x` is the image of `z`. -/
theorem eq_mk_of_pointTowardPoint_eq {v : C.V} {z : OnePoint ℂ}
    (hz : (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data) {x : GluedCurve C.data}
    (hx : C.pointTowardPoint v x = z) : x = Quotient.mk _ ⟨v, z⟩ := by
  obtain ⟨⟨w, z'⟩, rfl⟩ := Quotient.exists_rep x
  by_cases hw : w = v
  · subst hw
    rw [pointTowardPoint_mk_self] at hx
    rw [hx]
  · -- Otherwise `z` is the flag point on `v` toward `w`.
    rw [pointTowardPoint_mk_of_ne C hw] at hx
    refine absurd ?_ hz
    rw [flagPointSet_eq_range, ← hx]
    exact ⟨_, flagPoint_dartToward_eq_mk (Ne.symm hw)⟩

/-- The projection onto a component `v` is continuous: it is the identity on the sphere of `v`
and constant on the sphere of every other component. -/
@[fun_prop]
theorem continuous_pointTowardPoint (v : C.V) : Continuous (C.pointTowardPoint v) := by
  refine GluedCurve.continuous_lift _ _ _ (continuous_sigma fun w ↦ ?_)
  by_cases h : w = v
  · simpa only [h, ↓reduceIte] using continuous_id'
  · simpa only [h, ↓reduceIte] using continuous_const

variable {C} in
/-- **Projections of points along a map of components.** Let `f` be an injective map from the
components of `C` to those of `C'`, and `h u` a map of each component `u` of `C` to the sphere
`f u`, such that the flag point on `f u` toward `f w` is the image under `h u` of the flag point
on `u` toward `w`, for all `u ≠ w`. Then the projection onto `f v` of the image of the point
`h w z` of `f w` is the image under `h v` of the projection onto `v` of the image of the point `z`
of `w`. -/
theorem pointTowardPoint_mk_map {L' : Type*} {C' : TreeCurve L'} {f : C.V → C'.V}
    (hf : Function.Injective f) (h : C.V → OnePoint ℂ → OnePoint ℂ)
    (hflag : ∀ {u w : C.V}, u ≠ w → C'.flagPointToward (f u) (f w) = h u (C.flagPointToward u w))
    (v w : C.V) (z : OnePoint ℂ) :
    C'.pointTowardPoint (f v) (Quotient.mk _ ⟨f w, h w z⟩) =
      h v (C.pointTowardPoint v (Quotient.mk _ ⟨w, z⟩)) := by
  by_cases hw : w = v
  · subst hw
    rw [pointTowardPoint_mk_self, pointTowardPoint_mk_self]
  · rw [pointTowardPoint_mk_of_ne _ (hf.ne hw), pointTowardPoint_mk_of_ne _ hw,
      hflag (Ne.symm hw)]

/-- **The projection of a mark onto a component.** For a component `v` and a label `i`,
`C.pointToward v i` is the position of the mark of `i` when that mark lies on `v`; otherwise it is
the flag point on `v` of the branch out of `v` through which the path in the tree leads from `v`
to the component of the mark of `i` (`pointToward_eq_flagPoint_iff`). It is the projection
`pointTowardPoint` of the image of the mark in the glued curve. -/
def pointToward (v : C.V) (i : L) : OnePoint ℂ :=
  C.pointTowardPoint v (Quotient.mk _ (C.marking.point i))

/-- **At a mark, the projection of the point is the projection of the mark.** -/
@[simp]
theorem pointTowardPoint_mk_marking_point (v : C.V) (i : L) :
    C.pointTowardPoint v (Quotient.mk _ (C.marking.point i)) = C.pointToward v i :=
  (rfl)

/-- The definition of the projection of a mark onto a component. -/
theorem pointToward_def (v : C.V) (i : L) : C.pointToward v i =
    if (C.marking.point i).1 = v then (C.marking.point i).2
    else C.flagPointToward v (C.marking.point i).1 :=
  C.pointTowardPoint_mk v _

/-- The projection of the node of `f` onto its first end is the point of `f` on it. -/
@[simp]
theorem pointTowardPoint_nodeOfFlag_fst (f : C.Flag) :
    C.pointTowardPoint (C.data.fst f) (nodeOfFlag C.data f) = (fstPoint C.data f).2 := by
  rw [← mk_fstPoint, fstPoint_def, pointTowardPoint_mk_self]

/-- The projection of the node of `f` onto its second end is the point of `f` on it. -/
@[simp]
theorem pointTowardPoint_nodeOfFlag_snd (f : C.Flag) :
    C.pointTowardPoint (C.data.snd f) (nodeOfFlag C.data f) = (sndPoint C.data f).2 := by
  rw [← mk_sndPoint, sndPoint_def, pointTowardPoint_mk_self]

variable {C} in
/-- **The node is the point of the glued curve that projects onto both ends at the node.** A point
of the glued curve of a tree of spheres whose projection onto the first end of `f` is the point
of `f` there, and whose projection onto the second end is the point of `f` there, is the node
of `f`. -/
theorem eq_nodeOfFlag_of_pointTowardPoint_eq {f : C.Flag} {x : GluedCurve C.data}
    (h₁ : C.pointTowardPoint (C.data.fst f) x = (fstPoint C.data f).2)
    (h₂ : C.pointTowardPoint (C.data.snd f) x = (sndPoint C.data f).2) :
    x = nodeOfFlag C.data f := by
  obtain ⟨⟨w, z⟩, rfl⟩ := Quotient.exists_rep x
  by_cases hw₁ : w = C.data.fst f
  · subst hw₁
    rw [pointTowardPoint_mk_self] at h₁
    rw [h₁, ← mk_fstPoint, fstPoint_def]
  by_cases hw₂ : w = C.data.snd f
  · subst hw₂
    rw [pointTowardPoint_mk_self] at h₂
    rw [h₂, ← mk_sndPoint, sndPoint_def]
  -- Otherwise the paths in the tree from both ends to `w` would start along the node of `f`.
  rw [pointTowardPoint_mk_of_ne C hw₁, ← flagPoint_false,
    flagPointToward_eq_flagPoint_iff (Ne.symm hw₁) (serreGraph_src_false f)] at h₁
  rw [pointTowardPoint_mk_of_ne C hw₂, ← flagPoint_true,
    flagPointToward_eq_flagPoint_iff (Ne.symm hw₂) (serreGraph_src_true f)] at h₂
  exact absurd h₂ (by simpa using h₁.not_crosses_rev_left (c := C.data.snd f))

/-- The projection of the node of `f` onto a component other than its first end is the flag point
on it toward the first end. -/
theorem pointTowardPoint_nodeOfFlag_of_ne_fst {v : C.V} {f : C.Flag} (h : v ≠ C.data.fst f) :
    C.pointTowardPoint v (nodeOfFlag C.data f) = C.flagPointToward v (C.data.fst f) := by
  rw [← mk_fstPoint, fstPoint_def, pointTowardPoint_mk_of_ne _ (Ne.symm h)]

/-- The projection of the node of `f` onto a component other than its second end is the flag point
on it toward the second end. -/
theorem pointTowardPoint_nodeOfFlag_of_ne_snd {v : C.V} {f : C.Flag} (h : v ≠ C.data.snd f) :
    C.pointTowardPoint v (nodeOfFlag C.data f) = C.flagPointToward v (C.data.snd f) := by
  rw [← mk_sndPoint, sndPoint_def, pointTowardPoint_mk_of_ne _ (Ne.symm h)]

variable {C}

/-- **A point of the glued curve is determined by its projections onto the components.** Two
points of the glued curve of a tree of spheres with the same projection onto every component are
equal. -/
theorem eq_of_forall_pointTowardPoint_eq {x y : GluedCurve C.data}
    (h : ∀ v, C.pointTowardPoint v x = C.pointTowardPoint v y) : x = y := by
  obtain ⟨⟨w, z⟩, rfl⟩ := Quotient.exists_rep x
  obtain ⟨⟨u, z'⟩, rfl⟩ := Quotient.exists_rep y
  -- Induction along the path in the tree from `w` to `u`, for every point of the component.
  revert z
  refine SerreGraph.crosses_induction (C.isTree.nonempty_path w u) (fun z h ↦ ?_)
    fun e he ih z h ↦ ?_
  · obtain rfl : z = z' := by simpa only [pointTowardPoint_mk_self] using h u
    rfl
  -- Otherwise `z` is the flag point of the branch `(f, b)` crossed toward `u`, so the point is the
  -- node of `f`, which is also the image of the other point of that node, at the target of the
  -- branch.
  obtain ⟨f, b⟩ := e
  replace he := he.crosses_src
  -- Name the source as a component, of type `C.V`, so that the lemmas on components rewrite.
  obtain ⟨s, hs⟩ : ∃ s : C.V, (serreGraph C.data).src (f, b) = s := ⟨_, rfl⟩
  rw [hs] at h he ⊢
  have hu : u ≠ s := fun hu ↦ SerreGraph.not_crosses_self _ _ (hu ▸ he)
  have hz : flagPoint C.data (f, b) = ⟨s, z⟩ := by
    refine (flagPoint_eq_mk_of_serreGraph_src_eq hs).trans (congrArg _ ?_)
    rw [← flagPointToward_eq_flagPoint hs he]
    simpa only [pointTowardPoint_mk_self, pointTowardPoint_mk_of_ne C hu] using (h s).symm
  have hmk : (Quotient.mk _ ⟨s, z⟩ : GluedCurve C.data) =
      Quotient.mk _ (flagPoint C.data (f, !b)) := by
    rw [← hz, mk_flagPoint, mk_flagPoint]
  rw [hmk] at h ⊢
  rw [serreGraph_tgt] at ih
  exact ih _ h

/-- On the component of a mark, the projection of the mark is its position. -/
theorem pointToward_of_fst_eq {v : C.V} {i : L} (h : (C.marking.point i).1 = v) :
    C.pointToward v i = (C.marking.point i).2 := by
  rw [pointToward_def, ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- Off the component of a mark, the projection of the mark is the flag point toward the component
of the mark. -/
theorem pointToward_of_fst_ne {v : C.V} {i : L} (h : (C.marking.point i).1 ≠ v) :
    C.pointToward v i = C.flagPointToward v (C.marking.point i).1 := by
  rw [pointToward_def, ite_eq_right_of_eq_false _ _ (eq_false h)]

variable (C) in
/-- Another marking does not change the flag point of a component toward another: it depends only
on the gluing data. -/
@[simp]
theorem flagPointToward_withMarking {L' : Type*} (m : Marking C.data L') (u w : C.V) :
    (C.withMarking m).flagPointToward u w = C.flagPointToward u w :=
  -- The two unfolded sides agree because `C.withMarking m` has the gluing data of `C`.
  (flagPointToward_def (C.withMarking m) u w).trans (flagPointToward_def C u w).symm

variable (C) in
/-- The projection of the mark of `l` of the tree with the marking `m` onto a component `v` is the
position of `m.point l` when it lies on `v`, and otherwise the flag point of `C` on `v` toward the
component of `m.point l`. -/
theorem pointToward_withMarking {L' : Type*} (m : Marking C.data L') (v : C.V) (l : L') :
    (C.withMarking m).pointToward v l =
      if (m.point l).1 = v then (m.point l).2 else C.flagPointToward v (m.point l).1 := by
  rw [pointToward_def, marking_withMarking, flagPointToward_withMarking]

variable (C) in
/-- Changing the marks does not change the projection of a point of the glued curve onto a
component. -/
@[simp]
theorem pointTowardPoint_withMarking {L' : Type*} (m : Marking C.data L') (v : C.V)
    (x : GluedCurve C.data) : (C.withMarking m).pointTowardPoint v x = C.pointTowardPoint v x := by
  induction x using Quotient.inductionOn with
  | h p => rw [pointTowardPoint_mk, pointTowardPoint_mk, flagPointToward_withMarking]

variable (C) in
/-- If the mark of `l` of the tree with the marking `m` is the mark of `i` of `C`, the two marks
have the same projections. -/
theorem pointToward_withMarking_of_point_eq {L' : Type*} {m : Marking C.data L'} {l : L'} {i : L}
    (h : m.point l = C.marking.point i) (v : C.V) :
    (C.withMarking m).pointToward v l = C.pointToward v i := by
  rw [pointToward_withMarking, h, pointToward_def]

/-- The projection of the mark of `i` onto its own component is its position. -/
@[simp]
theorem pointToward_fst (i : L) :
    C.pointToward (C.marking.point i).1 i = (C.marking.point i).2 :=
  pointToward_of_fst_eq rfl

/-- If the branch `e` out of `v` lies on the path in the tree from `v` to the component of the mark
of `i`, the projection of that mark onto `v` is the flag point of `e`. -/
theorem pointToward_eq_flagPoint {v : C.V} {i : L} {e : (serreGraph C.data).E}
    (hv : (serreGraph C.data).src e = v)
    (he : (serreGraph C.data).Crosses v (C.marking.point i).1 e) :
    C.pointToward v i = (flagPoint C.data e).2 := by
  have hne : (C.marking.point i).1 ≠ v := by
    rintro rfl
    exact SerreGraph.not_crosses_self _ e he
  rw [pointToward_of_fst_ne hne, flagPointToward_eq_flagPoint hv he]

/-- **The projection of a mark onto a component is characterized by the path in the tree.** The
projection of the mark of `i` onto `v` is the flag point of a branch `e` out of `v` exactly when `e`
lies on the path in the tree from `v` to the component of the mark. When the mark lies on `v`, both
sides are false. -/
theorem pointToward_eq_flagPoint_iff {v : C.V} {i : L} {e : (serreGraph C.data).E}
    (hv : (serreGraph C.data).src e = v) :
    C.pointToward v i = (flagPoint C.data e).2 ↔
      (serreGraph C.data).Crosses v (C.marking.point i).1 e := by
  by_cases hi : (C.marking.point i).1 = v
  · refine iff_of_false (fun h ↦ C.marking.point_ne_flagPoint i e ?_)
      (hi ▸ SerreGraph.not_crosses_self _ e)
    rw [pointToward_of_fst_eq hi] at h
    rw [flagPoint_eq_mk_of_serreGraph_src_eq hv, ← h, ← hi]
  rw [pointToward_of_fst_ne hi, flagPointToward_eq_flagPoint_iff (Ne.symm hi) hv]

/-- **Marks beyond a branch share their projection.** Let the branch `e` out of `v` lie on the path
in the tree from `v` to the component of the mark of `i`. Then the mark of `j` projects onto `v`
where the mark of `i` does exactly when `e` lies on the path from `v` to its component too. -/
theorem pointToward_eq_pointToward_iff_crosses {v : C.V} {i j : L} {e : (serreGraph C.data).E}
    (hv : (serreGraph C.data).src e = v)
    (hi : (serreGraph C.data).Crosses v (C.marking.point i).1 e) :
    C.pointToward v j = C.pointToward v i ↔
      (serreGraph C.data).Crosses v (C.marking.point j).1 e := by
  rw [(pointToward_eq_flagPoint_iff hv).2 hi, pointToward_eq_flagPoint_iff hv]

/-- **The mark of `i` lies beyond a node, seen from its first end.** The projection of the mark of
`i` onto the first end of the node `f` is the point of `f` there exactly when the branch
`(f, false)`, from the first end to the second, lies on the path in the tree from the first end to
the component of the mark. -/
theorem pointToward_data_fst_eq_fstPoint_iff (f : C.Flag) (i : L) :
    C.pointToward (C.data.fst f) i = (fstPoint C.data f).2 ↔
      (serreGraph C.data).Crosses (C.data.fst f) (C.marking.point i).1 (f, false) := by
  rw [← flagPoint_false, pointToward_eq_flagPoint_iff (serreGraph_src_false f)]

/-- **The mark of `i` lies beyond a node, seen from its second end.** The projection of the mark
of `i` onto the second end of the node `f` is the point of `f` there exactly when the branch
`(f, true)`, from the second end to the first, lies on the path in the tree from the second end to
the component of the mark. -/
theorem pointToward_data_snd_eq_sndPoint_iff (f : C.Flag) (i : L) :
    C.pointToward (C.data.snd f) i = (sndPoint C.data f).2 ↔
      (serreGraph C.data).Crosses (C.data.snd f) (C.marking.point i).1 (f, true) := by
  rw [← flagPoint_true, pointToward_eq_flagPoint_iff (serreGraph_src_true f)]

/-- If the branch `e` lies on the path in the tree from its source to the component of the mark of
`i`, then the projection of the mark onto the target of `e` is not the flag point of the reverse
branch: the path from the target to the mark does not go back along `e`. -/
theorem pointToward_tgt_ne_flagPoint_rev {i : L} {e : (serreGraph C.data).E}
    (he : (serreGraph C.data).Crosses ((serreGraph C.data).src e) (C.marking.point i).1 e) :
    C.pointToward ((serreGraph C.data).tgt e) i ≠
      (flagPoint C.data ((serreGraph C.data).rev e)).2 := by
  rw [Ne, pointToward_eq_flagPoint_iff (SerreGraph.src_rev (serreGraph C.data) e)]
  exact he.not_crosses_rev_left

/-- **The path to a mark away from a node does not cross it.** If the mark of `i` does not project
onto the source of the branch `e₀` at the flag point of `e₀`, then no branch over the node of `e₀`
lies on the path in the tree from that source to the component of the mark. -/
theorem not_crosses_of_pointToward_ne_flagPoint {i : L} {e₀ e : (serreGraph C.data).E}
    (hi : C.pointToward ((serreGraph C.data).src e₀) i ≠ (flagPoint C.data e₀).2)
    (he : e.1 = e₀.1) :
    ¬(serreGraph C.data).Crosses ((serreGraph C.data).src e₀) (C.marking.point i).1 e := by
  intro hc
  rcases serreGraph_eq_or_eq_rev_of_fst_eq he with rfl | rfl
  · exact hi (pointToward_eq_flagPoint rfl hc)
  · -- The reverse of `e₀` ends at the source of `e₀`, so it is not crossed from there.
    have hd := hc.dist_tgt
    rw [SerreGraph.tgt_rev, SerreGraph.dist_self] at hd
    lia

/-- The flag point on a component `v` toward another component `x` is a special point of `v`. -/
theorem flagPointToward_mem_specialPoints {v x : C.V} (hxv : x ≠ v) :
    C.flagPointToward v x ∈ C.marking.specialPoints v := by
  rw [Marking.mem_specialPoints_iff, flagPointSet_eq_range]
  exact .inl ⟨_, flagPoint_dartToward_eq_mk hxv.symm⟩

/-- The projection of a mark onto a component is a special point of that component. -/
theorem pointToward_mem_specialPoints (v : C.V) (i : L) :
    C.pointToward v i ∈ C.marking.specialPoints v := by
  by_cases hi : (C.marking.point i).1 = v
  · rw [pointToward_of_fst_eq hi, Marking.mem_specialPoints_iff]
    exact .inr ⟨i, Sigma.ext hi (heq_of_eq rfl)⟩
  · rw [pointToward_of_fst_ne hi]
    exact flagPointToward_mem_specialPoints hi

/-- **Special points are flag points toward other components or projections of marks.** Each
special point of a component `v` is the flag point on `v` toward some other component, or the
projection onto `v` of the mark of some label. Conversely, such points are special points of `v`
(`flagPointToward_mem_specialPoints`, `pointToward_mem_specialPoints`). -/
theorem exists_flagPointToward_eq_or_exists_pointToward_eq {v : C.V} {z : OnePoint ℂ}
    (hz : z ∈ C.marking.specialPoints v) :
    (∃ x, x ≠ v ∧ C.flagPointToward v x = z) ∨ ∃ i, C.pointToward v i = z := by
  rcases Marking.mem_specialPoints_iff.1 hz with hz | ⟨i, hi⟩
  · rw [flagPointSet_eq_range] at hz
    obtain ⟨e, he⟩ := hz
    have hsrc : (serreGraph C.data).src e = v := (serreGraph_src e).trans (congrArg Sigma.fst he)
    subst hsrc
    exact .inl ⟨(serreGraph C.data).tgt e, (C.isTree.isAcyclic.src_ne_tgt e).symm,
      (C.flagPointToward_src_tgt e).trans (congrArg Sigma.snd he)⟩
  · exact .inr ⟨i, by rw [pointToward_of_fst_eq (congrArg Sigma.fst hi), hi]⟩

/-- **Three distinct projections give three special points.** If three labels have marks whose
projections onto a component `v` are pairwise distinct, then `v` has at least three special
points. -/
theorem three_le_encard_specialPoints_of_injective_pointToward {v : C.V} {q : Fin 3 → L}
    (hq : Function.Injective fun k ↦ C.pointToward v (q k)) :
    3 ≤ (C.marking.specialPoints v).encard := by
  have h := encard_le_encard (range_subset_iff.2 fun k ↦ C.pointToward_mem_specialPoints v (q k))
  rwa [hq.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h

/-- **Projections onto a component between two marks are distinct.** If the component `v` lies
between the components of the marks of two distinct labels `i` and `j` in the tree, the
projections of the two marks onto `v` are different. -/
theorem pointToward_ne_of_isBetween {v : C.V} {i j : L} (hij : i ≠ j)
    (hv : (serreGraph C.data).IsBetween (C.marking.point i).1 v (C.marking.point j).1) :
    C.pointToward v i ≠ C.pointToward v j := by
  by_cases hi : (C.marking.point i).1 = v <;> by_cases hj : (C.marking.point j).1 = v
  · rw [pointToward_of_fst_eq hi, pointToward_of_fst_eq hj]
    exact fun h ↦ hij (C.marking.point_injective (Sigma.ext (hi.trans hj.symm) (heq_of_eq h)))
  · obtain ⟨e, hev, he⟩ := exists_crosses_of_ne (Ne.symm hj)
    rw [pointToward_eq_flagPoint hev he, Ne, pointToward_eq_flagPoint_iff hev, hi]
    exact SerreGraph.not_crosses_self _ e
  · obtain ⟨e, hev, he⟩ := exists_crosses_of_ne (Ne.symm hi)
    rw [pointToward_eq_flagPoint hev he, ne_comm, Ne, pointToward_eq_flagPoint_iff hev, hj]
    exact SerreGraph.not_crosses_self _ e
  · obtain ⟨e, hev, he⟩ := exists_crosses_of_ne (Ne.symm hi)
    rw [pointToward_eq_flagPoint hev he]
    intro h
    -- The branch `e` would be crossed in both directions on the path between the two marks.
    exact (hv.crosses_of_crosses_right
      ((pointToward_eq_flagPoint_iff hev).1 h.symm)).not_crosses_rev
      (hv.crosses_of_crosses_left (SerreGraph.crosses_rev.2 he))

/-- **Distinct marks project to distinct points of the component of the first.** For distinct
labels `i` and `j`, the projection of the mark of `j` onto the component of the mark of `i` is not
the position of that mark. -/
theorem pointToward_fst_ne {i j : L} (hij : i ≠ j) :
    C.pointToward (C.marking.point i).1 i ≠ C.pointToward (C.marking.point i).1 j :=
  pointToward_ne_of_isBetween hij
    (SerreGraph.isBetween_left (C.isTree.nonempty_path (C.marking.point i).1 _))

/-- **A mark is the only one that projects to its position.** If the mark of `i` lies on `v` and
the mark of `j` projects onto `v` at the position of the mark of `i`, then `i = j`. -/
theorem eq_of_pointToward_eq_of_fst_eq {v : C.V} {i j : L} (hi : (C.marking.point i).1 = v)
    (h : C.pointToward v i = C.pointToward v j) : i = j := by
  subst hi
  by_contra hne
  exact pointToward_fst_ne hne h

/-- **A mark at the projection of a mark is that mark.** If the mark of `r` lies on `v` at the
projection of the mark of `i` onto `v`, then `r = i`. -/
theorem eq_of_point_eq_pointToward {v : C.V} {r i : L}
    (h : C.marking.point r = ⟨v, C.pointToward v i⟩) : r = i := by
  obtain rfl : (C.marking.point r).1 = v := congrArg Sigma.fst h
  refine eq_of_pointToward_eq_of_fst_eq (C := C) rfl ?_
  rw [pointToward_fst]
  exact congrArg Sigma.snd h

/-- **Projections onto a median of three marks are distinct.** If the component `m` lies between
the components of the marks of each two of the labels of `q`, the marks of `q` project onto `m` to
pairwise distinct points. -/
theorem injective_pointToward_of_isBetween {q : Fin 3 ↪ L} {m : C.V}
    (h01 : (serreGraph C.data).IsBetween (C.marking.point (q 0)).1 m
      (C.marking.point (q 1)).1)
    (h12 : (serreGraph C.data).IsBetween (C.marking.point (q 1)).1 m
      (C.marking.point (q 2)).1)
    (h02 : (serreGraph C.data).IsBetween (C.marking.point (q 0)).1 m
      (C.marking.point (q 2)).1) :
    Function.Injective fun k ↦ C.pointToward m (q k) :=
  Fin.injective_three_iff.2 ⟨pointToward_ne_of_isBetween (q.injective.ne (by decide)) h01,
    pointToward_ne_of_isBetween (q.injective.ne (by decide)) h02,
    pointToward_ne_of_isBetween (q.injective.ne (by decide)) h12⟩

/-- **A component on which three projections are distinct.** For three distinct labels, there is a
component onto which the projections of their marks are pairwise distinct; the median of the
components of the three marks in the tree is one. -/
theorem exists_injective_pointToward (q : Fin 3 ↪ L) :
    ∃ v, Function.Injective fun k ↦ C.pointToward v (q k) := by
  obtain ⟨m, ⟨h01, h12, h02⟩, -⟩ := C.isTree.existsUnique_isBetween
    (C.marking.point (q 0)).1 (C.marking.point (q 1)).1 (C.marking.point (q 2)).1
  exact ⟨m, injective_pointToward_of_isBetween h01 h12 h02⟩

variable (C) in
/-- **A component on which every point and three marks project injectively.** Let `q` be a
quadruple of distinct labels in `Option L` with `none` at the position `k`. For a point `x` of
the glued curve, send `none` to the projection of `x` onto a component `v` and each `some i` to
the projection of the mark of `i`. There is a component `v`, the same for every `x`, on which
these points are injective away from `k`: one onto which the marks of the three other labels
project to pairwise distinct points (`exists_injective_pointToward`). -/
theorem exists_injOn_compl_pointTowardPoint {q : Fin 4 ↪ Option L} {k : Fin 4} (hk : q k = none) :
    ∃ v, ∀ x : GluedCurve C.data,
      InjOn (fun m ↦ (q m).elim (C.pointTowardPoint v x) (C.pointToward v)) {k}ᶜ := by
  -- The labels at the three other positions.
  obtain ⟨q', hq'⟩ := q.exists_apply_eq_some_of_ne_none Fin.succAbove_right_injective
    fun j h ↦ k.succAbove_ne j (q.injective (h.trans hk.symm))
  obtain ⟨v, hv⟩ := C.exists_injective_pointToward q'
  refine ⟨v, fun x m hm n hn hmn ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (mem_compl_singleton_iff.1 hm)
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (mem_compl_singleton_iff.1 hn)
  simp only [hq', Option.elim_some] at hmn
  rw [hv hmn]

/-- **Projections onto two components.** Let `e` be a branch out of `v` on the path from `v` to
`w`, and `f` a branch out of `w` on the path from `w` to `v`. Then every mark projects onto `v`
at the flag point of `e`, or onto `w` at the flag point of `f`. -/
theorem pointToward_eq_flagPoint_or {v w : C.V} {e f : (serreGraph C.data).E}
    (he : (serreGraph C.data).Crosses v w e) (hes : (serreGraph C.data).src e = v)
    (hf : (serreGraph C.data).Crosses w v f) (hfs : (serreGraph C.data).src f = w) (i : L) :
    C.pointToward v i = (flagPoint C.data e).2 ∨ C.pointToward w i = (flagPoint C.data f).2 := by
  have hpath := C.isTree.nonempty_path
  set c := (C.marking.point i).1
  refine (C.isTree.isAcyclic.crosses_or_crosses he (hpath v c)).imp
    (pointToward_eq_flagPoint hes) fun hce ↦ ?_
  refine pointToward_eq_flagPoint hfs <|
    (C.isTree.isAcyclic.crosses_or_crosses hf (hpath w c)).resolve_right fun hcf ↦ ?_
  -- Otherwise `w` lies between the mark and `v`, so the path from the mark to `v` crosses `e`,
  -- which leaves from `v`.
  have hcv := (hfs ▸ hcf.isBetween_src).crosses_of_crosses_left hce
  exact SerreGraph.not_crosses_self _ e (hes ▸ hcv.crosses_src)

/-- **A point not beyond the branch toward `a` lies beyond `u` as seen from `a`.** For components
`u ≠ a` and a point `x` of the glued curve, if `x` does not project onto `u` at the flag point
toward `a`, then it projects onto `a` at the flag point toward `u`. -/
theorem pointTowardPoint_eq_flagPointToward_of_pointTowardPoint_ne {a u : C.V}
    {x : GluedCurve C.data} (hua : u ≠ a) (hx : C.pointTowardPoint u x ≠ C.flagPointToward u a) :
    C.pointTowardPoint a x = C.flagPointToward a u := by
  obtain ⟨⟨w, z⟩, rfl⟩ := Quotient.exists_rep x
  by_cases hwa : w = a
  · subst hwa
    exact absurd (pointTowardPoint_mk_of_ne C hua.symm z) hx
  rw [pointTowardPoint_mk_of_ne C hwa]
  by_cases hwu : w = u
  · rw [hwu]
  rw [pointTowardPoint_mk_of_ne C hwu] at hx
  -- `u` lies between `w` and `a`, so from `a` the components `w` and `u` lie in one direction.
  exact flagPointToward_eq_of_isBetween hua.symm
    ((isBetween_iff_flagPointToward_ne (Ne.symm hwu) hua).2 hx).symm

/-- **A mark not beyond the branch toward `a` lies beyond `x` as seen from `a`.** For components
`x ≠ a`, if the mark of `i` does not project onto `x` at the flag point toward `a`, then it
projects onto `a` at the flag point toward `x`. -/
theorem pointToward_eq_flagPointToward_of_pointToward_ne {a x : C.V} {i : L} (hxa : x ≠ a)
    (hi : C.pointToward x i ≠ C.flagPointToward x a) :
    C.pointToward a i = C.flagPointToward a x := by
  rw [← pointTowardPoint_mk_marking_point] at hi ⊢
  exact pointTowardPoint_eq_flagPointToward_of_pointTowardPoint_ne hxa hi

/-- **A mark lies on one side of a node.** Its projections onto the two ends of a node `f` are
not both the point of `f`. -/
theorem not_pointToward_fst_eq_and_pointToward_snd_eq (f : C.Flag) (i : L) :
    ¬(C.pointToward (C.data.fst f) i = (fstPoint C.data f).2 ∧
      C.pointToward (C.data.snd f) i = (sndPoint C.data f).2) := by
  rintro ⟨h₁, h₂⟩
  rw [pointToward_data_fst_eq_fstPoint_iff] at h₁
  rw [← flagPoint_true] at h₂
  exact pointToward_tgt_ne_flagPoint_rev (e := (f, false)) (by rwa [serreGraph_src_false])
    (by rwa [serreGraph_tgt_false, serreGraph_rev])

/-- **A mark not beyond a node from its second end lies beyond it from its first end.** If the
projection of the mark of `i` onto the second end of the node `f` is not the point of `f` there,
then its projection onto the first end is the point of `f` there. -/
theorem pointToward_data_fst_eq_fstPoint_of_ne {f : C.Flag} {i : L}
    (hi : C.pointToward (C.data.snd f) i ≠ (sndPoint C.data f).2) :
    C.pointToward (C.data.fst f) i = (fstPoint C.data f).2 := by
  rw [← flagPointToward_data_snd_data_fst] at hi
  rw [← flagPointToward_data_fst_data_snd]
  exact pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f).symm hi

/-- **A mark not beyond a node from its first end lies beyond it from its second end.** If the
projection of the mark of `i` onto the first end of the node `f` is not the point of `f` there,
then its projection onto the second end is the point of `f` there. -/
theorem pointToward_data_snd_eq_sndPoint_of_ne {f : C.Flag} {i : L}
    (hi : C.pointToward (C.data.fst f) i ≠ (fstPoint C.data f).2) :
    C.pointToward (C.data.snd f) i = (sndPoint C.data f).2 := by
  rw [← flagPointToward_data_fst_data_snd] at hi
  rw [← flagPointToward_data_snd_data_fst]
  exact pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f) hi

/-- **The part of the tree beyond a branch has a leaf.** For components `u ≠ v`, consider the
components `u' ≠ v` whose flag point on `v` is the flag point on `v` toward `u`. One of them, `u'`,
has a single node: the flag point on `u'` toward every other component is its flag point toward
`v`. -/
theorem exists_flagPointToward_eq_and_forall_flagPointToward_eq {u v : C.V} (hu : u ≠ v) :
    ∃ u', u' ≠ v ∧ C.flagPointToward v u' = C.flagPointToward v u ∧
      ∀ w, w ≠ u' → C.flagPointToward u' w = C.flagPointToward u' v := by
  -- A leaf beyond the branch out of `v` toward `u` has a single branch, so all its flag points
  -- toward other components are the flag point of that branch.
  obtain ⟨e, hes, he⟩ := exists_crosses_of_ne hu.symm
  obtain ⟨u', hu', hdeg⟩ := C.isTree.exists_crosses_and_degree_eq_one e
  rw [hes] at hu'
  have hu'v : u' ≠ v := by rintro rfl; exact SerreGraph.not_crosses_self _ e hu'
  obtain ⟨g, -, hg⟩ := SerreGraph.degree_eq_one_iff.1 hdeg
  refine ⟨u', hu'v, (flagPointToward_eq_flagPoint hes hu').trans
    (flagPointToward_eq_flagPoint hes he).symm, fun w hw ↦ ?_⟩
  rw [← flagPoint_dartToward hw.symm, ← flagPoint_dartToward hu'v, hg _ (src_dartToward hw.symm),
    hg _ (src_dartToward hu'v)]

end PointToward

/-- The projection of a mark onto the component of the curve of a configuration is its point. -/
@[simp]
theorem pointToward_ofConfig (p : L ↪ OnePoint ℂ) (v : (ofConfig p).V) (i : L) :
    (ofConfig p).pointToward v i = p i := by
  rw [pointToward_of_fst_eq (Subsingleton.elim _ _), marking_point_ofConfig]

/-! ### The component seen by three labels -/

section Median

variable (C) in
/-- **The component seen by three labels.** For three distinct labels `q`, the component of the
tree onto which the marks of `q` project to pairwise distinct points. It is unique
(`eq_median_iff`), and it is the median of the components of the three marks
(`isBetween_median`). -/
def median (q : Fin 3 ↪ L) : C.V :=
  (C.exists_injective_pointToward q).choose

/-- The marks of three labels project onto the component they see to pairwise distinct points. -/
theorem injective_pointToward_median (q : Fin 3 ↪ L) :
    Function.Injective fun k ↦ C.pointToward (C.median q) (q k) :=
  (C.exists_injective_pointToward q).choose_spec

/-- **Three labels see at most one component.** If the marks of three labels project to pairwise
distinct points on the components `v` and `w`, then `v = w`: for `v ≠ w`, each mark
projects onto `v` at the flag point of the branch towards `w` or onto `w` at the flag point of the
branch towards `v`, and two of the three marks would do the same. -/
theorem eq_of_injective_pointToward {q : Fin 3 → L} {v w : C.V}
    (hv : Function.Injective fun k ↦ C.pointToward v (q k))
    (hw : Function.Injective fun k ↦ C.pointToward w (q k)) : v = w := by
  by_contra hvw
  obtain ⟨e, hes, he⟩ := exists_crosses_of_ne hvw
  obtain ⟨f, hfs, hf⟩ := exists_crosses_of_ne (Ne.symm hvw)
  have h := fun k ↦ pointToward_eq_flagPoint_or he hes hf hfs (q k)
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2
  all_goals first
    | exact absurd (hv (h0.trans h1.symm)) (by decide)
    | exact absurd (hv (h0.trans h2.symm)) (by decide)
    | exact absurd (hv (h1.trans h2.symm)) (by decide)
    | exact absurd (hw (h0.trans h1.symm)) (by decide)
    | exact absurd (hw (h0.trans h2.symm)) (by decide)
    | exact absurd (hw (h1.trans h2.symm)) (by decide)

/-- **The component seen by three labels is the only one.** A component is the one seen by `q`
exactly when the marks of `q` project onto it to pairwise distinct points. -/
theorem eq_median_iff {q : Fin 3 ↪ L} {v : C.V} :
    v = C.median q ↔ Function.Injective fun k ↦ C.pointToward v (q k) :=
  ⟨fun h ↦ h ▸ injective_pointToward_median q,
    fun h ↦ eq_of_injective_pointToward h (injective_pointToward_median q)⟩

/-- **The component seen by three labels is their median.** A component that lies between the
components of the marks of any two of the labels of `q` is the component seen by `q`. -/
theorem median_eq_of_isBetween {q : Fin 3 ↪ L} {m : C.V}
    (h01 : (serreGraph C.data).IsBetween (C.marking.point (q 0)).1 m
      (C.marking.point (q 1)).1)
    (h12 : (serreGraph C.data).IsBetween (C.marking.point (q 1)).1 m
      (C.marking.point (q 2)).1)
    (h02 : (serreGraph C.data).IsBetween (C.marking.point (q 0)).1 m
      (C.marking.point (q 2)).1) :
    C.median q = m :=
  (eq_median_iff.2 (injective_pointToward_of_isBetween h01 h12 h02)).symm

/-- **The component seen by three labels lies between their marks.** It lies between the
components of the marks of any two of the labels of `q`. -/
theorem isBetween_median (q : Fin 3 ↪ L) :
    (serreGraph C.data).IsBetween (C.marking.point (q 0)).1 (C.median q)
        (C.marking.point (q 1)).1 ∧
      (serreGraph C.data).IsBetween (C.marking.point (q 1)).1 (C.median q)
        (C.marking.point (q 2)).1 ∧
      (serreGraph C.data).IsBetween (C.marking.point (q 0)).1 (C.median q)
        (C.marking.point (q 2)).1 := by
  obtain ⟨m, ⟨h01, h12, h02⟩, -⟩ := C.isTree.existsUnique_isBetween
    (C.marking.point (q 0)).1 (C.marking.point (q 1)).1 (C.marking.point (q 2)).1
  rw [median_eq_of_isBetween h01 h12 h02]
  exact ⟨h01, h12, h02⟩

variable (C) in
/-- **The median depends only on the coincidences of projections.** Two markings of the same
components and nodes under which the same pairs of marks project to the same point of each
component give the same component seen by three labels. -/
theorem median_withMarking_congr {L' : Type*} {mk mk' : Marking C.data L'}
    (h : ∀ w a b, (C.withMarking mk).pointToward w a = (C.withMarking mk).pointToward w b ↔
      (C.withMarking mk').pointToward w a = (C.withMarking mk').pointToward w b)
    (q : Fin 3 ↪ L') :
    (C.withMarking mk).median q = (C.withMarking mk').median q := by
  refine (C.withMarking mk').eq_median_iff.2 fun k l hkl ↦ ?_
  exact injective_pointToward_median (C := C.withMarking mk) q ((h _ _ _).2 hkl)

/-- **Three of four projections onto the median are distinct.** For four distinct labels `q`, the
projections of their marks onto the component seen by the first three, `Fin.Embedding.init q`,
are injective away from the last position. -/
theorem injOn_compl_pointToward_median_init (q : Fin 4 ↪ L) :
    Set.InjOn (fun k ↦ C.pointToward (C.median (Fin.Embedding.init q)) (q k)) {3}ᶜ :=
  Fin.injOn_compl_singleton_three_iff.2
    (by simpa using Fin.injective_three_iff.1 (injective_pointToward_median (Fin.Embedding.init q)))

end Median

/-! ### Isomorphisms carry the projections -/

section Iso

variable {C' : TreeCurve L}

/-- **An isomorphism carries flag points toward a component to flag points toward its image.**
For an isomorphism `e : C.Iso C'` and components `u ≠ w`, the flag point on `e.toIso.vertexEquiv u`
toward `e.toIso.vertexEquiv w` is the image of the flag point on `u` toward `w` under the
biholomorphism `e.toIso.componentDiffeomorph u` by which `e` acts on `u`. -/
theorem Iso.flagPointToward_vertexEquiv (e : C.Iso C') {u w : C.V} (h : u ≠ w) :
    C'.flagPointToward (e.toIso.vertexEquiv u) (e.toIso.vertexEquiv w) =
      e.toIso.componentDiffeomorph u (C.flagPointToward u w) :=
  flagPointToward_eq_apply_flagPointToward h e.toIso.branchEquiv _
    (fun b hb _ ↦ by subst hb; exact e.toIso.fst_flagPoint_branchEquiv b)
    (fun _ hb hc ↦ by subst hb; exact e.toIso.crosses_branchEquiv_iff.2 hc)
    (fun b hb _ ↦ by
      subst hb
      exact (congrArg Sigma.snd (e.toIso.flagPoint_branchEquiv b)).trans (e.toIso.snd_apply_mk _ _))

/-- **An isomorphism carries projections of points to projections.** For an isomorphism
`e : C.Iso C'` and a point `x` of the glued curve of `C`, the projection of the image of `x` under
the homeomorphism of glued curves `e.toIso.gluedCurveHomeomorph` onto the image
`e.toIso.vertexEquiv v` of a component `v` is the image of the projection of `x` onto `v` under
the biholomorphism `e.toIso.componentDiffeomorph v` by which `e` acts on `v`. -/
theorem Iso.pointTowardPoint_vertexEquiv (e : C.Iso C') (v : C.V) (x : GluedCurve C.data) :
    C'.pointTowardPoint (e.toIso.vertexEquiv v) (e.toIso.gluedCurveHomeomorph x) =
      e.toIso.componentDiffeomorph v (C.pointTowardPoint v x) := by
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨u, z⟩ := p
    rw [NodalGluing.Iso.gluedCurveHomeomorph_mk, ← e.toIso.mk_componentDiffeomorph_apply]
    exact pointTowardPoint_mk_map e.toIso.vertexEquiv.injective
      (fun u ↦ e.toIso.componentDiffeomorph u) e.flagPointToward_vertexEquiv v u z

/-- **An isomorphism carries projections to projections.** For an isomorphism `e : C.Iso C'`, the
projection of the mark of `i` onto the image `e.toIso.vertexEquiv v` of a component `v` is the
image of its projection onto `v` under the biholomorphism `e.toIso.componentDiffeomorph v` by
which `e` acts on `v`. -/
theorem Iso.pointToward_vertexEquiv (e : C.Iso C') (v : C.V) (i : L) :
    C'.pointToward (e.toIso.vertexEquiv v) i =
      e.toIso.componentDiffeomorph v (C.pointToward v i) := by
  rw [← pointTowardPoint_mk_marking_point, ← pointTowardPoint_mk_marking_point,
    ← e.gluedCurveHomeomorph_mk_marking_point, e.pointTowardPoint_vertexEquiv]

end Iso

end TreeCurve

end SymplecticGeometry.StableCurve

end
