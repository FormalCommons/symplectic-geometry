/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Restrict
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.PointToward
import SymplecticGeometry.Data.Sigma.Basic

/-!
# A tree of spheres restricted to a convex set of components

For a tree of spheres `C`, a convex nonempty set `S` of its components and marks `m` on the
restriction `C.data.restrict S` of its gluing data, `C.restrict S hS hne m` is the tree of spheres
whose components are those of `S`, whose nodes are the nodes of `C` with both ends in `S`, and
whose marks are `m`. Its Serre graph is a tree since that of `C` is and `S` is convex
(`TauCeti.NodalGluing.isTree_serreGraph_restrict`). Marks for it can be given as points of the
components of `S` that are not flag points of the nodes kept
(`TauCeti.NodalGluing.Marking.ofRestrict`); they may be flag points of `C` of nodes that leave
`S`.

The normalization of the restriction maps into that of `C` by `TreeCurve.restrictIncl`, the
identity on each component; it is injective, and its image is the set of points on components of
`S`. Since `S` is convex, the paths of the restriction between components of `S` are those of `C`,
so the flag point of a component of `S` toward another is the same in both trees
(`TreeCurve.flagPointToward_restrict`), and the projections of the marks of the restriction are
read from their positions and the flag points of `C` (`TreeCurve.pointToward_restrict`).
Betweenness and distances of components of `S` are those of `C`
(`TauCeti.NodalGluing.isBetween_serreGraph_restrict_iff`,
`TauCeti.NodalGluing.dist_serreGraph_restrict`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.restrict`: the tree of spheres on a convex nonempty
  set of components, with new marks.
* `SymplecticGeometry.StableCurve.TreeCurve.restrictIncl`: the map of its normalization into that
  of `C`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.injective_restrictIncl`,
  `SymplecticGeometry.StableCurve.TreeCurve.mem_range_restrictIncl_iff`: the map of normalizations
  is injective, with image the points on components of `S`;
  `SymplecticGeometry.StableCurve.TreeCurve.continuous_restrictIncl`: it is continuous.
* `SymplecticGeometry.StableCurve.TreeCurve.mk_restrictIncl_eq_mk_restrictIncl_iff`: two points
  of the normalization of the restriction are glued in `C` exactly when they are glued in the
  restriction.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPointToward_restrict`: the flag points of the
  restriction toward other components are those of `C`.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_restrict`: the projections of the marks
  of the restriction onto its components;
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_restrict_of_restrictIncl_eq`: a mark of the
  restriction at a mark of `C` has the projections of that mark.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.2, for subtrees.
-/

public noncomputable section

open Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L L' : Type*} (C : TreeCurve L) {S : Set C.V}

/-- **A tree of spheres restricted to a convex set of components.** For a convex nonempty set `S`
of components of `C` and marks `m` on the restricted gluing data, the tree of spheres whose
components are those of `S`, whose nodes are the nodes of `C` with both ends in `S`, and whose
marks are `m`. Its finiteness and decidability instances come from the decidability of membership
in `S`. It is reducible so that its components, nodes and gluing data are seen to be those of the
restriction, also by instances. -/
abbrev restrict (S : Set C.V) [DecidablePred (· ∈ S)] (hS : (serreGraph C.data).IsConvex S)
    (hne : S.Nonempty) (m : Marking (C.data.restrict S) L') : TreeCurve L' where
  V := S
  Flag := {f : C.Flag // C.data.fst f ∈ S ∧ C.data.snd f ∈ S}
  data := C.data.restrict S
  marking := m
  isTree := isTree_serreGraph_restrict C.isTree hS hne

section Restrict

variable [DecidablePred (· ∈ S)] (hS : (serreGraph C.data).IsConvex S) (hne : S.Nonempty)
  (m : Marking (C.data.restrict S) L')

/-- The gluing data of the restriction is the restriction of the gluing data. -/
theorem data_restrict : (C.restrict S hS hne m).data = C.data.restrict S :=
  (rfl)

/-- The marks of the restriction are `m`. -/
theorem marking_restrict : (C.restrict S hS hne m).marking = m :=
  (rfl)

end Restrict

/-! ### The map of normalizations -/

variable (S) in
/-- **The map of normalizations of the restriction.** It sends a point of a component of `S` to
the same point of the same component of `C`. The normalization of `C.restrict S hS hne m` is
`Σ _ : S, OnePoint ℂ`. -/
def restrictIncl : (Σ _ : S, OnePoint ℂ) → Σ _ : C.V, OnePoint ℂ :=
  Sigma.map Subtype.val fun _ ↦ id

variable (S) in
/-- The definition of the map of normalizations of the restriction. -/
theorem restrictIncl_def :
    C.restrictIncl S = Sigma.map Subtype.val fun _ ↦ (id : OnePoint ℂ → OnePoint ℂ) :=
  (rfl)

/-- The map of normalizations of the restriction keeps the component and the position. -/
@[simp]
theorem restrictIncl_mk (v : S) (z : OnePoint ℂ) : C.restrictIncl S ⟨v, z⟩ = ⟨v.val, z⟩ :=
  (rfl)

/-- The map of normalizations of the restriction keeps the component. -/
@[simp]
theorem fst_restrictIncl (z : Σ _ : S, OnePoint ℂ) : (C.restrictIncl S z).1 = z.1.val := by
  obtain ⟨v, w⟩ := z
  rw [restrictIncl_mk]

/-- The map of normalizations of the restriction keeps the position. -/
@[simp]
theorem snd_restrictIncl (z : Σ _ : S, OnePoint ℂ) : (C.restrictIncl S z).2 = z.2 := by
  obtain ⟨v, w⟩ := z
  rw [restrictIncl_mk]

variable (S) in
/-- The map of normalizations of the restriction is injective. -/
theorem injective_restrictIncl : Function.Injective (C.restrictIncl S) := by
  rw [restrictIncl_def]
  exact Sigma.map_val_injective

/-- A point of the normalization of `C` is in the image of the restriction exactly when it lies on
a component of `S`. -/
theorem mem_range_restrictIncl_iff {p : Σ _ : C.V, OnePoint ℂ} :
    p ∈ range (C.restrictIncl S) ↔ p.1 ∈ S := by
  rw [restrictIncl_def, Sigma.mem_range_map_val_iff]

variable (S) in
/-- The image of the map of normalizations of the restriction is the set of points on components
of `S`. -/
theorem range_restrictIncl : range (C.restrictIncl S) = {p | p.1 ∈ S} := by
  rw [restrictIncl_def, Sigma.range_map_val]

variable (S) in
/-- The map of normalizations of the restriction is continuous. -/
theorem continuous_restrictIncl : Continuous (C.restrictIncl S) := by
  rw [restrictIncl_def]
  exact continuous_sigma_map.2 fun _ ↦ continuous_id

/-- **The gluing of the restriction is that of `C`.** Two points of the normalization of the
restriction have the same class in the glued curve of `C` exactly when they have the same class
in the glued curve of the restriction. -/
theorem mk_restrictIncl_eq_mk_restrictIncl_iff [DecidablePred (· ∈ S)]
    (hS : (serreGraph C.data).IsConvex S) (hne : S.Nonempty) (m : Marking (C.data.restrict S) L')
    {z z' : Σ _ : S, OnePoint ℂ} :
    Quotient.mk (gluedRelSetoid C.data) (C.restrictIncl S z) =
        Quotient.mk _ (C.restrictIncl S z') ↔
      Quotient.mk (gluedRelSetoid (C.restrict S hS hne m).data) z = Quotient.mk _ z' := by
  rw [Quotient.eq, Quotient.eq, gluedRelSetoid_r, gluedRelSetoid_r, data_restrict,
    gluedRel_restrict_iff, restrictIncl_def]

/-- **The map of glued curves of the restriction.** The map from the glued curve of the
restriction to that of `C` induced by `TreeCurve.restrictIncl`; it is injective
(`TreeCurve.injective_restrictGluedIncl`). -/
def restrictGluedIncl [DecidablePred (· ∈ S)] (hS : (serreGraph C.data).IsConvex S)
    (hne : S.Nonempty) (m : Marking (C.data.restrict S) L') :
    GluedCurve (C.restrict S hS hne m).data → GluedCurve C.data :=
  Quotient.lift (fun z ↦ Quotient.mk _ (C.restrictIncl S z)) fun _ _ hz ↦
    (C.mk_restrictIncl_eq_mk_restrictIncl_iff hS hne m).2 (Quotient.sound hz)

/-- The map of glued curves of the restriction sends the class of a point to the class of its
image under `TreeCurve.restrictIncl`. -/
@[simp]
theorem restrictGluedIncl_mk [DecidablePred (· ∈ S)] (hS : (serreGraph C.data).IsConvex S)
    (hne : S.Nonempty) (m : Marking (C.data.restrict S) L') (z : Σ _ : S, OnePoint ℂ) :
    C.restrictGluedIncl hS hne m (Quotient.mk _ z) = Quotient.mk _ (C.restrictIncl S z) :=
  (rfl)

/-- The map of glued curves of the restriction is injective. -/
theorem injective_restrictGluedIncl [DecidablePred (· ∈ S)]
    (hS : (serreGraph C.data).IsConvex S) (hne : S.Nonempty)
    (m : Marking (C.data.restrict S) L') : Function.Injective (C.restrictGluedIncl hS hne m) := by
  rintro ⟨z⟩ ⟨z'⟩ hzz'
  exact (C.mk_restrictIncl_eq_mk_restrictIncl_iff hS hne m).1 hzz'

/-- The map of normalizations of the restriction sends each flag point of the restriction to the
flag point of `C` of the same branch. -/
@[simp]
theorem restrictIncl_flagPoint (e : {f : C.Flag // C.data.fst f ∈ S ∧ C.data.snd f ∈ S} × Bool) :
    C.restrictIncl S (flagPoint (C.data.restrict S) e) = flagPoint C.data (e.1.val, e.2) := by
  rw [restrictIncl_def]
  exact sigmaMap_flagPoint_restrict e

/-! ### Flag points and projections of the marks -/

variable [DecidablePred (· ∈ S)] (hS : (serreGraph C.data).IsConvex S) (hne : S.Nonempty)
  (m : Marking (C.data.restrict S) L')

/-- **The restriction keeps the flag points.** The flag point of a component `u` of `S` toward
another component `w` of `S` in the restriction is the flag point on `u` toward `w` in `C`. -/
@[simp]
theorem flagPointToward_restrict (u w : S) :
    (C.restrict S hS hne m).flagPointToward u w = C.flagPointToward u w := by
  rcases eq_or_ne u w with rfl | huw
  · rw [flagPointToward_self, flagPointToward_self]
  refine (flagPointToward_eq_apply_flagPointToward (C := C.restrict S hS hne m) (C' := C) huw
    (fun e : {f : C.Flag // C.data.fst f ∈ S ∧ C.data.snd f ∈ S} × Bool ↦ (e.1.val, e.2)) id
    (fun e he _ ↦ ?_) (fun e _ hc ↦ (crosses_serreGraph_restrict_iff hS).1 hc)
    (fun e _ _ ↦ ?_)).symm
  · rw [serreGraph_src, ← he, serreGraph_src (d := C.data.restrict S) e,
      ← sigmaMap_flagPoint_restrict e]
    obtain ⟨i, z⟩ := flagPoint (C.data.restrict S) e
    rw [Sigma.map_mk]
  · rw [← sigmaMap_flagPoint_restrict e]
    obtain ⟨i, z⟩ := flagPoint (C.data.restrict S) e
    rw [Sigma.map_mk, id]

/-- **The projections of the marks of the restriction.** The projection of the mark of `l` onto a
component `v` of `S` is the position of `m.point l` when it lies on `v`, and otherwise the flag
point of `C` on `v` toward the component of `m.point l`. -/
theorem pointToward_restrict (v : S) (l : L') :
    (C.restrict S hS hne m).pointToward v l =
      if (m.point l).1 = v then (m.point l).2 else C.flagPointToward v (m.point l).1 := by
  rw [pointToward_def, marking_restrict, flagPointToward_restrict]

/-- If the mark of `l` of the restriction is, as a point of the normalization of `C`, the mark of
`i` of `C`, the two marks have the same projections onto the components of `S`. -/
theorem pointToward_restrict_of_restrictIncl_eq {l : L'} {i : L}
    (h : C.restrictIncl S (m.point l) = C.marking.point i) (v : S) :
    (C.restrict S hS hne m).pointToward v l = C.pointToward v i := by
  rw [pointToward_restrict, pointToward_def, ← h]
  generalize m.point l = q
  obtain ⟨a, z⟩ := q
  simp only [restrictIncl_mk, Subtype.ext_iff]

end TreeCurve

end SymplecticGeometry.StableCurve

end
