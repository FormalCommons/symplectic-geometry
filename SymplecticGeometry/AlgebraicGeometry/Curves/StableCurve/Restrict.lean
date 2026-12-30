/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Restrict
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

An isomorphism `e : C ≅ C'` whose component map carries `S` onto a convex nonempty set `S'` of
components of `C'` restricts to an isomorphism `e.restrict` of the restrictions, for marks `m` and
`m'` that `e` matches label by label through the maps of normalizations: it is the restriction of
the isomorphism of nodal curves (`TauCeti.NodalGluing.Iso.restrict`). The marks `m'` carried back
along it (`TreeCurve.Iso.restrictMarking`) are such marks `m`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.restrict`: the tree of spheres on a convex nonempty
  set of components, with new marks.
* `SymplecticGeometry.StableCurve.TreeCurve.restrictIncl`: the map of its normalization into that
  of `C`.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.restrict`: the restriction of an isomorphism of
  trees of spheres to convex sets of components that it matches.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.restrictMarking`: marks carried back along the
  restricted isomorphism of nodal curves.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.injective_restrictIncl`,
  `SymplecticGeometry.StableCurve.TreeCurve.mem_range_restrictIncl_iff`: the map of normalizations
  is injective, with image the points on components of `S`;
  `SymplecticGeometry.StableCurve.TreeCurve.continuous_restrictIncl`: it is continuous.
* `SymplecticGeometry.StableCurve.TreeCurve.flagPointToward_restrict`: the flag points of the
  restriction toward other components are those of `C`.
* `SymplecticGeometry.StableCurve.TreeCurve.pointToward_restrict`: the projections of the marks
  of the restriction onto its components;
  `SymplecticGeometry.StableCurve.TreeCurve.pointToward_restrict_of_restrictIncl_eq`: a mark of the
  restriction at a mark of `C` has the projections of that mark.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.restrictIncl_toIso_restrict_apply`: the
  restriction of an isomorphism of nodal curves acts as the isomorphism, through the maps of
  normalizations;
  `SymplecticGeometry.StableCurve.TreeCurve.Iso.restrictIncl_restrict_apply`,
  `SymplecticGeometry.StableCurve.TreeCurve.Iso.coe_vertexEquiv_restrict_apply`: the restriction
  of an isomorphism acts as the isomorphism on points and on components;
  `SymplecticGeometry.StableCurve.TreeCurve.Iso.apply_restrictIncl_restrictMarking_point`: the
  carried-back marks are matched with `m'`.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.restrict_refl`,
  `SymplecticGeometry.StableCurve.TreeCurve.Iso.restrict_symm` and
  `SymplecticGeometry.StableCurve.TreeCurve.Iso.restrict_trans`: restriction respects identities,
  inverses and composites, as `TauCeti.NodalGluing.Iso.restrict_refl`, `restrict_symm` and
  `restrict_trans` do for isomorphisms of nodal curves.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.2, for subtrees.
* Joel W. Robbin and Dietmar A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006), 611–699, §3, for isomorphisms of nodal curves.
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

/-! ### The restriction of an isomorphism -/

namespace Iso

variable {C C' : TreeCurve L} {S : Set C.V} {S' : Set C'.V}

/-- **The restriction of an isomorphism of nodal curves acts as the isomorphism**, through the
maps of normalizations of the two restrictions: for an isomorphism `e : C ≅ C'` whose component
map carries `S` onto `S'`, the restriction of `e.toIso` to `S` and `S'` agrees with `e`. -/
@[simp]
theorem restrictIncl_toIso_restrict_apply (e : C.Iso C')
    (hv : ∀ v, v ∈ S ↔ e.toIso.vertexEquiv v ∈ S') (x : Σ _ : S, OnePoint ℂ) :
    C'.restrictIncl S' (e.toIso.restrict S S' hv x) = e (C.restrictIncl S x) := by
  rw [restrictIncl_def, restrictIncl_def, ← AuxiliaryIso.coe_toIso]
  exact NodalGluing.Iso.sigmaMap_restrict_apply _ S S' hv x

/-- **Marks carried back along a restricted isomorphism.** For an isomorphism `e : C ≅ C'` whose
component map carries `S` onto `S'`, the marks `m'` on the restriction of the gluing data of `C'`
to `S'`, carried back to the restriction of that of `C` to `S` along the inverse of the restricted
isomorphism of nodal curves. -/
def restrictMarking (e : C.Iso C') (hv : ∀ v, v ∈ S ↔ e.toIso.vertexEquiv v ∈ S')
    (m' : Marking (C'.data.restrict S') L') : Marking (C.data.restrict S) L' :=
  m'.map (e.toIso.restrict S S' hv).symm

theorem restrictMarking_def (e : C.Iso C') (hv : ∀ v, v ∈ S ↔ e.toIso.vertexEquiv v ∈ S')
    (m' : Marking (C'.data.restrict S') L') :
    e.restrictMarking hv m' = m'.map (e.toIso.restrict S S' hv).symm :=
  (rfl)

/-- The mark of `l` of `e.restrictMarking hv m'` is the image of the mark of `l` of `m'` under
the inverse of the restricted isomorphism of nodal curves. -/
@[simp]
theorem point_restrictMarking (e : C.Iso C') (hv : ∀ v, v ∈ S ↔ e.toIso.vertexEquiv v ∈ S')
    (m' : Marking (C'.data.restrict S') L') (l : L') :
    (e.restrictMarking hv m').point l = (e.toIso.restrict S S' hv).symm (m'.point l) := by
  rw [restrictMarking_def, Marking.point_map]

/-- The isomorphism `e` sends each mark of `e.restrictMarking hv m'`, read through the map of
normalizations of the restriction to `S`, to the mark of the same label of `m'`, read through the
map of normalizations of the restriction to `S'`. -/
theorem apply_restrictIncl_restrictMarking_point (e : C.Iso C')
    (hv : ∀ v, v ∈ S ↔ e.toIso.vertexEquiv v ∈ S') (m' : Marking (C'.data.restrict S') L')
    (l : L') :
    e (C.restrictIncl S ((e.restrictMarking hv m').point l)) =
      C'.restrictIncl S' (m'.point l) := by
  rw [point_restrictMarking, ← restrictIncl_toIso_restrict_apply e hv,
    NodalGluing.Iso.apply_symm_apply]

variable [DecidablePred (· ∈ S)] [DecidablePred (· ∈ S')]

/-- **The restriction of an isomorphism of trees of spheres to convex sets of components.** Let
`e : C ≅ C'` be an isomorphism whose component map carries the convex nonempty set `S` of
components of `C` onto the convex nonempty set `S'` of components of `C'`, and let `m` and `m'`
be marks on the restrictions such that `e` sends the mark of each label of `m` to the mark of the
same label of `m'`, through the maps of normalizations. Then `e` restricts to an isomorphism of
the trees of spheres `C.restrict S hS hne m` and `C'.restrict S' hS' hne' m'`. -/
def restrict (e : C.Iso C') (hS : (serreGraph C.data).IsConvex S)
    (hS' : (serreGraph C'.data).IsConvex S') (hne : S.Nonempty) (hne' : S'.Nonempty)
    (m : Marking (C.data.restrict S) L') (m' : Marking (C'.data.restrict S') L')
    (hv : ∀ v, v ∈ S ↔ e.toIso.vertexEquiv v ∈ S')
    (hm : ∀ l, e (C.restrictIncl S (m.point l)) = C'.restrictIncl S' (m'.point l)) :
    (C.restrict S hS hne m).Iso (C'.restrict S' hS' hne' m') :=
  Iso.mk' (e.toIso.restrict S S' hv) fun l ↦ C'.injective_restrictIncl S' <|
    (restrictIncl_toIso_restrict_apply e hv _).trans (hm l)

variable (hS : (serreGraph C.data).IsConvex S) (hS' : (serreGraph C'.data).IsConvex S')
  (hne : S.Nonempty) (hne' : S'.Nonempty) (m : Marking (C.data.restrict S) L')
  (m' : Marking (C'.data.restrict S') L')

theorem restrict_def (e : C.Iso C') (hv : ∀ v, v ∈ S ↔ e.toIso.vertexEquiv v ∈ S')
    (hm : ∀ l, e (C.restrictIncl S (m.point l)) = C'.restrictIncl S' (m'.point l)) :
    e.restrict hS hS' hne hne' m m' hv hm =
      Iso.mk' (e.toIso.restrict S S' hv) fun l ↦ C'.injective_restrictIncl S' <|
        (restrictIncl_toIso_restrict_apply e hv _).trans (hm l) :=
  (rfl)

/-- The underlying isomorphism of nodal curves of the restriction of `e` is the restriction of
that of `e`. -/
@[simp]
theorem toIso_restrict (e : C.Iso C') (hv : ∀ v, v ∈ S ↔ e.toIso.vertexEquiv v ∈ S')
    (hm : ∀ l, e (C.restrictIncl S (m.point l)) = C'.restrictIncl S' (m'.point l)) :
    (e.restrict hS hS' hne hne' m m' hv hm).toIso = e.toIso.restrict S S' hv := by
  rw [restrict_def, toIso_mk']

/-- **The restriction of an isomorphism acts as the isomorphism**, through the maps of
normalizations of the two restrictions. -/
theorem restrictIncl_restrict_apply (e : C.Iso C')
    (hv : ∀ v, v ∈ S ↔ e.toIso.vertexEquiv v ∈ S')
    (hm : ∀ l, e (C.restrictIncl S (m.point l)) = C'.restrictIncl S' (m'.point l))
    (x : Σ _ : S, OnePoint ℂ) :
    C'.restrictIncl S' (e.restrict hS hS' hne hne' m m' hv hm x) = e (C.restrictIncl S x) := by
  rw [← AuxiliaryIso.coe_toIso, toIso_restrict]
  exact restrictIncl_toIso_restrict_apply e hv x

/-- The restriction of an isomorphism carries a component of `S` to its image under the
isomorphism. -/
theorem coe_vertexEquiv_restrict_apply (e : C.Iso C')
    (hv : ∀ v, v ∈ S ↔ e.toIso.vertexEquiv v ∈ S')
    (hm : ∀ l, e (C.restrictIncl S (m.point l)) = C'.restrictIncl S' (m'.point l)) (v : S) :
    ((e.restrict hS hS' hne hne' m m' hv hm).toIso.vertexEquiv v : C'.V) =
      e.toIso.vertexEquiv v := by
  simp

open scoped Manifold ContDiff in
variable (C) in
/-- **The restriction of the identity is the identity.** -/
@[simp]
theorem restrict_refl
    (hv : ∀ v, v ∈ S ↔ (AuxiliaryIso.refl 𝓘(ℂ) ∞ C.markingSumEmpty).toIso.vertexEquiv v ∈ S)
    (hm : ∀ l, AuxiliaryIso.refl 𝓘(ℂ) ∞ C.markingSumEmpty (C.restrictIncl S (m.point l)) =
      C.restrictIncl S (m.point l)) :
    Iso.restrict (AuxiliaryIso.refl 𝓘(ℂ) ∞ C.markingSumEmpty) hS hS hne hne m m hv hm =
      AuxiliaryIso.refl _ _ _ :=
  AuxiliaryIso.ext fun x ↦ C.injective_restrictIncl S <| by
    rw [restrictIncl_restrict_apply, AuxiliaryIso.refl_apply, AuxiliaryIso.refl_apply]

/-- **The restriction of an inverse is the inverse of the restriction.** -/
@[simp]
theorem restrict_symm (e : C.Iso C') (hv : ∀ v, v ∈ S' ↔ e.symm.toIso.vertexEquiv v ∈ S)
    (hm : ∀ l, e.symm (C'.restrictIncl S' (m'.point l)) = C.restrictIncl S (m.point l)) :
    Iso.restrict e.symm hS' hS hne' hne m' m hv hm =
      (e.restrict hS hS' hne hne' m m'
        (fun v ↦ by
          rw [hv, AuxiliaryIso.toIso_symm, NodalGluing.Iso.vertexEquiv_symm,
            Equiv.symm_apply_apply])
        fun l ↦ by rw [← hm, AuxiliaryIso.apply_symm_apply]).symm :=
  AuxiliaryIso.ext fun y ↦ EquivLike.injective (e.restrict hS hS' hne hne' m m' _ _) <|
    C'.injective_restrictIncl S' <| by
      rw [restrictIncl_restrict_apply, restrictIncl_restrict_apply, AuxiliaryIso.apply_symm_apply,
        AuxiliaryIso.apply_symm_apply]

variable {C'' : TreeCurve L} {S'' : Set C''.V} [DecidablePred (· ∈ S'')]
  (hS'' : (serreGraph C''.data).IsConvex S'') (hne'' : S''.Nonempty)
  (m'' : Marking (C''.data.restrict S'') L')

/-- **The restriction of a composite is the composite of the restrictions.** -/
theorem restrict_trans (e : C.Iso C') (e' : C'.Iso C'')
    (hv : ∀ v, v ∈ S ↔ e.toIso.vertexEquiv v ∈ S')
    (hm : ∀ l, e (C.restrictIncl S (m.point l)) = C'.restrictIncl S' (m'.point l))
    (hv' : ∀ v, v ∈ S' ↔ e'.toIso.vertexEquiv v ∈ S'')
    (hm' : ∀ l, e' (C'.restrictIncl S' (m'.point l)) = C''.restrictIncl S'' (m''.point l))
    (hv'' : ∀ v, v ∈ S ↔ (e.trans e').toIso.vertexEquiv v ∈ S'')
    (hm'' : ∀ l, e.trans e' (C.restrictIncl S (m.point l)) = C''.restrictIncl S'' (m''.point l)) :
    Iso.restrict (e.trans e') hS hS'' hne hne'' m m'' hv'' hm'' =
      (e.restrict hS hS' hne hne' m m' hv hm).trans
        (e'.restrict hS' hS'' hne' hne'' m' m'' hv' hm') :=
  AuxiliaryIso.ext fun x ↦ C''.injective_restrictIncl S'' <| by
    rw [restrictIncl_restrict_apply, AuxiliaryIso.trans_apply, AuxiliaryIso.trans_apply,
      restrictIncl_restrict_apply, restrictIncl_restrict_apply]

end Iso

end TreeCurve

end SymplecticGeometry.StableCurve

end
