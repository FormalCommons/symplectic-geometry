/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Combinatorics.Graph.Serre.Induce
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Data.Sigma.Basic

/-!
# Flag-pair data restricted to a set of components

For flag-pair data `d` and a set `S` of components, `d.restrict S` is the flag-pair data on the
components in `S` whose flag pairs are the nodes of `d` with both branches on components of `S`.
It is the curve made of the components of `S` and the nodes between them; Tau Ceti's
`TauCeti.NodalGluing.FlagPairData.deleteComponent` is the case of the complement of one
component, up to the choice of index types.

The flag points of the restriction are the flag points of `d` of the flag pairs with both
components in `S` (`TauCeti.NodalGluing.mem_flagPointSet_restrict_iff`), and two points on
components of `S` are glued by the restriction exactly when they are glued by `d`, so the glued
curve of the restriction maps injectively and continuously into that of `d`
(`TauCeti.NodalGluing.FlagPairData.restrictGluedIncl`). The Serre graph of the restriction is
the subgraph of `serreGraph d` induced on `S`
(`TauCeti.NodalGluing.serreGraphRestrictIso`). So when the Serre graph of `d` is a tree and `S`
is convex and nonempty, the Serre graph of the restriction is a tree, and when `S` is convex the
paths of the restriction between components of `S` cross the same branches as those of `d`,
and betweenness and distances between components of `S` are those of `d`. Distinct points of
components of `S` that are not flag points of the nodes kept are marks of the restriction
(`TauCeti.NodalGluing.Marking.ofRestrict`), even where they are flag points of nodes of `d` that
leave `S`.

The definition, its first lemmas and their proofs follow those of Tau Ceti's
`TauCeti.NodalGluing.FlagPairData.deleteComponent`, `sigmaMap_flagPoint_deleteComponent`,
`flagRel_deleteComponent_iff` and `gluedRel_deleteComponent_iff`, with a set of components in
place of the complement of one component.

## Main definitions

* `TauCeti.NodalGluing.FlagPairData.restrict`: the flag-pair data on a set of components.
* `TauCeti.NodalGluing.FlagPairData.restrictGluedIncl`: the glued curve of the restriction in that
  of `d`.
* `TauCeti.NodalGluing.serreGraphRestrictIso`: the Serre graph of the restriction is the
  subgraph of the Serre graph induced on the set.
* `TauCeti.NodalGluing.serreGraphRestrictHom`: the Serre graph of the restriction maps into that
  of `d`, keeping components and branches.
* `TauCeti.NodalGluing.Marking.ofRestrict`: marks on the restriction, from points that are not
  flag points of the nodes kept.

## Main results

* `TauCeti.NodalGluing.flagRel_restrict_iff`, `TauCeti.NodalGluing.gluedRel_restrict_iff`: the
  restriction glues two points of its components exactly when `d` does;
  `TauCeti.NodalGluing.FlagPairData.mk_sigmaMap_eq_mk_sigmaMap_restrict_iff`: the same for their
  classes in the glued curves.
* `TauCeti.NodalGluing.isTree_serreGraph_restrict`: the restriction of a tree of components to a
  convex nonempty set is a tree.
* `TauCeti.NodalGluing.crosses_serreGraph_restrict_iff`: on a convex set, the paths of the
  restriction cross the same branches as those of `d`.
* `TauCeti.NodalGluing.isBetween_serreGraph_restrict_iff`,
  `TauCeti.NodalGluing.dist_serreGraph_restrict`: on a convex set, betweenness and distances in
  the restriction are those of `d`.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.2, for subtrees.
-/

public section

namespace TauCeti.NodalGluing

open SerreGraph

variable {ι Flag : Type*} {X : ι → Type*}

namespace FlagPairData

variable (d : FlagPairData ι Flag X) (S : Set ι)

/-- **Restricting to a set of components.** The flag-pair data on the components `X i` with
`i ∈ S`, keeping exactly the flag pairs whose two points both lie on components of `S`. -/
def restrict : FlagPairData S {f : Flag // d.fst f ∈ S ∧ d.snd f ∈ S} (fun i ↦ X i) where
  fst f := ⟨d.fst f, f.property.1⟩
  snd f := ⟨d.snd f, f.property.2⟩
  fstPt f := d.fstPt f
  sndPt f := d.sndPt f
  flagPointOf_injective' := by
    rintro ⟨⟨f, hf⟩, b⟩ ⟨⟨f', hf'⟩, b'⟩ h
    replace h := congrArg (Sigma.map Subtype.val fun _ ↦ id) h
    have h' : flagPoint d (f, b) = flagPoint d (f', b') := by
      cases b <;> cases b' <;> simp only [flagPointOf_false, flagPointOf_true] at h <;>
        simpa [Sigma.map, fstPoint_def, sndPoint_def] using h
    simpa using flagPoint_injective d h'

end FlagPairData

variable {d : FlagPairData ι Flag X} {S : Set ι}

/-- The first component of a flag pair of the restriction is its first component in `d`. -/
@[simp]
theorem FlagPairData.fst_restrict (f : {f : Flag // d.fst f ∈ S ∧ d.snd f ∈ S}) :
    (d.restrict S).fst f = ⟨d.fst f, f.property.1⟩ :=
  (rfl)

/-- The second component of a flag pair of the restriction is its second component in `d`. -/
@[simp]
theorem FlagPairData.snd_restrict (f : {f : Flag // d.fst f ∈ S ∧ d.snd f ∈ S}) :
    (d.restrict S).snd f = ⟨d.snd f, f.property.2⟩ :=
  (rfl)

/-- The first point of a flag pair of the restriction is its first point in `d`, on the same
component. -/
@[simp]
theorem fstPoint_restrict (f : {f : Flag // d.fst f ∈ S ∧ d.snd f ∈ S}) :
    fstPoint (d.restrict S) f = ⟨⟨d.fst f, f.property.1⟩, d.fstPt f⟩ :=
  fstPoint_def _ f

/-- The second point of a flag pair of the restriction is its second point in `d`, on the same
component. -/
@[simp]
theorem sndPoint_restrict (f : {f : Flag // d.fst f ∈ S ∧ d.snd f ∈ S}) :
    sndPoint (d.restrict S) f = ⟨⟨d.snd f, f.property.2⟩, d.sndPt f⟩ :=
  sndPoint_def _ f

/-- The flag points of the restriction are flag points of `d`. -/
@[simp]
theorem sigmaMap_flagPoint_restrict (p : {f : Flag // d.fst f ∈ S ∧ d.snd f ∈ S} × Bool) :
    Sigma.map Subtype.val (fun _ ↦ id) (flagPoint (d.restrict S) p) =
      flagPoint d (p.1.val, p.2) := by
  obtain ⟨f, _ | _⟩ := p
  · rw [flagPoint_false, flagPoint_false, fstPoint_restrict, fstPoint_def,
      Sigma.map_mk]
    rfl
  · rw [flagPoint_true, flagPoint_true, sndPoint_restrict, sndPoint_def,
      Sigma.map_mk]
    rfl

/-- **The flag points of the restriction.** A point on a component of `S` is a flag point of the
restriction exactly when, in `d`, it is a flag point of a flag pair with both components in
`S`. -/
theorem mem_flagPointSet_restrict_iff {y : Σ i : S, X i} :
    y ∈ flagPointSet (d.restrict S) ↔ ∃ p : Flag × Bool, (d.fst p.1 ∈ S ∧ d.snd p.1 ∈ S) ∧
      flagPoint d p = Sigma.map Subtype.val (fun _ ↦ id) y := by
  rw [flagPointSet_eq_range]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨(q.1.val, q.2), q.1.property, (sigmaMap_flagPoint_restrict q).symm⟩
  · rintro ⟨p, hp, hpy⟩
    exact ⟨(⟨p.1, hp⟩, p.2), Sigma.map_val_injective ((sigmaMap_flagPoint_restrict _).trans hpy)⟩

/-- A flag point of the restriction is a flag point of `d`. -/
theorem sigmaMap_mem_flagPointSet_of_mem_flagPointSet_restrict
    {y : Σ i : S, X i} (hy : y ∈ flagPointSet (d.restrict S)) :
    Sigma.map Subtype.val (fun _ ↦ id) y ∈ flagPointSet d := by
  obtain ⟨p, -, hpy⟩ := mem_flagPointSet_restrict_iff.1 hy
  rw [flagPointSet_eq_range]
  exact ⟨p, hpy⟩

/-- **Restricting does not change the gluing of the remaining points.** Two points on components
of `S` are the two points of a flag pair of the restriction exactly when they are the two points
of a flag pair of `d`. -/
theorem flagRel_restrict_iff (x y : Σ i : S, X i) :
    flagRel (d.restrict S) x y ↔
      flagRel d (Sigma.map Subtype.val (fun _ ↦ id) x)
        (Sigma.map Subtype.val (fun _ ↦ id) y) := by
  rw [flagRel_def, flagRel_def]
  constructor
  · rintro ⟨f, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨f.val, Or.inl ⟨by simpa using sigmaMap_flagPoint_restrict (f, false),
        by simpa using sigmaMap_flagPoint_restrict (f, true)⟩⟩
    · exact ⟨f.val, Or.inr ⟨by simpa using sigmaMap_flagPoint_restrict (f, true),
        by simpa using sigmaMap_flagPoint_restrict (f, false)⟩⟩
  · rintro ⟨f, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · have hf : d.fst f ∈ S ∧ d.snd f ∈ S :=
        ⟨by simpa [fstPoint_def] using Sigma.mem_range_map_val_iff.mp ⟨x, hx⟩,
          by simpa [sndPoint_def] using Sigma.mem_range_map_val_iff.mp ⟨y, hy⟩⟩
      refine ⟨⟨f, hf⟩, Or.inl ⟨Sigma.map_val_injective ?_, Sigma.map_val_injective ?_⟩⟩
      · simpa [← flagPoint_false] using hx
      · simpa [← flagPoint_true] using hy
    · have hf : d.fst f ∈ S ∧ d.snd f ∈ S :=
        ⟨by simpa [fstPoint_def] using Sigma.mem_range_map_val_iff.mp ⟨y, hy⟩,
          by simpa [sndPoint_def] using Sigma.mem_range_map_val_iff.mp ⟨x, hx⟩⟩
      refine ⟨⟨f, hf⟩, Or.inr ⟨Sigma.map_val_injective ?_, Sigma.map_val_injective ?_⟩⟩
      · simpa [← flagPoint_true] using hx
      · simpa [← flagPoint_false] using hy

/-- **Restricting does not change the gluing of the remaining points**, for the generated
relation. -/
theorem gluedRel_restrict_iff (x y : Σ i : S, X i) :
    gluedRel (d.restrict S) x y ↔
      gluedRel d (Sigma.map Subtype.val (fun _ ↦ id) x)
        (Sigma.map Subtype.val (fun _ ↦ id) y) := by
  rw [gluedRel_def, gluedRel_def, flagRel_restrict_iff,
    Sigma.map_val_injective.eq_iff]

/-! ### The glued curve of the restriction -/

variable (d S) in
/-- **The glued curve of the restriction in that of `d`.** The map from the glued curve of
`d.restrict S` to that of `d` that sends the class of a point of a component of `S` to the class
of the same point in `d`. It is injective (`FlagPairData.injective_restrictGluedIncl`). -/
def FlagPairData.restrictGluedIncl : GluedCurve (d.restrict S) → GluedCurve d :=
  Quotient.map (Sigma.map Subtype.val fun _ ↦ id) fun x y hxy ↦
    (gluedRelSetoid_r _ _ _).2 ((gluedRel_restrict_iff x y).1 ((gluedRelSetoid_r _ _ _).1 hxy))

/-- The map of glued curves of the restriction sends the class of a point to the class of the
same point in `d`. -/
@[simp]
theorem FlagPairData.restrictGluedIncl_mk (x : Σ i : S, X i) :
    d.restrictGluedIncl S (Quotient.mk _ x) =
      Quotient.mk (gluedRelSetoid d) (Sigma.map Subtype.val (fun _ ↦ id) x) :=
  (rfl)

variable (d S) in
/-- The map of glued curves of the restriction is injective: two points of components of `S` that
are glued by `d` are glued by the restriction. -/
theorem FlagPairData.injective_restrictGluedIncl : Function.Injective (d.restrictGluedIncl S) := by
  rintro ⟨x⟩ ⟨y⟩ hxy
  exact Quotient.sound ((gluedRelSetoid_r _ _ _).2
    ((gluedRel_restrict_iff x y).2 ((gluedRelSetoid_r _ _ _).1 (Quotient.exact hxy))))

/-- **The gluing of the restriction is that of `d`.** Two points of components of `S` have the
same class in the glued curve of `d` exactly when they have the same class in the glued curve of
`d.restrict S`. -/
theorem FlagPairData.mk_sigmaMap_eq_mk_sigmaMap_restrict_iff {x y : Σ i : S, X i} :
    Quotient.mk (gluedRelSetoid d) (Sigma.map Subtype.val (fun _ ↦ id) x) =
        Quotient.mk _ (Sigma.map Subtype.val (fun _ ↦ id) y) ↔
      Quotient.mk (gluedRelSetoid (d.restrict S)) x = Quotient.mk _ y := by
  rw [← restrictGluedIncl_mk, ← restrictGluedIncl_mk, (injective_restrictGluedIncl d S).eq_iff]

variable (d S) in
/-- The map of glued curves of the restriction is continuous. -/
theorem FlagPairData.continuous_restrictGluedIncl [∀ i, TopologicalSpace (X i)] :
    Continuous (d.restrictGluedIncl S) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma_map.2 fun _ ↦ continuous_id))

/-! ### The Serre graph of the restriction -/

variable (d S)

/-- A branch of `serreGraph d` has both ends in `S` exactly when both points of its node lie on
components of `S`. -/
theorem mem_inducedDarts_serreGraph_iff {p : (serreGraph d).E} :
    p ∈ (serreGraph d).inducedDarts S ↔ d.fst p.1 ∈ S ∧ d.snd p.1 ∈ S := by
  obtain ⟨f, _ | _⟩ := p
  · refine mem_inducedDarts_iff.trans ?_
    rw [serreGraph_src_false, serreGraph_tgt_false]
  · refine mem_inducedDarts_iff.trans ?_
    rw [serreGraph_src_true, serreGraph_tgt_true]
    exact and_comm

/-- **The Serre graph of the restriction.** The Serre graph of `d.restrict S` is the subgraph of
`serreGraph d` induced on `S`: the components are the same, and a branch of a node with both
points on components of `S` is the same branch. -/
def serreGraphRestrictIso : ((serreGraph d).induce S).Iso (serreGraph (d.restrict S)) where
  equivV := Equiv.refl S
  equivE :=
    { toFun p := (⟨p.val.1, (mem_inducedDarts_serreGraph_iff d S).1 p.property⟩, p.val.2)
      invFun p := ⟨(p.1.val, p.2), (mem_inducedDarts_serreGraph_iff d S).2 p.1.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  map_src p := Subtype.ext
    (congrArg Sigma.fst (sigmaMap_flagPoint_restrict (d := d) (S := S)
      (⟨p.val.1, (mem_inducedDarts_serreGraph_iff d S).1 p.property⟩, p.val.2)))
  map_rev _ := rfl

/-- The isomorphism `serreGraphRestrictIso` keeps each component. -/
@[simp]
theorem serreGraphRestrictIso_equivV (i : ((serreGraph d).induce S).V) :
    (serreGraphRestrictIso d S).equivV i = i :=
  (rfl)

/-- The isomorphism `serreGraphRestrictIso` keeps each branch. -/
@[simp]
theorem serreGraphRestrictIso_equivE (p : ((serreGraph d).induce S).E) :
    (serreGraphRestrictIso d S).equivE p =
      (⟨p.val.1, (mem_inducedDarts_serreGraph_iff d S).1 p.property⟩, p.val.2) :=
  (rfl)

/-- **The Serre graph of the restriction in that of `d`**: a component of `S` is the same
component of `d`, and the branch `(f, b)` of a node `f` with both points on components of `S` is
the branch `(f, b)` of `d`. -/
def serreGraphRestrictHom : (serreGraph (d.restrict S)).Hom (serreGraph d) where
  mapV := Subtype.val
  mapE p := (p.1.val, p.2)
  map_src p := by
    rw [serreGraph_src, serreGraph_src, ← sigmaMap_flagPoint_restrict]
    -- `Sigma.map` sends the first coordinate by `Subtype.val`; the sides agree once it is unfolded.
    rfl
  map_rev _ := rfl

/-- A component of the restriction is the same component of `d`. -/
@[simp]
theorem serreGraphRestrictHom_mapV (i : S) : (serreGraphRestrictHom d S).mapV i = i.val :=
  (rfl)

/-- The branch `(f, b)` of the restriction is the branch `(f, b)` of `d`. -/
@[simp]
theorem serreGraphRestrictHom_mapE (p : (serreGraph (d.restrict S)).E) :
    (serreGraphRestrictHom d S).mapE p = (p.1.val, p.2) :=
  (rfl)

/-- The map of the Serre graph of the restriction is injective on branches. -/
theorem serreGraphRestrictHom_mapE_injective :
    Function.Injective (serreGraphRestrictHom d S).mapE := by
  rintro ⟨f, b⟩ ⟨f', b'⟩ h
  rw [serreGraphRestrictHom_mapE, serreGraphRestrictHom_mapE, Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) h.2

variable {d S}

/-- **Restricting a tree to a convex set leaves a tree.** If the Serre graph of `d` is a tree and
`S` is a convex nonempty set of its components, the Serre graph of `d.restrict S` is a tree. -/
theorem isTree_serreGraph_restrict (hT : (serreGraph d).IsTree) (hS : (serreGraph d).IsConvex S)
    (hne : S.Nonempty) : (serreGraph (d.restrict S)).IsTree :=
  (serreGraphRestrictIso d S).isTree_iff.1 (hT.induce hS hne)

/-- **Restricting to a convex set keeps the crossings.** For a convex set `S` and components `a`,
`b` in `S`, a branch of the restriction is crossed from `a` to `b` exactly when the same branch of
`d` is. -/
theorem crosses_serreGraph_restrict_iff (hS : (serreGraph d).IsConvex S) {a b : S}
    {p : {f : Flag // d.fst f ∈ S ∧ d.snd f ∈ S} × Bool} :
    (serreGraph (d.restrict S)).Crosses a b p ↔ (serreGraph d).Crosses a.val b.val (p.1.val, p.2) :=
  ((serreGraphRestrictIso d S).symm.crosses_equivV_iff (a := a) (b := b) (e := p)).symm.trans
    hS.crosses_induce_iff

/-- **Restricting to a convex set keeps betweenness.** For a convex set `S`, a component of `S`
lies between two others in the Serre graph of the restriction exactly when it does in that of
`d`. -/
theorem isBetween_serreGraph_restrict_iff (hS : (serreGraph d).IsConvex S) {a x b : S} :
    (serreGraph (d.restrict S)).IsBetween a x b ↔ (serreGraph d).IsBetween a.val x.val b.val :=
  ((serreGraphRestrictIso d S).symm.isBetween_equivV_iff (a := a) (x := x) (b := b)).symm.trans
    hS.isBetween_induce_iff

/-- **Restricting to a convex set keeps distances.** For a convex set `S`, the distance between
two components of `S` in the Serre graph of the restriction is their distance in that of `d`. -/
theorem dist_serreGraph_restrict (hS : (serreGraph d).IsConvex S) (a b : S) :
    (serreGraph (d.restrict S)).dist a b = (serreGraph d).dist a.val b.val :=
  ((serreGraphRestrictIso d S).symm.dist_equivV a b).symm.trans (hS.dist_induce a b)

/-! ### Marks on the restriction -/

/-- **Marks on the restriction.** Pairwise distinct points `p` on the components of `S`, none of
which is a flag point of `d` of a node with both points on components of `S`, are marks of
`d.restrict S`. A point may be a flag point of `d` of a node that leaves `S`. -/
def Marking.ofRestrict {L : Type*} (p : L → Σ i : S, X i) (hp : Function.Injective p)
    (hflag : ∀ l (f : Flag), d.fst f ∈ S → d.snd f ∈ S → ∀ b,
      flagPoint d (f, b) ≠ Sigma.map Subtype.val (fun _ ↦ id) (p l)) :
    Marking (d.restrict S) L where
  point := p
  point_injective := hp
  point_notMem_flagPointSet l h := by
    rw [flagPointSet_eq_range] at h
    obtain ⟨q, hq⟩ := h
    exact hflag l q.1.val q.1.property.1 q.1.property.2 q.2
      ((sigmaMap_flagPoint_restrict q).symm.trans (congrArg _ hq))

/-- The marks built by `Marking.ofRestrict` are the given points. -/
@[simp]
theorem Marking.point_ofRestrict {L : Type*} (p : L → Σ i : S, X i) (hp : Function.Injective p)
    (hflag : ∀ l (f : Flag), d.fst f ∈ S → d.snd f ∈ S → ∀ b,
      flagPoint d (f, b) ≠ Sigma.map Subtype.val (fun _ ↦ id) (p l)) :
    (Marking.ofRestrict p hp hflag).point = p :=
  (rfl)

end TauCeti.NodalGluing

end
