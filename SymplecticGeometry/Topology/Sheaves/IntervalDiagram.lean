/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
public import SymplecticGeometry.Order.Interval.Basic

/-!
# The interval diagram of extensions by zero of a sheaf

Let `U : S → Opens X` be a family of open subsets of a topological space `X`, indexed by a
partially ordered set `S`, such that `U s ⊓ U u ≤ U t` whenever `s ≤ t ≤ u`. For a sheaf `G` on
`X`, this file defines the interval diagram (Tau Ceti's `TauCeti.IntervalDiagram`)
`TopCat.Sheaf.extendByZeroIntervalDiagram` whose value on an interval `[s, t]` is
`j_! j^* G`, the extension by zero along the inclusion `j` of `U s ⊓ U t` of the restriction of
`G`. An inclusion of intervals `[s', t'] ⊆ [s, t]` gives `U s ⊓ U t ≤ U s' ⊓ U t'`, and the diagram
sends it to the morphism `TopologicalSpace.Opens.extendByZeroRestrictMap`, compatible with the
counits to `G`.

At a point outside `U s ⊓ U t` the stalk of the value on `[s, t]` is zero
(`TopCat.Sheaf.isZero_stalk_extendByZeroIntervalDiagram_obj`); at a point of `U s ⊓ U t` the
counit identifies it with the stalk of `G`
(`TopCat.Sheaf.extendByZeroIntervalDiagramObjStalkIso`), compatibly with the maps of the diagram
(`TopCat.Sheaf.stalkFunctor_map_extendByZeroIntervalDiagram_map_comp_objStalkIso_hom`).

This is the diagram `G_IJ = j_! j^* G` of the proof of Pardon's Lemma A.8.2.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.8.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace TopCat.Sheaf

open TopologicalSpace.Opens

variable {S : Type*} [PartialOrder S] {X : TopCat.{u}} {U : S → Opens X}

variable {D : Type*} [Category* D] [HasZeroObject D] [HasZeroMorphisms D]
  [HasSheafify (Opens.grothendieckTopology X) D]

/-- The interval diagram of extensions by zero of a sheaf `G`: its value on an interval `[s, t]` is
the extension by zero along `U s ⊓ U t` of the restriction of `G` to `U s ⊓ U t`, and its map for an
inclusion `[s', t'] ⊆ [s, t]` is `TopologicalSpace.Opens.extendByZeroRestrictMap` for
`U s ⊓ U t ≤ U s' ⊓ U t'`. The hypothesis on `U` makes these inclusions hold. -/
noncomputable abbrev extendByZeroIntervalDiagram (G : X.Sheaf D)
    (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ⊓ U u ≤ U t) :
    TauCeti.IntervalDiagram S (X.Sheaf D) where
  obj I := ((U I.unop.fst ⊓ U I.unop.snd).extendByZero D).obj
    ((U I.unop.fst ⊓ U I.unop.snd).sheafRestrict.obj G)
  map f := extendByZeroRestrictMap (NonemptyInterval.inf_le_inf_of_le hU (leOfHom f.unop)) G
  map_id _ := extendByZeroRestrictMap_refl _ G
  map_comp _ _ := (extendByZeroRestrictMap_comp _ _ G).symm

@[simp]
theorem extendByZeroIntervalDiagram_obj (G : X.Sheaf D)
    (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ⊓ U u ≤ U t) (I : (NonemptyInterval S)ᵒᵖ) :
    (extendByZeroIntervalDiagram G hU).obj I =
      ((U I.unop.fst ⊓ U I.unop.snd).extendByZero D).obj
        ((U I.unop.fst ⊓ U I.unop.snd).sheafRestrict.obj G) :=
  (rfl)

theorem extendByZeroIntervalDiagram_map (G : X.Sheaf D)
    (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ⊓ U u ≤ U t) {I J : (NonemptyInterval S)ᵒᵖ}
    (f : I ⟶ J) :
    (extendByZeroIntervalDiagram G hU).map f =
      extendByZeroRestrictMap (NonemptyInterval.inf_le_inf_of_le hU (leOfHom f.unop)) G :=
  (rfl)

/-- A map of the interval diagram of extensions by zero, followed by the counit to `G` of its
target, is the counit of its source. -/
@[reassoc]
theorem extendByZeroIntervalDiagram_map_comp_counit (G : X.Sheaf D)
    (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ⊓ U u ≤ U t) {I J : (NonemptyInterval S)ᵒᵖ}
    (f : I ⟶ J) :
    (extendByZeroIntervalDiagram G hU).map f ≫
        ((U J.unop.fst ⊓ U J.unop.snd).extendByZeroAdjunction D).counit.app G =
      ((U I.unop.fst ⊓ U I.unop.snd).extendByZeroAdjunction D).counit.app G :=
  extendByZeroRestrictMap_comp_counit (NonemptyInterval.inf_le_inf_of_le hU (leOfHom f.unop)) G

/-- Two morphisms from the value of the interval diagram of extensions by zero on `I` to its value
on `J`, where there is a map `I ⟶ J`, agree if their composites with the counit to `G` agree. -/
theorem extendByZeroIntervalDiagram_hom_ext (G : X.Sheaf D)
    (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ⊓ U u ≤ U t) {I J : (NonemptyInterval S)ᵒᵖ}
    (f : I ⟶ J)
    {g g' : (extendByZeroIntervalDiagram G hU).obj I ⟶ (extendByZeroIntervalDiagram G hU).obj J}
    (h : g ≫ ((U J.unop.fst ⊓ U J.unop.snd).extendByZeroAdjunction D).counit.app G =
      g' ≫ ((U J.unop.fst ⊓ U J.unop.snd).extendByZeroAdjunction D).counit.app G) : g = g' :=
  extendByZero_obj_sheafRestrict_hom_ext (NonemptyInterval.inf_le_inf_of_le hU (leOfHom f.unop)) h

section Stalks

variable {C : Type*} [Category.{u} C] [HasZeroObject C] [HasZeroMorphisms C] [HasColimits C]
  [HasSheafify (Opens.grothendieckTopology X) C]
  (G : X.Sheaf C) (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ⊓ U u ≤ U t)

/-- At a point outside `U s ⊓ U t`, the stalk of the value of the interval diagram of extensions by
zero on `[s, t]` is zero. -/
theorem isZero_stalk_extendByZeroIntervalDiagram_obj (I : (NonemptyInterval S)ᵒᵖ) {x : X}
    (hx : x ∉ U I.unop.fst ⊓ U I.unop.snd) :
    IsZero (((extendByZeroIntervalDiagram G hU).obj I).presheaf.stalk x) :=
  isZero_stalk_extendByZero_obj _ _ hx

/-- At a point of `U s ⊓ U t`, the stalk of the value of the interval diagram of extensions by zero
on `[s, t]` is the stalk of `G`, by the counit of extension by zero along `U s ⊓ U t`
(`TopologicalSpace.Opens.extendByZeroRestrictStalkIso`). -/
noncomputable def extendByZeroIntervalDiagramObjStalkIso (I : (NonemptyInterval S)ᵒᵖ) {x : X}
    (hx : x ∈ U I.unop.fst ⊓ U I.unop.snd) :
    ((extendByZeroIntervalDiagram G hU).obj I).presheaf.stalk x ≅ G.presheaf.stalk x :=
  (U I.unop.fst ⊓ U I.unop.snd).extendByZeroRestrictStalkIso G hx

theorem extendByZeroIntervalDiagramObjStalkIso_hom (I : (NonemptyInterval S)ᵒᵖ) {x : X}
    (hx : x ∈ U I.unop.fst ⊓ U I.unop.snd) :
    (extendByZeroIntervalDiagramObjStalkIso G hU I hx).hom =
      (TopCat.Presheaf.stalkFunctor C x).map
        (((U I.unop.fst ⊓ U I.unop.snd).extendByZeroAdjunction C).counit.app G).hom :=
  extendByZeroRestrictStalkIso_hom _ G hx

/-- The identifications of the stalks with the stalk of `G`
(`TopCat.Sheaf.extendByZeroIntervalDiagramObjStalkIso`) commute with the maps of the diagram. -/
@[reassoc]
theorem stalkFunctor_map_extendByZeroIntervalDiagram_map_comp_objStalkIso_hom
    {I J : (NonemptyInterval S)ᵒᵖ} (f : I ⟶ J) {x : X} (hx : x ∈ U I.unop.fst ⊓ U I.unop.snd) :
    (TopCat.Presheaf.stalkFunctor C x).map ((extendByZeroIntervalDiagram G hU).map f).hom ≫
        (extendByZeroIntervalDiagramObjStalkIso G hU J
          (NonemptyInterval.inf_le_inf_of_le hU (leOfHom f.unop) hx)).hom =
      (extendByZeroIntervalDiagramObjStalkIso G hU I hx).hom :=
  stalkFunctor_map_extendByZeroRestrictMap_comp_extendByZeroRestrictStalkIso_hom _ G hx

/-- At a point of `U s ⊓ U t`, each map of the interval diagram of extensions by zero out of its
value on `[s, t]` is an isomorphism on stalks. -/
theorem isIso_stalkFunctor_map_extendByZeroIntervalDiagram_map {I J : (NonemptyInterval S)ᵒᵖ}
    (f : I ⟶ J) {x : X} (hx : x ∈ U I.unop.fst ⊓ U I.unop.snd) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map ((extendByZeroIntervalDiagram G hU).map f).hom) :=
  isIso_stalkFunctor_map_extendByZeroRestrictMap _ G hx

end Stalks

end TopCat.Sheaf
